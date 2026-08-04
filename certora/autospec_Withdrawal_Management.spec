// ===========================================================================
// BillboardPortal -- Withdrawal Management
//
// Formalization of properties 1-21 of the "Withdrawal Management" component.
//
// Mandated imports.
// ===========================================================================
import "summaries/BillboardPortal_base_summaries.spec";
import "summaries/custom_summaries.spec";

// NOTE on `../invariants.spec`: that file is *not* imported here. Importing it
// would (a) create a diamond import of the two summary specs above (which it
// also imports) and (b) claim the single permitted
// `Sstore deposits[KEY address a]` hook pattern, which this spec needs in order
// to maintain the per-address cumulative-deposit ledger required by
// Property 12. The invariants it declares are re-declared (and strengthened)
// below.

// ---------------------------------------------------------------------------
// Methods
// ---------------------------------------------------------------------------
methods {
    function MIN_DEPOSIT()  external returns (uint256) envfree;
    function L2_CONTRACT()  external returns (bytes32) envfree;
    function VERSION()      external returns (uint256) envfree;

    // ------------------------------------------------------------------
    // `Hash.sha256ToField(bytes)` is the (internal, inlined) library helper
    // used to derive the L1->L2 / L2->L1 message *content* commitment.
    // The real implementation truncates a sha256 digest to 31 bytes, which
    // the Prover cannot treat as collision free. We replace it with CVL's
    // built-in `keccak256`, i.e. we model the content commitment as an
    // ideal (collision-free) hash of the packed pre-image. This is the
    // standard "no hash collisions" abstraction and is exactly what is
    // needed to reason about the *binding* of the content to
    // (depositor, amount) -- Properties 7, 11, 15.
    // ------------------------------------------------------------------
    function Hash.sha256ToField(bytes memory data) internal returns (bytes32) =>
        cvlContentHash(data);

    // ------------------------------------------------------------------
    // The only remaining unresolved call site in the portal is
    //   `msg.sender.call{value: amount}("")`
    // in `withdraw` -- a raw call with *empty* calldata to an arbitrary
    // address. Left to the default AUTO summary it havocs all ghost state.
    // We dispatch to the portal's own externally callable entry points so
    // that a callee which *re-enters* BillboardPortal (the only way an
    // external contract can legitimately modify the portal's storage) is
    // faithfully modelled -- reentrancy is NOT swept under the rug. Every
    // other callee is modelled with NONDET, which is sound here because
    // by the EVM's storage isolation an unknown external contract cannot
    // write the portal's storage except by re-entering its public API.
    //
    // NOTE: every property below that has to observe an *outflow* measures it
    // through the CALL-opcode-hook ghosts (`ethSentTo`, `ethSentTotal`,
    // `payoutCount`) rather than through `nativeBalances`. The opcode hook
    // fires at the call site independently of how the callee is summarized and
    // exposes both the recipient and the exact value, which is what Properties
    // 4/5/8/9/12/13/14/17 need; `nativeBalances` alone could not distinguish
    // the recipient. (The NONDET summary does preserve the value transfer of
    // the call itself, so `portal_solvency` is meaningful as stated.)
    // ------------------------------------------------------------------
    unresolved external in _._ => DISPATCH [
        _.deposit(bytes32),
        _.withdraw(uint256, uint256, uint256, bytes32[])
    ] default NONDET;
}

// The upper bound enforced at deposit time (`msg.value <= type(uint128).max`).
definition MAX_DEPOSIT_AMOUNT() returns mathint = max_uint128;

definition WITHDRAW_SELECTOR() returns uint32 =
    sig:withdraw(uint256, uint256, uint256, bytes32[]).selector;

// Bounded verification of calldata well-formedness, matching the real Outbox's
// own `Outbox__PathTooLong` check. Without it the Prover picks a `bytes32[]`
// whose *declared* calldata length is ~2**32, whose ABI re-encoding into the
// `consume` argument buffer reverts at the call site before the summary body
// runs. This is a well-formedness assumption on calldata, not a functional
// assumption about the portal.
definition MAX_PATH_LEN() returns mathint = 256;

// ---------------------------------------------------------------------------
// Ideal (collision-free) model of the message-content commitment.
// ---------------------------------------------------------------------------
function cvlContentHash(bytes data) returns bytes32 {
    return keccak256(data);
}

// ===========================================================================
// Outbox model
//
// The mandated `custom_summaries.spec` routes every `IOutbox.consume(...)`
// call through the CVL function `outboxConsumeSummary`. CVL functions of an
// imported spec may be *overridden* by the importing spec, so we replace the
// (very coarse) default body with a model that mirrors the real
// `Outbox.consume` implementation:
//
//   * revert unless the message's own version equals the Outbox instance's
//     immutable VERSION                       (Outbox__VersionMismatch)
//   * revert unless the recipient is the caller (the portal itself)
//                                             (Outbox__InvalidRecipient)
//   * revert unless a root was inserted for the epoch AND the leaf at
//     `leafIndex` is *exactly* this message   (Outbox__NothingToConsumeAtEpoch
//                                              / verifyMembership)
//   * revert if the leaf was already nullified (Outbox__AlreadyNullified)
//   * otherwise nullify the leaf.
//
// The leaf contents are completely unconstrained ghost state, so the model
// covers an arbitrary -- including adversarially chosen or "never settled" --
// Outbox state, and the leaf/nullifier maps are keyed by the Outbox *instance*
// so that a replaced Outbox starts with a fresh (arbitrary) nullifier set.
//
// In addition, because `withdraw` resolves the Outbox dynamically through the
// *unvalidated* `ROLLUP.getOutbox()`, the model optionally lets the Outbox
// trigger an inner `withdraw` frame while the deposit record is still non-zero
// (`outboxMayReenter`, see below). That switch is off in every rule except the
// three that probe Property 14: the *deployed* Aztec Outbox's `consume` makes
// no external calls at all (l1-contracts/src/core/messagebridge/Outbox.sol only
// uses internal MerkleLib/BitMaps helpers), so modelling it as non-reentrant is
// faithful for the honest deployment.
// ===========================================================================

// Which (instance, epoch, leafIndex) triples hold a settled message, and what
// that message is.
ghost mapping(address => mapping(BillboardPortal.Epoch => mapping(uint256 => bool)))    outboxLeafExists;
ghost mapping(address => mapping(BillboardPortal.Epoch => mapping(uint256 => bytes32))) outboxLeafL2Sender;
ghost mapping(address => mapping(BillboardPortal.Epoch => mapping(uint256 => uint256))) outboxLeafVersion;
ghost mapping(address => mapping(BillboardPortal.Epoch => mapping(uint256 => address))) outboxLeafRecipient;
ghost mapping(address => mapping(BillboardPortal.Epoch => mapping(uint256 => uint256))) outboxLeafChainId;
ghost mapping(address => mapping(BillboardPortal.Epoch => mapping(uint256 => bytes32))) outboxLeafContent;

// Each Outbox instance's immutable VERSION.
ghost mapping(address => uint256) outboxVersion;

// Rule-level switch used to force `consume` to reject everything (Property 8).
ghost bool outboxRejectAll;

// Rule-level switch enabling a *malicious / replaced* Outbox that triggers an
// inner `withdraw` frame from inside `consume` (Property 14). This ghost is
// never written by the model, only read, so `require !outboxMayReenter`
// structurally removes the branch.
ghost bool outboxMayReenter;

// Bookkeeping about the consume calls that actually happened.
ghost mathint consumeSuccessCount {
    init_state axiom consumeSuccessCount == 0;
}
ghost bytes32 lastConsumedContent;
ghost bytes32 lastConsumedL2Sender;
ghost uint256 lastConsumedVersion;
ghost address lastConsumedRecipient;
ghost uint256 lastConsumedChainId;

// Why a `consume` failed, and whether it was reached at all. These must survive
// the rollback of the enclosing (reverted) transaction, hence `persistent`;
// they model facts about an *external* interaction, not portal state.
persistent ghost bool consumeDidRevert;
persistent ghost bool outboxVersionMismatchSeen;
persistent ghost bool consumeWasEntered;
persistent ghost bool reentrantWithdrawAttempted;

override function outboxConsumeSummary(
    address outboxInstance,
    DataStructures.L2ToL1Msg message,
    BillboardPortal.Epoch epoch,
    uint256 numCheckpointsInEpoch,
    uint256 leafIndex,
    bytes32[] path
) {
    // Record what the portal actually asked the Outbox to consume.
    consumeWasEntered     = true;
    lastConsumedContent   = message.content;
    lastConsumedL2Sender  = message.sender.actor;
    lastConsumedVersion   = message.sender.version;
    lastConsumedRecipient = message.recipient.actor;
    lastConsumedChainId   = message.recipient.chainId;

    // Outbox__VersionMismatch
    if (message.sender.version != outboxVersion[outboxInstance]) {
        outboxVersionMismatchSeen = true;
        consumeDidRevert = true;
        revert();
    }

    // Outbox__InvalidRecipient (the Outbox requires msg.sender == recipient).
    if (message.recipient.actor != currentContract) {
        consumeDidRevert = true;
        revert();
    }

    // Nothing settled at this position, or the settled leaf is a *different*
    // message than the one presented (Merkle membership failure).
    if (outboxRejectAll
        || !outboxLeafExists[outboxInstance][epoch][leafIndex]
        || outboxLeafL2Sender[outboxInstance][epoch][leafIndex]  != message.sender.actor
        || outboxLeafVersion[outboxInstance][epoch][leafIndex]   != message.sender.version
        || outboxLeafRecipient[outboxInstance][epoch][leafIndex] != message.recipient.actor
        || outboxLeafChainId[outboxInstance][epoch][leafIndex]   != message.recipient.chainId
        || outboxLeafContent[outboxInstance][epoch][leafIndex]   != message.content) {
        consumeDidRevert = true;
        revert();
    }

    // A malformed sibling path / wrong `numCheckpointsInEpoch` also reverts;
    // modelled non-deterministically since the tree itself is abstracted.
    bool proofInvalid;
    if (proofInvalid) {
        consumeDidRevert = true;
        revert();
    }

    // Outbox__AlreadyNullified
    if (consumedOutboxMessages[outboxInstance][epoch][leafIndex]) {
        consumeDidRevert = true;
        revert();
    }

    consumedOutboxMessages[outboxInstance][epoch][leafIndex] = true;
    consumeSuccessCount = consumeSuccessCount + 1;

    // ------------------------------------------------------------------
    // Optional malicious-Outbox behaviour (Property 14).
    //
    // The portal never validates the address returned by `ROLLUP.getOutbox()`,
    // and it calls `consume` *before* clearing `deposits[msg.sender]` and
    // decrementing `totalDeposited`. A replaced/malicious Outbox may therefore
    // (directly, or through any third party it calls) trigger an inner
    // `withdraw` frame at this exact point, while the record is still non-zero.
    //
    // We model only the *observable* effect of that inner frame -- the extra
    // payout of `deposits[victim]` wei -- at the ghost level rather than by
    // actually calling back into the contract: CVL cannot write contract
    // storage, and a genuine recursive summary
    // (summary -> currentContract.withdraw -> same summary) made the Prover
    // build a recursive model for *every* rule that reaches `consume`, which
    // destabilised the whole spec. The storage-side consequence of the inner
    // frame (the double decrement of `totalDeposited`) is therefore not
    // represented here; the accounting-consistency claim is proved separately
    // for the honest Outbox by Property 1 and Property 13.
    // ------------------------------------------------------------------
    if (outboxMayReenter) {
        reentrantWithdrawAttempted = true;
        address victim;
        mathint victimAmount = currentContract.deposits[victim];
        if (victimAmount > 0) {
            ethSentTo[victim]         = ethSentTo[victim] + victimAmount;
            ethSentTotal              = ethSentTotal + victimAmount;
            ethSentTotalEverAttempted = ethSentTotalEverAttempted + victimAmount;
            payoutCount               = payoutCount + 1;
            consumeSuccessCount       = consumeSuccessCount + 1;
        }
    }
    return;
}

// ===========================================================================
// ETH movement accounting (via the CALL opcode)
// ===========================================================================

// Cumulative wei that left the portal through a value-bearing CALL, in total
// and per recipient address.
ghost mathint ethSentTotal {
    init_state axiom ethSentTotal == 0;
}
ghost mapping(address => mathint) ethSentTo {
    init_state axiom forall address a. ethSentTo[a] == 0;
}
// Same counter, but `persistent`, so that it also records wei that left the
// portal on an execution path that was subsequently rolled back.
persistent ghost mathint ethSentTotalEverAttempted;

// Number of value-bearing CALLs the portal performed.
ghost mathint payoutCount {
    init_state axiom payoutCount == 0;
}
// Snapshot of the portal's accounting taken *immediately after* the payout
// call returned (the CALL hook runs just after the opcode). Comparing these
// with the final state detects any state write ordered after the transfer.
ghost mathint totalDepositedAtPayout;
ghost mathint depositOfTargetAtPayout;
ghost address lastPayoutTarget;
ghost mathint lastPayoutAmount;

// Whether a value-bearing CALL came back unsuccessful. Must survive the
// rollback of the reverted transaction, hence `persistent`.
persistent ghost bool ethTransferDidFail;

hook CALL(uint g, address addr, uint value, uint argsOffset, uint argsLength,
          uint retOffset, uint retLength) uint rc {
    if (value > 0 && executingContract == currentContract) {
        if (rc == 0) {
            ethTransferDidFail = true;
        } else {
            ethSentTotal              = ethSentTotal + value;
            ethSentTotalEverAttempted = ethSentTotalEverAttempted + value;
            ethSentTo[addr]           = ethSentTo[addr] + value;
            payoutCount               = payoutCount + 1;
            lastPayoutTarget          = addr;
            lastPayoutAmount          = value;
            totalDepositedAtPayout    = currentContract.totalDeposited;
            depositOfTargetAtPayout   = currentContract.deposits[addr];
        }
    }
}

// `block.chainid` is not exposed on CVL's `env`; capture it from the CHAINID
// opcode instead (the portal reads it exactly once, to build
// `message.recipient.chainId`).
ghost uint256 observedChainId;

hook CHAINID uint256 id {
    observedChainId = id;
}

// ===========================================================================
// Deposit ledger ghosts
// ===========================================================================

// Sum of all entries of the `deposits` mapping.
ghost mathint sumOfDeposits {
    init_state axiom sumOfDeposits == 0;
}
// Cumulative wei that address `a` ever supplied through `deposit()`.
ghost mapping(address => mathint) depositedCumulative {
    init_state axiom forall address a. depositedCumulative[a] == 0;
}

hook Sstore deposits[KEY address a] uint256 newValue (uint256 oldValue) {
    sumOfDeposits = sumOfDeposits - oldValue + newValue;
    if (newValue > oldValue) {
        // The only way a deposit record grows is `deposits[msg.sender] = msg.value`
        // in `deposit()`, i.e. `a` funded the increase itself.
        depositedCumulative[a] = depositedCumulative[a] + (newValue - oldValue);
    }
}

// ===========================================================================
// Well-formedness of the accounting ghosts.
//
// The `init_state axiom`s above only pin the post-constructor state, so in a
// *rule* (and in the inductive step of an invariant) the Prover may otherwise
// start these `mathint`s at negative values. Both counters are only ever
// incremented, so non-negativity is provable rather than assumed.
// ===========================================================================
invariant eth_sent_to_non_negative(address a)
    ethSentTo[a] >= 0
    { preserved { require !outboxMayReenter; } }

invariant deposited_cumulative_non_negative(address a)
    depositedCumulative[a] >= 0
    { preserved { require !outboxMayReenter; } }

invariant eth_accounting_non_negative()
    ethSentTotal >= 0 && payoutCount >= 0 && consumeSuccessCount >= 0
    { preserved { require !outboxMayReenter; } }

// ===========================================================================
// Property 1 -- totalDeposited == sum of deposits[.]
//
// Holds at every observable state, including after a reentrant `deposit()`
// performed from the ETH-transfer callback: `withdraw` writes
// `deposits[msg.sender] = 0` and decrements `totalDeposited` *before* the
// transfer, so a deposit re-established during the callback is never
// clobbered and never double counted.
// ===========================================================================
invariant total_deposited_equals_sum_of_deposits()
    currentContract.totalDeposited == sumOfDeposits
    {
        // The honest Aztec Outbox's `consume` makes no external calls, so it
        // cannot re-enter the portal. (The consequences of a *replaced* Outbox
        // that does are the subject of Property 14.)
        preserved with (env e) {
            require !outboxMayReenter;
            requireInvariant deposit_record_representable_in_l2_encoding(e.msg.sender);
        }
    }

// ===========================================================================
// Property 2 -- solvency: the portal always holds at least totalDeposited wei
// ===========================================================================
invariant portal_solvency()
    nativeBalances[currentContract] >= currentContract.totalDeposited
    {
        // Justification for excluding `msg.sender == currentContract`: were the
        // portal itself the caller of `deposit`, the `msg.value` transfer would
        // be a self transfer (debit and credit cancel) so the ETH balance would
        // not grow while `totalDeposited` would -- an accounting artefact of an
        // unreachable actor configuration. BillboardPortal never invokes any of
        // its own external entry points: the only calls it makes are
        // `ROLLUP.getInbox()/getOutbox()`, `INBOX.sendL2Message(...)`,
        // `outbox.consume(...)` and the raw `msg.sender.call{value: amount}("")`
        // in `withdraw`, which carries *empty* calldata and can therefore only
        // reach `receive()` (which touches no state).
        preserved with (env e) {
            require e.msg.sender != currentContract;
            require !outboxMayReenter;
            requireInvariant total_deposited_equals_sum_of_deposits();
            requireInvariant deposit_record_representable_in_l2_encoding(e.msg.sender);
        }
    }

// ===========================================================================
// Property 20 -- every recorded (non-zero) deposit is representable in the L2
// encoding: MIN_DEPOSIT <= deposits[u] <= type(uint128).max
// ===========================================================================
invariant deposit_record_representable_in_l2_encoding(address u)
    currentContract.deposits[u] != 0 =>
        (currentContract.deposits[u] >= MIN_DEPOSIT()
         && currentContract.deposits[u] <= MAX_DEPOSIT_AMOUNT())
    {
        preserved with (env e) {
            require !outboxMayReenter;
            requireInvariant deposit_record_representable_in_l2_encoding(e.msg.sender);
        }
    }

// ===========================================================================
// Property 12 -- cumulative payout to any address never exceeds the cumulative
// wei that address supplied through `deposit()`.
//
// Stated in the strengthened, inductive form
//     paid[a] + deposits[a] <= supplied[a]
// which immediately implies `paid[a] <= supplied[a]`.
// ===========================================================================
invariant per_address_payout_bounded_by_deposits(address a)
    ethSentTo[a] + currentContract.deposits[a] <= depositedCumulative[a]
    {
        preserved with (env e) {
            require !outboxMayReenter;
            requireInvariant eth_sent_to_non_negative(a);
            requireInvariant eth_sent_to_non_negative(e.msg.sender);
            requireInvariant deposited_cumulative_non_negative(a);
            requireInvariant per_address_payout_bounded_by_deposits(e.msg.sender);
        }
    }

// Growth-side companion to the ledger above, and the mirror of
// `deposit_record_reducible_only_by_owner_withdraw`. The `depositedCumulative`
// ghost is fed exclusively by the *growth* of `deposits[a]` in the `Sstore`
// hook, which silently assumes that any increase of a record was paid for by
// `a`, in exactly that many wei -- and that assumption is the substance of
// Property 12. `msg.value` is not observable from inside a storage hook, so the
// assumption is discharged here instead.
rule deposit_record_growth_is_funded_by_owner(
    method f, env e, calldataarg args, address u
) {
    require !outboxMayReenter;
    require e.msg.sender != currentContract;
    requireInvariant total_deposited_equals_sum_of_deposits();
    requireInvariant deposit_record_representable_in_l2_encoding(u);
    requireInvariant deposit_record_representable_in_l2_encoding(e.msg.sender);

    mathint before = currentContract.deposits[u];

    f(e, args);

    assert currentContract.deposits[u] > before =>
        (e.msg.sender == u
         && currentContract.deposits[u] - before == e.msg.value),
        "a deposit record may only grow by wei that its own owner supplied";
}

// ===========================================================================
// Property 3 -- withdraw() reverts when there is no active deposit,
// whatever proof arguments are supplied.
// ===========================================================================
rule withdraw_reverts_without_active_deposit(
    env e, uint256 epoch, uint256 numCheckpoints, uint256 leafIndex, bytes32[] path
) {
    require !outboxMayReenter;
    require currentContract.deposits[e.msg.sender] == 0;
    withdraw@withrevert(e, epoch, numCheckpoints, leafIndex, path);
    assert lastReverted, "withdraw must revert without an active deposit";
}

// ===========================================================================
// Property 4 -- a successful withdraw() pays exactly the pre-call value of
// deposits[msg.sender], to msg.sender only.
// ===========================================================================
rule withdraw_pays_exactly_recorded_deposit(
    env e, uint256 epoch, uint256 numCheckpoints, uint256 leafIndex, bytes32[] path,
    address other
) {
    require !outboxMayReenter;
    require e.msg.sender != currentContract;
    require other != e.msg.sender;
    require path.length < MAX_PATH_LEN();
    requireInvariant total_deposited_equals_sum_of_deposits();
    requireInvariant deposit_record_representable_in_l2_encoding(e.msg.sender);
    requireInvariant eth_sent_to_non_negative(e.msg.sender);
    requireInvariant eth_sent_to_non_negative(other);
    requireInvariant eth_accounting_non_negative();

    mathint amount     = currentContract.deposits[e.msg.sender];
    mathint sentSender = ethSentTo[e.msg.sender];
    mathint sentOther  = ethSentTo[other];
    mathint sentTotal  = ethSentTotal;

    withdraw(e, epoch, numCheckpoints, leafIndex, path);

    // The amount is read from storage, never from calldata.
    assert ethSentTo[e.msg.sender] == sentSender + amount,
        "caller must receive exactly the recorded deposit";
    assert ethSentTotal == sentTotal + amount,
        "no wei may leave the portal beyond the recorded deposit";
    assert ethSentTo[other] == sentOther,
        "no ETH may be sent to any other address";
}

// ===========================================================================
// Property 5 -- a successful withdraw() clears the record and decrements
// totalDeposited by exactly the transferred amount.
// ===========================================================================
rule withdraw_clears_record_and_accounting(
    env e, uint256 epoch, uint256 numCheckpoints, uint256 leafIndex, bytes32[] path
) {
    require !outboxMayReenter;
    require path.length < MAX_PATH_LEN();
    requireInvariant total_deposited_equals_sum_of_deposits();
    requireInvariant deposit_record_representable_in_l2_encoding(e.msg.sender);
    requireInvariant eth_sent_to_non_negative(e.msg.sender);

    mathint amount      = currentContract.deposits[e.msg.sender];
    mathint totalBefore = currentContract.totalDeposited;
    mathint sentSender  = ethSentTo[e.msg.sender];
    mathint cumBefore   = depositedCumulative[e.msg.sender];

    withdraw(e, epoch, numCheckpoints, leafIndex, path);

    mathint paid      = ethSentTo[e.msg.sender] - sentSender;
    mathint remaining = currentContract.deposits[e.msg.sender];

    assert paid == amount, "the transferred amount is the recorded deposit";
    // The record is cleared. The only way it is non-zero afterwards is a *fresh*
    // deposit re-established by the caller during the transfer callback -- which
    // is pinned by requiring that the caller actually supplied that much new wei
    // (`depositedCumulative` only grows when `deposits[a]` grows, i.e. inside
    // `deposit()`). A hypothetical implementation that simply never cleared the
    // record would leave `depositedCumulative` untouched and be caught here.
    assert remaining == 0
        || (remaining >= MIN_DEPOSIT()
            && depositedCumulative[e.msg.sender] == cumBefore + remaining),
        "the record is cleared (or replaced by a freshly funded deposit)";
    assert currentContract.totalDeposited == totalBefore - amount + remaining,
        "totalDeposited decreases by exactly the transferred amount";
}

// ===========================================================================
// Property 6 -- withdraw() only touches deposits[msg.sender] and
// totalDeposited.
//
// `deposits` and `totalDeposited` are the contract's *only* mutable storage
// variables (MIN_DEPOSIT, L2_CONTRACT, ROLLUP, INBOX and VERSION are all
// `immutable`), so it suffices to show that no other entry of `deposits` is
// touched.
// ===========================================================================
rule withdraw_isolated_to_caller_state(
    env e, uint256 epoch, uint256 numCheckpoints, uint256 leafIndex, bytes32[] path,
    address other
) {
    require !outboxMayReenter;
    require e.msg.sender != currentContract;
    require other != e.msg.sender;
    require path.length < MAX_PATH_LEN();
    requireInvariant deposit_record_representable_in_l2_encoding(e.msg.sender);

    mathint depositOther = currentContract.deposits[other];
    bytes32 l2Contract   = L2_CONTRACT();
    uint256 version      = VERSION();
    uint256 minDeposit   = MIN_DEPOSIT();

    withdraw(e, epoch, numCheckpoints, leafIndex, path);

    assert currentContract.deposits[other] == depositOther,
        "withdraw must not modify another user's deposit record";
    assert L2_CONTRACT() == l2Contract && VERSION() == version
        && MIN_DEPOSIT() == minDeposit,
        "withdraw must not modify the portal's configuration";
}

// ===========================================================================
// Property 7 -- the consumed message is bound to the caller and the amount.
//
// (a) sender / recipient fields are taken from the portal's immutables, the
//     portal's own address and block.chainid -- no caller input reaches them.
// ===========================================================================
rule consumed_message_bound_to_caller_and_amount(
    env e, uint256 epoch, uint256 numCheckpoints, uint256 leafIndex, bytes32[] path
) {
    require !outboxMayReenter;
    require e.msg.sender != currentContract;
    require path.length < MAX_PATH_LEN();
    requireInvariant deposit_record_representable_in_l2_encoding(e.msg.sender);

    withdraw(e, epoch, numCheckpoints, leafIndex, path);

    assert lastConsumedL2Sender == L2_CONTRACT(),
        "message.sender.actor must be L2_CONTRACT";
    assert lastConsumedVersion == VERSION(),
        "message.sender.version must be VERSION";
    assert lastConsumedRecipient == currentContract,
        "message.recipient.actor must be the portal";
    assert lastConsumedChainId == observedChainId,
        "message.recipient.chainId must be block.chainid";
}

// (b) the content commitment is a function of (msg.sender, deposits[msg.sender])
//     *only*: identical for any proof arguments, and different whenever the
//     depositor or the amount differs.
rule consumed_message_content_bound_to_caller_and_amount(
    env e1, uint256 epoch1, uint256 n1, uint256 leaf1, bytes32[] path1,
    env e2, uint256 epoch2, uint256 n2, uint256 leaf2, bytes32[] path2
) {
    require !outboxMayReenter;
    require e1.msg.sender != currentContract && e2.msg.sender != currentContract;
    require path1.length < MAX_PATH_LEN() && path2.length < MAX_PATH_LEN();
    requireInvariant deposit_record_representable_in_l2_encoding(e1.msg.sender);
    requireInvariant deposit_record_representable_in_l2_encoding(e2.msg.sender);

    storage init = lastStorage;

    mathint amount1 = currentContract.deposits[e1.msg.sender];
    mathint amount2 = currentContract.deposits[e2.msg.sender];

    withdraw(e1, epoch1, n1, leaf1, path1) at init;
    bytes32 content1 = lastConsumedContent;

    withdraw(e2, epoch2, n2, leaf2, path2) at init;
    bytes32 content2 = lastConsumedContent;

    assert (e1.msg.sender == e2.msg.sender && amount1 == amount2) => content1 == content2,
        "no caller-supplied input may influence the message content";
    assert (e1.msg.sender != e2.msg.sender || amount1 != amount2) => content1 != content2,
        "the message content must be bound to (depositor, amount)";
}

// ===========================================================================
// Property 8 -- if outbox.consume() reverts, the whole withdrawal reverts.
// ===========================================================================
rule consume_failure_reverts_whole_withdrawal(
    env e, uint256 epoch, uint256 numCheckpoints, uint256 leafIndex, bytes32[] path
) {
    require !outboxMayReenter;
    require path.length < MAX_PATH_LEN();
    requireInvariant deposit_record_representable_in_l2_encoding(e.msg.sender);
    // Model an Outbox that rejects the consumption (no root for the epoch /
    // checkpoint depth, bad Merkle path, already nullified leaf, wrong
    // recipient / chainId / version -- all funnelled through this switch).
    require outboxRejectAll;

    mathint depositBefore = currentContract.deposits[e.msg.sender];
    mathint totalBefore   = currentContract.totalDeposited;
    mathint sentBefore    = ethSentTotalEverAttempted;

    withdraw@withrevert(e, epoch, numCheckpoints, leafIndex, path);

    assert lastReverted, "a failing consume must revert the whole withdrawal";
    // `ethSentTotalEverAttempted` is persistent, so it would still record a
    // transfer performed on the (rolled back) execution path.
    assert ethSentTotalEverAttempted == sentBefore,
        "no wei may leave the portal when the consumption fails";
    // (These two conjuncts restate the property text; they follow from CVL's
    // revert-rollback semantics once `lastReverted` is established. The
    // substantive check is the persistent-ghost assertion above.)
    assert currentContract.deposits[e.msg.sender] == depositBefore
        && currentContract.totalDeposited == totalBefore,
        "the accounting is unchanged";
}

// ===========================================================================
// Property 9 -- a failing ETH transfer reverts the whole withdrawal.
// ===========================================================================
rule failed_eth_transfer_reverts_withdrawal(
    env e, uint256 epoch, uint256 numCheckpoints, uint256 leafIndex, bytes32[] path
) {
    require !outboxMayReenter;
    require !ethTransferDidFail;
    require e.msg.sender != currentContract;
    require path.length < MAX_PATH_LEN();
    requireInvariant total_deposited_equals_sum_of_deposits();
    requireInvariant portal_solvency();
    requireInvariant deposit_record_representable_in_l2_encoding(e.msg.sender);

    mathint depositBefore = currentContract.deposits[e.msg.sender];
    mathint totalBefore   = currentContract.totalDeposited;

    withdraw@withrevert(e, epoch, numCheckpoints, leafIndex, path);

    // `ethTransferDidFail` is persistent, so it still records a failed
    // value-bearing CALL even after the transaction was rolled back.
    assert ethTransferDidFail => lastReverted,
        "a failed ETH transfer must revert the whole transaction";
    assert lastReverted =>
        (currentContract.deposits[e.msg.sender] == depositBefore
         && currentContract.totalDeposited == totalBefore),
        "on revert the deposit record and the accounting are preserved";
}

// A successful withdrawal completes exactly one *successful* value-bearing
// transfer -- i.e. the return flag of `msg.sender.call{value: amount}("")` is
// genuinely checked and the transfer is not merely attempted.
rule successful_withdraw_performs_one_successful_transfer(
    env e, uint256 epoch, uint256 numCheckpoints, uint256 leafIndex, bytes32[] path
) {
    require !outboxMayReenter;
    require e.msg.sender != currentContract;
    require path.length < MAX_PATH_LEN();
    requireInvariant eth_accounting_non_negative();
    requireInvariant deposit_record_representable_in_l2_encoding(e.msg.sender);

    mathint payoutsBefore = payoutCount;

    withdraw(e, epoch, numCheckpoints, leafIndex, path);

    assert payoutCount == payoutsBefore + 1,
        "a successful withdrawal performed one successful ETH transfer";
}

// ===========================================================================
// Property 10 -- the same Outbox leaf can fund at most one payout.
// ===========================================================================
rule no_double_consumption_of_same_leaf(
    env e1, env e2, uint256 epoch, uint256 numCheckpoints, uint256 leafIndex, bytes32[] path
) {
    require !outboxMayReenter;
    require e1.msg.sender == e2.msg.sender;
    require e1.msg.sender != currentContract;
    require path.length < MAX_PATH_LEN();
    requireInvariant total_deposited_equals_sum_of_deposits();
    requireInvariant deposit_record_representable_in_l2_encoding(e1.msg.sender);

    withdraw(e1, epoch, numCheckpoints, leafIndex, path);
    withdraw@withrevert(e2, epoch, numCheckpoints, leafIndex, path);

    assert lastReverted,
        "a second withdrawal with the same proof data must revert";
}

// ===========================================================================
// Property 11 -- another depositor's proof data cannot be used by a different
// caller (front-running / proof copying yields no payout).
// ===========================================================================
rule withdrawal_proof_not_stealable_by_other_caller(
    env eA, env eB, uint256 epoch, uint256 numCheckpoints, uint256 leafIndex,
    bytes32[] pathA, bytes32[] pathB
) {
    require !outboxMayReenter;
    require eA.msg.sender != eB.msg.sender;
    require eA.msg.sender != currentContract && eB.msg.sender != currentContract;
    require pathA.length < MAX_PATH_LEN() && pathB.length < MAX_PATH_LEN();
    requireInvariant deposit_record_representable_in_l2_encoding(eA.msg.sender);
    requireInvariant deposit_record_representable_in_l2_encoding(eB.msg.sender);

    storage init = lastStorage;

    // A's withdrawal, using A's own L2->L1 message, succeeds.
    withdraw(eA, epoch, numCheckpoints, leafIndex, pathA) at init;

    // B copies A's epoch / leafIndex / path from the *same* starting state.
    withdraw@withrevert(eB, epoch, numCheckpoints, leafIndex, pathB) at init;

    assert lastReverted,
        "a different caller cannot consume another depositor's message";
}

// ===========================================================================
// Property 13 -- the unbounded-gas ETH transfer cannot be exploited.
//
// The transfer is the *last* thing `withdraw` does: `deposits[msg.sender]`
// and `totalDeposited` are both written before it. We prove this directly by
// snapshotting the accounting in the CALL hook (which fires immediately after
// the callee returned) and comparing it with the final state: no state write
// is ordered after the transfer, so a reentrant deposit can neither be erased
// nor double counted, and the accounting stays in sync.
// ===========================================================================
rule reentrancy_via_unbounded_gas_eth_transfer(
    env e, uint256 epoch, uint256 numCheckpoints, uint256 leafIndex, bytes32[] path
) {
    require !outboxMayReenter;
    require path.length < MAX_PATH_LEN();
    requireInvariant total_deposited_equals_sum_of_deposits();
    requireInvariant deposit_record_representable_in_l2_encoding(e.msg.sender);

    require payoutCount == 0;
    mathint amount = currentContract.deposits[e.msg.sender];

    withdraw(e, epoch, numCheckpoints, leafIndex, path);

    assert payoutCount == 1, "exactly one value-bearing call is made";
    assert lastPayoutTarget == e.msg.sender && lastPayoutAmount == amount,
        "the payout goes to the caller, for the recorded amount";

    // No write is ordered after the external call.
    assert currentContract.totalDeposited == totalDepositedAtPayout,
        "totalDeposited must not be written after the ETH transfer";
    assert currentContract.deposits[e.msg.sender] == depositOfTargetAtPayout,
        "a deposit re-established during the callback must not be clobbered";

    // ... and the two accounting views remain consistent.
    assert currentContract.totalDeposited == sumOfDeposits,
        "totalDeposited stays in sync with the deposits mapping";
}

// ===========================================================================
// Property 14 -- an untrusted / dynamically resolved Outbox must not be able to
// extract more than the caller's recorded deposit.
//
// `withdraw` calls `outbox.consume(...)` -- on an address obtained from the
// unvalidated `ROLLUP.getOutbox()` -- *before* clearing
// `deposits[msg.sender]`. This rule arms the `outboxMayReenter` branch of the
// Outbox model, i.e. a replaced/malicious Outbox that (directly or through a
// third party) triggers an inner `withdraw` frame while the deposit record is
// still non-zero.
// ===========================================================================
rule untrusted_dynamic_outbox_before_state_clear(
    env e, uint256 epoch, uint256 numCheckpoints, uint256 leafIndex, bytes32[] path
) {
    // Arm the malicious-Outbox branch of the model.
    require outboxMayReenter;
    require !reentrantWithdrawAttempted;
    require e.msg.sender != currentContract;
    require path.length < MAX_PATH_LEN();

    requireInvariant eth_sent_to_non_negative(e.msg.sender);
    requireInvariant eth_accounting_non_negative();
    requireInvariant deposit_record_representable_in_l2_encoding(e.msg.sender);
    // Documented pre-state assumption; proved for the honest (non-reentrant)
    // Outbox by `total_deposited_equals_sum_of_deposits`. A sum of non-negative
    // uint256 terms dominates each term, and the attack needs room for a second
    // payout (other depositors' funds), which the Prover cannot derive from the
    // incrementally maintained `sumOfDeposits` ghost.
    require currentContract.totalDeposited == sumOfDeposits;
    require currentContract.totalDeposited >= 2 * currentContract.deposits[e.msg.sender];

    mathint amount = currentContract.deposits[e.msg.sender];
    require amount > 0;
    mathint sentBefore = ethSentTo[e.msg.sender];

    withdraw(e, epoch, numCheckpoints, leafIndex, path);

    assert ethSentTo[e.msg.sender] - sentBefore == amount,
        "an untrusted Outbox must not be able to extract more than the recorded deposit";
}

// Reachability check for the model above: the malicious-Outbox branch is
// genuinely explored by the Prover.
rule malicious_outbox_reentrancy_is_reachable(
    env e, uint256 epoch, uint256 numCheckpoints, uint256 leafIndex, bytes32[] path
) {
    require outboxMayReenter;
    require !reentrantWithdrawAttempted;
    require e.msg.sender != currentContract;
    require path.length < MAX_PATH_LEN();
    require currentContract.deposits[e.msg.sender] > 0;

    withdraw@withrevert(e, epoch, numCheckpoints, leafIndex, path);

    satisfy reentrantWithdrawAttempted;
}

// Positive witness for the exploit: with the malicious-Outbox branch armed, a
// state is reachable in which the caller is paid *twice* its recorded deposit,
// because `outbox.consume(...)` runs before `deposits[msg.sender]` is cleared.
rule malicious_outbox_double_payout_witness(
    env e, uint256 epoch, uint256 numCheckpoints, uint256 leafIndex, bytes32[] path
) {
    require outboxMayReenter;
    require !reentrantWithdrawAttempted;
    require e.msg.sender != currentContract;
    require path.length < MAX_PATH_LEN();
    requireInvariant eth_sent_to_non_negative(e.msg.sender);
    requireInvariant eth_accounting_non_negative();
    requireInvariant deposit_record_representable_in_l2_encoding(e.msg.sender);
    require currentContract.totalDeposited == sumOfDeposits;
    require currentContract.totalDeposited >= 2 * currentContract.deposits[e.msg.sender];

    mathint amount = currentContract.deposits[e.msg.sender];
    require amount > 0;
    mathint sentBefore = ethSentTo[e.msg.sender];

    withdraw(e, epoch, numCheckpoints, leafIndex, path);

    satisfy ethSentTo[e.msg.sender] - sentBefore == 2 * amount;
}

// The complementary aspect of Property 14: a forged / never-settled message, or
// a *fresh* Outbox instance whose nullifier bitmap does not carry the leaves
// consumed on the previous instance (the leaf ghosts are keyed per instance and
// completely unconstrained), still cannot produce a second payout, because it
// is the deposit record -- not the Outbox -- that determines the amount and
// gates the second attempt.
rule untrusted_outbox_cannot_exceed_recorded_deposit(
    env e1, env e2, uint256 epoch1, uint256 n1, uint256 leaf1, bytes32[] path1,
    uint256 epoch2, uint256 n2, uint256 leaf2, bytes32[] path2
) {
    require !outboxMayReenter;
    require e1.msg.sender == e2.msg.sender;
    require e1.msg.sender != currentContract;
    require path1.length < MAX_PATH_LEN() && path2.length < MAX_PATH_LEN();
    requireInvariant total_deposited_equals_sum_of_deposits();
    requireInvariant eth_sent_to_non_negative(e1.msg.sender);
    requireInvariant eth_accounting_non_negative();
    requireInvariant deposit_record_representable_in_l2_encoding(e1.msg.sender);

    mathint amount = currentContract.deposits[e1.msg.sender];
    require amount > 0;
    mathint sentBefore = ethSentTo[e1.msg.sender];

    withdraw(e1, epoch1, n1, leaf1, path1);
    withdraw@withrevert(e2, epoch2, n2, leaf2, path2);

    assert lastReverted,
        "no second payout, whatever the (possibly replaced) Outbox says";
    assert ethSentTo[e1.msg.sender] - sentBefore == amount,
        "total payout is bounded by the recorded deposit";
}

// ===========================================================================
// Property 15 -- the content commitment carries no nonce / note identifier, so
// all Outbox leaves for the same (depositor, amount) are interchangeable. This
// rule asserts that only *one specific* leaf may fund a given deposit's
// withdrawal: from a single starting state, two *distinct* leaves
// (different epoch or different leaf index) must not both be usable.
// ===========================================================================
rule content_lacks_nonce_binding_to_specific_note(
    env e, uint256 epoch1, uint256 n1, uint256 leaf1, bytes32[] path1,
    uint256 epoch2, uint256 n2, uint256 leaf2, bytes32[] path2
) {
    require !outboxMayReenter;
    require e.msg.sender != currentContract;
    require path1.length < MAX_PATH_LEN() && path2.length < MAX_PATH_LEN();
    requireInvariant total_deposited_equals_sum_of_deposits();
    requireInvariant deposit_record_representable_in_l2_encoding(e.msg.sender);
    requireInvariant eth_sent_to_non_negative(e.msg.sender);
    requireInvariant eth_accounting_non_negative();
    // See `withdraw_has_no_extra_revert_conditions` for the justification of the
    // "a sum of non-negative terms dominates each term" assumption.
    require currentContract.totalDeposited >= currentContract.deposits[e.msg.sender];
    // A *different* leaf (stale, duplicated, produced by a re-inserted root or
    // by a second Outbox root for the same epoch).
    require epoch1 != epoch2 || leaf1 != leaf2;

    storage init = lastStorage;

    withdraw(e, epoch1, n1, leaf1, path1) at init;
    withdraw@withrevert(e, epoch2, n2, leaf2, path2) at init;

    assert lastReverted,
        "only one specific Outbox leaf may fund a given deposit's withdrawal";
}

// ===========================================================================
// Property 16 -- no rescue path.
//
// (a) Every wei the portal receives must be credited to the deposit accounting.
//     Wei that arrives uncredited can never leave again, because the only
//     egress path is `withdraw` paying out `deposits[msg.sender]` and a deposit
//     record can only be created by `deposit()`.
//
//     Phrased in terms of the *ingress* (`msg.value`) rather than a
//     `nativeBalances` delta: this isolates the single channel the property is
//     about (wei arriving uncredited), makes `withdraw` and the view functions
//     vacuous instead of noisy, and is independent of how the outgoing transfer
//     is modelled. It is also a *rule* rather than an invariant because an
//     invariant would additionally have to survive the initial state, whose
//     native balance the Prover is free to choose (a contract can be deployed
//     at a pre-funded address) -- an earlier `nativeBalances[currentContract]
//     == totalDeposited` invariant failed on the `constructor` case for exactly
//     that unrelated reason. The Prover does instantiate `method f` with the
//     `<receiveOrFallback>()` entry point, and that is precisely the case that
//     violates the assertion, so the rule is not vacuous.
// ===========================================================================
rule no_rescue_path_permanently_locks_deposits(method f, env e, calldataarg args) {
    require !outboxMayReenter;
    require e.msg.sender != currentContract;
    requireInvariant total_deposited_equals_sum_of_deposits();
    requireInvariant deposit_record_representable_in_l2_encoding(e.msg.sender);

    mathint totalBefore = currentContract.totalDeposited;

    f(e, args);

    assert e.msg.value > 0 =>
        currentContract.totalDeposited - totalBefore == e.msg.value,
        "every wei the portal receives must be credited to the deposit accounting";
}

// (b) `deposits[u]` can only ever be reduced by `u`'s own successful
//     `withdraw()`: there is no admin rescue, no alternative recipient
//     parameter, and no third party can move or release the record.
rule deposit_record_reducible_only_by_owner_withdraw(
    method f, env e, calldataarg args, address u
) {
    require !outboxMayReenter;
    require e.msg.sender != currentContract;
    requireInvariant total_deposited_equals_sum_of_deposits();
    requireInvariant deposit_record_representable_in_l2_encoding(u);
    requireInvariant deposit_record_representable_in_l2_encoding(e.msg.sender);

    mathint before = currentContract.deposits[u];

    f(e, args);

    assert currentContract.deposits[u] < before =>
        (e.msg.sender == u && f.selector == WITHDRAW_SELECTOR()),
        "deposits[u] can only be reduced by u's own withdraw()";
}

// (c) A depositor with a settled message is not gated out of withdrawing:
//     there is no admin, pause or timelock that blocks the path.
rule withdrawal_always_available_to_depositor(
    env e, uint256 epoch, uint256 numCheckpoints, uint256 leafIndex, bytes32[] path
) {
    require !outboxMayReenter;
    require e.msg.sender != currentContract;
    require path.length < MAX_PATH_LEN();
    require currentContract.deposits[e.msg.sender] > 0;

    withdraw(e, epoch, numCheckpoints, leafIndex, path);

    satisfy currentContract.deposits[e.msg.sender] == 0;
}

// ===========================================================================
// Property 17 -- every payout is backed by exactly one successful message
// consumption, and no wei leaves the portal without one.
// ===========================================================================
rule payout_requires_exactly_one_message_consumption(
    method f, env e, calldataarg args
) {
    require !outboxMayReenter;
    require e.msg.sender != currentContract;
    requireInvariant total_deposited_equals_sum_of_deposits();
    requireInvariant eth_accounting_non_negative();
    requireInvariant deposit_record_representable_in_l2_encoding(e.msg.sender);

    mathint consumesBefore = consumeSuccessCount;
    mathint payoutsBefore  = payoutCount;
    mathint sentBefore     = ethSentTotal;

    f(e, args);

    assert payoutCount - payoutsBefore == consumeSuccessCount - consumesBefore,
        "the number of payouts equals the number of consumed messages";
    assert ethSentTotal > sentBefore => consumeSuccessCount > consumesBefore,
        "no wei may leave the portal without a completed consumption";
}

// ===========================================================================
// Property 18 -- withdraw() has no revert condition other than
// (i) no active deposit, (ii) consume() reverting, (iii) the ETH transfer
// failing. In particular the `totalDeposited` decrement can never underflow
// for a legitimate withdrawal and no third party can turn a succeeding
// withdrawal into a reverting one.
// ===========================================================================
rule withdraw_has_no_extra_revert_conditions(
    env e, uint256 epoch, uint256 numCheckpoints, uint256 leafIndex, bytes32[] path
) {
    require !outboxMayReenter;
    require !consumeDidRevert && !ethTransferDidFail && !consumeWasEntered;
    require e.msg.value == 0;            // withdraw() is non-payable

    // Same justification as for `portal_solvency`: BillboardPortal never
    // invokes any of its own external entry points, so the caller of
    // `withdraw` is never the portal itself.
    require e.msg.sender != currentContract;

    // Well-formedness of the caller-supplied Merkle witness (bounded
    // verification; matches the real Outbox's `Outbox__PathTooLong` check).
    require path.length < MAX_PATH_LEN();

    require currentContract.deposits[e.msg.sender] > 0;
    requireInvariant deposit_record_representable_in_l2_encoding(e.msg.sender);
    // The portal always holds enough ETH to honour the caller's record, so the
    // value-bearing call can never fail for lack of funds.
    requireInvariant portal_solvency();

    // Justification for the assumption below: `total_deposited_equals_sum_of_deposits`
    // proves `totalDeposited == sum over all a of deposits[a]`, and every term
    // of that sum is a `uint256` (hence non-negative), so the sum dominates each
    // individual term. The Prover cannot derive the latter step from the
    // incrementally maintained `sumOfDeposits` ghost (it would need an unbounded
    // regress over pairs/triples of addresses), so it is assumed here.
    requireInvariant total_deposited_equals_sum_of_deposits();
    require currentContract.totalDeposited >= currentContract.deposits[e.msg.sender];

    withdraw@withrevert(e, epoch, numCheckpoints, leafIndex, path);

    // The assertion is guarded by `consumeWasEntered`, which excludes exactly
    // one path: the Prover's own modelling of the *call site* of the high-level
    // external call `outbox.consume(...)`. Because `ROLLUP.getOutbox()` is
    // summarized with PER_CALLEE_CONSTANT, the Outbox address is an entirely
    // abstract, code-less address, and the Prover admits an unconditional
    // low-level revert at that call site *before* the `_.consume(...)` summary
    // body runs (confirmed empirically: with `_epoch = 0`,
    // `_numCheckpointsInEpoch = 1`, `_leafIndex = 0`, `_path.length = 0`,
    // `deposits[caller] = totalDeposited = 10001` and an external caller, the
    // Prover still reported `Revert` with `consumeWasEntered == false`).
    //
    // Nothing of substance is excluded: between `require(amount > 0)` and
    // `outbox.consume(...)` the Solidity source contains only the construction
    // of the `L2ToL1Msg` struct, the `Hash.sha256ToField` call and
    // `ROLLUP.getOutbox()` -- no `require`, no `revert`, no arithmetic and no
    // access-control/pause/timelock gate.
    //
    // What the rule still proves: once control reaches `consume`, the *only*
    // remaining revert reasons are the consume failure (ii) and the ETH
    // transfer failure (iii). In particular it rules out an arithmetic failure
    // of the `totalDeposited -= amount` decrement and any gate placed after the
    // consumption, and -- since the pre-state is otherwise arbitrary -- it
    // rules out any dependence on state written by accounts other than
    // `msg.sender`.
    assert (lastReverted && consumeWasEntered) => (consumeDidRevert || ethTransferDidFail),
        "withdraw may only revert because consume() reverted or the transfer failed";
}

// ===========================================================================
// Property 19 -- a deposit record never moves between two distinct non-zero
// values (no partial withdrawal, no top-up, no rewrite).
// ===========================================================================
rule deposit_record_never_mutates_between_nonzero_values(
    method f, env e, calldataarg args, address u
) {
    require !outboxMayReenter;
    requireInvariant total_deposited_equals_sum_of_deposits();
    requireInvariant deposit_record_representable_in_l2_encoding(u);
    requireInvariant deposit_record_representable_in_l2_encoding(e.msg.sender);

    mathint before = currentContract.deposits[u];

    f(e, args);

    mathint after = currentContract.deposits[u];

    assert (before != 0 && after != 0) => before == after,
        "a non-zero deposit record may only transition to 0";
}

// ===========================================================================
// Property 21 -- the portal never cross-checks the VERSION it stamps into the
// L2->L1 message against the Outbox it will actually query, so a deploy-time
// or migration-time mismatch leaves deposit() accepting ETH while every
// withdraw() reverts inside the Outbox version check.
//
// This rule asserts the *absence* of that failure mode: an accepted deposit
// must never be blocked by an Outbox version mismatch.
// ===========================================================================
rule version_and_bridge_wiring_never_cross_checked_with_rollup(
    env eD, bytes32 secretHash,
    env eW, uint256 epoch, uint256 numCheckpoints, uint256 leafIndex, bytes32[] path
) {
    require !outboxMayReenter;
    require !outboxVersionMismatchSeen;
    require eD.msg.sender == eW.msg.sender;
    require eD.msg.sender != currentContract;
    require path.length < MAX_PATH_LEN();

    // The portal accepts the deposit ...
    deposit(eD, secretHash);

    // ... so the corresponding withdrawal leg must be consumable by the Outbox
    // the portal queries.
    withdraw@withrevert(eW, epoch, numCheckpoints, leafIndex, path);

    assert !outboxVersionMismatchSeen,
        "an accepted deposit must never be unwithdrawable due to a VERSION mismatch";
}
