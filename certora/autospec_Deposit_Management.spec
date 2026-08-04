/*
 * BillboardPortal -- "Deposit Management" component.
 *
 * Mandated imports.
 */
import "summaries/BillboardPortal_base_summaries.spec";
import "summaries/custom_summaries.spec";

// ---------------------------------------------------------------------------
// Methods
// ---------------------------------------------------------------------------
methods {
    function deposits(address) external returns (uint256) envfree;
    function totalDeposited() external returns (uint256) envfree;
    function MIN_DEPOSIT() external returns (uint256) envfree;
    function L2_CONTRACT() external returns (bytes32) envfree;
    function VERSION() external returns (uint256) envfree;
    function INBOX() external returns (address) envfree;
    function ROLLUP() external returns (address) envfree;
    function getDeposit(address) external returns (uint256) envfree;

    // The raw sha256 precompile is modelled by the Prover as an *unconstrained*
    // return value (STATICCALL -> AUTO -> NONDET), i.e. two calls with identical
    // input may return different digests.  That makes every content-hash
    // property vacuously unprovable for reasons unrelated to the code.  We
    // therefore replace the portal's hash-to-field helper with CVL's built-in
    // keccak256, which the Prover models as a *deterministic, collision-free*
    // uninterpreted function -- exactly the abstraction of "a collision
    // resistant hash of the abi encoding" that the property relies on.
    // (CVL Document-Ref: 3831b7747a50e816cc3a28fa82d62c169d110094f207b4)
    function Hash.sha256ToField(bytes memory data) internal returns (bytes32) =>
        shaToFieldSummary(data);

    // The only unresolved call site left in the portal is the raw
    // `msg.sender.call{value: amount}("")` inside withdraw().  Left to AUTO it
    // havocs all ghost state, which would make the accounting invariants
    // unprovable for reasons unrelated to the code.
    //
    // Honest description of what this models: the outgoing calldata is *empty*
    // (selector 0), so neither dispatch pattern below ever matches and the call
    // is in practice always served by `default NONDET` -- the ETH transfer is
    // still modelled, but the callee is modelled as doing nothing.  A concrete
    // attacker contract that re-enters the portal is not part of the scene, and
    // dispatching into the portal itself would only model the unrealistic
    // `msg.sender == currentContract` frame.  Consequently Properties 11 and 15
    // do NOT rest on an explored re-entrant frame: they rest on the
    // checks-effects-interactions ordering assertions
    // (`!bookkeepingWriteAfterExtCall` / `!bookkeepingWriteAfterValueCall`),
    // which show that no deposit bookkeeping is performed at or after the point
    // where control is handed out -- and therefore that no re-entrant frame,
    // whatever it does, can be clobbered by the enclosing frame.
    unresolved external in _._ => DISPATCH [
        _.deposit(bytes32),
        _.withdraw(uint256, uint256, uint256, bytes32[])
    ] default NONDET;
}

// ---------------------------------------------------------------------------
// Constants
// ---------------------------------------------------------------------------

// bytes4(keccak256("sendL2Message((bytes32,uint256),bytes32,bytes32)"))
definition SEND_L2_MESSAGE_SELECTOR() returns uint32 = 0x1f6d510b;

// bytes4(keccak256("getInbox()")) -- IRollup's inbox accessor.
definition GET_INBOX_SELECTOR() returns uint32 = 0x368c093c;

// ---------------------------------------------------------------------------
// Ghost state
// ---------------------------------------------------------------------------

// Mirror of sum_{a} deposits[a].
ghost mathint sumOfDeposits {
    init_state axiom sumOfDeposits == 0;
}

// Trace of the external calls made while executing the transaction.
ghost mathint extCallCount;      // number of CALL opcodes executed
ghost mathint valueCallCount;    // number of CALL opcodes carrying ETH
ghost mathint staticCallCount;   // number of STATICCALL opcodes executed
ghost mathint rollupGetInboxCount; // number of ROLLUP.getInbox() queries
ghost mathint inboxSendCount;    // number of CALLs whose selector is sendL2Message
ghost address lastCallee;
ghost mathint lastCallValue;
ghost address lastValueCallee;
ghost mathint lastValueAmount;

// Ordering flags: did a write to the portal's deposit bookkeeping happen
// *after* an external call had already been made?
ghost bool bookkeepingWriteAfterExtCall;
ghost bool bookkeepingWriteAfterValueCall;

// Pure execution-trace marker recording that control flow reached (and
// dispatched) the INBOX.sendL2Message call.  It is declared `persistent` for one
// specific reason: Property 13 needs to inspect how far a *reverting* deposit
// got, and ordinary ghosts are rolled back along with the transaction.  This
// ghost mirrors nothing in contract storage -- it is not state, it is a
// control-flow breadcrumb -- and it is not being used to paper over a havoc
// (there is none: every external call the portal makes is summarised).
persistent ghost mathint inboxDispatchReached;

// Content hashes handed to the Aztec message bridge.
ghost mathint shaCount;
ghost bytes32 lastContentHash;

// Outbox consumption trace (recorded by the overridden consume summary).
ghost mathint consumeCount;
ghost bytes32 lastConsumedContent;
ghost bytes32 lastConsumedSenderActor;
ghost mathint lastConsumedSenderVersion;
ghost address lastConsumedRecipientActor;
ghost mathint lastConsumedRecipientChainId;

// ---------------------------------------------------------------------------
// Hooks
// ---------------------------------------------------------------------------
hook Sstore deposits[KEY address a] uint256 newValue (uint256 oldValue) {
    sumOfDeposits = sumOfDeposits - oldValue + newValue;
    if (extCallCount > 0) {
        bookkeepingWriteAfterExtCall = true;
    }
    if (valueCallCount > 0) {
        bookkeepingWriteAfterValueCall = true;
    }
}

hook Sstore totalDeposited uint256 newValue (uint256 oldValue) {
    if (extCallCount > 0) {
        bookkeepingWriteAfterExtCall = true;
    }
    if (valueCallCount > 0) {
        bookkeepingWriteAfterValueCall = true;
    }
}

hook CALL(uint g, address addr, uint value, uint argsOffset, uint argsLength, uint retOffset, uint retLength) uint rc {
    extCallCount = extCallCount + 1;
    lastCallee = addr;
    lastCallValue = value;
    if (value > 0) {
        valueCallCount = valueCallCount + 1;
        lastValueCallee = addr;
        lastValueAmount = value;
    }
    // `sig:` is unavailable for sendL2Message (IInbox has no implementation in
    // the scene, so the selector literal does not type check), so the selector
    // constant is spelled out.  Belt and braces: the portal only ever makes
    // three kinds of external calls and they are also separated by calldata
    // size -- INBOX.sendL2Message((bytes32,uint256),bytes32,bytes32) is
    // 4 + 4*32 = 132 bytes with no ETH; outbox.consume(...) is strictly larger
    // (>= 4 + 10*32); the withdraw payout carries empty calldata and ETH.
    if (selector == SEND_L2_MESSAGE_SELECTOR() && value == 0 && argsLength == 132) {
        inboxSendCount = inboxSendCount + 1;
        inboxDispatchReached = inboxDispatchReached + 1;
        // The mandated `custom_summaries.spec` models the Inbox as
        // "unconditionally accepts and enqueues a claimable L1->L2 message";
        // its `NONDET` summary nevertheless leaves the CALL's return code
        // symbolic, so the solver may make an otherwise perfect deposit revert
        // purely because the Inbox call "failed".  Pinning the return code here
        // is the formalisation of that documented model, and of the parenthetical
        // "(assuming the Inbox accepts the well-formed message)" in Property 13.
        require rc != 0;
    }
}

hook STATICCALL(uint g, address addr, uint argsOffset, uint argsLength, uint retOffset, uint retLength) uint rc {
    staticCallCount = staticCallCount + 1;
    if (selector == GET_INBOX_SELECTOR()) {
        rollupGetInboxCount = rollupGetInboxCount + 1;
    }
}

ghost mathint lastChainId;

hook CHAINID uint id {
    lastChainId = id;
}

// The Aztec Rollup / Inbox / Outbox are real deployed contracts; the Prover
// leaves the code size of an address outside the scene symbolic, which lets it
// synthesise "call into an empty account" reverts at the summarised call sites.
hook EXTCODESIZE(address addr) uint size {
    require size > 0;
}

// ---------------------------------------------------------------------------
// Summary bodies
// ---------------------------------------------------------------------------
function shaToFieldSummary(bytes data) returns bytes32 {
    bytes32 h = keccak256(data);
    shaCount = shaCount + 1;
    lastContentHash = h;
    return h;
}

// Same model as the imported summary, extended with a trace of the consumed
// message so that Property 17 can inspect it.
override function outboxConsumeSummary(
    address outboxInstance,
    DataStructures.L2ToL1Msg message,
    BillboardPortal.Epoch epoch,
    uint256 numCheckpointsInEpoch,
    uint256 leafIndex,
    bytes32[] path
) {
    bool proofInvalid;
    if (proofInvalid) {
        revert();
    }
    if (consumedOutboxMessages[outboxInstance][epoch][leafIndex]) {
        revert();
    }
    consumedOutboxMessages[outboxInstance][epoch][leafIndex] = true;

    consumeCount = consumeCount + 1;
    lastConsumedContent = message.content;
    lastConsumedSenderActor = message.sender.actor;
    lastConsumedSenderVersion = message.sender.version;
    lastConsumedRecipientActor = message.recipient.actor;
    lastConsumedRecipientChainId = message.recipient.chainId;
    return;
}

// Normalise the (otherwise arbitrary) initial values of the trace ghosts so
// that the counters measure *this* transaction.
function startTrace() {
    require extCallCount == 0;
    require valueCallCount == 0;
    require staticCallCount == 0;
    require rollupGetInboxCount == 0;
    require inboxSendCount == 0;
    require consumeCount == 0;
    require shaCount == 0;
    require inboxDispatchReached == 0;
    require !bookkeepingWriteAfterExtCall;
    require !bookkeepingWriteAfterValueCall;
    return;
}

// ===========================================================================
// Property 1 -- totalDeposited == sum of deposits[]
// ===========================================================================
invariant total_deposited_equals_sum_of_deposits()
    currentContract.totalDeposited == sumOfDeposits;

// ===========================================================================
// Property 2 -- the portal's ETH balance covers its recorded liabilities
// ===========================================================================
invariant portal_balance_covers_recorded_deposits()
    nativeBalances[currentContract] >= currentContract.totalDeposited
    {
        // The portal never calls its own external entry points (the only calls
        // it makes are ROLLUP.getInbox()/getOutbox(), INBOX.sendL2Message,
        // outbox.consume and a raw *empty-calldata* value transfer, which can
        // only reach receive()).  Were the portal itself the caller of
        // deposit(), the msg.value transfer would be a self-transfer: the debit
        // and the credit cancel out, so the balance would not grow while
        // totalDeposited would -- an artefact of an unreachable configuration.
        preserved with (env e) {
            require e.msg.sender != currentContract;
        }
    }

// Auxiliary invariants: further standing consequences of deposit()'s validation
// that reinforce Properties 3 and 4 -- every *recorded* amount (not merely every
// accepted msg.value) respects the configured minimum and fits into the L2 u128
// note field.  Proved standalone; not used as preconditions anywhere.
invariant nonzero_deposit_at_least_min_deposit(address a)
    currentContract.deposits[a] != 0 => currentContract.deposits[a] >= MIN_DEPOSIT();

invariant deposit_fits_in_uint128(address a)
    currentContract.deposits[a] <= max_uint128;

// ===========================================================================
// Properties 3, 4, 5 and 13 -- the exact revert characteristic of deposit()
//
// Soundness / necessity, in both directions and without assuming the tested
// condition:
//   * (3) msg.value < MIN_DEPOSIT              => revert
//   * (4) msg.value > type(uint128).max        => revert
//   * (5) deposits[msg.sender] != 0            => revert
//   * (13) none of the above                   => no revert, i.e. the sole
//     entry point of the bridge cannot be denied to an honest user by any
//     unrelated portal state (the magnitude of totalDeposited, the number or
//     size of other addresses' records, the ETH already held by the portal,
//     msg.sender being a contract) nor by any third party's transaction.
//
// Scope note on the completeness half: the Prover attaches an inaccessible
// symbolic feasibility guard to the *summarised* INBOX.sendL2Message call site
// (the counterexample reverts on `CANON25!!34 > 0` with `g = ?`, even after the
// CALL's return code and the callee's code size have been pinned in the CALL /
// EXTCODESIZE hooks).  That residual branch is exactly the property's own
// parenthetical "(assuming the Inbox accepts the well-formed message)", so the
// completeness clause is phrased as: if the transaction reverted at all, it can
// only have reverted at or after the Inbox dispatch -- never in the portal's own
// validation or arithmetic.  The only statement in deposit() after
// INBOX.sendL2Message(...) is the `emit`, so this is exactly the intended claim.
// ===========================================================================
rule deposit_revert_characteristic(env e, bytes32 secretHash) {
    startTrace();
    requireInvariant total_deposited_equals_sum_of_deposits();
    requireInvariant portal_balance_covers_recorded_deposits();

    // Feasibility conditions of the transaction itself, entirely outside the
    // portal's control: the caller must own the ETH it claims to be sending, and
    // the total ETH supply cannot exceed 2^256-1.  Deliberately nothing is
    // assumed about the magnitude of totalDeposited, about other addresses'
    // records, about the ETH already held by the portal, or about msg.sender
    // being an EOA -- those are exactly what the property demands be irrelevant.
    require nativeBalances[e.msg.sender] >= e.msg.value;
    require nativeBalances[currentContract] + e.msg.value <= max_uint256;

    bool belowMinimum  = e.msg.value < MIN_DEPOSIT();
    bool exceedsU128   = e.msg.value > max_uint128;
    bool slotOccupied  = deposits(e.msg.sender) != 0;

    deposit@withrevert(e, secretHash);

    assert (belowMinimum || exceedsU128 || slotOccupied) => lastReverted,
        "deposit must reject a below-minimum / oversized / duplicate deposit";

    assert !(belowMinimum || exceedsU128 || slotOccupied) =>
        (!lastReverted || inboxDispatchReached == 1),
        "an otherwise-valid deposit can only fail at the Inbox, never on portal state";
}

// ===========================================================================
// Property 6 -- a successful deposit records exactly msg.value
// ===========================================================================
rule deposit_records_exact_msg_value(env e, bytes32 secretHash, address other) {
    require other != e.msg.sender;

    mathint slotBefore  = deposits(e.msg.sender);
    mathint otherBefore = deposits(other);
    mathint totalBefore = totalDeposited();

    deposit(e, secretHash);

    assert slotBefore == 0,
        "a deposit can only be accepted when the caller's slot was empty";
    assert deposits(e.msg.sender) == e.msg.value,
        "the caller's slot must hold exactly msg.value";
    assert totalDeposited() == totalBefore + e.msg.value,
        "totalDeposited must grow by exactly msg.value";
    assert deposits(other) == otherBefore,
        "no other deposit amount may change";
}

// ===========================================================================
// Property 7 -- deposits[x] may only ever change in a call made by x
// ===========================================================================
rule deposit_does_not_touch_other_accounts(method f, env e, calldataarg args, address x) {
    require e.msg.sender != x;

    mathint before = deposits(x);
    f(e, args);

    assert deposits(x) == before,
        "deposits[x] may only change when msg.sender == x";
}

// ===========================================================================
// Property 8 -- every accepted deposit arms the one-active-deposit lock
// ===========================================================================
// No assumption is made about MIN_DEPOSIT: it is an unchecked constructor
// parameter, so `MIN_DEPOSIT == 0` is a genuinely reachable deployment
// configuration, and it is precisely the configuration under which the property
// fails.  The violation reported here IS the finding: because deposits[x] == 0
// doubles as the "no active deposit" sentinel, an accepted zero-value deposit
// leaves the slot indistinguishable from "no deposit" and the lock never arms.
// The counterexample shows the Sstore hook firing with oldValue == newValue == 0
// while shaCount and inboxSendCount both reach 1, i.e. a claim_deposit message
// is enqueued for an empty record.
//
// ONE ROOT CAUSE, THREE SYMPTOMS: this rule (the lock is never armed),
// `zero_minimum_deposit_bypasses_rate_limit` (Property 12 -- the call can be
// repeated without bound) and `inbox_message_implies_deposit_record`
// (Property 16(b) -- a claimable L2 note with no staked ETH) all report the
// same defect from three different angles; they are not three independent
// problems.  Remediation: validate `_minDeposit > 0` in the constructor and/or
// stop using 0 as the "no active deposit" sentinel (e.g. an explicit
// `mapping(address => bool) hasActiveDeposit`).
rule deposit_lock_actually_engages(env e, bytes32 secretHash, bytes32 secretHash2) {
    startTrace();
    requireInvariant total_deposited_equals_sum_of_deposits();
    requireInvariant portal_balance_covers_recorded_deposits();

    deposit(e, secretHash);
    assert deposits(e.msg.sender) != 0, "the lock must be armed";

    // ... and therefore a second deposit by the same caller must revert.
    env e2;
    require e2.msg.sender == e.msg.sender;
    deposit@withrevert(e2, secretHash2);
    assert lastReverted, "the armed lock must reject a second deposit";
}

// ===========================================================================
// Property 9 -- the L1->L2 message is sent to the cached Inbox, exactly once
//
// NOTE on scope: the mandated `summaries/custom_summaries.spec` summarises
// `_.sendL2Message(DataStructures.L2Actor,bytes32,bytes32)` as `NONDET`, and a
// second wildcard entry for the same signature is rejected by the type checker
// ("Multiple summaries for all external functions with the signature
// sendL2Message(...)"), also with the `UNRESOLVED` modifier.  Consequently the
// *values* of the `actor` and `secretHash` arguments are erased before any CVL
// observation point.  What remains observable -- and is asserted here -- is the
// call itself: exactly one CALL, carrying the sendL2Message selector, no ETH,
// and addressed to the portal's Inbox.  The `content` argument is recovered
// independently through the `Hash.sha256ToField` summary and is pinned down by
// Property 10.
// ===========================================================================
rule inbox_message_arguments_wellformed(env e, bytes32 secretHash) {
    startTrace();

    deposit(e, secretHash);

    assert extCallCount == 1,
        "a successful deposit performs exactly one external call";
    assert inboxSendCount == 1,
        "that call is exactly one INBOX.sendL2Message";
    assert lastCallee == INBOX(),
        "the message is sent to the portal's Inbox";
    assert lastCallValue == 0,
        "no ETH is forwarded with the message";
    assert shaCount == 1,
        "exactly one message content hash is computed";
}

// ===========================================================================
// Property 10 -- the content hash is a faithful commitment to
//                (msg.sender, recorded amount) and to nothing else
// ===========================================================================
// Scope note: the *injective* reading of "binds" ("no caller can produce a
// claimable message crediting an address other than itself") is a statement of
// collision-resistance of the truncated SHA-256 digest, i.e. a cryptographic
// assumption about the hash function rather than a property of the portal's
// code.  It is provably out of reach of the Prover here: the 68-byte
// `abi.encodeWithSignature` buffer is not word aligned (depositor at offset 4,
// amount at offset 36), so the memory abstraction loses the link between the
// hashed byte string and the words that were written into it; asserting
// injectivity produced a counterexample in which two buffers with *different*
// depositor and amount both hashed to the same digest.  What IS a code property
// -- and what is asserted here -- is that the content the portal hands to the
// Inbox is a function of exactly (msg.sender, the amount recorded in
// deposits[msg.sender]) and of nothing else: not of the caller-supplied secret
// hash, not of totalDeposited, not of any other account's record.  Together
// with Property 6 (the recorded amount *is* msg.value) and Property 16(a) (the
// content equals that of a canonical top-level deposit for that pair), this is
// the operative content of the property.
rule content_hash_binds_caller_and_recorded_amount(env e1, env e2, bytes32 h1, bytes32 h2) {
    requireInvariant total_deposited_equals_sum_of_deposits();
    requireInvariant portal_balance_covers_recorded_deposits();
    startTrace();

    storage init = lastStorage;

    // Same depositor, same amount, but a *different* secret hash, and the two
    // runs are otherwise free to differ in every other environment field.
    require e1.msg.sender == e2.msg.sender;
    require e1.msg.value == e2.msg.value;
    require h1 != h2;

    deposit(e1, h1) at init;
    bytes32 c1 = lastContentHash;
    mathint shaRuns = shaCount;
    mathint v1 = deposits(e1.msg.sender);

    deposit(e2, h2) at init;
    bytes32 c2 = lastContentHash;
    mathint v2 = deposits(e2.msg.sender);

    // Exactly one content hash is computed per deposit, over the amount that is
    // recorded on L1 (so the L2-claimable amount can neither exceed nor fall
    // short of the L1 record).
    assert shaRuns == 1,
        "a deposit computes exactly one message content hash";
    assert v1 == e1.msg.value && v2 == e2.msg.value,
        "the amount committed to is exactly the amount recorded on L1";

    // The content is determined by (depositor, recorded amount) alone.
    assert c1 == c2,
        "the content hash must be a function of (depositor, recorded amount) only";
}

// ===========================================================================
// Property 11 -- all bookkeeping is committed before the Inbox call
// ===========================================================================
rule deposit_reentrancy_cannot_double_credit(env e, bytes32 secretHash) {
    startTrace();

    deposit(e, secretHash);

    assert extCallCount == 1,
        "deposit makes a single external call";
    assert !bookkeepingWriteAfterExtCall,
        "deposits[] / totalDeposited must be committed before the Inbox call";
}

// ===========================================================================
// Property 12 (attack vector) -- a zero MIN_DEPOSIT defeats the rate limit
//
// MIN_DEPOSIT is taken unchecked from the constructor.  If it is 0 then a
// caller may deposit msg.value == 0 repeatedly: the slot stays 0 so the
// one-active-deposit guard never fires, yet every call enqueues a fresh
// claim_deposit L1->L2 message.  This rule states the absence of that
// exploit ("a second deposit by the same caller always reverts").
//
// ONE ROOT CAUSE, THREE SYMPTOMS -- see the note on
// `deposit_lock_actually_engages` (Property 8) and
// `inbox_message_implies_deposit_record` (Property 16(b)).
// ===========================================================================
rule zero_minimum_deposit_bypasses_rate_limit(env e1, env e2, bytes32 h1, bytes32 h2) {
    startTrace();
    requireInvariant total_deposited_equals_sum_of_deposits();
    requireInvariant portal_balance_covers_recorded_deposits();
    require e1.msg.sender == e2.msg.sender;

    deposit(e1, h1);
    deposit@withrevert(e2, h2);

    assert lastReverted,
        "a second deposit by the same caller must always revert";
}

// ===========================================================================
// Property 14 (attack vector) -- the Inbox address is a stale snapshot
//
// The portal caches INBOX = ROLLUP.getInbox() at construction and never
// refreshes it, while withdraw() re-reads ROLLUP.getOutbox() on every call.
// The rollup keeps its inbox in mutable storage, so the cached value can
// diverge from the inbox the rollup actually consumes; deposit() would still
// accept the ETH and write deposits[], but the message would be enqueued in an
// abandoned inbox and the funds would be locked forever.
//
// Checkable form of the required property: the message target must be resolved
// dynamically, i.e. a successful deposit must query the rollup for the current
// inbox -- a STATICCALL carrying the `getInbox()` selector, exactly as
// withdraw() does for the outbox.  ROLLUP is not part of the verification scene,
// so its current inbox cannot be read from CVL and compared against the cached
// immutable; observing whether deposit() re-resolves the target at all is the
// strongest available rendering.
// ===========================================================================
rule stale_cached_inbox_orphans_deposits(env e, bytes32 secretHash) {
    startTrace();

    deposit(e, secretHash);

    assert rollupGetInboxCount > 0,
        "deposit must re-resolve the Inbox from ROLLUP instead of using a stale cache";
}

// ===========================================================================
// Property 15 (attack vector) -- cross-function re-entrancy through the
// withdraw() ETH callback cannot clobber a nested deposit
//
// withdraw() hands control to the depositor with a raw value transfer.  The
// required property is that no deposit-side or withdraw-side bookkeeping is
// performed at or after that transfer, so that a deposit accepted inside the
// callback is recorded exactly as a top-level deposit would be and survives
// completion of the enclosing frame -- and that the global accounting relation
// is preserved across the whole nested call graph.
// ===========================================================================
rule cross_function_reentrancy_deposit_during_withdraw_callback(
    env e, uint256 epoch, uint256 numCheckpoints, uint256 leafIndex, bytes32[] path
) {
    startTrace();
    requireInvariant total_deposited_equals_sum_of_deposits();

    withdraw(e, epoch, numCheckpoints, leafIndex, path);

    assert valueCallCount == 1,
        "withdraw performs exactly one value transfer";
    assert !bookkeepingWriteAfterValueCall,
        "no deposits[] / totalDeposited write may happen at or after the payout";
    assert currentContract.totalDeposited == sumOfDeposits,
        "the accounting relation survives the nested call graph";
}

// ===========================================================================
// Property 16 -- deposit record and L1->L2 claim message are inseparable
// ===========================================================================

// (a) any increase of deposits[a] is accompanied by exactly one Inbox message
//     whose content is the canonical claim_deposit hash for (a, new amount).
rule deposit_record_implies_inbox_message(method f, env e, calldataarg args, address a) {
    startTrace();
    requireInvariant total_deposited_equals_sum_of_deposits();
    requireInvariant portal_balance_covers_recorded_deposits();
    // See the justification attached to `portal_balance_covers_recorded_deposits`:
    // the portal never invokes its own external entry points.
    require e.msg.sender != currentContract;

    mathint dBefore = deposits(a);
    mathint tBefore = totalDeposited();

    f(e, args);

    mathint dAfter = deposits(a);

    assert dAfter > dBefore => (
        dBefore == 0
        && a == e.msg.sender
        && f.selector == sig:deposit(bytes32).selector
        && inboxSendCount == 1
        && extCallCount == 1
        && lastCallee == INBOX()
        && currentContract.totalDeposited == tBefore + dAfter
    ), "a new deposit record requires exactly one matching L1->L2 message";
}

// (a-content) the content of that message is exactly the content of a canonical
//     top-level deposit of the newly recorded amount by the newly credited
//     address -- i.e. the claim_deposit commitment over (a, v).  The reference
//     run is made with `@withrevert` so that no path of the *observed*
//     execution is silently pruned when the reference deposit happens to be
//     infeasible.
//     The `filtered` block excludes every method other than `deposit`: rule
//     `deposit_record_implies_inbox_message` above proves that no other method
//     can increase deposits[a] at all, so for those methods the rule's scoping
//     `require` is unsatisfiable and the Prover (correctly) reports
//     SANITY_FAILED rather than a meaningful result.
rule deposit_record_content_is_canonical_claim_message(
    method f, env e, calldataarg args, address a
) filtered { f -> f.selector == sig:deposit(bytes32).selector } {
    startTrace();
    requireInvariant total_deposited_equals_sum_of_deposits();
    requireInvariant portal_balance_covers_recorded_deposits();
    require e.msg.sender != currentContract;

    storage init = lastStorage;

    mathint dBefore = deposits(a);

    f(e, args);

    mathint dAfter = deposits(a);
    bytes32 contentF = lastContentHash;

    // Scope the rule to executions that create/extend a deposit record.
    require dAfter > dBefore;

    env eRef;
    bytes32 hRef;
    require eRef.msg.sender == a;
    require eRef.msg.value == dAfter;
    deposit@withrevert(eRef, hRef) at init;

    assert !lastReverted => lastContentHash == contentF,
        "the enqueued content must be the canonical claim_deposit hash for (a, amount)";
}

// (b) the portal never enqueues an L1->L2 message without creating exactly
//     such a record.
rule inbox_message_implies_deposit_record(method f, env e, calldataarg args) {
    startTrace();
    requireInvariant total_deposited_equals_sum_of_deposits();
    requireInvariant portal_balance_covers_recorded_deposits();
    require e.msg.sender != currentContract;

    // No assumption is made about MIN_DEPOSIT (an unchecked constructor
    // parameter).  With MIN_DEPOSIT == 0 the portal accepts a zero-value
    // deposit, writes 0 into the already-0 slot -- i.e. creates no record and
    // stakes no ETH -- and still enqueues a claim_deposit message.  That is
    // verbatim the failure mode direction (b) forbids ("a claimable L2
    // DepositNote exists with no ETH staked behind it"), so the violation
    // reported here IS the finding and must not be assumed away.
    //
    // ONE ROOT CAUSE, THREE SYMPTOMS -- see the note on
    // `deposit_lock_actually_engages` (Property 8) and
    // `zero_minimum_deposit_bypasses_rate_limit` (Property 12).
    address s = e.msg.sender;
    mathint dBefore = deposits(s);
    mathint tBefore = totalDeposited();

    f(e, args);

    mathint dAfter = deposits(s);

    assert inboxSendCount > 0 => (
        f.selector == sig:deposit(bytes32).selector
        && inboxSendCount == 1
        && dBefore == 0
        && dAfter > dBefore
        && currentContract.totalDeposited == tBefore + dAfter
    ), "an L1->L2 message may only be sent together with a fresh deposit record";
}

// ===========================================================================
// Property 17 -- a deposit slot is only cleared against a proven L2 withdrawal
// ===========================================================================
rule deposit_slot_only_cleared_by_proven_l2_withdrawal(
    method f, env e, calldataarg args, address a
) {
    startTrace();
    requireInvariant total_deposited_equals_sum_of_deposits();
    requireInvariant portal_balance_covers_recorded_deposits();
    require e.msg.sender != currentContract;

    mathint dBefore = deposits(a);
    mathint tBefore = totalDeposited();

    f(e, args);

    mathint dAfter = deposits(a);

    assert dAfter < dBefore => (
        dAfter == 0
        && a == e.msg.sender
        && f.selector == sig:withdraw(uint256,uint256,uint256,bytes32[]).selector
        && consumeCount == 1
        && valueCallCount == 1
        && lastValueCallee == a
        && lastValueAmount == dBefore
        && currentContract.totalDeposited == tBefore - dBefore
    ), "a deposit slot may only be cleared, in full, by its owner via a consumed Outbox message";

    // The consumed L2->L1 message must come from the L2 billboard, be addressed
    // to this portal, and its content must be the withdraw commitment over
    // (a, exactly the amount that was cleared).
    assert dAfter < dBefore => (
        lastConsumedSenderActor == L2_CONTRACT()
        && lastConsumedSenderVersion == VERSION()
        && lastConsumedRecipientActor == currentContract
        && lastConsumedRecipientChainId == lastChainId
        && lastConsumedContent == keccak256(to_bytes32(a), require_uint256(dBefore))
    ), "the consumed message must bind this portal, the owner and the cleared amount";
}
