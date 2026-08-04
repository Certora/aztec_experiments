// Specification for BillboardPortal storage/solvency invariants.
//
// Imports mandated by the task setup:
//   * base summaries (auto-generated)
//   * protocol specific summaries (Rollup / Inbox / Outbox modelling)
import "summaries/BillboardPortal_base_summaries.spec";
import "summaries/custom_summaries.spec";

methods {
    function MIN_DEPOSIT() external returns (uint256) envfree;

    // ------------------------------------------------------------------
    // The portal's calls into the Aztec protocol (`ROLLUP.getInbox()` /
    // `getOutbox()`, `INBOX.sendL2Message(...)`, `outbox.consume(...)`) are
    // already modelled by the imported `custom_summaries.spec`. The one
    // remaining unresolved call site is
    //   `msg.sender.call{value: amount}("")` in `withdraw`
    // -- a raw call with *empty* calldata to a completely arbitrary address.
    // Left to the default AUTO summary it havocs all non-persistent ghost
    // state (in particular `sumOfDeposits`), which makes Property 1
    // unprovable for reasons unrelated to the code.
    //
    // We instead dispatch to the portal's own externally callable entry
    // points, so that a callee which *re-enters* BillboardPortal (the only
    // way an external contract can legitimately modify the portal's
    // storage) is faithfully modelled -- reentrancy is NOT swept under the
    // rug. Every other callee is modelled with `NONDET`: this is sound for
    // the four properties at hand, because they only mention the portal's
    // own `deposits` / `totalDeposited` / native balance, and by the EVM's
    // storage isolation an unknown external contract cannot write the
    // portal's storage except by re-entering through its public API (which
    // the dispatch list above already covers). `receive()` has an empty
    // body, so `NONDET` is in fact an exact model of the ETH-forwarding
    // call landing in a plain EOA/receive-only recipient.
    unresolved external in _._ => DISPATCH [
        _.deposit(bytes32),
        _.withdraw(uint256, uint256, uint256, bytes32[])
    ] default NONDET;
}

// The upper bound enforced at deposit time (`msg.value <= type(uint128).max`).
definition MAX_DEPOSIT_AMOUNT() returns mathint = max_uint128;

//-----------------------------------------------------------------------------
// Ghost tracking the sum of all entries of the `deposits` mapping.
//-----------------------------------------------------------------------------
ghost mathint sumOfDeposits {
    init_state axiom sumOfDeposits == 0;
}

hook Sstore deposits[KEY address a] uint256 newValue (uint256 oldValue) {
    sumOfDeposits = sumOfDeposits - oldValue + newValue;
}

//-----------------------------------------------------------------------------
// Property 1: totalDeposited == sum over all a of deposits[a]
//-----------------------------------------------------------------------------
invariant total_deposited_equals_sum_of_deposits()
    currentContract.totalDeposited == sumOfDeposits;

//-----------------------------------------------------------------------------
// Property 2: any recorded (non-zero) deposit respects the minimum threshold
//-----------------------------------------------------------------------------
invariant nonzero_deposit_at_least_min_deposit(address a)
    currentContract.deposits[a] != 0 => currentContract.deposits[a] >= MIN_DEPOSIT();

//-----------------------------------------------------------------------------
// Property 3: every recorded deposit fits in 128 bits
//-----------------------------------------------------------------------------
invariant deposit_fits_in_uint128(address a)
    currentContract.deposits[a] <= MAX_DEPOSIT_AMOUNT();

//-----------------------------------------------------------------------------
// Property 4: the portal's ETH balance covers its recorded liabilities
//-----------------------------------------------------------------------------
invariant portal_solvent_wrt_total_deposited()
    nativeBalances[currentContract] >= currentContract.totalDeposited
    {
        // Justification for excluding `msg.sender == currentContract`:
        // if the portal were the caller of `deposit`, the `msg.value`
        // transfer would be a self-transfer (debit and credit cancel), so
        // the ETH balance would not grow while `totalDeposited` would --
        // an accounting artefact of an unreachable actor configuration.
        // BillboardPortal never calls any of its own external functions:
        // the only calls it ever makes are `INBOX.sendL2Message(...)`,
        // `ROLLUP.getInbox()/getOutbox()`, `outbox.consume(...)` and the
        // raw `msg.sender.call{value: amount}("")` in `withdraw`, which
        // carries *empty* calldata and therefore can only reach
        // `receive()` (which touches no state).
        preserved with (env e) {
            require e.msg.sender != currentContract;
        }
    }
