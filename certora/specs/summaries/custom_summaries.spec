// Summarization spec for BillboardPortal's interactions with external Aztec
// protocol actors: the Rollup registry, the Inbox (L1->L2 messaging), and the
// Outbox (L2->L1 messaging).

// ---------------------------------------------------------------------------
// Ghost state backing the Outbox `consume` summary.
//
// The real Outbox guarantees that a given L2->L1 message leaf (identified by
// the (contract instance, epoch, leafIndex) triple) can be consumed at most
// once; a second attempt to consume the same leaf must revert. We track this
// with a ghost mapping keyed on the specific Outbox contract instance (via
// `calledContract`, since the summary is a wildcard) together with the epoch
// and leaf index of the message.
// ---------------------------------------------------------------------------
ghost mapping(address => mapping(BillboardPortal.Epoch => mapping(uint256 => bool))) consumedOutboxMessages;

// Custom summary body for IOutbox.consume(...).
//
// Models:
//   - Reverting whenever the leaf is missing or the Merkle proof / content
//     hash does not match (an unconstrained nondeterministic condition,
//     since we do not model the Merkle tree contents here).
//   - Reverting if this exact message (identified by the Outbox instance,
//     epoch, and leaf index) has already been consumed.
//   - Otherwise, atomically marking the message as consumed so that it can
//     never be consumed again.
function outboxConsumeSummary(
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
}

methods {
    // --- Aztec Rollup (IRollup) ---------------------------------------
    // Simple registry/router: deterministically returns the current
    // Inbox/Outbox address for a given rollup instance. getInbox() is only
    // ever queried once (at BillboardPortal construction); getOutbox() is
    // queried fresh on every withdraw(). Neither depends on any other
    // Rollup state, so a per-callee-constant summary is a faithful model.
    function _.getInbox() external => PER_CALLEE_CONSTANT;
    function _.getOutbox() external => PER_CALLEE_CONSTANT;

    // --- Aztec Inbox (IInbox) ------------------------------------------
    // Unconditionally accepts and enqueues a claimable L1->L2 message;
    // BillboardPortal treats this as an always-successful side-effecting
    // call and never relies on the returned (key, index) pair for its own
    // correctness (they are only surfaced via the Deposited event).
    function _.sendL2Message(DataStructures.L2Actor, bytes32, bytes32) external => NONDET;

    // --- Aztec Outbox (IOutbox) -----------------------------------------
    // Verifies a Merkle inclusion proof of the L2->L1 message and enforces
    // one-time consumption; see outboxConsumeSummary above.
    function _.consume(DataStructures.L2ToL1Msg message, BillboardPortal.Epoch epoch, uint256 numCheckpointsInEpoch, uint256 leafIndex, bytes32[] path) external =>
        outboxConsumeSummary(calledContract, message, epoch, numCheckpointsInEpoch, leafIndex, path) expect void;
}
