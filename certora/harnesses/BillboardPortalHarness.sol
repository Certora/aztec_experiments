// SPDX-License-Identifier: Apache-2.0
pragma solidity >=0.8.27;

import "billboard/portal/src/BillboardPortal.sol";

contract BillboardPortalHarness is BillboardPortal {
    constructor(address _rollup, bytes32 _l2Contract, uint256 _version, uint256 _minDeposit)
        BillboardPortal(_rollup, _l2Contract, _version, _minDeposit)
    {}
}
