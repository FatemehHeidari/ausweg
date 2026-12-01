// SPDX-License-Identifier: MIT
pragma solidity ^0.8.0;

import {ERC20} from "solmate/tokens/ERC20.sol";
import {ERC4626} from "solmate/tokens/ERC4626.sol";

/// SolmateVault with the constructor of LoopFi's StakingLPEth (pilot 1): the
/// asset comes in as a plain address whose name says nothing of tokens, so
/// ausweg finds it by deploying the vault and asking asset().
contract PoolVault is ERC4626 {
    constructor(address _liquidityPool, string memory _name, string memory _symbol)
        ERC4626(ERC20(_liquidityPool), _name, _symbol)
    {}

    function totalAssets() public view override returns (uint256) {
        return asset.balanceOf(address(this));
    }
}
