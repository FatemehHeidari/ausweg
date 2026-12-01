// SPDX-License-Identifier: MIT
pragma solidity ^0.8.0;

import {ERC20} from "solmate/tokens/ERC20.sol";
import {ERC4626} from "solmate/tokens/ERC4626.sol";

/// SolmateVault with the constructor of Concrete's ProtectStrategy (pilot 1):
/// four addresses besides the asset, each a holder ausweg's invariant counts.
/// One local variable per holder's balance put the invariant past what solc
/// reaches without via-IR.
contract ManyHoldersVault is ERC4626 {
    address public feeRecipient;
    address public owner;
    address public claimRouter;
    address public vault;

    constructor(ERC20 baseAsset_, address feeRecipient_, address owner_, address claimRouter_, address vault_)
        ERC4626(baseAsset_, "Many Holders Vault", "mhTKN")
    {
        feeRecipient = feeRecipient_;
        owner = owner_;
        claimRouter = claimRouter_;
        vault = vault_;
    }

    function totalAssets() public view override returns (uint256) {
        return asset.balanceOf(address(this));
    }
}
