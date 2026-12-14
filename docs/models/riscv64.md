# RISC-V model

The `RV64GC` scalar execution semantics and LP64D ABI contracts used to verify `lantern` RISC-V assembly on Linux.

## Source

- Model: [bitminetech/sail-riscv-lean@4eacee5d](https://github.com/bitminetech/sail-riscv-lean/tree/4eacee5d3dc791a4bf4a20696ee5a147db922409) and [rems-project/lean-sail@e4745c82](https://github.com/rems-project/lean-sail/tree/e4745c82fe329f162700020dcd31da6b342473b9) (`lean/Models/LanternModels/RISCV64.lean`, `lean/Proofs/LanternProofs/RISCV64/Contract.lean`).
- Used by: `equal` proofs on `linux-riscv64`.

## Assumptions

- Scalar RV64IMC instruction semantics and decoding (`LeanRV64D`, specialized via `Lantern.Models.RISCV64.executeScalar`): trusted (`sail-riscv-lean`).
- Scalar board CSR profile and Linux process correspondence: trusted.
- Linked ELF bytes (including `R_RISCV_RELAX` resolved instruction words) match the Lean image: checked by built-code artifact scripts.
