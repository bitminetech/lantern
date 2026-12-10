# ARM64 model

The `Armv8.0-A` instruction semantics and AAPCS64 / native OS ABI contracts used to verify `lantern` ARM64 assembly.

## Source

- Model: [google-deepmind/code-verification@b0f729ac](https://github.com/google-deepmind/code-verification/tree/b0f729accbc21a0413e7ca4e1da43fa45b5f2e1b/arm64-semantics) (`lean/Imports/arm64/arm64-semantics/`, `lean/Models/LanternModels/ARM64.lean`, `lean/Proofs/LanternProofs/ARM64/Contract.lean`).
- Used by: `equal` proofs on `linux-arm64`, `windows-arm64`, and `macos-arm64`.

## Assumptions

- Instruction semantics and decoder (`Arm64.Trusted.ISA.Semantics`): trusted (`arm64-semantics`).
- Built object words and relocated `BL` targets match the Lean image across Linux, Windows, and macOS: checked by built-code artifact scripts.
- `X18` is never modified by core code and `X29` frame chains are preserved (`Returned`): proved per function.
