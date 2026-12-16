import LanternProofs.ARM64.SeenAddBlock.Steps

namespace Lantern.Proofs.ARM64.SeenAddBlock

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SeenAddBlock Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

set_option linter.unusedSimpArgs false

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State}

theorem readOriginal (v : Admit e m a) (hm : FrameMemory e m s.mem) (p : Nat) (fit : Fits p 8)
    (rd : ∀ x, Within p 8 x → Readable a x) :
    s.mem.canRead (addr p) 8 = true ∧ s.mem.read64 (addr p) = addr (u64At m p) := by
  constructor
  · apply canRead8_of_canRead1
    intro j hj
    exact hm.readPerm _ (v.entry.readPerm _ (rd _ (by rw [← BitVec.ofNat_add];exact within_addr fit hj)))
  · apply BitVec.eq_of_toNat_eq
    rw [read64_toNat_eq_u64At s.mem s.mem.read8 (fun _ => rfl),RootLookup.word]
    apply GetMaxPayloadGasLimit.u64At_congr
    intro j hj
    apply hm.preserved
    intro hs
    exact (v.entry.stackApart _ hs).2.1 (rd _ (within_addr fit hj))

theorem readSaved (v : Admit e m a) (hm : FrameMemory e m s.mem)
    (k : Nat) (hk : k + 8 ≤ 112) :
    s.mem.canRead (addr (frameBase e a + k)) 8 = true := slotCanRead v hm hk

end Lantern.Proofs.ARM64.SeenAddBlock
