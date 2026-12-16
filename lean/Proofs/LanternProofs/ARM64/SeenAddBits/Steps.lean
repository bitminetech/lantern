import LanternProofs.ARM64.SeenAddBits.Program

namespace Lantern.ARM64.SeenAddBits

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SeenAddBits
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6144
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State} {k i j n v : Nat}
  {h t : Lantern.Reference.Address}

theorem subStep (p : Program) (s : State) (dst n : Nat) (lt : n < 4096) :
    p.evalInst (immOp .SUB dst dst (BitVec.ofNat 12 n)) s =
      (put s dst (get s dst - addr n)).advancePC := by
  have hh : (BitVec.ofNat 12 n).zeroExtend 64 = addr n := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofNat,Nat.mod_eq_of_lt lt,Nat.mod_eq_of_lt (by omega : n < 2^64)]
  simp [Program.evalInst,immOp,execInstWithSvc,evalAddSub,hh,State.writeReg,subResult] <;> rfl

theorem At.cmp (h : At e a s j) (x y : BitVec 64) :
    At e a (s.setPState (AddWithCarry64 x (~~~y) true).2).advancePC (j+1) := by
  refine ⟨advancePcAt (s := s.setPState _) h.pc,h.code,h.run,h.sp,h.fp,?_,h.read,h.write⟩
  intro n l u
  simp only [getNext,getPS,h.saved _ l u]



def Path (e : Env) (s t : State) (log : List Event) :=
  ∀ f l, DWalk e.prog e.mkEvent 0 t f l → DWalk e.prog e.mkEvent 0 s f (log ++ l)

end Lantern.ARM64.SeenAddBits
