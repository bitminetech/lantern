import LanternProofs.AttestationScore.Backend
import LanternProofs.ARM64.AttestationScore.Frame

namespace Lantern.ARM64.AttestationScore

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.AttestationScore
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p h pos n x y : Nat}

private theorem memPC (s : State) (v : BitVec 64) : (s.setPC v).mem = s.mem := rfl

theorem blockCarry (ha : admitted e m a) (_he : Entry m a) :
    ∀ {s i n w}, i+n+1 = a.validators → ¬ subtotal w + balance m a i < cap → (backend e m a).carry i n w s →
    ∃ t, (backend e m a).nextV i n (w+balance m a i) t ∧ (backend e m a).segment s t (ticksCarry .arm64) := by
  intro s i n w hi hc hs
  let s284 := s
  obtain ⟨h284,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,mem⟩ := hs

  have over : ¬ w + balance m a i < cap := by
    have := Nat.mod_le w cap
    unfold subtotal at hc
    omega
  have mark : addr (packed (n+1) w) ||| addr 1 = addr (packed (n+1) (w+balance m a i)) := by
    rw [← BitVec.ofNat_or]
    apply congrArg addr
    unfold packed
    rw [ite_eq_right over]
    have bit (v : Nat) : (v ||| 1) % 2 = 1 := Nat.or_mod_two_eq_one.mpr (Or.inr rfl)
    have high (v : Nat) : (v ||| 1) / 2 = v / 2 := by rw [Nat.or_div_two];simp
    let k := if w < cap then 0 else 1
    have small : k ≤ 1 := by unfold k;split <;> omega
    have parity := bit ((n+1)*2+k)
    have top := high ((n+1)*2+k)
    unfold k at parity top
    omega
  obtain ⟨s288,h288,p284,v284,k284,m284⟩ := register ha h284 (by decide) (show (ops e a)[71]! = .logicalImm .W64 .ORR (r 10) (r 10) 0x1 from rfl) rfl rfl
    10 (by decide) (addr (packed (n+1) (w+balance m a i))) (by rw [← mark,← arg5];simp [Program.evalInst,execInstWithSvc,State.readReg,State.writeReg,evalLogical] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h284.pc,h284.sp,rfl,rfl⟩)
  exact ⟨s288,⟨h288,
      ((k284 1 (by decide) (by decide)).trans arg0),
      ((k284 2 (by decide) (by decide)).trans arg1),
      ((k284 3 (by decide) (by decide)).trans arg2),
      ((k284 8 (by decide) (by decide)).trans arg3),
      ((k284 9 (by decide) (by decide)).trans arg4),
      v284,
      ((k284 11 (by decide) (by decide)).trans arg6),
      ((k284 12 (by decide) (by decide)).trans arg7),
      ((k284 13 (by decide) (by decide)).trans arg8),
      (congrArg (fun b : Arm64.Memory => b.read8) m284).trans mem⟩,
    p284⟩

end Lantern.ARM64.AttestationScore
