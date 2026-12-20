import LanternProofs.RISCV64.StoreJustifiedCheckpointState.Program
import LanternProofs.AttestationScore.Backend
import LanternProofs.RISCV64.AttestationScore.Frame

noncomputable section
namespace Lantern.Proofs.RISCV64.AttestationScore

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.AttestationScore
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)

variable {e : Env} {s t : Final} {m : Lantern.Reference.Memory} {a : Args}

theorem blockCarry (_ha : admitted e m a) (_he : Entry m a) :
    ∀ {s i n w}, i+n+1 = a.validators → ¬ subtotal w + balance m a i < cap → (backend e m a).carry i n w s →
    ∃ t, (backend e m a).nextV i n (w+balance m a i) t ∧ (backend e m a).segment s t (ticksCarry .riscv64) := by
  intro s i n w hi hc hs
  let s244 := s.cpu
  let u244 := s.sail
  obtain ⟨h244,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,arg10,arg11,mem⟩ := hs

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
  obtain ⟨u248,s248,h248,p244,v244,k244,m244⟩ := writeReg h244 (by decide) (by decide) (.Make_instruction_I (.ITYPE (1,.Regidx 16,.Regidx 16,.ORI))) (wide244 _) (decode244 _ _ h244.ready.board)
    (StoreJustifiedCheckpointState.retireOri _ _ h244.ready.agree h244.ready.board 16 16 1) rfl 16 (by decide) (addr (packed (n+1) (w+balance m a i))) (by change cpuPut (cpuAdvance s244 4) 16 (s244.reg 16 ||| addr 1) = _;rw [arg5,mark]) rfl
  exact ⟨⟨u248,s248⟩,⟨h248,
      ((k244 11 (by decide)).trans arg0),
      ((k244 12 (by decide)).trans arg1),
      ((k244 13 (by decide)).trans arg2),
      ((k244 14 (by decide)).trans arg3),
      ((k244 15 (by decide)).trans arg4),
      v244,
      ((k244 17 (by decide)).trans arg6),
      ((k244 5 (by decide)).trans arg7),
      ((k244 6 (by decide)).trans arg8),
      ((k244 7 (by decide)).trans arg9),
      ((k244 28 (by decide)).trans arg10),
      ((k244 29 (by decide)).trans arg11),
      (m244).trans mem⟩,
    p244⟩

end Lantern.Proofs.RISCV64.AttestationScore
