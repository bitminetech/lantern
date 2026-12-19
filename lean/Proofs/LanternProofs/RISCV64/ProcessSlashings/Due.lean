import LanternProofs.SlashingPenaltyAgreement
import LanternProofs.RISCV64.ProcessSlashings.CpuLemmas

noncomputable section
namespace Lantern.Proofs.RISCV64.ProcessSlashings

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProcessSlashings
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ProcessSlashings

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Mode}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {acc : Nat} {xs : Array UInt64}
def dueLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    rwEvent e 280 false (record a idx+120) 8,
    quiet e 284]


theorem runDue (ha : admitted e m a) (he : Entry m a)
    (load : u64At s.mem (record a idx+120) = withdraw a idx)
    (hi : idx < a.validators)
    (h : Ready e a.mode 280 u s)
    (keep : Held e s)
    (g13 : s.reg 13 = addr (a.out))
    (g11 : s.reg 11 = addr (record a idx))
    (g14 : s.reg 14 = addr (a.validators - idx))
    (g10 : s.reg 10 = addr (due a))
    (g15 : s.reg 15 = addr (cell a idx))
    (g16 : s.reg 16 = addr (rate a))
    (g17 : s.reg 17 = addr (divisor a))
    (g28 : s.reg 28 = addr (1000000000)) :
    ∃ v t, Ready e a.mode (if withdraw a idx ≠ due a then 348 else 288) v t ∧
      Segment e u s v t (dueLog e a idx) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 11 = addr (record a idx) ∧
      t.reg 14 = addr (a.validators - idx) ∧
      t.reg 10 = addr (due a) ∧
      t.reg 15 = addr (cell a idx) ∧
      t.reg 16 = addr (rate a) ∧
      t.reg 17 = addr (divisor a) ∧
      t.reg 28 = addr (1000000000) := by
  let s280 := s
  have h280 : Ready e a.mode 280 u s280 := h
  have k280 : Held e s280 := keep
  have b280 : s280.mem = s.mem := rfl
  obtain ⟨u284,s284,h284,p280,z280⟩ := load8 h280 (by decide) (by decide)
    5 (by decide) 11 120 (by generalize a.mode = pr; cases pr <;> decide) (decode280 a.mode _ h280.board) (record a idx+120) (itemSpan he hi (off:=120) (by decide) (by decide)).fit (itemSpan he hi (off:=120) (by decide) (by decide)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((itemSpan he hi (off:=120) (by decide) (by decide)).rd q hq))
    (by rw [g11];apply plusAddr (y:=120);omega)
  have x280 : s284.reg 5 = addr (withdraw a idx) :=
    z280.value.trans (congrArg addr (show readLE s280.mem (record a idx+120) 8 = withdraw a idx from by rw [b280];exact load))
  have m280 := z280.mem
  have k284 := k280.put z280 (by unfold Guard;decide)
  have b284 : s284.mem = s.mem := by rw [m280]
  obtain ⟨u288,s288,h288,p284,m284,r284⟩ := jump284 h284 (withdraw a idx ≠ due a) (by rw [x280,z280.other 10 (by decide),g10];exact not_congr (sameAddr (GetEligibleValidatorIndices.item (registry a) idx).withdrawableEpoch.toNat_lt (dueLt a)))
  have k288 : Held e s288 := fun d hd ne => (r284 _).trans (k284 d hd ne)
  have b288 : s288.mem = s.mem := by rw [m284];exact b284
  exact ⟨_,
    _,
    h288,
    (p280.join p284),
    b288,
    k288,
    (by rw [r284 13, z280.other 13 (by decide), g13]),
    (by rw [r284 11, z280.other 11 (by decide), g11]),
    (by rw [r284 14, z280.other 14 (by decide), g14]),
    (by rw [r284 10, z280.other 10 (by decide), g10]),
    (by rw [r284 15, z280.other 15 (by decide), g15]),
    (by rw [r284 16, z280.other 16 (by decide), g16]),
    (by rw [r284 17, z280.other 17 (by decide), g17]),
    (by rw [r284 28, z280.other 28 (by decide), g28])⟩

end Lantern.Proofs.RISCV64.ProcessSlashings
