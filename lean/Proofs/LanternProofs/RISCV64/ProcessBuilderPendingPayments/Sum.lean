import LanternProofs.BuilderPaymentsArithmetic
import LanternProofs.BuilderPaymentsRotation
import LanternProofs.RISCV64.ProcessBuilderPendingPayments.Branches

noncomputable section
namespace Lantern.Proofs.RISCV64.ProcessBuilderPendingPayments

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProcessBuilderPendingPayments
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ProcessBuilderPendingPayments

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)

variable {acc : Nat}
def sumLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    rwEvent e 128 false (record a idx+80) 8,
    quiet e 132,
    quiet e 136]


theorem runSum (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem = m)
    (hi : idx < a.validators)
    (small : acc < 2^64)
    (h : Ready e a.preset 128 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g13 : s.reg 13 = addr (a.out))
    (g15 : s.reg 15 = addr (entryAt a a.count))
    (g16 : s.reg 16 = addr (a.count))
    (g28 : s.reg 28 = addr (header a))
    (g14 : s.reg 14 = addr (a.validators - idx))
    (g11 : s.reg 11 = addr (record a idx))
    (g12 : s.reg 12 = addr (current a))
    (g17 : s.reg 17 = addr (acc)) :
    ∃ v t, Ready e a.preset (if 2^64 ≤ acc+(a.effective idx).toNat then 340 else 140) v t ∧
      Segment e u s v t (sumLog e a idx) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 15 = addr (entryAt a a.count) ∧
      t.reg 16 = addr (a.count) ∧
      t.reg 28 = addr (header a) ∧
      t.reg 14 = addr (a.validators - idx) ∧
      t.reg 11 = addr (record a idx) ∧
      t.reg 12 = addr (current a) ∧
      t.reg 17 = addr (acc) ∧
      t.reg 6 = addr (acc+(a.effective idx).toNat) := by
  let s128 := s
  have h128 : Ready e a.preset 128 u s128 := h
  have k128 : Held e s128 := keep
  have b128 : s128.mem = s.mem := rfl
  obtain ⟨u132,s132,h132,p128,z128⟩ := load8 h128 (by decide) (by decide)
    5 (by decide) 11 80 (by generalize a.preset = pr; cases pr <;> decide) (decode128 a.preset _ h128.board) (record a idx+80) (itemSpan he hi (off:=80) (by decide) (by decide)).fit (itemSpan he hi (off:=80) (by decide) (by decide)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((itemSpan he hi (off:=80) (by decide) (by decide)).rd q hq))
    (by rw [g11];apply plusAddr (y:=80);omega)
  have x128 : s132.reg 5 = addr ((a.effective idx).toNat) :=
    z128.value.trans (congrArg addr (show readLE s128.mem (record a idx+80) 8 = (a.effective idx).toNat from by rw [b128,orig];exact he.effective idx hi))
  have m128 := z128.mem
  have k132 := k128.put z128 (by unfold Guard;decide)
  have b132 : s132.mem = s.mem := by rw [m128]
  obtain ⟨u136,s136,h136,p132,z132⟩ := writeReg h132 (by decide) (by decide) (alu 6 17 5 .ADD)
    (by generalize a.preset = pr; cases pr <;> decide) (decode132 a.preset _ h132.board) (lantern_store_size.retireAdd _ _ h132.agree h132.board 6 17 5) rfl 6 (by decide)
    (s132.reg 17 + s132.reg 5) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h132.pc,h132.sp,rfl,rfl⟩)
  have x132 : s136.reg 6 = addr (acc+(a.effective idx).toNat) := by rw [z132.value,z128.other 17 (by decide),g17,x128];exact plusAddr (acc) ((a.effective idx).toNat) (acc+(a.effective idx).toNat) (by omega)
  have m132 := z132.mem
  have k136 := k132.put z132 (by unfold Guard;decide)
  have b136 : s136.mem = s.mem := by rw [m132];exact b132
  obtain ⟨u140,s140,h140,p136,m136,r136⟩ := jump136 h136 (2^64 ≤ acc+(a.effective idx).toNat) (by rw [x132,z132.other 17 (by decide),z128.other 17 (by decide),g17];exact carry _ _ small (a.effective idx).toNat_lt)
  have k140 : Held e s140 := fun d hd ne => (r136 _).trans (k136 d hd ne)
  have b140 : s140.mem = s.mem := by rw [m136];exact b136
  exact ⟨_,
    _,
    h140,
    ((p128.join p132).join p136),
    b140,
    k140,
    (by rw [r136 10, z132.other 10 (by decide), z128.other 10 (by decide), g10]),
    (by rw [r136 13, z132.other 13 (by decide), z128.other 13 (by decide), g13]),
    (by rw [r136 15, z132.other 15 (by decide), z128.other 15 (by decide), g15]),
    (by rw [r136 16, z132.other 16 (by decide), z128.other 16 (by decide), g16]),
    (by rw [r136 28, z132.other 28 (by decide), z128.other 28 (by decide), g28]),
    (by rw [r136 14, z132.other 14 (by decide), z128.other 14 (by decide), g14]),
    (by rw [r136 11, z132.other 11 (by decide), z128.other 11 (by decide), g11]),
    (by rw [r136 12, z132.other 12 (by decide), z128.other 12 (by decide), g12]),
    (by rw [r136 17, z132.other 17 (by decide), z128.other 17 (by decide), g17]),
    (by rw [r136 6, x132])⟩

end Lantern.Proofs.RISCV64.ProcessBuilderPendingPayments
