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
def exitLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    rwEvent e 120 false (record a idx+112) 8,
    quiet e 124]


theorem runExit (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem = m)
    (hi : idx < a.validators)
    (h : Ready e a.preset 120 u s)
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
    ∃ v t, Ready e a.preset (if (a.exitEpoch idx).toNat ≤ current a then 144 else 128) v t ∧
      Segment e u s v t (exitLog e a idx) ∧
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
      t.reg 17 = addr (acc) := by
  let s120 := s
  have h120 : Ready e a.preset 120 u s120 := h
  have k120 : Held e s120 := keep
  have b120 : s120.mem = s.mem := rfl
  obtain ⟨u124,s124,h124,p120,z120⟩ := load8 h120 (by decide) (by decide)
    5 (by decide) 11 112 (by generalize a.preset = pr; cases pr <;> decide) (decode120 a.preset _ h120.board) (record a idx+112) (itemSpan he hi (off:=112) (by decide) (by decide)).fit (itemSpan he hi (off:=112) (by decide) (by decide)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((itemSpan he hi (off:=112) (by decide) (by decide)).rd q hq))
    (by rw [g11];apply plusAddr (y:=112);omega)
  have x120 : s124.reg 5 = addr ((a.exitEpoch idx).toNat) :=
    z120.value.trans (congrArg addr (show readLE s120.mem (record a idx+112) 8 = (a.exitEpoch idx).toNat from by rw [b120,orig];exact he.exitEpoch idx hi))
  have m120 := z120.mem
  have k124 := k120.put z120 (by unfold Guard;decide)
  have b124 : s124.mem = s.mem := by rw [m120]
  obtain ⟨u128,s128,h128,p124,m124,r124⟩ := jump124 h124 ((a.exitEpoch idx).toNat ≤ current a) (by rw [z120.other 12 (by decide),g12,x120,addrVal (currentLt a),addrVal (a.exitEpoch idx).toNat_lt])
  have k128 : Held e s128 := fun d hd ne => (r124 _).trans (k124 d hd ne)
  have b128 : s128.mem = s.mem := by rw [m124];exact b124
  exact ⟨_,
    _,
    h128,
    (p120.join p124),
    b128,
    k128,
    (by rw [r124 10, z120.other 10 (by decide), g10]),
    (by rw [r124 13, z120.other 13 (by decide), g13]),
    (by rw [r124 15, z120.other 15 (by decide), g15]),
    (by rw [r124 16, z120.other 16 (by decide), g16]),
    (by rw [r124 28, z120.other 28 (by decide), g28]),
    (by rw [r124 14, z120.other 14 (by decide), g14]),
    (by rw [r124 11, z120.other 11 (by decide), g11]),
    (by rw [r124 12, z120.other 12 (by decide), g12]),
    (by rw [r124 17, z120.other 17 (by decide), g17])⟩

end Lantern.Proofs.RISCV64.ProcessBuilderPendingPayments
