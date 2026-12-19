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
def activationLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    rwEvent e 112 false (record a idx+104) 8,
    quiet e 116]


theorem runActivation (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem = m)
    (hi : idx < a.validators)
    (h : Ready e a.preset 112 u s)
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
    ∃ v t, Ready e a.preset (if current a < (a.activation idx).toNat then 144 else 120) v t ∧
      Segment e u s v t (activationLog e a idx) ∧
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
  let s112 := s
  have h112 : Ready e a.preset 112 u s112 := h
  have k112 : Held e s112 := keep
  have b112 : s112.mem = s.mem := rfl
  obtain ⟨u116,s116,h116,p112,z112⟩ := load8 h112 (by decide) (by decide)
    5 (by decide) 11 104 (by generalize a.preset = pr; cases pr <;> decide) (decode112 a.preset _ h112.board) (record a idx+104) (itemSpan he hi (off:=104) (by decide) (by decide)).fit (itemSpan he hi (off:=104) (by decide) (by decide)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((itemSpan he hi (off:=104) (by decide) (by decide)).rd q hq))
    (by rw [g11];apply plusAddr (y:=104);omega)
  have x112 : s116.reg 5 = addr ((a.activation idx).toNat) :=
    z112.value.trans (congrArg addr (show readLE s112.mem (record a idx+104) 8 = (a.activation idx).toNat from by rw [b112,orig];exact he.activation idx hi))
  have m112 := z112.mem
  have k116 := k112.put z112 (by unfold Guard;decide)
  have b116 : s116.mem = s.mem := by rw [m112]
  obtain ⟨u120,s120,h120,p116,m116,r116⟩ := jump116 h116 (current a < (a.activation idx).toNat) (by rw [z112.other 12 (by decide),g12,x112,addrVal (currentLt a),addrVal (a.activation idx).toNat_lt])
  have k120 : Held e s120 := fun d hd ne => (r116 _).trans (k116 d hd ne)
  have b120 : s120.mem = s.mem := by rw [m116];exact b116
  exact ⟨_,
    _,
    h120,
    (p112.join p116),
    b120,
    k120,
    (by rw [r116 10, z112.other 10 (by decide), g10]),
    (by rw [r116 13, z112.other 13 (by decide), g13]),
    (by rw [r116 15, z112.other 15 (by decide), g15]),
    (by rw [r116 16, z112.other 16 (by decide), g16]),
    (by rw [r116 28, z112.other 28 (by decide), g28]),
    (by rw [r116 14, z112.other 14 (by decide), g14]),
    (by rw [r116 11, z112.other 11 (by decide), g11]),
    (by rw [r116 12, z112.other 12 (by decide), g12]),
    (by rw [r116 17, z112.other 17 (by decide), g17])⟩

end Lantern.Proofs.RISCV64.ProcessBuilderPendingPayments
