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
def put3Log (e : Env) (a : Args) (k : Nat) : List Event := [
    rwEvent e 248 true (entryAt a (a.count+k)+8*3) 8]


theorem runPut3 (ha : admitted e m a) (he : Entry m a)
    (en : sufficient a)
    (hk : k < slots a)
    (h : Ready e a.preset 248 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (pay a (7 * idx)))
    (g12 : s.reg 12 = addr (slots a - idx))
    (g13 : s.reg 13 = addr (a.out))
    (g14 : s.reg 14 = addr (quorum a))
    (g15 : s.reg 15 = addr (entryAt a (a.count+k)))
    (g16 : s.reg 16 = addr (a.count+k))
    (g28 : s.reg 28 = addr (header a))
    (g5 : s.reg 5 = addr ((a.words (7 * idx+1+3)).toNat)) :
    ∃ v t, Ready e a.preset 252 v t ∧
      Segment e u s v t (put3Log e a k) ∧
      Wrote s.mem t.mem (entryAt a (a.count+k)+8*3) 8 ((a.words (7 * idx+1+3)).toNat) ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (pay a (7 * idx)) ∧
      t.reg 12 = addr (slots a - idx) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 14 = addr (quorum a) ∧
      t.reg 15 = addr (entryAt a (a.count+k)) ∧
      t.reg 16 = addr (a.count+k) ∧
      t.reg 28 = addr (header a) := by
  let s248 := s
  have h248 : Ready e a.preset 248 u s248 := h
  have k248 : Held e s248 := keep
  have b248 : s248.mem = s.mem := rfl
  obtain ⟨u252,s252,h252,p248,r248,wr248⟩ := storeOutput ha h248 (by decide) (by decide)
    5 15 24 (by generalize a.preset = pr; cases pr <;> decide) (decode248 a.preset _ h248.board)
    (dstSpan he en hk (j:=3) (by decide)).fit ((dstSpan he en hk (j:=3) (by decide)).aligned) (by rw [g15];apply plusAddr (y:=24);omega)
    (dstSpan he en hk (j:=3) (by decide)).wr (x:=(a.words (7 * idx+1+3)).toNat) g5 (a.words (7 * idx+1+3)).toNat_lt
  have k252 : Held e s252 := fun d hd ne => (r248 _).trans (k248 d hd ne)
  rw [b248] at wr248
  have b252 := wr248
  exact ⟨_,
    _,
    h252,
    p248,
    b252,
    k252,
    (by rw [r248 10, g10]),
    (by rw [r248 11, g11]),
    (by rw [r248 12, g12]),
    (by rw [r248 13, g13]),
    (by rw [r248 14, g14]),
    (by rw [r248 15, g15]),
    (by rw [r248 16, g16]),
    (by rw [r248 28, g28])⟩

end Lantern.Proofs.RISCV64.ProcessBuilderPendingPayments
