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
def put0Log (e : Env) (a : Args) (k : Nat) : List Event := [
    rwEvent e 224 true (entryAt a (a.count+k)+8*0) 8]


theorem runPut0 (ha : admitted e m a) (he : Entry m a)
    (en : sufficient a)
    (hk : k < slots a)
    (h : Ready e a.preset 224 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (pay a (7 * idx)))
    (g12 : s.reg 12 = addr (slots a - idx))
    (g13 : s.reg 13 = addr (a.out))
    (g14 : s.reg 14 = addr (quorum a))
    (g15 : s.reg 15 = addr (entryAt a (a.count+k)))
    (g16 : s.reg 16 = addr (a.count+k))
    (g28 : s.reg 28 = addr (header a))
    (g5 : s.reg 5 = addr ((a.words (7 * idx+1+0)).toNat)) :
    ∃ v t, Ready e a.preset 228 v t ∧
      Segment e u s v t (put0Log e a k) ∧
      Wrote s.mem t.mem (entryAt a (a.count+k)+8*0) 8 ((a.words (7 * idx+1+0)).toNat) ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (pay a (7 * idx)) ∧
      t.reg 12 = addr (slots a - idx) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 14 = addr (quorum a) ∧
      t.reg 15 = addr (entryAt a (a.count+k)) ∧
      t.reg 16 = addr (a.count+k) ∧
      t.reg 28 = addr (header a) := by
  let s224 := s
  have h224 : Ready e a.preset 224 u s224 := h
  have k224 : Held e s224 := keep
  have b224 : s224.mem = s.mem := rfl
  obtain ⟨u228,s228,h228,p224,r224,wr224⟩ := storeOutput ha h224 (by decide) (by decide)
    5 15 0 (by generalize a.preset = pr; cases pr <;> decide) (decode224 a.preset _ h224.board)
    (dstSpan he en hk (j:=0) (by decide)).fit ((dstSpan he en hk (j:=0) (by decide)).aligned) (by rw [g15];exact BitVec.add_zero _)
    (dstSpan he en hk (j:=0) (by decide)).wr (x:=(a.words (7 * idx+1+0)).toNat) g5 (a.words (7 * idx+1+0)).toNat_lt
  have k228 : Held e s228 := fun d hd ne => (r224 _).trans (k224 d hd ne)
  rw [b224] at wr224
  have b228 := wr224
  exact ⟨_,
    _,
    h228,
    p224,
    b228,
    k228,
    (by rw [r224 10, g10]),
    (by rw [r224 11, g11]),
    (by rw [r224 12, g12]),
    (by rw [r224 13, g13]),
    (by rw [r224 14, g14]),
    (by rw [r224 15, g15]),
    (by rw [r224 16, g16]),
    (by rw [r224 28, g28])⟩

end Lantern.Proofs.RISCV64.ProcessBuilderPendingPayments
