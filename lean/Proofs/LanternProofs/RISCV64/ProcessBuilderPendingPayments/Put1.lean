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
def put1Log (e : Env) (a : Args) (k : Nat) : List Event := [
    rwEvent e 232 true (entryAt a (a.count+k)+8*1) 8]


theorem runPut1 (ha : admitted e m a) (he : Entry m a)
    (en : sufficient a)
    (hk : k < slots a)
    (h : Ready e a.preset 232 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (pay a (7 * idx)))
    (g12 : s.reg 12 = addr (slots a - idx))
    (g13 : s.reg 13 = addr (a.out))
    (g14 : s.reg 14 = addr (quorum a))
    (g15 : s.reg 15 = addr (entryAt a (a.count+k)))
    (g16 : s.reg 16 = addr (a.count+k))
    (g28 : s.reg 28 = addr (header a))
    (g5 : s.reg 5 = addr ((a.words (7 * idx+1+1)).toNat)) :
    ∃ v t, Ready e a.preset 236 v t ∧
      Segment e u s v t (put1Log e a k) ∧
      Wrote s.mem t.mem (entryAt a (a.count+k)+8*1) 8 ((a.words (7 * idx+1+1)).toNat) ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (pay a (7 * idx)) ∧
      t.reg 12 = addr (slots a - idx) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 14 = addr (quorum a) ∧
      t.reg 15 = addr (entryAt a (a.count+k)) ∧
      t.reg 16 = addr (a.count+k) ∧
      t.reg 28 = addr (header a) := by
  let s232 := s
  have h232 : Ready e a.preset 232 u s232 := h
  have k232 : Held e s232 := keep
  have b232 : s232.mem = s.mem := rfl
  obtain ⟨u236,s236,h236,p232,r232,wr232⟩ := storeOutput ha h232 (by decide) (by decide)
    5 15 8 (by generalize a.preset = pr; cases pr <;> decide) (decode232 a.preset _ h232.board)
    (dstSpan he en hk (j:=1) (by decide)).fit ((dstSpan he en hk (j:=1) (by decide)).aligned) (by rw [g15];apply plusAddr (y:=8);omega)
    (dstSpan he en hk (j:=1) (by decide)).wr (x:=(a.words (7 * idx+1+1)).toNat) g5 (a.words (7 * idx+1+1)).toNat_lt
  have k236 : Held e s236 := fun d hd ne => (r232 _).trans (k232 d hd ne)
  rw [b232] at wr232
  have b236 := wr232
  exact ⟨_,
    _,
    h236,
    p232,
    b236,
    k236,
    (by rw [r232 10, g10]),
    (by rw [r232 11, g11]),
    (by rw [r232 12, g12]),
    (by rw [r232 13, g13]),
    (by rw [r232 14, g14]),
    (by rw [r232 15, g15]),
    (by rw [r232 16, g16]),
    (by rw [r232 28, g28])⟩

end Lantern.Proofs.RISCV64.ProcessBuilderPendingPayments
