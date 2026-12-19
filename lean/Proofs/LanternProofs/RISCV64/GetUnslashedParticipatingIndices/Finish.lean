import LanternProofs.ParticipationMatching
import LanternProofs.GetUnslashedParticipatingIndices
import LanternProofs.RISCV64.GetUnslashedParticipatingIndices.Branches

noncomputable section
namespace Lantern.Proofs.RISCV64.GetUnslashedParticipatingIndices

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GetUnslashedParticipatingIndices
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.GetUnslashedParticipatingIndices

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)
open Lantern.Reference.ForkDataRoot (Wrote)

def finishLog (e : Env) (a : Args) : List Event := [
    rwEvent e 208 true (a.out+16) 8]


theorem runFinish (ha : admitted e m a) (he : Entry m a)
    (room : extent a ≤ a.room)
    (hj : j < 2^64)
    (h : Ready e a.preset 208 u s)
    (keep : Held e s)
    (g14 : s.reg 14 = addr (a.out))
    (g17 : s.reg 17 = addr (j)) :
    ∃ v t, Ready e a.preset 212 v t ∧
      Segment e u s v t (finishLog e a) ∧
      Wrote s.mem t.mem (a.out+16) 8 (j) ∧
      Held e t := by
  let s208 := s
  have h208 : Ready e a.preset 208 u s208 := h
  have k208 : Held e s208 := keep
  have b208 : s208.mem = s.mem := rfl
  obtain ⟨u212,s212,h212,p208,r208,wr208⟩ := storeOutput ha h208 (by decide) (by decide)
    17 14 16 (by generalize a.preset = pr; cases pr <;> decide) (decode208 a.preset _ h208.board)
    (outSpan he room (off:=16) (by decide)).fit ((outSpan he room (off:=16) (by decide)).aligned rfl) (by rw [g14];exact (BitVec.ofNat_add (a.out) 16).symm)
    (outSpan he room (off:=16) (by decide)).wr (x:=j) g17 hj
  have k212 : Held e s212 := fun d hd ne => (r208 _).trans (k208 d hd ne)
  rw [b208] at wr208
  have b212 := wr208
  exact ⟨_,
    _,
    h212,
    p208,
    b212,
    k212⟩

end Lantern.Proofs.RISCV64.GetUnslashedParticipatingIndices
