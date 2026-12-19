import LanternProofs.PayloadIndexArithmetic
import LanternProofs.RISCV64.GetIndexedPayloadAttestation.CpuLemmas

noncomputable section
namespace Lantern.Proofs.RISCV64.GetIndexedPayloadAttestation

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GetIndexedPayloadAttestation
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.GetIndexedPayloadAttestation

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.GetPtc (count width slotsPerEpoch)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}
def thirdLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    rwEvent e 208 true (dest a (3 * idx+2)) 8]


theorem runThird (ha : admitted e m a) (he : Entry m a)
    (en : sufficient a)
    (hit : available a)
    (_hi : idx < 6)
    (h : Ready e a.preset 208 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.out+168))
    (g11 : s.reg 11 = addr (payloadAddr a (3 * idx)))
    (g12 : s.reg 12 = addr (dest a (3 * idx)))
    (g13 : s.reg 13 = addr (a.out))
    (g16 : s.reg 16 = addr (6 - idx))
    (g17 : s.reg 17 = addr (a.payload (3 * idx+2))) :
    ∃ v t, Ready e a.preset 212 v t ∧
      Segment e u s v t (thirdLog e a idx) ∧
      Wrote s.mem t.mem (dest a (3 * idx+2)) 8 (a.payload (3 * idx+2)) ∧
      Held e t ∧
      t.reg 10 = addr (a.out+168) ∧
      t.reg 11 = addr (payloadAddr a (3 * idx)) ∧
      t.reg 12 = addr (dest a (3 * idx)) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 16 = addr (6 - idx) := by
  let s208 := s
  have h208 : Ready e a.preset 208 u s208 := h
  have k208 : Held e s208 := keep
  have b208 : s208.mem = s.mem := rfl
  obtain ⟨u212,s212,h212,p208,r208,wr208⟩ := storeOutput ha h208 (by decide) (by decide)
    17 12 16 (by generalize a.preset = pr; cases pr <;> decide) (decode208 a.preset _ h208.board)
    (destSpan he en hit (i:=(3 * idx+2)) (by omega)).fit ((destSpan he en hit (i:=(3 * idx+2)) (by omega)).aligned) (by rw [g12];apply plusAddr (y:=16);unfold dest;omega)
    (destSpan he en hit (i:=(3 * idx+2)) (by omega)).wr (x:=a.payload (3 * idx+2)) g17 (by rw [← he.payload (3 * idx+2) (by omega)];exact Lantern.Reference.GetPtc.u64At_lt ..)
  have k212 : Held e s212 := fun d hd ne => (r208 _).trans (k208 d hd ne)
  rw [b208] at wr208
  have b212 := wr208
  exact ⟨_,
    _,
    h212,
    p208,
    b212,
    k212,
    (by rw [r208 10, g10]),
    (by rw [r208 11, g11]),
    (by rw [r208 12, g12]),
    (by rw [r208 13, g13]),
    (by rw [r208 16, g16])⟩

end Lantern.Proofs.RISCV64.GetIndexedPayloadAttestation
