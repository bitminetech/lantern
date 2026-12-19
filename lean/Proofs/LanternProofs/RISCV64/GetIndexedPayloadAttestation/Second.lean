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
def secondLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    rwEvent e 204 true (dest a (3 * idx+1)) 8]


theorem runSecond (ha : admitted e m a) (he : Entry m a)
    (en : sufficient a)
    (hit : available a)
    (_hi : idx < 6)
    (h : Ready e a.preset 204 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.out+168))
    (g11 : s.reg 11 = addr (payloadAddr a (3 * idx)))
    (g12 : s.reg 12 = addr (dest a (3 * idx)))
    (g13 : s.reg 13 = addr (a.out))
    (g16 : s.reg 16 = addr (6 - idx))
    (g15 : s.reg 15 = addr (a.payload (3 * idx+1)))
    (g17 : s.reg 17 = addr (a.payload (3 * idx+2))) :
    ∃ v t, Ready e a.preset 208 v t ∧
      Segment e u s v t (secondLog e a idx) ∧
      Wrote s.mem t.mem (dest a (3 * idx+1)) 8 (a.payload (3 * idx+1)) ∧
      Held e t ∧
      t.reg 10 = addr (a.out+168) ∧
      t.reg 11 = addr (payloadAddr a (3 * idx)) ∧
      t.reg 12 = addr (dest a (3 * idx)) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 16 = addr (6 - idx) ∧
      t.reg 17 = addr (a.payload (3 * idx+2)) := by
  let s204 := s
  have h204 : Ready e a.preset 204 u s204 := h
  have k204 : Held e s204 := keep
  have b204 : s204.mem = s.mem := rfl
  obtain ⟨u208,s208,h208,p204,r204,wr204⟩ := storeOutput ha h204 (by decide) (by decide)
    15 12 8 (by generalize a.preset = pr; cases pr <;> decide) (decode204 a.preset _ h204.board)
    (destSpan he en hit (i:=(3 * idx+1)) (by omega)).fit ((destSpan he en hit (i:=(3 * idx+1)) (by omega)).aligned) (by rw [g12];apply plusAddr (y:=8);unfold dest;omega)
    (destSpan he en hit (i:=(3 * idx+1)) (by omega)).wr (x:=a.payload (3 * idx+1)) g15 (by rw [← he.payload (3 * idx+1) (by omega)];exact Lantern.Reference.GetPtc.u64At_lt ..)
  have k208 : Held e s208 := fun d hd ne => (r204 _).trans (k204 d hd ne)
  rw [b204] at wr204
  have b208 := wr204
  exact ⟨_,
    _,
    h208,
    p204,
    b208,
    k208,
    (by rw [r204 10, g10]),
    (by rw [r204 11, g11]),
    (by rw [r204 12, g12]),
    (by rw [r204 13, g13]),
    (by rw [r204 16, g16]),
    (by rw [r204 17, g17])⟩

end Lantern.Proofs.RISCV64.GetIndexedPayloadAttestation
