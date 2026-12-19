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
def appendLog (e : Env) (a : Args) (j : Nat) (k : Nat) : List Event := [
    rwEvent e 116 false (seat a (pos a j k)) 8,
    rwEvent e 120 true (cell a (selected a (pos a j k)).length) 8,
    quiet e 124]


theorem runAppend (ha : admitted e m a) (he : Entry m a)
    (read : Unchanged m a s.mem)
    (en : sufficient a)
    (hit : available a)
    (hj : j < groups a.preset)
    (hk : k < bits a.preset)
    (yes : chosen a (pos a j k) = true)
    (h : Ready e a.preset 116 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (seat a (pos a j k)))
    (g11 : s.reg 11 = addr (maskAddr a j))
    (g12 : s.reg 12 = addr (cell a (selected a (pos a j k)).length))
    (g13 : s.reg 13 = addr (a.out))
    (g16 : s.reg 16 = addr (groups a.preset - j))
    (g14 : s.reg 14 = addr (mask a j k))
    (g15 : s.reg 15 = addr (bits a.preset - k)) :
    ∃ v t, Ready e a.preset 128 v t ∧
      Segment e u s v t (appendLog e a j k) ∧
      Wrote s.mem t.mem (cell a (selected a (pos a j k)).length) 8 ((a.members (pos a j k)).toNat) ∧
      Held e t ∧
      t.reg 10 = addr (seat a (pos a j k)) ∧
      t.reg 11 = addr (maskAddr a j) ∧
      t.reg 12 = addr (cell a ((selected a (pos a j k)).length+1)) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 16 = addr (groups a.preset - j) ∧
      t.reg 14 = addr (mask a j k) ∧
      t.reg 15 = addr (bits a.preset - k) := by
  let s116 := s
  have h116 : Ready e a.preset 116 u s116 := h
  have k116 : Held e s116 := keep
  have b116 : s116.mem = s.mem := rfl
  obtain ⟨u120,s120,h120,p116,z116⟩ := load8 h116 (by decide) (by decide)
    17 (by decide) 10 0 (by generalize a.preset = pr; cases pr <;> decide) (decode116 a.preset _ h116.board) (seat a (pos a j k)) (seatSpan he hit (posLt hj hk)).fit (seatSpan he hit (posLt hj hk)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((seatSpan he hit (posLt hj hk)).rd q hq))
    (by rw [g10];exact BitVec.add_zero _)
  have x116 : s120.reg 17 = addr ((a.members (pos a j k)).toNat) :=
    z116.value.trans (congrArg addr (show readLE s116.mem (seat a (pos a j k)) 8 = (a.members (pos a j k)).toNat from by rw [b116];exact read.readSeat he hit (posLt hj hk)))
  have m116 := z116.mem
  have k120 := k116.put z116 (by unfold Guard;decide)
  have b120 : s120.mem = s.mem := by rw [m116]
  obtain ⟨u124,s124,h124,p120,r120,wr120⟩ := storeOutput ha h120 (by decide) (by decide)
    17 12 0 (by generalize a.preset = pr; cases pr <;> decide) (decode120 a.preset _ h120.board)
    (cellSpan he en hit (posLt hj hk) yes).fit ((cellSpan he en hit (posLt hj hk) yes).aligned) (by rw [z116.other 12 (by decide),g12];exact BitVec.add_zero _)
    (cellSpan he en hit (posLt hj hk) yes).wr (x:=(a.members (pos a j k)).toNat) x116 (a.members (pos a j k)).toNat_lt
  have k124 : Held e s124 := fun d hd ne => (r120 _).trans (k120 d hd ne)
  rw [b120] at wr120
  have b124 := wr120
  obtain ⟨u128,s128,h128,p124,z124⟩ := writeReg h124 (by decide) (by decide) (addi 12 12 8)
    (by generalize a.preset = pr; cases pr <;> decide) (decode124 a.preset _ h124.board) (lantern_store_size.retireAddi _ _ h124.agree h124.board 12 12 8) rfl 12 (by decide)
    (s124.reg 12 + (8 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h124.pc,h124.sp,rfl,rfl⟩)
  have x124 : s128.reg 12 = addr (cell a ((selected a (pos a j k)).length+1)) := by rw [z124.value,r120 12,z116.other 12 (by decide),g12];exact plusAddr _ 8 _ (by unfold cell;omega)
  have m124 := z124.mem
  have k128 := k124.put z124 (by unfold Guard;decide)
  have b128 : Wrote s.mem s128.mem (cell a (selected a (pos a j k)).length) 8 ((a.members (pos a j k)).toNat) := by rw [m124];exact b124
  exact ⟨_,
    _,
    h128,
    ((p116.join p120).join p124),
    b128,
    k128,
    (by rw [z124.other 10 (by decide), r120 10, z116.other 10 (by decide), g10]),
    (by rw [z124.other 11 (by decide), r120 11, z116.other 11 (by decide), g11]),
    x124,
    (by rw [z124.other 13 (by decide), r120 13, z116.other 13 (by decide), g13]),
    (by rw [z124.other 16 (by decide), r120 16, z116.other 16 (by decide), g16]),
    (by rw [z124.other 14 (by decide), r120 14, z116.other 14 (by decide), g14]),
    (by rw [z124.other 15 (by decide), r120 15, z116.other 15 (by decide), g15])⟩

end Lantern.Proofs.RISCV64.GetIndexedPayloadAttestation
