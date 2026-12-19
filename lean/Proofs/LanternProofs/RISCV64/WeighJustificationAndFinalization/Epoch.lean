import LanternProofs.JustificationSpans
import LanternProofs.RISCV64.WeighJustificationAndFinalization.CpuLemmas

noncomputable section
namespace Lantern.Proofs.RISCV64.WeighJustificationAndFinalization

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.WeighJustificationAndFinalization
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.WeighJustificationAndFinalization

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {src : Nat}

def epochLog (e : Env) (a : Args) : List Event := [
    quiet e 500,
    rwEvent e 504 true (cell a 6) 8]


theorem runEpoch (ha : admitted e m a) (he : Entry m a)
    (_ok : pick a ≠ 0)
    (h : Ready e a.preset 500 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g12 : s.reg 12 = addr (pick a))
    (g14 : s.reg 14 = addr (a.out))
    (g17 : s.reg 17 = addr (header a)) :
    ∃ v t, Ready e a.preset 508 v t ∧
      Segment e u s v t (epochLog e a) ∧
      Wrote s.mem t.mem (cell a 6) 8 (chosen a) ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 12 = addr (chosen a) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 17 = addr (header a) := by
  let s500 := s
  have h500 : Ready e a.preset 500 u s500 := h
  have k500 : Held e s500 := keep
  have b500 : s500.mem = s.mem := rfl
  obtain ⟨u504,s504,h504,p500,z500⟩ := writeReg h500 (by decide) (by decide) (addi 12 12 4095)
    (by generalize a.preset = pr; cases pr <;> decide) (decode500 a.preset _ h500.board) (lantern_store_size.retireAddi _ _ h500.agree h500.board 12 12 4095) rfl 12 (by decide)
    (s500.reg 12 + (4095 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h500.pc,h500.sp,rfl,rfl⟩)
  have x500 : s504.reg 12 = addr (chosen a) := by rw [z500.value,g12];unfold chosen;rw [← addrDiff (by omega : 1 ≤ pick a),BitVec.sub_eq_add_neg];rfl
  have m500 := z500.mem
  have k504 := k500.put z500 (by unfold Guard;decide)
  have b504 : s504.mem = s.mem := by rw [m500]
  obtain ⟨u508,s508,h508,p504,r504,wr504⟩ := storeOutput ha h504 (by decide) (by decide)
    12 17 48 (by generalize a.preset = pr; cases pr <;> decide) (decode504 a.preset _ h504.board)
    (cellSpan he 6 (by decide)).fit ((cellSpan he 6 (by decide)).aligned) (by rw [z500.other 17 (by decide),g17];apply plusAddr (y:=48);unfold cell;omega)
    (cellSpan he 6 (by decide)).wr (x:=chosen a) x500 (chosenLt a)
  have k508 : Held e s508 := fun d hd ne => (r504 _).trans (k504 d hd ne)
  rw [b504] at wr504
  have b508 := wr504
  exact ⟨_,
    _,
    h508,
    (p500.join p504),
    b508,
    k508,
    (by rw [r504 10, z500.other 10 (by decide), g10]),
    (by rw [r504 12, x500]),
    (by rw [r504 14, z500.other 14 (by decide), g14]),
    (by rw [r504 17, z500.other 17 (by decide), g17])⟩

end Lantern.Proofs.RISCV64.WeighJustificationAndFinalization
