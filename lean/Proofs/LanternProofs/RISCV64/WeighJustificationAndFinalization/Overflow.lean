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

def overflowLog (e : Env) (a : Args) : List Event := [
    quiet e 600,
    rwEvent e 604 true (a.out) 8,
    quiet e 608]


theorem runOverflow (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a.preset 600 u s)
    (keep : Held e s)
    (g14 : s.reg 14 = addr (a.out)) :
    ∃ v t, Ready e a.preset 612 v t ∧
      Segment e u s v t (overflowLog e a) ∧
      Wrote s.mem t.mem (a.out) 8 (4) ∧
      Held e t ∧
      t.reg 10 = addr (0) := by
  let s600 := s
  have h600 : Ready e a.preset 600 u s600 := h
  have k600 : Held e s600 := keep
  have b600 : s600.mem = s.mem := rfl
  obtain ⟨u604,s604,h604,p600,z600⟩ := writeReg h600 (by decide) (by decide) (addi 5 0 4)
    (by generalize a.preset = pr; cases pr <;> decide) (decode600 a.preset _ h600.board) (lantern_store_size.retireAddi _ _ h600.agree h600.board 5 0 4) rfl 5 (by decide)
    (s600.reg 0 + (4 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h600.pc,h600.sp,rfl,rfl⟩)
  have x600 : s604.reg 5 = addr (4) := by rw [z600.value,show s600.reg 0 = 0 from rfl];rfl
  have m600 := z600.mem
  have k604 := k600.put z600 (by unfold Guard;decide)
  have b604 : s604.mem = s.mem := by rw [m600]
  obtain ⟨u608,s608,h608,p604,r604,wr604⟩ := storeOutput ha h604 (by decide) (by decide)
    5 14 0 (by generalize a.preset = pr; cases pr <;> decide) (decode604 a.preset _ h604.board)
    (outSpan he).fit ((outSpan he).aligned) (by rw [z600.other 14 (by decide),g14];apply plusAddr (y:=0);omega)
    (outSpan he).wr (x:=4) x600 (by decide)
  have k608 : Held e s608 := fun d hd ne => (r604 _).trans (k604 d hd ne)
  rw [b604] at wr604
  have b608 := wr604
  obtain ⟨u612,s612,h612,p608,z608⟩ := writeReg h608 (by decide) (by decide) (addi 10 0 0)
    (by generalize a.preset = pr; cases pr <;> decide) (decode608 a.preset _ h608.board) (lantern_store_size.retireAddi _ _ h608.agree h608.board 10 0 0) rfl 10 (by decide)
    (s608.reg 0 + (0 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h608.pc,h608.sp,rfl,rfl⟩)
  have x608 : s612.reg 10 = addr (0) := by rw [z608.value,show s608.reg 0 = 0 from rfl];rfl
  have m608 := z608.mem
  have k612 := k608.put z608 (by unfold Guard;decide)
  have b612 : Wrote s.mem s612.mem (a.out) 8 (4) := by rw [m608];exact b608
  exact ⟨_,
    _,
    h612,
    ((p600.join p604).join p608),
    b612,
    k612,
    x608⟩

end Lantern.Proofs.RISCV64.WeighJustificationAndFinalization
