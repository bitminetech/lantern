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

def sloterrorLog (e : Env) (a : Args) : List Event := [
    quiet e 584,
    rwEvent e 588 true (a.out) 8,
    quiet e 592]


theorem runSlotError (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a.preset 584 u s)
    (keep : Held e s)
    (g14 : s.reg 14 = addr (a.out)) :
    ∃ v t, Ready e a.preset 596 v t ∧
      Segment e u s v t (sloterrorLog e a) ∧
      Wrote s.mem t.mem (a.out) 8 (2) ∧
      Held e t ∧
      t.reg 10 = addr (0) := by
  let s584 := s
  have h584 : Ready e a.preset 584 u s584 := h
  have k584 : Held e s584 := keep
  have b584 : s584.mem = s.mem := rfl
  obtain ⟨u588,s588,h588,p584,z584⟩ := writeReg h584 (by decide) (by decide) (addi 5 0 2)
    (by generalize a.preset = pr; cases pr <;> decide) (decode584 a.preset _ h584.board) (lantern_store_size.retireAddi _ _ h584.agree h584.board 5 0 2) rfl 5 (by decide)
    (s584.reg 0 + (2 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h584.pc,h584.sp,rfl,rfl⟩)
  have x584 : s588.reg 5 = addr (2) := by rw [z584.value,show s584.reg 0 = 0 from rfl];rfl
  have m584 := z584.mem
  have k588 := k584.put z584 (by unfold Guard;decide)
  have b588 : s588.mem = s.mem := by rw [m584]
  obtain ⟨u592,s592,h592,p588,r588,wr588⟩ := storeOutput ha h588 (by decide) (by decide)
    5 14 0 (by generalize a.preset = pr; cases pr <;> decide) (decode588 a.preset _ h588.board)
    (outSpan he).fit ((outSpan he).aligned) (by rw [z584.other 14 (by decide),g14];apply plusAddr (y:=0);omega)
    (outSpan he).wr (x:=2) x584 (by decide)
  have k592 : Held e s592 := fun d hd ne => (r588 _).trans (k588 d hd ne)
  rw [b588] at wr588
  have b592 := wr588
  obtain ⟨u596,s596,h596,p592,z592⟩ := writeReg h592 (by decide) (by decide) (addi 10 0 0)
    (by generalize a.preset = pr; cases pr <;> decide) (decode592 a.preset _ h592.board) (lantern_store_size.retireAddi _ _ h592.agree h592.board 10 0 0) rfl 10 (by decide)
    (s592.reg 0 + (0 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h592.pc,h592.sp,rfl,rfl⟩)
  have x592 : s596.reg 10 = addr (0) := by rw [z592.value,show s592.reg 0 = 0 from rfl];rfl
  have m592 := z592.mem
  have k596 := k592.put z592 (by unfold Guard;decide)
  have b596 : Wrote s.mem s596.mem (a.out) 8 (2) := by rw [m592];exact b592
  exact ⟨_,
    _,
    h596,
    ((p584.join p588).join p592),
    b596,
    k596,
    x592⟩

end Lantern.Proofs.RISCV64.WeighJustificationAndFinalization
