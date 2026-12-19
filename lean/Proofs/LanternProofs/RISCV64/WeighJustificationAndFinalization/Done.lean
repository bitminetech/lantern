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

def doneLog (e : Env) (a : Args) : List Event := [
    quiet e 568,
    rwEvent e 572 true (a.out) 8,
    quiet e 576]


theorem runDone (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a.preset 568 u s)
    (keep : Held e s)
    (g14 : s.reg 14 = addr (a.out)) :
    ∃ v t, Ready e a.preset 580 v t ∧
      Segment e u s v t (doneLog e a) ∧
      Wrote s.mem t.mem (a.out) 8 (0) ∧
      Held e t ∧
      t.reg 10 = addr (0) := by
  let s568 := s
  have h568 : Ready e a.preset 568 u s568 := h
  have k568 : Held e s568 := keep
  have b568 : s568.mem = s.mem := rfl
  obtain ⟨u572,s572,h572,p568,z568⟩ := writeReg h568 (by decide) (by decide) (addi 5 0 0)
    (by generalize a.preset = pr; cases pr <;> decide) (decode568 a.preset _ h568.board) (lantern_store_size.retireAddi _ _ h568.agree h568.board 5 0 0) rfl 5 (by decide)
    (s568.reg 0 + (0 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h568.pc,h568.sp,rfl,rfl⟩)
  have x568 : s572.reg 5 = addr (0) := by rw [z568.value,show s568.reg 0 = 0 from rfl];rfl
  have m568 := z568.mem
  have k572 := k568.put z568 (by unfold Guard;decide)
  have b572 : s572.mem = s.mem := by rw [m568]
  obtain ⟨u576,s576,h576,p572,r572,wr572⟩ := storeOutput ha h572 (by decide) (by decide)
    5 14 0 (by generalize a.preset = pr; cases pr <;> decide) (decode572 a.preset _ h572.board)
    (outSpan he).fit ((outSpan he).aligned) (by rw [z568.other 14 (by decide),g14];apply plusAddr (y:=0);omega)
    (outSpan he).wr (x:=0) x568 (by decide)
  have k576 : Held e s576 := fun d hd ne => (r572 _).trans (k572 d hd ne)
  rw [b572] at wr572
  have b576 := wr572
  obtain ⟨u580,s580,h580,p576,z576⟩ := writeReg h576 (by decide) (by decide) (addi 10 0 0)
    (by generalize a.preset = pr; cases pr <;> decide) (decode576 a.preset _ h576.board) (lantern_store_size.retireAddi _ _ h576.agree h576.board 10 0 0) rfl 10 (by decide)
    (s576.reg 0 + (0 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h576.pc,h576.sp,rfl,rfl⟩)
  have x576 : s580.reg 10 = addr (0) := by rw [z576.value,show s576.reg 0 = 0 from rfl];rfl
  have m576 := z576.mem
  have k580 := k576.put z576 (by unfold Guard;decide)
  have b580 : Wrote s.mem s580.mem (a.out) 8 (0) := by rw [m576];exact b576
  exact ⟨_,
    _,
    h580,
    ((p568.join p572).join p576),
    b580,
    k580,
    x576⟩

end Lantern.Proofs.RISCV64.WeighJustificationAndFinalization
