import LanternProofs.SlashingPenaltyAgreement
import LanternProofs.RISCV64.ProcessSlashings.CpuLemmas

noncomputable section
namespace Lantern.Proofs.RISCV64.ProcessSlashings

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProcessSlashings
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ProcessSlashings

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Mode}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {acc : Nat} {xs : Array UInt64}
def doneLog (e : Env) (a : Args) : List Event := [
    rwEvent e 364 true (a.out) 8,
    quiet e 368]


theorem runDone (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a.mode 364 u s)
    (keep : Held e s)
    (g13 : s.reg 13 = addr (a.out)) :
    ∃ v t, Ready e a.mode 372 v t ∧
      Segment e u s v t (doneLog e a) ∧
      Wrote s.mem t.mem (a.out) 8 (0) ∧
      Held e t ∧
      t.reg 10 = addr (0) := by
  let s364 := s
  have h364 : Ready e a.mode 364 u s364 := h
  have k364 : Held e s364 := keep
  have b364 : s364.mem = s.mem := rfl
  obtain ⟨u368,s368,h368,p364,r364,wr364⟩ := storeOutput ha h364 (by decide) (by decide)
    0 13 0 (by generalize a.mode = pr; cases pr <;> decide) (decode364 a.mode _ h364.board)
    (outSpan he).fit ((outSpan he).aligned) (by rw [g13];exact BitVec.add_zero _)
    (outSpan he).wr (x:=0) (by simp [CPU.reg,addr]) (by decide)
  have k368 : Held e s368 := fun d hd ne => (r364 _).trans (k364 d hd ne)
  rw [b364] at wr364
  have b368 := wr364
  obtain ⟨u372,s372,h372,p368,z368⟩ := writeReg h368 (by decide) (by decide) (addi 10 0 0)
    (by generalize a.mode = pr; cases pr <;> decide) (decode368 a.mode _ h368.board) (lantern_store_size.retireAddi _ _ h368.agree h368.board 10 0 0) rfl 10 (by decide)
    (s368.reg 0 + (0 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h368.pc,h368.sp,rfl,rfl⟩)
  have x368 : s372.reg 10 = addr (0) := by rw [z368.value,show s368.reg 0 = 0 from rfl];rfl
  have m368 := z368.mem
  have k372 := k368.put z368 (by unfold Guard;decide)
  have b372 : Wrote s.mem s372.mem (a.out) 8 (0) := by rw [m368];exact b368
  exact ⟨_,
    _,
    h372,
    (p364.join p368),
    b372,
    k372,
    x368⟩

end Lantern.Proofs.RISCV64.ProcessSlashings
