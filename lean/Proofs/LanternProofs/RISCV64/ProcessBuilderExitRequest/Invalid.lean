import LanternProofs.ProcessBuilderExitRequest.Access
import LanternProofs.RISCV64.ProcessBuilderExitRequest.Extra

noncomputable section
namespace Lantern.Proofs.RISCV64.ProcessBuilderExitRequest

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProcessBuilderExitRequest
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ProcessBuilderExitRequest

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {pos acc : Nat}

def invalidLog (e : Env) (a : Args) : List Event := [
    quiet e 312,
    rwEvent e 316 true (a.out) 8,
    quiet e 320]


theorem runInvalid (ha : admitted e m a) (he : Entry m a)
    (_hp : permitted a (.invalid))
    (_orig : s.mem = m)
    (h : Ready e a.preset 312 u s)
    (keep : Held e s)
    (g14 : s.reg 14 = addr (a.out)) :
    ∃ v t, Ready e a.preset 324 v t ∧
      Segment e u s v t (invalidLog e a) ∧
      Wrote s.mem t.mem (a.out) 8 (4) ∧
      Held e t ∧
      t.reg 10 = addr (0) := by
  let s312 := s
  have h312 : Ready e a.preset 312 u s312 := h
  have k312 : Held e s312 := keep
  have b312 : s312.mem = s.mem := rfl
  obtain ⟨u316,s316,h316,p312,z312⟩ := writeReg h312 (by decide) (by decide) (addi 10 0 4)
    (by generalize a.preset = pr; cases pr <;> decide) (decode312 a.preset _ h312.board) (lantern_store_size.retireAddi _ _ h312.agree h312.board 10 0 4) rfl 10 (by decide)
    (s312.reg 0 + (4 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h312.pc,h312.sp,rfl,rfl⟩)
  have x312 : s316.reg 10 = addr (4) := by rw [z312.value,show s312.reg 0 = 0 from rfl];rfl
  have m312 := z312.mem
  have k316 := k312.put z312 (by unfold Guard;decide)
  have b316 : s316.mem = s.mem := by rw [m312]
  obtain ⟨u320,s320,h320,p316,r316,wr316⟩ := storeOutput ha h316 (by decide) (by decide)
    10 14 0 (by generalize a.preset = pr; cases pr <;> decide) (decode316 a.preset _ h316.board)
    (outSpan he).fit ((outSpan he).aligned) (by rw [z312.other 14 (by decide),g14];exact plusAddr _ 0 _ rfl)
    (outSpan he).wr (x:=4) x312 (by decide)
  have k320 : Held e s320 := fun d hd ne => (r316 _).trans (k316 d hd ne)
  rw [b316] at wr316
  have b320 := wr316
  obtain ⟨u324,s324,h324,p320,z320⟩ := writeReg h320 (by decide) (by decide) (addi 10 0 0)
    (by generalize a.preset = pr; cases pr <;> decide) (decode320 a.preset _ h320.board) (lantern_store_size.retireAddi _ _ h320.agree h320.board 10 0 0) rfl 10 (by decide)
    (s320.reg 0 + (0 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h320.pc,h320.sp,rfl,rfl⟩)
  have x320 : s324.reg 10 = addr (0) := by rw [z320.value,show s320.reg 0 = 0 from rfl];rfl
  have m320 := z320.mem
  have k324 := k320.put z320 (by unfold Guard;decide)
  have b324 : Wrote s.mem s324.mem (a.out) 8 (4) := by rw [m320];exact b320
  exact ⟨_,
    _,
    h324,
    ((p312.join p316).join p320),
    b324,
    k324,
    x320⟩

end Lantern.Proofs.RISCV64.ProcessBuilderExitRequest
