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

def validLog (e : Env) (a : Args) : List Event := [
    quiet e 300,
    rwEvent e 304 true (a.out) 8]


theorem runValid (ha : admitted e m a) (he : Entry m a)
    (_hp : permitted a (.valid))
    (h : Ready e a.preset 300 u s)
    (keep : Held e s)
    (g14 : s.reg 14 = addr (a.out)) :
    ∃ v t, Ready e a.preset 308 v t ∧
      Segment e u s v t (validLog e a) ∧
      Wrote s.mem t.mem (a.out) 8 (0) ∧
      Held e t ∧
      t.reg 10 = addr (0) := by
  let s300 := s
  have h300 : Ready e a.preset 300 u s300 := h
  have k300 : Held e s300 := keep
  have b300 : s300.mem = s.mem := rfl
  obtain ⟨u304,s304,h304,p300,z300⟩ := writeReg h300 (by decide) (by decide) (addi 10 0 0)
    (by generalize a.preset = pr; cases pr <;> decide) (decode300 a.preset _ h300.board) (lantern_store_size.retireAddi _ _ h300.agree h300.board 10 0 0) rfl 10 (by decide)
    (s300.reg 0 + (0 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h300.pc,h300.sp,rfl,rfl⟩)
  have x300 : s304.reg 10 = addr (0) := by rw [z300.value,show s300.reg 0 = 0 from rfl];rfl
  have m300 := z300.mem
  have k304 := k300.put z300 (by unfold Guard;decide)
  have b304 : s304.mem = s.mem := by rw [m300]
  obtain ⟨u308,s308,h308,p304,r304,wr304⟩ := storeOutput ha h304 (by decide) (by decide)
    10 14 0 (by generalize a.preset = pr; cases pr <;> decide) (decode304 a.preset _ h304.board)
    (outSpan he).fit ((outSpan he).aligned) (by rw [z300.other 14 (by decide),g14];exact plusAddr _ 0 _ rfl)
    (outSpan he).wr (x:=0) x300 (by decide)
  have k308 : Held e s308 := fun d hd ne => (r304 _).trans (k304 d hd ne)
  rw [b304] at wr304
  have b308 := wr304
  exact ⟨_,
    _,
    h308,
    (p300.join p304),
    b308,
    k308,
    (by rw [r304 10, x300])⟩

end Lantern.Proofs.RISCV64.ProcessBuilderExitRequest
