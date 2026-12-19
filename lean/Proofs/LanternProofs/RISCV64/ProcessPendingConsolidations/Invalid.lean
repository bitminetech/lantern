import LanternProofs.ConsolidationsArithmetic
import LanternProofs.ConsolidationsFold
import LanternProofs.RISCV64.ProcessPendingConsolidations.Branches

noncomputable section
namespace Lantern.Proofs.RISCV64.ProcessPendingConsolidations

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProcessPendingConsolidations
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ProcessPendingConsolidations

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Mode}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)

variable {xs : Array UInt64}
def invalidLog (e : Env) (a : Args) : List Event := [
    quiet e 244,
    rwEvent e 248 true (a.out) 8,
    quiet e 252]


theorem runInvalid (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a.mode 244 u s)
    (keep : Held e s)
    (g13 : s.reg 13 = addr (a.out)) :
    ∃ v t, Ready e a.mode 256 v t ∧
      Segment e u s v t (invalidLog e a) ∧
      Wrote s.mem t.mem (a.out) 8 (4) ∧
      Held e t ∧
      t.reg 10 = addr (0) := by
  let s244 := s
  have h244 : Ready e a.mode 244 u s244 := h
  have k244 : Held e s244 := keep
  have b244 : s244.mem = s.mem := rfl
  obtain ⟨u248,s248,h248,p244,z244⟩ := writeReg h244 (by decide) (by decide) (addi 5 0 4)
    (by generalize a.mode = pr; cases pr <;> decide) (decode244 a.mode _ h244.board) (lantern_store_size.retireAddi _ _ h244.agree h244.board 5 0 4) rfl 5 (by decide)
    (s244.reg 0 + (4 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h244.pc,h244.sp,rfl,rfl⟩)
  have x244 : s248.reg 5 = addr (4) := by rw [z244.value,show s244.reg 0 = 0 from rfl];rfl
  have m244 := z244.mem
  have k248 := k244.put z244 (by unfold Guard;decide)
  have b248 : s248.mem = s.mem := by rw [m244]
  obtain ⟨u252,s252,h252,p248,r248,wr248⟩ := storeOutput ha h248 (by decide) (by decide)
    5 13 0 (by generalize a.mode = pr; cases pr <;> decide) (decode248 a.mode _ h248.board)
    (outSpan he).fit ((outSpan he).aligned) (by rw [z244.other 13 (by decide),g13];exact BitVec.add_zero _)
    (outSpan he).wr (x:=4) x244 (by decide)
  have k252 : Held e s252 := fun d hd ne => (r248 _).trans (k248 d hd ne)
  rw [b248] at wr248
  have b252 := wr248
  obtain ⟨u256,s256,h256,p252,z252⟩ := writeReg h252 (by decide) (by decide) (addi 10 0 0)
    (by generalize a.mode = pr; cases pr <;> decide) (decode252 a.mode _ h252.board) (lantern_store_size.retireAddi _ _ h252.agree h252.board 10 0 0) rfl 10 (by decide)
    (s252.reg 0 + (0 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h252.pc,h252.sp,rfl,rfl⟩)
  have x252 : s256.reg 10 = addr (0) := by rw [z252.value,show s252.reg 0 = 0 from rfl];rfl
  have m252 := z252.mem
  have k256 := k252.put z252 (by unfold Guard;decide)
  have b256 : Wrote s.mem s256.mem (a.out) 8 (4) := by rw [m252];exact b252
  exact ⟨_,
    _,
    h256,
    ((p244.join p248).join p252),
    b256,
    k256,
    x252⟩

end Lantern.Proofs.RISCV64.ProcessPendingConsolidations
