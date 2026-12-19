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
def invalidLog (e : Env) (a : Args) : List Event := [
    quiet e 376,
    rwEvent e 380 true (a.out) 8,
    quiet e 384]


theorem runInvalid (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a.mode 376 u s)
    (keep : Held e s)
    (g13 : s.reg 13 = addr (a.out)) :
    ∃ v t, Ready e a.mode 388 v t ∧
      Segment e u s v t (invalidLog e a) ∧
      Wrote s.mem t.mem (a.out) 8 (4) ∧
      Held e t ∧
      t.reg 10 = addr (0) := by
  let s376 := s
  have h376 : Ready e a.mode 376 u s376 := h
  have k376 : Held e s376 := keep
  have b376 : s376.mem = s.mem := rfl
  obtain ⟨u380,s380,h380,p376,z376⟩ := writeReg h376 (by decide) (by decide) (addi 5 0 4)
    (by generalize a.mode = pr; cases pr <;> decide) (decode376 a.mode _ h376.board) (lantern_store_size.retireAddi _ _ h376.agree h376.board 5 0 4) rfl 5 (by decide)
    (s376.reg 0 + (4 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h376.pc,h376.sp,rfl,rfl⟩)
  have x376 : s380.reg 5 = addr (4) := by rw [z376.value,show s376.reg 0 = 0 from rfl];rfl
  have m376 := z376.mem
  have k380 := k376.put z376 (by unfold Guard;decide)
  have b380 : s380.mem = s.mem := by rw [m376]
  obtain ⟨u384,s384,h384,p380,r380,wr380⟩ := storeOutput ha h380 (by decide) (by decide)
    5 13 0 (by generalize a.mode = pr; cases pr <;> decide) (decode380 a.mode _ h380.board)
    (outSpan he).fit ((outSpan he).aligned) (by rw [z376.other 13 (by decide),g13];exact BitVec.add_zero _)
    (outSpan he).wr (x:=4) x376 (by decide)
  have k384 : Held e s384 := fun d hd ne => (r380 _).trans (k380 d hd ne)
  rw [b380] at wr380
  have b384 := wr380
  obtain ⟨u388,s388,h388,p384,z384⟩ := writeReg h384 (by decide) (by decide) (addi 10 0 0)
    (by generalize a.mode = pr; cases pr <;> decide) (decode384 a.mode _ h384.board) (lantern_store_size.retireAddi _ _ h384.agree h384.board 10 0 0) rfl 10 (by decide)
    (s384.reg 0 + (0 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h384.pc,h384.sp,rfl,rfl⟩)
  have x384 : s388.reg 10 = addr (0) := by rw [z384.value,show s384.reg 0 = 0 from rfl];rfl
  have m384 := z384.mem
  have k388 := k384.put z384 (by unfold Guard;decide)
  have b388 : Wrote s.mem s388.mem (a.out) 8 (4) := by rw [m384];exact b384
  exact ⟨_,
    _,
    h388,
    ((p376.join p380).join p384),
    b388,
    k388,
    x384⟩

end Lantern.Proofs.RISCV64.ProcessSlashings
