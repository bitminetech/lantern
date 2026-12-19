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
def bumpLog (e : Env) (_a : Args) : List Event := [
    quiet e 216,
    quiet e 220,
    quiet e 224,
    quiet e 228]


theorem runBump (_ha : admitted e m a) (_he : Entry m a)
    (hi : idx < a.count)
    (h : Ready e a.mode 216 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (ticket a j))
    (g11 : s.reg 11 = addr (ticket a idx))
    (g12 : s.reg 12 = addr (a.count - idx))
    (g13 : s.reg 13 = addr (a.out)) :
    ∃ v t, Ready e a.mode 196 v t ∧
      Segment e u s v t (bumpLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (ticket a (j+1)) ∧
      t.reg 11 = addr (ticket a (idx+1)) ∧
      t.reg 12 = addr (a.count-(idx+1)) ∧
      t.reg 13 = addr (a.out) := by
  let s216 := s
  have h216 : Ready e a.mode 216 u s216 := h
  have k216 : Held e s216 := keep
  have b216 : s216.mem = s.mem := rfl
  obtain ⟨u220,s220,h220,p216,z216⟩ := writeReg h216 (by decide) (by decide) (addi 11 11 16)
    (by generalize a.mode = pr; cases pr <;> decide) (decode216 a.mode _ h216.board) (lantern_store_size.retireAddi _ _ h216.agree h216.board 11 11 16) rfl 11 (by decide)
    (s216.reg 11 + (16 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h216.pc,h216.sp,rfl,rfl⟩)
  have x216 : s220.reg 11 = addr (ticket a (idx+1)) := by rw [z216.value,g11];exact ticketNext a idx
  have m216 := z216.mem
  have k220 := k216.put z216 (by unfold Guard;decide)
  have b220 : s220.mem = s.mem := by rw [m216]
  obtain ⟨u224,s224,h224,p220,z220⟩ := writeReg h220 (by decide) (by decide) (addi 10 10 16)
    (by generalize a.mode = pr; cases pr <;> decide) (decode220 a.mode _ h220.board) (lantern_store_size.retireAddi _ _ h220.agree h220.board 10 10 16) rfl 10 (by decide)
    (s220.reg 10 + (16 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h220.pc,h220.sp,rfl,rfl⟩)
  have x220 : s224.reg 10 = addr (ticket a (j+1)) := by rw [z220.value,z216.other 10 (by decide),g10];exact ticketNext a j
  have m220 := z220.mem
  have k224 := k220.put z220 (by unfold Guard;decide)
  have b224 : s224.mem = s.mem := by rw [m220];exact b220
  obtain ⟨u228,s228,h228,p224,z224⟩ := writeReg h224 (by decide) (by decide) (addi 12 12 4095)
    (by generalize a.mode = pr; cases pr <;> decide) (decode224 a.mode _ h224.board) (lantern_store_size.retireAddi _ _ h224.agree h224.board 12 12 4095) rfl 12 (by decide)
    (s224.reg 12 + (4095 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h224.pc,h224.sp,rfl,rfl⟩)
  have x224 : s228.reg 12 = addr (a.count-(idx+1)) := by rw [z224.value,z220.other 12 (by decide),z216.other 12 (by decide),g12];rw [← decLeft hi,BitVec.sub_eq_add_neg];rfl
  have m224 := z224.mem
  have k228 := k224.put z224 (by unfold Guard;decide)
  have b228 : s228.mem = s.mem := by rw [m224];exact b224
  obtain ⟨u232,s232,h232,p228,m228,r228⟩ := jump228 h228
  have k232 : Held e s232 := fun d hd ne => (r228 _).trans (k228 d hd ne)
  have b232 : s232.mem = s.mem := by rw [m228];exact b228
  exact ⟨_,
    _,
    h232,
    (((p216.join p220).join p224).join p228),
    b232,
    k232,
    (by rw [r228 10, z224.other 10 (by decide), x220]),
    (by rw [r228 11, z224.other 11 (by decide), z220.other 11 (by decide), x216]),
    (by rw [r228 12, x224]),
    (by rw [r228 13, z224.other 13 (by decide), z220.other 13 (by decide), z216.other 13 (by decide), g13])⟩

end Lantern.Proofs.RISCV64.ProcessPendingConsolidations
