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

def genesisLog (e : Env) (_a : Args) : List Event := [
    quiet e 88,
    quiet e 92]


theorem runGenesis (_ha : admitted e m a) (_he : Entry m a)
    (h : Ready e a.preset 88 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr ((a.total.toNat+a.total.toNat)))
    (_g12 : s.reg 12 = addr (0))
    (g13 : s.reg 13 = addr (a.currPtr))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (current a))
    (g16 : s.reg 16 = addr (shifted a))
    (g17 : s.reg 17 = addr (header a)) :
    ∃ v t, Ready e a.preset (if current a = 0 then 100 else 96) v t ∧
      Segment e u s v t (genesisLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr ((a.total.toNat+a.total.toNat)) ∧
      t.reg 12 = addr (current a) ∧
      t.reg 13 = addr (a.currPtr) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 15 = addr (current a) ∧
      t.reg 16 = addr (shifted a) ∧
      t.reg 17 = addr (header a) := by
  let s88 := s
  have h88 : Ready e a.preset 88 u s88 := h
  have k88 : Held e s88 := keep
  have b88 : s88.mem = s.mem := rfl
  obtain ⟨u92,s92,h92,p88,z88⟩ := writeReg h88 (by decide) (by decide) (addi 12 15 0)
    (by generalize a.preset = pr; cases pr <;> decide) (decode88 a.preset _ h88.board) (lantern_store_size.retireAddi _ _ h88.agree h88.board 12 15 0) rfl 12 (by decide)
    (s88.reg 15 + (0 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h88.pc,h88.sp,rfl,rfl⟩)
  have x88 : s92.reg 12 = addr (current a) := by rw [z88.value,g15];exact BitVec.add_zero _
  have m88 := z88.mem
  have k92 := k88.put z88 (by unfold Guard;decide)
  have b92 : s92.mem = s.mem := by rw [m88]
  obtain ⟨u96,s96,h96,p92,m92,r92⟩ := jump92 h92 (current a = 0) (by rw [x88,show s92.reg 0 = 0 from rfl];exact addrZero (show current a < 2^64 by have := epochBound a;omega))
  have k96 : Held e s96 := fun d hd ne => (r92 _).trans (k92 d hd ne)
  have b96 : s96.mem = s.mem := by rw [m92];exact b92
  exact ⟨_,
    _,
    h96,
    (p88.join p92),
    b96,
    k96,
    (by rw [r92 10, z88.other 10 (by decide), g10]),
    (by rw [r92 11, z88.other 11 (by decide), g11]),
    (by rw [r92 12, x88]),
    (by rw [r92 13, z88.other 13 (by decide), g13]),
    (by rw [r92 14, z88.other 14 (by decide), g14]),
    (by rw [r92 15, z88.other 15 (by decide), g15]),
    (by rw [r92 16, z88.other 16 (by decide), g16]),
    (by rw [r92 17, z88.other 17 (by decide), g17])⟩

end Lantern.Proofs.RISCV64.WeighJustificationAndFinalization
