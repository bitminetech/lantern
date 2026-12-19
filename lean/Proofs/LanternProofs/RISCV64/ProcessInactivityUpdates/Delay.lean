import LanternProofs.InactivityArithmetic
import LanternProofs.InactivityFold
import LanternProofs.RISCV64.ProcessInactivityUpdates.Branches

noncomputable section
namespace Lantern.Proofs.RISCV64.ProcessInactivityUpdates

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProcessInactivityUpdates
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ProcessInactivityUpdates

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
open EthLib.Consensus (hasFlag)
def delayLog (e : Env) (_a : Args) : List Event := [
    quiet e 92,
    quiet e 96,
    quiet e 100]


theorem runDelay (_ha : admitted e m a) (_he : Entry m a)
    (lt : a.finalized.toNat < current a)
    (h : Ready e a.preset 92 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (a.config))
    (g13 : s.reg 13 = addr (a.out))
    (g17 : s.reg 17 = addr (a.validators))
    (g7 : s.reg 7 = addr (field a))
    (g14 : s.reg 14 = addr (current a))
    (g12 : s.reg 12 = addr (0))
    (g28 : s.reg 28 = addr (flagsField a))
    (g5 : s.reg 5 = addr (a.finalized.toNat)) :
    ∃ v t, Ready e a.preset (if a.finalized.toNat+5 < current a then 108 else 104) v t ∧
      Segment e u s v t (delayLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (a.config+192) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 17 = addr (a.validators) ∧
      t.reg 7 = addr (field a) ∧
      t.reg 14 = addr (current a) ∧
      t.reg 12 = addr (0) ∧
      t.reg 28 = addr (flagsField a) := by
  let s92 := s
  have h92 : Ready e a.preset 92 u s92 := h
  have k92 : Held e s92 := keep
  have b92 : s92.mem = s.mem := rfl
  obtain ⟨u96,s96,h96,p92,z92⟩ := writeReg h92 (by decide) (by decide) (addi 11 11 192)
    (by generalize a.preset = pr; cases pr <;> decide) (decode92 a.preset _ h92.board) (lantern_store_size.retireAddi _ _ h92.agree h92.board 11 11 192) rfl 11 (by decide)
    (s92.reg 11 + (192 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h92.pc,h92.sp,rfl,rfl⟩)
  have x92 : s96.reg 11 = addr (a.config+192) := by rw [z92.value,g11];exact (BitVec.ofNat_add (a.config) 192).symm
  have m92 := z92.mem
  have k96 := k92.put z92 (by unfold Guard;decide)
  have b96 : s96.mem = s.mem := by rw [m92]
  obtain ⟨u100,s100,h100,p96,z96⟩ := writeReg h96 (by decide) (by decide) (addi 5 5 5)
    (by generalize a.preset = pr; cases pr <;> decide) (decode96 a.preset _ h96.board) (lantern_store_size.retireAddi _ _ h96.agree h96.board 5 5 5) rfl 5 (by decide)
    (s96.reg 5 + (5 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h96.pc,h96.sp,rfl,rfl⟩)
  have x96 : s100.reg 5 = addr (a.finalized.toNat+5) := by rw [z96.value,z92.other 5 (by decide),g5];exact (BitVec.ofNat_add (a.finalized.toNat) 5).symm
  have m96 := z96.mem
  have k100 := k96.put z96 (by unfold Guard;decide)
  have b100 : s100.mem = s.mem := by rw [m96];exact b96
  obtain ⟨u104,s104,h104,p100,m100,r100⟩ := jump100 h100 (a.finalized.toNat+5 < current a) (by rw [x96,z96.other 14 (by decide),z92.other 14 (by decide),g14,addrVal (finalLt lt),addrVal (currentLt a)])
  have k104 : Held e s104 := fun d hd ne => (r100 _).trans (k100 d hd ne)
  have b104 : s104.mem = s.mem := by rw [m100];exact b100
  exact ⟨_,
    _,
    h104,
    ((p92.join p96).join p100),
    b104,
    k104,
    (by rw [r100 10, z96.other 10 (by decide), z92.other 10 (by decide), g10]),
    (by rw [r100 11, z96.other 11 (by decide), x92]),
    (by rw [r100 13, z96.other 13 (by decide), z92.other 13 (by decide), g13]),
    (by rw [r100 17, z96.other 17 (by decide), z92.other 17 (by decide), g17]),
    (by rw [r100 7, z96.other 7 (by decide), z92.other 7 (by decide), g7]),
    (by rw [r100 14, z96.other 14 (by decide), z92.other 14 (by decide), g14]),
    (by rw [r100 12, z96.other 12 (by decide), z92.other 12 (by decide), g12]),
    (by rw [r100 28, z96.other 28 (by decide), z92.other 28 (by decide), g28])⟩

end Lantern.Proofs.RISCV64.ProcessInactivityUpdates
