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
def nextLog (e : Env) (_a : Args) : List Event := [
    quiet e 88,
    quiet e 92,
    quiet e 96]


theorem runNext (_ha : admitted e m a) (_he : Entry m a)
    (hi : idx < a.validators)
    (h : Ready e a.mode 88 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g13 : s.reg 13 = addr (a.out))
    (g7 : s.reg 7 = addr (field a))
    (g14 : s.reg 14 = addr (a.validators - idx))
    (g11 : s.reg 11 = addr (record a idx))
    (g12 : s.reg 12 = addr (current a))
    (g17 : s.reg 17 = addr (acc)) :
    ∃ v t, Ready e a.mode 52 v t ∧
      Segment e u s v t (nextLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 7 = addr (field a) ∧
      t.reg 14 = addr (a.validators-(idx+1)) ∧
      t.reg 11 = addr (record a (idx+1)) ∧
      t.reg 12 = addr (current a) ∧
      t.reg 17 = addr (acc) := by
  let s88 := s
  have h88 : Ready e a.mode 88 u s88 := h
  have k88 : Held e s88 := keep
  have b88 : s88.mem = s.mem := rfl
  obtain ⟨u92,s92,h92,p88,z88⟩ := writeReg h88 (by decide) (by decide) (addi 11 11 128)
    (by generalize a.mode = pr; cases pr <;> decide) (decode88 a.mode _ h88.board) (lantern_store_size.retireAddi _ _ h88.agree h88.board 11 11 128) rfl 11 (by decide)
    (s88.reg 11 + (128 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h88.pc,h88.sp,rfl,rfl⟩)
  have x88 : s92.reg 11 = addr (record a (idx+1)) := by rw [z88.value,g11];exact plusAddr (record a idx) (128) (record a (idx+1)) (by unfold record;omega)
  have m88 := z88.mem
  have k92 := k88.put z88 (by unfold Guard;decide)
  have b92 : s92.mem = s.mem := by rw [m88]
  obtain ⟨u96,s96,h96,p92,z92⟩ := writeReg h92 (by decide) (by decide) (addi 14 14 4095)
    (by generalize a.mode = pr; cases pr <;> decide) (decode92 a.mode _ h92.board) (lantern_store_size.retireAddi _ _ h92.agree h92.board 14 14 4095) rfl 14 (by decide)
    (s92.reg 14 + (4095 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h92.pc,h92.sp,rfl,rfl⟩)
  have x92 : s96.reg 14 = addr (a.validators-(idx+1)) := by rw [z92.value,z88.other 14 (by decide),g14];rw [← decLeft hi,BitVec.sub_eq_add_neg];rfl
  have m92 := z92.mem
  have k96 := k92.put z92 (by unfold Guard;decide)
  have b96 : s96.mem = s.mem := by rw [m92];exact b92
  obtain ⟨u100,s100,h100,p96,m96,r96⟩ := jump96 h96
  have k100 : Held e s100 := fun d hd ne => (r96 _).trans (k96 d hd ne)
  have b100 : s100.mem = s.mem := by rw [m96];exact b96
  exact ⟨_,
    _,
    h100,
    ((p88.join p92).join p96),
    b100,
    k100,
    (by rw [r96 10, z92.other 10 (by decide), z88.other 10 (by decide), g10]),
    (by rw [r96 13, z92.other 13 (by decide), z88.other 13 (by decide), g13]),
    (by rw [r96 7, z92.other 7 (by decide), z88.other 7 (by decide), g7]),
    (by rw [r96 14, x92]),
    (by rw [r96 11, z92.other 11 (by decide), x88]),
    (by rw [r96 12, z92.other 12 (by decide), z88.other 12 (by decide), g12]),
    (by rw [r96 17, z92.other 17 (by decide), z88.other 17 (by decide), g17])⟩

end Lantern.Proofs.RISCV64.ProcessSlashings
