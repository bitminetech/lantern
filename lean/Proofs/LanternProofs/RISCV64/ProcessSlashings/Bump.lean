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
def bumpLog (e : Env) (_a : Args) : List Event := [
    quiet e 156,
    quiet e 160,
    quiet e 164]


theorem runBump (_ha : admitted e m a) (he : Entry m a)
    (hi : idx < window a.preset)
    (h : Ready e a.mode 156 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g13 : s.reg 13 = addr (a.out))
    (g7 : s.reg 7 = addr (field a))
    (g17 : s.reg 17 = addr (stake a))
    (g14 : s.reg 14 = addr (window a.preset - idx))
    (g11 : s.reg 11 = addr (slash a idx))
    (g5 : s.reg 5 = addr (acc)) :
    ∃ v t, Ready e a.mode (if idx+1 < window a.preset then 140 else 168) v t ∧
      Segment e u s v t (bumpLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 7 = addr (field a) ∧
      t.reg 17 = addr (stake a) ∧
      t.reg 14 = addr (window a.preset-(idx+1)) ∧
      t.reg 11 = addr (slash a (idx+1)) ∧
      t.reg 5 = addr (acc) := by
  let s156 := s
  have h156 : Ready e a.mode 156 u s156 := h
  have k156 : Held e s156 := keep
  have b156 : s156.mem = s.mem := rfl
  obtain ⟨u160,s160,h160,p156,z156⟩ := writeReg h156 (by decide) (by decide) (addi 11 11 8)
    (by generalize a.mode = pr; cases pr <;> decide) (decode156 a.mode _ h156.board) (lantern_store_size.retireAddi _ _ h156.agree h156.board 11 11 8) rfl 11 (by decide)
    (s156.reg 11 + (8 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h156.pc,h156.sp,rfl,rfl⟩)
  have x156 : s160.reg 11 = addr (slash a (idx+1)) := by rw [z156.value,g11];exact plusAddr (slash a idx) (8) (slash a (idx+1)) (by unfold slash;omega)
  have m156 := z156.mem
  have k160 := k156.put z156 (by unfold Guard;decide)
  have b160 : s160.mem = s.mem := by rw [m156]
  obtain ⟨u164,s164,h164,p160,z160⟩ := writeReg h160 (by decide) (by decide) (addi 14 14 4095)
    (by generalize a.mode = pr; cases pr <;> decide) (decode160 a.mode _ h160.board) (lantern_store_size.retireAddi _ _ h160.agree h160.board 14 14 4095) rfl 14 (by decide)
    (s160.reg 14 + (4095 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h160.pc,h160.sp,rfl,rfl⟩)
  have x160 : s164.reg 14 = addr (window a.preset-(idx+1)) := by rw [z160.value,z156.other 14 (by decide),g14];rw [← decLeft hi,BitVec.sub_eq_add_neg];rfl
  have m160 := z160.mem
  have k164 := k160.put z160 (by unfold Guard;decide)
  have b164 : s164.mem = s.mem := by rw [m160];exact b160
  obtain ⟨u168,s168,h168,p164,m164,r164⟩ := jump164 h164 (idx+1 < window a.preset) (by rw [x160,show s164.reg 0 = 0 from rfl];exact nonzero hi (by have := bounds he;omega))
  have k168 : Held e s168 := fun d hd ne => (r164 _).trans (k164 d hd ne)
  have b168 : s168.mem = s.mem := by rw [m164];exact b164
  exact ⟨_,
    _,
    h168,
    ((p156.join p160).join p164),
    b168,
    k168,
    (by rw [r164 10, z160.other 10 (by decide), z156.other 10 (by decide), g10]),
    (by rw [r164 13, z160.other 13 (by decide), z156.other 13 (by decide), g13]),
    (by rw [r164 7, z160.other 7 (by decide), z156.other 7 (by decide), g7]),
    (by rw [r164 17, z160.other 17 (by decide), z156.other 17 (by decide), g17]),
    (by rw [r164 14, x160]),
    (by rw [r164 11, z160.other 11 (by decide), x156]),
    (by rw [r164 5, z160.other 5 (by decide), z156.other 5 (by decide), g5])⟩

end Lantern.Proofs.RISCV64.ProcessSlashings
