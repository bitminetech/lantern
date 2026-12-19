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

def addressnextLog (e : Env) (_a : Args) (_idx : Nat) (_k : Nat) : List Event := [
    quiet e 148,
    quiet e 152,
    quiet e 156]


theorem runAddressNext (_ha : admitted e m a) (_he : Entry m a)
    (hp : permitted a (.addressNext idx k))
    (_orig : s.mem = m)
    (h : Ready e a.preset 148 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (a.request))
    (g12 : s.reg 12 = addr (a.config))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (record a idx))
    (g16 : s.reg 16 = addr (idx))
    (g17 : s.reg 17 = addr (k)) :
    ∃ v t, Ready e a.preset (if k+1 ≠ 20 then 128 else 160) v t ∧
      Segment e u s v t (addressnextLog e a idx k) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (a.request) ∧
      t.reg 12 = addr (a.config) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 15 = addr (record a idx) ∧
      t.reg 16 = addr (idx) ∧
      t.reg 17 = addr ((k+1)) := by
  let s148 := s
  have h148 : Ready e a.preset 148 u s148 := h
  have k148 : Held e s148 := keep
  have b148 : s148.mem = s.mem := rfl
  obtain ⟨hi,hk⟩ := hp
  obtain ⟨u152,s152,h152,p148,z148⟩ := writeReg h148 (by decide) (by decide) (addi 17 17 1)
    (by generalize a.preset = pr; cases pr <;> decide) (decode148 a.preset _ h148.board) (lantern_store_size.retireAddi _ _ h148.agree h148.board 17 17 1) rfl 17 (by decide)
    (s148.reg 17 + (1 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h148.pc,h148.sp,rfl,rfl⟩)
  have x148 : s152.reg 17 = addr (k+1) := by rw [z148.value,g17];exact (plusAddr _ 1 _ rfl)
  have m148 := z148.mem
  have k152 := k148.put z148 (by unfold Guard;decide)
  have b152 : s152.mem = s.mem := by rw [m148]
  obtain ⟨u156,s156,h156,p152,z152⟩ := writeReg h152 (by decide) (by decide) (addi 5 0 20)
    (by generalize a.preset = pr; cases pr <;> decide) (decode152 a.preset _ h152.board) (lantern_store_size.retireAddi _ _ h152.agree h152.board 5 0 20) rfl 5 (by decide)
    (s152.reg 0 + (20 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h152.pc,h152.sp,rfl,rfl⟩)
  have x152 : s156.reg 5 = addr (20) := by rw [z152.value,show s152.reg 0 = 0 from rfl];rfl
  have m152 := z152.mem
  have k156 := k152.put z152 (by unfold Guard;decide)
  have b156 : s156.mem = s.mem := by rw [m152];exact b152
  obtain ⟨u160,s160,h160,p156,m156,r156⟩ := jump156 h156 (k+1 ≠ 20) (by rw [z152.other 17 (by decide),x148,x152];exact not_congr (sameAddr (by omega) (by decide)))
  have k160 : Held e s160 := fun d hd ne => (r156 _).trans (k156 d hd ne)
  have b160 : s160.mem = s.mem := by rw [m156];exact b156
  exact ⟨_,
    _,
    h160,
    ((p148.join p152).join p156),
    b160,
    k160,
    (by rw [r156 10, z152.other 10 (by decide), z148.other 10 (by decide), g10]),
    (by rw [r156 11, z152.other 11 (by decide), z148.other 11 (by decide), g11]),
    (by rw [r156 12, z152.other 12 (by decide), z148.other 12 (by decide), g12]),
    (by rw [r156 14, z152.other 14 (by decide), z148.other 14 (by decide), g14]),
    (by rw [r156 15, z152.other 15 (by decide), z148.other 15 (by decide), g15]),
    (by rw [r156 16, z152.other 16 (by decide), z148.other 16 (by decide), g16]),
    (by rw [r156 17, z152.other 17 (by decide), x148])⟩

end Lantern.Proofs.RISCV64.ProcessBuilderExitRequest
