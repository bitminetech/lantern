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

def keynextLog (e : Env) (_a : Args) (_idx : Nat) (_k : Nat) : List Event := [
    quiet e 56,
    quiet e 60,
    quiet e 64]


theorem runKeyNext (_ha : admitted e m a) (_he : Entry m a)
    (hp : permitted a (.keyNext idx k))
    (_orig : s.mem = m)
    (h : Ready e a.preset 56 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (a.request))
    (g12 : s.reg 12 = addr (a.config))
    (g13 : s.reg 13 = addr (a.size - idx))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (record a idx))
    (g16 : s.reg 16 = addr (idx))
    (g17 : s.reg 17 = addr (k)) :
    ∃ v t, Ready e a.preset (if k+4 ≠ 48 then 36 else 68) v t ∧
      Segment e u s v t (keynextLog e a idx k) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (a.request) ∧
      t.reg 12 = addr (a.config) ∧
      t.reg 13 = addr (a.size - idx) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 15 = addr (record a idx) ∧
      t.reg 16 = addr (idx) ∧
      t.reg 17 = addr ((k+4)) := by
  let s56 := s
  have h56 : Ready e a.preset 56 u s56 := h
  have k56 : Held e s56 := keep
  have b56 : s56.mem = s.mem := rfl
  obtain ⟨hi,hk,le⟩ := hp
  obtain ⟨u60,s60,h60,p56,z56⟩ := writeReg h56 (by decide) (by decide) (addi 17 17 4)
    (by generalize a.preset = pr; cases pr <;> decide) (decode56 a.preset _ h56.board) (lantern_store_size.retireAddi _ _ h56.agree h56.board 17 17 4) rfl 17 (by decide)
    (s56.reg 17 + (4 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h56.pc,h56.sp,rfl,rfl⟩)
  have x56 : s60.reg 17 = addr (k+4) := by rw [z56.value,g17];exact (plusAddr _ 4 _ rfl)
  have m56 := z56.mem
  have k60 := k56.put z56 (by unfold Guard;decide)
  have b60 : s60.mem = s.mem := by rw [m56]
  obtain ⟨u64,s64,h64,p60,z60⟩ := writeReg h60 (by decide) (by decide) (addi 5 0 48)
    (by generalize a.preset = pr; cases pr <;> decide) (decode60 a.preset _ h60.board) (lantern_store_size.retireAddi _ _ h60.agree h60.board 5 0 48) rfl 5 (by decide)
    (s60.reg 0 + (48 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h60.pc,h60.sp,rfl,rfl⟩)
  have x60 : s64.reg 5 = addr (48) := by rw [z60.value,show s60.reg 0 = 0 from rfl];rfl
  have m60 := z60.mem
  have k64 := k60.put z60 (by unfold Guard;decide)
  have b64 : s64.mem = s.mem := by rw [m60];exact b60
  obtain ⟨u68,s68,h68,p64,m64,r64⟩ := jump64 h64 (k+4 ≠ 48) (by rw [z60.other 17 (by decide),x56,x60];exact not_congr (sameAddr (by omega) (by decide)))
  have k68 : Held e s68 := fun d hd ne => (r64 _).trans (k64 d hd ne)
  have b68 : s68.mem = s.mem := by rw [m64];exact b64
  exact ⟨_,
    _,
    h68,
    ((p56.join p60).join p64),
    b68,
    k68,
    (by rw [r64 10, z60.other 10 (by decide), z56.other 10 (by decide), g10]),
    (by rw [r64 11, z60.other 11 (by decide), z56.other 11 (by decide), g11]),
    (by rw [r64 12, z60.other 12 (by decide), z56.other 12 (by decide), g12]),
    (by rw [r64 13, z60.other 13 (by decide), z56.other 13 (by decide), g13]),
    (by rw [r64 14, z60.other 14 (by decide), z56.other 14 (by decide), g14]),
    (by rw [r64 15, z60.other 15 (by decide), z56.other 15 (by decide), g15]),
    (by rw [r64 16, z60.other 16 (by decide), z56.other 16 (by decide), g16]),
    (by rw [r64 17, z60.other 17 (by decide), x56])⟩

end Lantern.Proofs.RISCV64.ProcessBuilderExitRequest
