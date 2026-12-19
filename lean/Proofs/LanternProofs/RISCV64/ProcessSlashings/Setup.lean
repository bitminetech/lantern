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
def setupLog (e : Env) (_a : Args) : List Event := [
    quiet e 116,
    quiet e 120,
    quiet e 124,
    quiet e 128,
    quiet e 132,
    quiet e 136]


theorem runSetup (_ha : admitted e m a) (_he : Entry m a)
    (h : Ready e a.mode 116 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g13 : s.reg 13 = addr (a.out))
    (g7 : s.reg 7 = addr (field a))
    (g17 : s.reg 17 = addr (stake a)) :
    ∃ v t, Ready e a.mode 140 v t ∧
      Segment e u s v t (setupLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 7 = addr (field a) ∧
      t.reg 17 = addr (stake a) ∧
      t.reg 14 = addr (window a.preset-0) ∧
      t.reg 11 = addr (slash a 0) ∧
      t.reg 5 = addr (0) := by
  let s116 := s
  have h116 : Ready e a.mode 116 u s116 := h
  have k116 : Held e s116 := keep
  have b116 : s116.mem = s.mem := rfl
  obtain ⟨u120,s120,h120,p116,z116⟩ := writeReg h116 (by decide) (by decide) (high 11 (match a.mode with | .phase0 => 640 | .altair => 640 | .bellatrix => 640 | .electra => 640 | .smallAltair => 2 | .smallBellatrix => 2 | .smallElectra => 2))
    (by generalize a.mode = pr; cases pr <;> decide) (decode116 a.mode _ h116.board) (lantern_validator_room.retireGpr h116.agree h116.board 4 _ 11 _ (run_UTYPE_LUI _ (match a.mode with | .phase0 => 640 | .altair => 640 | .bellatrix => 640 | .electra => 640 | .smallAltair => 2 | .smallBellatrix => 2 | .smallElectra => 2) 11)) rfl 11 (by decide)
    ((((match a.mode with | .phase0 => 640 | .altair => 640 | .bellatrix => 640 | .electra => 640 | .smallAltair => 2 | .smallBellatrix => 2 | .smallElectra => 2) : BitVec 20) ++ 0#12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h116.pc,h116.sp,rfl,rfl⟩)
  have x116 : s120.reg 11 = addr ((((match a.mode with | .phase0 => 640 | .altair => 640 | .bellatrix => 640 | .electra => 640 | .smallAltair => 2 | .smallBellatrix => 2 | .smallElectra => 2) : BitVec 20).toNat * 4096)) := by rw [z116.value];generalize a.mode = pr;cases pr <;> rfl
  have m116 := z116.mem
  have k120 := k116.put z116 (by unfold Guard;decide)
  have b120 : s120.mem = s.mem := by rw [m116]
  obtain ⟨u124,s124,h124,p120,z120⟩ := writeReg h120 (by decide) (by decide) (addi 11 11 (match a.mode with | .phase0 => 328 | .altair => 328 | .bellatrix => 328 | .electra => 328 | .smallAltair => 2376 | .smallBellatrix => 2376 | .smallElectra => 2376))
    (by generalize a.mode = pr; cases pr <;> decide) (decode120 a.mode _ h120.board) (lantern_store_size.retireAddi _ _ h120.agree h120.board 11 11 (match a.mode with | .phase0 => 328 | .altair => 328 | .bellatrix => 328 | .electra => 328 | .smallAltair => 2376 | .smallBellatrix => 2376 | .smallElectra => 2376)) rfl 11 (by decide)
    (s120.reg 11 + ((match a.mode with | .phase0 => 328 | .altair => 328 | .bellatrix => 328 | .electra => 328 | .smallAltair => 2376 | .smallBellatrix => 2376 | .smallElectra => 2376) : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h120.pc,h120.sp,rfl,rfl⟩)
  have x120 : s124.reg 11 = addr (slashOffset a.preset) := by rw [z120.value,x116];unfold Args.mode;cases a.preset <;> cases a.fork <;> rfl
  have m120 := z120.mem
  have k124 := k120.put z120 (by unfold Guard;decide)
  have b124 : s124.mem = s.mem := by rw [m120];exact b120
  obtain ⟨u128,s128,h128,p124,z124⟩ := writeReg h124 (by decide) (by decide) (alu 11 10 11 .ADD)
    (by generalize a.mode = pr; cases pr <;> decide) (decode124 a.mode _ h124.board) (lantern_store_size.retireAdd _ _ h124.agree h124.board 11 10 11) rfl 11 (by decide)
    (s124.reg 10 + s124.reg 11) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h124.pc,h124.sp,rfl,rfl⟩)
  have x124 : s128.reg 11 = addr (slash a 0) := by rw [z124.value,z120.other 10 (by decide),z116.other 10 (by decide),g10,x120];exact plusAddr (a.state) (slashOffset a.preset) (slash a 0) (by unfold slash;omega)
  have m124 := z124.mem
  have k128 := k124.put z124 (by unfold Guard;decide)
  have b128 : s128.mem = s.mem := by rw [m124];exact b124
  obtain ⟨u132,s132,h132,p128,z128⟩ := writeReg h128 (by decide) (by decide) (high 14 (match a.mode with | .phase0 => 2 | .altair => 2 | .bellatrix => 2 | .electra => 2 | .smallAltair => 0 | .smallBellatrix => 0 | .smallElectra => 0))
    (by generalize a.mode = pr; cases pr <;> decide) (decode128 a.mode _ h128.board) (lantern_validator_room.retireGpr h128.agree h128.board 4 _ 14 _ (run_UTYPE_LUI _ (match a.mode with | .phase0 => 2 | .altair => 2 | .bellatrix => 2 | .electra => 2 | .smallAltair => 0 | .smallBellatrix => 0 | .smallElectra => 0) 14)) rfl 14 (by decide)
    ((((match a.mode with | .phase0 => 2 | .altair => 2 | .bellatrix => 2 | .electra => 2 | .smallAltair => 0 | .smallBellatrix => 0 | .smallElectra => 0) : BitVec 20) ++ 0#12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h128.pc,h128.sp,rfl,rfl⟩)
  have x128 : s132.reg 14 = addr ((((match a.mode with | .phase0 => 2 | .altair => 2 | .bellatrix => 2 | .electra => 2 | .smallAltair => 0 | .smallBellatrix => 0 | .smallElectra => 0) : BitVec 20).toNat * 4096)) := by rw [z128.value];generalize a.mode = pr;cases pr <;> rfl
  have m128 := z128.mem
  have k132 := k128.put z128 (by unfold Guard;decide)
  have b132 : s132.mem = s.mem := by rw [m128];exact b128
  obtain ⟨u136,s136,h136,p132,z132⟩ := writeReg h132 (by decide) (by decide) (addi 14 14 (match a.mode with | .phase0 => 0 | .altair => 0 | .bellatrix => 0 | .electra => 0 | .smallAltair => 64 | .smallBellatrix => 64 | .smallElectra => 64))
    (by generalize a.mode = pr; cases pr <;> decide) (decode132 a.mode _ h132.board) (lantern_store_size.retireAddi _ _ h132.agree h132.board 14 14 (match a.mode with | .phase0 => 0 | .altair => 0 | .bellatrix => 0 | .electra => 0 | .smallAltair => 64 | .smallBellatrix => 64 | .smallElectra => 64)) rfl 14 (by decide)
    (s132.reg 14 + ((match a.mode with | .phase0 => 0 | .altair => 0 | .bellatrix => 0 | .electra => 0 | .smallAltair => 64 | .smallBellatrix => 64 | .smallElectra => 64) : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h132.pc,h132.sp,rfl,rfl⟩)
  have x132 : s136.reg 14 = addr (window a.preset) := by rw [z132.value,x128];unfold Args.mode;cases a.preset <;> cases a.fork <;> rfl
  have m132 := z132.mem
  have k136 := k132.put z132 (by unfold Guard;decide)
  have b136 : s136.mem = s.mem := by rw [m132];exact b132
  obtain ⟨u140,s140,h140,p136,z136⟩ := writeReg h136 (by decide) (by decide) (addi 5 0 0)
    (by generalize a.mode = pr; cases pr <;> decide) (decode136 a.mode _ h136.board) (lantern_store_size.retireAddi _ _ h136.agree h136.board 5 0 0) rfl 5 (by decide)
    (s136.reg 0 + (0 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h136.pc,h136.sp,rfl,rfl⟩)
  have x136 : s140.reg 5 = addr (0) := by rw [z136.value,show s136.reg 0 = 0 from rfl];rfl
  have m136 := z136.mem
  have k140 := k136.put z136 (by unfold Guard;decide)
  have b140 : s140.mem = s.mem := by rw [m136];exact b136
  exact ⟨_,
    _,
    h140,
    (((((p116.join p120).join p124).join p128).join p132).join p136),
    b140,
    k140,
    (by rw [z136.other 10 (by decide), z132.other 10 (by decide), z128.other 10 (by decide), z124.other 10 (by decide), z120.other 10 (by decide), z116.other 10 (by decide), g10]),
    (by rw [z136.other 13 (by decide), z132.other 13 (by decide), z128.other 13 (by decide), z124.other 13 (by decide), z120.other 13 (by decide), z116.other 13 (by decide), g13]),
    (by rw [z136.other 7 (by decide), z132.other 7 (by decide), z128.other 7 (by decide), z124.other 7 (by decide), z120.other 7 (by decide), z116.other 7 (by decide), g7]),
    (by rw [z136.other 17 (by decide), z132.other 17 (by decide), z128.other 17 (by decide), z124.other 17 (by decide), z120.other 17 (by decide), z116.other 17 (by decide), g17]),
    (by rw [z136.other 14 (by decide),x132];rfl),
    (by rw [z136.other 11 (by decide), z132.other 11 (by decide), z128.other 11 (by decide), x124]),
    x136⟩

end Lantern.Proofs.RISCV64.ProcessSlashings
