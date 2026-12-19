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
def forkLog (e : Env) (_a : Args) : List Event := [
    quiet e 192,
    quiet e 196,
    quiet e 200,
    quiet e 204,
    quiet e 208]


theorem runFork (_ha : admitted e m a) (_he : Entry m a)
    (h : Ready e a.mode 192 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g13 : s.reg 13 = addr (a.out))
    (g7 : s.reg 7 = addr (field a))
    (g17 : s.reg 17 = addr (stake a))
    (g5 : s.reg 5 = addr (adjusted a)) :
    ∃ v t, Ready e a.mode (if modern a.fork = false then 224 else 212) v t ∧
      Segment e u s v t (forkLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 7 = addr (field a) ∧
      t.reg 17 = addr (stake a) ∧
      t.reg 28 = addr (1000000000) ∧
      t.reg 16 = addr (adjusted a) := by
  let s192 := s
  have h192 : Ready e a.mode 192 u s192 := h
  have k192 : Held e s192 := keep
  have b192 : s192.mem = s.mem := rfl
  obtain ⟨u196,s196,h196,p192,z192⟩ := writeReg h192 (by decide) (by decide) (addi 16 5 0)
    (by generalize a.mode = pr; cases pr <;> decide) (decode192 a.mode _ h192.board) (lantern_store_size.retireAddi _ _ h192.agree h192.board 16 5 0) rfl 16 (by decide)
    (s192.reg 5 + (0 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h192.pc,h192.sp,rfl,rfl⟩)
  have x192 : s196.reg 16 = addr (adjusted a) := by rw [z192.value,g5];exact BitVec.add_zero _
  have m192 := z192.mem
  have k196 := k192.put z192 (by unfold Guard;decide)
  have b196 : s196.mem = s.mem := by rw [m192]
  obtain ⟨u200,s200,h200,p196,z196⟩ := writeReg h196 (by decide) (by decide) (high 28 244141)
    (by generalize a.mode = pr; cases pr <;> decide) (decode196 a.mode _ h196.board) (lantern_validator_room.retireGpr h196.agree h196.board 4 _ 28 _ (run_UTYPE_LUI _ 244141 28)) rfl 28 (by decide)
    (((244141 : BitVec 20) ++ 0#12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h196.pc,h196.sp,rfl,rfl⟩)
  have x196 : s200.reg 28 = addr (((244141 : BitVec 20).toNat * 4096)) := by rw [z196.value];generalize a.mode = pr;cases pr <;> rfl
  have m196 := z196.mem
  have k200 := k196.put z196 (by unfold Guard;decide)
  have b200 : s200.mem = s.mem := by rw [m196];exact b196
  obtain ⟨u204,s204,h204,p200,z200⟩ := writeReg h200 (by decide) (by decide) (addi 28 28 2560)
    (by generalize a.mode = pr; cases pr <;> decide) (decode200 a.mode _ h200.board) (lantern_store_size.retireAddi _ _ h200.agree h200.board 28 28 2560) rfl 28 (by decide)
    (s200.reg 28 + (2560 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h200.pc,h200.sp,rfl,rfl⟩)
  have x200 : s204.reg 28 = addr (1000000000) := by rw [z200.value,x196];rfl
  have m200 := z200.mem
  have k204 := k200.put z200 (by unfold Guard;decide)
  have b204 : s204.mem = s.mem := by rw [m200];exact b200
  obtain ⟨u208,s208,h208,p204,z204⟩ := writeReg h204 (by decide) (by decide) (addi 12 0 (match a.mode with | .phase0 => 0 | .altair => 0 | .bellatrix => 0 | .electra => 1 | .smallAltair => 0 | .smallBellatrix => 0 | .smallElectra => 1))
    (by generalize a.mode = pr; cases pr <;> decide) (decode204 a.mode _ h204.board) (lantern_store_size.retireAddi _ _ h204.agree h204.board 12 0 (match a.mode with | .phase0 => 0 | .altair => 0 | .bellatrix => 0 | .electra => 1 | .smallAltair => 0 | .smallBellatrix => 0 | .smallElectra => 1)) rfl 12 (by decide)
    (s204.reg 0 + ((match a.mode with | .phase0 => 0 | .altair => 0 | .bellatrix => 0 | .electra => 1 | .smallAltair => 0 | .smallBellatrix => 0 | .smallElectra => 1) : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h204.pc,h204.sp,rfl,rfl⟩)
  have x204 : s208.reg 12 = addr (forkBit a) := by rw [z204.value,show s204.reg 0 = 0 from rfl];unfold forkBit;unfold Args.mode;cases a.preset <;> cases a.fork <;> rfl
  have m204 := z204.mem
  have k208 := k204.put z204 (by unfold Guard;decide)
  have b208 : s208.mem = s.mem := by rw [m204];exact b204
  obtain ⟨u212,s212,h212,p208,m208,r208⟩ := jump208 h208 (modern a.fork = false) (by rw [x204,show s208.reg 0 = 0 from rfl];exact forkZero a)
  have k212 : Held e s212 := fun d hd ne => (r208 _).trans (k208 d hd ne)
  have b212 : s212.mem = s.mem := by rw [m208];exact b208
  exact ⟨_,
    _,
    h212,
    ((((p192.join p196).join p200).join p204).join p208),
    b212,
    k212,
    (by rw [r208 10, z204.other 10 (by decide), z200.other 10 (by decide), z196.other 10 (by decide), z192.other 10 (by decide), g10]),
    (by rw [r208 13, z204.other 13 (by decide), z200.other 13 (by decide), z196.other 13 (by decide), z192.other 13 (by decide), g13]),
    (by rw [r208 7, z204.other 7 (by decide), z200.other 7 (by decide), z196.other 7 (by decide), z192.other 7 (by decide), g7]),
    (by rw [r208 17, z204.other 17 (by decide), z200.other 17 (by decide), z196.other 17 (by decide), z192.other 17 (by decide), g17]),
    (by rw [r208 28, z204.other 28 (by decide), x200]),
    (by rw [r208 16, z204.other 16 (by decide), z200.other 16 (by decide), z196.other 16 (by decide), x192])⟩

end Lantern.Proofs.RISCV64.ProcessSlashings
