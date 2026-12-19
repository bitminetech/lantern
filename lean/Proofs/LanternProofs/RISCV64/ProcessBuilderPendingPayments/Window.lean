import LanternProofs.BuilderPaymentsArithmetic
import LanternProofs.BuilderPaymentsRotation
import LanternProofs.RISCV64.ProcessBuilderPendingPayments.Branches

noncomputable section
namespace Lantern.Proofs.RISCV64.ProcessBuilderPendingPayments

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProcessBuilderPendingPayments
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ProcessBuilderPendingPayments

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)

variable {acc : Nat}
def windowLog (e : Env) (_a : Args) : List Event := [
    quiet e 196,
    quiet e 200,
    quiet e 204,
    quiet e 208]


theorem runWindow (_ha : admitted e m a) (_he : Entry m a)
    (h : Ready e a.preset 196 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g13 : s.reg 13 = addr (a.out))
    (g15 : s.reg 15 = addr (entryAt a a.count))
    (g16 : s.reg 16 = addr (a.count))
    (g28 : s.reg 28 = addr (header a))
    (g14 : s.reg 14 = addr (quorum a)) :
    ∃ v t, Ready e a.preset 212 v t ∧
      Segment e u s v t (windowLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (pay a (7*0)) ∧
      t.reg 12 = addr (slots a-0) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 14 = addr (quorum a) ∧
      t.reg 15 = addr (entryAt a (a.count+0)) ∧
      t.reg 16 = addr (a.count+0) ∧
      t.reg 28 = addr (header a) := by
  let s196 := s
  have h196 : Ready e a.preset 196 u s196 := h
  have k196 : Held e s196 := keep
  have b196 : s196.mem = s.mem := rfl
  obtain ⟨u200,s200,h200,p196,z196⟩ := writeReg h196 (by decide) (by decide) (high 11 (if a.preset = .mainnet then 669 else 3))
    (by generalize a.preset = pr; cases pr <;> decide) (decode196 a.preset _ h196.board) (lantern_validator_room.retireGpr h196.agree h196.board 4 _ 11 _ (run_UTYPE_LUI _ (if a.preset = .mainnet then 669 else 3) 11)) rfl 11 (by decide)
    ((((if a.preset = .mainnet then 669 else 3) : BitVec 20) ++ 0#12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h196.pc,h196.sp,rfl,rfl⟩)
  have x196 : s200.reg 11 = addr ((((if a.preset = .mainnet then 669 else 3) : BitVec 20).toNat * 4096)) := by rw [z196.value];generalize a.preset = pr;cases pr <;> rfl
  have m196 := z196.mem
  have k200 := k196.put z196 (by unfold Guard;decide)
  have b200 : s200.mem = s.mem := by rw [m196]
  obtain ⟨u204,s204,h204,p200,z200⟩ := writeReg h200 (by decide) (by decide) (addi 11 11 (if a.preset = .mainnet then 2320 else 2456))
    (by generalize a.preset = pr; cases pr <;> decide) (decode200 a.preset _ h200.board) (lantern_store_size.retireAddi _ _ h200.agree h200.board 11 11 (if a.preset = .mainnet then 2320 else 2456)) rfl 11 (by decide)
    (s200.reg 11 + ((if a.preset = .mainnet then 2320 else 2456) : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h200.pc,h200.sp,rfl,rfl⟩)
  have x200 : s204.reg 11 = addr (payOffset a.preset) := by rw [z200.value,x196];generalize a.preset = pr;cases pr <;> rfl
  have m200 := z200.mem
  have k204 := k200.put z200 (by unfold Guard;decide)
  have b204 : s204.mem = s.mem := by rw [m200];exact b200
  obtain ⟨u208,s208,h208,p204,z204⟩ := writeReg h204 (by decide) (by decide) (alu 11 10 11 .ADD)
    (by generalize a.preset = pr; cases pr <;> decide) (decode204 a.preset _ h204.board) (lantern_store_size.retireAdd _ _ h204.agree h204.board 11 10 11) rfl 11 (by decide)
    (s204.reg 10 + s204.reg 11) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h204.pc,h204.sp,rfl,rfl⟩)
  have x204 : s208.reg 11 = addr (pay a (7*0)) := by rw [z204.value,z200.other 10 (by decide),z196.other 10 (by decide),g10,x200];exact plusAddr (a.state) (payOffset a.preset) (pay a (7*0)) (by unfold pay;omega)
  have m204 := z204.mem
  have k208 := k204.put z204 (by unfold Guard;decide)
  have b208 : s208.mem = s.mem := by rw [m204];exact b204
  obtain ⟨u212,s212,h212,p208,z208⟩ := writeReg h208 (by decide) (by decide) (addi 12 0 (if a.preset = .mainnet then 32 else 8))
    (by generalize a.preset = pr; cases pr <;> decide) (decode208 a.preset _ h208.board) (lantern_store_size.retireAddi _ _ h208.agree h208.board 12 0 (if a.preset = .mainnet then 32 else 8)) rfl 12 (by decide)
    (s208.reg 0 + ((if a.preset = .mainnet then 32 else 8) : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h208.pc,h208.sp,rfl,rfl⟩)
  have x208 : s212.reg 12 = addr (slots a) := by rw [z208.value,show s208.reg 0 = 0 from rfl];unfold slots;generalize a.preset = pr;cases pr <;> rfl
  have m208 := z208.mem
  have k212 := k208.put z208 (by unfold Guard;decide)
  have b212 : s212.mem = s.mem := by rw [m208];exact b208
  exact ⟨_,
    _,
    h212,
    (((p196.join p200).join p204).join p208),
    b212,
    k212,
    (by rw [z208.other 10 (by decide), z204.other 10 (by decide), z200.other 10 (by decide), z196.other 10 (by decide), g10]),
    (by rw [z208.other 11 (by decide), x204]),
    (by rw [x208];rfl),
    (by rw [z208.other 13 (by decide), z204.other 13 (by decide), z200.other 13 (by decide), z196.other 13 (by decide), g13]),
    (by rw [z208.other 14 (by decide), z204.other 14 (by decide), z200.other 14 (by decide), z196.other 14 (by decide), g14]),
    (by rw [z208.other 15 (by decide),z204.other 15 (by decide),z200.other 15 (by decide),z196.other 15 (by decide),g15];rfl),
    (by rw [z208.other 16 (by decide),z204.other 16 (by decide),z200.other 16 (by decide),z196.other 16 (by decide),g16];rfl),
    (by rw [z208.other 28 (by decide), z204.other 28 (by decide), z200.other 28 (by decide), z196.other 28 (by decide), g28])⟩

end Lantern.Proofs.RISCV64.ProcessBuilderPendingPayments
