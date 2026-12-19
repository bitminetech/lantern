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
def rateLog (e : Env) (_a : Args) : List Event := [
    quiet e 212,
    quiet e 216,
    quiet e 220]


theorem runRate (_ha : admitted e m a) (_he : Entry m a)
    (ok : safe a)
    (_later : modern a.fork = true)
    (h : Ready e a.mode 212 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g13 : s.reg 13 = addr (a.out))
    (g7 : s.reg 7 = addr (field a))
    (g17 : s.reg 17 = addr (stake a))
    (g28 : s.reg 28 = addr (1000000000))
    (g16 : s.reg 16 = addr (adjusted a)) :
    ∃ v t, Ready e a.mode 224 v t ∧
      Segment e u s v t (rateLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 7 = addr (field a) ∧
      t.reg 28 = addr (1000000000) ∧
      t.reg 16 = addr (adjusted a / (stake a / 1000000000)) ∧
      t.reg 17 = addr (0) := by
  let s212 := s
  have h212 : Ready e a.mode 212 u s212 := h
  have k212 : Held e s212 := keep
  have b212 : s212.mem = s.mem := rfl
  obtain ⟨u216,s216,h216,p212,z212⟩ := writeReg h212 (by decide) (by decide) (.Make_instruction_D (.DIV (.Regidx 28,.Regidx 17,.Regidx 14,true)))
    (by generalize a.mode = pr; cases pr <;> decide) (decode212 a.mode _ h212.board) (lantern_validator_room.retireGpr h212.agree h212.board 4 _ 14 _ (exec_DIVU _ _ (h212.agree.regs.next _) 28 17 14 (by rw [g28,Ne,addrZero (show 1000000000 < 2^64 by decide)];exact (by decide : (1000000000:Nat) ≠ 0)))) rfl 14 (by decide)
    (BitVec.ofNat 64 ((s212.reg 17).toNat / (s212.reg 28).toNat)) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h212.pc,h212.sp,rfl,rfl⟩)
  have x212 : s216.reg 14 = addr (stake a / 1000000000) := by rw [z212.value,g17,g28,addrVal (stakeLt ok),addrVal (show 1000000000 < 2^64 by decide)]
  have m212 := z212.mem
  have k216 := k212.put z212 (by unfold Guard;decide)
  have b216 : s216.mem = s.mem := by rw [m212]
  obtain ⟨u220,s220,h220,p216,z216⟩ := writeReg h216 (by decide) (by decide) (.Make_instruction_D (.DIV (.Regidx 14,.Regidx 16,.Regidx 16,true)))
    (by generalize a.mode = pr; cases pr <;> decide) (decode216 a.mode _ h216.board) (lantern_validator_room.retireGpr h216.agree h216.board 4 _ 16 _ (exec_DIVU _ _ (h216.agree.regs.next _) 14 16 16 (by rw [x212,Ne,addrZero (divUnitLt ok)];exact (divUnitNz a)))) rfl 16 (by decide)
    (BitVec.ofNat 64 ((s216.reg 16).toNat / (s216.reg 14).toNat)) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h216.pc,h216.sp,rfl,rfl⟩)
  have x216 : s220.reg 16 = addr (adjusted a / (stake a / 1000000000)) := by rw [z216.value,z212.other 16 (by decide),g16,x212,addrVal (capLt ok),addrVal (divUnitLt ok)]
  have m216 := z216.mem
  have k220 := k216.put z216 (by unfold Guard;decide)
  have b220 : s220.mem = s.mem := by rw [m216];exact b216
  obtain ⟨u224,s224,h224,p220,z220⟩ := writeReg h220 (by decide) (by decide) (addi 17 0 0)
    (by generalize a.mode = pr; cases pr <;> decide) (decode220 a.mode _ h220.board) (lantern_store_size.retireAddi _ _ h220.agree h220.board 17 0 0) rfl 17 (by decide)
    (s220.reg 0 + (0 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h220.pc,h220.sp,rfl,rfl⟩)
  have x220 : s224.reg 17 = addr (0) := by rw [z220.value,show s220.reg 0 = 0 from rfl];rfl
  have m220 := z220.mem
  have k224 := k220.put z220 (by unfold Guard;decide)
  have b224 : s224.mem = s.mem := by rw [m220];exact b220
  exact ⟨_,
    _,
    h224,
    ((p212.join p216).join p220),
    b224,
    k224,
    (by rw [z220.other 10 (by decide), z216.other 10 (by decide), z212.other 10 (by decide), g10]),
    (by rw [z220.other 13 (by decide), z216.other 13 (by decide), z212.other 13 (by decide), g13]),
    (by rw [z220.other 7 (by decide), z216.other 7 (by decide), z212.other 7 (by decide), g7]),
    (by rw [z220.other 28 (by decide), z216.other 28 (by decide), z212.other 28 (by decide), g28]),
    (by rw [z220.other 16 (by decide), x216]),
    x220⟩

end Lantern.Proofs.RISCV64.ProcessSlashings
