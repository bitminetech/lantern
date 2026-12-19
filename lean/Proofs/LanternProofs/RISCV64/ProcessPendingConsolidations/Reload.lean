import LanternProofs.ConsolidationsArithmetic
import LanternProofs.ConsolidationsFold
import LanternProofs.RISCV64.ProcessPendingConsolidations.Branches

noncomputable section
namespace Lantern.Proofs.RISCV64.ProcessPendingConsolidations

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProcessPendingConsolidations
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ProcessPendingConsolidations

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Mode}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)

variable {xs : Array UInt64}
def reloadLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    rwEvent e 152 false (cell a (src a idx)) 8,
    quiet e 156]


theorem runReload (ha : admitted e m a) (he : Entry m a)
    (load : u64At s.mem (cell a (src a idx)) = bal xs (src a idx))
    (hi : idx < a.count)
    (h : Ready e a.mode 152 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (ticket a idx))
    (g12 : s.reg 12 = addr (a.count - idx))
    (g13 : s.reg 13 = addr (a.out))
    (g14 : s.reg 14 = addr (following a))
    (g28 : s.reg 28 = addr (queueField a))
    (g7 : s.reg 7 = addr (field a))
    (g17 : s.reg 17 = addr (cell a (src a idx)))
    (g15 : s.reg 15 = addr (cell a (dst a idx)))
    (g5 : s.reg 5 = addr (moved a idx xs)) :
    ∃ v t, Ready e a.mode 160 v t ∧
      Segment e u s v t (reloadLog e a idx) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (ticket a idx) ∧
      t.reg 12 = addr (a.count - idx) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 14 = addr (following a) ∧
      t.reg 28 = addr (queueField a) ∧
      t.reg 7 = addr (field a) ∧
      t.reg 17 = addr (cell a (src a idx)) ∧
      t.reg 15 = addr (cell a (dst a idx)) ∧
      t.reg 5 = addr (moved a idx xs) ∧
      t.reg 16 = addr (debit a idx xs) := by
  let s152 := s
  have h152 : Ready e a.mode 152 u s152 := h
  have k152 : Held e s152 := keep
  have b152 : s152.mem = s.mem := rfl
  obtain ⟨u156,s156,h156,p152,z152⟩ := load8 h152 (by decide) (by decide)
    16 (by decide) 17 0 (by generalize a.mode = pr; cases pr <;> decide) (decode152 a.mode _ h152.board) (cell a (src a idx)) (cellSpan he (he.indices idx hi).1).fit (cellSpan he (he.indices idx hi).1).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((cellSpan he (he.indices idx hi).1).rd q hq))
    (by rw [g17];exact BitVec.add_zero _)
  have x152 : s156.reg 16 = addr (bal xs (src a idx)) :=
    z152.value.trans (congrArg addr (show readLE s152.mem (cell a (src a idx)) 8 = bal xs (src a idx) from by rw [b152];exact load))
  have m152 := z152.mem
  have k156 := k152.put z152 (by unfold Guard;decide)
  have b156 : s156.mem = s.mem := by rw [m152]
  obtain ⟨u160,s160,h160,p156,z156⟩ := writeReg h156 (by decide) (by decide) (alu 16 16 5 .SUB)
    (by generalize a.mode = pr; cases pr <;> decide) (decode156 a.mode _ h156.board) (lantern_validator_room.retireGpr h156.agree h156.board 4 _ 16 _ (exec_RTYPE _ s156 (h156.agree.regs.next _) 5 16 16 .SUB)) rfl 16 (by decide)
    (s156.reg 16 - s156.reg 5) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h156.pc,h156.sp,rfl,rfl⟩)
  have x156 : s160.reg 16 = addr (debit a idx xs) := by rw [z156.value,x152,z152.other 5 (by decide),g5,addrDiff (movedLe ..)];rfl
  have m156 := z156.mem
  have k160 := k156.put z156 (by unfold Guard;decide)
  have b160 : s160.mem = s.mem := by rw [m156];exact b156
  exact ⟨_,
    _,
    h160,
    (p152.join p156),
    b160,
    k160,
    (by rw [z156.other 10 (by decide), z152.other 10 (by decide), g10]),
    (by rw [z156.other 11 (by decide), z152.other 11 (by decide), g11]),
    (by rw [z156.other 12 (by decide), z152.other 12 (by decide), g12]),
    (by rw [z156.other 13 (by decide), z152.other 13 (by decide), g13]),
    (by rw [z156.other 14 (by decide), z152.other 14 (by decide), g14]),
    (by rw [z156.other 28 (by decide), z152.other 28 (by decide), g28]),
    (by rw [z156.other 7 (by decide), z152.other 7 (by decide), g7]),
    (by rw [z156.other 17 (by decide), z152.other 17 (by decide), g17]),
    (by rw [z156.other 15 (by decide), z152.other 15 (by decide), g15]),
    (by rw [z156.other 5 (by decide), z152.other 5 (by decide), g5]),
    x156⟩

end Lantern.Proofs.RISCV64.ProcessPendingConsolidations
