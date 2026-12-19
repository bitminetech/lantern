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
def addLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    rwEvent e 136 false (cell a (dst a idx)) 8,
    quiet e 140,
    quiet e 144]


theorem runAdd (ha : admitted e m a) (he : Entry m a)
    (read : Progress m a s.mem xs)
    (hi : idx < a.count)
    (h : Ready e a.mode 136 u s)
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
    ∃ v t, Ready e a.mode (if 2^64 ≤ credit a idx xs then 244 else 148) v t ∧
      Segment e u s v t (addLog e a idx) ∧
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
      t.reg 16 = addr (credit a idx xs) := by
  let s136 := s
  have h136 : Ready e a.mode 136 u s136 := h
  have k136 : Held e s136 := keep
  have b136 : s136.mem = s.mem := rfl
  obtain ⟨u140,s140,h140,p136,z136⟩ := load8 h136 (by decide) (by decide)
    16 (by decide) 15 0 (by generalize a.mode = pr; cases pr <;> decide) (decode136 a.mode _ h136.board) (cell a (dst a idx)) (cellSpan he (he.indices idx hi).2).fit (cellSpan he (he.indices idx hi).2).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((cellSpan he (he.indices idx hi).2).rd q hq))
    (by rw [g15];exact BitVec.add_zero _)
  have x136 : s140.reg 16 = addr (bal xs (dst a idx)) :=
    z136.value.trans (congrArg addr (show readLE s136.mem (cell a (dst a idx)) 8 = bal xs (dst a idx) from by rw [b136];exact read.stored.2 _ (he.indices idx hi).2))
  have m136 := z136.mem
  have k140 := k136.put z136 (by unfold Guard;decide)
  have b140 : s140.mem = s.mem := by rw [m136]
  obtain ⟨u144,s144,h144,p140,z140⟩ := writeReg h140 (by decide) (by decide) (alu 16 16 5 .ADD)
    (by generalize a.mode = pr; cases pr <;> decide) (decode140 a.mode _ h140.board) (lantern_store_size.retireAdd _ _ h140.agree h140.board 16 16 5) rfl 16 (by decide)
    (s140.reg 16 + s140.reg 5) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h140.pc,h140.sp,rfl,rfl⟩)
  have x140 : s144.reg 16 = addr (credit a idx xs) := by rw [z140.value,x136,z136.other 5 (by decide),g5];exact (BitVec.ofNat_add (bal xs (dst a idx)) (moved a idx xs)).symm
  have m140 := z140.mem
  have k144 := k140.put z140 (by unfold Guard;decide)
  have b144 : s144.mem = s.mem := by rw [m140];exact b140
  obtain ⟨u148,s148,h148,p144,m144,r144⟩ := jump144 h144 (2^64 ≤ credit a idx xs) (by rw [x140,z140.other 5 (by decide),z136.other 5 (by decide),g5];exact carry _ _ _)
  have k148 : Held e s148 := fun d hd ne => (r144 _).trans (k144 d hd ne)
  have b148 : s148.mem = s.mem := by rw [m144];exact b144
  exact ⟨_,
    _,
    h148,
    ((p136.join p140).join p144),
    b148,
    k148,
    (by rw [r144 10, z140.other 10 (by decide), z136.other 10 (by decide), g10]),
    (by rw [r144 11, z140.other 11 (by decide), z136.other 11 (by decide), g11]),
    (by rw [r144 12, z140.other 12 (by decide), z136.other 12 (by decide), g12]),
    (by rw [r144 13, z140.other 13 (by decide), z136.other 13 (by decide), g13]),
    (by rw [r144 14, z140.other 14 (by decide), z136.other 14 (by decide), g14]),
    (by rw [r144 28, z140.other 28 (by decide), z136.other 28 (by decide), g28]),
    (by rw [r144 7, z140.other 7 (by decide), z136.other 7 (by decide), g7]),
    (by rw [r144 17, z140.other 17 (by decide), z136.other 17 (by decide), g17]),
    (by rw [r144 15, z140.other 15 (by decide), z136.other 15 (by decide), g15]),
    (by rw [r144 5, z140.other 5 (by decide), z136.other 5 (by decide), g5]),
    (by rw [r144 16, x140])⟩

end Lantern.Proofs.RISCV64.ProcessPendingConsolidations
