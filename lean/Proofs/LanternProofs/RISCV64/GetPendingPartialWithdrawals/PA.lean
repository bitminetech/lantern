import LanternProofs.PartialSweepAmounts
import LanternProofs.GetPendingPartialWithdrawals
import LanternProofs.RISCV64.GetPendingPartialWithdrawals.Flags

noncomputable section
namespace Lantern.Proofs.RISCV64.GetPendingPartialWithdrawals

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GetPendingPartialWithdrawals
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.GetPendingPartialWithdrawals

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Mode}


variable {idx : Nat}


open Lantern.Reference.GetBuilderWithdrawals (listBytes maxCount)
open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)
open Lantern.Reference.GetIndexForNewBuilder (u64At_lt)
open EthLib.Consensus (Withdrawal)
variable {ws : Array Withdrawal} {next : UInt64} {sum : UInt64} {j : Nat}

def paLog (e : Env) (a : Args) (j : Nat) : List Event := [
    rwEvent e 172 false (cursor a j+64) 8,
    quiet e 176,
    quiet e 180]


theorem runPA (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem ws next k) (small : ws.size ≤ limit a)
    {w : Withdrawal} (row : (prior m a)[j]? = some w)
    (h : Ready e a.mode 172 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g12 : s.reg 12 = addr (a.prior))
    (g14 : s.reg 14 = addr (a.out))
    (g28 : s.reg 28 = addr (a.used))
    (g31 : s.reg 31 = addr (limit a))
    (g6 : s.reg 6 = addr (field a))
    (g7 : s.reg 7 = addr (a.validators))
    (g29 : s.reg 29 = addr (a.queued))
    (g30 : s.reg 30 = addr (epoch a))
    (g15 : s.reg 15 = addr (pending a k))
    (g17 : s.reg 17 = addr (idx))
    (g11 : s.reg 11 = addr (sum.toNat))
    (g13 : s.reg 13 = addr (cursor a j))
    (g16 : s.reg 16 = addr (n+1)) :
    ∃ v t, Ready e a.mode (if 2^64 ≤ sum.toNat+w.amount.toNat then 620 else 184) v t ∧
      Segment e u s v t (paLog e a j) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 12 = addr (a.prior) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 28 = addr (a.used) ∧
      t.reg 31 = addr (limit a) ∧
      t.reg 6 = addr (field a) ∧
      t.reg 7 = addr (a.validators) ∧
      t.reg 29 = addr (a.queued) ∧
      t.reg 30 = addr (epoch a) ∧
      t.reg 15 = addr (pending a k) ∧
      t.reg 17 = addr (idx) ∧
      t.reg 11 = addr (sum.toNat+w.amount.toNat) ∧
      t.reg 13 = addr (cursor a j) ∧
      t.reg 16 = addr (n+1) := by
  let s172 := s
  have h172 : Ready e a.mode 172 u s172 := h
  have k172 : Held e s172 := keep
  have b172 : s172.mem = s.mem := rfl
  have hk := pub.done.1
  have read := frame pub small
  have ahead := priorRow row
  obtain ⟨u176,s176,h176,p172,z172⟩ := load8 h172 (by decide) (by decide)
    5 (by decide) 13 64 (by generalize a.mode = pr; cases pr <;> decide) (decode172 a.mode _ h172.board) (cursor a j+64) (priorAligned he ahead.1 (off:=64) (by decide) (by decide)).fit (priorAligned he ahead.1 (off:=64) (by decide) (by decide)).aligned
    (fun q hrd => by rw [← ha.1.read]; exact ha.2.readPerm q ((priorAligned he ahead.1 (off:=64) (by decide) (by decide)).rd q hrd))
    (by rw [g13];exact (BitVec.ofNat_add (cursor a j) 64).symm)
  have x172 : s176.reg 5 = addr (w.amount.toNat) :=
    z172.value.trans (congrArg addr (show readLE s172.mem (cursor a j+64) 8 = w.amount.toNat from by rw [b172];exact (read.read he (priorAligned he ahead.1 (off:=64) (by decide) (by decide)).toInput).trans ahead.2.2))
  have m172 := z172.mem
  have k176 := k172.put z172 (by unfold Guard;decide)
  have b176 : s176.mem = s.mem := by rw [m172]
  obtain ⟨u180,s180,h180,p176,z176⟩ := writeReg h176 (by decide) (by decide) (alu 11 11 5 .ADD)
    (by generalize a.mode = pr; cases pr <;> decide) (decode176 a.mode _ h176.board) (lantern_store_size.retireAdd _ _ h176.agree h176.board 11 11 5) rfl 11 (by decide)
    (s176.reg 11 + s176.reg 5) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h176.pc,h176.sp,rfl,rfl⟩)
  have x176 : s180.reg 11 = addr (sum.toNat+w.amount.toNat) := by rw [z176.value,z172.other 11 (by decide),g11,x172];exact (BitVec.ofNat_add (sum.toNat) (w.amount.toNat)).symm
  have m176 := z176.mem
  have k180 := k176.put z176 (by unfold Guard;decide)
  have b180 : s180.mem = s.mem := by rw [m176];exact b176
  obtain ⟨u184,s184,h184,p180,m180,r180⟩ := jump180 h180 (2^64 ≤ sum.toNat+w.amount.toNat) (by rw [x176,z176.other 5 (by decide),x172];exact carry _ _)
  have k184 : Held e s184 := fun d hd ne => (r180 _).trans (k180 d hd ne)
  have b184 : s184.mem = s.mem := by rw [m180];exact b180
  exact ⟨_,
    _,
    h184,
    ((p172.join p176).join p180),
    b184,
    k184,
    (by rw [r180 10, z176.other 10 (by decide), z172.other 10 (by decide), g10]),
    (by rw [r180 12, z176.other 12 (by decide), z172.other 12 (by decide), g12]),
    (by rw [r180 14, z176.other 14 (by decide), z172.other 14 (by decide), g14]),
    (by rw [r180 28, z176.other 28 (by decide), z172.other 28 (by decide), g28]),
    (by rw [r180 31, z176.other 31 (by decide), z172.other 31 (by decide), g31]),
    (by rw [r180 6, z176.other 6 (by decide), z172.other 6 (by decide), g6]),
    (by rw [r180 7, z176.other 7 (by decide), z172.other 7 (by decide), g7]),
    (by rw [r180 29, z176.other 29 (by decide), z172.other 29 (by decide), g29]),
    (by rw [r180 30, z176.other 30 (by decide), z172.other 30 (by decide), g30]),
    (by rw [r180 15, z176.other 15 (by decide), z172.other 15 (by decide), g15]),
    (by rw [r180 17, z176.other 17 (by decide), z172.other 17 (by decide), g17]),
    (by rw [r180 11, x176]),
    (by rw [r180 13, z176.other 13 (by decide), z172.other 13 (by decide), g13]),
    (by rw [r180 16, z176.other 16 (by decide), z172.other 16 (by decide), g16])⟩

end Lantern.Proofs.RISCV64.GetPendingPartialWithdrawals
