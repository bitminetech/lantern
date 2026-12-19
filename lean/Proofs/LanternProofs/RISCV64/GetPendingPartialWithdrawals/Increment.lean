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

def incrementLog (e : Env) (a : Args) : List Event := [
    rwEvent e 572 false (a.out+8) 8,
    quiet e 576,
    rwEvent e 580 true (a.out+8) 8,
    quiet e 584]


theorem runIncrement (ha : admitted e m a) (he : Entry m a)
    (inc : k+1 < 2^64) (pub : Published m a s.mem ws next k) (small : ws.size ≤ limit a)
    (h : Ready e a.mode 572 u s)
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
    (g15 : s.reg 15 = addr (pending a (k+1))) :
    ∃ v t, Ready e a.mode 104 v t ∧
      Segment e u s v t (incrementLog e a) ∧
      Published m a t.mem ws next (k+1) ∧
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
      t.reg 15 = addr (pending a (k+1)) := by
  let s572 := s
  have h572 : Ready e a.mode 572 u s572 := h
  have k572 : Held e s572 := keep
  have b572 : s572.mem = s.mem := rfl
  obtain ⟨u576,s576,h576,p572,z572⟩ := load8 h572 (by decide) (by decide)
    5 (by decide) 14 8 (by generalize a.mode = pr; cases pr <;> decide) (decode572 a.mode _ h572.board) (a.out+8) (outSpan he (off:=8) (by decide) (by decide)).fit ((outSpan he (off:=8) (by decide) (by decide)).aligned rfl)
    (fun q hq => by rw [← ha.1.read]; exact (ha.2.writePerm q ((outSpan he (off:=8) (by decide) (by decide)).wr q hq)).1)
    (by rw [g14];exact (BitVec.ofNat_add (a.out) 8).symm)
  have x572 : s576.reg 5 = addr (k) :=
    z572.value.trans (congrArg addr (show readLE s572.mem (a.out+8) 8 = k from by rw [b572];exact pub.done.2))
  have m572 := z572.mem
  have k576 := k572.put z572 (by unfold Guard;decide)
  have b576 : s576.mem = s.mem := by rw [m572]
  obtain ⟨u580,s580,h580,p576,z576⟩ := writeReg h576 (by decide) (by decide) (addi 5 5 1)
    (by generalize a.mode = pr; cases pr <;> decide) (decode576 a.mode _ h576.board) (lantern_store_size.retireAddi _ _ h576.agree h576.board 5 5 1) rfl 5 (by decide)
    (s576.reg 5 + (1 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h576.pc,h576.sp,rfl,rfl⟩)
  have x576 : s580.reg 5 = addr (k+1) := by rw [z576.value,x572];exact (BitVec.ofNat_add k 1).symm
  have m576 := z576.mem
  have k580 := k576.put z576 (by unfold Guard;decide)
  have b580 : s580.mem = s.mem := by rw [m576];exact b576
  obtain ⟨u584,s584,h584,p580,r580,wr580⟩ := storeOutput ha h580 (by decide) (by decide)
    5 14 8 (by generalize a.mode = pr; cases pr <;> decide) (decode580 a.mode _ h580.board)
    (outSpan he (off:=8) (by decide) (by decide)).fit ((outSpan he (off:=8) (by decide) (by decide)).aligned rfl) (by rw [z576.other 14 (by decide),z572.other 14 (by decide),g14];exact (BitVec.ofNat_add (a.out) 8).symm)
    (outSpan he (off:=8) (by decide) (by decide)).wr (x:=k+1) x576 inc
  have k584 : Held e s584 := fun d hd ne => (r580 _).trans (k580 d hd ne)
  rw [b580] at wr580
  have b584 := wr580
  obtain ⟨u588,s588,h588,p584,m584,r584⟩ := jump584 h584
  have k588 : Held e s588 := fun d hd ne => (r584 _).trans (k584 d hd ne)
  have b588 := b584
  rw [← show s588.mem = s584.mem by rw [m584]] at b588
  exact ⟨_,
    _,
    h588,
    (((p572.join p576).join p580).join p584),
    processed he pub small b588,
    k588,
    (by rw [r584 10, r580 10, z576.other 10 (by decide), z572.other 10 (by decide), g10]),
    (by rw [r584 12, r580 12, z576.other 12 (by decide), z572.other 12 (by decide), g12]),
    (by rw [r584 14, r580 14, z576.other 14 (by decide), z572.other 14 (by decide), g14]),
    (by rw [r584 28, r580 28, z576.other 28 (by decide), z572.other 28 (by decide), g28]),
    (by rw [r584 31, r580 31, z576.other 31 (by decide), z572.other 31 (by decide), g31]),
    (by rw [r584 6, r580 6, z576.other 6 (by decide), z572.other 6 (by decide), g6]),
    (by rw [r584 7, r580 7, z576.other 7 (by decide), z572.other 7 (by decide), g7]),
    (by rw [r584 29, r580 29, z576.other 29 (by decide), z572.other 29 (by decide), g29]),
    (by rw [r584 30, r580 30, z576.other 30 (by decide), z572.other 30 (by decide), g30]),
    (by rw [r584 15, r580 15, z576.other 15 (by decide), z572.other 15 (by decide), g15])⟩

end Lantern.Proofs.RISCV64.GetPendingPartialWithdrawals
