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

def countLog (e : Env) (a : Args) : List Event := [
    rwEvent e 112 false (a.out+32) 8,
    quiet e 116,
    quiet e 120]


theorem runCount (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem ws next k) (small : ws.size ≤ limit a)
    (h : Ready e a.mode 112 u s)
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
    (g15 : s.reg 15 = addr (pending a k)) :
    ∃ v t, Ready e a.mode (if portion a ≤ ws.size then 588 else 124) v t ∧
      Segment e u s v t (countLog e a) ∧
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
      t.reg 5 = addr (ws.size) := by
  let s112 := s
  have h112 : Ready e a.mode 112 u s112 := h
  have k112 : Held e s112 := keep
  have b112 : s112.mem = s.mem := rfl
  have hk := pub.done.1
  have read := frame pub small
  obtain ⟨u116,s116,h116,p112,z112⟩ := load8 h112 (by decide) (by decide)
    5 (by decide) 14 32 (by generalize a.mode = pr; cases pr <;> decide) (decode112 a.mode _ h112.board) (a.out+32) (outSpan he (off:=32) (by decide) (by decide)).fit ((outSpan he (off:=32) (by decide) (by decide)).aligned rfl)
    (fun q hq => by rw [← ha.1.read]; exact (ha.2.writePerm q ((outSpan he (off:=32) (by decide) (by decide)).wr q hq)).1)
    (by rw [g14];exact (BitVec.ofNat_add (a.out) 32).symm)
  have x112 : s116.reg 5 = addr (ws.size) :=
    z112.value.trans (congrArg addr (show readLE s112.mem (a.out+32) 8 = ws.size from by rw [b112];exact pub.count.2))
  have m112 := z112.mem
  have k116 := k112.put z112 (by unfold Guard;decide)
  have b116 : s116.mem = s.mem := by rw [m112]
  obtain ⟨u120,s120,h120,p116,z116⟩ := writeReg h116 (by decide) (by decide) (addi 16 0 (if a.mode.preset = .mainnet then 8 else 2))
    (by generalize a.mode = pr; cases pr <;> decide) (decode116 a.mode _ h116.board) (lantern_store_size.retireAddi _ _ h116.agree h116.board 16 0 (if a.mode.preset = .mainnet then 8 else 2)) rfl 16 (by decide)
    (s116.reg 0 + ((if a.mode.preset = .mainnet then 8 else 2) : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h116.pc,h116.sp,rfl,rfl⟩)
  have x116 : s120.reg 16 = addr (portion a) := by rw [z116.value,show s116.reg 0 = 0 from rfl];rw [modePreset];unfold portion;cases a.preset <;> rfl
  have m116 := z116.mem
  have k120 := k116.put z116 (by unfold Guard;decide)
  have b120 : s120.mem = s.mem := by rw [m116];exact b116
  obtain ⟨u124,s124,h124,p120,m120,r120⟩ := jump120 h120 (portion a ≤ ws.size) (by rw [z116.other 5 (by decide),x112,addrVal (Nat.lt_of_le_of_lt small (limitLt a)),x116,addrVal (maxLt a)])
  have k124 : Held e s124 := fun d hd ne => (r120 _).trans (k120 d hd ne)
  have b124 : s124.mem = s.mem := by rw [m120];exact b120
  exact ⟨_,
    _,
    h124,
    ((p112.join p116).join p120),
    b124,
    k124,
    (by rw [r120 10, z116.other 10 (by decide), z112.other 10 (by decide), g10]),
    (by rw [r120 12, z116.other 12 (by decide), z112.other 12 (by decide), g12]),
    (by rw [r120 14, z116.other 14 (by decide), z112.other 14 (by decide), g14]),
    (by rw [r120 28, z116.other 28 (by decide), z112.other 28 (by decide), g28]),
    (by rw [r120 31, z116.other 31 (by decide), z112.other 31 (by decide), g31]),
    (by rw [r120 6, z116.other 6 (by decide), z112.other 6 (by decide), g6]),
    (by rw [r120 7, z116.other 7 (by decide), z112.other 7 (by decide), g7]),
    (by rw [r120 29, z116.other 29 (by decide), z112.other 29 (by decide), g29]),
    (by rw [r120 30, z116.other 30 (by decide), z112.other 30 (by decide), g30]),
    (by rw [r120 15, z116.other 15 (by decide), z112.other 15 (by decide), g15]),
    (by rw [r120 5, z116.other 5 (by decide), x112])⟩

end Lantern.Proofs.RISCV64.GetPendingPartialWithdrawals
