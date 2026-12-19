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

def balanceLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    rwEvent e 240 false (field a+16) 8,
    quiet e 244,
    quiet e 248,
    quiet e 252,
    rwEvent e 256 false (account a idx) 8,
    quiet e 260]


theorem runBalance (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem ws next k) (small : ws.size ≤ limit a)
    (hi : idx < a.validators)
    (h : Ready e a.mode 240 u s)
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
    (g11 : s.reg 11 = addr (sum.toNat)) :
    ∃ v t, Ready e a.mode (if balance m a idx < sum.toNat then 620 else 264) v t ∧
      Segment e u s v t (balanceLog e a idx) ∧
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
      t.reg 11 = addr (sum.toNat) ∧
      t.reg 5 = addr (balance m a idx) := by
  let s240 := s
  have h240 : Ready e a.mode 240 u s240 := h
  have k240 : Held e s240 := keep
  have b240 : s240.mem = s.mem := rfl
  have hk := pub.done.1
  have read := frame pub small
  obtain ⟨u244,s244,h244,p240,z240⟩ := load8 h240 (by decide) (by decide)
    13 (by decide) 6 16 (by generalize a.mode = pr; cases pr <;> decide) (decode240 a.mode _ h240.board) (field a+16) (fieldSpan he (off:=16) (by decide) (by decide)).fit (fieldSpan he (off:=16) (by decide) (by decide)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((fieldSpan he (off:=16) (by decide) (by decide)).rd q hq))
    (by rw [g6];exact (BitVec.ofNat_add (field a) 16).symm)
  have x240 : s244.reg 13 = addr (a.funds) :=
    z240.value.trans (congrArg addr (show readLE s240.mem (field a+16) 8 = a.funds from by rw [b240];exact (read.read he (fieldSpan he (off:=16) (by decide) (by decide)).toInput).trans he.funds))
  have m240 := z240.mem
  have k244 := k240.put z240 (by unfold Guard;decide)
  have b244 : s244.mem = s.mem := by rw [m240]
  obtain ⟨u248,s248,h248,p244,z244⟩ := writeReg h244 (by decide) (by decide) (alu 13 10 13 .ADD)
    (by generalize a.mode = pr; cases pr <;> decide) (decode244 a.mode _ h244.board) (lantern_store_size.retireAdd _ _ h244.agree h244.board 13 10 13) rfl 13 (by decide)
    (s244.reg 10 + s244.reg 13) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h244.pc,h244.sp,rfl,rfl⟩)
  have x244 : s248.reg 13 = addr (pool a) := by rw [z244.value,z240.other 10 (by decide),g10,x240];exact (BitVec.ofNat_add (a.state) (a.funds)).symm
  have m244 := z244.mem
  have k248 := k244.put z244 (by unfold Guard;decide)
  have b248 : s248.mem = s.mem := by rw [m244];exact b244
  obtain ⟨u252,s252,h252,p248,z248⟩ := writeReg h248 (by decide) (by decide) (shift 5 17 3 .SLLI)
    (by generalize a.mode = pr; cases pr <;> decide) (decode248 a.mode _ h248.board) (lantern_store_size.retireSll _ _ h248.agree h248.board 5 17 3) rfl 5 (by decide)
    (s248.reg 17 <<< (3:Nat)) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h248.pc,h248.sp,rfl,rfl⟩)
  have x248 : s252.reg 5 = addr (idx*8) := by rw [z248.value,z244.other 17 (by decide),z240.other 17 (by decide),g17,leftShift]
  have m248 := z248.mem
  have k252 := k248.put z248 (by unfold Guard;decide)
  have b252 : s252.mem = s.mem := by rw [m248];exact b248
  obtain ⟨u256,s256,h256,p252,z252⟩ := writeReg h252 (by decide) (by decide) (alu 13 13 5 .ADD)
    (by generalize a.mode = pr; cases pr <;> decide) (decode252 a.mode _ h252.board) (lantern_store_size.retireAdd _ _ h252.agree h252.board 13 13 5) rfl 13 (by decide)
    (s252.reg 13 + s252.reg 5) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h252.pc,h252.sp,rfl,rfl⟩)
  have x252 : s256.reg 13 = addr (account a idx) := by rw [z252.value,z248.other 13 (by decide),x244,x248];exact (BitVec.ofNat_add (pool a) (idx*8)).symm
  have m252 := z252.mem
  have k256 := k252.put z252 (by unfold Guard;decide)
  have b256 : s256.mem = s.mem := by rw [m252];exact b252
  obtain ⟨u260,s260,h260,p256,z256⟩ := load8 h256 (by decide) (by decide)
    5 (by decide) 13 0 (by generalize a.mode = pr; cases pr <;> decide) (decode256 a.mode _ h256.board) (account a idx) (accountSpan he hi).fit (accountSpan he hi).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((accountSpan he hi).rd q hq))
    (by rw [x252];exact BitVec.add_zero _)
  have x256 : s260.reg 5 = addr (balance m a idx) :=
    z256.value.trans (congrArg addr (show readLE s256.mem (account a idx) 8 = balance m a idx from by rw [b256];exact (read.read he (accountSpan he hi).toInput).trans rfl))
  have m256 := z256.mem
  have k260 := k256.put z256 (by unfold Guard;decide)
  have b260 : s260.mem = s.mem := by rw [m256];exact b256
  obtain ⟨u264,s264,h264,p260,m260,r260⟩ := jump260 h260 (balance m a idx < sum.toNat) (by rw [x256,addrVal (show balance m a idx < 2^64 from GetIndexForNewBuilder.u64At_lt _ _),z256.other 11 (by decide),z252.other 11 (by decide),z248.other 11 (by decide),z244.other 11 (by decide),z240.other 11 (by decide),g11,addrVal (UInt64.toNat_lt _)])
  have k264 : Held e s264 := fun d hd ne => (r260 _).trans (k260 d hd ne)
  have b264 : s264.mem = s.mem := by rw [m260];exact b260
  exact ⟨_,
    _,
    h264,
    (((((p240.join p244).join p248).join p252).join p256).join p260),
    b264,
    k264,
    (by rw [r260 10, z256.other 10 (by decide), z252.other 10 (by decide), z248.other 10 (by decide), z244.other 10 (by decide), z240.other 10 (by decide), g10]),
    (by rw [r260 12, z256.other 12 (by decide), z252.other 12 (by decide), z248.other 12 (by decide), z244.other 12 (by decide), z240.other 12 (by decide), g12]),
    (by rw [r260 14, z256.other 14 (by decide), z252.other 14 (by decide), z248.other 14 (by decide), z244.other 14 (by decide), z240.other 14 (by decide), g14]),
    (by rw [r260 28, z256.other 28 (by decide), z252.other 28 (by decide), z248.other 28 (by decide), z244.other 28 (by decide), z240.other 28 (by decide), g28]),
    (by rw [r260 31, z256.other 31 (by decide), z252.other 31 (by decide), z248.other 31 (by decide), z244.other 31 (by decide), z240.other 31 (by decide), g31]),
    (by rw [r260 6, z256.other 6 (by decide), z252.other 6 (by decide), z248.other 6 (by decide), z244.other 6 (by decide), z240.other 6 (by decide), g6]),
    (by rw [r260 7, z256.other 7 (by decide), z252.other 7 (by decide), z248.other 7 (by decide), z244.other 7 (by decide), z240.other 7 (by decide), g7]),
    (by rw [r260 29, z256.other 29 (by decide), z252.other 29 (by decide), z248.other 29 (by decide), z244.other 29 (by decide), z240.other 29 (by decide), g29]),
    (by rw [r260 30, z256.other 30 (by decide), z252.other 30 (by decide), z248.other 30 (by decide), z244.other 30 (by decide), z240.other 30 (by decide), g30]),
    (by rw [r260 15, z256.other 15 (by decide), z252.other 15 (by decide), z248.other 15 (by decide), z244.other 15 (by decide), z240.other 15 (by decide), g15]),
    (by rw [r260 17, z256.other 17 (by decide), z252.other 17 (by decide), z248.other 17 (by decide), z244.other 17 (by decide), z240.other 17 (by decide), g17]),
    (by rw [r260 11, z256.other 11 (by decide), z252.other 11 (by decide), z248.other 11 (by decide), z244.other 11 (by decide), z240.other 11 (by decide), g11]),
    (by rw [r260 5, x256])⟩

end Lantern.Proofs.RISCV64.GetPendingPartialWithdrawals
