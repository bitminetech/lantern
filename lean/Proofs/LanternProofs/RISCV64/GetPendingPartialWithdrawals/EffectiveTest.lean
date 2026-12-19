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

def effectivetestLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    quiet e 296,
    quiet e 300,
    quiet e 304,
    rwEvent e 308 false (source a idx+80) 8,
    quiet e 312]


theorem runEffectiveTest (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem ws next k) (small : ws.size ≤ limit a)
    {amount : UInt64}
    (hi : idx < a.validators)
    (h : Ready e a.mode 296 u s)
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
    (g11 : s.reg 11 = addr (amount.toNat))
    (g13 : s.reg 13 = addr (source a idx)) :
    ∃ v t, Ready e a.mode (if effective m a idx < 32000000000 then 568 else 316) v t ∧
      Segment e u s v t (effectivetestLog e a idx) ∧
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
      t.reg 11 = addr (amount.toNat) ∧
      t.reg 13 = addr (source a idx) ∧
      t.reg 16 = addr (32000000000) := by
  let s296 := s
  have h296 : Ready e a.mode 296 u s296 := h
  have k296 : Held e s296 := keep
  have b296 : s296.mem = s.mem := rfl
  have hk := pub.done.1
  have read := frame pub small
  obtain ⟨u300,s300,h300,p296,z296⟩ := writeReg h296 (by decide) (by decide) (high 16 477)
    (by generalize a.mode = pr; cases pr <;> decide) (decode296 a.mode _ h296.board) (lantern_validator_room.retireGpr h296.agree h296.board 4 _ 16 _ (run_UTYPE_LUI _ 477 16)) rfl 16 (by decide)
    (((477 : BitVec 20) ++ 0#12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h296.pc,h296.sp,rfl,rfl⟩)
  have x296 : s300.reg 16 = addr (0x1dd000) := by rw [z296.value];rfl
  have m296 := z296.mem
  have k300 := k296.put z296 (by unfold Guard;decide)
  have b300 : s300.mem = s.mem := by rw [m296]
  obtain ⟨u304,s304,h304,p300,z300⟩ := writeReg h300 (by decide) (by decide) (addi 16 16 3429)
    (by generalize a.mode = pr; cases pr <;> decide) (decode300 a.mode _ h300.board) (lantern_store_size.retireAddi _ _ h300.agree h300.board 16 16 3429) rfl 16 (by decide)
    (s300.reg 16 + (3429 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h300.pc,h300.sp,rfl,rfl⟩)
  have x300 : s304.reg 16 = addr (1953125) := by rw [z300.value,x296];rfl
  have m300 := z300.mem
  have k304 := k300.put z300 (by unfold Guard;decide)
  have b304 : s304.mem = s.mem := by rw [m300];exact b300
  obtain ⟨u308,s308,h308,p304,z304⟩ := writeReg h304 (by decide) (by decide) (shift 16 16 14 .SLLI)
    (by generalize a.mode = pr; cases pr <;> decide) (decode304 a.mode _ h304.board) (lantern_store_size.retireSll _ _ h304.agree h304.board 16 16 14) rfl 16 (by decide)
    (s304.reg 16 <<< (14:Nat)) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h304.pc,h304.sp,rfl,rfl⟩)
  have x304 : s308.reg 16 = addr (32000000000) := by rw [z304.value,x300];rfl
  have m304 := z304.mem
  have k308 := k304.put z304 (by unfold Guard;decide)
  have b308 : s308.mem = s.mem := by rw [m304];exact b304
  obtain ⟨u312,s312,h312,p308,z308⟩ := load8 h308 (by decide) (by decide)
    5 (by decide) 13 80 (by generalize a.mode = pr; cases pr <;> decide) (decode308 a.mode _ h308.board) (source a idx+80) (itemAligned he hi (off:=80) (by decide) (by decide)).fit (itemAligned he hi (off:=80) (by decide) (by decide)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((itemAligned he hi (off:=80) (by decide) (by decide)).rd q hq))
    (by rw [z304.other 13 (by decide),z300.other 13 (by decide),z296.other 13 (by decide),g13];exact (BitVec.ofNat_add (source a idx) 80).symm)
  have x308 : s312.reg 5 = addr (effective m a idx) :=
    z308.value.trans (congrArg addr (show readLE s308.mem (source a idx+80) 8 = effective m a idx from by rw [b308];exact (read.read he (itemAligned he hi (off:=80) (by decide) (by decide)).toInput).trans rfl))
  have m308 := z308.mem
  have k312 := k308.put z308 (by unfold Guard;decide)
  have b312 : s312.mem = s.mem := by rw [m308];exact b308
  obtain ⟨u316,s316,h316,p312,m312,r312⟩ := jump312 h312 (effective m a idx < 32000000000) (by rw [x308,addrVal (show effective m a idx < 2^64 from GetIndexForNewBuilder.u64At_lt _ _),z308.other 16 (by decide),x304,addrVal (by decide : 32000000000 < 2^64)])
  have k316 : Held e s316 := fun d hd ne => (r312 _).trans (k312 d hd ne)
  have b316 : s316.mem = s.mem := by rw [m312];exact b312
  exact ⟨_,
    _,
    h316,
    ((((p296.join p300).join p304).join p308).join p312),
    b316,
    k316,
    (by rw [r312 10, z308.other 10 (by decide), z304.other 10 (by decide), z300.other 10 (by decide), z296.other 10 (by decide), g10]),
    (by rw [r312 12, z308.other 12 (by decide), z304.other 12 (by decide), z300.other 12 (by decide), z296.other 12 (by decide), g12]),
    (by rw [r312 14, z308.other 14 (by decide), z304.other 14 (by decide), z300.other 14 (by decide), z296.other 14 (by decide), g14]),
    (by rw [r312 28, z308.other 28 (by decide), z304.other 28 (by decide), z300.other 28 (by decide), z296.other 28 (by decide), g28]),
    (by rw [r312 31, z308.other 31 (by decide), z304.other 31 (by decide), z300.other 31 (by decide), z296.other 31 (by decide), g31]),
    (by rw [r312 6, z308.other 6 (by decide), z304.other 6 (by decide), z300.other 6 (by decide), z296.other 6 (by decide), g6]),
    (by rw [r312 7, z308.other 7 (by decide), z304.other 7 (by decide), z300.other 7 (by decide), z296.other 7 (by decide), g7]),
    (by rw [r312 29, z308.other 29 (by decide), z304.other 29 (by decide), z300.other 29 (by decide), z296.other 29 (by decide), g29]),
    (by rw [r312 30, z308.other 30 (by decide), z304.other 30 (by decide), z300.other 30 (by decide), z296.other 30 (by decide), g30]),
    (by rw [r312 15, z308.other 15 (by decide), z304.other 15 (by decide), z300.other 15 (by decide), z296.other 15 (by decide), g15]),
    (by rw [r312 17, z308.other 17 (by decide), z304.other 17 (by decide), z300.other 17 (by decide), z296.other 17 (by decide), g17]),
    (by rw [r312 11, z308.other 11 (by decide), z304.other 11 (by decide), z300.other 11 (by decide), z296.other 11 (by decide), g11]),
    (by rw [r312 13, z308.other 13 (by decide), z304.other 13 (by decide), z300.other 13 (by decide), z296.other 13 (by decide), g13]),
    (by rw [r312 16, z308.other 16 (by decide), x304])⟩

end Lantern.Proofs.RISCV64.GetPendingPartialWithdrawals
