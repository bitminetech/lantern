import LanternProofs.ValidatorSweepAmounts
import LanternProofs.GetValidatorsSweepWithdrawals
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.Flags

noncomputable section
namespace Lantern.Proofs.RISCV64.GetValidatorsSweepWithdrawals

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GetValidatorsSweepWithdrawals
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.GetValidatorsSweepWithdrawals

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Mode}


variable {idx : Nat}


open Lantern.Reference.GetBuilderWithdrawals (listBytes maxCount)
open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)
open Lantern.Reference.GetIndexForNewBuilder (u64At_lt)
open EthLib.Consensus (Withdrawal)
variable {ws : Array Withdrawal} {next : UInt64} {sum : UInt64} {j : Nat}

def capLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    quiet e 308,
    quiet e 312,
    quiet e 316,
    rwEvent e 320 false (source a idx+48) 1,
    quiet e 324,
    quiet e 328]


theorem runCap (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem ws next k) (small : ws.size ≤ limit a)
    {amount : UInt64}
    (hi : idx < a.validators)
    (h : Ready e a.mode 308 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g12 : s.reg 12 = addr (a.prior))
    (g14 : s.reg 14 = addr (a.out))
    (g28 : s.reg 28 = addr (a.used))
    (g31 : s.reg 31 = addr (limit a))
    (g6 : s.reg 6 = addr (field a))
    (g7 : s.reg 7 = addr (a.validators))
    (g29 : s.reg 29 = addr (maximum a))
    (g30 : s.reg 30 = addr (epoch a))
    (g15 : s.reg 15 = addr (idx))
    (g17 : s.reg 17 = addr ((named idx).toNat))
    (g11 : s.reg 11 = addr (amount.toNat))
    (g13 : s.reg 13 = addr (source a idx)) :
    ∃ v t, Ready e a.mode (if prefixByte m a idx = 1 then 336 else 332) v t ∧
      Segment e u s v t (capLog e a idx) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 12 = addr (a.prior) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 28 = addr (a.used) ∧
      t.reg 31 = addr (limit a) ∧
      t.reg 6 = addr (field a) ∧
      t.reg 7 = addr (a.validators) ∧
      t.reg 29 = addr (maximum a) ∧
      t.reg 30 = addr (epoch a) ∧
      t.reg 15 = addr (idx) ∧
      t.reg 17 = addr ((named idx).toNat) ∧
      t.reg 11 = addr (amount.toNat) ∧
      t.reg 13 = addr (source a idx) ∧
      t.reg 16 = addr (32000000000) := by
  let s308 := s
  have h308 : Ready e a.mode 308 u s308 := h
  have k308 : Held e s308 := keep
  have b308 : s308.mem = s.mem := rfl
  have hk := pub.done.1
  have read := frame pub small
  obtain ⟨u312,s312,h312,p308,z308⟩ := writeReg h308 (by decide) (by decide) (high 16 477)
    (by generalize a.mode = pr; cases pr <;> decide) (decode308 a.mode _ h308.board) (lantern_validator_room.retireGpr h308.agree h308.board 4 _ 16 _ (run_UTYPE_LUI _ 477 16)) rfl 16 (by decide)
    (((477 : BitVec 20) ++ 0#12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h308.pc,h308.sp,rfl,rfl⟩)
  have x308 : s312.reg 16 = addr (0x1dd000) := by rw [z308.value];rfl
  have m308 := z308.mem
  have k312 := k308.put z308 (by unfold Guard;decide)
  have b312 : s312.mem = s.mem := by rw [m308]
  obtain ⟨u316,s316,h316,p312,z312⟩ := writeReg h312 (by decide) (by decide) (addi 16 16 3429)
    (by generalize a.mode = pr; cases pr <;> decide) (decode312 a.mode _ h312.board) (lantern_store_size.retireAddi _ _ h312.agree h312.board 16 16 3429) rfl 16 (by decide)
    (s312.reg 16 + (3429 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h312.pc,h312.sp,rfl,rfl⟩)
  have x312 : s316.reg 16 = addr (1953125) := by rw [z312.value,x308];rfl
  have m312 := z312.mem
  have k316 := k312.put z312 (by unfold Guard;decide)
  have b316 : s316.mem = s.mem := by rw [m312];exact b312
  obtain ⟨u320,s320,h320,p316,z316⟩ := writeReg h316 (by decide) (by decide) (shift 16 16 14 .SLLI)
    (by generalize a.mode = pr; cases pr <;> decide) (decode316 a.mode _ h316.board) (lantern_store_size.retireSll _ _ h316.agree h316.board 16 16 14) rfl 16 (by decide)
    (s316.reg 16 <<< (14:Nat)) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h316.pc,h316.sp,rfl,rfl⟩)
  have x316 : s320.reg 16 = addr (32000000000) := by rw [z316.value,x312];rfl
  have m316 := z316.mem
  have k320 := k316.put z316 (by unfold Guard;decide)
  have b320 : s320.mem = s.mem := by rw [m316];exact b316
  obtain ⟨u324,s324,h324,p320,z320⟩ := load1 h320 (by decide) (by decide)
    5 (by decide) 13 48 (by generalize a.mode = pr; cases pr <;> decide) (decode320 a.mode _ h320.board) (source a idx+48) (itemSpan he hi (off:=48) (n:=1) (by decide)).fit
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((itemSpan he hi (off:=48) (n:=1) (by decide)).rd q hq))
    (by rw [z316.other 13 (by decide),z312.other 13 (by decide),z308.other 13 (by decide),g13];exact (BitVec.ofNat_add (source a idx) 48).symm)
  have x320 : s324.reg 5 = addr (prefixByte m a idx) :=
    z320.value.trans (congrArg addr (show readLE s320.mem (source a idx+48) 1 = prefixByte m a idx from by rw [b320];exact (read.read he (itemSpan he hi (off:=48) (n:=1) (by decide))).trans (prefixRead _ _ _)))
  have m320 := z320.mem
  have k324 := k320.put z320 (by unfold Guard;decide)
  have b324 : s324.mem = s.mem := by rw [m320];exact b320
  obtain ⟨u328,s328,h328,p324,z324⟩ := writeReg h324 (by decide) (by decide) (addi 5 5 4095)
    (by generalize a.mode = pr; cases pr <;> decide) (decode324 a.mode _ h324.board) (lantern_store_size.retireAddi _ _ h324.agree h324.board 5 5 4095) rfl 5 (by decide)
    (s324.reg 5 + (4095 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h324.pc,h324.sp,rfl,rfl⟩)
  have x324 : s328.reg 5 = addr (prefixByte m a idx) - addr 1 := by rw [z324.value,x320];rw [BitVec.sub_eq_add_neg];exact congrArg (addr (prefixByte m a idx) + ·) (by decide)
  have m324 := z324.mem
  have k328 := k324.put z324 (by unfold Guard;decide)
  have b328 : s328.mem = s.mem := by rw [m324];exact b324
  obtain ⟨u332,s332,h332,p328,m328,r328⟩ := jump328 h328 (prefixByte m a idx = 1) (by rw [x324,show s328.reg 0 = 0 from rfl,← beq_iff_eq];exact wordEq (prefixLt _ _ _) (by decide : 1 < 2^64))
  have k332 : Held e s332 := fun d hd ne => (r328 _).trans (k328 d hd ne)
  have b332 : s332.mem = s.mem := by rw [m328];exact b328
  exact ⟨_,
    _,
    h332,
    (((((p308.join p312).join p316).join p320).join p324).join p328),
    b332,
    k332,
    (by rw [r328 10, z324.other 10 (by decide), z320.other 10 (by decide), z316.other 10 (by decide), z312.other 10 (by decide), z308.other 10 (by decide), g10]),
    (by rw [r328 12, z324.other 12 (by decide), z320.other 12 (by decide), z316.other 12 (by decide), z312.other 12 (by decide), z308.other 12 (by decide), g12]),
    (by rw [r328 14, z324.other 14 (by decide), z320.other 14 (by decide), z316.other 14 (by decide), z312.other 14 (by decide), z308.other 14 (by decide), g14]),
    (by rw [r328 28, z324.other 28 (by decide), z320.other 28 (by decide), z316.other 28 (by decide), z312.other 28 (by decide), z308.other 28 (by decide), g28]),
    (by rw [r328 31, z324.other 31 (by decide), z320.other 31 (by decide), z316.other 31 (by decide), z312.other 31 (by decide), z308.other 31 (by decide), g31]),
    (by rw [r328 6, z324.other 6 (by decide), z320.other 6 (by decide), z316.other 6 (by decide), z312.other 6 (by decide), z308.other 6 (by decide), g6]),
    (by rw [r328 7, z324.other 7 (by decide), z320.other 7 (by decide), z316.other 7 (by decide), z312.other 7 (by decide), z308.other 7 (by decide), g7]),
    (by rw [r328 29, z324.other 29 (by decide), z320.other 29 (by decide), z316.other 29 (by decide), z312.other 29 (by decide), z308.other 29 (by decide), g29]),
    (by rw [r328 30, z324.other 30 (by decide), z320.other 30 (by decide), z316.other 30 (by decide), z312.other 30 (by decide), z308.other 30 (by decide), g30]),
    (by rw [r328 15, z324.other 15 (by decide), z320.other 15 (by decide), z316.other 15 (by decide), z312.other 15 (by decide), z308.other 15 (by decide), g15]),
    (by rw [r328 17, z324.other 17 (by decide), z320.other 17 (by decide), z316.other 17 (by decide), z312.other 17 (by decide), z308.other 17 (by decide), g17]),
    (by rw [r328 11, z324.other 11 (by decide), z320.other 11 (by decide), z316.other 11 (by decide), z312.other 11 (by decide), z308.other 11 (by decide), g11]),
    (by rw [r328 13, z324.other 13 (by decide), z320.other 13 (by decide), z316.other 13 (by decide), z312.other 13 (by decide), z308.other 13 (by decide), g13]),
    (by rw [r328 16, z324.other 16 (by decide), z320.other 16 (by decide), x316])⟩

end Lantern.Proofs.RISCV64.GetValidatorsSweepWithdrawals
