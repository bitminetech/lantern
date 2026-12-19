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

def prefixtestLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    quiet e 252,
    rwEvent e 256 false (field a+0) 8,
    quiet e 260,
    quiet e 264,
    quiet e 268,
    rwEvent e 272 false (source a idx+48) 1,
    quiet e 276,
    quiet e 280]


theorem runPrefixTest (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem ws next k) (small : ws.size ≤ limit a)
    (safe : sum.toNat ≤ balance m a idx)
    (hi : idx < a.validators)
    (h : Ready e a.mode 252 u s)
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
    (g11 : s.reg 11 = addr (sum.toNat))
    (g5 : s.reg 5 = addr (balance m a idx)) :
    ∃ v t, Ready e a.mode (if prefixByte m a idx = 1 then 292 else 284) v t ∧
      Segment e u s v t (prefixtestLog e a idx) ∧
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
      t.reg 11 = addr ((net m a idx sum).toNat) ∧
      t.reg 13 = addr (source a idx) ∧
      t.reg 5 = addr (prefixByte m a idx) := by
  let s252 := s
  have h252 : Ready e a.mode 252 u s252 := h
  have k252 : Held e s252 := keep
  have b252 : s252.mem = s.mem := rfl
  have hk := pub.done.1
  have read := frame pub small
  obtain ⟨u256,s256,h256,p252,z252⟩ := writeReg h252 (by decide) (by decide) (alu 11 5 11 .SUB)
    (by generalize a.mode = pr; cases pr <;> decide) (decode252 a.mode _ h252.board) (lantern_validator_room.retireSub _ _ h252.agree h252.board 11 5 11) rfl 11 (by decide)
    (s252.reg 5 - s252.reg 11) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h252.pc,h252.sp,rfl,rfl⟩)
  have x252 : s256.reg 11 = addr ((net m a idx sum).toNat) := by rw [z252.value,g5,g11];exact netWord safe
  have m252 := z252.mem
  have k256 := k252.put z252 (by unfold Guard;decide)
  have b256 : s256.mem = s.mem := by rw [m252]
  obtain ⟨u260,s260,h260,p256,z256⟩ := load8 h256 (by decide) (by decide)
    13 (by decide) 6 0 (by generalize a.mode = pr; cases pr <;> decide) (decode256 a.mode _ h256.board) (field a+0) (fieldSpan he (off:=0) (by decide) (by decide)).fit (fieldSpan he (off:=0) (by decide) (by decide)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((fieldSpan he (off:=0) (by decide) (by decide)).rd q hq))
    (by rw [z252.other 6 (by decide),g6];exact BitVec.add_zero _)
  have x256 : s260.reg 13 = addr (a.offset) :=
    z256.value.trans (congrArg addr (show readLE s256.mem (field a+0) 8 = a.offset from by rw [b256];exact (read.read he (fieldSpan he (off:=0) (by decide) (by decide)).toInput).trans he.off))
  have m256 := z256.mem
  have k260 := k256.put z256 (by unfold Guard;decide)
  have b260 : s260.mem = s.mem := by rw [m256];exact b256
  obtain ⟨u264,s264,h264,p260,z260⟩ := writeReg h260 (by decide) (by decide) (alu 13 10 13 .ADD)
    (by generalize a.mode = pr; cases pr <;> decide) (decode260 a.mode _ h260.board) (lantern_store_size.retireAdd _ _ h260.agree h260.board 13 10 13) rfl 13 (by decide)
    (s260.reg 10 + s260.reg 13) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h260.pc,h260.sp,rfl,rfl⟩)
  have x260 : s264.reg 13 = addr (base a) := by rw [z260.value,z256.other 10 (by decide),z252.other 10 (by decide),g10,x256];exact (BitVec.ofNat_add (a.state) (a.offset)).symm
  have m260 := z260.mem
  have k264 := k260.put z260 (by unfold Guard;decide)
  have b264 : s264.mem = s.mem := by rw [m260];exact b260
  obtain ⟨u268,s268,h268,p264,z264⟩ := writeReg h264 (by decide) (by decide) (shift 5 15 7 .SLLI)
    (by generalize a.mode = pr; cases pr <;> decide) (decode264 a.mode _ h264.board) (lantern_store_size.retireSll _ _ h264.agree h264.board 5 15 7) rfl 5 (by decide)
    (s264.reg 15 <<< (7:Nat)) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h264.pc,h264.sp,rfl,rfl⟩)
  have x264 : s268.reg 5 = addr (idx*128) := by rw [z264.value,z260.other 15 (by decide),z256.other 15 (by decide),z252.other 15 (by decide),g15,leftShift]
  have m264 := z264.mem
  have k268 := k264.put z264 (by unfold Guard;decide)
  have b268 : s268.mem = s.mem := by rw [m264];exact b264
  obtain ⟨u272,s272,h272,p268,z268⟩ := writeReg h268 (by decide) (by decide) (alu 13 13 5 .ADD)
    (by generalize a.mode = pr; cases pr <;> decide) (decode268 a.mode _ h268.board) (lantern_store_size.retireAdd _ _ h268.agree h268.board 13 13 5) rfl 13 (by decide)
    (s268.reg 13 + s268.reg 5) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h268.pc,h268.sp,rfl,rfl⟩)
  have x268 : s272.reg 13 = addr (source a idx) := by rw [z268.value,z264.other 13 (by decide),x260,x264];exact (BitVec.ofNat_add (base a) (idx*128)).symm
  have m268 := z268.mem
  have k272 := k268.put z268 (by unfold Guard;decide)
  have b272 : s272.mem = s.mem := by rw [m268];exact b268
  obtain ⟨u276,s276,h276,p272,z272⟩ := load1 h272 (by decide) (by decide)
    5 (by decide) 13 48 (by generalize a.mode = pr; cases pr <;> decide) (decode272 a.mode _ h272.board) (source a idx+48) (itemSpan he hi (off:=48) (n:=1) (by decide)).fit
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((itemSpan he hi (off:=48) (n:=1) (by decide)).rd q hq))
    (by rw [x268];exact (BitVec.ofNat_add (source a idx) 48).symm)
  have x272 : s276.reg 5 = addr (prefixByte m a idx) :=
    z272.value.trans (congrArg addr (show readLE s272.mem (source a idx+48) 1 = prefixByte m a idx from by rw [b272];exact (read.read he (itemSpan he hi (off:=48) (n:=1) (by decide))).trans (prefixRead _ _ _)))
  have m272 := z272.mem
  have k276 := k272.put z272 (by unfold Guard;decide)
  have b276 : s276.mem = s.mem := by rw [m272];exact b272
  obtain ⟨u280,s280,h280,p276,z276⟩ := writeReg h276 (by decide) (by decide) (addi 16 0 1)
    (by generalize a.mode = pr; cases pr <;> decide) (decode276 a.mode _ h276.board) (lantern_store_size.retireAddi _ _ h276.agree h276.board 16 0 1) rfl 16 (by decide)
    (s276.reg 0 + (1 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h276.pc,h276.sp,rfl,rfl⟩)
  have x276 : s280.reg 16 = addr (1) := by rw [z276.value,show s276.reg 0 = 0 from rfl];rfl
  have m276 := z276.mem
  have k280 := k276.put z276 (by unfold Guard;decide)
  have b280 : s280.mem = s.mem := by rw [m276];exact b276
  obtain ⟨u284,s284,h284,p280,m280,r280⟩ := jump280 h280 (prefixByte m a idx = 1) (by rw [z276.other 5 (by decide),x272,x276];exact sameAddr (prefixLt _ _ _) (by decide : 1 < 2^64))
  have k284 : Held e s284 := fun d hd ne => (r280 _).trans (k280 d hd ne)
  have b284 : s284.mem = s.mem := by rw [m280];exact b280
  exact ⟨_,
    _,
    h284,
    (((((((p252.join p256).join p260).join p264).join p268).join p272).join p276).join p280),
    b284,
    k284,
    (by rw [r280 10, z276.other 10 (by decide), z272.other 10 (by decide), z268.other 10 (by decide), z264.other 10 (by decide), z260.other 10 (by decide), z256.other 10 (by decide), z252.other 10 (by decide), g10]),
    (by rw [r280 12, z276.other 12 (by decide), z272.other 12 (by decide), z268.other 12 (by decide), z264.other 12 (by decide), z260.other 12 (by decide), z256.other 12 (by decide), z252.other 12 (by decide), g12]),
    (by rw [r280 14, z276.other 14 (by decide), z272.other 14 (by decide), z268.other 14 (by decide), z264.other 14 (by decide), z260.other 14 (by decide), z256.other 14 (by decide), z252.other 14 (by decide), g14]),
    (by rw [r280 28, z276.other 28 (by decide), z272.other 28 (by decide), z268.other 28 (by decide), z264.other 28 (by decide), z260.other 28 (by decide), z256.other 28 (by decide), z252.other 28 (by decide), g28]),
    (by rw [r280 31, z276.other 31 (by decide), z272.other 31 (by decide), z268.other 31 (by decide), z264.other 31 (by decide), z260.other 31 (by decide), z256.other 31 (by decide), z252.other 31 (by decide), g31]),
    (by rw [r280 6, z276.other 6 (by decide), z272.other 6 (by decide), z268.other 6 (by decide), z264.other 6 (by decide), z260.other 6 (by decide), z256.other 6 (by decide), z252.other 6 (by decide), g6]),
    (by rw [r280 7, z276.other 7 (by decide), z272.other 7 (by decide), z268.other 7 (by decide), z264.other 7 (by decide), z260.other 7 (by decide), z256.other 7 (by decide), z252.other 7 (by decide), g7]),
    (by rw [r280 29, z276.other 29 (by decide), z272.other 29 (by decide), z268.other 29 (by decide), z264.other 29 (by decide), z260.other 29 (by decide), z256.other 29 (by decide), z252.other 29 (by decide), g29]),
    (by rw [r280 30, z276.other 30 (by decide), z272.other 30 (by decide), z268.other 30 (by decide), z264.other 30 (by decide), z260.other 30 (by decide), z256.other 30 (by decide), z252.other 30 (by decide), g30]),
    (by rw [r280 15, z276.other 15 (by decide), z272.other 15 (by decide), z268.other 15 (by decide), z264.other 15 (by decide), z260.other 15 (by decide), z256.other 15 (by decide), z252.other 15 (by decide), g15]),
    (by rw [r280 17, z276.other 17 (by decide), z272.other 17 (by decide), z268.other 17 (by decide), z264.other 17 (by decide), z260.other 17 (by decide), z256.other 17 (by decide), z252.other 17 (by decide), g17]),
    (by rw [r280 11, z276.other 11 (by decide), z272.other 11 (by decide), z268.other 11 (by decide), z264.other 11 (by decide), z260.other 11 (by decide), z256.other 11 (by decide), x252]),
    (by rw [r280 13, z276.other 13 (by decide), z272.other 13 (by decide), x268]),
    (by rw [r280 5, z276.other 5 (by decide), x272])⟩

end Lantern.Proofs.RISCV64.GetValidatorsSweepWithdrawals
