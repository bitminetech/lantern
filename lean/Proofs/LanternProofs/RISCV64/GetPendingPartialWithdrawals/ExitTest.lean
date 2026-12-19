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

def exittestLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    quiet e 264,
    rwEvent e 268 false (field a+0) 8,
    quiet e 272,
    quiet e 276,
    quiet e 280,
    rwEvent e 284 false (source a idx+112) 8,
    quiet e 288,
    quiet e 292]


theorem runExitTest (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem ws next k) (small : ws.size ≤ limit a)
    (safe : sum.toNat ≤ balance m a idx)
    (hi : idx < a.validators)
    (h : Ready e a.mode 264 u s)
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
    (g5 : s.reg 5 = addr (balance m a idx)) :
    ∃ v t, Ready e a.mode (if exitAt m a idx ≠ 2^64-1 then 568 else 296) v t ∧
      Segment e u s v t (exittestLog e a idx) ∧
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
      t.reg 11 = addr ((net m a idx sum).toNat) ∧
      t.reg 13 = addr (source a idx) := by
  let s264 := s
  have h264 : Ready e a.mode 264 u s264 := h
  have k264 : Held e s264 := keep
  have b264 : s264.mem = s.mem := rfl
  have hk := pub.done.1
  have read := frame pub small
  obtain ⟨u268,s268,h268,p264,z264⟩ := writeReg h264 (by decide) (by decide) (alu 11 5 11 .SUB)
    (by generalize a.mode = pr; cases pr <;> decide) (decode264 a.mode _ h264.board) (lantern_validator_room.retireSub _ _ h264.agree h264.board 11 5 11) rfl 11 (by decide)
    (s264.reg 5 - s264.reg 11) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h264.pc,h264.sp,rfl,rfl⟩)
  have x264 : s268.reg 11 = addr ((net m a idx sum).toNat) := by rw [z264.value,g5,g11];exact netWord safe
  have m264 := z264.mem
  have k268 := k264.put z264 (by unfold Guard;decide)
  have b268 : s268.mem = s.mem := by rw [m264]
  obtain ⟨u272,s272,h272,p268,z268⟩ := load8 h268 (by decide) (by decide)
    13 (by decide) 6 0 (by generalize a.mode = pr; cases pr <;> decide) (decode268 a.mode _ h268.board) (field a+0) (fieldSpan he (off:=0) (by decide) (by decide)).fit (fieldSpan he (off:=0) (by decide) (by decide)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((fieldSpan he (off:=0) (by decide) (by decide)).rd q hq))
    (by rw [z264.other 6 (by decide),g6];exact BitVec.add_zero _)
  have x268 : s272.reg 13 = addr (a.offset) :=
    z268.value.trans (congrArg addr (show readLE s268.mem (field a+0) 8 = a.offset from by rw [b268];exact (read.read he (fieldSpan he (off:=0) (by decide) (by decide)).toInput).trans he.off))
  have m268 := z268.mem
  have k272 := k268.put z268 (by unfold Guard;decide)
  have b272 : s272.mem = s.mem := by rw [m268];exact b268
  obtain ⟨u276,s276,h276,p272,z272⟩ := writeReg h272 (by decide) (by decide) (alu 13 10 13 .ADD)
    (by generalize a.mode = pr; cases pr <;> decide) (decode272 a.mode _ h272.board) (lantern_store_size.retireAdd _ _ h272.agree h272.board 13 10 13) rfl 13 (by decide)
    (s272.reg 10 + s272.reg 13) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h272.pc,h272.sp,rfl,rfl⟩)
  have x272 : s276.reg 13 = addr (base a) := by rw [z272.value,z268.other 10 (by decide),z264.other 10 (by decide),g10,x268];exact (BitVec.ofNat_add (a.state) (a.offset)).symm
  have m272 := z272.mem
  have k276 := k272.put z272 (by unfold Guard;decide)
  have b276 : s276.mem = s.mem := by rw [m272];exact b272
  obtain ⟨u280,s280,h280,p276,z276⟩ := writeReg h276 (by decide) (by decide) (shift 5 17 7 .SLLI)
    (by generalize a.mode = pr; cases pr <;> decide) (decode276 a.mode _ h276.board) (lantern_store_size.retireSll _ _ h276.agree h276.board 5 17 7) rfl 5 (by decide)
    (s276.reg 17 <<< (7:Nat)) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h276.pc,h276.sp,rfl,rfl⟩)
  have x276 : s280.reg 5 = addr (idx*128) := by rw [z276.value,z272.other 17 (by decide),z268.other 17 (by decide),z264.other 17 (by decide),g17,leftShift]
  have m276 := z276.mem
  have k280 := k276.put z276 (by unfold Guard;decide)
  have b280 : s280.mem = s.mem := by rw [m276];exact b276
  obtain ⟨u284,s284,h284,p280,z280⟩ := writeReg h280 (by decide) (by decide) (alu 13 13 5 .ADD)
    (by generalize a.mode = pr; cases pr <;> decide) (decode280 a.mode _ h280.board) (lantern_store_size.retireAdd _ _ h280.agree h280.board 13 13 5) rfl 13 (by decide)
    (s280.reg 13 + s280.reg 5) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h280.pc,h280.sp,rfl,rfl⟩)
  have x280 : s284.reg 13 = addr (source a idx) := by rw [z280.value,z276.other 13 (by decide),x272,x276];exact (BitVec.ofNat_add (base a) (idx*128)).symm
  have m280 := z280.mem
  have k284 := k280.put z280 (by unfold Guard;decide)
  have b284 : s284.mem = s.mem := by rw [m280];exact b280
  obtain ⟨u288,s288,h288,p284,z284⟩ := load8 h284 (by decide) (by decide)
    5 (by decide) 13 112 (by generalize a.mode = pr; cases pr <;> decide) (decode284 a.mode _ h284.board) (source a idx+112) (itemAligned he hi (off:=112) (by decide) (by decide)).fit (itemAligned he hi (off:=112) (by decide) (by decide)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((itemAligned he hi (off:=112) (by decide) (by decide)).rd q hq))
    (by rw [x280];exact (BitVec.ofNat_add (source a idx) 112).symm)
  have x284 : s288.reg 5 = addr (exitAt m a idx) :=
    z284.value.trans (congrArg addr (show readLE s284.mem (source a idx+112) 8 = exitAt m a idx from by rw [b284];exact (read.read he (itemAligned he hi (off:=112) (by decide) (by decide)).toInput).trans rfl))
  have m284 := z284.mem
  have k288 := k284.put z284 (by unfold Guard;decide)
  have b288 : s288.mem = s.mem := by rw [m284];exact b284
  obtain ⟨u292,s292,h292,p288,z288⟩ := writeReg h288 (by decide) (by decide) (addi 16 0 4095)
    (by generalize a.mode = pr; cases pr <;> decide) (decode288 a.mode _ h288.board) (lantern_store_size.retireAddi _ _ h288.agree h288.board 16 0 4095) rfl 16 (by decide)
    (s288.reg 0 + (4095 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h288.pc,h288.sp,rfl,rfl⟩)
  have x288 : s292.reg 16 = addr (2^64-1) := by rw [z288.value,show s288.reg 0 = 0 from rfl];rfl
  have m288 := z288.mem
  have k292 := k288.put z288 (by unfold Guard;decide)
  have b292 : s292.mem = s.mem := by rw [m288];exact b288
  obtain ⟨u296,s296,h296,p292,m292,r292⟩ := jump292 h292 (exitAt m a idx ≠ 2^64-1) (by rw [z288.other 5 (by decide),x284,x288];exact not_congr (sameAddr (GetIndexForNewBuilder.u64At_lt _ _) (by decide : 2^64-1 < 2^64)))
  have k296 : Held e s296 := fun d hd ne => (r292 _).trans (k292 d hd ne)
  have b296 : s296.mem = s.mem := by rw [m292];exact b292
  exact ⟨_,
    _,
    h296,
    (((((((p264.join p268).join p272).join p276).join p280).join p284).join p288).join p292),
    b296,
    k296,
    (by rw [r292 10, z288.other 10 (by decide), z284.other 10 (by decide), z280.other 10 (by decide), z276.other 10 (by decide), z272.other 10 (by decide), z268.other 10 (by decide), z264.other 10 (by decide), g10]),
    (by rw [r292 12, z288.other 12 (by decide), z284.other 12 (by decide), z280.other 12 (by decide), z276.other 12 (by decide), z272.other 12 (by decide), z268.other 12 (by decide), z264.other 12 (by decide), g12]),
    (by rw [r292 14, z288.other 14 (by decide), z284.other 14 (by decide), z280.other 14 (by decide), z276.other 14 (by decide), z272.other 14 (by decide), z268.other 14 (by decide), z264.other 14 (by decide), g14]),
    (by rw [r292 28, z288.other 28 (by decide), z284.other 28 (by decide), z280.other 28 (by decide), z276.other 28 (by decide), z272.other 28 (by decide), z268.other 28 (by decide), z264.other 28 (by decide), g28]),
    (by rw [r292 31, z288.other 31 (by decide), z284.other 31 (by decide), z280.other 31 (by decide), z276.other 31 (by decide), z272.other 31 (by decide), z268.other 31 (by decide), z264.other 31 (by decide), g31]),
    (by rw [r292 6, z288.other 6 (by decide), z284.other 6 (by decide), z280.other 6 (by decide), z276.other 6 (by decide), z272.other 6 (by decide), z268.other 6 (by decide), z264.other 6 (by decide), g6]),
    (by rw [r292 7, z288.other 7 (by decide), z284.other 7 (by decide), z280.other 7 (by decide), z276.other 7 (by decide), z272.other 7 (by decide), z268.other 7 (by decide), z264.other 7 (by decide), g7]),
    (by rw [r292 29, z288.other 29 (by decide), z284.other 29 (by decide), z280.other 29 (by decide), z276.other 29 (by decide), z272.other 29 (by decide), z268.other 29 (by decide), z264.other 29 (by decide), g29]),
    (by rw [r292 30, z288.other 30 (by decide), z284.other 30 (by decide), z280.other 30 (by decide), z276.other 30 (by decide), z272.other 30 (by decide), z268.other 30 (by decide), z264.other 30 (by decide), g30]),
    (by rw [r292 15, z288.other 15 (by decide), z284.other 15 (by decide), z280.other 15 (by decide), z276.other 15 (by decide), z272.other 15 (by decide), z268.other 15 (by decide), z264.other 15 (by decide), g15]),
    (by rw [r292 17, z288.other 17 (by decide), z284.other 17 (by decide), z280.other 17 (by decide), z276.other 17 (by decide), z272.other 17 (by decide), z268.other 17 (by decide), z264.other 17 (by decide), g17]),
    (by rw [r292 11, z288.other 11 (by decide), z284.other 11 (by decide), z280.other 11 (by decide), z276.other 11 (by decide), z272.other 11 (by decide), z268.other 11 (by decide), x264]),
    (by rw [r292 13, z288.other 13 (by decide), z284.other 13 (by decide), x280])⟩

end Lantern.Proofs.RISCV64.GetPendingPartialWithdrawals
