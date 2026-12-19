import LanternProofs.BuilderSweepArithmetic
import LanternProofs.GetBuildersSweepWithdrawals
import LanternProofs.RISCV64.GetBuildersSweepWithdrawals.Flags

noncomputable section
namespace Lantern.Proofs.RISCV64.GetBuildersSweepWithdrawals

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GetBuildersSweepWithdrawals
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.GetBuildersSweepWithdrawals

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}


open Lantern.Reference.GetBuilderWithdrawals (listBytes maxCount)
open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)
open Lantern.Reference.GetIndexForNewBuilder (buildersOffset u64At_lt)
open EthLib.Consensus (Withdrawal)
variable {ws : Array Withdrawal} {next : UInt64} {sum : UInt64} {j : Nat}

def checkLog (e : Env) (a : Args) : List Event := [
    quiet e 260,
    rwEvent e 264 false (a.out+32) 8,
    quiet e 268,
    quiet e 272,
    quiet e 276,
    quiet e 280,
    rwEvent e 284 false (a.out+0) 8,
    quiet e 288,
    quiet e 292]


theorem runCheck (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem ws next k) (small : ws.size ≤ limit a)
    (hp : sum.toNat < balance m a idx)
    (h : Ready e a.preset 260 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g12 : s.reg 12 = addr (a.prior))
    (g14 : s.reg 14 = addr (a.out))
    (g28 : s.reg 28 = addr (a.used))
    (g31 : s.reg 31 = addr (limit a))
    (g6 : s.reg 6 = addr (field a))
    (g7 : s.reg 7 = addr (a.builders))
    (g29 : s.reg 29 = addr (maximum a))
    (g30 : s.reg 30 = addr (epoch a))
    (g15 : s.reg 15 = addr (idx))
    (g17 : s.reg 17 = addr ((named idx).toNat))
    (g11 : s.reg 11 = addr (sum.toNat))
    (g13 : s.reg 13 = addr (source a idx))
    (g5 : s.reg 5 = addr (balance m a idx)) :
    ∃ v t, Ready e a.preset (if next.toNat = 2^64-1 then 556 else 296) v t ∧
      Segment e u s v t (checkLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 12 = addr (a.prior) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 28 = addr (a.used) ∧
      t.reg 31 = addr (limit a) ∧
      t.reg 6 = addr (field a) ∧
      t.reg 7 = addr (a.builders) ∧
      t.reg 29 = addr (maximum a) ∧
      t.reg 30 = addr (epoch a) ∧
      t.reg 15 = addr (idx) ∧
      t.reg 17 = addr ((named idx).toNat) ∧
      t.reg 11 = addr ((remaining m a idx sum).toNat) ∧
      t.reg 13 = addr (source a idx) ∧
      t.reg 16 = addr (dest a ws.size) ∧
      t.reg 5 = addr (next.toNat+1) := by
  let s260 := s
  have h260 : Ready e a.preset 260 u s260 := h
  have k260 : Held e s260 := keep
  have b260 : s260.mem = s.mem := rfl
  have hk := pub.done.1
  have read := frame pub small
  obtain ⟨u264,s264,h264,p260,z260⟩ := writeReg h260 (by decide) (by decide) (alu 11 5 11 .SUB)
    (by generalize a.preset = pr; cases pr <;> decide) (decode260 a.preset _ h260.board) (lantern_validator_room.retireSub _ _ h260.agree h260.board 11 5 11) rfl 11 (by decide)
    (s260.reg 5 - s260.reg 11) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h260.pc,h260.sp,rfl,rfl⟩)
  have x260 : s264.reg 11 = addr ((remaining m a idx sum).toNat) := by rw [z260.value,g5,g11];exact remWord hp
  have m260 := z260.mem
  have k264 := k260.put z260 (by unfold Guard;decide)
  have b264 : s264.mem = s.mem := by rw [m260]
  obtain ⟨u268,s268,h268,p264,z264⟩ := load8 h264 (by decide) (by decide)
    5 (by decide) 14 32 (by generalize a.preset = pr; cases pr <;> decide) (decode264 a.preset _ h264.board) (a.out+32) (outSpan he (off:=32) (by decide) (by decide)).fit ((outSpan he (off:=32) (by decide) (by decide)).aligned rfl)
    (fun q hq => by rw [← ha.1.read]; exact (ha.2.writePerm q ((outSpan he (off:=32) (by decide) (by decide)).wr q hq)).1)
    (by rw [z260.other 14 (by decide),g14];exact (BitVec.ofNat_add (a.out) 32).symm)
  have x264 : s268.reg 5 = addr (ws.size) :=
    z264.value.trans (congrArg addr (show readLE s264.mem (a.out+32) 8 = ws.size from by rw [b264];exact pub.count.2))
  have m264 := z264.mem
  have k268 := k264.put z264 (by unfold Guard;decide)
  have b268 : s268.mem = s.mem := by rw [m264];exact b264
  obtain ⟨u272,s272,h272,p268,z268⟩ := writeReg h268 (by decide) (by decide) (shift 5 5 4 .SLLI)
    (by generalize a.preset = pr; cases pr <;> decide) (decode268 a.preset _ h268.board) (lantern_store_size.retireSll _ _ h268.agree h268.board 5 5 4) rfl 5 (by decide)
    (s268.reg 5 <<< (4:Nat)) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h268.pc,h268.sp,rfl,rfl⟩)
  have x268 : s272.reg 5 = addr (ws.size*16) := by rw [z268.value,x264,leftShift]
  have m268 := z268.mem
  have k272 := k268.put z268 (by unfold Guard;decide)
  have b272 : s272.mem = s.mem := by rw [m268];exact b268
  obtain ⟨u276,s276,h276,p272,z272⟩ := writeReg h272 (by decide) (by decide) (alu 16 14 5 .ADD)
    (by generalize a.preset = pr; cases pr <;> decide) (decode272 a.preset _ h272.board) (lantern_store_size.retireAdd _ _ h272.agree h272.board 16 14 5) rfl 16 (by decide)
    (s272.reg 14 + s272.reg 5) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h272.pc,h272.sp,rfl,rfl⟩)
  have x272 : s276.reg 16 = addr (a.out+ws.size*16) := by rw [z272.value,z268.other 14 (by decide),z264.other 14 (by decide),z260.other 14 (by decide),g14,x268];exact (BitVec.ofNat_add (a.out) (ws.size*16)).symm
  have m272 := z272.mem
  have k276 := k272.put z272 (by unfold Guard;decide)
  have b276 : s276.mem = s.mem := by rw [m272];exact b272
  obtain ⟨u280,s280,h280,p276,z276⟩ := writeReg h276 (by decide) (by decide) (alu 5 5 5 .ADD)
    (by generalize a.preset = pr; cases pr <;> decide) (decode276 a.preset _ h276.board) (lantern_store_size.retireAdd _ _ h276.agree h276.board 5 5 5) rfl 5 (by decide)
    (s276.reg 5 + s276.reg 5) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h276.pc,h276.sp,rfl,rfl⟩)
  have x276 : s280.reg 5 = addr (ws.size*16+ws.size*16) := by rw [z276.value,z272.other 5 (by decide),x268];exact (BitVec.ofNat_add (ws.size*16) (ws.size*16)).symm
  have m276 := z276.mem
  have k280 := k276.put z276 (by unfold Guard;decide)
  have b280 : s280.mem = s.mem := by rw [m276];exact b276
  obtain ⟨u284,s284,h284,p280,z280⟩ := writeReg h280 (by decide) (by decide) (alu 16 16 5 .ADD)
    (by generalize a.preset = pr; cases pr <;> decide) (decode280 a.preset _ h280.board) (lantern_store_size.retireAdd _ _ h280.agree h280.board 16 16 5) rfl 16 (by decide)
    (s280.reg 16 + s280.reg 5) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h280.pc,h280.sp,rfl,rfl⟩)
  have x280 : s284.reg 16 = addr (dest a ws.size) := by rw [z280.value,z276.other 16 (by decide),x272,x276];exact rowEnd a.out ws.size 16
  have m280 := z280.mem
  have k284 := k280.put z280 (by unfold Guard;decide)
  have b284 : s284.mem = s.mem := by rw [m280];exact b280
  obtain ⟨u288,s288,h288,p284,z284⟩ := load8 h284 (by decide) (by decide)
    5 (by decide) 14 0 (by generalize a.preset = pr; cases pr <;> decide) (decode284 a.preset _ h284.board) (a.out+0) (outSpan he (off:=0) (by decide) (by decide)).fit ((outSpan he (off:=0) (by decide) (by decide)).aligned rfl)
    (fun q hq => by rw [← ha.1.read]; exact (ha.2.writePerm q ((outSpan he (off:=0) (by decide) (by decide)).wr q hq)).1)
    (by rw [z280.other 14 (by decide),z276.other 14 (by decide),z272.other 14 (by decide),z268.other 14 (by decide),z264.other 14 (by decide),z260.other 14 (by decide),g14];exact BitVec.add_zero _)
  have x284 : s288.reg 5 = addr (next.toNat) :=
    z284.value.trans (congrArg addr (show readLE s284.mem (a.out+0) 8 = next.toNat from by rw [b284];exact pub.index.2))
  have m284 := z284.mem
  have k288 := k284.put z284 (by unfold Guard;decide)
  have b288 : s288.mem = s.mem := by rw [m284];exact b284
  obtain ⟨u292,s292,h292,p288,z288⟩ := writeReg h288 (by decide) (by decide) (addi 5 5 1)
    (by generalize a.preset = pr; cases pr <;> decide) (decode288 a.preset _ h288.board) (lantern_store_size.retireAddi _ _ h288.agree h288.board 5 5 1) rfl 5 (by decide)
    (s288.reg 5 + (1 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h288.pc,h288.sp,rfl,rfl⟩)
  have x288 : s292.reg 5 = addr (next.toNat+1) := by rw [z288.value,x284];exact (BitVec.ofNat_add next.toNat 1).symm
  have m288 := z288.mem
  have k292 := k288.put z288 (by unfold Guard;decide)
  have b292 : s292.mem = s.mem := by rw [m288];exact b288
  obtain ⟨u296,s296,h296,p292,m292,r292⟩ := jump292 h292 (next.toNat = 2^64-1) (by rw [x288,show s292.reg 0 = 0 from rfl];exact wraps next)
  have k296 : Held e s296 := fun d hd ne => (r292 _).trans (k292 d hd ne)
  have b296 : s296.mem = s.mem := by rw [m292];exact b292
  exact ⟨_,
    _,
    h296,
    ((((((((p260.join p264).join p268).join p272).join p276).join p280).join p284).join p288).join p292),
    b296,
    k296,
    (by rw [r292 10, z288.other 10 (by decide), z284.other 10 (by decide), z280.other 10 (by decide), z276.other 10 (by decide), z272.other 10 (by decide), z268.other 10 (by decide), z264.other 10 (by decide), z260.other 10 (by decide), g10]),
    (by rw [r292 12, z288.other 12 (by decide), z284.other 12 (by decide), z280.other 12 (by decide), z276.other 12 (by decide), z272.other 12 (by decide), z268.other 12 (by decide), z264.other 12 (by decide), z260.other 12 (by decide), g12]),
    (by rw [r292 14, z288.other 14 (by decide), z284.other 14 (by decide), z280.other 14 (by decide), z276.other 14 (by decide), z272.other 14 (by decide), z268.other 14 (by decide), z264.other 14 (by decide), z260.other 14 (by decide), g14]),
    (by rw [r292 28, z288.other 28 (by decide), z284.other 28 (by decide), z280.other 28 (by decide), z276.other 28 (by decide), z272.other 28 (by decide), z268.other 28 (by decide), z264.other 28 (by decide), z260.other 28 (by decide), g28]),
    (by rw [r292 31, z288.other 31 (by decide), z284.other 31 (by decide), z280.other 31 (by decide), z276.other 31 (by decide), z272.other 31 (by decide), z268.other 31 (by decide), z264.other 31 (by decide), z260.other 31 (by decide), g31]),
    (by rw [r292 6, z288.other 6 (by decide), z284.other 6 (by decide), z280.other 6 (by decide), z276.other 6 (by decide), z272.other 6 (by decide), z268.other 6 (by decide), z264.other 6 (by decide), z260.other 6 (by decide), g6]),
    (by rw [r292 7, z288.other 7 (by decide), z284.other 7 (by decide), z280.other 7 (by decide), z276.other 7 (by decide), z272.other 7 (by decide), z268.other 7 (by decide), z264.other 7 (by decide), z260.other 7 (by decide), g7]),
    (by rw [r292 29, z288.other 29 (by decide), z284.other 29 (by decide), z280.other 29 (by decide), z276.other 29 (by decide), z272.other 29 (by decide), z268.other 29 (by decide), z264.other 29 (by decide), z260.other 29 (by decide), g29]),
    (by rw [r292 30, z288.other 30 (by decide), z284.other 30 (by decide), z280.other 30 (by decide), z276.other 30 (by decide), z272.other 30 (by decide), z268.other 30 (by decide), z264.other 30 (by decide), z260.other 30 (by decide), g30]),
    (by rw [r292 15, z288.other 15 (by decide), z284.other 15 (by decide), z280.other 15 (by decide), z276.other 15 (by decide), z272.other 15 (by decide), z268.other 15 (by decide), z264.other 15 (by decide), z260.other 15 (by decide), g15]),
    (by rw [r292 17, z288.other 17 (by decide), z284.other 17 (by decide), z280.other 17 (by decide), z276.other 17 (by decide), z272.other 17 (by decide), z268.other 17 (by decide), z264.other 17 (by decide), z260.other 17 (by decide), g17]),
    (by rw [r292 11, z288.other 11 (by decide), z284.other 11 (by decide), z280.other 11 (by decide), z276.other 11 (by decide), z272.other 11 (by decide), z268.other 11 (by decide), z264.other 11 (by decide), x260]),
    (by rw [r292 13, z288.other 13 (by decide), z284.other 13 (by decide), z280.other 13 (by decide), z276.other 13 (by decide), z272.other 13 (by decide), z268.other 13 (by decide), z264.other 13 (by decide), z260.other 13 (by decide), g13]),
    (by rw [r292 16, z288.other 16 (by decide), z284.other 16 (by decide), x280]),
    (by rw [r292 5, x288])⟩

end Lantern.Proofs.RISCV64.GetBuildersSweepWithdrawals
