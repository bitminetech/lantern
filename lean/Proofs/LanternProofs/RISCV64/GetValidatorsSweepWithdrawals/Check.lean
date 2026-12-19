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

def checkLog (e : Env) (a : Args) : List Event := [
    rwEvent e 352 false (a.out+32) 8,
    quiet e 356,
    quiet e 360,
    quiet e 364,
    quiet e 368,
    rwEvent e 372 false (a.out+0) 8,
    quiet e 376,
    quiet e 380]


theorem runCheck (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem ws next k) (small : ws.size ≤ limit a)
    {amount : UInt64}
    (h : Ready e a.mode 352 u s)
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
    ∃ v t, Ready e a.mode (if next.toNat = 2^64-1 then 644 else 384) v t ∧
      Segment e u s v t (checkLog e a) ∧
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
      t.reg 16 = addr (dest a ws.size) ∧
      t.reg 5 = addr (next.toNat+1) := by
  let s352 := s
  have h352 : Ready e a.mode 352 u s352 := h
  have k352 : Held e s352 := keep
  have b352 : s352.mem = s.mem := rfl
  have hk := pub.done.1
  have read := frame pub small
  obtain ⟨u356,s356,h356,p352,z352⟩ := load8 h352 (by decide) (by decide)
    5 (by decide) 14 32 (by generalize a.mode = pr; cases pr <;> decide) (decode352 a.mode _ h352.board) (a.out+32) (outSpan he (off:=32) (by decide) (by decide)).fit ((outSpan he (off:=32) (by decide) (by decide)).aligned rfl)
    (fun q hq => by rw [← ha.1.read]; exact (ha.2.writePerm q ((outSpan he (off:=32) (by decide) (by decide)).wr q hq)).1)
    (by rw [g14];exact (BitVec.ofNat_add (a.out) 32).symm)
  have x352 : s356.reg 5 = addr (ws.size) :=
    z352.value.trans (congrArg addr (show readLE s352.mem (a.out+32) 8 = ws.size from by rw [b352];exact pub.count.2))
  have m352 := z352.mem
  have k356 := k352.put z352 (by unfold Guard;decide)
  have b356 : s356.mem = s.mem := by rw [m352]
  obtain ⟨u360,s360,h360,p356,z356⟩ := writeReg h356 (by decide) (by decide) (shift 5 5 4 .SLLI)
    (by generalize a.mode = pr; cases pr <;> decide) (decode356 a.mode _ h356.board) (lantern_store_size.retireSll _ _ h356.agree h356.board 5 5 4) rfl 5 (by decide)
    (s356.reg 5 <<< (4:Nat)) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h356.pc,h356.sp,rfl,rfl⟩)
  have x356 : s360.reg 5 = addr (ws.size*16) := by rw [z356.value,x352,leftShift]
  have m356 := z356.mem
  have k360 := k356.put z356 (by unfold Guard;decide)
  have b360 : s360.mem = s.mem := by rw [m356];exact b356
  obtain ⟨u364,s364,h364,p360,z360⟩ := writeReg h360 (by decide) (by decide) (alu 16 14 5 .ADD)
    (by generalize a.mode = pr; cases pr <;> decide) (decode360 a.mode _ h360.board) (lantern_store_size.retireAdd _ _ h360.agree h360.board 16 14 5) rfl 16 (by decide)
    (s360.reg 14 + s360.reg 5) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h360.pc,h360.sp,rfl,rfl⟩)
  have x360 : s364.reg 16 = addr (a.out+ws.size*16) := by rw [z360.value,z356.other 14 (by decide),z352.other 14 (by decide),g14,x356];exact (BitVec.ofNat_add (a.out) (ws.size*16)).symm
  have m360 := z360.mem
  have k364 := k360.put z360 (by unfold Guard;decide)
  have b364 : s364.mem = s.mem := by rw [m360];exact b360
  obtain ⟨u368,s368,h368,p364,z364⟩ := writeReg h364 (by decide) (by decide) (alu 5 5 5 .ADD)
    (by generalize a.mode = pr; cases pr <;> decide) (decode364 a.mode _ h364.board) (lantern_store_size.retireAdd _ _ h364.agree h364.board 5 5 5) rfl 5 (by decide)
    (s364.reg 5 + s364.reg 5) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h364.pc,h364.sp,rfl,rfl⟩)
  have x364 : s368.reg 5 = addr (ws.size*16+ws.size*16) := by rw [z364.value,z360.other 5 (by decide),x356];exact (BitVec.ofNat_add (ws.size*16) (ws.size*16)).symm
  have m364 := z364.mem
  have k368 := k364.put z364 (by unfold Guard;decide)
  have b368 : s368.mem = s.mem := by rw [m364];exact b364
  obtain ⟨u372,s372,h372,p368,z368⟩ := writeReg h368 (by decide) (by decide) (alu 16 16 5 .ADD)
    (by generalize a.mode = pr; cases pr <;> decide) (decode368 a.mode _ h368.board) (lantern_store_size.retireAdd _ _ h368.agree h368.board 16 16 5) rfl 16 (by decide)
    (s368.reg 16 + s368.reg 5) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h368.pc,h368.sp,rfl,rfl⟩)
  have x368 : s372.reg 16 = addr (dest a ws.size) := by rw [z368.value,z364.other 16 (by decide),x360,x364];exact rowEnd a.out ws.size 16
  have m368 := z368.mem
  have k372 := k368.put z368 (by unfold Guard;decide)
  have b372 : s372.mem = s.mem := by rw [m368];exact b368
  obtain ⟨u376,s376,h376,p372,z372⟩ := load8 h372 (by decide) (by decide)
    5 (by decide) 14 0 (by generalize a.mode = pr; cases pr <;> decide) (decode372 a.mode _ h372.board) (a.out+0) (outSpan he (off:=0) (by decide) (by decide)).fit ((outSpan he (off:=0) (by decide) (by decide)).aligned rfl)
    (fun q hq => by rw [← ha.1.read]; exact (ha.2.writePerm q ((outSpan he (off:=0) (by decide) (by decide)).wr q hq)).1)
    (by rw [z368.other 14 (by decide),z364.other 14 (by decide),z360.other 14 (by decide),z356.other 14 (by decide),z352.other 14 (by decide),g14];exact BitVec.add_zero _)
  have x372 : s376.reg 5 = addr (next.toNat) :=
    z372.value.trans (congrArg addr (show readLE s372.mem (a.out+0) 8 = next.toNat from by rw [b372];exact pub.index.2))
  have m372 := z372.mem
  have k376 := k372.put z372 (by unfold Guard;decide)
  have b376 : s376.mem = s.mem := by rw [m372];exact b372
  obtain ⟨u380,s380,h380,p376,z376⟩ := writeReg h376 (by decide) (by decide) (addi 5 5 1)
    (by generalize a.mode = pr; cases pr <;> decide) (decode376 a.mode _ h376.board) (lantern_store_size.retireAddi _ _ h376.agree h376.board 5 5 1) rfl 5 (by decide)
    (s376.reg 5 + (1 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h376.pc,h376.sp,rfl,rfl⟩)
  have x376 : s380.reg 5 = addr (next.toNat+1) := by rw [z376.value,x372];exact (BitVec.ofNat_add next.toNat 1).symm
  have m376 := z376.mem
  have k380 := k376.put z376 (by unfold Guard;decide)
  have b380 : s380.mem = s.mem := by rw [m376];exact b376
  obtain ⟨u384,s384,h384,p380,m380,r380⟩ := jump380 h380 (next.toNat = 2^64-1) (by rw [x376,show s380.reg 0 = 0 from rfl];exact wraps next)
  have k384 : Held e s384 := fun d hd ne => (r380 _).trans (k380 d hd ne)
  have b384 : s384.mem = s.mem := by rw [m380];exact b380
  exact ⟨_,
    _,
    h384,
    (((((((p352.join p356).join p360).join p364).join p368).join p372).join p376).join p380),
    b384,
    k384,
    (by rw [r380 10, z376.other 10 (by decide), z372.other 10 (by decide), z368.other 10 (by decide), z364.other 10 (by decide), z360.other 10 (by decide), z356.other 10 (by decide), z352.other 10 (by decide), g10]),
    (by rw [r380 12, z376.other 12 (by decide), z372.other 12 (by decide), z368.other 12 (by decide), z364.other 12 (by decide), z360.other 12 (by decide), z356.other 12 (by decide), z352.other 12 (by decide), g12]),
    (by rw [r380 14, z376.other 14 (by decide), z372.other 14 (by decide), z368.other 14 (by decide), z364.other 14 (by decide), z360.other 14 (by decide), z356.other 14 (by decide), z352.other 14 (by decide), g14]),
    (by rw [r380 28, z376.other 28 (by decide), z372.other 28 (by decide), z368.other 28 (by decide), z364.other 28 (by decide), z360.other 28 (by decide), z356.other 28 (by decide), z352.other 28 (by decide), g28]),
    (by rw [r380 31, z376.other 31 (by decide), z372.other 31 (by decide), z368.other 31 (by decide), z364.other 31 (by decide), z360.other 31 (by decide), z356.other 31 (by decide), z352.other 31 (by decide), g31]),
    (by rw [r380 6, z376.other 6 (by decide), z372.other 6 (by decide), z368.other 6 (by decide), z364.other 6 (by decide), z360.other 6 (by decide), z356.other 6 (by decide), z352.other 6 (by decide), g6]),
    (by rw [r380 7, z376.other 7 (by decide), z372.other 7 (by decide), z368.other 7 (by decide), z364.other 7 (by decide), z360.other 7 (by decide), z356.other 7 (by decide), z352.other 7 (by decide), g7]),
    (by rw [r380 29, z376.other 29 (by decide), z372.other 29 (by decide), z368.other 29 (by decide), z364.other 29 (by decide), z360.other 29 (by decide), z356.other 29 (by decide), z352.other 29 (by decide), g29]),
    (by rw [r380 30, z376.other 30 (by decide), z372.other 30 (by decide), z368.other 30 (by decide), z364.other 30 (by decide), z360.other 30 (by decide), z356.other 30 (by decide), z352.other 30 (by decide), g30]),
    (by rw [r380 15, z376.other 15 (by decide), z372.other 15 (by decide), z368.other 15 (by decide), z364.other 15 (by decide), z360.other 15 (by decide), z356.other 15 (by decide), z352.other 15 (by decide), g15]),
    (by rw [r380 17, z376.other 17 (by decide), z372.other 17 (by decide), z368.other 17 (by decide), z364.other 17 (by decide), z360.other 17 (by decide), z356.other 17 (by decide), z352.other 17 (by decide), g17]),
    (by rw [r380 11, z376.other 11 (by decide), z372.other 11 (by decide), z368.other 11 (by decide), z364.other 11 (by decide), z360.other 11 (by decide), z356.other 11 (by decide), z352.other 11 (by decide), g11]),
    (by rw [r380 13, z376.other 13 (by decide), z372.other 13 (by decide), z368.other 13 (by decide), z364.other 13 (by decide), z360.other 13 (by decide), z356.other 13 (by decide), z352.other 13 (by decide), g13]),
    (by rw [r380 16, z376.other 16 (by decide), z372.other 16 (by decide), x368]),
    (by rw [r380 5, x376])⟩

end Lantern.Proofs.RISCV64.GetValidatorsSweepWithdrawals
