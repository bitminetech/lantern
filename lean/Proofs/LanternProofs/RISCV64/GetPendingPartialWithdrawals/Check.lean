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

def checkLog (e : Env) (a : Args) : List Event := [
    rwEvent e 336 false (a.out+32) 8,
    quiet e 340,
    quiet e 344,
    quiet e 348,
    quiet e 352,
    rwEvent e 356 false (a.out+0) 8,
    quiet e 360,
    quiet e 364]


theorem runCheck (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem ws next k) (small : ws.size ≤ limit a)
    {amount : UInt64}
    (h : Ready e a.mode 336 u s)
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
    ∃ v t, Ready e a.mode (if next.toNat = 2^64-1 then 620 else 368) v t ∧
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
      t.reg 29 = addr (a.queued) ∧
      t.reg 30 = addr (epoch a) ∧
      t.reg 15 = addr (pending a k) ∧
      t.reg 17 = addr (idx) ∧
      t.reg 11 = addr (amount.toNat) ∧
      t.reg 13 = addr (source a idx) ∧
      t.reg 16 = addr (dest a ws.size) ∧
      t.reg 5 = addr (next.toNat+1) := by
  let s336 := s
  have h336 : Ready e a.mode 336 u s336 := h
  have k336 : Held e s336 := keep
  have b336 : s336.mem = s.mem := rfl
  have hk := pub.done.1
  have read := frame pub small
  obtain ⟨u340,s340,h340,p336,z336⟩ := load8 h336 (by decide) (by decide)
    5 (by decide) 14 32 (by generalize a.mode = pr; cases pr <;> decide) (decode336 a.mode _ h336.board) (a.out+32) (outSpan he (off:=32) (by decide) (by decide)).fit ((outSpan he (off:=32) (by decide) (by decide)).aligned rfl)
    (fun q hrd => by rw [← ha.1.read]; exact (ha.2.writePerm q ((outSpan he (off:=32) (by decide) (by decide)).wr q hrd)).1)
    (by rw [g14];exact (BitVec.ofNat_add (a.out) 32).symm)
  have x336 : s340.reg 5 = addr (ws.size) :=
    z336.value.trans (congrArg addr (show readLE s336.mem (a.out+32) 8 = ws.size from by rw [b336];exact pub.count.2))
  have m336 := z336.mem
  have k340 := k336.put z336 (by unfold Guard;decide)
  have b340 : s340.mem = s.mem := by rw [m336]
  obtain ⟨u344,s344,h344,p340,z340⟩ := writeReg h340 (by decide) (by decide) (shift 5 5 4 .SLLI)
    (by generalize a.mode = pr; cases pr <;> decide) (decode340 a.mode _ h340.board) (lantern_store_size.retireSll _ _ h340.agree h340.board 5 5 4) rfl 5 (by decide)
    (s340.reg 5 <<< (4:Nat)) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h340.pc,h340.sp,rfl,rfl⟩)
  have x340 : s344.reg 5 = addr (ws.size*16) := by rw [z340.value,x336,leftShift]
  have m340 := z340.mem
  have k344 := k340.put z340 (by unfold Guard;decide)
  have b344 : s344.mem = s.mem := by rw [m340];exact b340
  obtain ⟨u348,s348,h348,p344,z344⟩ := writeReg h344 (by decide) (by decide) (alu 16 14 5 .ADD)
    (by generalize a.mode = pr; cases pr <;> decide) (decode344 a.mode _ h344.board) (lantern_store_size.retireAdd _ _ h344.agree h344.board 16 14 5) rfl 16 (by decide)
    (s344.reg 14 + s344.reg 5) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h344.pc,h344.sp,rfl,rfl⟩)
  have x344 : s348.reg 16 = addr (a.out+ws.size*16) := by rw [z344.value,z340.other 14 (by decide),z336.other 14 (by decide),g14,x340];exact (BitVec.ofNat_add (a.out) (ws.size*16)).symm
  have m344 := z344.mem
  have k348 := k344.put z344 (by unfold Guard;decide)
  have b348 : s348.mem = s.mem := by rw [m344];exact b344
  obtain ⟨u352,s352,h352,p348,z348⟩ := writeReg h348 (by decide) (by decide) (alu 5 5 5 .ADD)
    (by generalize a.mode = pr; cases pr <;> decide) (decode348 a.mode _ h348.board) (lantern_store_size.retireAdd _ _ h348.agree h348.board 5 5 5) rfl 5 (by decide)
    (s348.reg 5 + s348.reg 5) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h348.pc,h348.sp,rfl,rfl⟩)
  have x348 : s352.reg 5 = addr (ws.size*16+ws.size*16) := by rw [z348.value,z344.other 5 (by decide),x340];exact (BitVec.ofNat_add (ws.size*16) (ws.size*16)).symm
  have m348 := z348.mem
  have k352 := k348.put z348 (by unfold Guard;decide)
  have b352 : s352.mem = s.mem := by rw [m348];exact b348
  obtain ⟨u356,s356,h356,p352,z352⟩ := writeReg h352 (by decide) (by decide) (alu 16 16 5 .ADD)
    (by generalize a.mode = pr; cases pr <;> decide) (decode352 a.mode _ h352.board) (lantern_store_size.retireAdd _ _ h352.agree h352.board 16 16 5) rfl 16 (by decide)
    (s352.reg 16 + s352.reg 5) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h352.pc,h352.sp,rfl,rfl⟩)
  have x352 : s356.reg 16 = addr (dest a ws.size) := by rw [z352.value,z348.other 16 (by decide),x344,x348];exact rowEnd a.out ws.size 16
  have m352 := z352.mem
  have k356 := k352.put z352 (by unfold Guard;decide)
  have b356 : s356.mem = s.mem := by rw [m352];exact b352
  obtain ⟨u360,s360,h360,p356,z356⟩ := load8 h356 (by decide) (by decide)
    5 (by decide) 14 0 (by generalize a.mode = pr; cases pr <;> decide) (decode356 a.mode _ h356.board) (a.out+0) (outSpan he (off:=0) (by decide) (by decide)).fit ((outSpan he (off:=0) (by decide) (by decide)).aligned rfl)
    (fun q hrd => by rw [← ha.1.read]; exact (ha.2.writePerm q ((outSpan he (off:=0) (by decide) (by decide)).wr q hrd)).1)
    (by rw [z352.other 14 (by decide),z348.other 14 (by decide),z344.other 14 (by decide),z340.other 14 (by decide),z336.other 14 (by decide),g14];exact BitVec.add_zero _)
  have x356 : s360.reg 5 = addr (next.toNat) :=
    z356.value.trans (congrArg addr (show readLE s356.mem (a.out+0) 8 = next.toNat from by rw [b356];exact pub.index.2))
  have m356 := z356.mem
  have k360 := k356.put z356 (by unfold Guard;decide)
  have b360 : s360.mem = s.mem := by rw [m356];exact b356
  obtain ⟨u364,s364,h364,p360,z360⟩ := writeReg h360 (by decide) (by decide) (addi 5 5 1)
    (by generalize a.mode = pr; cases pr <;> decide) (decode360 a.mode _ h360.board) (lantern_store_size.retireAddi _ _ h360.agree h360.board 5 5 1) rfl 5 (by decide)
    (s360.reg 5 + (1 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h360.pc,h360.sp,rfl,rfl⟩)
  have x360 : s364.reg 5 = addr (next.toNat+1) := by rw [z360.value,x356];exact (BitVec.ofNat_add next.toNat 1).symm
  have m360 := z360.mem
  have k364 := k360.put z360 (by unfold Guard;decide)
  have b364 : s364.mem = s.mem := by rw [m360];exact b360
  obtain ⟨u368,s368,h368,p364,m364,r364⟩ := jump364 h364 (next.toNat = 2^64-1) (by rw [x360,show s364.reg 0 = 0 from rfl];exact wraps next)
  have k368 : Held e s368 := fun d hd ne => (r364 _).trans (k364 d hd ne)
  have b368 : s368.mem = s.mem := by rw [m364];exact b364
  exact ⟨_,
    _,
    h368,
    (((((((p336.join p340).join p344).join p348).join p352).join p356).join p360).join p364),
    b368,
    k368,
    (by rw [r364 10, z360.other 10 (by decide), z356.other 10 (by decide), z352.other 10 (by decide), z348.other 10 (by decide), z344.other 10 (by decide), z340.other 10 (by decide), z336.other 10 (by decide), g10]),
    (by rw [r364 12, z360.other 12 (by decide), z356.other 12 (by decide), z352.other 12 (by decide), z348.other 12 (by decide), z344.other 12 (by decide), z340.other 12 (by decide), z336.other 12 (by decide), g12]),
    (by rw [r364 14, z360.other 14 (by decide), z356.other 14 (by decide), z352.other 14 (by decide), z348.other 14 (by decide), z344.other 14 (by decide), z340.other 14 (by decide), z336.other 14 (by decide), g14]),
    (by rw [r364 28, z360.other 28 (by decide), z356.other 28 (by decide), z352.other 28 (by decide), z348.other 28 (by decide), z344.other 28 (by decide), z340.other 28 (by decide), z336.other 28 (by decide), g28]),
    (by rw [r364 31, z360.other 31 (by decide), z356.other 31 (by decide), z352.other 31 (by decide), z348.other 31 (by decide), z344.other 31 (by decide), z340.other 31 (by decide), z336.other 31 (by decide), g31]),
    (by rw [r364 6, z360.other 6 (by decide), z356.other 6 (by decide), z352.other 6 (by decide), z348.other 6 (by decide), z344.other 6 (by decide), z340.other 6 (by decide), z336.other 6 (by decide), g6]),
    (by rw [r364 7, z360.other 7 (by decide), z356.other 7 (by decide), z352.other 7 (by decide), z348.other 7 (by decide), z344.other 7 (by decide), z340.other 7 (by decide), z336.other 7 (by decide), g7]),
    (by rw [r364 29, z360.other 29 (by decide), z356.other 29 (by decide), z352.other 29 (by decide), z348.other 29 (by decide), z344.other 29 (by decide), z340.other 29 (by decide), z336.other 29 (by decide), g29]),
    (by rw [r364 30, z360.other 30 (by decide), z356.other 30 (by decide), z352.other 30 (by decide), z348.other 30 (by decide), z344.other 30 (by decide), z340.other 30 (by decide), z336.other 30 (by decide), g30]),
    (by rw [r364 15, z360.other 15 (by decide), z356.other 15 (by decide), z352.other 15 (by decide), z348.other 15 (by decide), z344.other 15 (by decide), z340.other 15 (by decide), z336.other 15 (by decide), g15]),
    (by rw [r364 17, z360.other 17 (by decide), z356.other 17 (by decide), z352.other 17 (by decide), z348.other 17 (by decide), z344.other 17 (by decide), z340.other 17 (by decide), z336.other 17 (by decide), g17]),
    (by rw [r364 11, z360.other 11 (by decide), z356.other 11 (by decide), z352.other 11 (by decide), z348.other 11 (by decide), z344.other 11 (by decide), z340.other 11 (by decide), z336.other 11 (by decide), g11]),
    (by rw [r364 13, z360.other 13 (by decide), z356.other 13 (by decide), z352.other 13 (by decide), z348.other 13 (by decide), z344.other 13 (by decide), z340.other 13 (by decide), z336.other 13 (by decide), g13]),
    (by rw [r364 16, z360.other 16 (by decide), z356.other 16 (by decide), x352]),
    (by rw [r364 5, x360])⟩

end Lantern.Proofs.RISCV64.GetPendingPartialWithdrawals
