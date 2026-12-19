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

def dueLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    rwEvent e 220 false (field a+0) 8,
    quiet e 224,
    quiet e 228,
    quiet e 232,
    quiet e 236,
    quiet e 240,
    rwEvent e 244 false (source a idx+88) 8,
    quiet e 248]


theorem runDue (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem ws next k) (small : ws.size ≤ limit a)
    (hi : idx < a.builders)
    (h : Ready e a.preset 220 u s)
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
    (g11 : s.reg 11 = addr (sum.toNat)) :
    ∃ v t, Ready e a.preset (if epoch a < due m a idx then 496 else 252) v t ∧
      Segment e u s v t (dueLog e a idx) ∧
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
      t.reg 11 = addr (sum.toNat) ∧
      t.reg 13 = addr (source a idx) := by
  let s220 := s
  have h220 : Ready e a.preset 220 u s220 := h
  have k220 : Held e s220 := keep
  have b220 : s220.mem = s.mem := rfl
  have hk := pub.done.1
  have read := frame pub small
  obtain ⟨u224,s224,h224,p220,z220⟩ := load8 h220 (by decide) (by decide)
    13 (by decide) 6 0 (by generalize a.preset = pr; cases pr <;> decide) (decode220 a.preset _ h220.board) (field a+0) (fieldSpan he (off:=0) (by decide) (by decide)).fit (fieldSpan he (off:=0) (by decide) (by decide)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((fieldSpan he (off:=0) (by decide) (by decide)).rd q hq))
    (by rw [g6];exact BitVec.add_zero _)
  have x220 : s224.reg 13 = addr (a.offset) :=
    z220.value.trans (congrArg addr (show readLE s220.mem (field a+0) 8 = a.offset from by rw [b220];exact (read.read he (fieldSpan he (off:=0) (by decide) (by decide)).toInput).trans he.off))
  have m220 := z220.mem
  have k224 := k220.put z220 (by unfold Guard;decide)
  have b224 : s224.mem = s.mem := by rw [m220]
  obtain ⟨u228,s228,h228,p224,z224⟩ := writeReg h224 (by decide) (by decide) (alu 13 10 13 .ADD)
    (by generalize a.preset = pr; cases pr <;> decide) (decode224 a.preset _ h224.board) (lantern_store_size.retireAdd _ _ h224.agree h224.board 13 10 13) rfl 13 (by decide)
    (s224.reg 10 + s224.reg 13) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h224.pc,h224.sp,rfl,rfl⟩)
  have x224 : s228.reg 13 = addr (base a) := by rw [z224.value,z220.other 10 (by decide),g10,x220];exact (BitVec.ofNat_add (a.state) (a.offset)).symm
  have m224 := z224.mem
  have k228 := k224.put z224 (by unfold Guard;decide)
  have b228 : s228.mem = s.mem := by rw [m224];exact b224
  obtain ⟨u232,s232,h232,p228,z228⟩ := writeReg h228 (by decide) (by decide) (shift 5 15 5 .SLLI)
    (by generalize a.preset = pr; cases pr <;> decide) (decode228 a.preset _ h228.board) (lantern_store_size.retireSll _ _ h228.agree h228.board 5 15 5) rfl 5 (by decide)
    (s228.reg 15 <<< (5:Nat)) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h228.pc,h228.sp,rfl,rfl⟩)
  have x228 : s232.reg 5 = addr (idx*32) := by rw [z228.value,z224.other 15 (by decide),z220.other 15 (by decide),g15,leftShift]
  have m228 := z228.mem
  have k232 := k228.put z228 (by unfold Guard;decide)
  have b232 : s232.mem = s.mem := by rw [m228];exact b228
  obtain ⟨u236,s236,h236,p232,z232⟩ := writeReg h232 (by decide) (by decide) (alu 13 13 5 .ADD)
    (by generalize a.preset = pr; cases pr <;> decide) (decode232 a.preset _ h232.board) (lantern_store_size.retireAdd _ _ h232.agree h232.board 13 13 5) rfl 13 (by decide)
    (s232.reg 13 + s232.reg 5) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h232.pc,h232.sp,rfl,rfl⟩)
  have x232 : s236.reg 13 = addr (base a + idx*32) := by rw [z232.value,z228.other 13 (by decide),x224,x228];exact (BitVec.ofNat_add (base a) (idx*32)).symm
  have m232 := z232.mem
  have k236 := k232.put z232 (by unfold Guard;decide)
  have b236 : s236.mem = s.mem := by rw [m232];exact b232
  obtain ⟨u240,s240,h240,p236,z236⟩ := writeReg h236 (by decide) (by decide) (alu 5 5 5 .ADD)
    (by generalize a.preset = pr; cases pr <;> decide) (decode236 a.preset _ h236.board) (lantern_store_size.retireAdd _ _ h236.agree h236.board 5 5 5) rfl 5 (by decide)
    (s236.reg 5 + s236.reg 5) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h236.pc,h236.sp,rfl,rfl⟩)
  have x236 : s240.reg 5 = addr (idx*32 + idx*32) := by rw [z236.value,z232.other 5 (by decide),x228];exact (BitVec.ofNat_add (idx*32) (idx*32)).symm
  have m236 := z236.mem
  have k240 := k236.put z236 (by unfold Guard;decide)
  have b240 : s240.mem = s.mem := by rw [m236];exact b236
  obtain ⟨u244,s244,h244,p240,z240⟩ := writeReg h240 (by decide) (by decide) (alu 13 13 5 .ADD)
    (by generalize a.preset = pr; cases pr <;> decide) (decode240 a.preset _ h240.board) (lantern_store_size.retireAdd _ _ h240.agree h240.board 13 13 5) rfl 13 (by decide)
    (s240.reg 13 + s240.reg 5) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h240.pc,h240.sp,rfl,rfl⟩)
  have x240 : s244.reg 13 = addr (source a idx) := by rw [z240.value,z236.other 13 (by decide),x232,x236];exact rowEnd (base a) idx 32
  have m240 := z240.mem
  have k244 := k240.put z240 (by unfold Guard;decide)
  have b244 : s244.mem = s.mem := by rw [m240];exact b240
  obtain ⟨u248,s248,h248,p244,z244⟩ := load8 h244 (by decide) (by decide)
    5 (by decide) 13 88 (by generalize a.preset = pr; cases pr <;> decide) (decode244 a.preset _ h244.board) (source a idx+88) (itemAligned he hi (off:=88) (by decide) (by decide)).fit (itemAligned he hi (off:=88) (by decide) (by decide)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((itemAligned he hi (off:=88) (by decide) (by decide)).rd q hq))
    (by rw [x240];exact (BitVec.ofNat_add (source a idx) 88).symm)
  have x244 : s248.reg 5 = addr (due m a idx) :=
    z244.value.trans (congrArg addr (show readLE s244.mem (source a idx+88) 8 = due m a idx from by rw [b244];exact (read.read he (itemAligned he hi (off:=88) (by decide) (by decide)).toInput).trans rfl))
  have m244 := z244.mem
  have k248 := k244.put z244 (by unfold Guard;decide)
  have b248 : s248.mem = s.mem := by rw [m244];exact b244
  obtain ⟨u252,s252,h252,p248,m248,r248⟩ := jump248 h248 (epoch a < due m a idx) (by rw [z244.other 30 (by decide),z240.other 30 (by decide),z236.other 30 (by decide),z232.other 30 (by decide),z228.other 30 (by decide),z224.other 30 (by decide),z220.other 30 (by decide),g30,addrVal (clockLt he),x244,addrVal (show due m a idx < 2^64 from GetIndexForNewBuilder.u64At_lt _ _)])
  have k252 : Held e s252 := fun d hd ne => (r248 _).trans (k248 d hd ne)
  have b252 : s252.mem = s.mem := by rw [m248];exact b248
  exact ⟨_,
    _,
    h252,
    (((((((p220.join p224).join p228).join p232).join p236).join p240).join p244).join p248),
    b252,
    k252,
    (by rw [r248 10, z244.other 10 (by decide), z240.other 10 (by decide), z236.other 10 (by decide), z232.other 10 (by decide), z228.other 10 (by decide), z224.other 10 (by decide), z220.other 10 (by decide), g10]),
    (by rw [r248 12, z244.other 12 (by decide), z240.other 12 (by decide), z236.other 12 (by decide), z232.other 12 (by decide), z228.other 12 (by decide), z224.other 12 (by decide), z220.other 12 (by decide), g12]),
    (by rw [r248 14, z244.other 14 (by decide), z240.other 14 (by decide), z236.other 14 (by decide), z232.other 14 (by decide), z228.other 14 (by decide), z224.other 14 (by decide), z220.other 14 (by decide), g14]),
    (by rw [r248 28, z244.other 28 (by decide), z240.other 28 (by decide), z236.other 28 (by decide), z232.other 28 (by decide), z228.other 28 (by decide), z224.other 28 (by decide), z220.other 28 (by decide), g28]),
    (by rw [r248 31, z244.other 31 (by decide), z240.other 31 (by decide), z236.other 31 (by decide), z232.other 31 (by decide), z228.other 31 (by decide), z224.other 31 (by decide), z220.other 31 (by decide), g31]),
    (by rw [r248 6, z244.other 6 (by decide), z240.other 6 (by decide), z236.other 6 (by decide), z232.other 6 (by decide), z228.other 6 (by decide), z224.other 6 (by decide), z220.other 6 (by decide), g6]),
    (by rw [r248 7, z244.other 7 (by decide), z240.other 7 (by decide), z236.other 7 (by decide), z232.other 7 (by decide), z228.other 7 (by decide), z224.other 7 (by decide), z220.other 7 (by decide), g7]),
    (by rw [r248 29, z244.other 29 (by decide), z240.other 29 (by decide), z236.other 29 (by decide), z232.other 29 (by decide), z228.other 29 (by decide), z224.other 29 (by decide), z220.other 29 (by decide), g29]),
    (by rw [r248 30, z244.other 30 (by decide), z240.other 30 (by decide), z236.other 30 (by decide), z232.other 30 (by decide), z228.other 30 (by decide), z224.other 30 (by decide), z220.other 30 (by decide), g30]),
    (by rw [r248 15, z244.other 15 (by decide), z240.other 15 (by decide), z236.other 15 (by decide), z232.other 15 (by decide), z228.other 15 (by decide), z224.other 15 (by decide), z220.other 15 (by decide), g15]),
    (by rw [r248 17, z244.other 17 (by decide), z240.other 17 (by decide), z236.other 17 (by decide), z232.other 17 (by decide), z228.other 17 (by decide), z224.other 17 (by decide), z220.other 17 (by decide), g17]),
    (by rw [r248 11, z244.other 11 (by decide), z240.other 11 (by decide), z236.other 11 (by decide), z232.other 11 (by decide), z228.other 11 (by decide), z224.other 11 (by decide), z220.other 11 (by decide), g11]),
    (by rw [r248 13, z244.other 13 (by decide), x240])⟩

end Lantern.Proofs.RISCV64.GetBuildersSweepWithdrawals
