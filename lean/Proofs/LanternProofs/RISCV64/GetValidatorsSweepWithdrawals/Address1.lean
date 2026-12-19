import LanternProofs.ValidatorSweepMatching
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

def address1Log (e : Env) (a : Args) (idx : Nat) (pos : Nat) : List Event := [
    rwEvent e 476 false (source a idx+68) 1,
    rwEvent e 480 true (dest a pos+64) 1,
    rwEvent e 484 false (source a idx+69) 1,
    rwEvent e 488 true (dest a pos+65) 1,
    rwEvent e 492 false (source a idx+70) 1,
    rwEvent e 496 true (dest a pos+66) 1,
    rwEvent e 500 false (source a idx+71) 1,
    rwEvent e 504 true (dest a pos+67) 1,
    rwEvent e 508 false (source a idx+72) 1,
    rwEvent e 512 true (dest a pos+68) 1,
    rwEvent e 516 false (source a idx+73) 1,
    rwEvent e 520 true (dest a pos+69) 1,
    rwEvent e 524 false (source a idx+74) 1,
    rwEvent e 528 true (dest a pos+70) 1,
    rwEvent e 532 false (source a idx+75) 1,
    rwEvent e 536 true (dest a pos+71) 1]


theorem runAddress1 (ha : admitted e m a) (he : Entry m a)
    {pos : Nat} (space : pos < limit a)
    (hi : idx < a.validators) (read : Lantern.Proofs.GetValidatorsSweepWithdrawals.Frame m a s.mem)
    (h : Ready e a.mode 476 u s)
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
    (g13 : s.reg 13 = addr (source a idx))
    (g16 : s.reg 16 = addr (dest a pos)) :
    ∃ v t, Ready e a.mode 540 v t ∧
      Segment e u s v t (address1Log e a idx pos) ∧
      Lantern.Reference.ForkDataRoot.Wrote s.mem t.mem (dest a pos+64) 8 (readLE m (source a idx+68) 8) ∧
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
      t.reg 13 = addr (source a idx) ∧
      t.reg 16 = addr (dest a pos) := by
  let s476 := s
  have h476 : Ready e a.mode 476 u s476 := h
  have k476 : Held e s476 := keep
  have b476 : s476.mem = s.mem := rfl
  obtain ⟨u480,s480,h480,p476,z476⟩ := load1 h476 (by decide) (by decide)
    5 (by decide) 13 68 (by generalize a.mode = pr; cases pr <;> decide) (decode476 a.mode _ h476.board) (source a idx+68) (itemSpan he hi (off:=68) (n:=1) (by decide)).fit
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((itemSpan he hi (off:=68) (n:=1) (by decide)).rd q hq))
    (by rw [g13];exact (BitVec.ofNat_add (source a idx) 68).symm)
  have x476 : s480.reg 5 = addr (readLE m (source a idx+68) 1) :=
    z476.value.trans (congrArg addr (show readLE s476.mem (source a idx+68) 1 = readLE m (source a idx+68) 1 from by rw [b476];exact read.read he (itemSpan he hi (off:=68) (n:=1) (by decide))))
  have m476 := z476.mem
  have k480 := k476.put z476 (by unfold Guard;decide)
  have b480 : s480.mem = s.mem := by rw [m476]
  obtain ⟨u484,s484,h484,p480,r480,wr480⟩ := publishByte ha h480 (by decide) (by decide)
    5 16 64 (by generalize a.mode = pr; cases pr <;> decide) (decode480 a.mode _ h480.board)
    (destSpan he space (off:=64) (n:=1) (by decide) (by decide)).fit  (by rw [z476.other 16 (by decide),g16];exact (BitVec.ofNat_add (dest a pos) 64).symm)
    (destSpan he space (off:=64) (n:=1) (by decide) (by decide)).wr (x:=readLE m (source a idx+68) 1) x476 (oneLt _ _)
  have k484 : Held e s484 := fun d hd ne => (r480 _).trans (k480 d hd ne)
  rw [b480] at wr480
  have b484 := wr480
  have rd484 := read.step (destSpan he space (off:=64) (n:=1) (by decide) (by decide)) wr480
  obtain ⟨u488,s488,h488,p484,z484⟩ := load1 h484 (by decide) (by decide)
    5 (by decide) 13 69 (by generalize a.mode = pr; cases pr <;> decide) (decode484 a.mode _ h484.board) (source a idx+69) (itemSpan he hi (off:=69) (n:=1) (by decide)).fit
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((itemSpan he hi (off:=69) (n:=1) (by decide)).rd q hq))
    (by rw [r480 13,z476.other 13 (by decide),g13];exact (BitVec.ofNat_add (source a idx) 69).symm)
  have x484 : s488.reg 5 = addr (readLE m (source a idx+69) 1) :=
    z484.value.trans (congrArg addr (show readLE s484.mem (source a idx+69) 1 = readLE m (source a idx+69) 1 from rd484.read he (itemSpan he hi (off:=69) (n:=1) (by decide))))
  have m484 := z484.mem
  have k488 := k484.put z484 (by unfold Guard;decide)
  have b488 := b484
  rw [← show s488.mem = s484.mem by rw [m484]] at b488
  have rd488 := rd484
  rw [← show s488.mem = s484.mem by rw [m484]] at rd488
  obtain ⟨u492,s492,h492,p488,r488,wr488⟩ := publishByte ha h488 (by decide) (by decide)
    5 16 65 (by generalize a.mode = pr; cases pr <;> decide) (decode488 a.mode _ h488.board)
    (destSpan he space (off:=65) (n:=1) (by decide) (by decide)).fit  (by rw [z484.other 16 (by decide),r480 16,z476.other 16 (by decide),g16];exact (BitVec.ofNat_add (dest a pos) 65).symm)
    (destSpan he space (off:=65) (n:=1) (by decide) (by decide)).wr (x:=readLE m (source a idx+69) 1) x484 (oneLt _ _)
  have k492 : Held e s492 := fun d hd ne => (r488 _).trans (k488 d hd ne)
  have b492 := snoc b488 (destSpan he space (off:=64) (n:=2) (by decide) (by decide)).fit wr488
  have rd492 := rd488.step (destSpan he space (off:=65) (n:=1) (by decide) (by decide)) wr488
  obtain ⟨u496,s496,h496,p492,z492⟩ := load1 h492 (by decide) (by decide)
    5 (by decide) 13 70 (by generalize a.mode = pr; cases pr <;> decide) (decode492 a.mode _ h492.board) (source a idx+70) (itemSpan he hi (off:=70) (n:=1) (by decide)).fit
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((itemSpan he hi (off:=70) (n:=1) (by decide)).rd q hq))
    (by rw [r488 13,z484.other 13 (by decide),r480 13,z476.other 13 (by decide),g13];exact (BitVec.ofNat_add (source a idx) 70).symm)
  have x492 : s496.reg 5 = addr (readLE m (source a idx+70) 1) :=
    z492.value.trans (congrArg addr (show readLE s492.mem (source a idx+70) 1 = readLE m (source a idx+70) 1 from rd492.read he (itemSpan he hi (off:=70) (n:=1) (by decide))))
  have m492 := z492.mem
  have k496 := k492.put z492 (by unfold Guard;decide)
  have b496 := b492
  rw [← show s496.mem = s492.mem by rw [m492]] at b496
  have rd496 := rd492
  rw [← show s496.mem = s492.mem by rw [m492]] at rd496
  obtain ⟨u500,s500,h500,p496,r496,wr496⟩ := publishByte ha h496 (by decide) (by decide)
    5 16 66 (by generalize a.mode = pr; cases pr <;> decide) (decode496 a.mode _ h496.board)
    (destSpan he space (off:=66) (n:=1) (by decide) (by decide)).fit  (by rw [z492.other 16 (by decide),r488 16,z484.other 16 (by decide),r480 16,z476.other 16 (by decide),g16];exact (BitVec.ofNat_add (dest a pos) 66).symm)
    (destSpan he space (off:=66) (n:=1) (by decide) (by decide)).wr (x:=readLE m (source a idx+70) 1) x492 (oneLt _ _)
  have k500 : Held e s500 := fun d hd ne => (r496 _).trans (k496 d hd ne)
  have b500 := snoc b496 (destSpan he space (off:=64) (n:=3) (by decide) (by decide)).fit wr496
  have rd500 := rd496.step (destSpan he space (off:=66) (n:=1) (by decide) (by decide)) wr496
  obtain ⟨u504,s504,h504,p500,z500⟩ := load1 h500 (by decide) (by decide)
    5 (by decide) 13 71 (by generalize a.mode = pr; cases pr <;> decide) (decode500 a.mode _ h500.board) (source a idx+71) (itemSpan he hi (off:=71) (n:=1) (by decide)).fit
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((itemSpan he hi (off:=71) (n:=1) (by decide)).rd q hq))
    (by rw [r496 13,z492.other 13 (by decide),r488 13,z484.other 13 (by decide),r480 13,z476.other 13 (by decide),g13];exact (BitVec.ofNat_add (source a idx) 71).symm)
  have x500 : s504.reg 5 = addr (readLE m (source a idx+71) 1) :=
    z500.value.trans (congrArg addr (show readLE s500.mem (source a idx+71) 1 = readLE m (source a idx+71) 1 from rd500.read he (itemSpan he hi (off:=71) (n:=1) (by decide))))
  have m500 := z500.mem
  have k504 := k500.put z500 (by unfold Guard;decide)
  have b504 := b500
  rw [← show s504.mem = s500.mem by rw [m500]] at b504
  have rd504 := rd500
  rw [← show s504.mem = s500.mem by rw [m500]] at rd504
  obtain ⟨u508,s508,h508,p504,r504,wr504⟩ := publishByte ha h504 (by decide) (by decide)
    5 16 67 (by generalize a.mode = pr; cases pr <;> decide) (decode504 a.mode _ h504.board)
    (destSpan he space (off:=67) (n:=1) (by decide) (by decide)).fit  (by rw [z500.other 16 (by decide),r496 16,z492.other 16 (by decide),r488 16,z484.other 16 (by decide),r480 16,z476.other 16 (by decide),g16];exact (BitVec.ofNat_add (dest a pos) 67).symm)
    (destSpan he space (off:=67) (n:=1) (by decide) (by decide)).wr (x:=readLE m (source a idx+71) 1) x500 (oneLt _ _)
  have k508 : Held e s508 := fun d hd ne => (r504 _).trans (k504 d hd ne)
  have b508 := snoc b504 (destSpan he space (off:=64) (n:=4) (by decide) (by decide)).fit wr504
  have rd508 := rd504.step (destSpan he space (off:=67) (n:=1) (by decide) (by decide)) wr504
  obtain ⟨u512,s512,h512,p508,z508⟩ := load1 h508 (by decide) (by decide)
    5 (by decide) 13 72 (by generalize a.mode = pr; cases pr <;> decide) (decode508 a.mode _ h508.board) (source a idx+72) (itemSpan he hi (off:=72) (n:=1) (by decide)).fit
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((itemSpan he hi (off:=72) (n:=1) (by decide)).rd q hq))
    (by rw [r504 13,z500.other 13 (by decide),r496 13,z492.other 13 (by decide),r488 13,z484.other 13 (by decide),r480 13,z476.other 13 (by decide),g13];exact (BitVec.ofNat_add (source a idx) 72).symm)
  have x508 : s512.reg 5 = addr (readLE m (source a idx+72) 1) :=
    z508.value.trans (congrArg addr (show readLE s508.mem (source a idx+72) 1 = readLE m (source a idx+72) 1 from rd508.read he (itemSpan he hi (off:=72) (n:=1) (by decide))))
  have m508 := z508.mem
  have k512 := k508.put z508 (by unfold Guard;decide)
  have b512 := b508
  rw [← show s512.mem = s508.mem by rw [m508]] at b512
  have rd512 := rd508
  rw [← show s512.mem = s508.mem by rw [m508]] at rd512
  obtain ⟨u516,s516,h516,p512,r512,wr512⟩ := publishByte ha h512 (by decide) (by decide)
    5 16 68 (by generalize a.mode = pr; cases pr <;> decide) (decode512 a.mode _ h512.board)
    (destSpan he space (off:=68) (n:=1) (by decide) (by decide)).fit  (by rw [z508.other 16 (by decide),r504 16,z500.other 16 (by decide),r496 16,z492.other 16 (by decide),r488 16,z484.other 16 (by decide),r480 16,z476.other 16 (by decide),g16];exact (BitVec.ofNat_add (dest a pos) 68).symm)
    (destSpan he space (off:=68) (n:=1) (by decide) (by decide)).wr (x:=readLE m (source a idx+72) 1) x508 (oneLt _ _)
  have k516 : Held e s516 := fun d hd ne => (r512 _).trans (k512 d hd ne)
  have b516 := snoc b512 (destSpan he space (off:=64) (n:=5) (by decide) (by decide)).fit wr512
  have rd516 := rd512.step (destSpan he space (off:=68) (n:=1) (by decide) (by decide)) wr512
  obtain ⟨u520,s520,h520,p516,z516⟩ := load1 h516 (by decide) (by decide)
    5 (by decide) 13 73 (by generalize a.mode = pr; cases pr <;> decide) (decode516 a.mode _ h516.board) (source a idx+73) (itemSpan he hi (off:=73) (n:=1) (by decide)).fit
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((itemSpan he hi (off:=73) (n:=1) (by decide)).rd q hq))
    (by rw [r512 13,z508.other 13 (by decide),r504 13,z500.other 13 (by decide),r496 13,z492.other 13 (by decide),r488 13,z484.other 13 (by decide),r480 13,z476.other 13 (by decide),g13];exact (BitVec.ofNat_add (source a idx) 73).symm)
  have x516 : s520.reg 5 = addr (readLE m (source a idx+73) 1) :=
    z516.value.trans (congrArg addr (show readLE s516.mem (source a idx+73) 1 = readLE m (source a idx+73) 1 from rd516.read he (itemSpan he hi (off:=73) (n:=1) (by decide))))
  have m516 := z516.mem
  have k520 := k516.put z516 (by unfold Guard;decide)
  have b520 := b516
  rw [← show s520.mem = s516.mem by rw [m516]] at b520
  have rd520 := rd516
  rw [← show s520.mem = s516.mem by rw [m516]] at rd520
  obtain ⟨u524,s524,h524,p520,r520,wr520⟩ := publishByte ha h520 (by decide) (by decide)
    5 16 69 (by generalize a.mode = pr; cases pr <;> decide) (decode520 a.mode _ h520.board)
    (destSpan he space (off:=69) (n:=1) (by decide) (by decide)).fit  (by rw [z516.other 16 (by decide),r512 16,z508.other 16 (by decide),r504 16,z500.other 16 (by decide),r496 16,z492.other 16 (by decide),r488 16,z484.other 16 (by decide),r480 16,z476.other 16 (by decide),g16];exact (BitVec.ofNat_add (dest a pos) 69).symm)
    (destSpan he space (off:=69) (n:=1) (by decide) (by decide)).wr (x:=readLE m (source a idx+73) 1) x516 (oneLt _ _)
  have k524 : Held e s524 := fun d hd ne => (r520 _).trans (k520 d hd ne)
  have b524 := snoc b520 (destSpan he space (off:=64) (n:=6) (by decide) (by decide)).fit wr520
  have rd524 := rd520.step (destSpan he space (off:=69) (n:=1) (by decide) (by decide)) wr520
  obtain ⟨u528,s528,h528,p524,z524⟩ := load1 h524 (by decide) (by decide)
    5 (by decide) 13 74 (by generalize a.mode = pr; cases pr <;> decide) (decode524 a.mode _ h524.board) (source a idx+74) (itemSpan he hi (off:=74) (n:=1) (by decide)).fit
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((itemSpan he hi (off:=74) (n:=1) (by decide)).rd q hq))
    (by rw [r520 13,z516.other 13 (by decide),r512 13,z508.other 13 (by decide),r504 13,z500.other 13 (by decide),r496 13,z492.other 13 (by decide),r488 13,z484.other 13 (by decide),r480 13,z476.other 13 (by decide),g13];exact (BitVec.ofNat_add (source a idx) 74).symm)
  have x524 : s528.reg 5 = addr (readLE m (source a idx+74) 1) :=
    z524.value.trans (congrArg addr (show readLE s524.mem (source a idx+74) 1 = readLE m (source a idx+74) 1 from rd524.read he (itemSpan he hi (off:=74) (n:=1) (by decide))))
  have m524 := z524.mem
  have k528 := k524.put z524 (by unfold Guard;decide)
  have b528 := b524
  rw [← show s528.mem = s524.mem by rw [m524]] at b528
  have rd528 := rd524
  rw [← show s528.mem = s524.mem by rw [m524]] at rd528
  obtain ⟨u532,s532,h532,p528,r528,wr528⟩ := publishByte ha h528 (by decide) (by decide)
    5 16 70 (by generalize a.mode = pr; cases pr <;> decide) (decode528 a.mode _ h528.board)
    (destSpan he space (off:=70) (n:=1) (by decide) (by decide)).fit  (by rw [z524.other 16 (by decide),r520 16,z516.other 16 (by decide),r512 16,z508.other 16 (by decide),r504 16,z500.other 16 (by decide),r496 16,z492.other 16 (by decide),r488 16,z484.other 16 (by decide),r480 16,z476.other 16 (by decide),g16];exact (BitVec.ofNat_add (dest a pos) 70).symm)
    (destSpan he space (off:=70) (n:=1) (by decide) (by decide)).wr (x:=readLE m (source a idx+74) 1) x524 (oneLt _ _)
  have k532 : Held e s532 := fun d hd ne => (r528 _).trans (k528 d hd ne)
  have b532 := snoc b528 (destSpan he space (off:=64) (n:=7) (by decide) (by decide)).fit wr528
  have rd532 := rd528.step (destSpan he space (off:=70) (n:=1) (by decide) (by decide)) wr528
  obtain ⟨u536,s536,h536,p532,z532⟩ := load1 h532 (by decide) (by decide)
    5 (by decide) 13 75 (by generalize a.mode = pr; cases pr <;> decide) (decode532 a.mode _ h532.board) (source a idx+75) (itemSpan he hi (off:=75) (n:=1) (by decide)).fit
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((itemSpan he hi (off:=75) (n:=1) (by decide)).rd q hq))
    (by rw [r528 13,z524.other 13 (by decide),r520 13,z516.other 13 (by decide),r512 13,z508.other 13 (by decide),r504 13,z500.other 13 (by decide),r496 13,z492.other 13 (by decide),r488 13,z484.other 13 (by decide),r480 13,z476.other 13 (by decide),g13];exact (BitVec.ofNat_add (source a idx) 75).symm)
  have x532 : s536.reg 5 = addr (readLE m (source a idx+75) 1) :=
    z532.value.trans (congrArg addr (show readLE s532.mem (source a idx+75) 1 = readLE m (source a idx+75) 1 from rd532.read he (itemSpan he hi (off:=75) (n:=1) (by decide))))
  have m532 := z532.mem
  have k536 := k532.put z532 (by unfold Guard;decide)
  have b536 := b532
  rw [← show s536.mem = s532.mem by rw [m532]] at b536
  have rd536 := rd532
  rw [← show s536.mem = s532.mem by rw [m532]] at rd536
  obtain ⟨u540,s540,h540,p536,r536,wr536⟩ := publishByte ha h536 (by decide) (by decide)
    5 16 71 (by generalize a.mode = pr; cases pr <;> decide) (decode536 a.mode _ h536.board)
    (destSpan he space (off:=71) (n:=1) (by decide) (by decide)).fit  (by rw [z532.other 16 (by decide),r528 16,z524.other 16 (by decide),r520 16,z516.other 16 (by decide),r512 16,z508.other 16 (by decide),r504 16,z500.other 16 (by decide),r496 16,z492.other 16 (by decide),r488 16,z484.other 16 (by decide),r480 16,z476.other 16 (by decide),g16];exact (BitVec.ofNat_add (dest a pos) 71).symm)
    (destSpan he space (off:=71) (n:=1) (by decide) (by decide)).wr (x:=readLE m (source a idx+75) 1) x532 (oneLt _ _)
  have k540 : Held e s540 := fun d hd ne => (r536 _).trans (k536 d hd ne)
  have b540 := snoc b536 (destSpan he space (off:=64) (n:=8) (by decide) (by decide)).fit wr536
  have rd540 := rd536.step (destSpan he space (off:=71) (n:=1) (by decide) (by decide)) wr536
  exact ⟨_,
    _,
    h540,
    (((((((((((((((p476.join p480).join p484).join p488).join p492).join p496).join p500).join p504).join p508).join p512).join p516).join p520).join p524).join p528).join p532).join p536),
    b540,
    k540,
    (by rw [r536 10, z532.other 10 (by decide), r528 10, z524.other 10 (by decide), r520 10, z516.other 10 (by decide), r512 10, z508.other 10 (by decide), r504 10, z500.other 10 (by decide), r496 10, z492.other 10 (by decide), r488 10, z484.other 10 (by decide), r480 10, z476.other 10 (by decide), g10]),
    (by rw [r536 12, z532.other 12 (by decide), r528 12, z524.other 12 (by decide), r520 12, z516.other 12 (by decide), r512 12, z508.other 12 (by decide), r504 12, z500.other 12 (by decide), r496 12, z492.other 12 (by decide), r488 12, z484.other 12 (by decide), r480 12, z476.other 12 (by decide), g12]),
    (by rw [r536 14, z532.other 14 (by decide), r528 14, z524.other 14 (by decide), r520 14, z516.other 14 (by decide), r512 14, z508.other 14 (by decide), r504 14, z500.other 14 (by decide), r496 14, z492.other 14 (by decide), r488 14, z484.other 14 (by decide), r480 14, z476.other 14 (by decide), g14]),
    (by rw [r536 28, z532.other 28 (by decide), r528 28, z524.other 28 (by decide), r520 28, z516.other 28 (by decide), r512 28, z508.other 28 (by decide), r504 28, z500.other 28 (by decide), r496 28, z492.other 28 (by decide), r488 28, z484.other 28 (by decide), r480 28, z476.other 28 (by decide), g28]),
    (by rw [r536 31, z532.other 31 (by decide), r528 31, z524.other 31 (by decide), r520 31, z516.other 31 (by decide), r512 31, z508.other 31 (by decide), r504 31, z500.other 31 (by decide), r496 31, z492.other 31 (by decide), r488 31, z484.other 31 (by decide), r480 31, z476.other 31 (by decide), g31]),
    (by rw [r536 6, z532.other 6 (by decide), r528 6, z524.other 6 (by decide), r520 6, z516.other 6 (by decide), r512 6, z508.other 6 (by decide), r504 6, z500.other 6 (by decide), r496 6, z492.other 6 (by decide), r488 6, z484.other 6 (by decide), r480 6, z476.other 6 (by decide), g6]),
    (by rw [r536 7, z532.other 7 (by decide), r528 7, z524.other 7 (by decide), r520 7, z516.other 7 (by decide), r512 7, z508.other 7 (by decide), r504 7, z500.other 7 (by decide), r496 7, z492.other 7 (by decide), r488 7, z484.other 7 (by decide), r480 7, z476.other 7 (by decide), g7]),
    (by rw [r536 29, z532.other 29 (by decide), r528 29, z524.other 29 (by decide), r520 29, z516.other 29 (by decide), r512 29, z508.other 29 (by decide), r504 29, z500.other 29 (by decide), r496 29, z492.other 29 (by decide), r488 29, z484.other 29 (by decide), r480 29, z476.other 29 (by decide), g29]),
    (by rw [r536 30, z532.other 30 (by decide), r528 30, z524.other 30 (by decide), r520 30, z516.other 30 (by decide), r512 30, z508.other 30 (by decide), r504 30, z500.other 30 (by decide), r496 30, z492.other 30 (by decide), r488 30, z484.other 30 (by decide), r480 30, z476.other 30 (by decide), g30]),
    (by rw [r536 15, z532.other 15 (by decide), r528 15, z524.other 15 (by decide), r520 15, z516.other 15 (by decide), r512 15, z508.other 15 (by decide), r504 15, z500.other 15 (by decide), r496 15, z492.other 15 (by decide), r488 15, z484.other 15 (by decide), r480 15, z476.other 15 (by decide), g15]),
    (by rw [r536 13, z532.other 13 (by decide), r528 13, z524.other 13 (by decide), r520 13, z516.other 13 (by decide), r512 13, z508.other 13 (by decide), r504 13, z500.other 13 (by decide), r496 13, z492.other 13 (by decide), r488 13, z484.other 13 (by decide), r480 13, z476.other 13 (by decide), g13]),
    (by rw [r536 16, z532.other 16 (by decide), r528 16, z524.other 16 (by decide), r520 16, z516.other 16 (by decide), r512 16, z508.other 16 (by decide), r504 16, z500.other 16 (by decide), r496 16, z492.other 16 (by decide), r488 16, z484.other 16 (by decide), r480 16, z476.other 16 (by decide), g16])⟩

end Lantern.Proofs.RISCV64.GetValidatorsSweepWithdrawals
