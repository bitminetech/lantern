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

def address2Log (e : Env) (a : Args) (idx : Nat) (pos : Nat) : List Event := [
    rwEvent e 452 false (source a idx+65) 1,
    rwEvent e 456 true (dest a pos+72) 1,
    rwEvent e 460 false (source a idx+66) 1,
    rwEvent e 464 true (dest a pos+73) 1,
    rwEvent e 468 false (source a idx+67) 1,
    rwEvent e 472 true (dest a pos+74) 1,
    rwEvent e 476 false (source a idx+68) 1,
    rwEvent e 480 true (dest a pos+75) 1]


theorem runAddress2 (ha : admitted e m a) (he : Entry m a)
    {pos : Nat} (space : pos < limit a)
    (hi : idx < a.builders) (read : Lantern.Proofs.GetBuildersSweepWithdrawals.Frame m a s.mem)
    (h : Ready e a.preset 452 u s)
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
    (g13 : s.reg 13 = addr (source a idx))
    (g16 : s.reg 16 = addr (dest a pos)) :
    ∃ v t, Ready e a.preset 484 v t ∧
      Segment e u s v t (address2Log e a idx pos) ∧
      Lantern.Reference.ForkDataRoot.Wrote s.mem t.mem (dest a pos+72) 4 (readLE m (source a idx+65) 4) ∧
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
      t.reg 15 = addr (idx) := by
  let s452 := s
  have h452 : Ready e a.preset 452 u s452 := h
  have k452 : Held e s452 := keep
  have b452 : s452.mem = s.mem := rfl
  obtain ⟨u456,s456,h456,p452,z452⟩ := load1 h452 (by decide) (by decide)
    5 (by decide) 13 65 (by generalize a.preset = pr; cases pr <;> decide) (decode452 a.preset _ h452.board) (source a idx+65) (itemSpan he hi (off:=65) (n:=1) (by decide)).fit
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((itemSpan he hi (off:=65) (n:=1) (by decide)).rd q hq))
    (by rw [g13];exact (BitVec.ofNat_add (source a idx) 65).symm)
  have x452 : s456.reg 5 = addr (readLE m (source a idx+65) 1) :=
    z452.value.trans (congrArg addr (show readLE s452.mem (source a idx+65) 1 = readLE m (source a idx+65) 1 from by rw [b452];exact read.read he (itemSpan he hi (off:=65) (n:=1) (by decide))))
  have m452 := z452.mem
  have k456 := k452.put z452 (by unfold Guard;decide)
  have b456 : s456.mem = s.mem := by rw [m452]
  obtain ⟨u460,s460,h460,p456,r456,wr456⟩ := publishByte ha h456 (by decide) (by decide)
    5 16 72 (by generalize a.preset = pr; cases pr <;> decide) (decode456 a.preset _ h456.board)
    (destSpan he space (off:=72) (n:=1) (by decide) (by decide)).fit  (by rw [z452.other 16 (by decide),g16];exact (BitVec.ofNat_add (dest a pos) 72).symm)
    (destSpan he space (off:=72) (n:=1) (by decide) (by decide)).wr (x:=readLE m (source a idx+65) 1) x452 (oneLt _ _)
  have k460 : Held e s460 := fun d hd ne => (r456 _).trans (k456 d hd ne)
  rw [b456] at wr456
  have b460 := wr456
  have rd460 := read.step (destSpan he space (off:=72) (n:=1) (by decide) (by decide)) wr456
  obtain ⟨u464,s464,h464,p460,z460⟩ := load1 h460 (by decide) (by decide)
    5 (by decide) 13 66 (by generalize a.preset = pr; cases pr <;> decide) (decode460 a.preset _ h460.board) (source a idx+66) (itemSpan he hi (off:=66) (n:=1) (by decide)).fit
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((itemSpan he hi (off:=66) (n:=1) (by decide)).rd q hq))
    (by rw [r456 13,z452.other 13 (by decide),g13];exact (BitVec.ofNat_add (source a idx) 66).symm)
  have x460 : s464.reg 5 = addr (readLE m (source a idx+66) 1) :=
    z460.value.trans (congrArg addr (show readLE s460.mem (source a idx+66) 1 = readLE m (source a idx+66) 1 from rd460.read he (itemSpan he hi (off:=66) (n:=1) (by decide))))
  have m460 := z460.mem
  have k464 := k460.put z460 (by unfold Guard;decide)
  have b464 := b460
  rw [← show s464.mem = s460.mem by rw [m460]] at b464
  have rd464 := rd460
  rw [← show s464.mem = s460.mem by rw [m460]] at rd464
  obtain ⟨u468,s468,h468,p464,r464,wr464⟩ := publishByte ha h464 (by decide) (by decide)
    5 16 73 (by generalize a.preset = pr; cases pr <;> decide) (decode464 a.preset _ h464.board)
    (destSpan he space (off:=73) (n:=1) (by decide) (by decide)).fit  (by rw [z460.other 16 (by decide),r456 16,z452.other 16 (by decide),g16];exact (BitVec.ofNat_add (dest a pos) 73).symm)
    (destSpan he space (off:=73) (n:=1) (by decide) (by decide)).wr (x:=readLE m (source a idx+66) 1) x460 (oneLt _ _)
  have k468 : Held e s468 := fun d hd ne => (r464 _).trans (k464 d hd ne)
  have b468 := snoc b464 (destSpan he space (off:=72) (n:=2) (by decide) (by decide)).fit wr464
  have rd468 := rd464.step (destSpan he space (off:=73) (n:=1) (by decide) (by decide)) wr464
  obtain ⟨u472,s472,h472,p468,z468⟩ := load1 h468 (by decide) (by decide)
    5 (by decide) 13 67 (by generalize a.preset = pr; cases pr <;> decide) (decode468 a.preset _ h468.board) (source a idx+67) (itemSpan he hi (off:=67) (n:=1) (by decide)).fit
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((itemSpan he hi (off:=67) (n:=1) (by decide)).rd q hq))
    (by rw [r464 13,z460.other 13 (by decide),r456 13,z452.other 13 (by decide),g13];exact (BitVec.ofNat_add (source a idx) 67).symm)
  have x468 : s472.reg 5 = addr (readLE m (source a idx+67) 1) :=
    z468.value.trans (congrArg addr (show readLE s468.mem (source a idx+67) 1 = readLE m (source a idx+67) 1 from rd468.read he (itemSpan he hi (off:=67) (n:=1) (by decide))))
  have m468 := z468.mem
  have k472 := k468.put z468 (by unfold Guard;decide)
  have b472 := b468
  rw [← show s472.mem = s468.mem by rw [m468]] at b472
  have rd472 := rd468
  rw [← show s472.mem = s468.mem by rw [m468]] at rd472
  obtain ⟨u476,s476,h476,p472,r472,wr472⟩ := publishByte ha h472 (by decide) (by decide)
    5 16 74 (by generalize a.preset = pr; cases pr <;> decide) (decode472 a.preset _ h472.board)
    (destSpan he space (off:=74) (n:=1) (by decide) (by decide)).fit  (by rw [z468.other 16 (by decide),r464 16,z460.other 16 (by decide),r456 16,z452.other 16 (by decide),g16];exact (BitVec.ofNat_add (dest a pos) 74).symm)
    (destSpan he space (off:=74) (n:=1) (by decide) (by decide)).wr (x:=readLE m (source a idx+67) 1) x468 (oneLt _ _)
  have k476 : Held e s476 := fun d hd ne => (r472 _).trans (k472 d hd ne)
  have b476 := snoc b472 (destSpan he space (off:=72) (n:=3) (by decide) (by decide)).fit wr472
  have rd476 := rd472.step (destSpan he space (off:=74) (n:=1) (by decide) (by decide)) wr472
  obtain ⟨u480,s480,h480,p476,z476⟩ := load1 h476 (by decide) (by decide)
    5 (by decide) 13 68 (by generalize a.preset = pr; cases pr <;> decide) (decode476 a.preset _ h476.board) (source a idx+68) (itemSpan he hi (off:=68) (n:=1) (by decide)).fit
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((itemSpan he hi (off:=68) (n:=1) (by decide)).rd q hq))
    (by rw [r472 13,z468.other 13 (by decide),r464 13,z460.other 13 (by decide),r456 13,z452.other 13 (by decide),g13];exact (BitVec.ofNat_add (source a idx) 68).symm)
  have x476 : s480.reg 5 = addr (readLE m (source a idx+68) 1) :=
    z476.value.trans (congrArg addr (show readLE s476.mem (source a idx+68) 1 = readLE m (source a idx+68) 1 from rd476.read he (itemSpan he hi (off:=68) (n:=1) (by decide))))
  have m476 := z476.mem
  have k480 := k476.put z476 (by unfold Guard;decide)
  have b480 := b476
  rw [← show s480.mem = s476.mem by rw [m476]] at b480
  have rd480 := rd476
  rw [← show s480.mem = s476.mem by rw [m476]] at rd480
  obtain ⟨u484,s484,h484,p480,r480,wr480⟩ := publishByte ha h480 (by decide) (by decide)
    5 16 75 (by generalize a.preset = pr; cases pr <;> decide) (decode480 a.preset _ h480.board)
    (destSpan he space (off:=75) (n:=1) (by decide) (by decide)).fit  (by rw [z476.other 16 (by decide),r472 16,z468.other 16 (by decide),r464 16,z460.other 16 (by decide),r456 16,z452.other 16 (by decide),g16];exact (BitVec.ofNat_add (dest a pos) 75).symm)
    (destSpan he space (off:=75) (n:=1) (by decide) (by decide)).wr (x:=readLE m (source a idx+68) 1) x476 (oneLt _ _)
  have k484 : Held e s484 := fun d hd ne => (r480 _).trans (k480 d hd ne)
  have b484 := snoc b480 (destSpan he space (off:=72) (n:=4) (by decide) (by decide)).fit wr480
  have rd484 := rd480.step (destSpan he space (off:=75) (n:=1) (by decide) (by decide)) wr480
  exact ⟨_,
    _,
    h484,
    (((((((p452.join p456).join p460).join p464).join p468).join p472).join p476).join p480),
    b484,
    k484,
    (by rw [r480 10, z476.other 10 (by decide), r472 10, z468.other 10 (by decide), r464 10, z460.other 10 (by decide), r456 10, z452.other 10 (by decide), g10]),
    (by rw [r480 12, z476.other 12 (by decide), r472 12, z468.other 12 (by decide), r464 12, z460.other 12 (by decide), r456 12, z452.other 12 (by decide), g12]),
    (by rw [r480 14, z476.other 14 (by decide), r472 14, z468.other 14 (by decide), r464 14, z460.other 14 (by decide), r456 14, z452.other 14 (by decide), g14]),
    (by rw [r480 28, z476.other 28 (by decide), r472 28, z468.other 28 (by decide), r464 28, z460.other 28 (by decide), r456 28, z452.other 28 (by decide), g28]),
    (by rw [r480 31, z476.other 31 (by decide), r472 31, z468.other 31 (by decide), r464 31, z460.other 31 (by decide), r456 31, z452.other 31 (by decide), g31]),
    (by rw [r480 6, z476.other 6 (by decide), r472 6, z468.other 6 (by decide), r464 6, z460.other 6 (by decide), r456 6, z452.other 6 (by decide), g6]),
    (by rw [r480 7, z476.other 7 (by decide), r472 7, z468.other 7 (by decide), r464 7, z460.other 7 (by decide), r456 7, z452.other 7 (by decide), g7]),
    (by rw [r480 29, z476.other 29 (by decide), r472 29, z468.other 29 (by decide), r464 29, z460.other 29 (by decide), r456 29, z452.other 29 (by decide), g29]),
    (by rw [r480 30, z476.other 30 (by decide), r472 30, z468.other 30 (by decide), r464 30, z460.other 30 (by decide), r456 30, z452.other 30 (by decide), g30]),
    (by rw [r480 15, z476.other 15 (by decide), r472 15, z468.other 15 (by decide), r464 15, z460.other 15 (by decide), r456 15, z452.other 15 (by decide), g15])⟩

end Lantern.Proofs.RISCV64.GetBuildersSweepWithdrawals
