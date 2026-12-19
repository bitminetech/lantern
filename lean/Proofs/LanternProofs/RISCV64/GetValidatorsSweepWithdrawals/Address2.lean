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

def address2Log (e : Env) (a : Args) (idx : Nat) (pos : Nat) : List Event := [
    rwEvent e 540 false (source a idx+76) 1,
    rwEvent e 544 true (dest a pos+72) 1,
    rwEvent e 548 false (source a idx+77) 1,
    rwEvent e 552 true (dest a pos+73) 1,
    rwEvent e 556 false (source a idx+78) 1,
    rwEvent e 560 true (dest a pos+74) 1,
    rwEvent e 564 false (source a idx+79) 1,
    rwEvent e 568 true (dest a pos+75) 1]


theorem runAddress2 (ha : admitted e m a) (he : Entry m a)
    {pos : Nat} (space : pos < limit a)
    (hi : idx < a.validators) (read : Lantern.Proofs.GetValidatorsSweepWithdrawals.Frame m a s.mem)
    (h : Ready e a.mode 540 u s)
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
    ∃ v t, Ready e a.mode 572 v t ∧
      Segment e u s v t (address2Log e a idx pos) ∧
      Lantern.Reference.ForkDataRoot.Wrote s.mem t.mem (dest a pos+72) 4 (readLE m (source a idx+76) 4) ∧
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
      t.reg 15 = addr (idx) := by
  let s540 := s
  have h540 : Ready e a.mode 540 u s540 := h
  have k540 : Held e s540 := keep
  have b540 : s540.mem = s.mem := rfl
  obtain ⟨u544,s544,h544,p540,z540⟩ := load1 h540 (by decide) (by decide)
    5 (by decide) 13 76 (by generalize a.mode = pr; cases pr <;> decide) (decode540 a.mode _ h540.board) (source a idx+76) (itemSpan he hi (off:=76) (n:=1) (by decide)).fit
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((itemSpan he hi (off:=76) (n:=1) (by decide)).rd q hq))
    (by rw [g13];exact (BitVec.ofNat_add (source a idx) 76).symm)
  have x540 : s544.reg 5 = addr (readLE m (source a idx+76) 1) :=
    z540.value.trans (congrArg addr (show readLE s540.mem (source a idx+76) 1 = readLE m (source a idx+76) 1 from by rw [b540];exact read.read he (itemSpan he hi (off:=76) (n:=1) (by decide))))
  have m540 := z540.mem
  have k544 := k540.put z540 (by unfold Guard;decide)
  have b544 : s544.mem = s.mem := by rw [m540]
  obtain ⟨u548,s548,h548,p544,r544,wr544⟩ := publishByte ha h544 (by decide) (by decide)
    5 16 72 (by generalize a.mode = pr; cases pr <;> decide) (decode544 a.mode _ h544.board)
    (destSpan he space (off:=72) (n:=1) (by decide) (by decide)).fit  (by rw [z540.other 16 (by decide),g16];exact (BitVec.ofNat_add (dest a pos) 72).symm)
    (destSpan he space (off:=72) (n:=1) (by decide) (by decide)).wr (x:=readLE m (source a idx+76) 1) x540 (oneLt _ _)
  have k548 : Held e s548 := fun d hd ne => (r544 _).trans (k544 d hd ne)
  rw [b544] at wr544
  have b548 := wr544
  have rd548 := read.step (destSpan he space (off:=72) (n:=1) (by decide) (by decide)) wr544
  obtain ⟨u552,s552,h552,p548,z548⟩ := load1 h548 (by decide) (by decide)
    5 (by decide) 13 77 (by generalize a.mode = pr; cases pr <;> decide) (decode548 a.mode _ h548.board) (source a idx+77) (itemSpan he hi (off:=77) (n:=1) (by decide)).fit
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((itemSpan he hi (off:=77) (n:=1) (by decide)).rd q hq))
    (by rw [r544 13,z540.other 13 (by decide),g13];exact (BitVec.ofNat_add (source a idx) 77).symm)
  have x548 : s552.reg 5 = addr (readLE m (source a idx+77) 1) :=
    z548.value.trans (congrArg addr (show readLE s548.mem (source a idx+77) 1 = readLE m (source a idx+77) 1 from rd548.read he (itemSpan he hi (off:=77) (n:=1) (by decide))))
  have m548 := z548.mem
  have k552 := k548.put z548 (by unfold Guard;decide)
  have b552 := b548
  rw [← show s552.mem = s548.mem by rw [m548]] at b552
  have rd552 := rd548
  rw [← show s552.mem = s548.mem by rw [m548]] at rd552
  obtain ⟨u556,s556,h556,p552,r552,wr552⟩ := publishByte ha h552 (by decide) (by decide)
    5 16 73 (by generalize a.mode = pr; cases pr <;> decide) (decode552 a.mode _ h552.board)
    (destSpan he space (off:=73) (n:=1) (by decide) (by decide)).fit  (by rw [z548.other 16 (by decide),r544 16,z540.other 16 (by decide),g16];exact (BitVec.ofNat_add (dest a pos) 73).symm)
    (destSpan he space (off:=73) (n:=1) (by decide) (by decide)).wr (x:=readLE m (source a idx+77) 1) x548 (oneLt _ _)
  have k556 : Held e s556 := fun d hd ne => (r552 _).trans (k552 d hd ne)
  have b556 := snoc b552 (destSpan he space (off:=72) (n:=2) (by decide) (by decide)).fit wr552
  have rd556 := rd552.step (destSpan he space (off:=73) (n:=1) (by decide) (by decide)) wr552
  obtain ⟨u560,s560,h560,p556,z556⟩ := load1 h556 (by decide) (by decide)
    5 (by decide) 13 78 (by generalize a.mode = pr; cases pr <;> decide) (decode556 a.mode _ h556.board) (source a idx+78) (itemSpan he hi (off:=78) (n:=1) (by decide)).fit
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((itemSpan he hi (off:=78) (n:=1) (by decide)).rd q hq))
    (by rw [r552 13,z548.other 13 (by decide),r544 13,z540.other 13 (by decide),g13];exact (BitVec.ofNat_add (source a idx) 78).symm)
  have x556 : s560.reg 5 = addr (readLE m (source a idx+78) 1) :=
    z556.value.trans (congrArg addr (show readLE s556.mem (source a idx+78) 1 = readLE m (source a idx+78) 1 from rd556.read he (itemSpan he hi (off:=78) (n:=1) (by decide))))
  have m556 := z556.mem
  have k560 := k556.put z556 (by unfold Guard;decide)
  have b560 := b556
  rw [← show s560.mem = s556.mem by rw [m556]] at b560
  have rd560 := rd556
  rw [← show s560.mem = s556.mem by rw [m556]] at rd560
  obtain ⟨u564,s564,h564,p560,r560,wr560⟩ := publishByte ha h560 (by decide) (by decide)
    5 16 74 (by generalize a.mode = pr; cases pr <;> decide) (decode560 a.mode _ h560.board)
    (destSpan he space (off:=74) (n:=1) (by decide) (by decide)).fit  (by rw [z556.other 16 (by decide),r552 16,z548.other 16 (by decide),r544 16,z540.other 16 (by decide),g16];exact (BitVec.ofNat_add (dest a pos) 74).symm)
    (destSpan he space (off:=74) (n:=1) (by decide) (by decide)).wr (x:=readLE m (source a idx+78) 1) x556 (oneLt _ _)
  have k564 : Held e s564 := fun d hd ne => (r560 _).trans (k560 d hd ne)
  have b564 := snoc b560 (destSpan he space (off:=72) (n:=3) (by decide) (by decide)).fit wr560
  have rd564 := rd560.step (destSpan he space (off:=74) (n:=1) (by decide) (by decide)) wr560
  obtain ⟨u568,s568,h568,p564,z564⟩ := load1 h564 (by decide) (by decide)
    5 (by decide) 13 79 (by generalize a.mode = pr; cases pr <;> decide) (decode564 a.mode _ h564.board) (source a idx+79) (itemSpan he hi (off:=79) (n:=1) (by decide)).fit
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((itemSpan he hi (off:=79) (n:=1) (by decide)).rd q hq))
    (by rw [r560 13,z556.other 13 (by decide),r552 13,z548.other 13 (by decide),r544 13,z540.other 13 (by decide),g13];exact (BitVec.ofNat_add (source a idx) 79).symm)
  have x564 : s568.reg 5 = addr (readLE m (source a idx+79) 1) :=
    z564.value.trans (congrArg addr (show readLE s564.mem (source a idx+79) 1 = readLE m (source a idx+79) 1 from rd564.read he (itemSpan he hi (off:=79) (n:=1) (by decide))))
  have m564 := z564.mem
  have k568 := k564.put z564 (by unfold Guard;decide)
  have b568 := b564
  rw [← show s568.mem = s564.mem by rw [m564]] at b568
  have rd568 := rd564
  rw [← show s568.mem = s564.mem by rw [m564]] at rd568
  obtain ⟨u572,s572,h572,p568,r568,wr568⟩ := publishByte ha h568 (by decide) (by decide)
    5 16 75 (by generalize a.mode = pr; cases pr <;> decide) (decode568 a.mode _ h568.board)
    (destSpan he space (off:=75) (n:=1) (by decide) (by decide)).fit  (by rw [z564.other 16 (by decide),r560 16,z556.other 16 (by decide),r552 16,z548.other 16 (by decide),r544 16,z540.other 16 (by decide),g16];exact (BitVec.ofNat_add (dest a pos) 75).symm)
    (destSpan he space (off:=75) (n:=1) (by decide) (by decide)).wr (x:=readLE m (source a idx+79) 1) x564 (oneLt _ _)
  have k572 : Held e s572 := fun d hd ne => (r568 _).trans (k568 d hd ne)
  have b572 := snoc b568 (destSpan he space (off:=72) (n:=4) (by decide) (by decide)).fit wr568
  have rd572 := rd568.step (destSpan he space (off:=75) (n:=1) (by decide) (by decide)) wr568
  exact ⟨_,
    _,
    h572,
    (((((((p540.join p544).join p548).join p552).join p556).join p560).join p564).join p568),
    b572,
    k572,
    (by rw [r568 10, z564.other 10 (by decide), r560 10, z556.other 10 (by decide), r552 10, z548.other 10 (by decide), r544 10, z540.other 10 (by decide), g10]),
    (by rw [r568 12, z564.other 12 (by decide), r560 12, z556.other 12 (by decide), r552 12, z548.other 12 (by decide), r544 12, z540.other 12 (by decide), g12]),
    (by rw [r568 14, z564.other 14 (by decide), r560 14, z556.other 14 (by decide), r552 14, z548.other 14 (by decide), r544 14, z540.other 14 (by decide), g14]),
    (by rw [r568 28, z564.other 28 (by decide), r560 28, z556.other 28 (by decide), r552 28, z548.other 28 (by decide), r544 28, z540.other 28 (by decide), g28]),
    (by rw [r568 31, z564.other 31 (by decide), r560 31, z556.other 31 (by decide), r552 31, z548.other 31 (by decide), r544 31, z540.other 31 (by decide), g31]),
    (by rw [r568 6, z564.other 6 (by decide), r560 6, z556.other 6 (by decide), r552 6, z548.other 6 (by decide), r544 6, z540.other 6 (by decide), g6]),
    (by rw [r568 7, z564.other 7 (by decide), r560 7, z556.other 7 (by decide), r552 7, z548.other 7 (by decide), r544 7, z540.other 7 (by decide), g7]),
    (by rw [r568 29, z564.other 29 (by decide), r560 29, z556.other 29 (by decide), r552 29, z548.other 29 (by decide), r544 29, z540.other 29 (by decide), g29]),
    (by rw [r568 30, z564.other 30 (by decide), r560 30, z556.other 30 (by decide), r552 30, z548.other 30 (by decide), r544 30, z540.other 30 (by decide), g30]),
    (by rw [r568 15, z564.other 15 (by decide), r560 15, z556.other 15 (by decide), r552 15, z548.other 15 (by decide), r544 15, z540.other 15 (by decide), g15])⟩

end Lantern.Proofs.RISCV64.GetValidatorsSweepWithdrawals
