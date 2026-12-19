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

def address2Log (e : Env) (a : Args) (idx : Nat) (pos : Nat) : List Event := [
    rwEvent e 524 false (source a idx+76) 1,
    rwEvent e 528 true (dest a pos+72) 1,
    rwEvent e 532 false (source a idx+77) 1,
    rwEvent e 536 true (dest a pos+73) 1,
    rwEvent e 540 false (source a idx+78) 1,
    rwEvent e 544 true (dest a pos+74) 1,
    rwEvent e 548 false (source a idx+79) 1,
    rwEvent e 552 true (dest a pos+75) 1]


theorem runAddress2 (ha : admitted e m a) (he : Entry m a)
    {pos : Nat} (space : pos < limit a)
    (hi : idx < a.validators) (read : Lantern.Proofs.GetPendingPartialWithdrawals.Frame m a s.mem)
    (h : Ready e a.mode 524 u s)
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
    (g13 : s.reg 13 = addr (source a idx))
    (g16 : s.reg 16 = addr (dest a pos)) :
    ∃ v t, Ready e a.mode 556 v t ∧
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
      t.reg 29 = addr (a.queued) ∧
      t.reg 30 = addr (epoch a) ∧
      t.reg 15 = addr (pending a k) := by
  let s524 := s
  have h524 : Ready e a.mode 524 u s524 := h
  have k524 : Held e s524 := keep
  have b524 : s524.mem = s.mem := rfl
  obtain ⟨u528,s528,h528,p524,z524⟩ := load1 h524 (by decide) (by decide)
    5 (by decide) 13 76 (by generalize a.mode = pr; cases pr <;> decide) (decode524 a.mode _ h524.board) (source a idx+76) (itemSpan he hi (off:=76) (n:=1) (by decide)).fit
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((itemSpan he hi (off:=76) (n:=1) (by decide)).rd q hq))
    (by rw [g13];exact (BitVec.ofNat_add (source a idx) 76).symm)
  have x524 : s528.reg 5 = addr (readLE m (source a idx+76) 1) :=
    z524.value.trans (congrArg addr (show readLE s524.mem (source a idx+76) 1 = readLE m (source a idx+76) 1 from by rw [b524];exact read.read he (itemSpan he hi (off:=76) (n:=1) (by decide))))
  have m524 := z524.mem
  have k528 := k524.put z524 (by unfold Guard;decide)
  have b528 : s528.mem = s.mem := by rw [m524]
  obtain ⟨u532,s532,h532,p528,r528,wr528⟩ := publishByte ha h528 (by decide) (by decide)
    5 16 72 (by generalize a.mode = pr; cases pr <;> decide) (decode528 a.mode _ h528.board)
    (destSpan he space (off:=72) (n:=1) (by decide) (by decide)).fit  (by rw [z524.other 16 (by decide),g16];exact (BitVec.ofNat_add (dest a pos) 72).symm)
    (destSpan he space (off:=72) (n:=1) (by decide) (by decide)).wr (x:=readLE m (source a idx+76) 1) x524 (oneLt _ _)
  have k532 : Held e s532 := fun d hd ne => (r528 _).trans (k528 d hd ne)
  rw [b528] at wr528
  have b532 := wr528
  have rd532 := read.step (destSpan he space (off:=72) (n:=1) (by decide) (by decide)) wr528
  obtain ⟨u536,s536,h536,p532,z532⟩ := load1 h532 (by decide) (by decide)
    5 (by decide) 13 77 (by generalize a.mode = pr; cases pr <;> decide) (decode532 a.mode _ h532.board) (source a idx+77) (itemSpan he hi (off:=77) (n:=1) (by decide)).fit
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((itemSpan he hi (off:=77) (n:=1) (by decide)).rd q hq))
    (by rw [r528 13,z524.other 13 (by decide),g13];exact (BitVec.ofNat_add (source a idx) 77).symm)
  have x532 : s536.reg 5 = addr (readLE m (source a idx+77) 1) :=
    z532.value.trans (congrArg addr (show readLE s532.mem (source a idx+77) 1 = readLE m (source a idx+77) 1 from rd532.read he (itemSpan he hi (off:=77) (n:=1) (by decide))))
  have m532 := z532.mem
  have k536 := k532.put z532 (by unfold Guard;decide)
  have b536 := b532
  rw [← show s536.mem = s532.mem by rw [m532]] at b536
  have rd536 := rd532
  rw [← show s536.mem = s532.mem by rw [m532]] at rd536
  obtain ⟨u540,s540,h540,p536,r536,wr536⟩ := publishByte ha h536 (by decide) (by decide)
    5 16 73 (by generalize a.mode = pr; cases pr <;> decide) (decode536 a.mode _ h536.board)
    (destSpan he space (off:=73) (n:=1) (by decide) (by decide)).fit  (by rw [z532.other 16 (by decide),r528 16,z524.other 16 (by decide),g16];exact (BitVec.ofNat_add (dest a pos) 73).symm)
    (destSpan he space (off:=73) (n:=1) (by decide) (by decide)).wr (x:=readLE m (source a idx+77) 1) x532 (oneLt _ _)
  have k540 : Held e s540 := fun d hd ne => (r536 _).trans (k536 d hd ne)
  have b540 := snoc b536 (destSpan he space (off:=72) (n:=2) (by decide) (by decide)).fit wr536
  have rd540 := rd536.step (destSpan he space (off:=73) (n:=1) (by decide) (by decide)) wr536
  obtain ⟨u544,s544,h544,p540,z540⟩ := load1 h540 (by decide) (by decide)
    5 (by decide) 13 78 (by generalize a.mode = pr; cases pr <;> decide) (decode540 a.mode _ h540.board) (source a idx+78) (itemSpan he hi (off:=78) (n:=1) (by decide)).fit
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((itemSpan he hi (off:=78) (n:=1) (by decide)).rd q hq))
    (by rw [r536 13,z532.other 13 (by decide),r528 13,z524.other 13 (by decide),g13];exact (BitVec.ofNat_add (source a idx) 78).symm)
  have x540 : s544.reg 5 = addr (readLE m (source a idx+78) 1) :=
    z540.value.trans (congrArg addr (show readLE s540.mem (source a idx+78) 1 = readLE m (source a idx+78) 1 from rd540.read he (itemSpan he hi (off:=78) (n:=1) (by decide))))
  have m540 := z540.mem
  have k544 := k540.put z540 (by unfold Guard;decide)
  have b544 := b540
  rw [← show s544.mem = s540.mem by rw [m540]] at b544
  have rd544 := rd540
  rw [← show s544.mem = s540.mem by rw [m540]] at rd544
  obtain ⟨u548,s548,h548,p544,r544,wr544⟩ := publishByte ha h544 (by decide) (by decide)
    5 16 74 (by generalize a.mode = pr; cases pr <;> decide) (decode544 a.mode _ h544.board)
    (destSpan he space (off:=74) (n:=1) (by decide) (by decide)).fit  (by rw [z540.other 16 (by decide),r536 16,z532.other 16 (by decide),r528 16,z524.other 16 (by decide),g16];exact (BitVec.ofNat_add (dest a pos) 74).symm)
    (destSpan he space (off:=74) (n:=1) (by decide) (by decide)).wr (x:=readLE m (source a idx+78) 1) x540 (oneLt _ _)
  have k548 : Held e s548 := fun d hd ne => (r544 _).trans (k544 d hd ne)
  have b548 := snoc b544 (destSpan he space (off:=72) (n:=3) (by decide) (by decide)).fit wr544
  have rd548 := rd544.step (destSpan he space (off:=74) (n:=1) (by decide) (by decide)) wr544
  obtain ⟨u552,s552,h552,p548,z548⟩ := load1 h548 (by decide) (by decide)
    5 (by decide) 13 79 (by generalize a.mode = pr; cases pr <;> decide) (decode548 a.mode _ h548.board) (source a idx+79) (itemSpan he hi (off:=79) (n:=1) (by decide)).fit
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((itemSpan he hi (off:=79) (n:=1) (by decide)).rd q hq))
    (by rw [r544 13,z540.other 13 (by decide),r536 13,z532.other 13 (by decide),r528 13,z524.other 13 (by decide),g13];exact (BitVec.ofNat_add (source a idx) 79).symm)
  have x548 : s552.reg 5 = addr (readLE m (source a idx+79) 1) :=
    z548.value.trans (congrArg addr (show readLE s548.mem (source a idx+79) 1 = readLE m (source a idx+79) 1 from rd548.read he (itemSpan he hi (off:=79) (n:=1) (by decide))))
  have m548 := z548.mem
  have k552 := k548.put z548 (by unfold Guard;decide)
  have b552 := b548
  rw [← show s552.mem = s548.mem by rw [m548]] at b552
  have rd552 := rd548
  rw [← show s552.mem = s548.mem by rw [m548]] at rd552
  obtain ⟨u556,s556,h556,p552,r552,wr552⟩ := publishByte ha h552 (by decide) (by decide)
    5 16 75 (by generalize a.mode = pr; cases pr <;> decide) (decode552 a.mode _ h552.board)
    (destSpan he space (off:=75) (n:=1) (by decide) (by decide)).fit  (by rw [z548.other 16 (by decide),r544 16,z540.other 16 (by decide),r536 16,z532.other 16 (by decide),r528 16,z524.other 16 (by decide),g16];exact (BitVec.ofNat_add (dest a pos) 75).symm)
    (destSpan he space (off:=75) (n:=1) (by decide) (by decide)).wr (x:=readLE m (source a idx+79) 1) x548 (oneLt _ _)
  have k556 : Held e s556 := fun d hd ne => (r552 _).trans (k552 d hd ne)
  have b556 := snoc b552 (destSpan he space (off:=72) (n:=4) (by decide) (by decide)).fit wr552
  have rd556 := rd552.step (destSpan he space (off:=75) (n:=1) (by decide) (by decide)) wr552
  exact ⟨_,
    _,
    h556,
    (((((((p524.join p528).join p532).join p536).join p540).join p544).join p548).join p552),
    b556,
    k556,
    (by rw [r552 10, z548.other 10 (by decide), r544 10, z540.other 10 (by decide), r536 10, z532.other 10 (by decide), r528 10, z524.other 10 (by decide), g10]),
    (by rw [r552 12, z548.other 12 (by decide), r544 12, z540.other 12 (by decide), r536 12, z532.other 12 (by decide), r528 12, z524.other 12 (by decide), g12]),
    (by rw [r552 14, z548.other 14 (by decide), r544 14, z540.other 14 (by decide), r536 14, z532.other 14 (by decide), r528 14, z524.other 14 (by decide), g14]),
    (by rw [r552 28, z548.other 28 (by decide), r544 28, z540.other 28 (by decide), r536 28, z532.other 28 (by decide), r528 28, z524.other 28 (by decide), g28]),
    (by rw [r552 31, z548.other 31 (by decide), r544 31, z540.other 31 (by decide), r536 31, z532.other 31 (by decide), r528 31, z524.other 31 (by decide), g31]),
    (by rw [r552 6, z548.other 6 (by decide), r544 6, z540.other 6 (by decide), r536 6, z532.other 6 (by decide), r528 6, z524.other 6 (by decide), g6]),
    (by rw [r552 7, z548.other 7 (by decide), r544 7, z540.other 7 (by decide), r536 7, z532.other 7 (by decide), r528 7, z524.other 7 (by decide), g7]),
    (by rw [r552 29, z548.other 29 (by decide), r544 29, z540.other 29 (by decide), r536 29, z532.other 29 (by decide), r528 29, z524.other 29 (by decide), g29]),
    (by rw [r552 30, z548.other 30 (by decide), r544 30, z540.other 30 (by decide), r536 30, z532.other 30 (by decide), r528 30, z524.other 30 (by decide), g30]),
    (by rw [r552 15, z548.other 15 (by decide), r544 15, z540.other 15 (by decide), r536 15, z532.other 15 (by decide), r528 15, z524.other 15 (by decide), g15])⟩

end Lantern.Proofs.RISCV64.GetPendingPartialWithdrawals
