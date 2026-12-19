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

def address1Log (e : Env) (a : Args) (idx : Nat) (pos : Nat) : List Event := [
    rwEvent e 388 false (source a idx+57) 1,
    rwEvent e 392 true (dest a pos+64) 1,
    rwEvent e 396 false (source a idx+58) 1,
    rwEvent e 400 true (dest a pos+65) 1,
    rwEvent e 404 false (source a idx+59) 1,
    rwEvent e 408 true (dest a pos+66) 1,
    rwEvent e 412 false (source a idx+60) 1,
    rwEvent e 416 true (dest a pos+67) 1,
    rwEvent e 420 false (source a idx+61) 1,
    rwEvent e 424 true (dest a pos+68) 1,
    rwEvent e 428 false (source a idx+62) 1,
    rwEvent e 432 true (dest a pos+69) 1,
    rwEvent e 436 false (source a idx+63) 1,
    rwEvent e 440 true (dest a pos+70) 1,
    rwEvent e 444 false (source a idx+64) 1,
    rwEvent e 448 true (dest a pos+71) 1]


theorem runAddress1 (ha : admitted e m a) (he : Entry m a)
    {pos : Nat} (space : pos < limit a)
    (hi : idx < a.builders) (read : Lantern.Proofs.GetBuildersSweepWithdrawals.Frame m a s.mem)
    (h : Ready e a.preset 388 u s)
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
    ∃ v t, Ready e a.preset 452 v t ∧
      Segment e u s v t (address1Log e a idx pos) ∧
      Lantern.Reference.ForkDataRoot.Wrote s.mem t.mem (dest a pos+64) 8 (readLE m (source a idx+57) 8) ∧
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
      t.reg 13 = addr (source a idx) ∧
      t.reg 16 = addr (dest a pos) := by
  let s388 := s
  have h388 : Ready e a.preset 388 u s388 := h
  have k388 : Held e s388 := keep
  have b388 : s388.mem = s.mem := rfl
  obtain ⟨u392,s392,h392,p388,z388⟩ := load1 h388 (by decide) (by decide)
    5 (by decide) 13 57 (by generalize a.preset = pr; cases pr <;> decide) (decode388 a.preset _ h388.board) (source a idx+57) (itemSpan he hi (off:=57) (n:=1) (by decide)).fit
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((itemSpan he hi (off:=57) (n:=1) (by decide)).rd q hq))
    (by rw [g13];exact (BitVec.ofNat_add (source a idx) 57).symm)
  have x388 : s392.reg 5 = addr (readLE m (source a idx+57) 1) :=
    z388.value.trans (congrArg addr (show readLE s388.mem (source a idx+57) 1 = readLE m (source a idx+57) 1 from by rw [b388];exact read.read he (itemSpan he hi (off:=57) (n:=1) (by decide))))
  have m388 := z388.mem
  have k392 := k388.put z388 (by unfold Guard;decide)
  have b392 : s392.mem = s.mem := by rw [m388]
  obtain ⟨u396,s396,h396,p392,r392,wr392⟩ := publishByte ha h392 (by decide) (by decide)
    5 16 64 (by generalize a.preset = pr; cases pr <;> decide) (decode392 a.preset _ h392.board)
    (destSpan he space (off:=64) (n:=1) (by decide) (by decide)).fit  (by rw [z388.other 16 (by decide),g16];exact (BitVec.ofNat_add (dest a pos) 64).symm)
    (destSpan he space (off:=64) (n:=1) (by decide) (by decide)).wr (x:=readLE m (source a idx+57) 1) x388 (oneLt _ _)
  have k396 : Held e s396 := fun d hd ne => (r392 _).trans (k392 d hd ne)
  rw [b392] at wr392
  have b396 := wr392
  have rd396 := read.step (destSpan he space (off:=64) (n:=1) (by decide) (by decide)) wr392
  obtain ⟨u400,s400,h400,p396,z396⟩ := load1 h396 (by decide) (by decide)
    5 (by decide) 13 58 (by generalize a.preset = pr; cases pr <;> decide) (decode396 a.preset _ h396.board) (source a idx+58) (itemSpan he hi (off:=58) (n:=1) (by decide)).fit
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((itemSpan he hi (off:=58) (n:=1) (by decide)).rd q hq))
    (by rw [r392 13,z388.other 13 (by decide),g13];exact (BitVec.ofNat_add (source a idx) 58).symm)
  have x396 : s400.reg 5 = addr (readLE m (source a idx+58) 1) :=
    z396.value.trans (congrArg addr (show readLE s396.mem (source a idx+58) 1 = readLE m (source a idx+58) 1 from rd396.read he (itemSpan he hi (off:=58) (n:=1) (by decide))))
  have m396 := z396.mem
  have k400 := k396.put z396 (by unfold Guard;decide)
  have b400 := b396
  rw [← show s400.mem = s396.mem by rw [m396]] at b400
  have rd400 := rd396
  rw [← show s400.mem = s396.mem by rw [m396]] at rd400
  obtain ⟨u404,s404,h404,p400,r400,wr400⟩ := publishByte ha h400 (by decide) (by decide)
    5 16 65 (by generalize a.preset = pr; cases pr <;> decide) (decode400 a.preset _ h400.board)
    (destSpan he space (off:=65) (n:=1) (by decide) (by decide)).fit  (by rw [z396.other 16 (by decide),r392 16,z388.other 16 (by decide),g16];exact (BitVec.ofNat_add (dest a pos) 65).symm)
    (destSpan he space (off:=65) (n:=1) (by decide) (by decide)).wr (x:=readLE m (source a idx+58) 1) x396 (oneLt _ _)
  have k404 : Held e s404 := fun d hd ne => (r400 _).trans (k400 d hd ne)
  have b404 := snoc b400 (destSpan he space (off:=64) (n:=2) (by decide) (by decide)).fit wr400
  have rd404 := rd400.step (destSpan he space (off:=65) (n:=1) (by decide) (by decide)) wr400
  obtain ⟨u408,s408,h408,p404,z404⟩ := load1 h404 (by decide) (by decide)
    5 (by decide) 13 59 (by generalize a.preset = pr; cases pr <;> decide) (decode404 a.preset _ h404.board) (source a idx+59) (itemSpan he hi (off:=59) (n:=1) (by decide)).fit
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((itemSpan he hi (off:=59) (n:=1) (by decide)).rd q hq))
    (by rw [r400 13,z396.other 13 (by decide),r392 13,z388.other 13 (by decide),g13];exact (BitVec.ofNat_add (source a idx) 59).symm)
  have x404 : s408.reg 5 = addr (readLE m (source a idx+59) 1) :=
    z404.value.trans (congrArg addr (show readLE s404.mem (source a idx+59) 1 = readLE m (source a idx+59) 1 from rd404.read he (itemSpan he hi (off:=59) (n:=1) (by decide))))
  have m404 := z404.mem
  have k408 := k404.put z404 (by unfold Guard;decide)
  have b408 := b404
  rw [← show s408.mem = s404.mem by rw [m404]] at b408
  have rd408 := rd404
  rw [← show s408.mem = s404.mem by rw [m404]] at rd408
  obtain ⟨u412,s412,h412,p408,r408,wr408⟩ := publishByte ha h408 (by decide) (by decide)
    5 16 66 (by generalize a.preset = pr; cases pr <;> decide) (decode408 a.preset _ h408.board)
    (destSpan he space (off:=66) (n:=1) (by decide) (by decide)).fit  (by rw [z404.other 16 (by decide),r400 16,z396.other 16 (by decide),r392 16,z388.other 16 (by decide),g16];exact (BitVec.ofNat_add (dest a pos) 66).symm)
    (destSpan he space (off:=66) (n:=1) (by decide) (by decide)).wr (x:=readLE m (source a idx+59) 1) x404 (oneLt _ _)
  have k412 : Held e s412 := fun d hd ne => (r408 _).trans (k408 d hd ne)
  have b412 := snoc b408 (destSpan he space (off:=64) (n:=3) (by decide) (by decide)).fit wr408
  have rd412 := rd408.step (destSpan he space (off:=66) (n:=1) (by decide) (by decide)) wr408
  obtain ⟨u416,s416,h416,p412,z412⟩ := load1 h412 (by decide) (by decide)
    5 (by decide) 13 60 (by generalize a.preset = pr; cases pr <;> decide) (decode412 a.preset _ h412.board) (source a idx+60) (itemSpan he hi (off:=60) (n:=1) (by decide)).fit
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((itemSpan he hi (off:=60) (n:=1) (by decide)).rd q hq))
    (by rw [r408 13,z404.other 13 (by decide),r400 13,z396.other 13 (by decide),r392 13,z388.other 13 (by decide),g13];exact (BitVec.ofNat_add (source a idx) 60).symm)
  have x412 : s416.reg 5 = addr (readLE m (source a idx+60) 1) :=
    z412.value.trans (congrArg addr (show readLE s412.mem (source a idx+60) 1 = readLE m (source a idx+60) 1 from rd412.read he (itemSpan he hi (off:=60) (n:=1) (by decide))))
  have m412 := z412.mem
  have k416 := k412.put z412 (by unfold Guard;decide)
  have b416 := b412
  rw [← show s416.mem = s412.mem by rw [m412]] at b416
  have rd416 := rd412
  rw [← show s416.mem = s412.mem by rw [m412]] at rd416
  obtain ⟨u420,s420,h420,p416,r416,wr416⟩ := publishByte ha h416 (by decide) (by decide)
    5 16 67 (by generalize a.preset = pr; cases pr <;> decide) (decode416 a.preset _ h416.board)
    (destSpan he space (off:=67) (n:=1) (by decide) (by decide)).fit  (by rw [z412.other 16 (by decide),r408 16,z404.other 16 (by decide),r400 16,z396.other 16 (by decide),r392 16,z388.other 16 (by decide),g16];exact (BitVec.ofNat_add (dest a pos) 67).symm)
    (destSpan he space (off:=67) (n:=1) (by decide) (by decide)).wr (x:=readLE m (source a idx+60) 1) x412 (oneLt _ _)
  have k420 : Held e s420 := fun d hd ne => (r416 _).trans (k416 d hd ne)
  have b420 := snoc b416 (destSpan he space (off:=64) (n:=4) (by decide) (by decide)).fit wr416
  have rd420 := rd416.step (destSpan he space (off:=67) (n:=1) (by decide) (by decide)) wr416
  obtain ⟨u424,s424,h424,p420,z420⟩ := load1 h420 (by decide) (by decide)
    5 (by decide) 13 61 (by generalize a.preset = pr; cases pr <;> decide) (decode420 a.preset _ h420.board) (source a idx+61) (itemSpan he hi (off:=61) (n:=1) (by decide)).fit
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((itemSpan he hi (off:=61) (n:=1) (by decide)).rd q hq))
    (by rw [r416 13,z412.other 13 (by decide),r408 13,z404.other 13 (by decide),r400 13,z396.other 13 (by decide),r392 13,z388.other 13 (by decide),g13];exact (BitVec.ofNat_add (source a idx) 61).symm)
  have x420 : s424.reg 5 = addr (readLE m (source a idx+61) 1) :=
    z420.value.trans (congrArg addr (show readLE s420.mem (source a idx+61) 1 = readLE m (source a idx+61) 1 from rd420.read he (itemSpan he hi (off:=61) (n:=1) (by decide))))
  have m420 := z420.mem
  have k424 := k420.put z420 (by unfold Guard;decide)
  have b424 := b420
  rw [← show s424.mem = s420.mem by rw [m420]] at b424
  have rd424 := rd420
  rw [← show s424.mem = s420.mem by rw [m420]] at rd424
  obtain ⟨u428,s428,h428,p424,r424,wr424⟩ := publishByte ha h424 (by decide) (by decide)
    5 16 68 (by generalize a.preset = pr; cases pr <;> decide) (decode424 a.preset _ h424.board)
    (destSpan he space (off:=68) (n:=1) (by decide) (by decide)).fit  (by rw [z420.other 16 (by decide),r416 16,z412.other 16 (by decide),r408 16,z404.other 16 (by decide),r400 16,z396.other 16 (by decide),r392 16,z388.other 16 (by decide),g16];exact (BitVec.ofNat_add (dest a pos) 68).symm)
    (destSpan he space (off:=68) (n:=1) (by decide) (by decide)).wr (x:=readLE m (source a idx+61) 1) x420 (oneLt _ _)
  have k428 : Held e s428 := fun d hd ne => (r424 _).trans (k424 d hd ne)
  have b428 := snoc b424 (destSpan he space (off:=64) (n:=5) (by decide) (by decide)).fit wr424
  have rd428 := rd424.step (destSpan he space (off:=68) (n:=1) (by decide) (by decide)) wr424
  obtain ⟨u432,s432,h432,p428,z428⟩ := load1 h428 (by decide) (by decide)
    5 (by decide) 13 62 (by generalize a.preset = pr; cases pr <;> decide) (decode428 a.preset _ h428.board) (source a idx+62) (itemSpan he hi (off:=62) (n:=1) (by decide)).fit
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((itemSpan he hi (off:=62) (n:=1) (by decide)).rd q hq))
    (by rw [r424 13,z420.other 13 (by decide),r416 13,z412.other 13 (by decide),r408 13,z404.other 13 (by decide),r400 13,z396.other 13 (by decide),r392 13,z388.other 13 (by decide),g13];exact (BitVec.ofNat_add (source a idx) 62).symm)
  have x428 : s432.reg 5 = addr (readLE m (source a idx+62) 1) :=
    z428.value.trans (congrArg addr (show readLE s428.mem (source a idx+62) 1 = readLE m (source a idx+62) 1 from rd428.read he (itemSpan he hi (off:=62) (n:=1) (by decide))))
  have m428 := z428.mem
  have k432 := k428.put z428 (by unfold Guard;decide)
  have b432 := b428
  rw [← show s432.mem = s428.mem by rw [m428]] at b432
  have rd432 := rd428
  rw [← show s432.mem = s428.mem by rw [m428]] at rd432
  obtain ⟨u436,s436,h436,p432,r432,wr432⟩ := publishByte ha h432 (by decide) (by decide)
    5 16 69 (by generalize a.preset = pr; cases pr <;> decide) (decode432 a.preset _ h432.board)
    (destSpan he space (off:=69) (n:=1) (by decide) (by decide)).fit  (by rw [z428.other 16 (by decide),r424 16,z420.other 16 (by decide),r416 16,z412.other 16 (by decide),r408 16,z404.other 16 (by decide),r400 16,z396.other 16 (by decide),r392 16,z388.other 16 (by decide),g16];exact (BitVec.ofNat_add (dest a pos) 69).symm)
    (destSpan he space (off:=69) (n:=1) (by decide) (by decide)).wr (x:=readLE m (source a idx+62) 1) x428 (oneLt _ _)
  have k436 : Held e s436 := fun d hd ne => (r432 _).trans (k432 d hd ne)
  have b436 := snoc b432 (destSpan he space (off:=64) (n:=6) (by decide) (by decide)).fit wr432
  have rd436 := rd432.step (destSpan he space (off:=69) (n:=1) (by decide) (by decide)) wr432
  obtain ⟨u440,s440,h440,p436,z436⟩ := load1 h436 (by decide) (by decide)
    5 (by decide) 13 63 (by generalize a.preset = pr; cases pr <;> decide) (decode436 a.preset _ h436.board) (source a idx+63) (itemSpan he hi (off:=63) (n:=1) (by decide)).fit
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((itemSpan he hi (off:=63) (n:=1) (by decide)).rd q hq))
    (by rw [r432 13,z428.other 13 (by decide),r424 13,z420.other 13 (by decide),r416 13,z412.other 13 (by decide),r408 13,z404.other 13 (by decide),r400 13,z396.other 13 (by decide),r392 13,z388.other 13 (by decide),g13];exact (BitVec.ofNat_add (source a idx) 63).symm)
  have x436 : s440.reg 5 = addr (readLE m (source a idx+63) 1) :=
    z436.value.trans (congrArg addr (show readLE s436.mem (source a idx+63) 1 = readLE m (source a idx+63) 1 from rd436.read he (itemSpan he hi (off:=63) (n:=1) (by decide))))
  have m436 := z436.mem
  have k440 := k436.put z436 (by unfold Guard;decide)
  have b440 := b436
  rw [← show s440.mem = s436.mem by rw [m436]] at b440
  have rd440 := rd436
  rw [← show s440.mem = s436.mem by rw [m436]] at rd440
  obtain ⟨u444,s444,h444,p440,r440,wr440⟩ := publishByte ha h440 (by decide) (by decide)
    5 16 70 (by generalize a.preset = pr; cases pr <;> decide) (decode440 a.preset _ h440.board)
    (destSpan he space (off:=70) (n:=1) (by decide) (by decide)).fit  (by rw [z436.other 16 (by decide),r432 16,z428.other 16 (by decide),r424 16,z420.other 16 (by decide),r416 16,z412.other 16 (by decide),r408 16,z404.other 16 (by decide),r400 16,z396.other 16 (by decide),r392 16,z388.other 16 (by decide),g16];exact (BitVec.ofNat_add (dest a pos) 70).symm)
    (destSpan he space (off:=70) (n:=1) (by decide) (by decide)).wr (x:=readLE m (source a idx+63) 1) x436 (oneLt _ _)
  have k444 : Held e s444 := fun d hd ne => (r440 _).trans (k440 d hd ne)
  have b444 := snoc b440 (destSpan he space (off:=64) (n:=7) (by decide) (by decide)).fit wr440
  have rd444 := rd440.step (destSpan he space (off:=70) (n:=1) (by decide) (by decide)) wr440
  obtain ⟨u448,s448,h448,p444,z444⟩ := load1 h444 (by decide) (by decide)
    5 (by decide) 13 64 (by generalize a.preset = pr; cases pr <;> decide) (decode444 a.preset _ h444.board) (source a idx+64) (itemSpan he hi (off:=64) (n:=1) (by decide)).fit
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((itemSpan he hi (off:=64) (n:=1) (by decide)).rd q hq))
    (by rw [r440 13,z436.other 13 (by decide),r432 13,z428.other 13 (by decide),r424 13,z420.other 13 (by decide),r416 13,z412.other 13 (by decide),r408 13,z404.other 13 (by decide),r400 13,z396.other 13 (by decide),r392 13,z388.other 13 (by decide),g13];exact (BitVec.ofNat_add (source a idx) 64).symm)
  have x444 : s448.reg 5 = addr (readLE m (source a idx+64) 1) :=
    z444.value.trans (congrArg addr (show readLE s444.mem (source a idx+64) 1 = readLE m (source a idx+64) 1 from rd444.read he (itemSpan he hi (off:=64) (n:=1) (by decide))))
  have m444 := z444.mem
  have k448 := k444.put z444 (by unfold Guard;decide)
  have b448 := b444
  rw [← show s448.mem = s444.mem by rw [m444]] at b448
  have rd448 := rd444
  rw [← show s448.mem = s444.mem by rw [m444]] at rd448
  obtain ⟨u452,s452,h452,p448,r448,wr448⟩ := publishByte ha h448 (by decide) (by decide)
    5 16 71 (by generalize a.preset = pr; cases pr <;> decide) (decode448 a.preset _ h448.board)
    (destSpan he space (off:=71) (n:=1) (by decide) (by decide)).fit  (by rw [z444.other 16 (by decide),r440 16,z436.other 16 (by decide),r432 16,z428.other 16 (by decide),r424 16,z420.other 16 (by decide),r416 16,z412.other 16 (by decide),r408 16,z404.other 16 (by decide),r400 16,z396.other 16 (by decide),r392 16,z388.other 16 (by decide),g16];exact (BitVec.ofNat_add (dest a pos) 71).symm)
    (destSpan he space (off:=71) (n:=1) (by decide) (by decide)).wr (x:=readLE m (source a idx+64) 1) x444 (oneLt _ _)
  have k452 : Held e s452 := fun d hd ne => (r448 _).trans (k448 d hd ne)
  have b452 := snoc b448 (destSpan he space (off:=64) (n:=8) (by decide) (by decide)).fit wr448
  have rd452 := rd448.step (destSpan he space (off:=71) (n:=1) (by decide) (by decide)) wr448
  exact ⟨_,
    _,
    h452,
    (((((((((((((((p388.join p392).join p396).join p400).join p404).join p408).join p412).join p416).join p420).join p424).join p428).join p432).join p436).join p440).join p444).join p448),
    b452,
    k452,
    (by rw [r448 10, z444.other 10 (by decide), r440 10, z436.other 10 (by decide), r432 10, z428.other 10 (by decide), r424 10, z420.other 10 (by decide), r416 10, z412.other 10 (by decide), r408 10, z404.other 10 (by decide), r400 10, z396.other 10 (by decide), r392 10, z388.other 10 (by decide), g10]),
    (by rw [r448 12, z444.other 12 (by decide), r440 12, z436.other 12 (by decide), r432 12, z428.other 12 (by decide), r424 12, z420.other 12 (by decide), r416 12, z412.other 12 (by decide), r408 12, z404.other 12 (by decide), r400 12, z396.other 12 (by decide), r392 12, z388.other 12 (by decide), g12]),
    (by rw [r448 14, z444.other 14 (by decide), r440 14, z436.other 14 (by decide), r432 14, z428.other 14 (by decide), r424 14, z420.other 14 (by decide), r416 14, z412.other 14 (by decide), r408 14, z404.other 14 (by decide), r400 14, z396.other 14 (by decide), r392 14, z388.other 14 (by decide), g14]),
    (by rw [r448 28, z444.other 28 (by decide), r440 28, z436.other 28 (by decide), r432 28, z428.other 28 (by decide), r424 28, z420.other 28 (by decide), r416 28, z412.other 28 (by decide), r408 28, z404.other 28 (by decide), r400 28, z396.other 28 (by decide), r392 28, z388.other 28 (by decide), g28]),
    (by rw [r448 31, z444.other 31 (by decide), r440 31, z436.other 31 (by decide), r432 31, z428.other 31 (by decide), r424 31, z420.other 31 (by decide), r416 31, z412.other 31 (by decide), r408 31, z404.other 31 (by decide), r400 31, z396.other 31 (by decide), r392 31, z388.other 31 (by decide), g31]),
    (by rw [r448 6, z444.other 6 (by decide), r440 6, z436.other 6 (by decide), r432 6, z428.other 6 (by decide), r424 6, z420.other 6 (by decide), r416 6, z412.other 6 (by decide), r408 6, z404.other 6 (by decide), r400 6, z396.other 6 (by decide), r392 6, z388.other 6 (by decide), g6]),
    (by rw [r448 7, z444.other 7 (by decide), r440 7, z436.other 7 (by decide), r432 7, z428.other 7 (by decide), r424 7, z420.other 7 (by decide), r416 7, z412.other 7 (by decide), r408 7, z404.other 7 (by decide), r400 7, z396.other 7 (by decide), r392 7, z388.other 7 (by decide), g7]),
    (by rw [r448 29, z444.other 29 (by decide), r440 29, z436.other 29 (by decide), r432 29, z428.other 29 (by decide), r424 29, z420.other 29 (by decide), r416 29, z412.other 29 (by decide), r408 29, z404.other 29 (by decide), r400 29, z396.other 29 (by decide), r392 29, z388.other 29 (by decide), g29]),
    (by rw [r448 30, z444.other 30 (by decide), r440 30, z436.other 30 (by decide), r432 30, z428.other 30 (by decide), r424 30, z420.other 30 (by decide), r416 30, z412.other 30 (by decide), r408 30, z404.other 30 (by decide), r400 30, z396.other 30 (by decide), r392 30, z388.other 30 (by decide), g30]),
    (by rw [r448 15, z444.other 15 (by decide), r440 15, z436.other 15 (by decide), r432 15, z428.other 15 (by decide), r424 15, z420.other 15 (by decide), r416 15, z412.other 15 (by decide), r408 15, z404.other 15 (by decide), r400 15, z396.other 15 (by decide), r392 15, z388.other 15 (by decide), g15]),
    (by rw [r448 13, z444.other 13 (by decide), r440 13, z436.other 13 (by decide), r432 13, z428.other 13 (by decide), r424 13, z420.other 13 (by decide), r416 13, z412.other 13 (by decide), r408 13, z404.other 13 (by decide), r400 13, z396.other 13 (by decide), r392 13, z388.other 13 (by decide), g13]),
    (by rw [r448 16, z444.other 16 (by decide), r440 16, z436.other 16 (by decide), r432 16, z428.other 16 (by decide), r424 16, z420.other 16 (by decide), r416 16, z412.other 16 (by decide), r408 16, z404.other 16 (by decide), r400 16, z396.other 16 (by decide), r392 16, z388.other 16 (by decide), g16])⟩

end Lantern.Proofs.RISCV64.GetBuildersSweepWithdrawals
