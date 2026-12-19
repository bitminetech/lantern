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

def address0Log (e : Env) (a : Args) (idx : Nat) (pos : Nat) : List Event := [
    rwEvent e 324 false (source a idx+49) 1,
    rwEvent e 328 true (dest a pos+56) 1,
    rwEvent e 332 false (source a idx+50) 1,
    rwEvent e 336 true (dest a pos+57) 1,
    rwEvent e 340 false (source a idx+51) 1,
    rwEvent e 344 true (dest a pos+58) 1,
    rwEvent e 348 false (source a idx+52) 1,
    rwEvent e 352 true (dest a pos+59) 1,
    rwEvent e 356 false (source a idx+53) 1,
    rwEvent e 360 true (dest a pos+60) 1,
    rwEvent e 364 false (source a idx+54) 1,
    rwEvent e 368 true (dest a pos+61) 1,
    rwEvent e 372 false (source a idx+55) 1,
    rwEvent e 376 true (dest a pos+62) 1,
    rwEvent e 380 false (source a idx+56) 1,
    rwEvent e 384 true (dest a pos+63) 1]


theorem runAddress0 (ha : admitted e m a) (he : Entry m a)
    {pos : Nat} (space : pos < limit a)
    (hi : idx < a.builders) (read : Lantern.Proofs.GetBuildersSweepWithdrawals.Frame m a s.mem)
    (h : Ready e a.preset 324 u s)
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
    ∃ v t, Ready e a.preset 388 v t ∧
      Segment e u s v t (address0Log e a idx pos) ∧
      Lantern.Reference.ForkDataRoot.Wrote s.mem t.mem (dest a pos+56) 8 (readLE m (source a idx+49) 8) ∧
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
  let s324 := s
  have h324 : Ready e a.preset 324 u s324 := h
  have k324 : Held e s324 := keep
  have b324 : s324.mem = s.mem := rfl
  obtain ⟨u328,s328,h328,p324,z324⟩ := load1 h324 (by decide) (by decide)
    5 (by decide) 13 49 (by generalize a.preset = pr; cases pr <;> decide) (decode324 a.preset _ h324.board) (source a idx+49) (itemSpan he hi (off:=49) (n:=1) (by decide)).fit
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((itemSpan he hi (off:=49) (n:=1) (by decide)).rd q hq))
    (by rw [g13];exact (BitVec.ofNat_add (source a idx) 49).symm)
  have x324 : s328.reg 5 = addr (readLE m (source a idx+49) 1) :=
    z324.value.trans (congrArg addr (show readLE s324.mem (source a idx+49) 1 = readLE m (source a idx+49) 1 from by rw [b324];exact read.read he (itemSpan he hi (off:=49) (n:=1) (by decide))))
  have m324 := z324.mem
  have k328 := k324.put z324 (by unfold Guard;decide)
  have b328 : s328.mem = s.mem := by rw [m324]
  obtain ⟨u332,s332,h332,p328,r328,wr328⟩ := publishByte ha h328 (by decide) (by decide)
    5 16 56 (by generalize a.preset = pr; cases pr <;> decide) (decode328 a.preset _ h328.board)
    (destSpan he space (off:=56) (n:=1) (by decide) (by decide)).fit  (by rw [z324.other 16 (by decide),g16];exact (BitVec.ofNat_add (dest a pos) 56).symm)
    (destSpan he space (off:=56) (n:=1) (by decide) (by decide)).wr (x:=readLE m (source a idx+49) 1) x324 (oneLt _ _)
  have k332 : Held e s332 := fun d hd ne => (r328 _).trans (k328 d hd ne)
  rw [b328] at wr328
  have b332 := wr328
  have rd332 := read.step (destSpan he space (off:=56) (n:=1) (by decide) (by decide)) wr328
  obtain ⟨u336,s336,h336,p332,z332⟩ := load1 h332 (by decide) (by decide)
    5 (by decide) 13 50 (by generalize a.preset = pr; cases pr <;> decide) (decode332 a.preset _ h332.board) (source a idx+50) (itemSpan he hi (off:=50) (n:=1) (by decide)).fit
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((itemSpan he hi (off:=50) (n:=1) (by decide)).rd q hq))
    (by rw [r328 13,z324.other 13 (by decide),g13];exact (BitVec.ofNat_add (source a idx) 50).symm)
  have x332 : s336.reg 5 = addr (readLE m (source a idx+50) 1) :=
    z332.value.trans (congrArg addr (show readLE s332.mem (source a idx+50) 1 = readLE m (source a idx+50) 1 from rd332.read he (itemSpan he hi (off:=50) (n:=1) (by decide))))
  have m332 := z332.mem
  have k336 := k332.put z332 (by unfold Guard;decide)
  have b336 := b332
  rw [← show s336.mem = s332.mem by rw [m332]] at b336
  have rd336 := rd332
  rw [← show s336.mem = s332.mem by rw [m332]] at rd336
  obtain ⟨u340,s340,h340,p336,r336,wr336⟩ := publishByte ha h336 (by decide) (by decide)
    5 16 57 (by generalize a.preset = pr; cases pr <;> decide) (decode336 a.preset _ h336.board)
    (destSpan he space (off:=57) (n:=1) (by decide) (by decide)).fit  (by rw [z332.other 16 (by decide),r328 16,z324.other 16 (by decide),g16];exact (BitVec.ofNat_add (dest a pos) 57).symm)
    (destSpan he space (off:=57) (n:=1) (by decide) (by decide)).wr (x:=readLE m (source a idx+50) 1) x332 (oneLt _ _)
  have k340 : Held e s340 := fun d hd ne => (r336 _).trans (k336 d hd ne)
  have b340 := snoc b336 (destSpan he space (off:=56) (n:=2) (by decide) (by decide)).fit wr336
  have rd340 := rd336.step (destSpan he space (off:=57) (n:=1) (by decide) (by decide)) wr336
  obtain ⟨u344,s344,h344,p340,z340⟩ := load1 h340 (by decide) (by decide)
    5 (by decide) 13 51 (by generalize a.preset = pr; cases pr <;> decide) (decode340 a.preset _ h340.board) (source a idx+51) (itemSpan he hi (off:=51) (n:=1) (by decide)).fit
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((itemSpan he hi (off:=51) (n:=1) (by decide)).rd q hq))
    (by rw [r336 13,z332.other 13 (by decide),r328 13,z324.other 13 (by decide),g13];exact (BitVec.ofNat_add (source a idx) 51).symm)
  have x340 : s344.reg 5 = addr (readLE m (source a idx+51) 1) :=
    z340.value.trans (congrArg addr (show readLE s340.mem (source a idx+51) 1 = readLE m (source a idx+51) 1 from rd340.read he (itemSpan he hi (off:=51) (n:=1) (by decide))))
  have m340 := z340.mem
  have k344 := k340.put z340 (by unfold Guard;decide)
  have b344 := b340
  rw [← show s344.mem = s340.mem by rw [m340]] at b344
  have rd344 := rd340
  rw [← show s344.mem = s340.mem by rw [m340]] at rd344
  obtain ⟨u348,s348,h348,p344,r344,wr344⟩ := publishByte ha h344 (by decide) (by decide)
    5 16 58 (by generalize a.preset = pr; cases pr <;> decide) (decode344 a.preset _ h344.board)
    (destSpan he space (off:=58) (n:=1) (by decide) (by decide)).fit  (by rw [z340.other 16 (by decide),r336 16,z332.other 16 (by decide),r328 16,z324.other 16 (by decide),g16];exact (BitVec.ofNat_add (dest a pos) 58).symm)
    (destSpan he space (off:=58) (n:=1) (by decide) (by decide)).wr (x:=readLE m (source a idx+51) 1) x340 (oneLt _ _)
  have k348 : Held e s348 := fun d hd ne => (r344 _).trans (k344 d hd ne)
  have b348 := snoc b344 (destSpan he space (off:=56) (n:=3) (by decide) (by decide)).fit wr344
  have rd348 := rd344.step (destSpan he space (off:=58) (n:=1) (by decide) (by decide)) wr344
  obtain ⟨u352,s352,h352,p348,z348⟩ := load1 h348 (by decide) (by decide)
    5 (by decide) 13 52 (by generalize a.preset = pr; cases pr <;> decide) (decode348 a.preset _ h348.board) (source a idx+52) (itemSpan he hi (off:=52) (n:=1) (by decide)).fit
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((itemSpan he hi (off:=52) (n:=1) (by decide)).rd q hq))
    (by rw [r344 13,z340.other 13 (by decide),r336 13,z332.other 13 (by decide),r328 13,z324.other 13 (by decide),g13];exact (BitVec.ofNat_add (source a idx) 52).symm)
  have x348 : s352.reg 5 = addr (readLE m (source a idx+52) 1) :=
    z348.value.trans (congrArg addr (show readLE s348.mem (source a idx+52) 1 = readLE m (source a idx+52) 1 from rd348.read he (itemSpan he hi (off:=52) (n:=1) (by decide))))
  have m348 := z348.mem
  have k352 := k348.put z348 (by unfold Guard;decide)
  have b352 := b348
  rw [← show s352.mem = s348.mem by rw [m348]] at b352
  have rd352 := rd348
  rw [← show s352.mem = s348.mem by rw [m348]] at rd352
  obtain ⟨u356,s356,h356,p352,r352,wr352⟩ := publishByte ha h352 (by decide) (by decide)
    5 16 59 (by generalize a.preset = pr; cases pr <;> decide) (decode352 a.preset _ h352.board)
    (destSpan he space (off:=59) (n:=1) (by decide) (by decide)).fit  (by rw [z348.other 16 (by decide),r344 16,z340.other 16 (by decide),r336 16,z332.other 16 (by decide),r328 16,z324.other 16 (by decide),g16];exact (BitVec.ofNat_add (dest a pos) 59).symm)
    (destSpan he space (off:=59) (n:=1) (by decide) (by decide)).wr (x:=readLE m (source a idx+52) 1) x348 (oneLt _ _)
  have k356 : Held e s356 := fun d hd ne => (r352 _).trans (k352 d hd ne)
  have b356 := snoc b352 (destSpan he space (off:=56) (n:=4) (by decide) (by decide)).fit wr352
  have rd356 := rd352.step (destSpan he space (off:=59) (n:=1) (by decide) (by decide)) wr352
  obtain ⟨u360,s360,h360,p356,z356⟩ := load1 h356 (by decide) (by decide)
    5 (by decide) 13 53 (by generalize a.preset = pr; cases pr <;> decide) (decode356 a.preset _ h356.board) (source a idx+53) (itemSpan he hi (off:=53) (n:=1) (by decide)).fit
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((itemSpan he hi (off:=53) (n:=1) (by decide)).rd q hq))
    (by rw [r352 13,z348.other 13 (by decide),r344 13,z340.other 13 (by decide),r336 13,z332.other 13 (by decide),r328 13,z324.other 13 (by decide),g13];exact (BitVec.ofNat_add (source a idx) 53).symm)
  have x356 : s360.reg 5 = addr (readLE m (source a idx+53) 1) :=
    z356.value.trans (congrArg addr (show readLE s356.mem (source a idx+53) 1 = readLE m (source a idx+53) 1 from rd356.read he (itemSpan he hi (off:=53) (n:=1) (by decide))))
  have m356 := z356.mem
  have k360 := k356.put z356 (by unfold Guard;decide)
  have b360 := b356
  rw [← show s360.mem = s356.mem by rw [m356]] at b360
  have rd360 := rd356
  rw [← show s360.mem = s356.mem by rw [m356]] at rd360
  obtain ⟨u364,s364,h364,p360,r360,wr360⟩ := publishByte ha h360 (by decide) (by decide)
    5 16 60 (by generalize a.preset = pr; cases pr <;> decide) (decode360 a.preset _ h360.board)
    (destSpan he space (off:=60) (n:=1) (by decide) (by decide)).fit  (by rw [z356.other 16 (by decide),r352 16,z348.other 16 (by decide),r344 16,z340.other 16 (by decide),r336 16,z332.other 16 (by decide),r328 16,z324.other 16 (by decide),g16];exact (BitVec.ofNat_add (dest a pos) 60).symm)
    (destSpan he space (off:=60) (n:=1) (by decide) (by decide)).wr (x:=readLE m (source a idx+53) 1) x356 (oneLt _ _)
  have k364 : Held e s364 := fun d hd ne => (r360 _).trans (k360 d hd ne)
  have b364 := snoc b360 (destSpan he space (off:=56) (n:=5) (by decide) (by decide)).fit wr360
  have rd364 := rd360.step (destSpan he space (off:=60) (n:=1) (by decide) (by decide)) wr360
  obtain ⟨u368,s368,h368,p364,z364⟩ := load1 h364 (by decide) (by decide)
    5 (by decide) 13 54 (by generalize a.preset = pr; cases pr <;> decide) (decode364 a.preset _ h364.board) (source a idx+54) (itemSpan he hi (off:=54) (n:=1) (by decide)).fit
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((itemSpan he hi (off:=54) (n:=1) (by decide)).rd q hq))
    (by rw [r360 13,z356.other 13 (by decide),r352 13,z348.other 13 (by decide),r344 13,z340.other 13 (by decide),r336 13,z332.other 13 (by decide),r328 13,z324.other 13 (by decide),g13];exact (BitVec.ofNat_add (source a idx) 54).symm)
  have x364 : s368.reg 5 = addr (readLE m (source a idx+54) 1) :=
    z364.value.trans (congrArg addr (show readLE s364.mem (source a idx+54) 1 = readLE m (source a idx+54) 1 from rd364.read he (itemSpan he hi (off:=54) (n:=1) (by decide))))
  have m364 := z364.mem
  have k368 := k364.put z364 (by unfold Guard;decide)
  have b368 := b364
  rw [← show s368.mem = s364.mem by rw [m364]] at b368
  have rd368 := rd364
  rw [← show s368.mem = s364.mem by rw [m364]] at rd368
  obtain ⟨u372,s372,h372,p368,r368,wr368⟩ := publishByte ha h368 (by decide) (by decide)
    5 16 61 (by generalize a.preset = pr; cases pr <;> decide) (decode368 a.preset _ h368.board)
    (destSpan he space (off:=61) (n:=1) (by decide) (by decide)).fit  (by rw [z364.other 16 (by decide),r360 16,z356.other 16 (by decide),r352 16,z348.other 16 (by decide),r344 16,z340.other 16 (by decide),r336 16,z332.other 16 (by decide),r328 16,z324.other 16 (by decide),g16];exact (BitVec.ofNat_add (dest a pos) 61).symm)
    (destSpan he space (off:=61) (n:=1) (by decide) (by decide)).wr (x:=readLE m (source a idx+54) 1) x364 (oneLt _ _)
  have k372 : Held e s372 := fun d hd ne => (r368 _).trans (k368 d hd ne)
  have b372 := snoc b368 (destSpan he space (off:=56) (n:=6) (by decide) (by decide)).fit wr368
  have rd372 := rd368.step (destSpan he space (off:=61) (n:=1) (by decide) (by decide)) wr368
  obtain ⟨u376,s376,h376,p372,z372⟩ := load1 h372 (by decide) (by decide)
    5 (by decide) 13 55 (by generalize a.preset = pr; cases pr <;> decide) (decode372 a.preset _ h372.board) (source a idx+55) (itemSpan he hi (off:=55) (n:=1) (by decide)).fit
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((itemSpan he hi (off:=55) (n:=1) (by decide)).rd q hq))
    (by rw [r368 13,z364.other 13 (by decide),r360 13,z356.other 13 (by decide),r352 13,z348.other 13 (by decide),r344 13,z340.other 13 (by decide),r336 13,z332.other 13 (by decide),r328 13,z324.other 13 (by decide),g13];exact (BitVec.ofNat_add (source a idx) 55).symm)
  have x372 : s376.reg 5 = addr (readLE m (source a idx+55) 1) :=
    z372.value.trans (congrArg addr (show readLE s372.mem (source a idx+55) 1 = readLE m (source a idx+55) 1 from rd372.read he (itemSpan he hi (off:=55) (n:=1) (by decide))))
  have m372 := z372.mem
  have k376 := k372.put z372 (by unfold Guard;decide)
  have b376 := b372
  rw [← show s376.mem = s372.mem by rw [m372]] at b376
  have rd376 := rd372
  rw [← show s376.mem = s372.mem by rw [m372]] at rd376
  obtain ⟨u380,s380,h380,p376,r376,wr376⟩ := publishByte ha h376 (by decide) (by decide)
    5 16 62 (by generalize a.preset = pr; cases pr <;> decide) (decode376 a.preset _ h376.board)
    (destSpan he space (off:=62) (n:=1) (by decide) (by decide)).fit  (by rw [z372.other 16 (by decide),r368 16,z364.other 16 (by decide),r360 16,z356.other 16 (by decide),r352 16,z348.other 16 (by decide),r344 16,z340.other 16 (by decide),r336 16,z332.other 16 (by decide),r328 16,z324.other 16 (by decide),g16];exact (BitVec.ofNat_add (dest a pos) 62).symm)
    (destSpan he space (off:=62) (n:=1) (by decide) (by decide)).wr (x:=readLE m (source a idx+55) 1) x372 (oneLt _ _)
  have k380 : Held e s380 := fun d hd ne => (r376 _).trans (k376 d hd ne)
  have b380 := snoc b376 (destSpan he space (off:=56) (n:=7) (by decide) (by decide)).fit wr376
  have rd380 := rd376.step (destSpan he space (off:=62) (n:=1) (by decide) (by decide)) wr376
  obtain ⟨u384,s384,h384,p380,z380⟩ := load1 h380 (by decide) (by decide)
    5 (by decide) 13 56 (by generalize a.preset = pr; cases pr <;> decide) (decode380 a.preset _ h380.board) (source a idx+56) (itemSpan he hi (off:=56) (n:=1) (by decide)).fit
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((itemSpan he hi (off:=56) (n:=1) (by decide)).rd q hq))
    (by rw [r376 13,z372.other 13 (by decide),r368 13,z364.other 13 (by decide),r360 13,z356.other 13 (by decide),r352 13,z348.other 13 (by decide),r344 13,z340.other 13 (by decide),r336 13,z332.other 13 (by decide),r328 13,z324.other 13 (by decide),g13];exact (BitVec.ofNat_add (source a idx) 56).symm)
  have x380 : s384.reg 5 = addr (readLE m (source a idx+56) 1) :=
    z380.value.trans (congrArg addr (show readLE s380.mem (source a idx+56) 1 = readLE m (source a idx+56) 1 from rd380.read he (itemSpan he hi (off:=56) (n:=1) (by decide))))
  have m380 := z380.mem
  have k384 := k380.put z380 (by unfold Guard;decide)
  have b384 := b380
  rw [← show s384.mem = s380.mem by rw [m380]] at b384
  have rd384 := rd380
  rw [← show s384.mem = s380.mem by rw [m380]] at rd384
  obtain ⟨u388,s388,h388,p384,r384,wr384⟩ := publishByte ha h384 (by decide) (by decide)
    5 16 63 (by generalize a.preset = pr; cases pr <;> decide) (decode384 a.preset _ h384.board)
    (destSpan he space (off:=63) (n:=1) (by decide) (by decide)).fit  (by rw [z380.other 16 (by decide),r376 16,z372.other 16 (by decide),r368 16,z364.other 16 (by decide),r360 16,z356.other 16 (by decide),r352 16,z348.other 16 (by decide),r344 16,z340.other 16 (by decide),r336 16,z332.other 16 (by decide),r328 16,z324.other 16 (by decide),g16];exact (BitVec.ofNat_add (dest a pos) 63).symm)
    (destSpan he space (off:=63) (n:=1) (by decide) (by decide)).wr (x:=readLE m (source a idx+56) 1) x380 (oneLt _ _)
  have k388 : Held e s388 := fun d hd ne => (r384 _).trans (k384 d hd ne)
  have b388 := snoc b384 (destSpan he space (off:=56) (n:=8) (by decide) (by decide)).fit wr384
  have rd388 := rd384.step (destSpan he space (off:=63) (n:=1) (by decide) (by decide)) wr384
  exact ⟨_,
    _,
    h388,
    (((((((((((((((p324.join p328).join p332).join p336).join p340).join p344).join p348).join p352).join p356).join p360).join p364).join p368).join p372).join p376).join p380).join p384),
    b388,
    k388,
    (by rw [r384 10, z380.other 10 (by decide), r376 10, z372.other 10 (by decide), r368 10, z364.other 10 (by decide), r360 10, z356.other 10 (by decide), r352 10, z348.other 10 (by decide), r344 10, z340.other 10 (by decide), r336 10, z332.other 10 (by decide), r328 10, z324.other 10 (by decide), g10]),
    (by rw [r384 12, z380.other 12 (by decide), r376 12, z372.other 12 (by decide), r368 12, z364.other 12 (by decide), r360 12, z356.other 12 (by decide), r352 12, z348.other 12 (by decide), r344 12, z340.other 12 (by decide), r336 12, z332.other 12 (by decide), r328 12, z324.other 12 (by decide), g12]),
    (by rw [r384 14, z380.other 14 (by decide), r376 14, z372.other 14 (by decide), r368 14, z364.other 14 (by decide), r360 14, z356.other 14 (by decide), r352 14, z348.other 14 (by decide), r344 14, z340.other 14 (by decide), r336 14, z332.other 14 (by decide), r328 14, z324.other 14 (by decide), g14]),
    (by rw [r384 28, z380.other 28 (by decide), r376 28, z372.other 28 (by decide), r368 28, z364.other 28 (by decide), r360 28, z356.other 28 (by decide), r352 28, z348.other 28 (by decide), r344 28, z340.other 28 (by decide), r336 28, z332.other 28 (by decide), r328 28, z324.other 28 (by decide), g28]),
    (by rw [r384 31, z380.other 31 (by decide), r376 31, z372.other 31 (by decide), r368 31, z364.other 31 (by decide), r360 31, z356.other 31 (by decide), r352 31, z348.other 31 (by decide), r344 31, z340.other 31 (by decide), r336 31, z332.other 31 (by decide), r328 31, z324.other 31 (by decide), g31]),
    (by rw [r384 6, z380.other 6 (by decide), r376 6, z372.other 6 (by decide), r368 6, z364.other 6 (by decide), r360 6, z356.other 6 (by decide), r352 6, z348.other 6 (by decide), r344 6, z340.other 6 (by decide), r336 6, z332.other 6 (by decide), r328 6, z324.other 6 (by decide), g6]),
    (by rw [r384 7, z380.other 7 (by decide), r376 7, z372.other 7 (by decide), r368 7, z364.other 7 (by decide), r360 7, z356.other 7 (by decide), r352 7, z348.other 7 (by decide), r344 7, z340.other 7 (by decide), r336 7, z332.other 7 (by decide), r328 7, z324.other 7 (by decide), g7]),
    (by rw [r384 29, z380.other 29 (by decide), r376 29, z372.other 29 (by decide), r368 29, z364.other 29 (by decide), r360 29, z356.other 29 (by decide), r352 29, z348.other 29 (by decide), r344 29, z340.other 29 (by decide), r336 29, z332.other 29 (by decide), r328 29, z324.other 29 (by decide), g29]),
    (by rw [r384 30, z380.other 30 (by decide), r376 30, z372.other 30 (by decide), r368 30, z364.other 30 (by decide), r360 30, z356.other 30 (by decide), r352 30, z348.other 30 (by decide), r344 30, z340.other 30 (by decide), r336 30, z332.other 30 (by decide), r328 30, z324.other 30 (by decide), g30]),
    (by rw [r384 15, z380.other 15 (by decide), r376 15, z372.other 15 (by decide), r368 15, z364.other 15 (by decide), r360 15, z356.other 15 (by decide), r352 15, z348.other 15 (by decide), r344 15, z340.other 15 (by decide), r336 15, z332.other 15 (by decide), r328 15, z324.other 15 (by decide), g15]),
    (by rw [r384 13, z380.other 13 (by decide), r376 13, z372.other 13 (by decide), r368 13, z364.other 13 (by decide), r360 13, z356.other 13 (by decide), r352 13, z348.other 13 (by decide), r344 13, z340.other 13 (by decide), r336 13, z332.other 13 (by decide), r328 13, z324.other 13 (by decide), g13]),
    (by rw [r384 16, z380.other 16 (by decide), r376 16, z372.other 16 (by decide), r368 16, z364.other 16 (by decide), r360 16, z356.other 16 (by decide), r352 16, z348.other 16 (by decide), r344 16, z340.other 16 (by decide), r336 16, z332.other 16 (by decide), r328 16, z324.other 16 (by decide), g16])⟩

end Lantern.Proofs.RISCV64.GetBuildersSweepWithdrawals
