import LanternProofs.AddBuilderToRegistry
import LanternProofs.RISCV64.AddBuilderToRegistry.Basic

noncomputable section
namespace Lantern.Proofs.RISCV64.AddBuilderToRegistry

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.AddBuilderToRegistry
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.AddBuilderToRegistry

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}

def log7 (e : Env) (m : Lantern.Reference.Memory) (a : Args) := [
    rwEvent e 296 false (a.recipient+16) 1,
    rwEvent e 300 true (target m a+65) 1,
    rwEvent e 304 false (a.recipient+17) 1,
    rwEvent e 308 true (target m a+66) 1,
    rwEvent e 312 false (a.recipient+18) 1,
    rwEvent e 316 true (target m a+67) 1,
    rwEvent e 320 false (a.recipient+19) 1,
    rwEvent e 324 true (target m a+68) 1]

theorem run7 (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a.preset 296 u s) (bank : Bank m a 24 s.mem)
    (keep : Held e s)
    (g13 : s.reg 13 = addr (a.recipient))
    (g14 : s.reg 14 = addr (a.amount))
    (g15 : s.reg 15 = addr (a.slot))
    (g5 : s.reg 5 = addr (target m a)) :
    ∃ v t, Ready e a.preset 328 v t ∧
      Segment e u s v t (log7 e m a) ∧
      Bank m a 28 t.mem ∧
      Held e t ∧
      t.reg 14 = addr (a.amount) ∧
      t.reg 15 = addr (a.slot) ∧
      t.reg 5 = addr (target m a) := by
  let s296 := s
  have h296 : Ready e a.preset 296 u s296 := h
  have k296 : Held e s296 := keep
  have b296 : Bank m a 24 s296.mem := bank
  have fit296 : Fits (a.recipient+16) 1 := by
    have := he.recipientFit
    unfold Fits at *
    omega
  have span296 (q : Reference.Address) (hq : Within (a.recipient+16) 1 q) : Input a q := by
    right; right; left; unfold Within at *;omega
  obtain ⟨u300,s300,h300,p296,z296⟩ := load1 h296 (by decide) (by decide)
    6 (by decide) 13 16 (by generalize a.preset = pr; cases pr <;> decide) (decode296 a.preset _ h296.board) (a.recipient+16) fit296
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q (Or.inr (span296 q hq)))
    (by rw [g13];exact (BitVec.ofNat_add (a.recipient) 16).symm)
  have x296 : s300.reg 6 = addr (u8At m (a.recipient+16)) :=
    z296.value.trans (congrArg addr (show readLE s296.mem (a.recipient+16) 1 = u8At m (a.recipient+16) from (b296.input he fit296 span296)))
  have m296 := z296.mem
  have k300 := k296.put z296 (by unfold Guard;decide)
  have b300 : Bank m a 24 s300.mem := by rw [m296]; exact b296
  obtain ⟨u304,s304,h304,p300,r300,wr300⟩ := publishByte ha h300 (by decide) (by decide)
    6 5 65 (by generalize a.preset = pr; cases pr <;> decide) (decode300 a.preset _ h300.board)
    (fit he b300.ready (off:=65) (n:=1) (by decide))  (by rw [z296.other 5 (by decide),g5];exact (BitVec.ofNat_add (target m a) 65).symm)
    (output he b300.ready (by decide)) (x:=u8At m (a.recipient+16)) x296 (byteBound _ _)
  have k304 : Held e s304 := fun d hd ne => (r300 _).trans (k300 d hd ne)
  have b304 := record b300 he (by decide) wr300
  have fit304 : Fits (a.recipient+17) 1 := by
    have := he.recipientFit
    unfold Fits at *
    omega
  have span304 (q : Reference.Address) (hq : Within (a.recipient+17) 1 q) : Input a q := by
    right; right; left; unfold Within at *;omega
  obtain ⟨u308,s308,h308,p304,z304⟩ := load1 h304 (by decide) (by decide)
    6 (by decide) 13 17 (by generalize a.preset = pr; cases pr <;> decide) (decode304 a.preset _ h304.board) (a.recipient+17) fit304
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q (Or.inr (span304 q hq)))
    (by rw [r300 13,z296.other 13 (by decide),g13];exact (BitVec.ofNat_add (a.recipient) 17).symm)
  have x304 : s308.reg 6 = addr (u8At m (a.recipient+17)) :=
    z304.value.trans (congrArg addr (show readLE s304.mem (a.recipient+17) 1 = u8At m (a.recipient+17) from (b304.input he fit304 span304)))
  have m304 := z304.mem
  have k308 := k304.put z304 (by unfold Guard;decide)
  have b308 : Bank m a 25 s308.mem := by rw [m304]; exact b304
  obtain ⟨u312,s312,h312,p308,r308,wr308⟩ := publishByte ha h308 (by decide) (by decide)
    6 5 66 (by generalize a.preset = pr; cases pr <;> decide) (decode308 a.preset _ h308.board)
    (fit he b308.ready (off:=66) (n:=1) (by decide))  (by rw [z304.other 5 (by decide),r300 5,z296.other 5 (by decide),g5];exact (BitVec.ofNat_add (target m a) 66).symm)
    (output he b308.ready (by decide)) (x:=u8At m (a.recipient+17)) x304 (byteBound _ _)
  have k312 : Held e s312 := fun d hd ne => (r308 _).trans (k308 d hd ne)
  have b312 := record b308 he (by decide) wr308
  have fit312 : Fits (a.recipient+18) 1 := by
    have := he.recipientFit
    unfold Fits at *
    omega
  have span312 (q : Reference.Address) (hq : Within (a.recipient+18) 1 q) : Input a q := by
    right; right; left; unfold Within at *;omega
  obtain ⟨u316,s316,h316,p312,z312⟩ := load1 h312 (by decide) (by decide)
    6 (by decide) 13 18 (by generalize a.preset = pr; cases pr <;> decide) (decode312 a.preset _ h312.board) (a.recipient+18) fit312
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q (Or.inr (span312 q hq)))
    (by rw [r308 13,z304.other 13 (by decide),r300 13,z296.other 13 (by decide),g13];exact (BitVec.ofNat_add (a.recipient) 18).symm)
  have x312 : s316.reg 6 = addr (u8At m (a.recipient+18)) :=
    z312.value.trans (congrArg addr (show readLE s312.mem (a.recipient+18) 1 = u8At m (a.recipient+18) from (b312.input he fit312 span312)))
  have m312 := z312.mem
  have k316 := k312.put z312 (by unfold Guard;decide)
  have b316 : Bank m a 26 s316.mem := by rw [m312]; exact b312
  obtain ⟨u320,s320,h320,p316,r316,wr316⟩ := publishByte ha h316 (by decide) (by decide)
    6 5 67 (by generalize a.preset = pr; cases pr <;> decide) (decode316 a.preset _ h316.board)
    (fit he b316.ready (off:=67) (n:=1) (by decide))  (by rw [z312.other 5 (by decide),r308 5,z304.other 5 (by decide),r300 5,z296.other 5 (by decide),g5];exact (BitVec.ofNat_add (target m a) 67).symm)
    (output he b316.ready (by decide)) (x:=u8At m (a.recipient+18)) x312 (byteBound _ _)
  have k320 : Held e s320 := fun d hd ne => (r316 _).trans (k316 d hd ne)
  have b320 := record b316 he (by decide) wr316
  have fit320 : Fits (a.recipient+19) 1 := by
    have := he.recipientFit
    unfold Fits at *
    omega
  have span320 (q : Reference.Address) (hq : Within (a.recipient+19) 1 q) : Input a q := by
    right; right; left; unfold Within at *;omega
  obtain ⟨u324,s324,h324,p320,z320⟩ := load1 h320 (by decide) (by decide)
    6 (by decide) 13 19 (by generalize a.preset = pr; cases pr <;> decide) (decode320 a.preset _ h320.board) (a.recipient+19) fit320
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q (Or.inr (span320 q hq)))
    (by rw [r316 13,z312.other 13 (by decide),r308 13,z304.other 13 (by decide),r300 13,z296.other 13 (by decide),g13];exact (BitVec.ofNat_add (a.recipient) 19).symm)
  have x320 : s324.reg 6 = addr (u8At m (a.recipient+19)) :=
    z320.value.trans (congrArg addr (show readLE s320.mem (a.recipient+19) 1 = u8At m (a.recipient+19) from (b320.input he fit320 span320)))
  have m320 := z320.mem
  have k324 := k320.put z320 (by unfold Guard;decide)
  have b324 : Bank m a 27 s324.mem := by rw [m320]; exact b320
  obtain ⟨u328,s328,h328,p324,r324,wr324⟩ := publishByte ha h324 (by decide) (by decide)
    6 5 68 (by generalize a.preset = pr; cases pr <;> decide) (decode324 a.preset _ h324.board)
    (fit he b324.ready (off:=68) (n:=1) (by decide))  (by rw [z320.other 5 (by decide),r316 5,z312.other 5 (by decide),r308 5,z304.other 5 (by decide),r300 5,z296.other 5 (by decide),g5];exact (BitVec.ofNat_add (target m a) 68).symm)
    (output he b324.ready (by decide)) (x:=u8At m (a.recipient+19)) x320 (byteBound _ _)
  have k328 : Held e s328 := fun d hd ne => (r324 _).trans (k324 d hd ne)
  have b328 := record b324 he (by decide) wr324
  exact ⟨_,
    _,
    h328,
    (((((((p296.join p300).join p304).join p308).join p312).join p316).join p320).join p324),
    b328,
    k328,
    (by rw [r324 14, z320.other 14 (by decide), r316 14, z312.other 14 (by decide), r308 14, z304.other 14 (by decide), r300 14, z296.other 14 (by decide), g14]),
    (by rw [r324 15, z320.other 15 (by decide), r316 15, z312.other 15 (by decide), r308 15, z304.other 15 (by decide), r300 15, z296.other 15 (by decide), g15]),
    (by rw [r324 5, z320.other 5 (by decide), r316 5, z312.other 5 (by decide), r308 5, z304.other 5 (by decide), r300 5, z296.other 5 (by decide), g5])⟩

end Lantern.Proofs.RISCV64.AddBuilderToRegistry
