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

def log5 (e : Env) (m : Lantern.Reference.Memory) (a : Args) := [
    rwEvent e 232 false (a.recipient+8) 1,
    rwEvent e 236 true (target m a+57) 1,
    rwEvent e 240 false (a.recipient+9) 1,
    rwEvent e 244 true (target m a+58) 1,
    rwEvent e 248 false (a.recipient+10) 1,
    rwEvent e 252 true (target m a+59) 1,
    rwEvent e 256 false (a.recipient+11) 1,
    rwEvent e 260 true (target m a+60) 1]

theorem run5 (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a.preset 232 u s) (bank : Bank m a 16 s.mem)
    (keep : Held e s)
    (g13 : s.reg 13 = addr (a.recipient))
    (g14 : s.reg 14 = addr (a.amount))
    (g15 : s.reg 15 = addr (a.slot))
    (g5 : s.reg 5 = addr (target m a)) :
    ∃ v t, Ready e a.preset 264 v t ∧
      Segment e u s v t (log5 e m a) ∧
      Bank m a 20 t.mem ∧
      Held e t ∧
      t.reg 13 = addr (a.recipient) ∧
      t.reg 14 = addr (a.amount) ∧
      t.reg 15 = addr (a.slot) ∧
      t.reg 5 = addr (target m a) := by
  let s232 := s
  have h232 : Ready e a.preset 232 u s232 := h
  have k232 : Held e s232 := keep
  have b232 : Bank m a 16 s232.mem := bank
  have fit232 : Fits (a.recipient+8) 1 := by
    have := he.recipientFit
    unfold Fits at *
    omega
  have span232 (q : Reference.Address) (hq : Within (a.recipient+8) 1 q) : Input a q := by
    right; right; left; unfold Within at *;omega
  obtain ⟨u236,s236,h236,p232,z232⟩ := load1 h232 (by decide) (by decide)
    6 (by decide) 13 8 (by generalize a.preset = pr; cases pr <;> decide) (decode232 a.preset _ h232.board) (a.recipient+8) fit232
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q (Or.inr (span232 q hq)))
    (by rw [g13];exact (BitVec.ofNat_add (a.recipient) 8).symm)
  have x232 : s236.reg 6 = addr (u8At m (a.recipient+8)) :=
    z232.value.trans (congrArg addr (show readLE s232.mem (a.recipient+8) 1 = u8At m (a.recipient+8) from (b232.input he fit232 span232)))
  have m232 := z232.mem
  have k236 := k232.put z232 (by unfold Guard;decide)
  have b236 : Bank m a 16 s236.mem := by rw [m232]; exact b232
  obtain ⟨u240,s240,h240,p236,r236,wr236⟩ := publishByte ha h236 (by decide) (by decide)
    6 5 57 (by generalize a.preset = pr; cases pr <;> decide) (decode236 a.preset _ h236.board)
    (fit he b236.ready (off:=57) (n:=1) (by decide))  (by rw [z232.other 5 (by decide),g5];exact (BitVec.ofNat_add (target m a) 57).symm)
    (output he b236.ready (by decide)) (x:=u8At m (a.recipient+8)) x232 (byteBound _ _)
  have k240 : Held e s240 := fun d hd ne => (r236 _).trans (k236 d hd ne)
  have b240 := record b236 he (by decide) wr236
  have fit240 : Fits (a.recipient+9) 1 := by
    have := he.recipientFit
    unfold Fits at *
    omega
  have span240 (q : Reference.Address) (hq : Within (a.recipient+9) 1 q) : Input a q := by
    right; right; left; unfold Within at *;omega
  obtain ⟨u244,s244,h244,p240,z240⟩ := load1 h240 (by decide) (by decide)
    6 (by decide) 13 9 (by generalize a.preset = pr; cases pr <;> decide) (decode240 a.preset _ h240.board) (a.recipient+9) fit240
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q (Or.inr (span240 q hq)))
    (by rw [r236 13,z232.other 13 (by decide),g13];exact (BitVec.ofNat_add (a.recipient) 9).symm)
  have x240 : s244.reg 6 = addr (u8At m (a.recipient+9)) :=
    z240.value.trans (congrArg addr (show readLE s240.mem (a.recipient+9) 1 = u8At m (a.recipient+9) from (b240.input he fit240 span240)))
  have m240 := z240.mem
  have k244 := k240.put z240 (by unfold Guard;decide)
  have b244 : Bank m a 17 s244.mem := by rw [m240]; exact b240
  obtain ⟨u248,s248,h248,p244,r244,wr244⟩ := publishByte ha h244 (by decide) (by decide)
    6 5 58 (by generalize a.preset = pr; cases pr <;> decide) (decode244 a.preset _ h244.board)
    (fit he b244.ready (off:=58) (n:=1) (by decide))  (by rw [z240.other 5 (by decide),r236 5,z232.other 5 (by decide),g5];exact (BitVec.ofNat_add (target m a) 58).symm)
    (output he b244.ready (by decide)) (x:=u8At m (a.recipient+9)) x240 (byteBound _ _)
  have k248 : Held e s248 := fun d hd ne => (r244 _).trans (k244 d hd ne)
  have b248 := record b244 he (by decide) wr244
  have fit248 : Fits (a.recipient+10) 1 := by
    have := he.recipientFit
    unfold Fits at *
    omega
  have span248 (q : Reference.Address) (hq : Within (a.recipient+10) 1 q) : Input a q := by
    right; right; left; unfold Within at *;omega
  obtain ⟨u252,s252,h252,p248,z248⟩ := load1 h248 (by decide) (by decide)
    6 (by decide) 13 10 (by generalize a.preset = pr; cases pr <;> decide) (decode248 a.preset _ h248.board) (a.recipient+10) fit248
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q (Or.inr (span248 q hq)))
    (by rw [r244 13,z240.other 13 (by decide),r236 13,z232.other 13 (by decide),g13];exact (BitVec.ofNat_add (a.recipient) 10).symm)
  have x248 : s252.reg 6 = addr (u8At m (a.recipient+10)) :=
    z248.value.trans (congrArg addr (show readLE s248.mem (a.recipient+10) 1 = u8At m (a.recipient+10) from (b248.input he fit248 span248)))
  have m248 := z248.mem
  have k252 := k248.put z248 (by unfold Guard;decide)
  have b252 : Bank m a 18 s252.mem := by rw [m248]; exact b248
  obtain ⟨u256,s256,h256,p252,r252,wr252⟩ := publishByte ha h252 (by decide) (by decide)
    6 5 59 (by generalize a.preset = pr; cases pr <;> decide) (decode252 a.preset _ h252.board)
    (fit he b252.ready (off:=59) (n:=1) (by decide))  (by rw [z248.other 5 (by decide),r244 5,z240.other 5 (by decide),r236 5,z232.other 5 (by decide),g5];exact (BitVec.ofNat_add (target m a) 59).symm)
    (output he b252.ready (by decide)) (x:=u8At m (a.recipient+10)) x248 (byteBound _ _)
  have k256 : Held e s256 := fun d hd ne => (r252 _).trans (k252 d hd ne)
  have b256 := record b252 he (by decide) wr252
  have fit256 : Fits (a.recipient+11) 1 := by
    have := he.recipientFit
    unfold Fits at *
    omega
  have span256 (q : Reference.Address) (hq : Within (a.recipient+11) 1 q) : Input a q := by
    right; right; left; unfold Within at *;omega
  obtain ⟨u260,s260,h260,p256,z256⟩ := load1 h256 (by decide) (by decide)
    6 (by decide) 13 11 (by generalize a.preset = pr; cases pr <;> decide) (decode256 a.preset _ h256.board) (a.recipient+11) fit256
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q (Or.inr (span256 q hq)))
    (by rw [r252 13,z248.other 13 (by decide),r244 13,z240.other 13 (by decide),r236 13,z232.other 13 (by decide),g13];exact (BitVec.ofNat_add (a.recipient) 11).symm)
  have x256 : s260.reg 6 = addr (u8At m (a.recipient+11)) :=
    z256.value.trans (congrArg addr (show readLE s256.mem (a.recipient+11) 1 = u8At m (a.recipient+11) from (b256.input he fit256 span256)))
  have m256 := z256.mem
  have k260 := k256.put z256 (by unfold Guard;decide)
  have b260 : Bank m a 19 s260.mem := by rw [m256]; exact b256
  obtain ⟨u264,s264,h264,p260,r260,wr260⟩ := publishByte ha h260 (by decide) (by decide)
    6 5 60 (by generalize a.preset = pr; cases pr <;> decide) (decode260 a.preset _ h260.board)
    (fit he b260.ready (off:=60) (n:=1) (by decide))  (by rw [z256.other 5 (by decide),r252 5,z248.other 5 (by decide),r244 5,z240.other 5 (by decide),r236 5,z232.other 5 (by decide),g5];exact (BitVec.ofNat_add (target m a) 60).symm)
    (output he b260.ready (by decide)) (x:=u8At m (a.recipient+11)) x256 (byteBound _ _)
  have k264 : Held e s264 := fun d hd ne => (r260 _).trans (k260 d hd ne)
  have b264 := record b260 he (by decide) wr260
  exact ⟨_,
    _,
    h264,
    (((((((p232.join p236).join p240).join p244).join p248).join p252).join p256).join p260),
    b264,
    k264,
    (by rw [r260 13, z256.other 13 (by decide), r252 13, z248.other 13 (by decide), r244 13, z240.other 13 (by decide), r236 13, z232.other 13 (by decide), g13]),
    (by rw [r260 14, z256.other 14 (by decide), r252 14, z248.other 14 (by decide), r244 14, z240.other 14 (by decide), r236 14, z232.other 14 (by decide), g14]),
    (by rw [r260 15, z256.other 15 (by decide), r252 15, z248.other 15 (by decide), r244 15, z240.other 15 (by decide), r236 15, z232.other 15 (by decide), g15]),
    (by rw [r260 5, z256.other 5 (by decide), r252 5, z248.other 5 (by decide), r244 5, z240.other 5 (by decide), r236 5, z232.other 5 (by decide), g5])⟩

end Lantern.Proofs.RISCV64.AddBuilderToRegistry
