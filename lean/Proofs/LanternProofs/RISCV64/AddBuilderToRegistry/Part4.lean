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

def log4 (e : Env) (m : Lantern.Reference.Memory) (a : Args) := [
    rwEvent e 200 false (a.recipient+4) 1,
    rwEvent e 204 true (target m a+53) 1,
    rwEvent e 208 false (a.recipient+5) 1,
    rwEvent e 212 true (target m a+54) 1,
    rwEvent e 216 false (a.recipient+6) 1,
    rwEvent e 220 true (target m a+55) 1,
    rwEvent e 224 false (a.recipient+7) 1,
    rwEvent e 228 true (target m a+56) 1]

theorem run4 (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a.preset 200 u s) (bank : Bank m a 12 s.mem)
    (keep : Held e s)
    (g13 : s.reg 13 = addr (a.recipient))
    (g14 : s.reg 14 = addr (a.amount))
    (g15 : s.reg 15 = addr (a.slot))
    (g5 : s.reg 5 = addr (target m a)) :
    ∃ v t, Ready e a.preset 232 v t ∧
      Segment e u s v t (log4 e m a) ∧
      Bank m a 16 t.mem ∧
      Held e t ∧
      t.reg 13 = addr (a.recipient) ∧
      t.reg 14 = addr (a.amount) ∧
      t.reg 15 = addr (a.slot) ∧
      t.reg 5 = addr (target m a) := by
  let s200 := s
  have h200 : Ready e a.preset 200 u s200 := h
  have k200 : Held e s200 := keep
  have b200 : Bank m a 12 s200.mem := bank
  have fit200 : Fits (a.recipient+4) 1 := by
    have := he.recipientFit
    unfold Fits at *
    omega
  have span200 (q : Reference.Address) (hq : Within (a.recipient+4) 1 q) : Input a q := by
    right; right; left; unfold Within at *;omega
  obtain ⟨u204,s204,h204,p200,z200⟩ := load1 h200 (by decide) (by decide)
    6 (by decide) 13 4 (by generalize a.preset = pr; cases pr <;> decide) (decode200 a.preset _ h200.board) (a.recipient+4) fit200
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q (Or.inr (span200 q hq)))
    (by rw [g13];exact (BitVec.ofNat_add (a.recipient) 4).symm)
  have x200 : s204.reg 6 = addr (u8At m (a.recipient+4)) :=
    z200.value.trans (congrArg addr (show readLE s200.mem (a.recipient+4) 1 = u8At m (a.recipient+4) from (b200.input he fit200 span200)))
  have m200 := z200.mem
  have k204 := k200.put z200 (by unfold Guard;decide)
  have b204 : Bank m a 12 s204.mem := by rw [m200]; exact b200
  obtain ⟨u208,s208,h208,p204,r204,wr204⟩ := publishByte ha h204 (by decide) (by decide)
    6 5 53 (by generalize a.preset = pr; cases pr <;> decide) (decode204 a.preset _ h204.board)
    (fit he b204.ready (off:=53) (n:=1) (by decide))  (by rw [z200.other 5 (by decide),g5];exact (BitVec.ofNat_add (target m a) 53).symm)
    (output he b204.ready (by decide)) (x:=u8At m (a.recipient+4)) x200 (byteBound _ _)
  have k208 : Held e s208 := fun d hd ne => (r204 _).trans (k204 d hd ne)
  have b208 := record b204 he (by decide) wr204
  have fit208 : Fits (a.recipient+5) 1 := by
    have := he.recipientFit
    unfold Fits at *
    omega
  have span208 (q : Reference.Address) (hq : Within (a.recipient+5) 1 q) : Input a q := by
    right; right; left; unfold Within at *;omega
  obtain ⟨u212,s212,h212,p208,z208⟩ := load1 h208 (by decide) (by decide)
    6 (by decide) 13 5 (by generalize a.preset = pr; cases pr <;> decide) (decode208 a.preset _ h208.board) (a.recipient+5) fit208
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q (Or.inr (span208 q hq)))
    (by rw [r204 13,z200.other 13 (by decide),g13];exact (BitVec.ofNat_add (a.recipient) 5).symm)
  have x208 : s212.reg 6 = addr (u8At m (a.recipient+5)) :=
    z208.value.trans (congrArg addr (show readLE s208.mem (a.recipient+5) 1 = u8At m (a.recipient+5) from (b208.input he fit208 span208)))
  have m208 := z208.mem
  have k212 := k208.put z208 (by unfold Guard;decide)
  have b212 : Bank m a 13 s212.mem := by rw [m208]; exact b208
  obtain ⟨u216,s216,h216,p212,r212,wr212⟩ := publishByte ha h212 (by decide) (by decide)
    6 5 54 (by generalize a.preset = pr; cases pr <;> decide) (decode212 a.preset _ h212.board)
    (fit he b212.ready (off:=54) (n:=1) (by decide))  (by rw [z208.other 5 (by decide),r204 5,z200.other 5 (by decide),g5];exact (BitVec.ofNat_add (target m a) 54).symm)
    (output he b212.ready (by decide)) (x:=u8At m (a.recipient+5)) x208 (byteBound _ _)
  have k216 : Held e s216 := fun d hd ne => (r212 _).trans (k212 d hd ne)
  have b216 := record b212 he (by decide) wr212
  have fit216 : Fits (a.recipient+6) 1 := by
    have := he.recipientFit
    unfold Fits at *
    omega
  have span216 (q : Reference.Address) (hq : Within (a.recipient+6) 1 q) : Input a q := by
    right; right; left; unfold Within at *;omega
  obtain ⟨u220,s220,h220,p216,z216⟩ := load1 h216 (by decide) (by decide)
    6 (by decide) 13 6 (by generalize a.preset = pr; cases pr <;> decide) (decode216 a.preset _ h216.board) (a.recipient+6) fit216
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q (Or.inr (span216 q hq)))
    (by rw [r212 13,z208.other 13 (by decide),r204 13,z200.other 13 (by decide),g13];exact (BitVec.ofNat_add (a.recipient) 6).symm)
  have x216 : s220.reg 6 = addr (u8At m (a.recipient+6)) :=
    z216.value.trans (congrArg addr (show readLE s216.mem (a.recipient+6) 1 = u8At m (a.recipient+6) from (b216.input he fit216 span216)))
  have m216 := z216.mem
  have k220 := k216.put z216 (by unfold Guard;decide)
  have b220 : Bank m a 14 s220.mem := by rw [m216]; exact b216
  obtain ⟨u224,s224,h224,p220,r220,wr220⟩ := publishByte ha h220 (by decide) (by decide)
    6 5 55 (by generalize a.preset = pr; cases pr <;> decide) (decode220 a.preset _ h220.board)
    (fit he b220.ready (off:=55) (n:=1) (by decide))  (by rw [z216.other 5 (by decide),r212 5,z208.other 5 (by decide),r204 5,z200.other 5 (by decide),g5];exact (BitVec.ofNat_add (target m a) 55).symm)
    (output he b220.ready (by decide)) (x:=u8At m (a.recipient+6)) x216 (byteBound _ _)
  have k224 : Held e s224 := fun d hd ne => (r220 _).trans (k220 d hd ne)
  have b224 := record b220 he (by decide) wr220
  have fit224 : Fits (a.recipient+7) 1 := by
    have := he.recipientFit
    unfold Fits at *
    omega
  have span224 (q : Reference.Address) (hq : Within (a.recipient+7) 1 q) : Input a q := by
    right; right; left; unfold Within at *;omega
  obtain ⟨u228,s228,h228,p224,z224⟩ := load1 h224 (by decide) (by decide)
    6 (by decide) 13 7 (by generalize a.preset = pr; cases pr <;> decide) (decode224 a.preset _ h224.board) (a.recipient+7) fit224
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q (Or.inr (span224 q hq)))
    (by rw [r220 13,z216.other 13 (by decide),r212 13,z208.other 13 (by decide),r204 13,z200.other 13 (by decide),g13];exact (BitVec.ofNat_add (a.recipient) 7).symm)
  have x224 : s228.reg 6 = addr (u8At m (a.recipient+7)) :=
    z224.value.trans (congrArg addr (show readLE s224.mem (a.recipient+7) 1 = u8At m (a.recipient+7) from (b224.input he fit224 span224)))
  have m224 := z224.mem
  have k228 := k224.put z224 (by unfold Guard;decide)
  have b228 : Bank m a 15 s228.mem := by rw [m224]; exact b224
  obtain ⟨u232,s232,h232,p228,r228,wr228⟩ := publishByte ha h228 (by decide) (by decide)
    6 5 56 (by generalize a.preset = pr; cases pr <;> decide) (decode228 a.preset _ h228.board)
    (fit he b228.ready (off:=56) (n:=1) (by decide))  (by rw [z224.other 5 (by decide),r220 5,z216.other 5 (by decide),r212 5,z208.other 5 (by decide),r204 5,z200.other 5 (by decide),g5];exact (BitVec.ofNat_add (target m a) 56).symm)
    (output he b228.ready (by decide)) (x:=u8At m (a.recipient+7)) x224 (byteBound _ _)
  have k232 : Held e s232 := fun d hd ne => (r228 _).trans (k228 d hd ne)
  have b232 := record b228 he (by decide) wr228
  exact ⟨_,
    _,
    h232,
    (((((((p200.join p204).join p208).join p212).join p216).join p220).join p224).join p228),
    b232,
    k232,
    (by rw [r228 13, z224.other 13 (by decide), r220 13, z216.other 13 (by decide), r212 13, z208.other 13 (by decide), r204 13, z200.other 13 (by decide), g13]),
    (by rw [r228 14, z224.other 14 (by decide), r220 14, z216.other 14 (by decide), r212 14, z208.other 14 (by decide), r204 14, z200.other 14 (by decide), g14]),
    (by rw [r228 15, z224.other 15 (by decide), r220 15, z216.other 15 (by decide), r212 15, z208.other 15 (by decide), r204 15, z200.other 15 (by decide), g15]),
    (by rw [r228 5, z224.other 5 (by decide), r220 5, z216.other 5 (by decide), r212 5, z208.other 5 (by decide), r204 5, z200.other 5 (by decide), g5])⟩

end Lantern.Proofs.RISCV64.AddBuilderToRegistry
