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

def log3 (e : Env) (m : Lantern.Reference.Memory) (a : Args) := [
    rwEvent e 168 false (a.recipient+0) 1,
    rwEvent e 172 true (target m a+49) 1,
    rwEvent e 176 false (a.recipient+1) 1,
    rwEvent e 180 true (target m a+50) 1,
    rwEvent e 184 false (a.recipient+2) 1,
    rwEvent e 188 true (target m a+51) 1,
    rwEvent e 192 false (a.recipient+3) 1,
    rwEvent e 196 true (target m a+52) 1]

theorem run3 (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a.preset 168 u s) (bank : Bank m a 8 s.mem)
    (keep : Held e s)
    (g13 : s.reg 13 = addr (a.recipient))
    (g14 : s.reg 14 = addr (a.amount))
    (g15 : s.reg 15 = addr (a.slot))
    (g5 : s.reg 5 = addr (target m a)) :
    ∃ v t, Ready e a.preset 200 v t ∧
      Segment e u s v t (log3 e m a) ∧
      Bank m a 12 t.mem ∧
      Held e t ∧
      t.reg 13 = addr (a.recipient) ∧
      t.reg 14 = addr (a.amount) ∧
      t.reg 15 = addr (a.slot) ∧
      t.reg 5 = addr (target m a) := by
  let s168 := s
  have h168 : Ready e a.preset 168 u s168 := h
  have k168 : Held e s168 := keep
  have b168 : Bank m a 8 s168.mem := bank
  have fit168 : Fits (a.recipient+0) 1 := by
    have := he.recipientFit
    unfold Fits at *
    omega
  have span168 (q : Reference.Address) (hq : Within (a.recipient+0) 1 q) : Input a q := by
    right; right; left; unfold Within at *;omega
  obtain ⟨u172,s172,h172,p168,z168⟩ := load1 h168 (by decide) (by decide)
    6 (by decide) 13 0 (by generalize a.preset = pr; cases pr <;> decide) (decode168 a.preset _ h168.board) (a.recipient+0) fit168
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q (Or.inr (span168 q hq)))
    (by rw [g13];exact BitVec.add_zero _)
  have x168 : s172.reg 6 = addr (u8At m (a.recipient+0)) :=
    z168.value.trans (congrArg addr (show readLE s168.mem (a.recipient+0) 1 = u8At m (a.recipient+0) from (b168.input he fit168 span168)))
  have m168 := z168.mem
  have k172 := k168.put z168 (by unfold Guard;decide)
  have b172 : Bank m a 8 s172.mem := by rw [m168]; exact b168
  obtain ⟨u176,s176,h176,p172,r172,wr172⟩ := publishByte ha h172 (by decide) (by decide)
    6 5 49 (by generalize a.preset = pr; cases pr <;> decide) (decode172 a.preset _ h172.board)
    (fit he b172.ready (off:=49) (n:=1) (by decide))  (by rw [z168.other 5 (by decide),g5];exact (BitVec.ofNat_add (target m a) 49).symm)
    (output he b172.ready (by decide)) (x:=u8At m (a.recipient+0)) x168 (byteBound _ _)
  have k176 : Held e s176 := fun d hd ne => (r172 _).trans (k172 d hd ne)
  have b176 := record b172 he (by decide) wr172
  have fit176 : Fits (a.recipient+1) 1 := by
    have := he.recipientFit
    unfold Fits at *
    omega
  have span176 (q : Reference.Address) (hq : Within (a.recipient+1) 1 q) : Input a q := by
    right; right; left; unfold Within at *;omega
  obtain ⟨u180,s180,h180,p176,z176⟩ := load1 h176 (by decide) (by decide)
    6 (by decide) 13 1 (by generalize a.preset = pr; cases pr <;> decide) (decode176 a.preset _ h176.board) (a.recipient+1) fit176
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q (Or.inr (span176 q hq)))
    (by rw [r172 13,z168.other 13 (by decide),g13];exact (BitVec.ofNat_add (a.recipient) 1).symm)
  have x176 : s180.reg 6 = addr (u8At m (a.recipient+1)) :=
    z176.value.trans (congrArg addr (show readLE s176.mem (a.recipient+1) 1 = u8At m (a.recipient+1) from (b176.input he fit176 span176)))
  have m176 := z176.mem
  have k180 := k176.put z176 (by unfold Guard;decide)
  have b180 : Bank m a 9 s180.mem := by rw [m176]; exact b176
  obtain ⟨u184,s184,h184,p180,r180,wr180⟩ := publishByte ha h180 (by decide) (by decide)
    6 5 50 (by generalize a.preset = pr; cases pr <;> decide) (decode180 a.preset _ h180.board)
    (fit he b180.ready (off:=50) (n:=1) (by decide))  (by rw [z176.other 5 (by decide),r172 5,z168.other 5 (by decide),g5];exact (BitVec.ofNat_add (target m a) 50).symm)
    (output he b180.ready (by decide)) (x:=u8At m (a.recipient+1)) x176 (byteBound _ _)
  have k184 : Held e s184 := fun d hd ne => (r180 _).trans (k180 d hd ne)
  have b184 := record b180 he (by decide) wr180
  have fit184 : Fits (a.recipient+2) 1 := by
    have := he.recipientFit
    unfold Fits at *
    omega
  have span184 (q : Reference.Address) (hq : Within (a.recipient+2) 1 q) : Input a q := by
    right; right; left; unfold Within at *;omega
  obtain ⟨u188,s188,h188,p184,z184⟩ := load1 h184 (by decide) (by decide)
    6 (by decide) 13 2 (by generalize a.preset = pr; cases pr <;> decide) (decode184 a.preset _ h184.board) (a.recipient+2) fit184
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q (Or.inr (span184 q hq)))
    (by rw [r180 13,z176.other 13 (by decide),r172 13,z168.other 13 (by decide),g13];exact (BitVec.ofNat_add (a.recipient) 2).symm)
  have x184 : s188.reg 6 = addr (u8At m (a.recipient+2)) :=
    z184.value.trans (congrArg addr (show readLE s184.mem (a.recipient+2) 1 = u8At m (a.recipient+2) from (b184.input he fit184 span184)))
  have m184 := z184.mem
  have k188 := k184.put z184 (by unfold Guard;decide)
  have b188 : Bank m a 10 s188.mem := by rw [m184]; exact b184
  obtain ⟨u192,s192,h192,p188,r188,wr188⟩ := publishByte ha h188 (by decide) (by decide)
    6 5 51 (by generalize a.preset = pr; cases pr <;> decide) (decode188 a.preset _ h188.board)
    (fit he b188.ready (off:=51) (n:=1) (by decide))  (by rw [z184.other 5 (by decide),r180 5,z176.other 5 (by decide),r172 5,z168.other 5 (by decide),g5];exact (BitVec.ofNat_add (target m a) 51).symm)
    (output he b188.ready (by decide)) (x:=u8At m (a.recipient+2)) x184 (byteBound _ _)
  have k192 : Held e s192 := fun d hd ne => (r188 _).trans (k188 d hd ne)
  have b192 := record b188 he (by decide) wr188
  have fit192 : Fits (a.recipient+3) 1 := by
    have := he.recipientFit
    unfold Fits at *
    omega
  have span192 (q : Reference.Address) (hq : Within (a.recipient+3) 1 q) : Input a q := by
    right; right; left; unfold Within at *;omega
  obtain ⟨u196,s196,h196,p192,z192⟩ := load1 h192 (by decide) (by decide)
    6 (by decide) 13 3 (by generalize a.preset = pr; cases pr <;> decide) (decode192 a.preset _ h192.board) (a.recipient+3) fit192
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q (Or.inr (span192 q hq)))
    (by rw [r188 13,z184.other 13 (by decide),r180 13,z176.other 13 (by decide),r172 13,z168.other 13 (by decide),g13];exact (BitVec.ofNat_add (a.recipient) 3).symm)
  have x192 : s196.reg 6 = addr (u8At m (a.recipient+3)) :=
    z192.value.trans (congrArg addr (show readLE s192.mem (a.recipient+3) 1 = u8At m (a.recipient+3) from (b192.input he fit192 span192)))
  have m192 := z192.mem
  have k196 := k192.put z192 (by unfold Guard;decide)
  have b196 : Bank m a 11 s196.mem := by rw [m192]; exact b192
  obtain ⟨u200,s200,h200,p196,r196,wr196⟩ := publishByte ha h196 (by decide) (by decide)
    6 5 52 (by generalize a.preset = pr; cases pr <;> decide) (decode196 a.preset _ h196.board)
    (fit he b196.ready (off:=52) (n:=1) (by decide))  (by rw [z192.other 5 (by decide),r188 5,z184.other 5 (by decide),r180 5,z176.other 5 (by decide),r172 5,z168.other 5 (by decide),g5];exact (BitVec.ofNat_add (target m a) 52).symm)
    (output he b196.ready (by decide)) (x:=u8At m (a.recipient+3)) x192 (byteBound _ _)
  have k200 : Held e s200 := fun d hd ne => (r196 _).trans (k196 d hd ne)
  have b200 := record b196 he (by decide) wr196
  exact ⟨_,
    _,
    h200,
    (((((((p168.join p172).join p176).join p180).join p184).join p188).join p192).join p196),
    b200,
    k200,
    (by rw [r196 13, z192.other 13 (by decide), r188 13, z184.other 13 (by decide), r180 13, z176.other 13 (by decide), r172 13, z168.other 13 (by decide), g13]),
    (by rw [r196 14, z192.other 14 (by decide), r188 14, z184.other 14 (by decide), r180 14, z176.other 14 (by decide), r172 14, z168.other 14 (by decide), g14]),
    (by rw [r196 15, z192.other 15 (by decide), r188 15, z184.other 15 (by decide), r180 15, z176.other 15 (by decide), r172 15, z168.other 15 (by decide), g15]),
    (by rw [r196 5, z192.other 5 (by decide), r188 5, z184.other 5 (by decide), r180 5, z176.other 5 (by decide), r172 5, z168.other 5 (by decide), g5])⟩

end Lantern.Proofs.RISCV64.AddBuilderToRegistry
