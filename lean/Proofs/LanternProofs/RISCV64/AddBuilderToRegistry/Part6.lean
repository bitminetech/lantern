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

def log6 (e : Env) (m : Lantern.Reference.Memory) (a : Args) := [
    rwEvent e 264 false (a.recipient+12) 1,
    rwEvent e 268 true (target m a+61) 1,
    rwEvent e 272 false (a.recipient+13) 1,
    rwEvent e 276 true (target m a+62) 1,
    rwEvent e 280 false (a.recipient+14) 1,
    rwEvent e 284 true (target m a+63) 1,
    rwEvent e 288 false (a.recipient+15) 1,
    rwEvent e 292 true (target m a+64) 1]

theorem run6 (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a.preset 264 u s) (bank : Bank m a 20 s.mem)
    (keep : Held e s)
    (g13 : s.reg 13 = addr (a.recipient))
    (g14 : s.reg 14 = addr (a.amount))
    (g15 : s.reg 15 = addr (a.slot))
    (g5 : s.reg 5 = addr (target m a)) :
    ∃ v t, Ready e a.preset 296 v t ∧
      Segment e u s v t (log6 e m a) ∧
      Bank m a 24 t.mem ∧
      Held e t ∧
      t.reg 13 = addr (a.recipient) ∧
      t.reg 14 = addr (a.amount) ∧
      t.reg 15 = addr (a.slot) ∧
      t.reg 5 = addr (target m a) := by
  let s264 := s
  have h264 : Ready e a.preset 264 u s264 := h
  have k264 : Held e s264 := keep
  have b264 : Bank m a 20 s264.mem := bank
  have fit264 : Fits (a.recipient+12) 1 := by
    have := he.recipientFit
    unfold Fits at *
    omega
  have span264 (q : Reference.Address) (hq : Within (a.recipient+12) 1 q) : Input a q := by
    right; right; left; unfold Within at *;omega
  obtain ⟨u268,s268,h268,p264,z264⟩ := load1 h264 (by decide) (by decide)
    6 (by decide) 13 12 (by generalize a.preset = pr; cases pr <;> decide) (decode264 a.preset _ h264.board) (a.recipient+12) fit264
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q (Or.inr (span264 q hq)))
    (by rw [g13];exact (BitVec.ofNat_add (a.recipient) 12).symm)
  have x264 : s268.reg 6 = addr (u8At m (a.recipient+12)) :=
    z264.value.trans (congrArg addr (show readLE s264.mem (a.recipient+12) 1 = u8At m (a.recipient+12) from (b264.input he fit264 span264)))
  have m264 := z264.mem
  have k268 := k264.put z264 (by unfold Guard;decide)
  have b268 : Bank m a 20 s268.mem := by rw [m264]; exact b264
  obtain ⟨u272,s272,h272,p268,r268,wr268⟩ := publishByte ha h268 (by decide) (by decide)
    6 5 61 (by generalize a.preset = pr; cases pr <;> decide) (decode268 a.preset _ h268.board)
    (fit he b268.ready (off:=61) (n:=1) (by decide))  (by rw [z264.other 5 (by decide),g5];exact (BitVec.ofNat_add (target m a) 61).symm)
    (output he b268.ready (by decide)) (x:=u8At m (a.recipient+12)) x264 (byteBound _ _)
  have k272 : Held e s272 := fun d hd ne => (r268 _).trans (k268 d hd ne)
  have b272 := record b268 he (by decide) wr268
  have fit272 : Fits (a.recipient+13) 1 := by
    have := he.recipientFit
    unfold Fits at *
    omega
  have span272 (q : Reference.Address) (hq : Within (a.recipient+13) 1 q) : Input a q := by
    right; right; left; unfold Within at *;omega
  obtain ⟨u276,s276,h276,p272,z272⟩ := load1 h272 (by decide) (by decide)
    6 (by decide) 13 13 (by generalize a.preset = pr; cases pr <;> decide) (decode272 a.preset _ h272.board) (a.recipient+13) fit272
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q (Or.inr (span272 q hq)))
    (by rw [r268 13,z264.other 13 (by decide),g13];exact (BitVec.ofNat_add (a.recipient) 13).symm)
  have x272 : s276.reg 6 = addr (u8At m (a.recipient+13)) :=
    z272.value.trans (congrArg addr (show readLE s272.mem (a.recipient+13) 1 = u8At m (a.recipient+13) from (b272.input he fit272 span272)))
  have m272 := z272.mem
  have k276 := k272.put z272 (by unfold Guard;decide)
  have b276 : Bank m a 21 s276.mem := by rw [m272]; exact b272
  obtain ⟨u280,s280,h280,p276,r276,wr276⟩ := publishByte ha h276 (by decide) (by decide)
    6 5 62 (by generalize a.preset = pr; cases pr <;> decide) (decode276 a.preset _ h276.board)
    (fit he b276.ready (off:=62) (n:=1) (by decide))  (by rw [z272.other 5 (by decide),r268 5,z264.other 5 (by decide),g5];exact (BitVec.ofNat_add (target m a) 62).symm)
    (output he b276.ready (by decide)) (x:=u8At m (a.recipient+13)) x272 (byteBound _ _)
  have k280 : Held e s280 := fun d hd ne => (r276 _).trans (k276 d hd ne)
  have b280 := record b276 he (by decide) wr276
  have fit280 : Fits (a.recipient+14) 1 := by
    have := he.recipientFit
    unfold Fits at *
    omega
  have span280 (q : Reference.Address) (hq : Within (a.recipient+14) 1 q) : Input a q := by
    right; right; left; unfold Within at *;omega
  obtain ⟨u284,s284,h284,p280,z280⟩ := load1 h280 (by decide) (by decide)
    6 (by decide) 13 14 (by generalize a.preset = pr; cases pr <;> decide) (decode280 a.preset _ h280.board) (a.recipient+14) fit280
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q (Or.inr (span280 q hq)))
    (by rw [r276 13,z272.other 13 (by decide),r268 13,z264.other 13 (by decide),g13];exact (BitVec.ofNat_add (a.recipient) 14).symm)
  have x280 : s284.reg 6 = addr (u8At m (a.recipient+14)) :=
    z280.value.trans (congrArg addr (show readLE s280.mem (a.recipient+14) 1 = u8At m (a.recipient+14) from (b280.input he fit280 span280)))
  have m280 := z280.mem
  have k284 := k280.put z280 (by unfold Guard;decide)
  have b284 : Bank m a 22 s284.mem := by rw [m280]; exact b280
  obtain ⟨u288,s288,h288,p284,r284,wr284⟩ := publishByte ha h284 (by decide) (by decide)
    6 5 63 (by generalize a.preset = pr; cases pr <;> decide) (decode284 a.preset _ h284.board)
    (fit he b284.ready (off:=63) (n:=1) (by decide))  (by rw [z280.other 5 (by decide),r276 5,z272.other 5 (by decide),r268 5,z264.other 5 (by decide),g5];exact (BitVec.ofNat_add (target m a) 63).symm)
    (output he b284.ready (by decide)) (x:=u8At m (a.recipient+14)) x280 (byteBound _ _)
  have k288 : Held e s288 := fun d hd ne => (r284 _).trans (k284 d hd ne)
  have b288 := record b284 he (by decide) wr284
  have fit288 : Fits (a.recipient+15) 1 := by
    have := he.recipientFit
    unfold Fits at *
    omega
  have span288 (q : Reference.Address) (hq : Within (a.recipient+15) 1 q) : Input a q := by
    right; right; left; unfold Within at *;omega
  obtain ⟨u292,s292,h292,p288,z288⟩ := load1 h288 (by decide) (by decide)
    6 (by decide) 13 15 (by generalize a.preset = pr; cases pr <;> decide) (decode288 a.preset _ h288.board) (a.recipient+15) fit288
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q (Or.inr (span288 q hq)))
    (by rw [r284 13,z280.other 13 (by decide),r276 13,z272.other 13 (by decide),r268 13,z264.other 13 (by decide),g13];exact (BitVec.ofNat_add (a.recipient) 15).symm)
  have x288 : s292.reg 6 = addr (u8At m (a.recipient+15)) :=
    z288.value.trans (congrArg addr (show readLE s288.mem (a.recipient+15) 1 = u8At m (a.recipient+15) from (b288.input he fit288 span288)))
  have m288 := z288.mem
  have k292 := k288.put z288 (by unfold Guard;decide)
  have b292 : Bank m a 23 s292.mem := by rw [m288]; exact b288
  obtain ⟨u296,s296,h296,p292,r292,wr292⟩ := publishByte ha h292 (by decide) (by decide)
    6 5 64 (by generalize a.preset = pr; cases pr <;> decide) (decode292 a.preset _ h292.board)
    (fit he b292.ready (off:=64) (n:=1) (by decide))  (by rw [z288.other 5 (by decide),r284 5,z280.other 5 (by decide),r276 5,z272.other 5 (by decide),r268 5,z264.other 5 (by decide),g5];exact (BitVec.ofNat_add (target m a) 64).symm)
    (output he b292.ready (by decide)) (x:=u8At m (a.recipient+15)) x288 (byteBound _ _)
  have k296 : Held e s296 := fun d hd ne => (r292 _).trans (k292 d hd ne)
  have b296 := record b292 he (by decide) wr292
  exact ⟨_,
    _,
    h296,
    (((((((p264.join p268).join p272).join p276).join p280).join p284).join p288).join p292),
    b296,
    k296,
    (by rw [r292 13, z288.other 13 (by decide), r284 13, z280.other 13 (by decide), r276 13, z272.other 13 (by decide), r268 13, z264.other 13 (by decide), g13]),
    (by rw [r292 14, z288.other 14 (by decide), r284 14, z280.other 14 (by decide), r276 14, z272.other 14 (by decide), r268 14, z264.other 14 (by decide), g14]),
    (by rw [r292 15, z288.other 15 (by decide), r284 15, z280.other 15 (by decide), r276 15, z272.other 15 (by decide), r268 15, z264.other 15 (by decide), g15]),
    (by rw [r292 5, z288.other 5 (by decide), r284 5, z280.other 5 (by decide), r276 5, z272.other 5 (by decide), r268 5, z264.other 5 (by decide), g5])⟩

end Lantern.Proofs.RISCV64.AddBuilderToRegistry
