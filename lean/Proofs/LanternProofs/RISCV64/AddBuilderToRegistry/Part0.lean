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

def log0 (e : Env) (m : Lantern.Reference.Memory) (a : Args) := [
    rwEvent e 108 false (a.key+0) 8,
    rwEvent e 112 true (target m a+0) 8,
    rwEvent e 116 false (a.key+8) 8,
    rwEvent e 120 true (target m a+8) 8,
    rwEvent e 124 false (a.key+16) 8,
    rwEvent e 128 true (target m a+16) 8]

theorem run0 (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a.preset 108 u s) (bank : Bank m a 0 s.mem)
    (keep : Held e s)
    (g11 : s.reg 11 = addr (a.key))
    (g12 : s.reg 12 = addr (a.version))
    (g13 : s.reg 13 = addr (a.recipient))
    (g14 : s.reg 14 = addr (a.amount))
    (g15 : s.reg 15 = addr (a.slot))
    (g5 : s.reg 5 = addr (target m a)) :
    ∃ v t, Ready e a.preset 132 v t ∧
      Segment e u s v t (log0 e m a) ∧
      Bank m a 3 t.mem ∧
      Held e t ∧
      t.reg 11 = addr (a.key) ∧
      t.reg 12 = addr (a.version) ∧
      t.reg 13 = addr (a.recipient) ∧
      t.reg 14 = addr (a.amount) ∧
      t.reg 15 = addr (a.slot) ∧
      t.reg 5 = addr (target m a) := by
  let s108 := s
  have h108 : Ready e a.preset 108 u s108 := h
  have k108 : Held e s108 := keep
  have b108 : Bank m a 0 s108.mem := bank
  have fit108 : Fits (a.key+0) 8 := by
    have := he.keyFit
    unfold Fits at *
    omega
  have span108 (q : Reference.Address) (hq : Within (a.key+0) 8 q) : Input a q := by
    left; unfold Within at *;omega
  obtain ⟨u112,s112,h112,p108,z108⟩ := load8 h108 (by decide) (by decide)
    6 (by decide) 11 0 (by generalize a.preset = pr; cases pr <;> decide) (decode108 a.preset _ h108.board) (a.key+0) fit108 (by have := he.keyAligned;omega)
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q (Or.inr (span108 q hq)))
    (by rw [g11];exact BitVec.add_zero _)
  have x108 : s112.reg 6 = addr (u64At m (a.key+0)) :=
    z108.value.trans (congrArg addr (show readLE s108.mem (a.key+0) 8 = u64At m (a.key+0) from (b108.input he fit108 span108)))
  have m108 := z108.mem
  have k112 := k108.put z108 (by unfold Guard;decide)
  have b112 : Bank m a 0 s112.mem := by rw [m108]; exact b108
  obtain ⟨u116,s116,h116,p112,r112,wr112⟩ := storeOutput ha h112 (by decide) (by decide)
    6 5 0 (by generalize a.preset = pr; cases pr <;> decide) (decode112 a.preset _ h112.board)
    (fit he b112.ready (off:=0) (n:=8) (by decide)) (aligned he 0 (by decide)) (by rw [z108.other 5 (by decide),g5];exact BitVec.add_zero _)
    (output he b112.ready (by decide)) (x:=u64At m (a.key+0)) x108 (ComputeForkVersion.u64At_lt _ _)
  have k116 : Held e s116 := fun d hd ne => (r112 _).trans (k112 d hd ne)
  have b116 := record b112 he (by decide) wr112
  have fit116 : Fits (a.key+8) 8 := by
    have := he.keyFit
    unfold Fits at *
    omega
  have span116 (q : Reference.Address) (hq : Within (a.key+8) 8 q) : Input a q := by
    left; unfold Within at *;omega
  obtain ⟨u120,s120,h120,p116,z116⟩ := load8 h116 (by decide) (by decide)
    6 (by decide) 11 8 (by generalize a.preset = pr; cases pr <;> decide) (decode116 a.preset _ h116.board) (a.key+8) fit116 (by have := he.keyAligned;omega)
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q (Or.inr (span116 q hq)))
    (by rw [r112 11,z108.other 11 (by decide),g11];exact (BitVec.ofNat_add (a.key) 8).symm)
  have x116 : s120.reg 6 = addr (u64At m (a.key+8)) :=
    z116.value.trans (congrArg addr (show readLE s116.mem (a.key+8) 8 = u64At m (a.key+8) from (b116.input he fit116 span116)))
  have m116 := z116.mem
  have k120 := k116.put z116 (by unfold Guard;decide)
  have b120 : Bank m a 1 s120.mem := by rw [m116]; exact b116
  obtain ⟨u124,s124,h124,p120,r120,wr120⟩ := storeOutput ha h120 (by decide) (by decide)
    6 5 8 (by generalize a.preset = pr; cases pr <;> decide) (decode120 a.preset _ h120.board)
    (fit he b120.ready (off:=8) (n:=8) (by decide)) (aligned he 8 (by decide)) (by rw [z116.other 5 (by decide),r112 5,z108.other 5 (by decide),g5];exact (BitVec.ofNat_add (target m a) 8).symm)
    (output he b120.ready (by decide)) (x:=u64At m (a.key+8)) x116 (ComputeForkVersion.u64At_lt _ _)
  have k124 : Held e s124 := fun d hd ne => (r120 _).trans (k120 d hd ne)
  have b124 := record b120 he (by decide) wr120
  have fit124 : Fits (a.key+16) 8 := by
    have := he.keyFit
    unfold Fits at *
    omega
  have span124 (q : Reference.Address) (hq : Within (a.key+16) 8 q) : Input a q := by
    left; unfold Within at *;omega
  obtain ⟨u128,s128,h128,p124,z124⟩ := load8 h124 (by decide) (by decide)
    6 (by decide) 11 16 (by generalize a.preset = pr; cases pr <;> decide) (decode124 a.preset _ h124.board) (a.key+16) fit124 (by have := he.keyAligned;omega)
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q (Or.inr (span124 q hq)))
    (by rw [r120 11,z116.other 11 (by decide),r112 11,z108.other 11 (by decide),g11];exact (BitVec.ofNat_add (a.key) 16).symm)
  have x124 : s128.reg 6 = addr (u64At m (a.key+16)) :=
    z124.value.trans (congrArg addr (show readLE s124.mem (a.key+16) 8 = u64At m (a.key+16) from (b124.input he fit124 span124)))
  have m124 := z124.mem
  have k128 := k124.put z124 (by unfold Guard;decide)
  have b128 : Bank m a 2 s128.mem := by rw [m124]; exact b124
  obtain ⟨u132,s132,h132,p128,r128,wr128⟩ := storeOutput ha h128 (by decide) (by decide)
    6 5 16 (by generalize a.preset = pr; cases pr <;> decide) (decode128 a.preset _ h128.board)
    (fit he b128.ready (off:=16) (n:=8) (by decide)) (aligned he 16 (by decide)) (by rw [z124.other 5 (by decide),r120 5,z116.other 5 (by decide),r112 5,z108.other 5 (by decide),g5];exact (BitVec.ofNat_add (target m a) 16).symm)
    (output he b128.ready (by decide)) (x:=u64At m (a.key+16)) x124 (ComputeForkVersion.u64At_lt _ _)
  have k132 : Held e s132 := fun d hd ne => (r128 _).trans (k128 d hd ne)
  have b132 := record b128 he (by decide) wr128
  exact ⟨_,
    _,
    h132,
    (((((p108.join p112).join p116).join p120).join p124).join p128),
    b132,
    k132,
    (by rw [r128 11, z124.other 11 (by decide), r120 11, z116.other 11 (by decide), r112 11, z108.other 11 (by decide), g11]),
    (by rw [r128 12, z124.other 12 (by decide), r120 12, z116.other 12 (by decide), r112 12, z108.other 12 (by decide), g12]),
    (by rw [r128 13, z124.other 13 (by decide), r120 13, z116.other 13 (by decide), r112 13, z108.other 13 (by decide), g13]),
    (by rw [r128 14, z124.other 14 (by decide), r120 14, z116.other 14 (by decide), r112 14, z108.other 14 (by decide), g14]),
    (by rw [r128 15, z124.other 15 (by decide), r120 15, z116.other 15 (by decide), r112 15, z108.other 15 (by decide), g15]),
    (by rw [r128 5, z124.other 5 (by decide), r120 5, z116.other 5 (by decide), r112 5, z108.other 5 (by decide), g5])⟩

end Lantern.Proofs.RISCV64.AddBuilderToRegistry
