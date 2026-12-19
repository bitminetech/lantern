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

def log1 (e : Env) (m : Lantern.Reference.Memory) (a : Args) := [
    rwEvent e 132 false (a.key+24) 8,
    rwEvent e 136 true (target m a+24) 8,
    rwEvent e 140 false (a.key+32) 8,
    rwEvent e 144 true (target m a+32) 8,
    rwEvent e 148 false (a.key+40) 8,
    rwEvent e 152 true (target m a+40) 8]

theorem run1 (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a.preset 132 u s) (bank : Bank m a 3 s.mem)
    (keep : Held e s)
    (g11 : s.reg 11 = addr (a.key))
    (g12 : s.reg 12 = addr (a.version))
    (g13 : s.reg 13 = addr (a.recipient))
    (g14 : s.reg 14 = addr (a.amount))
    (g15 : s.reg 15 = addr (a.slot))
    (g5 : s.reg 5 = addr (target m a)) :
    ∃ v t, Ready e a.preset 156 v t ∧
      Segment e u s v t (log1 e m a) ∧
      Bank m a 6 t.mem ∧
      Held e t ∧
      t.reg 12 = addr (a.version) ∧
      t.reg 13 = addr (a.recipient) ∧
      t.reg 14 = addr (a.amount) ∧
      t.reg 15 = addr (a.slot) ∧
      t.reg 5 = addr (target m a) := by
  let s132 := s
  have h132 : Ready e a.preset 132 u s132 := h
  have k132 : Held e s132 := keep
  have b132 : Bank m a 3 s132.mem := bank
  have fit132 : Fits (a.key+24) 8 := by
    have := he.keyFit
    unfold Fits at *
    omega
  have span132 (q : Reference.Address) (hq : Within (a.key+24) 8 q) : Input a q := by
    left; unfold Within at *;omega
  obtain ⟨u136,s136,h136,p132,z132⟩ := load8 h132 (by decide) (by decide)
    6 (by decide) 11 24 (by generalize a.preset = pr; cases pr <;> decide) (decode132 a.preset _ h132.board) (a.key+24) fit132 (by have := he.keyAligned;omega)
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q (Or.inr (span132 q hq)))
    (by rw [g11];exact (BitVec.ofNat_add (a.key) 24).symm)
  have x132 : s136.reg 6 = addr (u64At m (a.key+24)) :=
    z132.value.trans (congrArg addr (show readLE s132.mem (a.key+24) 8 = u64At m (a.key+24) from (b132.input he fit132 span132)))
  have m132 := z132.mem
  have k136 := k132.put z132 (by unfold Guard;decide)
  have b136 : Bank m a 3 s136.mem := by rw [m132]; exact b132
  obtain ⟨u140,s140,h140,p136,r136,wr136⟩ := storeOutput ha h136 (by decide) (by decide)
    6 5 24 (by generalize a.preset = pr; cases pr <;> decide) (decode136 a.preset _ h136.board)
    (fit he b136.ready (off:=24) (n:=8) (by decide)) (aligned he 24 (by decide)) (by rw [z132.other 5 (by decide),g5];exact (BitVec.ofNat_add (target m a) 24).symm)
    (output he b136.ready (by decide)) (x:=u64At m (a.key+24)) x132 (ComputeForkVersion.u64At_lt _ _)
  have k140 : Held e s140 := fun d hd ne => (r136 _).trans (k136 d hd ne)
  have b140 := record b136 he (by decide) wr136
  have fit140 : Fits (a.key+32) 8 := by
    have := he.keyFit
    unfold Fits at *
    omega
  have span140 (q : Reference.Address) (hq : Within (a.key+32) 8 q) : Input a q := by
    left; unfold Within at *;omega
  obtain ⟨u144,s144,h144,p140,z140⟩ := load8 h140 (by decide) (by decide)
    6 (by decide) 11 32 (by generalize a.preset = pr; cases pr <;> decide) (decode140 a.preset _ h140.board) (a.key+32) fit140 (by have := he.keyAligned;omega)
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q (Or.inr (span140 q hq)))
    (by rw [r136 11,z132.other 11 (by decide),g11];exact (BitVec.ofNat_add (a.key) 32).symm)
  have x140 : s144.reg 6 = addr (u64At m (a.key+32)) :=
    z140.value.trans (congrArg addr (show readLE s140.mem (a.key+32) 8 = u64At m (a.key+32) from (b140.input he fit140 span140)))
  have m140 := z140.mem
  have k144 := k140.put z140 (by unfold Guard;decide)
  have b144 : Bank m a 4 s144.mem := by rw [m140]; exact b140
  obtain ⟨u148,s148,h148,p144,r144,wr144⟩ := storeOutput ha h144 (by decide) (by decide)
    6 5 32 (by generalize a.preset = pr; cases pr <;> decide) (decode144 a.preset _ h144.board)
    (fit he b144.ready (off:=32) (n:=8) (by decide)) (aligned he 32 (by decide)) (by rw [z140.other 5 (by decide),r136 5,z132.other 5 (by decide),g5];exact (BitVec.ofNat_add (target m a) 32).symm)
    (output he b144.ready (by decide)) (x:=u64At m (a.key+32)) x140 (ComputeForkVersion.u64At_lt _ _)
  have k148 : Held e s148 := fun d hd ne => (r144 _).trans (k144 d hd ne)
  have b148 := record b144 he (by decide) wr144
  have fit148 : Fits (a.key+40) 8 := by
    have := he.keyFit
    unfold Fits at *
    omega
  have span148 (q : Reference.Address) (hq : Within (a.key+40) 8 q) : Input a q := by
    left; unfold Within at *;omega
  obtain ⟨u152,s152,h152,p148,z148⟩ := load8 h148 (by decide) (by decide)
    6 (by decide) 11 40 (by generalize a.preset = pr; cases pr <;> decide) (decode148 a.preset _ h148.board) (a.key+40) fit148 (by have := he.keyAligned;omega)
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q (Or.inr (span148 q hq)))
    (by rw [r144 11,z140.other 11 (by decide),r136 11,z132.other 11 (by decide),g11];exact (BitVec.ofNat_add (a.key) 40).symm)
  have x148 : s152.reg 6 = addr (u64At m (a.key+40)) :=
    z148.value.trans (congrArg addr (show readLE s148.mem (a.key+40) 8 = u64At m (a.key+40) from (b148.input he fit148 span148)))
  have m148 := z148.mem
  have k152 := k148.put z148 (by unfold Guard;decide)
  have b152 : Bank m a 5 s152.mem := by rw [m148]; exact b148
  obtain ⟨u156,s156,h156,p152,r152,wr152⟩ := storeOutput ha h152 (by decide) (by decide)
    6 5 40 (by generalize a.preset = pr; cases pr <;> decide) (decode152 a.preset _ h152.board)
    (fit he b152.ready (off:=40) (n:=8) (by decide)) (aligned he 40 (by decide)) (by rw [z148.other 5 (by decide),r144 5,z140.other 5 (by decide),r136 5,z132.other 5 (by decide),g5];exact (BitVec.ofNat_add (target m a) 40).symm)
    (output he b152.ready (by decide)) (x:=u64At m (a.key+40)) x148 (ComputeForkVersion.u64At_lt _ _)
  have k156 : Held e s156 := fun d hd ne => (r152 _).trans (k152 d hd ne)
  have b156 := record b152 he (by decide) wr152
  exact ⟨_,
    _,
    h156,
    (((((p132.join p136).join p140).join p144).join p148).join p152),
    b156,
    k156,
    (by rw [r152 12, z148.other 12 (by decide), r144 12, z140.other 12 (by decide), r136 12, z132.other 12 (by decide), g12]),
    (by rw [r152 13, z148.other 13 (by decide), r144 13, z140.other 13 (by decide), r136 13, z132.other 13 (by decide), g13]),
    (by rw [r152 14, z148.other 14 (by decide), r144 14, z140.other 14 (by decide), r136 14, z132.other 14 (by decide), g14]),
    (by rw [r152 15, z148.other 15 (by decide), r144 15, z140.other 15 (by decide), r136 15, z132.other 15 (by decide), g15]),
    (by rw [r152 5, z148.other 5 (by decide), r144 5, z140.other 5 (by decide), r136 5, z132.other 5 (by decide), g5])⟩

end Lantern.Proofs.RISCV64.AddBuilderToRegistry
