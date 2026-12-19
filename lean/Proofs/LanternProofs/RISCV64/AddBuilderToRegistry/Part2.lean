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

def log2 (e : Env) (m : Lantern.Reference.Memory) (a : Args) := [
    rwEvent e 156 false (a.version+0) 1,
    rwEvent e 160 true (target m a+48) 8,
    rwEvent e 164 true (target m a+64) 8]

theorem run2 (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a.preset 156 u s) (bank : Bank m a 6 s.mem)
    (keep : Held e s)
    (g12 : s.reg 12 = addr (a.version))
    (g13 : s.reg 13 = addr (a.recipient))
    (g14 : s.reg 14 = addr (a.amount))
    (g15 : s.reg 15 = addr (a.slot))
    (g5 : s.reg 5 = addr (target m a)) :
    ∃ v t, Ready e a.preset 168 v t ∧
      Segment e u s v t (log2 e m a) ∧
      Bank m a 8 t.mem ∧
      Held e t ∧
      t.reg 13 = addr (a.recipient) ∧
      t.reg 14 = addr (a.amount) ∧
      t.reg 15 = addr (a.slot) ∧
      t.reg 5 = addr (target m a) := by
  let s156 := s
  have h156 : Ready e a.preset 156 u s156 := h
  have k156 : Held e s156 := keep
  have b156 : Bank m a 6 s156.mem := bank
  have fit156 : Fits (a.version+0) 1 := by
    have := he.versionFit
    unfold Fits at *
    omega
  have span156 (q : Reference.Address) (hq : Within (a.version+0) 1 q) : Input a q := by
    right; left; unfold Within at *;omega
  obtain ⟨u160,s160,h160,p156,z156⟩ := load1 h156 (by decide) (by decide)
    6 (by decide) 12 0 (by generalize a.preset = pr; cases pr <;> decide) (decode156 a.preset _ h156.board) (a.version+0) fit156
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q (Or.inr (span156 q hq)))
    (by rw [g12];exact BitVec.add_zero _)
  have x156 : s160.reg 6 = addr (u8At m (a.version+0)) :=
    z156.value.trans (congrArg addr (show readLE s156.mem (a.version+0) 1 = u8At m (a.version+0) from (b156.input he fit156 span156)))
  have m156 := z156.mem
  have k160 := k156.put z156 (by unfold Guard;decide)
  have b160 : Bank m a 6 s160.mem := by rw [m156]; exact b156
  obtain ⟨u164,s164,h164,p160,r160,wr160⟩ := storeOutput ha h160 (by decide) (by decide)
    6 5 48 (by generalize a.preset = pr; cases pr <;> decide) (decode160 a.preset _ h160.board)
    (fit he b160.ready (off:=48) (n:=8) (by decide)) (aligned he 48 (by decide)) (by rw [z156.other 5 (by decide),g5];exact (BitVec.ofNat_add (target m a) 48).symm)
    (output he b160.ready (by decide)) (x:=u8At m (a.version+0)) x156 (Nat.lt_trans (byteBound _ _) (by decide))
  have k164 : Held e s164 := fun d hd ne => (r160 _).trans (k160 d hd ne)
  have b164 := record b160 he (by decide) wr160
  obtain ⟨u168,s168,h168,p164,r164,wr164⟩ := storeOutput ha h164 (by decide) (by decide)
    0 5 64 (by generalize a.preset = pr; cases pr <;> decide) (decode164 a.preset _ h164.board)
    (fit he b164.ready (off:=64) (n:=8) (by decide)) (aligned he 64 (by decide)) (by rw [r160 5,z156.other 5 (by decide),g5];exact (BitVec.ofNat_add (target m a) 64).symm)
    (output he b164.ready (by decide)) (x:=0) (by simp [CPU.reg,addr]) (by decide)
  have k168 : Held e s168 := fun d hd ne => (r164 _).trans (k164 d hd ne)
  have b168 := record b164 he (by decide) wr164
  exact ⟨_,
    _,
    h168,
    ((p156.join p160).join p164),
    b168,
    k168,
    (by rw [r164 13, r160 13, z156.other 13 (by decide), g13]),
    (by rw [r164 14, r160 14, z156.other 14 (by decide), g14]),
    (by rw [r164 15, r160 15, z156.other 15 (by decide), g15]),
    (by rw [r164 5, r160 5, z156.other 5 (by decide), g5])⟩

end Lantern.Proofs.RISCV64.AddBuilderToRegistry
