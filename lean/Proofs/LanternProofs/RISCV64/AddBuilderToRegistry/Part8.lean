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

def log8 (e : Env) (m : Lantern.Reference.Memory) (a : Args) := [
    rwEvent e 328 false (a.amount+0) 8,
    rwEvent e 332 true (target m a+72) 8]

theorem run8 (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a.preset 328 u s) (bank : Bank m a 28 s.mem)
    (keep : Held e s)
    (g14 : s.reg 14 = addr (a.amount))
    (g15 : s.reg 15 = addr (a.slot))
    (g5 : s.reg 5 = addr (target m a)) :
    ∃ v t, Ready e a.preset 336 v t ∧
      Segment e u s v t (log8 e m a) ∧
      Bank m a 29 t.mem ∧
      Held e t ∧
      t.reg 15 = addr (a.slot) ∧
      t.reg 5 = addr (target m a) := by
  let s328 := s
  have h328 : Ready e a.preset 328 u s328 := h
  have k328 : Held e s328 := keep
  have b328 : Bank m a 28 s328.mem := bank
  have fit328 : Fits (a.amount+0) 8 := by
    have := he.amountFit
    unfold Fits at *
    omega
  have span328 (q : Reference.Address) (hq : Within (a.amount+0) 8 q) : Input a q := by
    right; right; right; left; unfold Within at *;omega
  obtain ⟨u332,s332,h332,p328,z328⟩ := load8 h328 (by decide) (by decide)
    6 (by decide) 14 0 (by generalize a.preset = pr; cases pr <;> decide) (decode328 a.preset _ h328.board) (a.amount+0) fit328 (by have := he.amountAligned;omega)
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q (Or.inr (span328 q hq)))
    (by rw [g14];exact BitVec.add_zero _)
  have x328 : s332.reg 6 = addr (u64At m (a.amount+0)) :=
    z328.value.trans (congrArg addr (show readLE s328.mem (a.amount+0) 8 = u64At m (a.amount+0) from (b328.input he fit328 span328)))
  have m328 := z328.mem
  have k332 := k328.put z328 (by unfold Guard;decide)
  have b332 : Bank m a 28 s332.mem := by rw [m328]; exact b328
  obtain ⟨u336,s336,h336,p332,r332,wr332⟩ := storeOutput ha h332 (by decide) (by decide)
    6 5 72 (by generalize a.preset = pr; cases pr <;> decide) (decode332 a.preset _ h332.board)
    (fit he b332.ready (off:=72) (n:=8) (by decide)) (aligned he 72 (by decide)) (by rw [z328.other 5 (by decide),g5];exact (BitVec.ofNat_add (target m a) 72).symm)
    (output he b332.ready (by decide)) (x:=u64At m (a.amount+0)) x328 (ComputeForkVersion.u64At_lt _ _)
  have k336 : Held e s336 := fun d hd ne => (r332 _).trans (k332 d hd ne)
  have b336 := record b332 he (by decide) wr332
  exact ⟨_,
    _,
    h336,
    (p328.join p332),
    b336,
    k336,
    (by rw [r332 15, z328.other 15 (by decide), g15]),
    (by rw [r332 5, z328.other 5 (by decide), g5])⟩

end Lantern.Proofs.RISCV64.AddBuilderToRegistry
