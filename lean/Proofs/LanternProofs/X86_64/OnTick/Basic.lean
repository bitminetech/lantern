import LanternProofs.X86_64.OnTick.Scalar0
import LanternProofs.X86_64.OnTick.Scalar1
import LanternProofs.X86_64.OnTick.Scalar2
import LanternProofs.X86_64.OnTick.Scalar3
import LanternProofs.X86_64.OnTick.Scalar4
import LanternProofs.X86_64.OnTick.Scalar5
import LanternProofs.X86_64.OnTick.Scalar6

namespace Lantern.Proofs.X86_64.OnTick

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.OnTick
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.OnTick
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


theorem readWord (fit : Fits p 8) {v : Nat} (val : u64At s.mem.read p = v) :
    s.mem.readSize .q (addr p) = addr v := by
  rw [readSize_q_eq_ofNat_u64At _ _ p (fun _ => rfl) fit,val]

theorem Ready.pair (h : Ready e a s i) (pc : t.rip = s.rip + 3#64) (live : t.ms = none)
    (df : t.flags.df = s.flags.df) (mem : t.mem = s.mem)
    (regs : ∀ g, g ≠ .rax → g ≠ .rdx → t.regs.get g = s.regs.get g)
    (slot : sp e i = sp e (i+3)) : Ready e a t (i+3) := by
  refine ⟨?_,live,(regs .rsp (by decide) (by decide)).trans (h.slot.trans slot),?_,df.trans h.df,?_⟩
  · rw [pc,h.pc,BitVec.add_assoc];exact congrArg (origin e + ·) (BitVec.ofNat_add i 3).symm
  · intro g hg
    exact (regs g (by intro he;subst g;simp [sysvCalleeSaved] at hg)
      (by intro he;subst g;simp [sysvCalleeSaved] at hg)).trans (h.kept g hg)
  · unfold Frame;rw [mem];exact h.frame

theorem publish (frame : Frame e a s) (fit : Fits p 8)
    (wr : ∀ q, Within p 8 q → writable a q)
    (lt : n < 2^64) (mem : t.mem = s.mem.writeSize .q (addr p) (addr n)) :
    Frame e a t ∧ HoldsU64 t.mem.read p n ∧ ∀ q, ¬Within p 8 q → t.mem.read q = s.mem.read q := by
  unfold Frame
  rw [mem]
  have same := writeSize_q_unchanged s.mem _ (addr n) fit
  have eq := readLE_write8 s.mem p (addr n) fit
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt lt] at eq
  exact ⟨fun q nw => (same q (fun z => nw (wr q z))).trans (frame q nw),⟨lt,eq⟩,same⟩

end Lantern.Proofs.X86_64.OnTick
