import LanternProofs.GetCommitteeCountPerSlot.Draft
import LanternProofs.X86_64.GetCommitteeCountPerSlot.Lookup
import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.X86_64.GetCommitteeCountPerSlot.Trip

import LanternProofs.X86_64.ActivationChurn.Witness

namespace Lantern.Proofs.X86_64.GetCommitteeCountPerSlot

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000


open lantern_get_seed (fnAccessList fnAccessOf span_iff)
variable {e : Setup} {a : Args} {m : Lantern.Reference.Memory} {s t b : Cpu} {i j p n : Nat}


theorem stackFit (ha : Admitted e m a) (_lo : frame e ≤ p) (hi : p+n ≤ frame e+336) : Fits p n := by
  have := frameFit ha
  unfold Fits at *;omega

theorem stacked (ha : Admitted e m a) (lo : frame e ≤ p) (hi : p+n ≤ frame e+336) :
    ∀ z, Within p n z → stack e.env z := by
  intro z hz
  apply inFrame ha
  unfold Within at *;omega

theorem frameSafe (ha : Admitted e m a) (lo : frame e ≤ p) (hi : p+n ≤ frame e+336) :
    ∀ z, Within p n z → ¬code e.env z :=
  fun z hz => (ha.entry.stackApart z (stacked ha lo hi z hz)).1

theorem retain (ha : Admitted e m a) {v : Nat} {b : Lantern.Reference.Memory}
    (prev : Before (stack e.env) m b)
    (sv : SameBytes s.mem.read b (frame e+280) 56) (w : Stored b t.mem.read p n v)
    (lo : area e ≤ p) (hi : p+n ≤ area e+240) :
    Before (stack e.env) m t.mem.read ∧ Saved e s t := by
  have sz := frameFit ha
  have unchanged := w.kept (i := frame e+280) (j := 56) (by unfold Fits at *;omega)
    (by unfold area at lo hi;unfold Apart;omega)
  refine ⟨w.before prev (stacked ha (by unfold area at lo;omega) (by unfold area at hi;omega)),
    fun j hj => (unchanged j hj).trans (sv j hj)⟩


theorem keepWrite {k : Nat} (h : Ready e i s) (w : Stored s.mem.read t.mem.read p n j)
    (safe : ∀ z, Within p n z → ¬code e.env z)
    (pc : t.rip = s.rip + addr k) (live : t.ms = none)
    (df : t.flags.df = s.flags.df) (sp : t.regs.get .rsp = s.regs.get .rsp) :
    Ready e (i+k) t := by
  refine ⟨?_,live,df.trans h.df,?_,fun z hz =>
    (w.away _ (fun hp => safe _ hp hz)).trans (h.stable z hz)⟩
  · rw [pc,h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  · unfold shallow;rw [sp];exact h.depth

theorem wroteQ {b c : X86.Mem} (fit : Fits p 8)
    (lt : n < 2^64) (mem : c = b.writeSize .q (addr p) (addr n)) :
    Stored b.read c.read p 8 n := by
  subst c
  exact ⟨(readLE_write8 b p (addr n) fit).trans (Nat.mod_eq_of_lt lt),
    writeSize_q_unchanged b _ (addr n) fit⟩

theorem wroteD {b c : X86.Mem} (fit : Fits p 4)
    (mem : c = b.writeSize .d (addr p) (addr 1)) :
    Stored b.read c.read p 4 1 := by
  subst c
  exact ⟨(readLE_writeN b p 4 (addr 1) fit (by decide)).trans (by decide),
    writeN_read_outside_within b (addr 1) 4 p fit⟩


end Lantern.Proofs.X86_64.GetCommitteeCountPerSlot
