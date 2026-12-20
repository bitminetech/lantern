import LanternProofs.X86_64.StorePrune.Backend
import LanternProofs.StorePrune.Access

namespace Lantern.Proofs.X86_64.StorePrune

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.StorePrune
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000



open lantern_get_seed (fnAccessList fnAccessOf span_iff)
open Lantern.Reference.GetCommitteeCountPerSlot (Stored sameRead Before)
open lantern_get_seed (fnAccessList fnAccessOf span_iff)
variable {e : Setup} {a : Args} {m : Lantern.Reference.Memory} {s t b : Cpu} {i j p n : Nat}

set_option linter.unusedSimpArgs false
theorem Ready.change (h : Ready e i s)
    (pc : t.rip = s.rip + addr n) (live : t.ms = none)
    (df : t.flags.df = s.flags.df) (mem : t.mem = s.mem)
    (sp : t.regs.get .rsp = s.regs.get .rsp) : Ready e (i+n) t := by
  refine ⟨?_,live,df.trans h.df,?_,?_⟩
  · rw [pc,h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  · unfold shallow;rw [sp];exact h.depth
  · rw [mem];exact h.stable

theorem jumpCond (ha : Admitted e m a) (h : Ready e i s)
    (cc : Cc) (d : Val) (hi : instrAt e.pr i = some ⟨.jcc cc d,n⟩)
    (len : i < 436 ∧ i+n ≤ 436) (tj : j < 436)
    (dest : addr i + addr n + d = addr j) (flag : Prop) [Decidable flag]
    (test : Cc.eval cc s.flags = true ↔ flag) :
    ∃ t, Ready e (if flag then j else i+n) t ∧
      Segment e s t [entry e i ⟨.jcc cc d,n⟩] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr n + d = origin e + addr j := by
    rw [h.pc,BitVec.add_assoc,BitVec.add_assoc,← BitVec.add_assoc (addr i),dest]
  have fall : s.rip + addr n = origin e + addr (i+n) := by
    rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have can : canonical (s.rip + addr n + d) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (h.loaded ha) j (by rw [bodySize];exact tj)
  generalize ht : step ⟨.jcc cc d,n⟩ s = t
  have path := single ha h _ hi len ⟨rfl,rfl⟩ ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then j else i+n)} := by
    rw [← ht,step_jcc cc _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval cc s.flags then s.rip + addr n + d else s.rip + addr n) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  exact ⟨rfl,h.live,h.df,h.depth,h.stable⟩

theorem readWord (fit : Fits p 8) {v : Nat} (val : u64At s.mem.read p = v) :
    s.mem.readSize .q (addr p) = addr v := by
  rw [readSize_q_eq_ofNat_u64At _ _ p (fun _ => rfl) fit,val]


theorem readAllowed (h : Read a p) : Permitted e a ⟨false,addr p,8⟩ :=
  readPerm h.fit h.inside
theorem writeAllowed (h : Write a p) : Permitted e a ⟨true,addr p,8⟩ :=
  writePerm h.fit h.valid

end Lantern.Proofs.X86_64.StorePrune
