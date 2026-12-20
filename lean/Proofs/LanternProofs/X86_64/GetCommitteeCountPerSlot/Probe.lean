import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.X86_64.GetCommitteeCountPerSlot.Assemble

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


attribute [local irreducible] count seed answer total stride payload
set_option maxHeartbeats 8000000

def probeLog (e : Setup) := (startQueryLog e ++ copyLog e) ++ endQueryLog e
def probeAccess (e : Setup) (a : Args) := (startQueryAccess e a ++ copyAccess e) ++ endQueryAccess e a

theorem setupFind (ha : Admitted e m a) (he : Entry m a) (present : a.cache ≠ 0)
    (h : Ready e 144 s) (anch : Anchor e a s)
    (before : Before (stack e.env) m s.mem.read) (key : Key m s.mem.read a (area e)) :
    ∃ t, Ready e (findPC e) t ∧ Segment e s t (probeLog e) (probeAccess e a) ∧
      Anchor e a t ∧ t.regs.get .rdi = addr (a.cache+24) ∧
      t.regs.get .rsi = addr (area e+96) ∧ t.regs.get .rdx = addr (area e+224) ∧
      Before (stack e.env) m t.mem.read ∧ Saved e s t ∧
      Query m t.mem.read a (area e+96) ∧ u64At t.mem.read (area e+232) = a.cache+24 := by
  have hc := he.cache
  rw [ite_eq_right present] at hc
  obtain ⟨s₁,h₁,l₁,left,cache,src,dst,first⟩ := startQuery ha he hc h anch before
  obtain ⟨s₂,h₂,l₂,next,regs⟩ := copyKey ha hc h₁ first src dst
  have right : Anchor e a s₂ := ⟨(regs .rsp (by decide)).trans left.sp,
    (regs .rbx (by decide)).trans left.state,
    (regs .rbp (by decide)).trans left.ep,
    (regs .r15 (by decide)).trans left.cache,
    (regs .r13 (by decide)).trans left.out⟩
  obtain ⟨t,h₃,l₃,post⟩ := endQuery ha hc h₂ right next key
    ((regs .rdi (by decide)).trans cache) ((regs .rcx (by decide)).trans dst)
  exact ⟨t,h₃,(l₁.join l₂).join l₃,post⟩

end Lantern.Proofs.X86_64.GetCommitteeCountPerSlot
