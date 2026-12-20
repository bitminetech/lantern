import LanternProofs.GetCommitteeCountPerSlot.Space
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.X86_64.GetCommitteeCountPerSlot.Fetch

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



variable {e : Setup} {a : Args} {m b : Lantern.Reference.Memory} {p : Lantern.Reference.Address} {i j n : Nat}

def top (e : Setup) := (e.cpu.regs.get .rsp).toNat + 8
def frame (e : Setup) := top e - 336
def area (e : Setup) := frame e + 32

theorem limits (h : Admitted e m a) :
    1072 ≤ top e ∧ top e ≤ 2^64 ∧ top e % 16 = 0 := by

  have hfit : 1072 ≤ (e.cpu.regs.get .rsp).toNat + 8 ∧ (e.cpu.regs.get .rsp).toNat + 8 ≤ 2^64 :=
    h.entry.stackFits
  have al : (e.cpu.regs.get .rsp).toNat % 16 = 8 := h.entry.aligned
  exact ⟨hfit.1,hfit.2,by unfold top;omega⟩

theorem lowNat (h : Admitted e m a) : (stackLow e.env).toNat = top e - 1072 := by
  obtain ⟨lo,hi,_⟩ := limits h
  change (e.cpu.regs.get .rsp + 8 - (1072 : Val)).toNat = _
  rw [BitVec.toNat_sub,BitVec.toNat_add]
  change (2^64 - 1072 + top e % 2^64) % 2^64 = _
  rw [Nat.add_mod_mod,show 2^64-1072+top e = 2^64+(top e-1072) by omega,
    Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]

theorem stackRange (h : Admitted e m a) :
    stack e.env p ↔ top e - 1072 ≤ p.toNat ∧ p.toNat < top e := by

  obtain ⟨lo,hi,_⟩ := limits h
  change (p - stackLow e.env).toNat < 1072 ↔ _
  rw [lantern_get_seed.span_iff (by rw [lowNat h];omega),lowNat h,Nat.sub_add_cancel lo]

theorem inFrame (h : Admitted e m a) (hp : Within (frame e) 336 p) : stack e.env p := by
  have := limits h
  apply (stackRange h).2
  unfold Within frame at hp
  omega

theorem space (h : Admitted e m a) :
    Space a (stack e.env) (code e.env) (area e) := by
  obtain ⟨lo,hi,al⟩ := limits h
  refine ⟨?_,?_,?_,h.entry.stackApart,h.entry.dataApart⟩
  · unfold area frame;omega
  · unfold Fits area frame;omega
  · intro p hp
    apply inFrame h
    unfold Within area at hp
    unfold Within;omega

theorem room (h : Admitted e m a) (he : Entry m a) : Local a (area e) :=
  (space h).localArea he

theorem frameFit (h : Admitted e m a) : Fits (frame e) 336 := by
  have := limits h
  unfold Fits frame;omega

theorem frameAligned (h : Admitted e m a) : frame e % 16 = 0 := by
  have := limits h
  unfold frame;omega

theorem bodyFit (h : Admitted e m a) : Fits e.layout.entry.toNat (length e.pr) := by
  have fit := h.layout.fit
  have last := h.layout.last
  have sha : Layout.shaSize .x86_64 = 1200 := rfl
  rw [sha] at last
  rw [Layout.entry,Layout.atNat fit (by omega)]
  unfold Fits at *
  omega

theorem bodyInside (h : Admitted e m a) (hp : Within e.layout.entry.toNat (length e.pr) p) :
    code e.env p := by

  apply (lantern_get_seed.span_iff h.layout.fit).2

  exact Layout.within h.layout.fit (by have := h.layout.last;omega) hp


end Lantern.Proofs.X86_64.GetCommitteeCountPerSlot
