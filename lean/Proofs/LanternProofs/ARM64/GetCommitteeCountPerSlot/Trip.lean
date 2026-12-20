import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.ARM64.GetCommitteeCountPerSlot.Launch

import LanternProofs.GetCommitteeCountPerSlot.Entries
import LanternProofs.ARM64.ActivationChurn.Witness
import LanternProofs.ARM64.lantern_compute_fork_data_root.Equal

namespace Lantern.Proofs.ARM64.GetCommitteeCountPerSlot

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Contract
open Lantern.Reference
open Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot (r get put load movZ regOp retInst event immOp)
open Lantern.ARM64.ForkDataRoot (field store)
open Lantern.Models.ARM64.lantern_get_committee_count_per_slot

set_option maxRecDepth 16000
set_option maxHeartbeats 7000000


open Lantern.ARM64.ForkDataRoot (Stable)
open Lantern.Proofs.ARM64.lantern_app_store_slot (getPutSame getPutOther getNext getPc)
variable {e : Setup} {a : Args} {m : Lantern.Reference.Memory} {s t u : State} {i j p n : Nat}


set_option maxHeartbeats 9000000
attribute [local irreducible] count seed answer total stride


structure Preserved (e : Setup) (s f : State) : Prop where
  sp : f.sp = addr (frame e)
  keep : ∀ k, 19 ≤ k → k ≤ 29 → get f k = get s k
  x18 : get f 18 = get s 18

abbrev seedPC (e : Setup) := (seedSite e.pr / 4)
def seedLog (e : Setup) (tr : List Event) := branchEvent e (seedPC e) e.layout.seed :: tr

structure SeedVisit (e : Setup) (m : Lantern.Reference.Memory) (a : Args)
    (t : State) (f : State) (tr : List Event) : Prop where
  before : Before (stack e.env) m t.mem.read8
  receipt : SeedReceipt e a t f tr
  link : get t 30 = atPC e (seedPC e+1)
  input : u32At t.mem.read8 (area e+32) = 1

theorem runSeed (ha : Admitted e m a) (he : Entry m a)
    (h : Ready e (seedPC e) s) (sp : s.sp = addr (frame e))
    (before : Before (stack e.env) m s.mem.read8)
    (a0 : get s 0 = addr (a.state))
    (a1 : get s 1 = addr (a.epoch))
    (a2 : get s 2 = addr (area e+32))
    (a3 : get s 3 = addr (area e))
    (domain : u32At s.mem.read8 (area e+32) = 1) :
    ∃ (t : State) (f : State) (tr : List Event),
      Segment e s f (seedLog e tr) ∧ Ready e (seedPC e+1) f ∧
      Before (stack e.env) m f.mem.read8 ∧ Saved e s f ∧ Preserved e s f ∧
      SeedVisit e m a t f tr ∧
      (((get f 0).toNat = 0 ∧ Digest m f.mem.read8 a (area e)) ∨
        ((get f 0).toNat = Status.INVALID_OVERFLOW ∧ seed m a = .error (.arith .overflow))) := by
  have dest : atPC e (seedPC e) + ((imm (deltas e.layout e.pr).seed).signExtend 64 <<< 2) =
      e.layout.seed := by
    rw [atPC,show 4*seedPC e = seedSite e.pr by unfold seedPC seedSite;cases e.pr <;> rfl]
    exact seedTarget _ _ ha.targets
  obtain ⟨t,c,pc,back,mem,regs,call⟩ := launch ha h
    (by unfold seedPC seedSite;cases e.pr <;> decide) sp _ _ (by
      unfold inst opAt seedPC seedSite
      simp (config := {decide := true}) only [keySite,findSite,invoke]
      cases e.pr <;> rfl) dest
  have orig : Before (stack e.env) m t.mem.read8 := by rw [mem];exact before
  have inputs : Registers (seedEnv e.layout e.pr t).toEnv (GetSeed.argsList (seedArgs a (area e))) := by
    intro j hj
    change j < 4 at hj
    have values : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases values with rfl|rfl|rfl|rfl
    · exact (regs 0 (by decide)).trans a0
    · exact (regs 1 (by decide)).trans a1
    · exact (regs 2 (by decide)).trans a2
    · exact (regs 3 (by decide)).trans a3
  obtain ⟨f,tr,w,ready,final,saved,ret,recorded,res⟩ := invokeSeed ha he orig c pc back inputs
    (by rw [mem];exact domain)
  refine ⟨t,f,tr,?_,ready,final,?_,?_,⟨orig,recorded,back,(by rw [mem];exact domain)⟩,res⟩
  · exact call w
  · unfold Saved at saved ⊢;rw [mem] at saved;exact saved
  · exact ⟨ret.2.1.trans c.sp,fun k lo hi => (ret.2.2.1 k lo hi).trans (regs k (by omega)),
      ret.2.2.2.trans (regs 18 (by decide))⟩

abbrev keyPC (e : Setup) := (keySite e.pr / 4)
def keyLog (e : Setup) (tr : List Event) := branchEvent e (keyPC e) e.layout.key :: tr

structure KeyVisit (e : Setup) (m : Lantern.Reference.Memory) (a : Args)
    (t : State) (f : State) (tr : List Event) : Prop where
  before : Before (stack e.env) m t.mem.read8
  receipt : KeyReceipt e m a t f tr
  link : get t 30 = atPC e (keyPC e+1)
  input : Digest m t.mem.read8 a (area e)

theorem runKey (ha : Admitted e m a) (he : Entry m a)
    (h : Ready e (keyPC e) s) (sp : s.sp = addr (frame e))
    (before : Before (stack e.env) m s.mem.read8)
    (a0 : get s 0 = addr (a.state))
    (a1 : get s 1 = addr (a.epoch))
    (a2 : get s 2 = addr (area e))
    (d : Digest m s.mem.read8 a (area e)) :
    ∃ (t : State) (f : State) (tr : List Event),
      Segment e s f (keyLog e tr) ∧ Ready e (keyPC e+1) f ∧
      Before (stack e.env) m f.mem.read8 ∧ Saved e s f ∧ Preserved e s f ∧
      KeyVisit e m a t f tr ∧
      ((get f 0).toNat = 0 ∧ Key m f.mem.read8 a (area e)) := by
  have dest : atPC e (keyPC e) + ((imm (deltas e.layout e.pr).key).signExtend 64 <<< 2) =
      e.layout.key := by
    rw [atPC,show 4*keyPC e = keySite e.pr by unfold keyPC keySite;cases e.pr <;> rfl]
    exact keyTarget _ _ ha.targets
  obtain ⟨t,c,pc,back,mem,regs,call⟩ := launch ha h
    (by unfold keyPC keySite;cases e.pr <;> decide) sp _ _ (by
      unfold inst opAt keyPC keySite
      simp (config := {decide := true}) only [seedSite,findSite,invoke]
      cases e.pr <;> rfl) dest
  have orig : Before (stack e.env) m t.mem.read8 := by rw [mem];exact before
  have inputs : Registers (keyEnv e.layout e.pr t) (CommitteeKey.argsList (keyArgs m a (area e))) := by
    intro j hj
    change j < 3 at hj
    have values : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases values with rfl|rfl|rfl
    · exact (regs 0 (by decide)).trans a0
    · exact (regs 1 (by decide)).trans a1
    · exact (regs 2 (by decide)).trans a2
  obtain ⟨f,tr,w,ready,final,saved,ret,recorded,res⟩ := invokeKey ha he orig c pc back inputs
    (by rw [mem];exact d)
  refine ⟨t,f,tr,?_,ready,final,?_,?_,⟨orig,recorded,back,(by rw [mem];exact d)⟩,res⟩
  · exact call w
  · unfold Saved at saved ⊢;rw [mem] at saved;exact saved
  · exact ⟨ret.2.1.trans c.sp,fun k lo hi => (ret.2.2.1 k lo hi).trans (regs k (by omega)),
      ret.2.2.2.trans (regs 18 (by decide))⟩

abbrev findPC (e : Setup) := (findSite e.pr / 4)
def findLog (e : Setup) (tr : List Event) := branchEvent e (findPC e) e.layout.find :: tr

structure FindVisit (e : Setup) (m : Lantern.Reference.Memory) (a : Args)
    (t : State) (f : State) (tr : List Event) : Prop where
  before : Before (stack e.env) m t.mem.read8
  receipt : FindReceipt e a t f tr
  link : get t 30 = atPC e (findPC e+1)
  input : Query m t.mem.read8 a (area e+96)

theorem runFind (ha : Admitted e m a) (he : Entry m a)
    (h : Ready e (findPC e) s) (sp : s.sp = addr (frame e))
    (before : Before (stack e.env) m s.mem.read8)
    (a0 : get s 0 = addr (a.cache+24))
    (a1 : get s 1 = addr (area e+96))
    (a2 : get s 2 = addr (area e+224))
    (present : a.cache ≠ 0) (query : Query m s.mem.read8 a (area e+96))
    (pointer : u64At s.mem.read8 (area e+232) = a.cache+24) :
    ∃ (t : State) (f : State) (tr : List Event),
      Segment e s f (findLog e tr) ∧ Ready e (findPC e+1) f ∧
      Before (stack e.env) m f.mem.read8 ∧ Saved e s f ∧ Preserved e s f ∧
      FindVisit e m a t f tr ∧
      ((get f 0).toNat = 0 ∧ Selection m f.mem.read8 a (area e) (CommitteeFind.ref t.mem.read8 (probe a (area e+96)))) := by
  have dest : atPC e (findPC e) + ((imm (deltas e.layout e.pr).find).signExtend 64 <<< 2) =
      e.layout.find := by
    rw [atPC,show 4*findPC e = findSite e.pr by unfold findPC findSite;cases e.pr <;> rfl]
    exact findTarget _ _ ha.targets
  obtain ⟨t,c,pc,back,mem,regs,call⟩ := launch ha h
    (by unfold findPC findSite;cases e.pr <;> decide) sp _ _ (by
      unfold inst opAt findPC findSite
      simp (config := {decide := true}) only [seedSite,keySite,invoke]
      cases e.pr <;> rfl) dest
  have orig : Before (stack e.env) m t.mem.read8 := by rw [mem];exact before
  have inputs : Registers (findEnv e.layout t) (CommitteeFind.argsList (probe a (area e+96))) := by
    intro j hj
    change j < 3 at hj
    have values : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases values with rfl|rfl|rfl
    · exact (regs 0 (by decide)).trans a0
    · exact (regs 1 (by decide)).trans a1
    · exact (regs 2 (by decide)).trans a2
  obtain ⟨f,tr,w,ready,final,saved,ret,recorded,res⟩ := invokeFind ha he orig c pc back inputs
    present (by rw [mem];exact query) (by rw [mem];exact pointer)
  refine ⟨t,f,tr,?_,ready,final,?_,?_,⟨orig,recorded,back,(by rw [mem];exact query)⟩,res⟩
  · exact call w
  · unfold Saved at saved ⊢;rw [mem] at saved;exact saved
  · exact ⟨ret.2.1.trans c.sp,fun k lo hi => (ret.2.2.1 k lo hi).trans (regs k (by omega)),
      ret.2.2.2.trans (regs 18 (by decide))⟩

end Lantern.Proofs.ARM64.GetCommitteeCountPerSlot
