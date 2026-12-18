import LanternProofs.X86_64.EarlierConsolidation.Pre

namespace Lantern.Proofs.X86_64.EarlierConsolidation

open X86
open Lantern.Proofs.X86_64.BalanceChurn (bytesLoaded_of_agree val_sub_48_aligned val_sub_toNat_lt)
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.EarlierConsolidation
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem


variable {e d viewer : Contract.Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : Cpu}


theorem inputEq (v : Valid e m a) (ent : Entry m a) (pre : Pre e viewer a l s) :
    Lantern.Reference.ActivationCall.Inputs .balance m s.mem.read a :=
  Lantern.Reference.ActivationCall.inputs ent.toEntry fun p hp =>
    ((pre.outside p (fun u => (v.stackApart p u).2.1 (.inl hp))).trans (v.memory p)).symm

theorem transport (h : Layout e a l) (v : Valid e m a) (pre : Pre e viewer a l s) :
    (child e l s).loaded s.mem := by
  have hl := v.loaded
  rw [h.loaded] at hl
  obtain ⟨body,hc,h1,h3⟩ := hl.2
  obtain ⟨_,_,_,_,_,_,_,p1,p3,_⟩ := h.nested.link
  refine ⟨bytesLoaded_of_agree body ?_,bytesLoaded_of_agree hc ?_,bytesLoaded_of_agree h1 ?_,?_⟩
  · intro i
    apply pre.outside
    intro st
    apply (h.perm _ ?_).2.2 (v.stackPerm _ st).2
    exact offset_lt (by decide) (Nat.lt_of_lt_of_eq i.isLt (Lantern.Proofs.X86_64.BalanceChurn.linkedBytes_size _ _))
  · intro i
    apply pre.outside
    intro st
    apply (h.nested.perm _ ?_).2.2 (v.stackPerm _ st).2
    exact offset_lt (by decide) (Nat.lt_of_lt_of_eq i.isLt (lantern_get_total_active_balance.linkedBytes_size _ _))
  · intro i
    apply pre.outside
    intro st
    apply (p1 _ ?_).2.2 (v.stackPerm _ st).2
    exact offset_lt (by decide) i.isLt
  · intro i hi
    apply Eq.trans _ (h3 i hi)
    apply pre.outside
    intro st
    apply (p3 _ ?_).2.2 (v.stackPerm _ st).2
    exact offset_lt (by rw [lantern_get_total_active_balance.c3Bytes_size]; decide) hi

theorem noTmp (h : Layout e a l) (v : Valid e m a) (pre : Pre e viewer a l s)
    (p : Val) (hp : stack (child e l s) p) : ¬Within (tmp e) 8 p := by
  have ht := (childStack h v pre.sp p hp).2
  unfold Within tmp
  rw [slotNat h v _ (by decide)]
  omega

theorem enter (h : Layout e a l) (v : Valid e m a) (ent : Entry m a)
    (pre : Pre e viewer a l s) :
    Admissible (Lantern.Reference.BalanceChurn.argsList (args e a)) (Lantern.Reference.BalanceChurn.readable .balance s.mem.read (args e a))
      (Within (tmp e) 8) (child e l s) s.mem.read := by
  have inp := inputEq v ent pre
  have r := room h v
  have sub := childStack h v pre.sp
  have sep : ∀ p, stack e p → ¬code (child e l s) p :=
    fun p hp q => (h.perm p q).2.2 (v.stackPerm _ hp).2
  refine {
    valid := trivial
    loaded := transport h v pre
    live := pre.live
    pc := by simp [child,pre.pc]
    memory := fun _ => rfl
    argCount := by simp [Lantern.Reference.BalanceChurn.argsList]
    argFit := ?_
    argValues := ?_
    direction := pre.df
    aligned := ?_
    stackFits := ?_
    returnCanonical := ?_
    stackApart := fun p hp => ⟨sep p (sub p hp).1,
      fun rd => (v.stackApart p (sub p hp).1).2.1 (.inl ((inp.readable_iff _ _).mp rd)),
      noTmp h v pre p hp⟩
    dataApart := fun p hp => sep p (slotIn h v 24 (by decide) p hp)
    codePerm := fun p hp => ⟨(h.perm p hp).1,(h.perm p hp).2.1⟩
    stackPerm := fun p hp => v.stackPerm p (sub p hp).1
    readPerm := fun p hp => v.readPerm p (.inl ((inp.readable_iff _ _).mp hp))
    writePerm := fun p hp => v.stackPerm p (slotIn h v 24 (by decide) p hp) }
  · intro z hz
    change z ∈ [a.state,a.config,a.scratch,tmp e] at hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    · exact v.argFit _ (by simp [argsList,BalanceChurn.argsList,Lantern.Reference.BalanceChurn.argsList])
    · exact v.argFit _ (by simp [argsList,BalanceChurn.argsList,Lantern.Reference.BalanceChurn.argsList])
    · exact v.argFit _ (by simp [argsList,BalanceChurn.argsList,Lantern.Reference.BalanceChurn.argsList])
    · exact BitVec.isLt _
  · intro i hi
    change i < 4 at hi
    match i with
    | 0 => exact pre.state
    | 1 => exact pre.config
    | 2 => exact pre.scratch
    | 3 => exact pre.dest
    | n + 4 => omega
  · change (s.regs.get .rsp).toNat % 16 = 8
    rw [pre.sp]
    exact val_sub_48_aligned _ (by omega) v.aligned
  · change 168 ≤ (s.regs.get .rsp).toNat + 8 ∧ (s.regs.get .rsp).toNat + 8 ≤ 2^64
    rw [pre.sp]
    rw [val_sub_toNat_lt (by omega) (by omega)]; omega
  · change canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
    rw [pre.sp,pre.ret]
    exact bytesLoaded_canonical_at (loadParent h v (mem := e.cpu.mem) (fun _ _ => rfl)) 23
      (by rw [linkedBytes_size]; decide)


theorem nestedLayout (h : Layout e a l) (v : Valid e m a) (pre : Pre e viewer a l s) :
    Lantern.Proofs.X86_64.BalanceChurn.Layout .balance (child e l s) (args e a) l.chain := by
  have d := h.nested
  refine ⟨d.preset,rfl,rfl,rfl,rfl,d.link,d.reach,d.name,d.canon,d.perm,d.disjoint,rfl,rfl,?_,h.state,h.scratch⟩
  intro p arg st
  have sub := (childStack h v pre.sp p st).1
  rcases arg with (state|scratch|out)|cfg
  · exact h.separate p (.inl (.inl state)) sub
  · exact h.separate p (.inl (.inr (.inl scratch))) sub
  · exact noTmp h v pre p st out
  · exact h.separate p (.inr cfg) sub

end Lantern.Proofs.X86_64.EarlierConsolidation
