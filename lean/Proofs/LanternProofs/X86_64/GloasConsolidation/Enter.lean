import LanternProofs.X86_64.GloasConsolidation.Pre

namespace Lantern.Proofs.X86_64.GloasConsolidation

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GloasConsolidation
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem


variable {k : Kind} {e d viewer : Contract.Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : Cpu}


theorem inputEq (v : Valid k e m a) (ent : Entry k m a) (pre : Pre e viewer a l s) :
    Lantern.Reference.BalanceCall.Inputs m s.mem.read a.toBalance :=
  Lantern.Reference.BalanceCall.inputs ent.balance fun p hp =>
    ((pre.outside p (fun u => (v.stackApart p u).2.1 (.inl hp))).trans (v.memory p)).symm

theorem transport (h : Layout k e a l) (v : Valid k e m a) (pre : Pre e viewer a l s) :
    (child e l s).loaded s.mem := by
  have hl := v.loaded
  rw [h.loaded] at hl
  obtain ⟨hc,h1,h3⟩ := hl.2
  obtain ⟨_,_,_,_,_,_,_,p1,p3,_⟩ := h.link
  refine ⟨bytesLoaded_of_agree hc ?_,bytesLoaded_of_agree h1 ?_,?_⟩
  · intro i
    apply pre.outside
    intro st
    apply (h.perm _ ?_).2.2 (v.stackPerm _ st).2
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

theorem noTmp (h : Layout k e a l) (v : Valid k e m a) (pre : Pre e viewer a l s)
    (p : Val) (hp : stack (child e l s) p) : ¬Within (tmp e) 8 p := by
  have ht := (childStack h v pre.sp p hp).2
  unfold Within tmp
  rw [slotNat h v _ (by decide)]
  omega

theorem enter (h : Layout k e a l) (v : Valid k e m a) (ent : Entry k m a)
    (pre : Pre e viewer a l s) :
    Admissible (Lantern.Reference.GetTotalActiveBalance.argsList (args e a)) (Lantern.Reference.GetTotalActiveBalance.readable s.mem.read (args e a))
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
    argCount := by simp [Lantern.Reference.GetTotalActiveBalance.argsList]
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
    change z ∈ [a.state,a.scratch,tmp e] at hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl
    · exact v.argFit _ (by simp [argsList,BalanceChurn.argsList])
    · exact v.argFit _ (by simp [argsList,BalanceChurn.argsList])
    · exact BitVec.isLt _
  · intro i hi
    change i < 3 at hi
    match i with
    | 0 => exact pre.state
    | 1 => exact pre.scratch
    | 2 => exact pre.dest
    | n + 3 => omega
  · change (s.regs.get .rsp).toNat % 16 = 8
    rw [pre.sp]
    exact val_sub_48_aligned _ r.1 v.aligned
  · change 120 ≤ (s.regs.get .rsp).toNat + 8 ∧ (s.regs.get .rsp).toNat + 8 ≤ 2^64
    rw [pre.sp]
    exact val_sub_48_stackFits _ r.1 r.2
  · change canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
    rw [pre.sp,pre.ret]
    exact bytesLoaded_canonical_at (loadParent h v (mem := e.cpu.mem) (fun _ _ => rfl)) 26
      (by rw [linkedBytes_size]; decide)

end Lantern.Proofs.X86_64.GloasConsolidation
