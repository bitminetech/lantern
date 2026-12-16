import LanternProofs.X86_64.ProposerReward.Pre

namespace Lantern.Proofs.X86_64.ProposerReward

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetProposerReward
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

set_option linter.unusedSimpArgs false
open BaseReward (rsp slot bytesLoaded_of_agree val_sub_toNat_lt run_append run_mono
  readSize_eq_of_agree readSize_q_writeN_self writeN_q_unchanged Trace obs visible Outside Saved keep
  visibleOne step_mov_store_rsp_disp step_call_rel rootBytes images)
variable {e d viewer : Contract.Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : Cpu}

theorem inputEq (v : Valid e m a) (ent : Entry m a) (pre : Pre e viewer a l s) :
    Same m s.mem.read a :=
  same ent fun p hp =>
    ((pre.outside p (fun u => (v.stackApart p u).2.1 hp)).trans (v.memory p)).symm

theorem transport (h : Layout e a l) (v : Valid e m a) (pre : Pre e viewer a l s) :
    (child e l s).loaded s.mem := by
  have hl := v.loaded
  rw [h.loaded] at hl
  obtain ⟨_,main,⟨hc,h1,h3⟩,root,_⟩ := hl
  have ch := h.chain
  obtain ⟨_,_,_,_,_,_,_,p1,p3,_⟩ := ch.link
  refine ⟨bytesLoaded_of_agree main ?_,⟨bytesLoaded_of_agree hc ?_,bytesLoaded_of_agree h1 ?_,?_⟩,
    bytesLoaded_of_agree root ?_,fun bad => by rw [h.fork] at bad; contradiction⟩
  · intro i
    apply pre.outside
    intro st
    apply (h.perm _ ?_).2.2 (v.stackPerm _ st).2
    apply offset_lt (by decide)
    refine Nat.lt_of_lt_of_eq i.isLt ?_
    rw [ValidatorReward.linkedBytes_size,h.fork];rfl
  · intro i
    apply pre.outside
    intro st
    apply (ch.perm _ ?_).2.2 (v.stackPerm _ st).2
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

  · intro i
    apply pre.outside
    intro st
    apply (ch.rootPerm _ ?_).2.2 (v.stackPerm _ st).2
    exact offset_lt (by decide) i.isLt

variable {c : Contract.Env}

theorem sizeBound (h : Layout e a l) (v : Valid e m a) : 208 + 8 ≤ (rsp e).toNat + 8 := by
  rw [← h.bound];exact v.stackFits.1

theorem subStack (h : Layout e a l) (v : Valid e m a) (pre : Pre e viewer a l c.cpu)
    (lim : 24 + c.bound = 208) (p : Val) (hp : stack c p) :
    stack e p ∧ p.toNat < (rsp e).toNat - 24 := by
  have r := room h v
  have := sizeBound h v
  have eq : stackLow c = rsp e - addr (208) := by
    rw [stackLow,pre.sp,callAddr]
    rw [show c.bound = 184 by omega]
    unfold addr;bv_omega
  unfold stack at hp
  rw [eq,BitVec.toNat_sub,val_sub_toNat_lt (by omega) (by omega)] at hp
  rw [stackIff h v]
  unfold Within
  have := p.isLt
  omega

theorem enter (h : Layout e a l) (v : Valid e m a) (ent : Entry m a)
    (pre : Pre e viewer a l c.cpu) (lim : 24 + c.bound = 208)
    (base : c.base = l.target) (entry : c.entryOffset = 0) (valid : c.valid)
    (load : c.loaded c.cpu.mem) (auth : c.authority = e.authority)
    (perm : ∀ p, Contract.code c p → e.authority.readable p ∧ e.authority.executable p ∧ ¬e.authority.writable p) :
    Admissible (GetBaseReward.argsList (args e a)) (GetBaseReward.readable c.cpu.mem.read (args e a))
      (Within (tmp e) 8) c c.cpu.mem.read := by
  have inp := inputEq v ent pre
  have r := room h v
  have sub := subStack (c:=c) h v pre lim
  have sep : ∀ p, stack e p → ¬Contract.code c p :=
    fun p hp q => (perm p q).2.2 (v.stackPerm _ hp).2
  have ts := slotIn h v 16 (by omega)
  have noTmp (p) (hp : stack c p) : ¬Within (tmp e) 8 p := by
    have ht := (sub p hp).2
    unfold Within tmp
    rw [slotNat h v _ (by omega)];omega
  have sp : (c.cpu.regs.get .rsp).toNat = (rsp e).toNat - (24+8) := by
    rw [pre.sp];exact slotNat h v _ (by omega)
  refine {
    valid := valid
    loaded := load
    live := pre.live
    pc := by rw [entry,base,pre.pc];exact (BitVec.add_zero _).symm
    memory := fun _ => rfl
    argCount := by simp [GetBaseReward.argsList]
    argFit := ?_
    argValues := ?_
    direction := pre.df
    aligned := ?_
    stackFits := ?_
    returnCanonical := ?_
    stackApart := fun p hp => ⟨sep p (sub p hp).1,
      fun rd => (v.stackApart p (sub p hp).1).2.1 ((inp.readableEq _).mpr rd),
      noTmp p hp⟩
    dataApart := fun p hp => sep p (ts p hp)
    codePerm := fun p hp => by rw [auth];exact ⟨(perm p hp).1,(perm p hp).2.1⟩
    stackPerm := fun p hp => by rw [auth];exact v.stackPerm p (sub p hp).1
    readPerm := fun p hp => by rw [auth];exact v.readPerm p ((inp.readableEq _).mpr hp)
    writePerm := fun p hp => by rw [auth];exact v.stackPerm p (ts p hp) }
  · intro z hz
    change z ∈ [a.state,a.index,a.scratch,tmp e] at hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    · exact v.argFit _ (by simp [argsList,GetBaseReward.argsList])
    · exact v.argFit _ (by simp [argsList,GetBaseReward.argsList])
    · exact v.argFit _ (by simp [argsList,GetBaseReward.argsList])
    · exact BitVec.isLt _
  · intro i hi
    change i < 4 at hi
    match i with
    | 0 => exact pre.state
    | 1 => exact pre.index
    | 2 => exact pre.scratch
    | 3 => exact pre.dest
    | n + 4 => omega

  · have al : (rsp e).toNat % 16 = 8 := v.aligned
    rw [sp];omega
  · have := sizeBound h v
    rw [sp];omega
  · rw [pre.sp,pre.ret]
    exact bytesLoaded_canonical_at (loadParent h v (mem := e.cpu.mem) (fun _ _ => rfl)) 18
      (by rw [linkedBytes_size];decide)

end Lantern.Proofs.X86_64.ProposerReward
