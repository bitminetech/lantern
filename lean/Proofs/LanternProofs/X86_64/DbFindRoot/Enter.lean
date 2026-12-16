import LanternProofs.X86_64.DbFindRoot.Pre

namespace Lantern.Proofs.X86_64.DbFindRoot

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.DbFindRoot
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

theorem inputEq (v : Valid e m a) (_ent : Entry m a) (pre : Pre e viewer a l s) :
    Inputs m s.mem.read a :=
  fun p hp =>
    ((pre.outside p (fun u => (v.stackApart p u).2.1 (.inl hp))).trans (v.memory p)).symm

theorem transport (h : Layout e a l) (v : Valid e m a) (pre : Pre e viewer a l s) :
    (child e l s).loaded s.mem := by
  have hl := v.loaded
  rw [h.loaded] at hl
  apply bytesLoaded_of_agree (show bytesLoaded Lantern.X86_64.DbFind.imageBytes l.target e.cpu.mem from hl.2)
  intro i
  apply pre.outside
  intro st
  apply (h.perm _ ?_).2.2 (v.stackPerm _ st).2
  exact offset_lt (by decide) i.isLt

variable {c : Contract.Env}

theorem sizeBound (h : Layout e a l) (v : Valid e m a) : 32 + 8 ≤ (rsp e).toNat + 8 := by
  rw [← h.bound];exact v.stackFits.1

theorem subStack (h : Layout e a l) (v : Valid e m a) (pre : Pre e viewer a l c.cpu)
    (lim : 24 + c.bound = 32) (p : Val) (hp : stack c p) :
    stack e p ∧ p.toNat < (rsp e).toNat - 24 := by
  have r := room h v
  have := sizeBound h v
  have eq : stackLow c = rsp e - addr (32) := by
    rw [stackLow,pre.sp,callAddr]
    rw [show c.bound = 8 by omega]
    unfold addr;bv_omega
  unfold stack at hp
  rw [eq,BitVec.toNat_sub,val_sub_toNat_lt (by omega) (by omega)] at hp
  rw [stackIff h v]
  unfold Within
  have := p.isLt
  omega

theorem enter (h : Layout e a l) (v : Valid e m a) (_ent : Entry m a)
    (pre : Pre e viewer a l c.cpu) (lim : 24 + c.bound = 32)
    (base : c.base = l.target) (entry : c.entryOffset = 0) (valid : c.valid)
    (load : c.loaded c.cpu.mem) (auth : c.authority = e.authority)
    (perm : ∀ p, Contract.code c p → e.authority.readable p ∧ e.authority.executable p ∧ ¬e.authority.writable p) :
    Admissible (argsList a) (DbFind.Readable a) (Within a.out 8) c c.cpu.mem.read := by
  have r := room h v
  have sub := subStack (c:=c) h v pre lim
  have sep : ∀ p, stack e p → ¬Contract.code c p :=
    fun p hp q => (perm p q).2.2 (v.stackPerm _ hp).2
  have sp : (c.cpu.regs.get .rsp).toNat = (rsp e).toNat - (24+8) := by
    rw [pre.sp];exact slotNat h v _ (by omega)
  refine {
    valid := valid
    loaded := load
    live := pre.live
    pc := by rw [entry,base,pre.pc];exact (BitVec.add_zero _).symm
    memory := fun _ => rfl
    argCount := v.argCount
    argFit := v.argFit
    argValues := ?_
    direction := pre.df
    aligned := ?_
    stackFits := ?_
    returnCanonical := ?_
    stackApart := fun p hp => ⟨sep p (sub p hp).1,
      fun rd => (v.stackApart p (sub p hp).1).2.1 (.inl rd),
      (v.stackApart p (sub p hp).1).2.2⟩
    dataApart := fun p hp => fun q => (perm p q).2.2 (v.writePerm _ hp).2
    codePerm := fun p hp => by rw [auth];exact ⟨(perm p hp).1,(perm p hp).2.1⟩
    stackPerm := fun p hp => by rw [auth];exact v.stackPerm p (sub p hp).1
    readPerm := fun p hp => by rw [auth];exact v.readPerm p (.inl hp)
    writePerm := fun p hp => by rw [auth];exact v.writePerm p hp }
  · intro i hi
    change i < 3 at hi
    match i with
    | 0 => exact pre.table
    | 1 => exact pre.query
    | 2 => exact pre.dst
    | n + 3 => omega
  · have al : (rsp e).toNat % 16 = 8 := v.aligned
    rw [sp];omega
  · have := sizeBound h v
    rw [sp];omega
  · rw [pre.sp,pre.ret]
    exact bytesLoaded_canonical_at (loadParent h v (mem := e.cpu.mem) (fun _ _ => rfl)) 18
      (by rw [linkedBytes_size];decide)

end Lantern.Proofs.X86_64.DbFindRoot
