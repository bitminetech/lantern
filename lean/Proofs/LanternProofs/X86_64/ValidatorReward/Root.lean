import LanternProofs.X86_64.ValidatorReward.Branch

namespace Lantern.Proofs.X86_64.ValidatorReward

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetBaseReward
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

structure AtRoot (e viewer : Contract.Env) (l : Site) (s u : Cpu) : Prop where
  live : u.ms = none
  ip : u.rip = l.root
  sp : u.regs.get .rsp = rsp e - 64#64
  df : u.flags.df = false
  saved : Saved e u
  n : u.regs.get .rdi = addr (BaseReward.tmp e)
  dest : u.regs.get .rsi = addr (BaseReward.rootSlot e)
  ret : u.mem.readSize .q (rsp e - 64#64) = e.base + 51#64
  mem : u.mem = s.mem.writeN (rsp e - 64#64) (e.base + 51#64) 8

theorem rootEntry (h : Layout e a l) (v : Valid e m a) :
    IntegerSquareroot.spec.entry s.mem.read (BaseReward.rootArgs e) := by
  have r := room h v
  have al : (rsp e).toNat % 16 = 8 := v.aligned
  refine ⟨?_,?_,slotFits h v 32 (by decide),slotFits h v 24 (by decide),?_⟩
  · change slot e 32 % 8 = 0
    rw [slotNat h v _ (by decide)]; omega
  · change slot e 24 % 8 = 0
    rw [slotNat h v _ (by decide)]; omega
  · change Apart (slot e 32) 8 (slot e 24) 8
    rw [slotNat h v _ (by decide),slotNat h v _ (by decide)]
    left; omega

theorem rootStack {u : Cpu} (h : Layout e a l) (v : Valid e m a)
    (pre : AtRoot e viewer l s u) (p : Val) (hp : stack (rootEnv e l u) p) :
    stack e p ∧ p.toNat < (rsp e).toNat - 56 := by
  have r := room h v
  change (p - (u.regs.get .rsp + 8 - 8#64)).toNat < 8 at hp
  rw [pre.sp,show rsp e - 64#64 + 8 - 8#64 = rsp e - 64#64 by bv_omega,BitVec.toNat_sub,val_sub_toNat_lt (by omega) (by omega)] at hp
  rw [stackIff h v]
  unfold Within
  have := p.isLt
  have := dims l
  have := sizeBound h v
  omega

theorem rootAdmissible {u : Cpu} (h : Layout e a l) (v : Valid e m a)
    (pre : AtRoot e viewer l s u) (out : Outside e s.mem) :
    Admissible (IntegerSquareroot.argList (BaseReward.rootArgs e))
      (IntegerSquareroot.spec.readable u.mem.read (BaseReward.rootArgs e))
      (IntegerSquareroot.spec.writable u.mem.read (BaseReward.rootArgs e)) (rootEnv e l u) u.mem.read := by
  have r := room h v
  have sub := rootStack h v pre
  have sep : ∀ p, stack e p → ¬Contract.code (rootEnv e l u) p :=
    fun p hp q => (h.rootPerm p q).2.2 (v.stackPerm _ hp).2
  have apart (j : Nat) (hj : j = 32 ∨ j = 24) (p : Val) (hp : stack (rootEnv e l u) p) :
      ¬Within (slot e j) 8 p := by
    have := (sub p hp).2
    rw [slotNat h v _ (by omega)]
    unfold Within; omega
  refine {
    valid := trivial
    loaded := ?_
    live := pre.live
    pc := by simp [rootEnv,BaseReward.rootEnv,pre.ip]
    memory := fun _ => rfl
    argCount := by simp [IntegerSquareroot.argList]
    argFit := ?_
    argValues := ?_
    direction := pre.df
    aligned := ?_
    stackFits := ?_
    returnCanonical := ?_
    stackApart := fun p hp => ⟨sep p (sub p hp).1,apart 32 (.inl rfl) p hp,apart 24 (.inr rfl) p hp⟩
    dataApart := fun p hp => sep p (slotIn h v 24 (by decide) p hp)
    codePerm := fun p hp => ⟨(h.rootPerm p hp).1,(h.rootPerm p hp).2.1⟩
    stackPerm := fun p hp => v.stackPerm p (sub p hp).1
    readPerm := fun p hp => (v.stackPerm p (slotIn h v 32 (by decide) p hp)).1
    writePerm := fun p hp => (v.stackPerm p (slotIn h v 24 (by decide) p hp)) }
  · have hl := v.loaded
    rw [h.loaded] at hl
    apply bytesLoaded_of_agree hl.2.2.1
    intro j
    have outside : Outside e u.mem := by rw [pre.mem]; exact store h v out 64 (by decide) _
    exact outside _ (fun hp => sep _ hp (offset_lt (by decide : 71 ≤ 2^64) (show j.val < 71 from j.isLt)))
  · intro z hz
    change z ∈ [BaseReward.tmp e,BaseReward.rootSlot e] at hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl <;> exact BitVec.isLt _
  · intro i hi
    change i < 2 at hi
    match i with
    | 0 => exact pre.n
    | 1 => exact pre.dest
    | n + 2 => omega
  · change (u.regs.get .rsp).toNat % 16 = 8
    rw [pre.sp]
    have al : (rsp e).toNat % 16 = 8 := v.aligned
    rw [val_sub_toNat_lt (by omega) (by omega)];omega
  · change 8 ≤ (u.regs.get .rsp).toNat + 8 ∧ (u.regs.get .rsp).toNat + 8 ≤ 2^64
    rw [pre.sp]
    rw [val_sub_toNat_lt (by omega) (by omega)];omega
  · change canonical (u.mem.readSize .q (u.regs.get .rsp)) = true
    rw [pre.sp,pre.ret]
    exact bytesLoaded_canonical_at (loadParent h v (mem := e.cpu.mem) (fun _ _ => rfl)) 51
      (by rw [linkedBytes_size];cases l.k <;> decide)

end Lantern.Proofs.X86_64.ValidatorReward
