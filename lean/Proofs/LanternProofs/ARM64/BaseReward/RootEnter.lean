import LanternProofs.ARM64.BaseReward.Root

namespace Lantern.Proofs.ARM64.BaseReward

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.GetBaseRewardPerIncrement Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem


variable {e : Contract.Env} {m : Lantern.Reference.Memory} {a : Args}
    {l : Site} {t : Arm64.State}

def rootTrace (b sp c : BitVec 64) : List Event :=
  [⟨b+24#64,sp-48#64,[],none⟩,⟨b+28#64,sp-48#64,[],none⟩,⟨b+32#64,sp-48#64,[],some c⟩]

theorem callRoot (h : Layout e a l) (v : Valid e m a) (r : Resume e m a t) :
    ∃ u, AtRoot e l t u ∧ ∀ f ev, DWalk e.prog e.mkEvent 1 u f ev →
      DWalk e.prog e.mkEvent 0 t.advancePC f (rootTrace e.base e.state.sp l.root ++ ev) := by
  let s0 := e.state
  let cBase := l.root
  let s3 := t.advancePC
  have hProg := h.code
  have hMkEv := h.events
  have hfetchAt := caller_fetchAt hProg
  have hReach : e.base + 32#64 + ((callImm (e.base + 32#64) cBase).signExtend 64 <<< 2) = cBase := by
    unfold cBase; rw [h.rootReach]; bv_omega
  have hs3_load : e.prog.CodeLoaded s3.mem := reloaded (t := t) h v r
  have hs3_run : s3.status = .Running := r.run
  have hs3_pc : s3.pc = e.base + 24#64 := by
    change t.pc + 4#64 = _
    rw [r.pc,BitVec.add_assoc]; rfl
  have hs3_sp : s3.sp = s0.sp - 48#64 := r.sp
  have hf3 : e.prog.fetchMem s3.mem s3.pc = some i6 := by
    rw [hs3_pc]; exact hfetchAt ⟨6, by omega⟩ s3.mem (hProg ▸ hs3_load) i6 (dec6 _ _ _)
  obtain ⟨s4, hs4_def⟩ : ∃ s4, s4 = e.prog.evalInst i6 s3 := ⟨_, rfl⟩
  have hs4_eq : s4 = (s3.writeReg64 (.gpr 0#5) (s0.sp - 24#64)).advancePC := by
    rw [hs4_def]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, i6, execAddSubImm]
    have hadd : s3.sp + 24#64 = s0.sp - 24#64 := by rw [hs3_sp]; bv_omega
    simp [State.readReg, State.readReg64, evalAddSub, addWithCarry64_false_res,
      State.writeReg, State.writeReg64, State.advancePC,
      show BitVec.zeroExtend 64 (24#12 : BitVec 12) = 24#64 from rfl, hadd]
  have hs4_run : s4.status = .Running := by rw [hs4_eq]; exact hs3_run
  have hs4_pc : s4.pc = e.base + 28#64 := by
    rw [hs4_eq]; simp only [State.advancePC, State.writeReg64, hs3_pc]; exact bv64_add_add e.base 24#64 4#64 28#64 rfl
  have hs4_sp : s4.sp = s0.sp - 48#64 := by rw [hs4_eq]; exact hs3_sp
  have hs4_mem : s4.mem = s3.mem := by rw [hs4_eq]; rfl
  have hs4_load : e.prog.CodeLoaded s4.mem := hs4_mem ▸ hs3_load
  have hf4 : e.prog.fetchMem s4.mem s4.pc = some i7 := by
    rw [hs4_pc]; exact hfetchAt ⟨7, by omega⟩ s4.mem (hProg ▸ hs4_load) i7 (dec7 _ _ _)
  obtain ⟨s5, hs5_def⟩ : ∃ s5, s5 = e.prog.evalInst i7 s4 := ⟨_, rfl⟩
  have hs5_eq : s5 = (s4.writeReg64 (.gpr 1#5) (s0.sp - 16#64)).advancePC := by
    rw [hs5_def]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, i7, execAddSubImm]
    have hadd : s4.sp + 32#64 = s0.sp - 16#64 := by rw [hs4_sp]; bv_omega
    simp [State.readReg, State.readReg64, evalAddSub, addWithCarry64_false_res,
      State.writeReg, State.writeReg64, State.advancePC,
      show BitVec.zeroExtend 64 (32#12 : BitVec 12) = 32#64 from rfl, hadd]
  have hs5_run : s5.status = .Running := by rw [hs5_eq]; exact hs4_run
  have hs5_pc : s5.pc = e.base + 32#64 := by
    rw [hs5_eq]; simp only [State.advancePC, State.writeReg64, hs4_pc]; exact bv64_add_add e.base 28#64 4#64 32#64 rfl
  have hs5_sp : s5.sp = s0.sp - 48#64 := by rw [hs5_eq]; exact hs4_sp
  have hs5_mem : s5.mem = s4.mem := by rw [hs5_eq]; rfl
  have hs5_load : e.prog.CodeLoaded s5.mem := hs5_mem ▸ hs4_load
  let i8 : Arm64.Instr := .bl ((callImm (e.base + 32#64) cBase).signExtend 64 <<< 2)
  have hf5 : e.prog.fetchMem s5.mem s5.pc = some i8 := by
    rw [hs5_pc]
    exact hfetchAt ⟨8, by omega⟩ s5.mem (hProg ▸ hs5_load) _ (dec8 _ _ _)
  obtain ⟨s6, hs6_def⟩ : ∃ s6, s6 = e.prog.evalInst i8 s5 := ⟨_, rfl⟩
  have hs6_eq : s6 = (s5.writeReg64 (.gpr 30#5) (e.base + 36#64)).setPC cBase := by
    rw [hs6_def]; dsimp only [i8, Arm64.Program.evalInst, execInstWithSvc]
    have hpc_off : e.base + 32#64 + ((callImm (e.base + 32#64) cBase).signExtend 64 <<< 2) = cBase := hReach
    have hret_off : e.base + 32#64 + 4#64 = e.base + 36#64 := bv64_add_add e.base 32#64 4#64 36#64 rfl
    rw [hs5_pc, hpc_off, hret_off]
  have hs6_run : s6.status = .Running := by rw [hs6_eq]; exact hs5_run
  have hs6_pc : s6.pc = cBase := by rw [hs6_eq]; rfl
  have hs6_sp : s6.sp = s0.sp - 48#64 := by rw [hs6_eq]; exact hs5_sp
  have hs6_mem : s6.mem = s3.mem := by rw [hs6_eq]; exact hs5_mem.trans hs4_mem

  refine ⟨s6,⟨hs6_run,hs6_pc,hs6_sp,?_,?_,?_,hs6_mem,?_⟩,?_⟩
  · rw [hs6_eq,readReg64_setPC,hs5_eq,hs4_eq]; rfl
  · rw [hs6_eq,readReg64_setPC,hs5_eq]; rfl
  · rw [hs6_eq,readReg64_setPC]; rfl
  · intro i hi hu
    have hlt : (BitVec.ofNat 5 i).toNat = i := Nat.mod_eq_of_lt (by omega)
    have ne (j : BitVec 5) (hj : j.toNat < 3 ∨ 28 < j.toNat) : BitVec.ofNat 5 i ≠ j :=
      fun eq => by rw [eq] at hlt; omega
    rw [hs6_eq,readReg64_setPC]
    unfold argReg
    rw [writeReg64_readReg64_diff _ _ _ _ (ne 30#5 (by decide)),hs5_eq,readReg64_advancePC,
      writeReg64_readReg64_diff _ _ _ _ (ne 1#5 (by decide)),hs4_eq,readReg64_advancePC,
      writeReg64_readReg64_diff _ _ _ _ (ne 0#5 (by decide))]
    exact r.preserved i hi hu
  intro f ev walk
  have hev3 : e.mkEvent i6 s3 = ⟨s3.pc,s0.sp - 48#64,[],none⟩ := by
    rw [hMkEv]; dsimp only [mkEvent,lantern_get_total_active_balance.mkEvent,dataAccesses,i6]; rw [hs3_sp]
  have hev4 : e.mkEvent i7 s4 = ⟨s4.pc,s0.sp - 48#64,[],none⟩ := by
    rw [hMkEv]; dsimp only [mkEvent,lantern_get_total_active_balance.mkEvent,dataAccesses,i7]; rw [hs4_sp]
  have hev5 : e.mkEvent i8 s5 = ⟨s5.pc,s0.sp - 48#64,[],some cBase⟩ := by
    rw [hMkEv]; dsimp only [mkEvent,lantern_get_total_active_balance.mkEvent,dataAccesses,i8]
    rw [hs5_sp, hs5_pc, hReach]
  have hw5 : DWalk e.prog e.mkEvent 0 s5 f (e.mkEvent i8 s5 :: ev) :=
    .step hs5_run hf5 (by simp [i8,isReturn]) (by rw [depthAfter_call 0 (by simp [i8,isCall]), ← hs6_def]; exact walk)
  have hw4 := dwalk_flat_step_state hs4_run hf4 rfl rfl hs5_def hw5
  have hw3 := dwalk_flat_step_state hs3_run hf3 rfl rfl hs4_def hw4
  rw [hev3,hev4,hev5,hs3_pc,hs4_pc,hs5_pc] at hw3
  exact hw3

end Lantern.Proofs.ARM64.BaseReward
