import LanternProofs.ARM64.SeenAddBlock.Copy

namespace Lantern.Proofs.ARM64.SeenAddBlock

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SeenAddBlock Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

set_option linter.unusedSimpArgs false

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : Site} {s t : State}



open BaseReward (dwalk_flat_step_state canRead_of_perm_mono readReg64_advancePC readReg64_setPC)


def epilogue (e : Env) (a : Args) (j : Nat) :=
  [atStep e a j [⟨false,addr (frameBase e a),8⟩,⟨false,addr (frameBase e a + 8),8⟩],
   ⟨wrapperPC e (4*j+4),e.state.sp,[],none⟩]

theorem fetchD {i : Nat} {x : Instr} (v : Admit e m a) (loaded : e.prog.CodeLoaded s.mem)
    (pc : s.pc = wrapperPC e (4*i)) (hd : Decoded i x) :
    e.prog.fetchMem s.mem s.pc = some x := by
  obtain ⟨sz,h⟩ := hd
  exact fetch v.matching loaded pc (by omega)
    (by simpa only [Nat.mul_div_cancel_left _ (by decide : 0 < 4)] using sz)
    (by simp only [Nat.mul_div_cancel_left _ (by decide : 0 < 4)];exact h)


theorem endCall {j : Nat} (v : Admit e m a) (c : Cursor e m a s j)
    (pop : Decoded j i47) (ret : Decoded (j+1) i48) :
    ∃ f, DWalk e.prog e.mkEvent 0 s f (epilogue e a j) ∧
      f.mem = s.mem ∧ f.readReg64 (argReg 0) = s.readReg64 (argReg 0) ∧ Returned e f := by
  have fp : s.mem.read64 (addr (frameBase e a)) = e.state.readReg64 (argReg 29) := c.kept 0 (by decide)
  have lr : s.mem.read64 (addr (frameBase e a+8)) = e.state.readReg64 (argReg 30) := c.kept 1 (by decide)
  let s0 := e.state
  let s12 := s
  have hs12_run := c.run
  have hf12 : e.prog.fetchMem s12.mem s12.pc = some (i47) :=
    fetchD v c.frame.loaded c.pc pop
  have can (j : Nat) (ok : j + 8 ≤ 112) : s.mem.canRead (addr (frameBase e a + j)) 8 = true :=
    canRead_of_perm_mono c.frame.perm c.frame.lazy _ _ (slotCanRead v (entryMemory v) ok)
  have rm := room v
  have hi := e.state.sp.isLt
  have depthEq : 112#64 = addr (own a) := rfl
  have hspA : checkAddrSPAligned s12 (.PostIndex .sp (112#64)) = true := by
    apply stateSpAligned
    change s.sp.toNat % 16 = 0
    rw [c.sp,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : frameBase e a < 2^64)]
    exact frameAlign v
  have hea : evalAddrMode s12 (.PostIndex .sp (112#64)) =
      (addr (frameBase e a), some (.sp, s0.sp)) := by
    change (s.sp, some (Reg.sp,s.sp + 112#64)) = _
    rw [c.sp,depthEq,frameAddress,rm.1]
    simp [s0,addr]
  obtain ⟨s13, hs13_def⟩ : ∃ s13, s13 = e.prog.evalInst (i47) s12 := ⟨_, rfl⟩
  have hs13_eq : s13 = (((s12.writeReg64 .sp s0.sp).writeReg64 (.gpr 29#5) (s0.readReg64 (argReg 29))).writeReg64
      (.gpr 30#5) (s0.readReg64 (argReg 30))).advancePC := by
    rw [hs13_def]
    have h0 : s.mem.canRead (addr (frameBase e a)) 8 = true := can 0 (by decide)
    simp only [Program.evalInst,execInstWithSvc,i47,execLdp,hspA,hea,Bool.not_true,Bool.false_eq_true,
      ite_false,MemWidth.bytes,frameAddress e a 8,s12,h0,can 8 (by decide),Arm64.Memory.readSized,fp,lr,argReg]
    rfl
  have hs13_run : s13.status = .Running := by rw [hs13_eq]; exact hs12_run
  have hs13_pc : s13.pc = wrapperPC e (4*j+4) := by
    rw [hs13_eq]
    change s.pc + 4#64 = _
    rw [c.pc,advancePc]
  have hs13_sp : s13.sp = s0.sp := by rw [hs13_eq]; rfl
  have hs13_mem : s13.mem = s12.mem := by rw [hs13_eq]; rfl
  have hf13 : e.prog.fetchMem s13.mem s13.pc = some i48 :=
    fetchD v (hs13_mem ▸ c.frame.loaded) (by rw [Nat.mul_succ];exact hs13_pc) ret
  obtain ⟨f, hf_def⟩ : ∃ f, f = e.prog.evalInst i48 s13 := ⟨_, rfl⟩
  have hf_eq : f = s13.setPC (s13.readReg64 (.gpr 30#5)) := hf_def
  have hf_run : f.status = .Running := by rw [hf_eq]; exact hs13_run
  have hf_mem : f.mem = s12.mem := by rw [hf_eq]; exact hs13_mem
  have hf_pc : f.pc = Contract.ret e := by
    rw [hf_eq, hs13_eq]
    change (((s12.writeReg64 .sp s0.sp).writeReg64 (.gpr 29#5) (s0.readReg64 (argReg 29))).writeReg64
      (.gpr 30#5) (s0.readReg64 (argReg 30))).advancePC.readReg64 (.gpr 30#5) = Contract.ret e
    rw [readReg64_advancePC, writeReg64_readReg64_same _ 30#5 (by decide)]; rfl
  have hf_sp : f.sp = s0.sp := by rw [hf_eq, hs13_eq]; rfl

  have hx : f.readReg64 (argReg 0) = s12.readReg64 (argReg 0) := by rw [hf_eq,hs13_eq]; rfl
  have hf_saved : (∀ k, 19 ≤ k → k ≤ 29 → f.readReg64 (argReg k) = s0.readReg64 (argReg k)) ∧
      f.readReg64 (argReg 18) = s0.readReg64 (argReg 18) := by
    have h1828 : ∀ k, 18 ≤ k → k ≤ 28 → f.readReg64 (argReg k) = s0.readReg64 (argReg k) := by
      intro k hk1 hk2
      have hne29 : BitVec.ofNat 5 k ≠ 29#5 := by
        intro heq; have hn := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 5)] at hn; omega
      have hne30 : BitVec.ofNat 5 k ≠ 30#5 := by
        intro heq; have hn := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 5)] at hn; omega
      rw [hf_eq, hs13_eq, readReg64_setPC, readReg64_advancePC]
      change (((s12.writeReg64 .sp s0.sp).writeReg64 (.gpr 29#5) (s0.readReg64 (argReg 29))).writeReg64
        (.gpr 30#5) (s0.readReg64 (argReg 30))).readReg64 (.gpr (BitVec.ofNat 5 k)) = _
      rw [writeReg64_readReg64_diff _ 30#5 (BitVec.ofNat 5 k) _ hne30,
        writeReg64_readReg64_diff _ 29#5 (BitVec.ofNat 5 k) _ hne29]
      change s12.readReg64 (.gpr (BitVec.ofNat 5 k)) = _

      exact c.preserved k hk1 hk2
    refine ⟨fun k hk1 hk2 => ?_, h1828 18 (by omega) (by omega)⟩
    by_cases hk29 : k = 29
    · subst hk29
      rw [hf_eq, hs13_eq, readReg64_setPC, readReg64_advancePC]
      change (((s12.writeReg64 .sp s0.sp).writeReg64 (.gpr 29#5) (s0.readReg64 (argReg 29))).writeReg64
        (.gpr 30#5) (s0.readReg64 (argReg 30))).readReg64 (.gpr 29#5) = s0.readReg64 (argReg 29)
      rw [writeReg64_readReg64_diff _ 30#5 29#5 _ (by decide), writeReg64_readReg64_same _ 29#5 (by decide)]
    · exact h1828 k (by omega) (by omega)
  have hret : Returned e f := ⟨hf_pc, hf_sp, hf_saved.1, hf_saved.2⟩


  have he1 : e.mkEvent (i47) s12 = atStep e a j
      [⟨false,addr (frameBase e a),8⟩,⟨false,addr (frameBase e a+8),8⟩] := by
    rw [v.matching.mkEvent]
    simp only [mkEvent,lantern_get_total_active_balance.mkEvent,i47,dataAccesses,evalAddrMode,State.readReg64,
      Bool.false_eq_true,ite_false,s12,c.pc,c.sp,frameAddress e a 8]
    rfl
  have he2 : e.mkEvent i48 s13 =
      ⟨wrapperPC e (4*j+4),s0.sp,[],none⟩ := by
    rw [v.matching.mkEvent]
    change Event.mk s13.pc s13.sp [] none = _
    rw [hs13_pc,hs13_sp]
  have last : DWalk e.prog e.mkEvent 0 s13 f [e.mkEvent i48 s13] :=
    hf_def ▸ .last hs13_run hf13 rfl (hf_def ▸ hf_run)
  have walk := dwalk_flat_step_state hs12_run hf12 rfl rfl hs13_def last
  rw [he1,he2] at walk
  exact ⟨f,walk,hf_mem,hx,hret⟩

end Lantern.Proofs.ARM64.SeenAddBlock
