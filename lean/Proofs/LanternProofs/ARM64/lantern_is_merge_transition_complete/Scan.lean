import LanternProofs.ARM64.lantern_is_merge_transition_complete.Stage

/-! The ARM64 scan includes the staging, signed BL, checked leaf, and flag load. -/
namespace Lantern.Proofs.ARM64.lantern_is_merge_transition_complete

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.IsMergeTransitionComplete
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 12000

def loadFlag : Instr := .ldr .W64 .X64 false (.gpr 0#5) (.Offset .sp 112#64)

theorem evalLoadSp (prog : Program) (s : State) (rt : Reg) (off : Lantern.Reference.Address)
    (hal : s.spAligned = true) (hp : s.mem.canRead (s.sp + off) 8 = true) :
    prog.evalInst (.ldr .W64 .X64 false rt (.Offset .sp off)) s =
      (s.writeReg64 rt (s.mem.read64 (s.sp + off))).advancePC := by
  dsimp only [Arm64.Program.evalInst, execInstWithSvc, execLdr]
  rw [show checkAddrSPAligned s (.Offset .sp off) = true from hal]
  dsimp only [evalAddrMode, State.readReg64, MemWidth.bytes]
  simp only [hp, Bool.not_true, Bool.false_eq_true, ite_false]
  rfl

theorem stateSpAligned {s : State} (h : s.sp.toNat % 16 = 0) : s.spAligned = true := by
  unfold State.spAligned
  apply beq_iff_eq.mpr
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, h]
  rfl

def scanTrace (e : Env) (m : Lantern.Reference.Memory) (a : Args) (sc : Scan) : List Event :=
  let k := scanOffset a.preset sc
  let le := leafEnv e (e.state.writeReg64 .sp (addr (frameBase e)))
  setupTrace e a.preset sc ++ row e (k+20) [] (some e.base) ::
    (lantern_all_zero.events le (callArgs e m a sc) sc.length ++
      [row e (k+24) [⟨false, addr (flagSlot e), 8⟩]])

open Classical in
theorem runScan {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State}
    (he : Entry m a) (ha : Admit e m a) (hf : InFrame e m a s) (sc : Scan)
    (hs : s.pc = wrapperPC e (scanOffset a.preset sc)) :
    ∃ f ev, (∀ final tail, DWalk e.prog e.mkEvent 0 f final tail →
      DWalk e.prog e.mkEvent 0 s final (ev ++ tail)) ∧ ev.length = 5 * sc.length + 16 ∧
      f.pc = wrapperPC e (scanOffset a.preset sc + 28) ∧ InFrame e m a f ∧
      f.readReg64 (.gpr 0#5) = (if sc.zero m a then 1#64 else 0#64) ∧
      (∀ q, ¬Within (lenSlot e) 8 q → ¬Within (flagSlot e) 8 q → f.mem.read8 q = s.mem.read8 q) ∧
      ev = scanTrace e m a sc := by
  obtain ⟨t, pre, hpre, hplen, hpc, hp, hmem, hregs, hfp, htrace⟩ := stageScan ha hf sc hs
  let c := callArgs e m a sc
  let sub := leafEnv e (calledState e t)
  have hentry := preparedEntry he ha hp
  have hadm := preparedAdmit he ha hp
  have hsite := scanCallSite a.preset sc
  obtain ⟨u, hu, hcall⟩ := linkReplay ha.matching hsite hpc hp.loaded hp.running c hentry hadm
  have huPC : u.pc = wrapperPC e (scanOffset a.preset sc + 24) := by
    have hret := hu.returned.1.1
    change u.pc = (calledState e t).readReg64 (.gpr 30#5) at hret
    rw [hret]
    change ((t.writeReg64 (.gpr 30#5) _).readReg64 (.gpr 30#5)) = _
    rw [writeReg64_readReg64_same _ _ (by decide), hpc]
    exact advancePc e (scanOffset a.preset sc + 20)
  have huSp : u.sp = addr (frameBase e) := hu.returned.1.2.1.trans hp.sp
  have huRun : u.status = .Running := hu.walked.alive
  let value := addr (if sc.zero m a then 1 else 0)
  have hcVal : AllZero.flag sub.state.mem.read8 c = if sc.zero m a then 1 else 0 := preparedFlag he ha hp
  have huMem : u.mem = t.mem.write64 (addr (flagSlot e)) value := by
    have h := hu.memory
    change u.mem = t.mem.write64 (addr (flagSlot e)) (addr (AllZero.flag sub.state.mem.read8 c)) at h
    rw [hcVal] at h
    exact h
  have hfcode : e.prog.CodeLoaded u.mem := by
    rw [huMem]
    exact storeKeepsCode ha hp.loaded (by decide : 112 + 8 ≤ 128) value
  have hfRead (q : Lantern.Reference.Address) (h : e.state.mem.canRead q 1 = true) :
      u.mem.canRead q 1 = true := by
    rw [huMem]
    exact readPerm64 _ _ _ _ (hp.readPerm q h)
  have hfWrite (q : Lantern.Reference.Address) (h : e.state.mem.canWrite q 1 = true) :
      u.mem.canWrite q 1 = true := by
    rw [huMem, writePerm64]
    exact hp.writePerm q h
  have hfaddr : u.sp + 112#64 = addr (flagSlot e) := by
    rw [huSp]
    exact (BitVec.ofNat_add _ _).symm
  have hfAlign : u.spAligned = true := by
    apply stateSpAligned
    have h := slotFits ha (by decide : 0 + 8 ≤ 128)
    unfold Fits at h
    have hnat : (addr (frameBase e)).toNat = frameBase e := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [huSp, hnat]
    exact (frameAlign ha).1
  have hcan : u.mem.canRead (u.sp + 112#64) 8 = true := by
    rw [hfaddr]
    apply canRead8_of_canRead1
    intro j hj
    exact hfRead _ (ha.entry.stackPerm _ (slotByte e ha (by decide : 112 + 8 ≤ 128) hj)).1
  have hload : u.mem.read64 (addr (flagSlot e)) = value := by
    apply BitVec.eq_of_toNat_eq
    rw [read64_toNat_eq_u64At _ _ (fun _ => rfl), huMem]
    exact readLE_write64 t.mem (flagSlot e) value (slotFits ha (by decide : 112 + 8 ≤ 128))
  let f := (u.writeReg64 (.gpr 0#5) value).advancePC
  have hfStep : e.prog.evalInst loadFlag u = f := by
    rw [loadFlag, evalLoadSp _ _ _ _ hfAlign hcan, hfaddr, hload]
  have hget : u.readReg64 (.gpr 19#5) = addr (headerBase m a) := by
    have h := hu.returned.1.2.2.1 19 (by decide) (by decide)
    change u.readReg64 (.gpr 19#5) = (t.writeReg64 (.gpr 30#5) _).readReg64 (.gpr 19#5) at h
    rw [writeReg64_readReg64_diff _ _ _ _ (by decide)] at h
    exact h.trans ((hregs _ (by decide) (by decide) (by decide)).trans hf.header)
  let body := lantern_all_zero.events sub c (AllZero.count sub.state.mem.read8 c)
  let call := e.mkEvent (.bl (callDisp (scanOffset a.preset sc + 20))) t
  have hfetch : e.prog.fetchMem u.mem u.pc = some loadFlag := by
    rw [wrapperFetch ha.matching hfcode (by cases a.preset <;> cases sc <;> decide)
      (by cases a.preset <;> cases sc <;> decide) huPC]
    cases a.preset <;> cases sc <;> decide
  refine ⟨f, pre ++ call :: (body ++ [e.mkEvent loadFlag u]), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro final tail ht
    simp only [List.append_assoc, List.cons_append]
    apply hpre
    apply hcall
    apply dwalk_flat_step huRun hfetch rfl rfl
    rwa [hfStep]
  · simp only [List.length_append, List.length_cons, List.length_nil, hplen]
    have hcount : AllZero.count sub.state.mem.read8 c = sc.length := hp.lengthValue
    rw [lantern_all_zero.eventsLength, hcount]
    omega
  · change u.pc + 4#64 = _
    rw [huPC, advancePc]
  · refine ⟨huSp, ?_, huRun, ?_, hfRead, hfWrite, hfcode, ?_, ?_⟩
    · change (u.writeReg64 (.gpr 0#5) _).readReg64 (.gpr 19#5) = _
      rw [writeReg64_readReg64_diff _ _ _ _ (by decide), hget]
    · intro q hq
      change u.mem.read8 q = m q
      rw [huMem]
      have ho : ¬Within (flagSlot e) 8 q := fun h => hq (slotInside ha (by decide : 112 + 8 ≤ 128) _ h)
      exact (read8_write64_outside t.mem (flagSlot e) (slotFits ha (by decide : 112 + 8 ≤ 128))
        value q ho).trans (hp.preserved q hq)
    · have h := hu.returned.1.2.2.2
      change u.readReg64 (.gpr 18#5) = (t.writeReg64 (.gpr 30#5) _).readReg64 (.gpr 18#5) at h
      rw [writeReg64_readReg64_diff _ _ _ _ (by decide)] at h
      change (u.writeReg64 (.gpr 0#5) _).readReg64 (.gpr 18#5) = _
      rw [writeReg64_readReg64_diff _ _ _ _ (by decide), h]
      exact (hregs _ (by decide) (by decide) (by decide)).trans hf.reserved
    · change lantern_all_zero.floatingState u = _
      exact hu.returned.2.1.trans (hfp.trans hf.floating)
  · change (u.writeReg64 (.gpr 0#5) _).readReg64 (.gpr 0#5) = _
    rw [writeReg64_readReg64_same _ _ (by decide)]
    unfold value
    split <;> rfl
  · intro q hl ho
    change u.mem.read8 q = _
    rw [huMem, read8_write64_outside t.mem (flagSlot e) (slotFits ha (by decide : 112 + 8 ≤ 128)) _ _ ho,
      hmem]
    exact read8_write64_outside _ (lenSlot e) (slotFits ha (by decide : 104 + 8 ≤ 128)) _ _ hl
  · have hcount : AllZero.count sub.state.mem.read8 c = sc.length := hp.lengthValue
    have hTarget : t.pc + callDisp (scanOffset a.preset sc + 20) = e.base := by
      rw [hpc, wrapperPC, callDisp]
      bv_omega
    have hcallEv : call = row e (scanOffset a.preset sc + 20) [] (some e.base) := by
      unfold call row
      rw [ha.matching.mkEvent]
      change (⟨t.pc, t.sp, [], some (t.pc + callDisp _)⟩ : Event) = _
      rw [hTarget, hpc, hp.sp]
    have hloadEv : e.mkEvent loadFlag u = row e (scanOffset a.preset sc + 24)
        [⟨false, addr (flagSlot e), 8⟩] := by
      rw [ha.matching.mkEvent]
      change (⟨u.pc, u.sp, [⟨false, u.sp + 112#64, 8⟩], none⟩ : Event) = _
      rw [hfaddr, huPC, huSp]
      rfl
    have hspBody : sub.state.sp = addr (frameBase e) := hp.sp
    unfold scanTrace body
    rw [hcount, htrace, hcallEv, hloadEv]
    have hrows := lantern_all_zero.eventsCongr (e₁ := sub)
      (e₂ := leafEnv e (e.state.writeReg64 .sp (addr (frameBase e)))) rfl hspBody c sc.length
    rw [hrows]

end Lantern.Proofs.ARM64.lantern_is_merge_transition_complete
