import LanternProofs.X86_64.lantern_zero_deltas.Nested

namespace Lantern.Proofs.X86_64.lantern_zero_deltas

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ZeroDeltas
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

abbrev leafObs (e : Env) (m : Memory) (a : Args) (c : Val) (tr : List (Val × Instr)) :=
  observe (entered e m a c) (tr.map Prod.snd)

abbrev LeafGuarantees (e : Env) (m : Memory) (a : Args) (c : Val)
    (f : Cpu) (t : List (Val × Instr)) :=
  Zero.spec.Guarantees .x86_64 Lantern.X86_64.lantern_zero.stepBound (stack (leafEnv e m a c))
    (leafMem e m a) (leafArgs e a) (project (leafEnv e m a c) f t)

theorem existsLeaf (e : Env) (m : Memory) (a : Args) (he : Entry m a)
    {c : Val} (hm : Match e c)
    (ha : Admissible (argsList a) (readable m a) (writable m a) e m)
    (hn : count m a ≤ validatorLimit) (hcap : required m a ≤ a.extent) :
    ∃ (f : Cpu) (t : List (Val × Instr)),
      Run (fetchAt zBytes zInstrAt c) (entered e m a c) t f ∧ closes 0 t = true ∧
      LeafGuarantees e m a c f t ∧ Returned (leafEnv e m a c) f ∧
      Lantern.Proofs.X86_64.lantern_zero.floatState f =
        Lantern.Proofs.X86_64.lantern_zero.floatState (entered e m a c) := by
  obtain ⟨⟨f, r, t, hrun, hc, rfl⟩, h⟩ :=
    Lantern.X86_64.lantern_zero.equal (leafEnv e m a c) (leafMem e m a) (leafArgs e a)
      (leavesEntry e m a he hm ha hn hcap) (leafAdmissible e m a he hm ha hn hcap)
  obtain ⟨hg, hr, hfp⟩ := h f _ ⟨t, hrun, hc, rfl⟩
  exact ⟨f, t, hrun, hc, hg, hr, hfp⟩

theorem leafPreservesOuterCode (e : Env) (m : Memory) (a : Args) (he : Entry m a)
    {c : Val} {f : Cpu} {t : List (Val × Instr)} (hm : Match e c)
    (ha : Admissible (argsList a) (readable m a) (writable m a) e m)
    (hn : count m a ≤ validatorLimit) (hcap : required m a ≤ a.extent)
    (hg : LeafGuarantees e m a c f t) :
    bytesLoaded (linkedBytes (callDisp e c)) e.base f.mem := by
  have hl := (callMemoriesLoaded e m a he hm ha hcap).2.2.2.1
  refine ⟨hl.1, fun k => ⟨(hl.2 k).1, ?_⟩⟩
  refine (hg.result.2.2 _ ?_).trans (hl.2 k).2
  intro h
  apply ha.dataApart _ (stageDstWritable (e := e) he hcap
    (by simpa only [Zero.writable, frameWord e m a hm ha hn] using h)).1
  have hk : k.val < 86 := k.isLt
  unfold code
  rw [hm.size, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact hk

theorem entryStackByte {e : Env} {c : Val} (hm : Match e c) {i : Nat}
    (hi : i < 8) : stack e (sp e + addr i) := by
  have h := stackAt hm 16 i (by omega)
  rwa [show callSP e + addr 16 = sp e by dsimp only [callSP, addr]; bv_omega] at h

theorem enteredKeepsByte (e : Env) (m : Memory) (a : Args)
    (ha : Admissible (argsList a) (readable m a) (writable m a) e m) (p : Val)
    (h8 : ∀ i < 8, addr (a.list + 8) + addr i ≠ p)
    (h16 : ∀ i < 8, addr (a.list + 16) + addr i ≠ p)
    (hf : ∀ i < 8, frameSP e + addr i ≠ p)
    (hc : ∀ i < 8, callSP e + addr i ≠ p) :
    leafMem e m a p = m p := by
  change ((stagedMem e m a).writeN (callSP e) (e.base + 67) 8).read p = _
  rw [writeN_read_outside _ _ _ _ _ (fun i hi => Ne.symm (hc i hi))]
  change ((lengthMem e m a).writeN (frameSP e) (addr (8 * count m a)) 8).read p = _
  rw [writeN_read_outside _ _ _ _ _ (fun i hi => Ne.symm (hf i hi))]
  change ((offsetMem e a).writeN (addr (a.list + 16)) (addr (count m a)) 8).read p = _
  rw [writeN_read_outside _ _ _ _ _ (fun i hi => Ne.symm (h16 i hi))]
  change (e.cpu.mem.writeN (addr (a.list + 8)) 24 8).read p = _
  rw [writeN_read_outside _ _ _ _ _ (fun i hi => Ne.symm (h8 i hi))]
  exact ha.memory p

theorem callerReturnStillSaved (e : Env) (m : Memory) (a : Args) (he : Entry m a)
    {c : Val} {f : Cpu} {t : List (Val × Instr)} (hm : Match e c)
    (ha : Admissible (argsList a) (readable m a) (writable m a) e m)
    (hn : count m a ≤ validatorLimit) (hcap : required m a ≤ a.extent)
    (hg : LeafGuarantees e m a c f t) :
    f.mem.readSize .q (sp e) = e.cpu.mem.readSize .q (sp e) := by
  have hup := ha.stackFits.2
  have tail (i : Nat) (hi : i < 8) : f.mem.read (sp e + addr i) = e.cpu.mem.read (sp e + addr i) := by
    let p := sp e + addr i
    have hs := entryStackByte hm hi
    have hwn := (ha.stackApart p hs).2.2
    have hz : ¬Zero.writable (leafMem e m a) (leafArgs e a) p := by
      intro hw
      exact hwn (stageDstWritable (e := e) he hcap
        (by simpa only [Zero.writable, frameWord e m a hm ha hn] using hw)).1
    change f.mem.read p = e.cpu.mem.read p
    have hp : f.mem.read p = leafMem e m a p := hg.result.2.2 p hz
    rw [hp, ha.memory]
    apply enteredKeepsByte e m a ha p
    · intro j hj heq
      exact hwn (heq ▸ headerWriteWithin hcap he (n := 8) (by omega))
    · intro j hj heq
      exact hwn (heq ▸ headerWriteWithin hcap he (n := 16) (by omega))
    · intro j hj heq
      change (sp e - 8) + BitVec.ofNat 64 j = sp e + BitVec.ofNat 64 i at heq
      bv_omega
    · intro j hj heq
      change (sp e - 16) + BitVec.ofNat 64 j = sp e + BitVec.ofNat 64 i at heq
      bv_omega
  have hr := readSize_q_u64At f.mem f.mem.read (sp e).toNat (fun _ => rfl) hup
  have hs := readSize_q_u64At e.cpu.mem e.cpu.mem.read (sp e).toNat (fun _ => rfl) hup
  have haddr : addr (sp e).toNat = sp e := by simp only [addr, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [haddr] at hr hs
  apply BitVec.eq_of_toNat_eq
  rw [hr, hs]
  apply AllZero.readLE_agree
  intro i hi
  have hp : addr ((sp e).toNat + i) = sp e + addr i := by
    calc
      _ = addr (sp e).toNat + addr i := by simp only [addr, BitVec.ofNat_add]
      _ = _ := congrArg (· + addr i) haddr
  rw [hp]
  exact tail i hi

theorem stackUse_at_least (e : Env) (obs : List (Cpu × Instr)) (o : Cpu × Instr)
    (ho : o ∈ obs) :
    (sp e + 8 - o.1.regs.get .rsp).toNat ≤ stackUse e obs := by
  have hfold (obs : List (Cpu × Instr)) (acc : Nat) :
      acc ≤ obs.foldl (fun acc x => max acc (sp e + 8 - x.1.regs.get .rsp).toNat) acc := by
    induction obs generalizing acc with
    | nil => exact Nat.le_refl _
    | cons x xs ih =>
      exact Nat.le_trans (Nat.le_max_left _ _) (ih _)
  unfold stackUse
  generalize hacc : (0 : Nat) = acc
  clear hacc
  induction obs generalizing acc with
  | nil => contradiction
  | cons x xs ih =>
    rcases List.mem_cons.mp ho with rfl | ho
    · exact Nat.le_trans (Nat.le_max_right _ _) (hfold _ _)
    · exact ih ho _

abbrev callEvents (e : Env) (a : Args) : List DataAccess :=
  [⟨false, addr a.countPtr, 8⟩, ⟨false, addr a.list, 8⟩,
   ⟨true, addr (a.list + 8), 8⟩, ⟨true, addr (a.list + 16), 8⟩,
   ⟨true, frameSP e, 8⟩, ⟨true, callSP e, 8⟩]

theorem prefixWithLeaf (e : Env) (m : Memory) (a : Args) (he : Entry m a)
    {c : Val} {f : Cpu} {t : List (Val × Instr)} (hm : Match e c)
    (ha : Admissible (argsList a) (readable m a) (writable m a) e m)
    (hn : count m a ≤ validatorLimit) (hcap : required m a ≤ a.extent)
    (hr : Run (fetchAt zBytes zInstrAt c) (entered e m a c) t f)
    (hg : LeafGuarantees e m a c f t) :
    Prefix e f ((countPath e ++ preparationPath e c) ++ t)
      (callEvents e a ++ accessList (leafObs e m a c t)) := by
  have hp := callPath e m a he hm ha hn hcap
  have ho : observe e.cpu (((countPath e ++ preparationPath e c) ++ t).map Prod.snd) =
        observe e.cpu ((countPath e ++ preparationPath e c).map Prod.snd) ++ leafObs e m a c t := by
    rw [List.map_append, observe_append, run_foldl_eq hp.walked]
  refine ⟨hp.walked.append (reuseLeafRun hm hr), ?_, ?_⟩
  · rw [ho]
    simp only [accessList, List.flatMap_append]
    change accessList (observe e.cpu ((countPath e ++ preparationPath e c).map Prod.snd)) ++ _ = _
    rw [hp.accesses]
  · intro ob hob
    rw [ho, List.mem_append] at hob
    rcases hob with hb | hz
    · exact hp.stack _ hb
    · have hz' := Nat.le_trans (stackUse_at_least (leafEnv e m a c) _ _ hz) hg.stack
      change (((entered e m a c).regs.get .rsp) + 8 - ob.1.regs.get .rsp).toNat ≤ 8 at hz'
      rw [show (entered e m a c).regs.get .rsp = callSP e by
        simp only [entered, put, Regs.get_set_same]] at hz'
      let x := callSP e + 8 - ob.1.regs.get .rsp
      change x.toNat ≤ 8 at hz'
      have heq : sp e + 8 - ob.1.regs.get .rsp = x + 16 := by
        dsimp only [x, callSP]; bv_omega
      rw [heq, BitVec.toNat_add]
      change (x.toNat + 16) % (2 ^ 64) ≤ 24
      rw [Nat.mod_eq_of_lt (by omega)]
      omega

abbrev successPath (e : Env) (c : Val) (t : List (Val × Instr)) : List (Val × Instr) :=
  ((countPath e ++ preparationPath e c) ++ t) ++ [(e.base + 67, jumpDone)] ++ epiloguePath e

theorem successCloses (e : Env) (c : Val) (t : List (Val × Instr))
    (hc : closes 0 t = true) :
    closes 0 (successPath e c t) = true := by
  have hs := continuesAfterLeaf hc (suffix := [(e.base + 67, jumpDone)] ++ epiloguePath e) rfl
  simpa only [successPath, List.append_assoc, countPath, preparationPath, closes,
    List.cons_append, List.nil_append, isCall, isReturn, Bool.false_eq_true, ↓reduceIte] using hs

theorem finishSuccess (e : Env) (m : Memory) (a : Args) (he : Entry m a)
    {c : Val} {f : Cpu} {t : List (Val × Instr)} (hm : Match e c)
    (ha : Admissible (argsList a) (readable m a) (writable m a) e m)
    (hn : count m a ≤ validatorLimit) (hcap : required m a ≤ a.extent)
    (hr : Run (fetchAt zBytes zInstrAt c) (entered e m a c) t f)
    (hc : closes 0 t = true) (hg : LeafGuarantees e m a c f t) (hf : Returned (leafEnv e m a c) f) :
    Prefix e (frameReturn e (atPC e f 81)) (successPath e c t)
      ((callEvents e a ++ accessList (leafObs e m a c t)) ++ [⟨false, sp e, 8⟩]) := by
  have hcode := leafPreservesOuterCode e m a he hm ha hn hcap hg
  have hret := callerReturnStillSaved e m a he hm ha hn hcap hg
  have hpc : f.rip = e.base + 67 := hf.1.trans (returnWord e m a hm ha)
  have hs : f.regs.get .rsp = frameSP e := by
    calc
      _ = callSP e + 8 := hf.2.1
      _ = _ := by dsimp only [callSP, frameSP]; bv_omega
  have hnot : ¬calleeCode c (e.base + 67) := by
    intro h
    apply hm.calleeApart _ h
    unfold code
    rw [hm.size]
    have hsub : e.base + 67 - e.base = 67 := by bv_omega
    rw [hsub]
    decide
  have hl := leafReturnsLive hr hc hpc hnot
  have hp := prefixWithLeaf e m a he hm ha hn hcap hr hg
  have hj := jumpAfterLeaf e hm hp hl hpc hs hcode
  exact epilogue e m a hm ha hj rfl hl hs hret hcode

end Lantern.Proofs.X86_64.lantern_zero_deltas
