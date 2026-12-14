import LanternProofs.ARM64.lantern_zero_deltas.Call

namespace Lantern.Proofs.ARM64.lantern_zero_deltas

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ZeroDeltas
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxHeartbeats 1700000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
attribute [local irreducible] count Zero.count

def leafArgs (e : Env) (a : Args) : Zero.Args :=
  ⟨(savedLength e).toNat, (addr (a.list + 24)).toNat⟩

def leafEnv (e : Env) (m : Lantern.Reference.Memory) (a : Args) (c : BitVec 64) : Env where
  state := inLeaf e m a c
  prog := Program.ofWords c calleeWords.toList
  base := c
  textBytes := 4 * calleeWords.size
  calleeName := e.calleeName
  mkEvent := mkEvent
  stackBytes := 0
  entryOffset := 0

abbrev staged (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Lantern.Reference.Memory :=
  (callMem e m a).read8

theorem stageCount (e : Env) (m : Lantern.Reference.Memory) (a : Args) (ha : Admitted e m a)
    (hn : count m a ≤ validatorLimit) : Zero.count (staged e m a) (leafArgs e a) = 8 * count m a := by
  unfold Zero.count
  change u64At (staged e m a) (savedLength e).toNat = _
  have hh : addr (savedLength e).toNat = savedLength e := by simp only [addr, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have h := readLE_write64 (publish e m a) (savedLength e).toNat (addr (8 * count m a)) (stageFits e m a ha)
  rw [hh] at h
  change u64At (staged e m a) (savedLength e).toNat = _ at h
  rw [h]
  have hfit := required_fits hn
  unfold required at hfit
  exact Nat.mod_eq_of_lt (by omega)

theorem payloadExact (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a)
    (hcap : sufficient m a) (hn : 0 < count m a) : (addr (a.list + 24)).toNat = a.list + 24 := by
  have h := (layoutFits m a he hcap).2.2
  unfold Fits at h
  exact Nat.mod_eq_of_lt (by omega)

theorem leafWritable (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : Admitted e m a) (he : Entry m a)
    (hcap : sufficient m a) (hn : count m a ≤ validatorLimit) (p : Lantern.Reference.Address) :
    Zero.writable (staged e m a) (leafArgs e a) p ↔ Within (a.list + 24) (8 * count m a) p := by
  unfold Zero.writable
  rw [stageCount e m a ha hn]
  by_cases h : count m a = 0
  · simp only [h, Nat.mul_zero, Within]
    omega
  · rw [show (leafArgs e a).dst = a.list + 24 from payloadExact m a he hcap (Nat.pos_of_ne_zero h)]

theorem payloadSubset (m : Lantern.Reference.Memory) (a : Args) (hcap : sufficient m a)
    {p : Lantern.Reference.Address} (h : Within (a.list + 24) (8 * count m a) p) :
    writable m a p := by
  unfold sufficient required at hcap
  unfold writable Within at *
  omega

theorem leafEntry (e : Env) (m : Lantern.Reference.Memory) (a : Args) (ha : Admitted e m a)
    (he : Entry m a) (hcap : sufficient m a) (hn : count m a ≤ validatorLimit) :
    Zero.Entry (staged e m a) (leafArgs e a) := by
  have hsp := ha.spAligned
  have hroom := ha.stackRoom
  have hlist := he.listAligned
  have hfit := (layoutFits m a he hcap).2.2
  have hstack := stageAddress e m a ha
  have hstage : (leafArgs e a).length % 8 = 0 := by
    change (savedLength e).toNat % 8 = 0
    rw [hstack]
    omega
  refine ⟨hstage, stageFits e m a ha, (addr (a.list + 24)).isLt, ?_, ?_, ?_⟩
  · change (addr (a.list + 24)).toNat % 8 = 0
    rw [BitVec.toNat_ofNat]
    omega
  · rw [stageCount e m a ha hn]
    by_cases hh : count m a = 0
    · unfold Fits
      simp only [hh, Nat.mul_zero, Nat.add_zero]
      exact Nat.le_of_lt (addr (a.list + 24)).isLt
    · rw [show (leafArgs e a).dst = a.list + 24 from payloadExact m a he hcap (Nat.pos_of_ne_zero hh)]
      exact hfit
  · rw [stageCount e m a ha hn]
    by_cases hh : count m a = 0
    · exact .inl (by simp [hh])
    · right
      have hp : (leafArgs e a).dst = a.list + 24 := payloadExact m a he hcap (Nat.pos_of_ne_zero hh)
      rw [hp]
      change a.list + 24 + 8 * count m a ≤ (savedLength e).toNat ∨
        (savedLength e).toNat + 8 ≤ a.list + 24
      by_contra! hh'
      have hl := stageFits e m a ha
      unfold Fits at hfit hl
      let q := max (a.list + 24) (savedLength e).toNat
      have hq : q < 2 ^ 64 := by dsimp only [q]; omega
      have heq : (addr q).toNat = q := Nat.mod_eq_of_lt hq
      have hs : stack e (addr q) := stageStack e m a ha (by
        unfold Within
        rw [heq]
        dsimp only [q]
        omega)
      have hw : writable m a (addr q) := payloadSubset m a hcap (by
        unfold Within
        rw [heq]
        dsimp only [q]
        omega)
      exact (ha.stackApart _ hs).2.2 hw

theorem cannotWriteCode (mem : Arm64.Memory) (p : Lantern.Reference.Address)
    (h : mem.canWrite p 1 = false) (hw : mem.canWrite p 1 = true) : False :=
  Bool.noConfusion (h.symm.trans hw)

theorem leafCodeLoaded (e : Env) (m : Lantern.Reference.Memory) (a : Args) (ha : Admitted e m a)
    (he : Entry m a) (hcap : sufficient m a) {c : BitVec 64} (hm : Match e c) :
    (leafEnv e m a c).prog.CodeLoaded (callMem e m a) := by
  apply protectedCodeLoaded e m a ha hm.calleeLoaded _ (callPerm e m a) (callNoLazy e m a)
  intro i hi
  have hsize : (Program.ofWords c calleeWords.toList).code.length = 4 * calleeWords.size := by
    rw [ofWords_code_length]; rfl
  rw [hsize] at hi
  have hcl := hm.calleeLoaded
  unfold Program.CodeLoaded at hcl
  have hfits : Fits c.toNat (4 * calleeWords.size) := by
    have hb := hcl.2.1
    rwa [ofWords_code_length] at hb
  have hp : Within c.toNat (4 * calleeWords.size) (c + addr i) := by
    have hv : (addr i).toNat = i := Nat.mod_eq_of_lt (by unfold Fits at hfits; omega)
    unfold Fits at hfits
    unfold Within
    rw [BitVec.toNat_add, hv, Nat.mod_eq_of_lt (by omega)]
    omega
  apply callSafe e m a ha he hcap
  · exact fun hs => cannotWriteCode _ _ (hm.calleeReadOnly _ hp) (ha.stackPerm _ hs).2
  · exact fun hw => cannotWriteCode _ _ (hm.calleeReadOnly _ hp) (ha.writePerm _ hw).2

theorem leafAdmitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) (ha : Admitted e m a)
    (he : Entry m a) (hcap : sufficient m a) (hn : count m a ≤ validatorLimit) {c : BitVec 64} (hm : Match e c) :
    Admissible (Zero.argsList (leafArgs e a)) 0 (Zero.readable (staged e m a) (leafArgs e a))
      (Zero.writable (staged e m a) (leafArgs e a)) (leafEnv e m a c) (staged e m a) := by
  have permRead (p : Lantern.Reference.Address) (hr : e.state.mem.canRead p 1 = true) :
      (callMem e m a).canRead p 1 = true :=
    permitReadAfterWrite _ _ _ _ (permitReadAfterWrite _ _ _ _ (permitReadAfterWrite _ _ _ _
      (permitReadAfterWrite _ _ _ _ (permitReadAfterWrite _ _ _ _ hr))))
  have regPC (s : State) (k : Nat) (v : BitVec 64) : reg (s.setPC v) k = reg s k := rfl
  have eq (x : BitVec 64) : addr x.toNat = x := by simp only [addr, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hcl := hm.calleeLoaded
  unfold Program.CodeLoaded at hcl
  have hFit : c.toNat + 4 * calleeWords.size ≤ 2 ^ 64 := by
    have hb := hcl.2.1
    rwa [ofWords_code_length] at hb
  refine ⟨leafCodeLoaded e m a ha he hcap hm, hFit, ha.running, by simp [leafEnv],
    fun _ => rfl, by simp [Zero.argsList], ?_, ?_, frameAligned e m a ha, rfl,
    Nat.zero_le _, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have hh : i < 2 := hi
    interval_cases i
    · change reg (inLeaf e m a c) 0 = addr (savedLength e).toNat
      rw [eq]
      simp only [inLeaf, regPC, regPutOther _ 30 0 _ (by decide), atCall,
        regAdvance, regPutOther _ 1 0 _ (by decide), afterArg0, regPutSame _ 0 _ (by decide)]
    · change reg (inLeaf e m a c) 1 = addr (addr (a.list + 24)).toNat
      rw [eq]
      simp only [inLeaf, regPC, regPutOther _ 30 1 _ (by decide), atCall,
        regAdvance, regPutSame _ 1 _ (by decide)]
  · intro i hi
    simp only [Zero.argsList, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi
    · rw [hi]
      exact (savedLength e).isLt
    · rw [hi]
      exact (addr (a.list + 24)).isLt
  · intro p hp
    unfold stack leafEnv at hp
    simp only [Nat.sub_zero] at hp
    omega
  · intro p hw hp
    have hz := hm.calleeReadOnly p hp
    exact cannotWriteCode _ _ hz (ha.writePerm _ (payloadSubset m a hcap ((leafWritable e m a ha he hcap hn _).mp hw))).2
  · intro p hp
    unfold stack leafEnv at hp
    simp only [Nat.sub_zero] at hp
    omega
  · intro p hr
    exact permRead p (ha.stackPerm _ (stageStack e m a ha hr)).1
  · intro p hw
    have hp := ha.writePerm _ (payloadSubset m a hcap ((leafWritable e m a ha he hcap hn _).mp hw))
    exact ⟨permRead p hp.1, permitWriteAfterWrite _ _ _ _ _ (permitWriteAfterWrite _ _ _ _ _
      (permitWriteAfterWrite _ _ _ _ _ (permitWriteAfterWrite _ _ _ _ _ (permitWriteAfterWrite _ _ _ _ _ hp.2))))⟩

theorem leafReplayImage (e : Env) (m : Lantern.Reference.Memory) (a : Args) (c : BitVec 64) :
    Lantern.ARM64.lantern_zero.ReplayImage (leafEnv e m a c) := by
  refine ⟨rfl, rfl, ?_, rfl⟩
  intro i s hi
  cases i <;> first | rfl | contradiction

theorem leafEval (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a)
    {c : BitVec 64} (hm : Match e c) (ha : Admitted e m a)
    (hn : count m a ≤ validatorLimit) (hc : sufficient m a) :
    ∃ f,
      DWalk (leafEnv e m a c).prog mkEvent 0 (inLeaf e m a c) f
        (Lantern.ARM64.lantern_zero.expectedEvents (leafEnv e m a c) (staged e m a) (leafArgs e a)) ∧
      Zero.spec.Guarantees .arm64 Lantern.ARM64.lantern_zero.stepBound (stack (leafEnv e m a c))
        (staged e m a) (leafArgs e a)
        (project (leafEnv e m a c) f
          (Lantern.ARM64.lantern_zero.expectedEvents (leafEnv e m a c) (staged e m a) (leafArgs e a))) ∧
      Returned (leafEnv e m a c) f ∧
      Lantern.ARM64.lantern_zero.floatState f = Lantern.ARM64.lantern_zero.floatState (inLeaf e m a c) ∧
      Lantern.ARM64.lantern_zero.PreservesMetadata (callMem e m a) f.mem :=
  Lantern.ARM64.lantern_zero.eval_fn_with_metadata (leafEnv e m a c) (staged e m a) (leafArgs e a)
    (leafEntry e m a ha he hc hn) (leafReplayImage e m a c) (leafAdmitted e m a ha he hc hn hm)

end Lantern.Proofs.ARM64.lantern_zero_deltas
