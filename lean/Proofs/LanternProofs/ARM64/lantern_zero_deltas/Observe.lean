import LanternProofs.ARM64.lantern_zero_deltas.Result

namespace Lantern.Proofs.ARM64.lantern_zero_deltas

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ZeroDeltas
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
attribute [local irreducible] count

abbrev EventAt (e : Env) (i : Nat) (low : BitVec 64) (access : List DataAccess := [])
    (target : Option (BitVec 64) := none) : Event :=
  ⟨pc e i, low, access, target⟩

def canonicalCount (e : Env) (a : Args) : List Event :=
  [EventAt e 0 e.state.sp [⟨true, frame e, 8⟩, ⟨true, frame e + 8#64, 8⟩],
   EventAt e 1 (frame e), EventAt e 2 (frame e) [⟨false, addr a.countPtr, 8⟩],
   EventAt e 3 (frame e), EventAt e 4 (frame e), EventAt e 5 (frame e)]

def canonicalCapacity (e : Env) (a : Args) : List Event :=
  [EventAt e 6 (frame e), EventAt e 7 (frame e), EventAt e 8 (frame e) [⟨false, addr a.list, 8⟩],
   EventAt e 9 (frame e), EventAt e 10 (frame e)]

def canonicalCall (e : Env) (a : Args) (c : BitVec 64) : List Event :=
  [EventAt e 11 (frame e),
   EventAt e 12 (frame e) [⟨true, addr (a.list + 8), 8⟩, ⟨true, addr (a.list + 16), 8⟩],
   EventAt e 13 (frame e) [⟨true, savedLength e, 8⟩],
   EventAt e 14 (frame e), EventAt e 15 (frame e), EventAt e 16 (frame e) [] (some c)]

def canonicalReturn (e : Env) : List Event :=
  [EventAt e 21 (frame e) [⟨false, frame e, 8⟩, ⟨false, frame e + 8#64, 8⟩],
   EventAt e 22 e.state.sp]

def canonicalTrace (e : Env) (m : Lantern.Reference.Memory) (a : Args) (c : BitVec 64) : List Event :=
  canonicalCount e a ++
    if validatorLimit < count m a then
      [EventAt e 18 (frame e), EventAt e 19 (frame e)] ++ canonicalReturn e
    else canonicalCapacity e a ++
      if a.extent < required m a then
        EventAt e 20 (frame e) :: canonicalReturn e
      else canonicalCall e a c ++
        (leafEvents e m a c ++ (EventAt e 17 (frame e) :: canonicalReturn e))

theorem pcCount (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    {c : BitVec 64} (ha : Admitted e m a) (hm : Match e c) :
    e.state.pc = pc e 0 ∧ (savedFrame e).pc = pc e 1 ∧ (afterFrame e).pc = pc e 2 ∧
      (afterCount e m a).pc = pc e 3 ∧ (afterLimit e m a).pc = pc e 4 ∧
      (afterCmp e m a).pc = pc e 5 := by
  have h₀ : e.state.pc = pc e 0 := by rw [ha.pc, hm.offset]
  have h₁ : (savedFrame e).pc = pc e 1 := pcAdvance e h₀
  have h₂ : (afterFrame e).pc = pc e 2 := pcAdvance e h₁
  have h₃ : (afterCount e m a).pc = pc e 3 := pcAdvance e h₂
  have h₄ : (afterLimit e m a).pc = pc e 4 := pcAdvance e h₃
  exact ⟨h₀, h₁, h₂, h₃, h₄, pcAdvance e h₄⟩

theorem observeCount (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    {c : BitVec 64} (ha : Admitted e m a) (hm : Match e c) :
    countEvents e m a c = canonicalCount e a := by
  obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅⟩ := pcCount e m a ha hm
  have harg : reg (afterFrame e) 0 = addr a.countPtr := by
    change reg (put (savedFrame e) 29 (frame e)) 0 = _
    rw [regPutOther _ 29 0 _ (by decide)]
    exact ha.argRegs 0 (by simp [argsList])
  have hstack : e.state.sp + (-32#64) = frame e := by rw [frame, BitVec.sub_eq_add_neg]
  have hv : dataAccesses (inst e c 2) (afterFrame e) = [⟨false, addr a.countPtr, 8⟩] := by
    change dataAccesses (.ldr .W64 .X64 false (r 2) (.Offset (r 0) 0)) (afterFrame e) = _
    change [DataAccess.mk false (reg (afterFrame e) 0 + 0#64) 8] = _
    rw [harg, BitVec.add_zero]
  have hv0 : dataAccesses (inst e c 0) e.state = [⟨true, frame e, 8⟩, ⟨true, frame e + 8#64, 8⟩] := by
    change dataAccesses (.stp .W64 (r 29) (r 30) (.PreIndex .sp (-32))) e.state = _
    change [DataAccess.mk true (e.state.sp + (-32#64)) 8, DataAccess.mk true (e.state.sp + (-32#64) + 8#64) 8] = _
    rw [hstack]
  have hc0 : (mkEvent (inst e c 0) e.state).target = none := rfl
  have hc1 : (mkEvent (inst e c 1) (savedFrame e)).target = none := rfl
  have hc2 : (mkEvent (inst e c 2) (afterFrame e)).target = none := rfl
  have hc3 : (mkEvent (inst e c 3) (afterCount e m a)).target = none := rfl
  have hc4 : (mkEvent (inst e c 4) (afterLimit e m a)).target = none := rfl
  have hc5 : (mkEvent (inst e c 5) (afterCmp e m a)).target = none := rfl
  have ob {i : Nat} {s : State} (hpc : s.pc = pc e i) (hsp : s.sp = frame e)
      {act : List DataAccess} (hd : dataAccesses (inst e c i) s = act)
      (ht : (mkEvent (inst e c i) s).target = none) :
      mkEvent (inst e c i) s = EventAt e i (frame e) act := by
    change (Event.mk s.pc s.sp (dataAccesses (inst e c i) s) (mkEvent (inst e c i) s).target) = _
    rw [hpc, hsp, hd, ht]
  rw [countEvents, hm.event, canonicalCount, ob (act := []) h₁ rfl rfl hc1, ob h₂ rfl hv hc2, ob (act := []) h₃ rfl rfl hc3,
    ob (act := []) h₄ rfl rfl hc4, ob (act := []) h₅ rfl rfl hc5]
  change Event.mk e.state.pc e.state.sp (dataAccesses (inst e c 0) e.state) (mkEvent (inst e c 0) e.state).target :: _ = _
  rw [h₀, hv0, hc0]

theorem regListCapacity (e : Env) (m : Lantern.Reference.Memory) (a : Args) (ha : Admitted e m a) :
    reg (capacityBranch e m a) 1 = addr a.list := by
  have harg : reg e.state 1 = addr a.list := ha.argRegs 1 (by simp [argsList])
  have rgPC (s : State) (p : BitVec 64) : reg (s.setPC p) 1 = reg s 1 := rfl
  have rgFlags (s : State) (p : Arm64.PState) : reg (s.setPState p) 1 = reg s 1 := rfl
  have rgSP (s : State) (p : BitVec 64) : reg (s.writeReg64 .sp p) 1 = reg s 1 := rfl
  simp only [capacityBranch, countBranch, rgPC, afterCmpCapacity, afterSize, afterRequired,
    afterShift, afterCmp, afterLimit, afterCount, afterFrame, savedFrame, regAdvance, rgFlags,
    regPutOther _ 5 1 _ (by decide), regPutOther _ 4 1 _ (by decide), regPutOther _ 3 1 _ (by decide),
    regPutOther _ 2 1 _ (by decide), regPutOther _ 29 1 _ (by decide), rgSP, regSetMem, harg]

theorem eventAt {e : Env} {c : BitVec 64} {i : Nat} {s : State} {low : BitVec 64}
    {act : List DataAccess} {target : Option (BitVec 64)}
    (hp : s.pc = pc e i) (hs : s.sp = low) (ha : dataAccesses (inst e c i) s = act)
    (ht : (mkEvent (inst e c i) s).target = target) :
    mkEvent (inst e c i) s = EventAt e i low act target := by
  change (Event.mk s.pc s.sp (dataAccesses (inst e c i) s) (mkEvent (inst e c i) s).target) = _
  rw [hp, hs, ha, ht]

theorem observeCapacity (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    {c : BitVec 64} (ha : Admitted e m a) (hm : Match e c) (hn : count m a ≤ validatorLimit) :
    capacityEvents e m a c = canonicalCapacity e a := by
  have h₆ : (countBranch e m a).pc = pc e 6 := by
    simp only [countBranch, ite_eq_right (Nat.not_lt.mpr hn)]
    rfl
  have h₇ : (afterShift e m a).pc = pc e 7 := pcAdvance e h₆
  have h₈ : (afterRequired e m a).pc = pc e 8 := pcAdvance e h₇
  have h₉ : (afterSize e m a).pc = pc e 9 := pcAdvance e h₈
  have h₁₀ : (afterCmpCapacity e m a).pc = pc e 10 := pcAdvance e h₉
  have hd : dataAccesses (inst e c 8) (afterRequired e m a) = [⟨false, addr a.list, 8⟩] := by
    have hr : reg (afterRequired e m a) 1 = addr a.list :=
      regListCapacity e m a ha
    change dataAccesses (.ldr .W64 .X64 false (r 5) (.Offset (r 1) 0)) (afterRequired e m a) = _
    change [DataAccess.mk false (reg (afterRequired e m a) 1 + 0#64) 8] = _
    rw [hr, BitVec.add_zero]
  rw [capacityEvents, hm.event, canonicalCapacity, eventAt (c := c) (low := frame e) (act := []) (target := none) h₆ rfl rfl rfl,
    eventAt (c := c) (low := frame e) (act := []) (target := none) h₇ rfl rfl rfl, eventAt (low := frame e) (target := none) h₈ rfl hd rfl,
    eventAt (c := c) (low := frame e) (act := []) (target := none) h₉ rfl rfl rfl, eventAt (c := c) (low := frame e) (act := []) (target := none) h₁₀ rfl rfl rfl]

theorem observeCall (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    {c : BitVec 64} (ha : Admitted e m a) (hm : Match e c) (hc : sufficient m a) :
    callEvents e m a c = canonicalCall e a c := by
  unfold sufficient at hc
  have h₁₁ : (capacityBranch e m a).pc = pc e 11 := by
    simp only [capacityBranch, ite_eq_right (Nat.not_lt.mpr hc)]
    rfl
  have h₁₂ : (afterOffset e m a).pc = pc e 12 := pcAdvance e h₁₁
  have h₁₃ : (afterPublish e m a).pc = pc e 13 := pcAdvance e h₁₂
  have h₁₄ : (afterStage e m a).pc = pc e 14 := pcAdvance e h₁₃
  have h₁₅ : (afterArg0 e m a).pc = pc e 15 := pcAdvance e h₁₄
  have h₁₆ : (atCall e m a).pc = pc e 16 := pcAdvance e h₁₅
  have hr : reg (afterOffset e m a) 1 = addr a.list := by
    simp only [afterOffset, regAdvance, regPutOther _ 4 1 _ (by decide), regListCapacity e m a ha]
  have hadd : addr a.list + 8#64 = addr (a.list + 8) := by simp only [addr, ← BitVec.ofNat_add]
  have hadd2 : addr a.list + 8#64 + 8#64 = addr (a.list + 16) := by
    rw [BitVec.add_assoc]; simp only [addr, ← BitVec.ofNat_add]
  have hd : dataAccesses (inst e c 12) (afterOffset e m a) =
      [⟨true, addr (a.list + 8), 8⟩, ⟨true, addr (a.list + 16), 8⟩] := by
    change dataAccesses (.stp .W64 (r 4) (r 2) (.Offset (r 1) 8)) (afterOffset e m a) = _
    change [DataAccess.mk true (reg (afterOffset e m a) 1 + 8#64) 8,
      DataAccess.mk true (reg (afterOffset e m a) 1 + 8#64 + 8#64) 8] = _
    rw [hr, hadd2, hadd]
  have hd2 : dataAccesses (inst e c 13) (afterPublish e m a) = [⟨true, savedLength e, 8⟩] := rfl
  have ht : (mkEvent (inst e c 16) (atCall e m a)).target = some c := by
    change some ((atCall e m a).pc + ((callImm e.base c).signExtend 64 <<< 2)) = some c
    rw [h₁₆]
    exact congrArg some hm.calleePlacement
  rw [callEvents, hm.event, canonicalCall, eventAt (c := c) (low := frame e) (act := []) (target := none) h₁₁ rfl rfl rfl,
    eventAt (low := frame e) (target := none) h₁₂ rfl hd rfl, eventAt (low := frame e) (target := none) h₁₃ rfl hd2 rfl, eventAt (c := c) (low := frame e) (act := []) (target := none) h₁₄ rfl rfl rfl,
    eventAt (c := c) (low := frame e) (act := []) (target := none) h₁₅ rfl rfl rfl, eventAt (low := frame e) (act := []) h₁₆ rfl rfl ht]

theorem observeReturn (e : Env) {c : BitVec 64} (hm : Match e c) {s : State}
    (hp : s.pc = pc e 21) (hsp : s.sp = frame e) : returnEvents e c s = canonicalReturn e := by
  have hf : (afterRestore e s).pc = pc e 22 := pcAdvance e hp
  have hd : dataAccesses (inst e c 21) s = [⟨false, frame e, 8⟩, ⟨false, frame e + 8#64, 8⟩] := by
    change dataAccesses (.ldp .W64 false (r 29) (r 30) (.PostIndex .sp 32)) s = _
    change [DataAccess.mk false s.sp 8, DataAccess.mk false (s.sp + 8#64) 8] = _
    rw [hsp]
  rw [returnEvents, hm.event, canonicalReturn, eventAt (target := none) hp hsp hd rfl,
    eventAt (c := c) (low := e.state.sp) (act := []) (target := none) hf rfl rfl rfl]

theorem observeInvalid (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    {c : BitVec 64} (ha : Admitted e m a) (hm : Match e c) (hn : validatorLimit < count m a) :
    invalidEvents e m a c = canonicalTrace e m a c := by
  have hp : (countBranch e m a).pc = pc e 18 := by
    simp only [countBranch, ite_eq_left hn]
    rfl
  have hp19 : (afterInvalid e m a).pc = pc e 19 := pcAdvance e hp
  rw [invalidEvents, canonicalTrace, ite_eq_left hn, observeCount e m a ha hm,
    observeReturn e hm (s := invalidJoin e m a) rfl rfl]
  rw [hm.event, eventAt (c := c) (low := frame e) (act := []) (target := none) hp rfl rfl rfl,
    eventAt (c := c) (low := frame e) (act := []) (target := none) hp19 rfl rfl rfl, List.append_assoc]

theorem observeShort (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    {c : BitVec 64} (ha : Admitted e m a) (hm : Match e c)
    (hn : count m a ≤ validatorLimit) (hc : a.extent < required m a) :
    shortEvents e m a c = canonicalTrace e m a c := by
  have hp : (capacityBranch e m a).pc = pc e 20 := by
    simp only [capacityBranch, ite_eq_left hc]
    rfl
  have hp21 : (shortJoin e m a).pc = pc e 21 := pcAdvance e hp
  rw [shortEvents, canonicalTrace, ite_eq_right (Nat.not_lt.mpr hn), ite_eq_left hc,
    observeCount e m a ha hm, observeCapacity e m a ha hm hn, observeReturn e hm hp21 rfl]
  rw [hm.event, eventAt (c := c) (low := frame e) (act := []) (target := none) hp rfl rfl rfl]

theorem observeSuccess (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    {c : BitVec 64} (ha : Admitted e m a) (hm : Match e c)
    (hn : count m a ≤ validatorLimit) (hc : sufficient m a) {f : State}
    (hf : Returned (leafEnv e m a c) f) :
    successEvents e m a c f = canonicalTrace e m a c := by
  have hp : f.pc = pc e 17 := hf.1.trans (leafReturnPC e m a c)
  have hs : f.sp = frame e := hf.2.1
  have hc' : ¬a.extent < required m a := Nat.not_lt.mpr hc
  rw [successEvents, canonicalTrace, ite_eq_right (Nat.not_lt.mpr hn), ite_eq_right hc',
    observeCount e m a ha hm, observeCapacity e m a ha hm hn, observeCall e m a ha hm hc,
    observeReturn e hm (s := afterJoin e f) rfl hs]
  rw [hm.event, eventAt (c := c) (act := []) (target := none) hp hs rfl rfl]

end Lantern.Proofs.ARM64.lantern_zero_deltas
