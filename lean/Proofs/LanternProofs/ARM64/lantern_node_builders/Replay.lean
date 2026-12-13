import LanternProofs.ARM64.lantern_node_builders.Facts
import LanternReference.SaturatingSub

namespace Lantern.Proofs.ARM64.lantern_node_builders

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_node_builders
open Lantern.Reference Lantern.Reference.NodeBuilders
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 12000
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false

def prefixSteps (p : Preset) : Nat := if p == .mainnet then 2 else 1

def readOffset (a : Args) : List DataAccess := [⟨false, addr (a.state + buildersRef a.preset), 8⟩]
def readCount (a : Args) : List DataAccess := [⟨false, addr (a.state + buildersRef a.preset + 8), 8⟩]
def writePair (a : Args) : List DataAccess := [⟨true, addr a.out, 8⟩, ⟨true, addr (a.out + 8), 8⟩]
def writeStride (a : Args) : List DataAccess := [⟨true, addr (a.out + 16), 8⟩]

def accesses (a : Args) (i : Nat) : List DataAccess :=
  if hasBuilders a.fork then
    let k := prefixSteps a.preset
    if i == k + 1 then readOffset a
    else if i == k + 2 then readCount a
    else if i == k + 3 then writePair a
    else if i == k + 5 then writeStride a
    else []
  else []

def events (e : Env) (a : Args) : List Event :=
  (List.range (words a.preset a.fork).size).map fun i => atIndex e i (accesses a i)

structure Complete (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  final : State
  walked : DWalk e.prog e.mkEvent 0 e.state final (events e a)
  abi : machine.returned e final
  output : result m a (value final 0).toNat final.mem.read8
  unchanged : ∀ x, ¬writable m a x → final.mem.read8 x = m x

theorem storeSlot {a : Args} {m : Lantern.Reference.Memory} (he : Entry m a)
    (mem : Arm64.Memory) (i j : Nat) (hi : i ≤ 16) (hj : j ≤ 16)
    (apart : i + 8 ≤ j ∨ j + 8 ≤ i) (v : BitVec 64) :
    u64At (mem.write64 (addr (a.out + j)) v).read8 (a.out + i) =
      u64At mem.read8 (a.out + i) := by
  apply Lantern.Reference.SaturatingSub.u64At_of_sameBytes
  intro k hk
  apply read8_write64_outside _ _ (outFits he hj)
  have fit := outFits he hi
  unfold Fits at fit
  unfold Within
  change ¬ (a.out + j ≤ (a.out + i + k) % 2^64 ∧ (a.out + i + k) % 2^64 < a.out + j + 8)
  rw [Nat.mod_eq_of_lt (by omega : a.out + i + k < 2^64)]
  omega

theorem statePreserved {a : Args} {m after : Lantern.Reference.Memory} (he : Entry m a)
    (frame : ∀ x, ¬writable m a x → after x = m x) : SameBytes m after a.state a.stateBytes := by
  intro i hi
  apply frame
  have fit := he.stateFits
  have apart := he.apart
  unfold Fits Apart at *
  unfold writable Within
  change ¬ (a.out ≤ (a.state + i) % 2^64 ∧ (a.state + i) % 2^64 < a.out + outBytes)
  rw [Nat.mod_eq_of_lt (by omega : a.state + i < 2^64)]
  omega

theorem inactiveExecution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : admitted e m a) (inactive : hasBuilders a.fork = false) : Nonempty (Complete e m a) := by
  have count : (words a.preset a.fork).size = 2 := by simp [words, inactive, words0]
  have ins0 : (instructions a.preset a.fork)[0]! = movz 0 66 := by simp [instructions, inactive]
  have ins1 : (instructions a.preset a.fork)[1]! = iRet := by simp [instructions, inactive]
  let s0 := entryPoint ha []
  let s1 := regPoint s0 0 (by decide) 66 []
  let final := s1.state.setPC (value s1.state 30)
  have last := retAt ha.1 s1 (by rw [count]; decide) ins1
  have walked := stepAt ha.1 s0 (by rw [count]; decide) (movz 0 66) ins0 rfl rfl
    (eventAt s0 rfl rfl) (show e.prog.evalInst (movz 0 66) s0.state = s1.state from moveZero _ _ _ _) last.1
  have status : value final 0 = 66 := putValue _ _ _ (by decide)
  refine ⟨⟨final, ?_, last.2, ?_, fun p _ => ha.2.memory p⟩⟩
  · have h : DWalk e.prog e.mkEvent 0 e.state final _ := walked
    simpa [events, count, accesses, inactive, List.range_succ] using h
  · exact ⟨fun i _ => ha.2.memory _, by simp only [inactive, Bool.false_eq_true, ite_false, status]; exact
      ⟨rfl, fun i _ => ha.2.memory _⟩⟩

structure Prefix (e : Env) (a : Args) where
  out : Observed e (prefixSteps a.preset) []
  mem : out.state.mem = e.state.mem
  arg0 : value out.state 0 = addr a.state
  arg1 : value out.state 1 = addr a.out
  off : value out.state 16 = addr (buildersRef a.preset)
  append : ∀ {f tail}, DWalk e.prog e.mkEvent 0 out.state f tail →
    DWalk e.prog e.mkEvent 0 e.state f
      (((List.range (prefixSteps a.preset)).map fun i => atIndex e i []) ++ tail)

private theorem observedCast {e : Env} {i j : Nat} {d : List DataAccess} (h : i = j)
    (s : Observed e i d) : (h ▸ s : Observed e j d).state = s.state := by cases h; rfl

private theorem startPrefix (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : admitted e m a) (active : hasBuilders a.fork = true) : Nonempty (Prefix e a) := by
  cases hp : a.preset
  · let s0 := entryPoint ha []
    let s1 := regPoint s0 16 (by decide) 0xc4f8 []
    let s2 := regPoint s1 16 (by decide) 0x29c4f8 []
    have count : (words a.preset a.fork).size = 10 := by simp [words, active, hp, words1]
    have movLow : (instructions a.preset a.fork)[0]! = movz 16 0xc4f8 := by
      simp [instructions, active, offsetPrefix, hp]
    have movHigh : (instructions a.preset a.fork)[1]! = movk 16 0x29 := by
      simp [instructions, active, offsetPrefix, hp]
    have ho : value s2.state 16 = addr (buildersRef a.preset) := by
      rw [hp]
      exact putValue _ _ _ (by decide)
    let b : Observed e (prefixSteps a.preset) [] := (show 2 = prefixSteps a.preset by simp [prefixSteps, hp]) ▸ s2
    have bs : b.state = s2.state := observedCast _ _
    refine ⟨⟨b, ?_, ?_, ?_, ?_, ?_⟩⟩
    · rw [bs]; rfl
    · rw [bs]
      exact (putOther _ _ _ _ (by decide) (by decide) (by decide)).trans
        ((putOther _ _ _ _ (by decide) (by decide) (by decide)).trans (argState ha))
    · rw [bs]
      exact (putOther _ _ _ _ (by decide) (by decide) (by decide)).trans
        ((putOther _ _ _ _ (by decide) (by decide) (by decide)).trans (argOut ha))
    · exact bs.symm ▸ ho
    · intro f tail rest
      rw [bs] at rest
      have h1 := stepAt ha.1 s1 (by rw [count]; decide) _ movHigh rfl rfl (eventAt s1 rfl rfl)
        (moveHigh _ _ (putValue _ _ _ (by decide))) rest
      have h0 := stepAt ha.1 s0 (by rw [count]; decide) _ movLow rfl rfl (eventAt s0 rfl rfl)
        (moveZero _ _ _ _) h1
      have w : DWalk e.prog e.mkEvent 0 e.state f _ := h0
      simpa [prefixSteps, hp, List.range_succ] using w
  · let s0 := entryPoint ha []
    let s1 := regPoint s0 16 (by decide) 0x2978 []
    have count : (words a.preset a.fork).size = 9 := by simp [words, active, hp, words2]
    have movLow : (instructions a.preset a.fork)[0]! = movz 16 0x2978 := by
      simp [instructions, active, offsetPrefix, hp]
    have ho : value s1.state 16 = addr (buildersRef a.preset) := by
      rw [hp]
      exact putValue _ _ _ (by decide)
    let b : Observed e (prefixSteps a.preset) [] := (show 1 = prefixSteps a.preset by simp [prefixSteps, hp]) ▸ s1
    have bs : b.state = s1.state := observedCast _ _
    refine ⟨⟨b, ?_, ?_, ?_, ?_, ?_⟩⟩
    · rw [bs]; rfl
    · rw [bs]
      exact (putOther _ _ _ _ (by decide) (by decide) (by decide)).trans (argState ha)
    · rw [bs]
      exact (putOther _ _ _ _ (by decide) (by decide) (by decide)).trans (argOut ha)
    · exact bs.symm ▸ ho
    · intro f tail rest
      rw [bs] at rest
      have h0 := stepAt ha.1 s0 (by rw [count]; decide) _ movLow rfl rfl (eventAt s0 rfl rfl)
        (moveZero _ _ _ _) rest
      have w : DWalk e.prog e.mkEvent 0 e.state f _ := h0
      simpa [prefixSteps, hp, List.range_succ] using w

private theorem activeWords (p : Preset) (f : Fork) (h : hasBuilders f = true) :
    (words p f).size = prefixSteps p + 8 := by cases p <;> simp [words, h, prefixSteps, words1, words2]

private theorem activeInstr (p : Preset) (f : Fork) (h : hasBuilders f = true) (j : Nat) :
    (instructions p f)[prefixSteps p + j]! = body[j]! := by
  cases p <;> simp [instructions, h, offsetPrefix, prefixSteps, List.getElem!_eq_getElem?_getD,
    List.getElem?_append_right, Nat.add_comm]

private theorem writeRetainsPermission (mem : Arm64.Memory) (dest v start : BitVec 64) :
    (mem.write64 dest v).canWrite start 8 = mem.canWrite start 8 := by
  simp only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, perm_write64]

private theorem activeEvents (e : Env) (a : Args) (active : hasBuilders a.fork = true) :
    let k := prefixSteps a.preset
    events e a = ((List.range k).map fun i => atIndex e i []) ++
      [atIndex e k [], atIndex e (k + 1) (readOffset a), atIndex e (k + 2) (readCount a),
       atIndex e (k + 3) (writePair a), atIndex e (k + 4) [], atIndex e (k + 5) (writeStride a),
       atIndex e (k + 6) [], atIndex e (k + 7) []] := by
  cases hp : a.preset <;>
    simp [events, accesses, active, hp, activeWords _ _ active, prefixSteps, List.range_succ]

private theorem valueAfterPC (s : State) (r : Nat) (pc : BitVec 64) :
    value (s.setPC pc) r = value s r := rfl

private theorem outputWritten {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a) (active : hasBuilders a.fork = true)
    (offset count : BitVec 64) (eqOff : offset.toNat = partOffset m a)
    (eqCount : count.toNat = partCount m a) :
    let first := e.state.mem.write64 (addr (a.out + 0)) offset
    let pair := first.write64 (addr (a.out + 8)) count
    let full := pair.write64 (addr (a.out + 16)) (addr stride)
    (∀ x, ¬writable m a x → full.read8 x = m x) ∧ result m a 0 full.read8 := by
  intro first pair full
  have frame (x : Lantern.Reference.Address) (hx : ¬writable m a x) : full.read8 x = m x := by
    dsimp only [full, pair, first]
    rw [storeFrame he _ (j := 16) (by decide) _ _ hx, storeFrame he _ (j := 8) (by decide) _ _ hx,
      storeFrame he _ (j := 0) (by decide) _ _ hx, ha.2.memory]
  refine ⟨frame, statePreserved he frame, ?_⟩
  simp only [active, ite_true]
  refine ⟨rfl, ⟨eqOff ▸ offset.isLt, ?_⟩, ⟨eqCount ▸ count.isLt, ?_⟩, ⟨by decide, ?_⟩⟩
  · change u64At full.read8 (a.out + 0) = partOffset m a
    dsimp only [full, pair]
    rw [storeSlot he _ 0 16 (by decide) (by decide) (by decide),
      storeSlot he _ 0 8 (by decide) (by decide) (by decide)]
    exact (readLE_write64 _ _ _ (outFits he (j := 0) (by decide))).trans eqOff
  · change u64At full.read8 (a.out + 8) = partCount m a
    dsimp only [full]
    rw [storeSlot he _ 8 16 (by decide) (by decide) (by decide)]
    exact (readLE_write64 _ _ _ (outFits he (j := 8) (by decide))).trans eqCount
  · exact readLE_write64 _ _ _ (outFits he (j := 16) (by decide))

theorem activeExecution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) (active : hasBuilders a.fork = true) :
    Nonempty (Complete e m a) := by
  obtain ⟨p⟩ := startPrefix e m a ha active
  let k := prefixSteps a.preset
  let ref := addr (a.state + buildersRef a.preset)
  let cnt := addr (a.state + buildersRef a.preset + 8)
  let off := e.state.mem.read64 ref
  let count := e.state.mem.read64 cnt
  let first := e.state.mem.write64 (addr (a.out + 0)) off
  let pair := first.write64 (addr (a.out + 8)) count
  let full := pair.write64 (addr (a.out + 16)) (addr stride)
  let s0 := p.out
  let s1 := regPoint s0 16 (by decide) ref (readOffset a)
  let s2 := regPoint s1 9 (by decide) off (readCount a)
  let s3 := regPoint s2 10 (by decide) count (writePair a)
  have wm0 := storeLoaded ha he ha.2.loaded (j := 0) (by decide) off
  have wm1 := storeLoaded ha he wm0 (j := 8) (by decide) count
  have wm2 := storeLoaded ha he wm1 (j := 16) (by decide) (addr stride)
  let s4 := memPoint s3 pair wm1 []
  let s5 := regPoint s4 9 (by decide) (addr stride) (writeStride a)
  let s6 := memPoint s5 full wm2 []
  let s7 := regPoint s6 0 (by decide) 0 []
  let final := s7.state.setPC (value s7.state 30)
  have ref1 : value s1.state 16 = ref := putValue _ _ _ (by decide)
  have ref2 : value s2.state 16 = ref :=
    (putOther _ _ _ _ (by decide) (by decide) (by decide)).trans ref1
  have a1 : value s1.state 1 = addr a.out :=
    (putOther _ _ _ _ (by decide) (by decide) (by decide)).trans p.arg1
  have a2 : value s2.state 1 = addr a.out :=
    (putOther _ _ _ _ (by decide) (by decide) (by decide)).trans a1
  have a3 : value s3.state 1 = addr a.out :=
    (putOther _ _ _ _ (by decide) (by decide) (by decide)).trans a2
  have a4 : value s4.state 1 = addr a.out := a3
  have a5 : value s5.state 1 = addr a.out :=
    (putOther _ _ _ _ (by decide) (by decide) (by decide)).trans a4
  have offset2 : value s2.state 9 = off := putValue _ _ _ (by decide)
  have offset3 : value s3.state 9 = off :=
    (putOther _ _ _ _ (by decide) (by decide) (by decide)).trans offset2
  have count3 : value s3.state 10 = count := putValue _ _ _ (by decide)
  have stride5 : value s5.state 9 = addr stride := putValue _ _ _ (by decide)
  have readPerm (j : Nat) (hj : j ≤ 8) : e.state.mem.canRead (addr (a.state + buildersRef a.preset + j)) 8 = true := by
    apply canRead8_of_canRead1
    intro i hi
    exact ha.2.readPerm _ (readsAllow he active hj hi)
  have writePerm (j : Nat) (hj : j ≤ 16) : e.state.mem.canWrite (addr (a.out + j)) 8 = true := by
    apply canWrite8_of_canWrite1
    intro i hi
    exact (ha.2.writePerm _ (writesAllow he hj hi)).2
  have loadOff : value s1.state 16 + 0#64 = ref := by rw [ref1, BitVec.add_zero]
  have loadCnt : value s2.state 16 + 8#64 = cnt := by
    rw [ref2]
    change addr (a.state + buildersRef a.preset) + addr 8 = addr (a.state + buildersRef a.preset + 8)
    rw [← BitVec.ofNat_add]
  have out8 : value s3.state 1 + 8#64 = addr (a.out + 8) := by
    rw [a3]
    change addr a.out + addr 8 = _
    rw [← BitVec.ofNat_add]
  have out16 : value s5.state 1 + 16#64 = addr (a.out + 16) := by
    rw [a5]
    change addr a.out + addr 16 = _
    rw [← BitVec.ofNat_add]
  have m1 : s1.state.mem = e.state.mem := p.mem
  have m2 : s2.state.mem = e.state.mem := p.mem
  have m3 : s3.state.mem = e.state.mem := p.mem
  have m5 : s5.state.mem = pair := rfl
  have step0 : e.prog.evalInst addAddr s0.state = s1.state := by
    rw [addStep]
    change put s0.state 16 (value p.out.state 0 + value p.out.state 16) = put s0.state 16 ref
    rw [p.arg0, p.off, ← BitVec.ofNat_add]
  have perm1 : s1.state.mem.canRead (value s1.state 16 + 0#64) 8 = true := by
    rw [loadOff, m1]; exact readPerm 0 (by decide)
  have step1 : e.prog.evalInst (loadRef 9 0#64) s1.state = s2.state := by
    rw [readStep _ _ _ _ perm1]
    change put s1.state 9 (s1.state.mem.read64 (value s1.state 16 + 0#64)) =
      put s1.state 9 off
    rw [loadOff, m1]
  have perm2 : s2.state.mem.canRead (value s2.state 16 + 8#64) 8 = true := by
    rw [loadCnt, m2]; exact readPerm 8 (by decide)
  have step2 : e.prog.evalInst (loadRef 10 8#64) s2.state = s3.state := by
    rw [readStep _ _ _ _ perm2]
    change put s2.state 10 (s2.state.mem.read64 (value s2.state 16 + 8#64)) =
      put s2.state 10 count
    rw [loadCnt, m2]
  have perm3a : s3.state.mem.canWrite (value s3.state 1) 8 = true := by
    rw [a3, m3]; exact writePerm 0 (by decide)
  have perm3b : s3.state.mem.canWrite (value s3.state 1 + 8#64) 8 = true := by
    rw [out8, m3]; exact writePerm 8 (by decide)
  have step3 : e.prog.evalInst storePair s3.state = s4.state := by
    rw [pairStep _ _ perm3a perm3b]
    change putMem s3.state ((s3.state.mem.write64 (value s3.state 1) (value s3.state 9)).write64
      (value s3.state 1 + 8#64) (value s3.state 10)) = putMem s3.state pair
    rw [out8, a3, m3, offset3, count3]
    simp only [pair, first, Nat.add_zero]
  have step4 : e.prog.evalInst (movz 9 96) s4.state = s5.state := moveZero _ _ _ _
  have perm5 : s5.state.mem.canWrite (value s5.state 1 + 16#64) 8 = true := by
    rw [out16, m5]
    dsimp only [pair, first]
    rw [writeRetainsPermission, writeRetainsPermission]
    exact writePerm 16 (by decide)
  have step5 : e.prog.evalInst storeStride s5.state = s6.state := by
    rw [storeStep _ _ perm5]
    change putMem s5.state (s5.state.mem.write64 (value s5.state 1 + 16#64) (value s5.state 9)) =
      putMem s5.state full
    rw [out16, stride5, m5]
  have step6 : e.prog.evalInst (movz 0 0) s6.state = s7.state := moveZero _ _ _ _
  have ev1 : event (loadRef 9 0#64) s1.state = atIndex e (k + 1) (readOffset a) := by
    apply eventAt s1 _ rfl
    change [⟨false, value s1.state 16 + 0#64, 8⟩] = readOffset a
    rw [loadOff]; rfl
  have ev2 : event (loadRef 10 8#64) s2.state = atIndex e (k + 2) (readCount a) := by
    apply eventAt s2 _ rfl
    change [⟨false, value s2.state 16 + 8#64, 8⟩] = readCount a
    rw [loadCnt]; rfl
  have ev3 : event storePair s3.state = atIndex e (k + 3) (writePair a) := by
    apply eventAt s3 _ rfl
    change [⟨true, value s3.state 1 + 0#64, 8⟩,
      ⟨true, value s3.state 1 + 0#64 + 8#64, 8⟩] = writePair a
    simp only [BitVec.add_zero]
    rw [out8, a3]; rfl
  have ev5 : event storeStride s5.state = atIndex e (k + 5) (writeStride a) := by
    apply eventAt s5 _ rfl
    change [⟨true, value s5.state 1 + 16#64, 8⟩] = writeStride a
    rw [out16]; rfl
  have ib (j : Nat) (hj : j < 8) : k + j < (words a.preset a.fork).size := by
    rw [activeWords _ _ active]; omega
  have eq (j : Nat) : (instructions a.preset a.fork)[k + j]! = body[j]! :=
    activeInstr _ _ active j
  have last := retAt ha.1 s7 (ib 7 (by decide)) (eq 7)
  have w6 := stepAt ha.1 s6 (ib 6 (by decide)) (movz 0 0) (eq 6) rfl rfl
    (eventAt s6 rfl rfl) step6 last.1
  have w5 := stepAt ha.1 s5 (ib 5 (by decide)) storeStride (eq 5) rfl rfl ev5 step5 w6
  have w4 := stepAt ha.1 s4 (ib 4 (by decide)) (movz 9 96) (eq 4) rfl rfl
    (eventAt s4 rfl rfl) step4 w5
  have w3 := stepAt ha.1 s3 (ib 3 (by decide)) storePair (eq 3) rfl rfl ev3 step3 w4
  have w2 := stepAt ha.1 s2 (ib 2 (by decide)) (loadRef 10 8#64) (eq 2) rfl rfl ev2 step2 w3
  have w1 := stepAt ha.1 s1 (ib 1 (by decide)) (loadRef 9 0#64) (eq 1) rfl rfl ev1 step1 w2
  have w0 := stepAt ha.1 s0 (ib 0 (by decide)) addAddr (eq 0) rfl rfl
    (eventAt s0 rfl rfl) step0 w1
  have walked := p.append w0
  have exactWalk : DWalk e.prog e.mkEvent 0 e.state final (events e a) :=
    (activeEvents e a active).symm ▸ walked
  have memResult : final.mem = full := rfl
  have status0 : value s7.state 0 = 0 := putValue s6.state 0 0 (by decide)
  have status : value final 0 = 0 := (valueAfterPC s7.state 0 (value s7.state 30)).trans status0
  have eqOff : off.toNat = partOffset m a := read64_toNat_eq_u64At _ _ ha.2.memory _
  have eqCount : count.toNat = partCount m a := read64_toNat_eq_u64At _ _ ha.2.memory _
  obtain ⟨preserved, output⟩ := outputWritten ha he active off count eqOff eqCount
  refine ⟨⟨final, exactWalk, last.2, ?_, ?_⟩⟩
  · change result m a (value final 0).toNat final.mem.read8
    rw [memResult, status]
    exact output
  · intro x hx
    rw [memResult]
    exact preserved x hx

theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) : Nonempty (Complete e m a) := by
  cases h : hasBuilders a.fork
  · exact inactiveExecution e m a ha h
  · exact activeExecution e m a he ha h

end Lantern.Proofs.ARM64.lantern_node_builders
