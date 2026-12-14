import LanternProofs.ARM64.lantern_node_pending.Values

namespace Lantern.Proofs.ARM64.lantern_node_pending

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.NodePending
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 8192
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

def pairWrites (a : Args) : List DataAccess :=
  [⟨true, addr a.out, 8⟩, ⟨true, addr (a.out + 8), 8⟩]

def strideWrite (a : Args) : List DataAccess := [⟨true, addr (a.out + 16), 8⟩]

def storeEvents (e : Env) (a : Args) : List Event :=
  let i := storeIndex a.preset a.fork
  [atIndex e i (pairWrites a), atIndex e (i + 1) (strideWrite a),
    atIndex e (i + 2) [], atIndex e (i + 3) []]

def absentEvents (e : Env) (a : Args) : List Event :=
  [atIndex e (absentIndex a.fork) [], atIndex e (absentIndex a.fork + 1) []]

def events (e : Env) (m : Lantern.Reference.Memory) (a : Args) : List Event :=
  prefixEvents e m a ++ match selected m a with
  | none => absentEvents e a
  | some k => templateEvents e a k ++
    (if k = .builderPayments then [] else descEvents e a k) ++ storeEvents e a

structure Complete (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  final : State
  walked : DWalk e.prog e.mkEvent 0 e.state final (events e m a)
  abi : machine.returned e final
  output : result m a (value final 0).toNat final.mem.read8
  unchanged : ∀ x, ¬writable m a x → final.mem.read8 x = m x

theorem absentAt (p : Preset) (f : Fork) :
    At p f (absentIndex f) (immediate 0 noStateAnswer) ∧
      At p f (absentIndex f + 1) iRet := by cases p <;> cases f <;> decide

theorem storesAt (p : Preset) (f : Fork) (hf : active f = true) :
    let i := storeIndex p f
    At p f i storePair ∧ At p f (i + 1) storeStride ∧
      At p f (i + 2) (movz 0 0) ∧ At p f (i + 3) iRet := by
  cases p <;> cases f <;> (first | contradiction | decide)

theorem inputPreserved {base len : Nat} {m after : Lantern.Reference.Memory}
    (fit : Fits base len) (apart : Apart a.out outBytes base len)
    (frame : ∀ x, ¬writable m a x → after x = m x) : SameBytes m after base len := by
  intro i hi
  apply frame
  unfold Fits Apart at *
  unfold writable Within
  change ¬(a.out ≤ (base + i) % 2^64 ∧ (base + i) % 2^64 < a.out + outBytes)
  rw [Nat.mod_eq_of_lt (by omega : base + i < 2^64)]
  omega

theorem storeSlot (he : Entry m a) (mem : Arm64.Memory) (i j : Nat) (hi : i ≤ 16) (hj : j ≤ 16)
    (apart : i + 8 ≤ j ∨ j + 8 ≤ i) (v : BitVec 64) :
    u64At (mem.write64 (addr (a.out + j)) v).read8 (a.out + i) = u64At mem.read8 (a.out + i) := by
  apply Lantern.Reference.SaturatingSub.u64At_of_sameBytes
  intro k hk
  apply read8_write64_outside _ _ (outFits he hj)
  have fit := outFits he hi
  unfold Fits at fit
  unfold Within
  change ¬ (a.out + j ≤ (a.out + i + k) % 2^64 ∧ (a.out + i + k) % 2^64 < a.out + j + 8)
  rw [Nat.mod_eq_of_lt (by omega : a.out + i + k < 2^64)]
  omega

def firstWrite (mem : Arm64.Memory) (m : Lantern.Reference.Memory) (a : Args) (k : Kind) :
    Arm64.Memory := mem.write64 (addr (a.out + 0)) (addr (viewOffset m a k))

def pairMemory (mem : Arm64.Memory) (m : Lantern.Reference.Memory) (a : Args) (k : Kind) :
    Arm64.Memory := (firstWrite mem m a k).write64 (addr (a.out + 8)) (addr (viewCount m a k))

def outputMemory (mem : Arm64.Memory) (m : Lantern.Reference.Memory) (a : Args) (k : Kind) :
    Arm64.Memory := (pairMemory mem m a k).write64 (addr (a.out + 16)) (addr (stride k))

theorem outputFrame (he : Entry m a) (ha : admitted e m a) (k : Kind) :
    ∀ x, ¬writable m a x → (outputMemory e.state.mem m a k).read8 x = m x := by
  intro x hx
  unfold outputMemory pairMemory firstWrite
  rw [storeFrame he _ (j := 16) (by decide) _ _ hx, storeFrame he _ (j := 8) (by decide) _ _ hx,
    storeFrame he _ (j := 0) (by decide) _ _ hx, ha.2.memory]

theorem viewFits (m : Lantern.Reference.Memory) (a : Args) (k : Kind) :
    viewOffset m a k < 2 ^ 64 ∧ viewCount m a k < 2 ^ 64 := by
  by_cases h : k = .builderPayments
  · subst k
    change paymentsOffset a.preset < 2 ^ 64 ∧ paymentCount a.preset < 2 ^ 64
    cases a.preset <;> decide
  · simp only [viewOffset, viewCount, h, ite_false]
    exact ⟨Lantern.Reference.SaturatingSub.u64At_lt _ _, Lantern.Reference.SaturatingSub.u64At_lt _ _⟩

theorem outputResult (he : Entry m a) (ha : admitted e m a) (hk : selected m a = some k) :
    result m a 0 (outputMemory e.state.mem m a k).read8 := by
  have frame := outputFrame he ha k
  obtain ⟨ho, hc⟩ := viewFits m a k
  have hs : stride k < 2 ^ 64 := by have := strideFits k; omega
  let full := outputMemory e.state.mem m a k
  refine ⟨inputPreserved he.stateFits he.apartState frame, inputPreserved he.kindFits he.apartKind frame, ?_⟩
  simp only [hk]
  refine ⟨rfl, ⟨ho, ?_⟩, ⟨hc, ?_⟩, ⟨hs, ?_⟩⟩
  · change u64At full.read8 (a.out + 0) = viewOffset m a k
    dsimp only [full, outputMemory, pairMemory]
    rw [storeSlot he _ 0 16 (by decide) (by decide) (by decide),
      storeSlot he _ 0 8 (by decide) (by decide) (by decide)]
    unfold firstWrite
    rw [readLE_write64 _ _ _ (outFits he (j := 0) (by decide))]
    exact Nat.mod_eq_of_lt ho
  · change u64At full.read8 (a.out + 8) = viewCount m a k
    dsimp only [full, outputMemory]
    rw [storeSlot he _ 8 16 (by decide) (by decide) (by decide)]
    unfold pairMemory
    rw [readLE_write64 _ _ _ (outFits he (j := 8) (by decide))]
    exact Nat.mod_eq_of_lt hc
  · change u64At full.read8 (a.out + 16) = stride k
    dsimp only [full, outputMemory]
    rw [readLE_write64 _ _ _ (outFits he (j := 16) (by decide))]
    exact Nat.mod_eq_of_lt hs

theorem finish (ha : Match e a) (p : Point e i tr) (status : BitVec 16)
    (moveAt : At a.preset a.fork i (movz 0 status))
    (returnAt : At a.preset a.fork (i + 1) iRet) :
    let final := (put p.state 0 (status.zeroExtend 64)).setPC (value p.state 30)
    DWalk e.prog e.mkEvent 0 e.state final (tr ++ [atIndex e i [], atIndex e (i + 1) []]) ∧
      machine.returned e final ∧ value final 0 = status.zeroExtend 64 ∧ final.mem = p.state.mem := by
  let s0 := p.obs []
  let s1 := regPoint s0 0 (by decide) (status.zeroExtend 64) []
  have rr := retAt ha s1 returnAt.1 returnAt.2
  have step := moveZero e.prog p.state 0 status
  have tail := stepAt ha s0 moveAt.1 _ moveAt.2 rfl rfl (eventAt s0 rfl rfl) step rr.1
  have target : value s1.state 30 = value p.state 30 :=
    putOther p.state 0 30 _ (by decide) (by decide) (by decide)
  rw [target] at rr tail
  exact ⟨p.walked _ _ tail, rr.2, putValue p.state 0 _ (by decide), rfl⟩

theorem noExecution (ha : admitted e m a) (p : Routed e m a) (h : selected m a = none) :
    Nonempty (Complete e m a) := by
  let q : Point e (absentIndex a.fork) (prefixEvents e m a) :=
    p.pt.reindex (by simp only [route, h]) rfl
  obtain ⟨moveAt, returnAt⟩ := absentAt a.preset a.fork
  obtain ⟨walk, abi, code, mem⟩ := finish ha.1 q (BitVec.ofNat 16 noStateAnswer) moveAt returnAt
  have frame : ∀ x, ((put q.state 0 ((BitVec.ofNat 16 noStateAnswer).zeroExtend 64)).setPC
      (value q.state 30)).mem.read8 x = m x := by
    intro x
    rw [mem, show q.state.mem = e.state.mem from p.mem, ha.2.memory]
  refine ⟨⟨_, ?_, abi, ?_, fun x _ => frame x⟩⟩
  · simpa only [events, h, absentEvents] using walk
  · refine ⟨fun _ _ => frame _, fun _ _ => frame _, ?_⟩
    simp only [h, code]
    exact ⟨by decide, fun _ _ => frame _⟩

theorem writePermission (he : Entry m a) (ha : admitted e m a) (j : Nat) (hj : j ≤ 16) :
    e.state.mem.canWrite (addr (a.out + j)) 8 = true := by
  apply canWrite8_of_canWrite1
  intro i hi
  exact (ha.2.writePerm _ (writesAllow he hj hi)).2

theorem keepPermission (mem : Arm64.Memory) (p v q : BitVec 64) :
    (mem.write64 p v).canWrite q 8 = mem.canWrite q 8 := by
  simp only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, perm_write64]

theorem plusAddr (s n : Nat) : addr s + addr n = addr (s + n) := by
  change BitVec.ofNat 64 s + BitVec.ofNat 64 n = BitVec.ofNat 64 (s + n)
  rw [← BitVec.ofNat_add]

theorem writeExecution (ha : admitted e m a) (he : Entry m a)
    (h : active a.fork = true) (p : Values e m a k tr) (hs : selected m a = some k) :
    ∃ s, DWalk e.prog e.mkEvent 0 e.state s (tr ++ storeEvents e a) ∧
      machine.returned e s ∧ result m a (value s 0).toNat s.mem.read8 ∧
      (∀ x, ¬writable m a x → s.mem.read8 x = m x) := by
  obtain ⟨pairAt, strideAt, moveAt, retAt⟩ := storesAt a.preset a.fork h
  let q := p.pt
  let pair := pairMemory e.state.mem m a k
  let full := outputMemory e.state.mem m a k
  have a0 : value q.state 2 = addr a.out := q.outArg.trans (argOut ha)
  have a8 : value q.state 2 + 8#64 = addr (a.out + 8) :=
    (congrArg (· + 8#64) a0).trans (plusAddr a.out 8)
  have w0 : q.state.mem.canWrite (value q.state 2) 8 = true := by
    rw [a0, p.mem]
    simpa only [Nat.add_zero] using writePermission he ha 0 (by decide)
  have w8 : q.state.mem.canWrite (value q.state 2 + 8#64) 8 = true := by
    rw [a8, p.mem]
    exact writePermission he ha 8 (by decide)
  have step : e.prog.evalInst storePair q.state = putMem q.state pair := by
    rw [pairStep _ _ w0 w8]
    change putMem q.state ((q.state.mem.write64 (value q.state 2) (value q.state 9)).write64
      (value q.state 2 + 8#64) (value q.state 10)) = _
    rw [a8, a0, p.mem, p.offset, p.count]
    rfl
  have access : dataAccesses storePair q.state = pairWrites a := by
    change ([⟨true, value q.state 2 + 0#64, 8⟩,
      ⟨true, value q.state 2 + 0#64 + 8#64, 8⟩] : List DataAccess) = _
    simp only [BitVec.add_zero]
    rw [a8, a0]
    rfl
  have load0 := storeLoaded ha he ha.2.loaded (j := 0) (by decide) (addr (viewOffset m a k))
  have load8 : e.prog.CodeLoaded pair :=
    storeLoaded ha he load0 (j := 8) (by decide) (addr (viewCount m a k))
  let b := q.writeMem ha.1 pairAt.1 pairAt.2 rfl rfl access rfl step load8
  have a16 : value b.state 2 + 16#64 = addr (a.out + 16) :=
    (congrArg (· + 16#64) a0).trans (plusAddr a.out 16)
  have w16 : b.state.mem.canWrite (value b.state 2 + 16#64) 8 = true := by
    rw [a16, show b.state.mem = pair from rfl]
    dsimp only [pair, pairMemory, firstWrite]
    rw [keepPermission, keepPermission]
    exact writePermission he ha 16 (by decide)
  have step16 : e.prog.evalInst storeStride b.state = putMem b.state full := by
    rw [storeStep _ _ w16]
    change putMem b.state (pair.write64 (value b.state 2 + 16#64) (value q.state 11)) = _
    rw [a16, p.strideReg]
    rfl
  have access16 : dataAccesses storeStride b.state = strideWrite a := by
    change ([⟨true, value b.state 2 + 16#64, 8⟩] : List DataAccess) = _
    rw [a16]
    rfl
  have load16 : e.prog.CodeLoaded full :=
    storeLoaded ha he load8 (j := 16) (by decide) (addr (stride k))
  let c := b.writeMem ha.1 strideAt.1 strideAt.2 rfl rfl access16 rfl step16 load16
  obtain ⟨walk, abi, status, mem⟩ := finish ha.1 c 0 moveAt retAt
  refine ⟨_, ?_, abi, ?_, ?_⟩
  · simpa only [storeEvents, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append, Nat.add_assoc] using walk
  · rw [status, mem, show c.state.mem = full from rfl]
    exact outputResult he ha hs
  · intro x hx
    rw [mem, show c.state.mem = full from rfl]
    exact outputFrame he ha _ x hx

theorem yesExecution (ha : admitted e m a) (he : Entry m a) (p : Routed e m a)
    (hs : selected m a = some k) : Nonempty (Complete e m a) := by
  have hk := (select_some hs).2
  let q : Point e (caseIndex a.preset a.fork k) (prefixEvents e m a) :=
    p.pt.reindex (by simp only [route, hs]) rfl
  let tr := prefixEvents e m a ++ templateEvents e a k ++
    (if k = .builderPayments then [] else descEvents e a k)
  have found : Nonempty (Values e m a k tr) := by
    by_cases h : k = .builderPayments
    · subst k
      let s := payments ha hk q p.mem
      exact ⟨⟨s.pt.reindex rfl (by simp only [tr, ↓reduceIte, List.append_nil]),
        s.offset, s.count, s.strideReg, s.mem⟩⟩
    · let d := enterDescriptor ha.1 hk h q p.mem
      let s := loadDescriptor ha he hk h d
      exact ⟨⟨s.pt.reindex rfl (by simp only [tr, h, ite_false]), s.offset, s.count, s.strideReg, s.mem⟩⟩
  obtain ⟨v⟩ := found
  obtain ⟨final, walk, abi, out, frame⟩ := writeExecution ha he (activeOfAvailable _ _ hk) v hs
  refine ⟨⟨final, ?_, abi, out, frame⟩⟩
  simpa only [events, hs, tr, List.append_assoc] using walk

theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a)
    (ha : admitted e m a) : Nonempty (Complete e m a) := by
  obtain ⟨d⟩ := dispatch ha he
  cases h : selected m a with
  | none => exact noExecution ha d h
  | some k => exact yesExecution ha he d h

end Lantern.Proofs.ARM64.lantern_node_pending
