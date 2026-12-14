import LanternProofs.RISCV64.lantern_node_pending.Mem

namespace Lantern.Proofs.RISCV64.lantern_node_pending

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodePending
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

def storeEvents (e : Env) (a : Args) : List Event :=
  let i := storeOffset a.preset a.fork
  [row e i (writeAccess a 0), row e (i + 4) (writeAccess a 8),
    row e (i + 8) (writeAccess a 16), row e (i + 12), row e (i + 14)]

def absentEvents (e : Env) (a : Args) : List Event :=
  [row e (absentOffset a.fork), row e (absentOffset a.fork + 4)]

def events (e : Env) (m : Lantern.Reference.Memory) (a : Args) : List Event :=
  prefixEvents e m a ++ match selected m a with
  | none => absentEvents e a
  | some k => templateEvents e a k ++
    (if k = .builderPayments then [] else descEvents e a k) ++ storeEvents e a

structure Complete (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  final : Final
  walked : SailWalk e.canRead e.sail e.cpu final.sail final.cpu (events e m a)
  abi : machine.returned e final
  output : result m a (final.cpu.reg 10).toNat final.cpu.mem
  unchanged : ∀ x, ¬writable m a x → final.cpu.mem x = m x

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

theorem slotFrame {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    (mem : Lantern.Reference.Memory) {i j : Nat} (hi : i ≤ 16) (hj : j ≤ 16)
    (apart : i + 8 ≤ j ∨ j + 8 ≤ i) (v : Addr) :
    u64At (store64Mem mem (addr (a.out + j)) v) (a.out + i) = u64At mem (a.out + i) := by
  apply Lantern.Reference.SaturatingSub.u64At_of_sameBytes
  intro k hk
  apply store64Mem_outside _ _ _ (outputFits he hj)
  have fit := outputFits he hi
  unfold Fits at fit
  unfold Within
  change ¬ (a.out + j ≤ (a.out + i + k) % 2^64 ∧ (a.out + i + k) % 2^64 < a.out + j + 8)
  rw [Nat.mod_eq_of_lt (by omega : a.out + i + k < 2^64)]
  omega


def outputMemory (mem : Lantern.Reference.Memory) (m : Lantern.Reference.Memory) (a : Args) (k : Kind) :
    Lantern.Reference.Memory :=
  store64Mem (store64Mem (store64Mem mem (addr (a.out + 0)) (addr (viewOffset m a k)))
    (addr (a.out + 8)) (addr (viewCount m a k))) (addr (a.out + 16)) (addr (stride k))

theorem outputFrame (he : Entry m a) (ha : admitted e m a) (k : Kind) :
    ∀ x, ¬writable m a x → outputMemory e.cpu.mem m a k x = m x := by
  intro q hq
  unfold outputMemory
  rw [store64Mem_outside _ _ _ (outputFits he (j := 16) (by decide)),
    store64Mem_outside _ _ _ (outputFits he (j := 8) (by decide)),
    store64Mem_outside _ _ _ (outputFits he (j := 0) (by decide)), ha.2.memory]
  all_goals
    intro hh
    apply hq
    unfold writable Within at *
    unfold outBytes
    omega

theorem viewFits (m : Lantern.Reference.Memory) (a : Args) (k : Kind) :
    viewOffset m a k < 2 ^ 64 ∧ viewCount m a k < 2 ^ 64 := by
  by_cases h : k = .builderPayments
  · subst k
    change paymentsOffset a.preset < 2 ^ 64 ∧ paymentCount a.preset < 2 ^ 64
    cases a.preset <;> decide
  · simp only [viewOffset, viewCount, h, ite_false]
    exact ⟨Lantern.Reference.SaturatingSub.u64At_lt _ _, Lantern.Reference.SaturatingSub.u64At_lt _ _⟩

theorem outputResult (he : Entry m a) (ha : admitted e m a) (hk : selected m a = some k) :
    result m a 0 (outputMemory e.cpu.mem m a k) := by
  have frame := outputFrame he ha k
  obtain ⟨ho, hc⟩ := viewFits m a k
  have hs : stride k < 2 ^ 64 := by cases k <;> decide
  refine ⟨inputPreserved he.stateFits he.apartState frame, inputPreserved he.kindFits he.apartKind frame, ?_⟩
  simp only [hk]
  refine ⟨rfl, ⟨ho, ?_⟩, ⟨hc, ?_⟩, ⟨hs, ?_⟩⟩
  · change u64At (outputMemory e.cpu.mem m a k) (a.out + 0) = viewOffset m a k
    unfold outputMemory
    rw [slotFrame he _ (i := 0) (j := 16) (by decide) (by decide) (by decide),
      slotFrame he _ (i := 0) (j := 8) (by decide) (by decide) (by decide),
      u64At_store64Mem _ _ _ (outputFits he (j := 0) (by decide))]
    exact Nat.mod_eq_of_lt ho
  · unfold outputMemory
    rw [slotFrame he _ (i := 8) (j := 16) (by decide) (by decide) (by decide),
      u64At_store64Mem _ _ _ (outputFits he (j := 8) (by decide))]
    exact Nat.mod_eq_of_lt hc
  · unfold outputMemory
    rw [u64At_store64Mem _ _ _ (outputFits he (j := 16) (by decide))]
    exact Nat.mod_eq_of_lt hs

theorem noExecution (ha : admitted e m a) (p : Dispatch e m a (route m a) (prefixEvents e m a))
    (hn : selected m a = none) : Nonempty (Complete e m a) := by
  let q : Point e a (absentOffset a.fork) (prefixEvents e m a) :=
    p.pt.reindex (by simp only [route, hn]) rfl
  obtain ⟨move, ret⟩ := noneAt a.preset a.fork
  obtain ⟨s, hs⟩ := addiAt ha q move (by decide)
  obtain ⟨f, walk, abi, mem, status⟩ := returnAt ha s ret
  have frame : ∀ x, f.cpu.mem x = m x := by
    intro x
    rw [mem, hs, cpuPut_mem, cpuAdvance_mem, Point.reindexCPU, p.mem, ha.2.memory]
  have code : (f.cpu.reg 10).toNat = noStateAnswer := by
    rw [status, hs, putSelf _ _ _ _ (by decide)]
    change (0#64 + 66#64).toNat = 66
    decide
  refine ⟨⟨f, ?_, abi, ?_, fun x _ => frame x⟩⟩
  · simpa only [events, hn, absentEvents, List.append_assoc, List.singleton_append] using walk
  · refine ⟨fun _ _ => frame _, fun _ _ => frame _, ?_⟩
    simp only [hn]
    exact ⟨code, fun _ _ => frame _⟩

theorem writeExecution (ha : admitted e m a) (he : Entry m a) (p : Values e m a k tr)
    (hs : selected m a = some k) :
    ∃ f, SailWalk e.canRead e.sail e.cpu f.sail f.cpu (tr ++ storeEvents e a) ∧
      machine.returned e f ∧ result m a (f.cpu.reg 10).toNat f.cpu.mem ∧
      (∀ x, ¬writable m a x → f.cpu.mem x = m x) := by
  obtain ⟨o0, o8, o16, done, ret⟩ := outputAt a.preset a.fork (activeOfAvailable _ _ (select_some hs).2)
  obtain ⟨q, hq⟩ := storeAt he ha p.pt 6 0 (by decide) (by decide) 0 rfl o0
  obtain ⟨r, hr⟩ := storeAt he ha q 7 8 (by decide) (by decide) 8 rfl o8
  obtain ⟨s, hss⟩ := storeAt he ha r 28 16 (by decide) (by decide) 16 rfl o16
  obtain ⟨t, ht⟩ := liAt ha s done (by decide)
  obtain ⟨f, wf, abi, mf, sf⟩ := returnAt ha t ret
  have mq : q.atPC.cpu.mem = store64Mem e.cpu.mem (addr (a.out + 0)) (addr (viewOffset m a k)) := by
    rw [hq]
    change store64Mem p.pt.atPC.cpu.mem (addr (a.out + 0)) (p.pt.atPC.cpu.reg 6) = _
    rw [p.mem, p.offset]
  have vc : q.atPC.cpu.reg 7 = addr (viewCount m a k) := by rw [hq]; exact p.count
  have vs : r.atPC.cpu.reg 28 = addr (stride k) := by rw [hr, hq]; exact p.strideReg
  have fm : f.cpu.mem = outputMemory e.cpu.mem m a k := by
    rw [mf, ht, cpuPut_mem, cpuAdvance_mem, hss]
    change store64Mem r.atPC.cpu.mem (addr (a.out + 16)) (r.atPC.cpu.reg 28) = _
    rw [vs, hr]
    change store64Mem (store64Mem q.atPC.cpu.mem (addr (a.out + 8)) (q.atPC.cpu.reg 7))
      (addr (a.out + 16)) (addr (stride k)) = _
    rw [mq, vc]
    rfl
  have code : f.cpu.reg 10 = 0 := by rw [sf, ht, putSelf _ _ _ _ (by decide)]; rfl
  refine ⟨f, ?_, abi, ?_, ?_⟩
  · simpa only [storeEvents, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append, Nat.add_assoc] using wf
  · rw [code, fm]
    exact outputResult he ha hs
  · rw [fm]
    exact outputFrame he ha k

theorem yesExecution (ha : admitted e m a) (he : Entry m a) (p : Dispatch e m a (route m a) (prefixEvents e m a))
    (hs : selected m a = some k) : Nonempty (Complete e m a) := by
  let q : Dispatch e m a (caseOffset a.preset a.fork k) (prefixEvents e m a) :=
    p.reindex (by simp only [route, hs]) rfl
  have hav := (select_some hs).2
  obtain ⟨templ⟩ := runTemplate ha hav q
  let tr := prefixEvents e m a ++ templateEvents e a k ++
    (if k = .builderPayments then [] else descEvents e a k)
  have values : Nonempty (Values e m a k tr) := by
    by_cases hk : k = .builderPayments
    · subst k
      simpa only [tr, ↓reduceIte, List.append_nil] using paymentValues templ
    · simpa only [tr, hk, ite_false] using descriptorValues he ha hav hk templ
  obtain ⟨v⟩ := values
  obtain ⟨f, wf, abi, out, frame⟩ := writeExecution ha he v hs
  refine ⟨⟨f, ?_, abi, out, frame⟩⟩
  simpa only [events, hs, tr, List.append_assoc] using wf

theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a)
    (ha : admitted e m a) : Nonempty (Complete e m a) := by
  obtain ⟨p⟩ := dispatch ha he
  cases h : selected m a with
  | none => exact noExecution ha p h
  | some k => exact yesExecution ha he p h

end Lantern.Proofs.RISCV64.lantern_node_pending
