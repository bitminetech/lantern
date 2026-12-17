import LanternReference.GetMaxPayloadGasLimit
import LanternProofs.RISCV64.lantern_validate_merge_block.Replay

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_validate_merge_block

open Lantern.Proofs.ValidateMergeBlock
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ValidateMergeBlock
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

set_option linter.unusedSimpArgs false

structure Safe (e : Env) (a : Args) (l : List Event) (fuel : Nat) : Prop where
  sp : ∀ ev ∈ l, ev.sp = e.cpu.reg 2
  silent : calls e l = []
  accesses : ∀ x ∈ l.flatMap Event.accesses,
    (∃ p n, (∀ j, j < n → Writable a (addr p+addr j)) ∧ x = ⟨true,addr p,n⟩) ∨
      (∃ p n, (∀ j, j < n → Readable a (addr p+addr j)) ∧ x = ⟨false,addr p,n⟩)
  steps : l.length ≤ fuel

private theorem Safe.add {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) (xs : List DataAccess)
    (ok : ∀ x ∈ xs, (∃ p n, (∀ j, j < n → Writable a (addr p+addr j)) ∧ x = ⟨true,addr p,n⟩) ∨
      (∃ p n, (∀ j, j < n → Readable a (addr p+addr j)) ∧ x = ⟨false,addr p,n⟩)) :
    Safe e a (⟨pcAt e i,e.cpu.reg 2,xs,none⟩ :: l) (fuel+1) := by
  refine ⟨?_,?_,?_,Nat.succ_le_succ h.steps⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · rfl
    · exact h.sp x hx
  · exact h.silent
  · intro x hx
    rw [List.flatMap_cons,List.mem_append] at hx
    exact hx.elim (ok x) (h.accesses x)

private theorem Safe.skip {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) : Safe e a (quiet e i :: l) (fuel+1) :=
  h.add i [] (by simp)
private theorem addrIn {x n i : Nat} (fit : Fits x n) (h : i < n) :
    Within x n (addr (x + i)) := by
  unfold Fits at fit
  unfold Within
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega
private theorem Safe.io {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) (w : Bool) (p n : Nat)
    (perm : ∀ j, j < n → if w then Writable a (addr p + addr j) else Readable a (addr p + addr j)) :
    Safe e a (⟨pcAt e i,e.cpu.reg 2,[⟨w,addr p,n⟩],none⟩ :: l) (fuel+1) := by
  apply h.add
  intro x hx
  obtain rfl := List.mem_singleton.mp hx
  cases w
  · exact .inr ⟨p,n,perm,rfl⟩
  · exact .inl ⟨p,n,perm,rfl⟩
private theorem Safe.raise {e : Env} {a : Args} {l : List Event} {u v : Nat}
    (h : Safe e a l u) (le : u ≤ v) : Safe e a l v :=
  ⟨h.sp,h.silent,h.accesses,Nat.le_trans h.steps le⟩


private theorem safeBad (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (_he : Entry m a) : Safe e a (pathBad e) 2 := by
  have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  exact ((nil.skip 276).skip 272)

private theorem safeOk (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (_he : Entry m a) : Safe e a (pathOk e) 2 := by
  have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  exact ((nil.skip 348).skip 344)

private theorem safeOverride3 (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) : Safe e a (pathOverride3 e a) 5 := by
  have rest : Safe e a (if a.payloadHash.w3 ≠ a.overrideHash.w3 then pathBad e else pathOk e) 2 := by
    split
    · exact (safeBad e he).raise (by decide)
    · exact (safeOk e he).raise (by decide)
  exact (((rest.skip 340).io 336 false (a.config+1008) 8 (readOverrideHash3 he).permit).io 332 false ((payload a)+32) 8 (readPayloadHash3 he).permit)

private theorem safeOverride2 (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) : Safe e a (pathOverride2 e a) 8 := by
  have rest : Safe e a (if a.payloadHash.w2 ≠ a.overrideHash.w2 then pathBad e else pathOverride3 e a) 5 := by
    split
    · exact (safeBad e he).raise (by decide)
    · exact (safeOverride3 e he).raise (by decide)
  exact (((rest.skip 328).io 324 false (a.config+1000) 8 (readOverrideHash2 he).permit).io 320 false ((payload a)+24) 8 (readPayloadHash2 he).permit)

private theorem safeOverride1 (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) : Safe e a (pathOverride1 e a) 11 := by
  have rest : Safe e a (if a.payloadHash.w1 ≠ a.overrideHash.w1 then pathBad e else pathOverride2 e a) 8 := by
    split
    · exact (safeBad e he).raise (by decide)
    · exact (safeOverride2 e he).raise (by decide)
  exact (((rest.skip 316).io 312 false (a.config+992) 8 (readOverrideHash1 he).permit).io 308 false ((payload a)+16) 8 (readPayloadHash1 he).permit)

private theorem safeOverride0 (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) : Safe e a (pathOverride0 e a) 14 := by
  have rest : Safe e a (if a.payloadHash.w0 ≠ a.overrideHash.w0 then pathBad e else pathOverride1 e a) 11 := by
    split
    · exact (safeBad e he).raise (by decide)
    · exact (safeOverride1 e he).raise (by decide)
  exact (((rest.skip 304).io 300 false (a.config+984) 8 (readOverrideHash0 he).permit).io 296 false ((payload a)+8) 8 (readPayloadHash0 he).permit)

private theorem safeActivation (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) : Safe e a (pathActivation e a) 18 := by
  have rest : Safe e a (if epoch a < a.activation then pathBad e else pathOverride0 e a) 14 := by
    split
    · exact (safeBad e he).raise (by decide)
    · exact (safeOverride0 e he).raise (by decide)
  exact ((((rest.skip 292).io 288 false (a.config+1016) 8 (readActivation he).permit).skip 284).io 280 false (a.block+8) 8 (readSlot he).permit)

private theorem safePrior0 (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (_ht : a.terminal ≠ 0) (hp : a.parent ≠ 0) : Safe e a (pathPrior0 e a) 5 := by
  have rest : Safe e a (if a.earlier.w0 < a.threshold.w0 then pathOk e else pathBad e) 2 := by
    split
    · exact (safeOk e he).raise (by decide)
    · exact (safeBad e he).raise (by decide)
  exact (((rest.skip 268).io 264 false (a.config+952) 8 (readThreshold0 he).permit).io 260 false (a.parent+64) 8 (readEarlier0 he hp).permit)

private theorem safePrior1 (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ht : a.terminal ≠ 0) (hp : a.parent ≠ 0) : Safe e a (pathPrior1 e a) 9 := by
  have rest : Safe e a (if a.earlier.w1 < a.threshold.w1 then pathOk e else quiet e 256 :: (if a.threshold.w1 < a.earlier.w1 then pathBad e else pathPrior0 e a)) 6 := by
    split
    · exact (safeOk e he).raise (by decide)
    · refine Safe.skip (fuel := 5) ?_ _
      split
      · exact (safeBad e he).raise (by decide)
      · exact (safePrior0 e he ht hp).raise (by decide)
  exact (((rest.skip 252).io 248 false (a.config+960) 8 (readThreshold1 he).permit).io 244 false (a.parent+72) 8 (readEarlier1 he hp).permit)

private theorem safePrior2 (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ht : a.terminal ≠ 0) (hp : a.parent ≠ 0) : Safe e a (pathPrior2 e a) 13 := by
  have rest : Safe e a (if a.earlier.w2 < a.threshold.w2 then pathOk e else quiet e 240 :: (if a.threshold.w2 < a.earlier.w2 then pathBad e else pathPrior1 e a)) 10 := by
    split
    · exact (safeOk e he).raise (by decide)
    · refine Safe.skip (fuel := 9) ?_ _
      split
      · exact (safeBad e he).raise (by decide)
      · exact (safePrior1 e he ht hp).raise (by decide)
  exact (((rest.skip 236).io 232 false (a.config+968) 8 (readThreshold2 he).permit).io 228 false (a.parent+80) 8 (readEarlier2 he hp).permit)

private theorem safePrior3 (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ht : a.terminal ≠ 0) (hp : a.parent ≠ 0) : Safe e a (pathPrior3 e a) 17 := by
  have rest : Safe e a (if a.earlier.w3 < a.threshold.w3 then pathOk e else quiet e 224 :: (if a.threshold.w3 < a.earlier.w3 then pathBad e else pathPrior2 e a)) 14 := by
    split
    · exact (safeOk e he).raise (by decide)
    · refine Safe.skip (fuel := 13) ?_ _
      split
      · exact (safeBad e he).raise (by decide)
      · exact (safePrior2 e he ht hp).raise (by decide)
  exact (((rest.skip 220).io 216 false (a.config+976) 8 (readThreshold3 he).permit).io 212 false (a.parent+88) 8 (readEarlier3 he hp).permit)

private theorem safeReached0 (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ht : a.terminal ≠ 0) (hp : a.parent ≠ 0) : Safe e a (pathReached0 e a) 20 := by
  have rest : Safe e a (if a.total.w0 < a.threshold.w0 then pathBad e else pathPrior3 e a) 17 := by
    split
    · exact (safeBad e he).raise (by decide)
    · exact (safePrior3 e he ht hp).raise (by decide)
  exact (((rest.skip 208).io 204 false (a.config+952) 8 (readThreshold0 he).permit).io 200 false (a.terminal+64) 8 (readTotal0 he ht).permit)

private theorem safeReached1 (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ht : a.terminal ≠ 0) (hp : a.parent ≠ 0) : Safe e a (pathReached1 e a) 24 := by
  have rest : Safe e a (if a.total.w1 < a.threshold.w1 then pathBad e else quiet e 196 :: (if a.threshold.w1 < a.total.w1 then pathPrior3 e a else pathReached0 e a)) 21 := by
    split
    · exact (safeBad e he).raise (by decide)
    · refine Safe.skip (fuel := 20) ?_ _
      split
      · exact (safePrior3 e he ht hp).raise (by decide)
      · exact (safeReached0 e he ht hp).raise (by decide)
  exact (((rest.skip 192).io 188 false (a.config+960) 8 (readThreshold1 he).permit).io 184 false (a.terminal+72) 8 (readTotal1 he ht).permit)

private theorem safeReached2 (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ht : a.terminal ≠ 0) (hp : a.parent ≠ 0) : Safe e a (pathReached2 e a) 28 := by
  have rest : Safe e a (if a.total.w2 < a.threshold.w2 then pathBad e else quiet e 180 :: (if a.threshold.w2 < a.total.w2 then pathPrior3 e a else pathReached1 e a)) 25 := by
    split
    · exact (safeBad e he).raise (by decide)
    · refine Safe.skip (fuel := 24) ?_ _
      split
      · exact (safePrior3 e he ht hp).raise (by decide)
      · exact (safeReached1 e he ht hp).raise (by decide)
  exact (((rest.skip 176).io 172 false (a.config+968) 8 (readThreshold2 he).permit).io 168 false (a.terminal+80) 8 (readTotal2 he ht).permit)

private theorem safeReached3 (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ht : a.terminal ≠ 0) (hp : a.parent ≠ 0) : Safe e a (pathReached3 e a) 32 := by
  have rest : Safe e a (if a.total.w3 < a.threshold.w3 then pathBad e else quiet e 164 :: (if a.threshold.w3 < a.total.w3 then pathPrior3 e a else pathReached2 e a)) 29 := by
    split
    · exact (safeBad e he).raise (by decide)
    · refine Safe.skip (fuel := 28) ?_ _
      split
      · exact (safePrior3 e he ht hp).raise (by decide)
      · exact (safeReached2 e he ht hp).raise (by decide)
  exact (((rest.skip 160).io 156 false (a.config+976) 8 (readThreshold3 he).permit).io 152 false (a.terminal+88) 8 (readTotal3 he ht).permit)

private theorem safeSecond3 (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ht : a.terminal ≠ 0) (hp : a.parent ≠ 0) : Safe e a (pathSecond3 e a) 35 := by
  have rest : Safe e a (if a.linkHash.w3 ≠ a.priorHash.w3 then pathBad e else pathReached3 e a) 32 := by
    split
    · exact (safeBad e he).raise (by decide)
    · exact (safeReached3 e he ht hp).raise (by decide)
  exact (((rest.skip 148).io 144 false (a.parent+24) 8 (readPriorHash3 he hp).permit).io 140 false (a.terminal+56) 8 (readLinkHash3 he ht).permit)

private theorem safeSecond2 (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ht : a.terminal ≠ 0) (hp : a.parent ≠ 0) : Safe e a (pathSecond2 e a) 38 := by
  have rest : Safe e a (if a.linkHash.w2 ≠ a.priorHash.w2 then pathBad e else pathSecond3 e a) 35 := by
    split
    · exact (safeBad e he).raise (by decide)
    · exact (safeSecond3 e he ht hp).raise (by decide)
  exact (((rest.skip 136).io 132 false (a.parent+16) 8 (readPriorHash2 he hp).permit).io 128 false (a.terminal+48) 8 (readLinkHash2 he ht).permit)

private theorem safeSecond1 (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ht : a.terminal ≠ 0) (hp : a.parent ≠ 0) : Safe e a (pathSecond1 e a) 41 := by
  have rest : Safe e a (if a.linkHash.w1 ≠ a.priorHash.w1 then pathBad e else pathSecond2 e a) 38 := by
    split
    · exact (safeBad e he).raise (by decide)
    · exact (safeSecond2 e he ht hp).raise (by decide)
  exact (((rest.skip 124).io 120 false (a.parent+8) 8 (readPriorHash1 he hp).permit).io 116 false (a.terminal+40) 8 (readLinkHash1 he ht).permit)

private theorem safeSecond0 (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ht : a.terminal ≠ 0) (hp : a.parent ≠ 0) : Safe e a (pathSecond0 e a) 44 := by
  have rest : Safe e a (if a.linkHash.w0 ≠ a.priorHash.w0 then pathBad e else pathSecond1 e a) 41 := by
    split
    · exact (safeBad e he).raise (by decide)
    · exact (safeSecond1 e he ht hp).raise (by decide)
  exact (((rest.skip 112).io 108 false a.parent 8 (readPriorHash0 he hp).permit).io 104 false (a.terminal+32) 8 (readLinkHash0 he ht).permit)

private theorem safeFirst3 (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ht : a.terminal ≠ 0) (hp : a.parent ≠ 0) : Safe e a (pathFirst3 e a) 47 := by
  have rest : Safe e a (if a.payloadHash.w3 ≠ a.terminalHash.w3 then pathBad e else pathSecond0 e a) 44 := by
    split
    · exact (safeBad e he).raise (by decide)
    · exact (safeSecond0 e he ht hp).raise (by decide)
  exact (((rest.skip 100).io 96 false (a.terminal+24) 8 (readTerminalHash3 he ht).permit).io 92 false ((payload a)+32) 8 (readPayloadHash3 he).permit)

private theorem safeFirst2 (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ht : a.terminal ≠ 0) (hp : a.parent ≠ 0) : Safe e a (pathFirst2 e a) 50 := by
  have rest : Safe e a (if a.payloadHash.w2 ≠ a.terminalHash.w2 then pathBad e else pathFirst3 e a) 47 := by
    split
    · exact (safeBad e he).raise (by decide)
    · exact (safeFirst3 e he ht hp).raise (by decide)
  exact (((rest.skip 88).io 84 false (a.terminal+16) 8 (readTerminalHash2 he ht).permit).io 80 false ((payload a)+24) 8 (readPayloadHash2 he).permit)

private theorem safeFirst1 (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ht : a.terminal ≠ 0) (hp : a.parent ≠ 0) : Safe e a (pathFirst1 e a) 53 := by
  have rest : Safe e a (if a.payloadHash.w1 ≠ a.terminalHash.w1 then pathBad e else pathFirst2 e a) 50 := by
    split
    · exact (safeBad e he).raise (by decide)
    · exact (safeFirst2 e he ht hp).raise (by decide)
  exact (((rest.skip 76).io 72 false (a.terminal+8) 8 (readTerminalHash1 he ht).permit).io 68 false ((payload a)+16) 8 (readPayloadHash1 he).permit)

private theorem safeFirst0 (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ht : a.terminal ≠ 0) (hp : a.parent ≠ 0) : Safe e a (pathFirst0 e a) 56 := by
  have rest : Safe e a (if a.payloadHash.w0 ≠ a.terminalHash.w0 then pathBad e else pathFirst1 e a) 53 := by
    split
    · exact (safeBad e he).raise (by decide)
    · exact (safeFirst1 e he ht hp).raise (by decide)
  exact (((rest.skip 64).io 60 false a.terminal 8 (readTerminalHash0 he ht).permit).io 56 false ((payload a)+8) 8 (readPayloadHash0 he).permit)

private theorem safeParentPresent (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ht : a.terminal ≠ 0) : Safe e a (pathParentPresent e a) 57 := by
  have rest : Safe e a (if a.parent = 0 then pathBad e else pathFirst0 e a) 56 := by
    split
    · exact (safeBad e he).raise (by decide)
    · rename_i hp; exact (safeFirst0 e he ht hp).raise (by decide)
  exact (rest.skip 52)

private theorem safeBlockPresent (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) : Safe e a (pathBlockPresent e a) 58 := by
  have rest : Safe e a (if a.terminal = 0 then pathBad e else pathParentPresent e a) 57 := by
    split
    · exact (safeBad e he).raise (by decide)
    · rename_i ht; exact (safeParentPresent e he ht).raise (by decide)
  exact (rest.skip 48)

private theorem safeHash3 (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) : Safe e a (pathHash3 e a) 60 := by
  have rest : Safe e a (if a.overrideHash.w3 ≠ 0 then pathActivation e a else pathBlockPresent e a) 58 := by
    split
    · exact (safeActivation e he).raise (by decide)
    · exact (safeBlockPresent e he).raise (by decide)
  exact ((rest.skip 44).io 40 false (a.config+1008) 8 (readOverrideHash3 he).permit)

private theorem safeHash2 (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) : Safe e a (pathHash2 e a) 62 := by
  have rest : Safe e a (if a.overrideHash.w2 ≠ 0 then pathActivation e a else pathHash3 e a) 60 := by
    split
    · exact (safeActivation e he).raise (by decide)
    · exact (safeHash3 e he).raise (by decide)
  exact ((rest.skip 36).io 32 false (a.config+1000) 8 (readOverrideHash2 he).permit)

private theorem safeHash1 (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) : Safe e a (pathHash1 e a) 64 := by
  have rest : Safe e a (if a.overrideHash.w1 ≠ 0 then pathActivation e a else pathHash2 e a) 62 := by
    split
    · exact (safeActivation e he).raise (by decide)
    · exact (safeHash2 e he).raise (by decide)
  exact ((rest.skip 28).io 24 false (a.config+992) 8 (readOverrideHash1 he).permit)

private theorem safeHash0 (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) : Safe e a (pathHash0 e a) 66 := by
  have rest : Safe e a (if a.overrideHash.w0 ≠ 0 then pathActivation e a else pathHash1 e a) 64 := by
    split
    · exact (safeActivation e he).raise (by decide)
    · exact (safeHash1 e he).raise (by decide)
  exact ((rest.skip 20).io 16 false (a.config+984) 8 (readOverrideHash0 he).permit)

private theorem safeStart (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) : Safe e a (pathStart e a) 70 := by
  exact (((((safeHash0 e he).skip 12).io 8 false (body a + payloadField a.preset) 8 (readPayloadOff he).permit).skip 4).io 0 false (a.block+88) 8 (readBodyOff he).permit)

theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a) :
    Safe e a (footprint e m a) (stepBound m a) := safeStart e he

private theorem access {e : Env} {m : Lantern.Reference.Memory} {a : Args} (_he : Entry m a)
    {l : List Event} (hs : Safe e a l (stepBound m a))
    (w : Bool) (q : Lantern.Reference.Address) (h : q ∈ dataBytes e w l) :
    if w then contract.writable m a q else contract.readable m a q := by
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  rw [← beq_iff_eq.mp hw]
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  rcases hs.accesses _ hx with ⟨d,n,hd,rfl⟩ | ⟨d,n,hd,rfl⟩
  · exact hd _ (List.mem_range.mp hj)
  · exact hd _ (List.mem_range.mp hj)


private theorem sameLog {e₁ e₂ : Env} {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (_he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (_hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    footprint e₁ m₁ a = footprint e₂ m₂ a := by

  simp only [footprint,pathBad,pathOk,pathOverride3,pathOverride2,pathOverride1,pathOverride0,pathActivation,pathPrior0,pathPrior1,pathPrior2,pathPrior3,pathReached0,pathReached1,pathReached2,pathReached3,pathSecond3,pathSecond2,pathSecond1,pathSecond0,pathFirst3,pathFirst2,pathFirst1,pathFirst0,pathParentPresent,pathBlockPresent,pathHash3,pathHash2,pathHash1,pathHash0,pathStart,readLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.2.1]


private theorem stackZero (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a) : stackUse e (footprint e m a) = 0 := by
  have allSp := (safety e m a he).sp
  have fold (l : List Event) (h : ∀ ev ∈ l, ev.sp = e.cpu.reg 2) :
      (l.map fun ev => (e.cpu.reg 2 - ev.sp).toNat).foldl max 0 = 0 := by
    induction l with
    | nil => rfl
    | cons ev rest ih =>
      simp only [List.map_cons, List.foldl_cons, h ev (List.mem_cons_self ..), BitVec.sub_self]
      change (rest.map _).foldl max 0 = _
      exact ih (fun ev hm => h ev (List.mem_cons_of_mem _ hm))
  exact fold _ allSp

attribute [local irreducible] footprint

private theorem projectedGuarantees (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (r : Replay e m a) :
    spec.Guarantees .riscv64 stepBound (stack e) m a (project e r.final.cpu (footprint e m a)) := by
  refine ⟨r.written,
    fun q hq => Or.inl (access he (safety e m a he) true q hq),
    fun q hq => Or.inl (access he (safety e m a he) false q hq), fun q hq _ _ => r.frame q hq,
    fun _ _ h => h.elim, fun _ => rfl, ?_, Nat.le_of_eq (stackZero e m a he), (safety e m a he).steps, rfl⟩
  intro c hc
  change c ∈ calls e (footprint e m a) at hc
  rw [(safety e m a he).silent] at hc
  exact (List.not_mem_nil hc).elim

private theorem expectedRun (e : Env) (m : Lantern.Reference.Memory) (a : Args) (ha : admitted e m a)
    (r : Replay e m a) {f : Final} {run : Lantern.Contract.Run} (hx : Exec e f run) :
    f = r.final ∧ run = project e r.final.cpu (footprint e m a) := by
  obtain ⟨es, hw, he⟩ := hx
  rw [ha.1.execRun] at hw
  obtain ⟨hs, hc, ht⟩ := GenericSailWalk.unique hw r.walk
  have hfinal : f = r.final := by
    calc
      f = ⟨f.sail, f.cpu⟩ := by cases f; rfl
      _ = ⟨r.final.sail, r.final.cpu⟩ := by rw [hs, hc]
      _ = r.final := by cases r.final; rfl
  exact ⟨hfinal, by rw [he, hfinal, ht]⟩

theorem equal : spec.Equal .riscv64 stepBound (machine) := by
  intro e m a he ha
  obtain ⟨r⟩ := replay e m a ha he
  let es := footprint e m a
  have hw : e.execRun e.sail e.cpu r.final.sail r.final.cpu es := by
    rw [ha.1.execRun]
    exact r.walk
  refine ⟨⟨r.final, project e r.final.cpu es, ⟨es, hw, rfl⟩⟩, ?_⟩
  intro f run hx
  obtain ⟨hf, hrun⟩ := expectedRun e m a ha r hx
  exact ⟨hrun.symm ▸ projectedGuarantees e m a he r, hf.symm ▸ r.returnAbi⟩
theorem publicTrace : contract.PublicTrace (machine) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ hpub hmem ex₁ ex₂
  obtain ⟨rep₁⟩ := replay e₁ m₁ a ha₁ he₁
  obtain ⟨rep₂⟩ := replay e₂ m₂ a ha₂ he₂
  obtain ⟨_, hr₁⟩ := expectedRun e₁ m₁ a ha₁ rep₁ ex₁
  obtain ⟨_, hr₂⟩ := expectedRun e₂ m₂ a ha₂ rep₂ ex₂
  rw [hr₁, hr₂]
  change Env at e₁ e₂
  have same := sameLog he₁ hpub hmem
  obtain ⟨hb, ht, _, hk, _, _, hp, _⟩ := hpub
  have hd (w : Bool) : dataBytes e₁ w (footprint e₁ m₁ a) = dataBytes e₂ w (footprint e₂ m₂ a) := by
    simp only [dataBytes,same,stack,image,hb,ht,hk,hp]
  exact ⟨hd false,hd true,(safety e₁ m₁ a he₁).silent.trans (safety e₂ m₂ a he₂).silent.symm,
    rfl,congrArg List.length same⟩

def controlExecution (e : Env) (f : Final)
    (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ trace : List (Event), e.execRun e.sail e.cpu f.sail f.cpu trace ∧ pcs = trace.map Event.pc

/-- The two genuine, return-delimited traces retire the same instruction addresses. -/
abbrev ControlTrace := Lantern.Reference.ValidateMergeBlock.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hpub hmem hex₁ hex₂
  obtain ⟨es₁, hw₁, rfl⟩ := hex₁
  obtain ⟨es₂, hw₂, rfl⟩ := hex₂
  obtain ⟨r₁⟩ := replay e₁ m₁ a ha₁ he₁
  obtain ⟨r₂⟩ := replay e₂ m₂ a ha₂ he₂
  rw [ha₁.1.execRun] at hw₁
  rw [ha₂.1.execRun] at hw₂
  have h₁ := (GenericSailWalk.unique hw₁ r₁.walk).2.2
  have h₂ := (GenericSailWalk.unique hw₂ r₂.walk).2.2
  change Env at e₁ e₂
  rw [h₁, h₂]
  exact congrArg (List.map Event.pc) (sameLog he₁ hpub hmem)

private theorem rangePairwise (a n : Nat) :
    (List.range' a n).Pairwise (fun x y => (x == y) = false) := by
  induction n generalizing a with
  | zero => exact .nil
  | succ n ih =>
    refine .cons (fun y hy => ?_) (ih (a + 1))
    rw [List.mem_range'] at hy
    simp [show a ≠ y by omega]

private def base : Addr := 0x8018f280

private def wArgs : Args :=
  ⟨.minimal,0x80190000,0,0,0x80198000,1160,104,512,0,0,zero,zero,zero,zero,zero,zero,zero,zero⟩
private def wMemory : Memory := fun p =>
  if 0x8018f280 ≤ p.toNat ∧ p.toNat < 0x8018f280 + 352 then linkedByte .minimal (p.toNat - 0x8018f280)
  else if p = 0x80190058 then 104 else if p = 0x801901f1 then 2 else 0
private def wAddresses : List Nat := List.range' 0x8018f280 (0x80198a00 - 0x8018f280)
private def wPerm (p : Addr) (n : Nat) : Bool :=
  decide (0x8018f280 ≤ p.toNat ∧ p.toNat + n ≤ 0x80198a00)
private def wCpu : CPU := {
  pc := base
  regs := fun i => if i = 1 then 0x80198a10 else if i = 2 then 0x80198a00
    else if i = 10 then addr wArgs.block else if i = 13 then addr wArgs.config else 0
  mem := (wMemory)
}
private def wRam := Std.ExtHashMap.ofList (wAddresses.map fun q => (q, (wMemory) (addr q)))
private def wSail : SailMachine := scalarStateInit base (wCpu).regs (wRam)
private def wEnv : Env := {
  sail := (wSail)
  cpu := (wCpu)
  base := base
  textBytes := 352
  entryOffset := 0
  bound := 0
  calleeName := fun _ => ""
  view := StateAgrees wPerm (wSail) (wCpu)
  board := ScalarBoard (wSail)
  placed := Placed .minimal wPerm base (wMemory)
  imageRead := ∀ q, Within base.toNat 352 q → wPerm q 1 = true
  canRead := wPerm
  canWrite := wPerm
  execRun := SailWalk wPerm
}

private theorem wImage (q : Addr) (hq : Within base.toNat 352 q) : wPerm q 1 = true := by
  change 0x8018f280 ≤ q.toNat ∧ q.toNat < 0x8018f280 + 352 at hq
  exact decide_eq_true (by omega)

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ (machine).admissible e m a := by
  have hram : RAMAgrees wPerm (wMemory) (wSail) := by
    intro p hp
    have hrange : 0x8018f280 ≤ p.toNat ∧ p.toNat + 1 ≤ 0x80198a00 := decide_eq_true_eq.mp hp
    have hmemIn : p.toNat ∈ wAddresses := List.mem_range'.mpr ⟨p.toNat - 0x8018f280, by omega, by omega⟩
    have hkv : (p.toNat, (wMemory) p) ∈ wAddresses.map (fun q => (q, (wMemory) (addr q))) :=
      List.mem_map.mpr ⟨p.toNat, hmemIn, by simp [addr]⟩
    have hpair : (wAddresses.map (fun q => (q, (wMemory) (addr q)))).Pairwise
        (fun x y => (x.1 == y.1) = false) := by
      rw [List.pairwise_map]
      exact rangePairwise _ _
    change (wRam)[p.toNat]? = some ((wMemory) p)
    exact Std.ExtHashMap.getElem?_ofList_of_mem (beq_self_eq_true p.toNat) hpair hkv
  have hcode : ∀ i < 352, (wMemory) (base + addr i) = linkedByte .minimal i := by
    intro i hi
    have hpc : (base + addr i).toNat = 0x8018f280 + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show base.toNat = 0x8018f280 from rfl,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    simp [wMemory, hpc, show 0x8018f280 + i < 0x8018f280 + 352 by omega]
  have ent : Entry wMemory wArgs := by
    constructor
    all_goals first
      | (unfold Fits; decide)
      | (intro h; exact (h rfl).elim)
      | (intro i hi;change i < 0 at hi;omega)
      | (decide +kernel)
  refine ⟨(wEnv), (wMemory), wArgs, ent, ?_⟩
  · refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, fun q hq => ?_, rfl⟩,
      { board := scalarStateInit_board _ _ _
        view := ⟨scalarStateInit_regsAgree (wCpu) _, hram⟩
        placed := ⟨by decide, by decide, hcode, wImage⟩
        imageRead := wImage
        memory := fun _ => rfl
        pc := rfl
        argCount := by decide
        argRegs := ?_
        argFit := by decide
        spAligned := by decide
        stackBound := rfl
        stackRAM := by decide
        raEven := by decide
        stackApart := ?_
        dataApart := ?_
        stackPerm := ?_
        readPerm := ?_
        writePerm := ?_ }, by decide, by decide, fun h => (h rfl).elim, fun h => (h rfl).elim⟩
    · have h : 0x8018f280 ≤ q.toNat ∧ q.toNat + 1 ≤ 0x80198a00 := decide_eq_true_eq.mp hq
      exact ⟨by omega, by omega⟩
    · intro i hi
      match i with
      | 0 | 1 | 2 | 3 => rfl
      | _ + 4 => change _ < 4 at hi; omega
    · intro q hq
      change 0x80198a00 - 0 ≤ q.toNat ∧ q.toNat < 0x80198a00 at hq
      omega
    · intro q hq h
      exact hq.elim
    · intro q hq
      change 0x80198a00 - 0 ≤ q.toNat ∧ q.toNat < 0x80198a00 at hq
      omega
    · intro q hq
      change Readable wArgs q at hq
      simp only [Readable, wArgs, Within, ne_eq, not_true_eq_false, false_and, or_false] at hq
      exact decide_eq_true (by omega)
    · intro q hq; exact hq.elim

end Lantern.Proofs.RISCV64.lantern_validate_merge_block

namespace Lantern.RISCV64.lantern_validate_merge_block

abbrev machine := Lantern.Proofs.RISCV64.lantern_validate_merge_block.machine
abbrev stepBound := Lantern.Proofs.RISCV64.lantern_validate_merge_block.stepBound

theorem equal : Lantern.Reference.ValidateMergeBlock.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.lantern_validate_merge_block.equal

theorem publicTrace : Lantern.Reference.ValidateMergeBlock.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.lantern_validate_merge_block.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.ValidateMergeBlock.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.RISCV64.lantern_validate_merge_block.nonVacuity

theorem controlTrace : Lantern.Proofs.RISCV64.lantern_validate_merge_block.ControlTrace :=
  Lantern.Proofs.RISCV64.lantern_validate_merge_block.controlTrace

end Lantern.RISCV64.lantern_validate_merge_block
