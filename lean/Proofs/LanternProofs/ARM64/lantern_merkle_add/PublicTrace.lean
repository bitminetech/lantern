import LanternProofs.ARM64.lantern_merkle_add.Spec

/-! The linked carry loop's trace depends on the public count and layout. -/
noncomputable section
namespace Lantern.Proofs.ARM64.lantern_merkle_add

open Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.MerkleAdd
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers

private def Targets (e : Contract.Env) (events : List Event) : Prop :=
  ∀ ev ∈ events, ev.target = none ∨ ev.target = some e.base ∨
    ev.target = some (lantern_sha256_short.shaAddress e)

private theorem Targets.append {e : Contract.Env} {left right : List Event}
    (hl : Targets e left) (hr : Targets e right) : Targets e (left ++ right) := by
  intro ev h
  exact (List.mem_append.mp h).elim (hl ev) (hr ev)

private theorem pairedHash (e1 e2 : Contract.Env) (input1 input2 output1 output2 : Arm64.State)
    (hash1 hash2 : List Event) (hbase : e1.base = e2.base) (htext : e1.textBytes = e2.textBytes)
    (hsp : input1.sp = input2.sp)
    (l1 : HoldsU64 (fun p => input1.mem.read8 p) (input1.sp.toNat + 192) 64)
    (l2 : HoldsU64 (fun p => input2.mem.read8 p) (input2.sp.toNat + 192) 64)
    (en1 : Lantern.Reference.Sha256Short.entry (fun p => input1.mem.read8 p) (shortArgs input1.sp))
    (en2 : Lantern.Reference.Sha256Short.entry (fun p => input2.mem.read8 p) (shortArgs input2.sp))
    (ad1 : lantern_sha256_short.machine.admissible (shortEnv e1 input1)
      (fun p => input1.mem.read8 p) (shortArgs input1.sp))
    (ad2 : lantern_sha256_short.machine.admissible (shortEnv e2 input2)
      (fun p => input2.mem.read8 p) (shortArgs input2.sp))
    (w1 : DWalk (shortProg e1) e1.mkEvent 0 input1 output1 hash1)
    (w2 : DWalk (shortProg e2) e2.mkEvent 0 input2 output2 hash2) :
    hash1 = hash2 ∧ Targets e1 hash1 := by
  have ha := congrArg shortArgs hsp
  have hcount : (shortArgs input1.sp).byteCount (fun p => input1.mem.read8 p) =
      (shortArgs input1.sp).byteCount (fun p => input2.mem.read8 p) := by
    change u64At (fun p => input1.mem.read8 p) (input1.sp.toNat + 192) =
      u64At (fun p => input2.mem.read8 p) (input1.sp.toNat + 192)
    rw [l1.2, hsp, l2.2]
  obtain ⟨eq, targets⟩ := lantern_sha256_short.pairedEvents (shortEnv e1 input1)
    (shortEnv e2 input2) _ _ (shortArgs input1.sp) output1 output2 hash1 hash2
    en1 (ha.symm ▸ en2) ad1 (ha.symm ▸ ad2) hbase htext hsp hcount w1 w2
  exact ⟨eq, fun ev h => (targets ev h).elim Or.inl (fun hc => Or.inr (Or.inr hc))⟩

private theorem evenTargets (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (level : Nat) (hl : level < MERKLE_DEPTH) (hent : entry m a)
    (hadm : Admissible (argsList a) 768 (spec.readable m a) (spec.writable m a) e m)
    (hash : List Event) (hhash : Targets e hash) : Targets e (evenEvents e a level hash) := by
  unfold evenEvents
  refine Targets.append (Targets.append (Targets.append (Targets.append ?_ ?_) hhash) ?_) ?_
  · intro ev h; exact (preHashAllowed e m a level hl hent hadm ev h).1
  · intro ev h
    simp only [callSetupEvents, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · intro ev h; exact (copyBackAllowed e m a hadm ev h).1
  · intro ev h
    by_cases hb : level + 1 < MERKLE_DEPTH <;> simp [carryTailEvents, hb] at h
    · rcases h with rfl | rfl | rfl | rfl <;> exact Or.inl rfl
    · rcases h with rfl | rfl | rfl | rfl | rfl <;> exact Or.inl rfl

set_option maxHeartbeats 1000000 in
private theorem pairedLoop
    (e1 e2 : Contract.Env) (m1 m2 : Lantern.Reference.Memory) (a : Args)
    (layout1 : HasLinkedCode e1) (layout2 : HasLinkedCode e2)
    (hent1 : entry m1 a) (hent2 : entry m2 a)
    (ad1 : Admissible (argsList a) 768 (spec.readable m1 a) (spec.writable m1 a) e1 m1)
    (ad2 : Admissible (argsList a) 768 (spec.readable m2 a) (spec.writable m2 a) e2 m2)
    (hbase : e1.base = e2.base) (htext : e1.textBytes = e2.textBytes)
    (hentry : e1.entryOffset = e2.entryOffset) (hsp : e1.state.sp = e2.state.sp)
    (b1 b2 : Vector Root MERKLE_DEPTH) (rem level size : Nat) (n1 n2 : Root)
    (s1 s2 : Arm64.State) (hrem : 0 < rem) (hbudget : level + rem = MERKLE_DEPTH)
    (l1 : LoopInv e1 m1 a b1 size level rem n1 s1) (l2 : LoopInv e2 m2 a b2 size level rem n2 s2) :
    ∃ f1 f2 evs, DWalk e1.prog e1.mkEvent 0 s1 f1 evs ∧
      DWalk e2.prog e2.mkEvent 0 s2 f2 evs ∧ Targets e1 evs := by
  have hcaller : caller e1 = caller e2 := by simp [caller, hbase, hentry]
  have hDepth : MERKLE_DEPTH = 40 := rfl
  induction rem generalizing level size n1 n2 s1 s2 with
  | zero => omega
  | succ rem ih =>
    have hlevel : level < MERKLE_DEPTH := by omega
    by_cases odd : size % 2 = 1
    · obtain ⟨f1, evs1, w1, eq1, _, targets1, _⟩ :=
        stepOdd e1 m1 a b1 size level (rem + 1) n1 s1 layout1 hent1 ad1 l1 (by omega) (by omega) odd
      obtain ⟨f2, evs2, w2, eq2, _⟩ :=
        stepOdd e2 m2 a b2 size level (rem + 1) n2 s2 layout2 hent2 ad2 l2 (by omega) (by omega) odd
      have hevs : evs1 = evs2 := by rw [eq1, eq2, hcaller, hsp]
      exact ⟨f1, f2, evs1, w1, hevs.symm ▸ w2, fun ev h => (targets1 ev h).1⟩
    · have even : size % 2 = 0 := by omega
      obtain ⟨t1, h1, i1, o1, w1, l1', sp1, _, _, _, _, _, len1, _, en1, sa1, sw1⟩ :=
        stepEven e1 m1 a b1 size level (rem + 1) n1 s1 layout1 hent1 ad1 l1 hlevel even
      obtain ⟨t2, h2, i2, o2, w2, l2', sp2, _, _, _, _, _, len2, _, en2, sa2, sw2⟩ :=
        stepEven e2 m2 a b2 size level (rem + 1) n2 s2 layout2 hent2 ad2 l2 hlevel even
      have isps : i1.sp = i2.sp := by rw [sp1, sp2, hsp]
      obtain ⟨heq, ht⟩ := pairedHash e1 e2 i1 i2 o1 o2 h1 h2 hbase htext isps len1 len2 en1 en2 sa1 sa2 sw1 sw2
      have prefixEq : evenEvents e1 a level h1 = evenEvents e2 a level h2 := by
        simp only [evenEvents, callSetupEvents, hcaller, hsp, hbase, heq]
      have targets := evenTargets e1 m1 a level hlevel hent1 ad1 h1 ht
      have w2' := prefixEq.symm ▸ w2
      by_cases next : level + 1 < MERKLE_DEPTH
      · simp only [ite_eq_left next, Nat.add_sub_cancel] at l1' l2'
        obtain ⟨f1, f2, evs, wt1, wt2, tt⟩ :=
          ih (level + 1) (size / 2) _ _ t1 t2 (by omega) (by omega) l1' l2'
        exact ⟨f1, f2, _, w1.toDWalk wt1, w2'.toDWalk wt2, targets.append tt⟩
      · have exit1 : t1.pc = caller e1 + BitVec.ofNat 64 (4 * 49) := by simpa [next] using l1'.pc
        have exit2 : t2.pc = caller e2 + BitVec.ofNat 64 (4 * 49) := by simpa [next] using l2'.pc
        obtain ⟨f1, evs1, wt1, eq1, _, ta1, _⟩ :=
          runEpilogue e1 layout1 e1.state.sp t1 rfl ad1.stackBytes ad1.spAligned ad1.stackRoom
            ad1.stackPerm l1'.cl l1'.run exit1 l1'.sp l1'.x18 l1'.perm l1'.saved29 l1'.saved30 l1'.saved
        obtain ⟨f2, evs2, wt2, eq2, _⟩ :=
          runEpilogue e2 layout2 e2.state.sp t2 rfl ad2.stackBytes ad2.spAligned ad2.stackRoom
            ad2.stackPerm l2'.cl l2'.run exit2 l2'.sp l2'.x18 l2'.perm l2'.saved29 l2'.saved30 l2'.saved
        have eq : evs1 = evs2 := by rw [eq1, eq2, hcaller, hsp]
        exact ⟨f1, f2, _, w1.toDWalk wt1, w2'.toDWalk (eq.symm ▸ wt2),
          targets.append (fun ev h => Or.inl (ta1 ev h).1)⟩

theorem linkedPublicTrace : spec.PublicTrace linkedMachine := by
  intro e1 e2 m1 m2 a f1 f2 r1 r2 en1 en2 ⟨layout1, ad1⟩ ⟨layout2, ad2⟩ pub pubMem exec1 exec2
  rcases pub with ⟨hbase, htext, hent, hstack, _, hsp, _⟩
  have hcaller : caller e1 = caller e2 := by simp [caller, hbase, hent]
  have hcount : u64At m1 a.tree = u64At m2 a.tree := by
    unfold u64At
    apply readLE_congr
    intro n hn
    apply pubMem
    · left
      unfold Within
      have hfit := en1.2.1
      have ht : a.tree + n < 2 ^ 64 := by unfold Fits TREE_BYTES MERKLE_DEPTH at hfit; omega
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht]
      unfold TREE_BYTES MERKLE_DEPTH
      omega
    · exact fun h => h
  have hsize : expectedSize m1 a.tree = expectedSize m2 a.tree := by unfold expectedSize; rw [hcount]
  obtain ⟨s1, p1, w1, eq1, _, t1, l1⟩ := runPrologue e1 m1 a layout1 en1 ad1
  obtain ⟨s2, p2, w2, eq2, _, _, l2⟩ := runPrologue e2 m2 a layout2 en2 ad2
  have peq : p1 = p2 := by rw [eq1, eq2, hcaller, hsp]
  obtain ⟨f1', f2', evs, wt1, wt2, targets⟩ :=
    pairedLoop e1 e2 m1 m2 a layout1 layout2 en1 en2 ad1 ad2 hbase htext hent hsp _ _
      MERKLE_DEPTH 0 (expectedSize m1 a.tree) _ _ s1 s2 (by decide) (by decide) l1 (hsize.symm ▸ l2)
  have wAll1 := w1.toDWalk wt1
  have wAll2 := (peq.symm ▸ w2).toDWalk wt2
  rcases exec1 with ⟨evs1, wx1, rfl⟩
  rcases exec2 with ⟨evs2, wx2, rfl⟩
  have evsEq : evs2 = evs1 := (DWalk.unique wx2 wAll2).2.trans (DWalk.unique wx1 wAll1).2.symm
  rw [evsEq]
  have hstk_eq : ∀ p, stack e1 p ↔ stack e2 p := fun p => by simp only [stack, hsp, hstack]
  have himg_eq : ∀ p, image e1 p ↔ image e2 p := fun p => by simp only [image, hbase, htext]
  have hdata (b : Bool) : dataBytes e1 b evs1 = dataBytes e2 b evs1 := by
    dsimp only [dataBytes]
    refine congrArg (fun f => List.filter f _) (funext fun p => ?_)
    by_cases hs : stack e1 p <;> by_cases hi : image e1 p <;>
      simp [hs, hi, (hstk_eq p).mp, (himg_eq p).mp, mt (hstk_eq p).mpr, mt (himg_eq p).mpr]
  refine ⟨hdata false, hdata true, ?_, rfl, rfl⟩
  have tt : Targets e1 evs1 := (DWalk.unique wx1 wAll1).2.symm ▸
    Targets.append (fun ev h => (t1 ev h).1) targets
  have shaEq : lantern_sha256_short.shaAddress e1 = lantern_sha256_short.shaAddress e2 := by
    simp [lantern_sha256_short.shaAddress, lantern_sha256_short.shaOffset, hbase, htext]
  have namesShort : e1.calleeName e1.base = e2.calleeName e1.base := by
    rw [layout1.shortName, hbase, layout2.shortName]
  have namesCrypto : e1.calleeName (lantern_sha256_short.shaAddress e1) =
      e2.calleeName (lantern_sha256_short.shaAddress e1) := by
    rw [layout1.cryptoName, shaEq, layout2.cryptoName]
  change calls e1 evs1 = calls e2 evs1
  have callsEq (es : List Event) (hs : Targets e1 es) : calls e1 es = calls e2 es := by
    induction es with
    | nil => rfl
    | cons ev tail ih =>
      have tailEq := ih (fun p hp => hs p (List.mem_cons_of_mem _ hp))
      rcases hs ev List.mem_cons_self with tar | tar | tar
      · simpa [calls, tar] using tailEq
      · simp only [calls, List.filterMap_cons, tar, Option.map_some, namesShort]
        exact congrArg (_ :: ·) tailEq
      · simp only [calls, List.filterMap_cons, tar, Option.map_some, namesCrypto]
        exact congrArg (_ :: ·) tailEq
  exact callsEq evs1 tt

end Lantern.Proofs.ARM64.lantern_merkle_add
