import LanternProofs.RISCV64.lantern_merkle_add.Replay

/-! Classify the actual event bytes, call sites, and stack use. -/
noncomputable section
namespace Lantern.Proofs.RISCV64.lantern_merkle_add

set_option maxRecDepth 16384

open Lantern.Models.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Reference
open Lantern.Reference.MerkleAdd

def EventInv (e : Lantern.Proofs.RISCV64.Contract.Env)
    (m : Lantern.Reference.Memory) (a : Args) (evs : List Event) : Prop :=
  ∀ ev ∈ evs,
    (e.cpu.reg 2#5 - ev.sp).toNat ≤ 832 ∧
    (∀ c, ev.target = some c → c = e.base ∨ c = SHA e) ∧
    (∀ acc ∈ ev.accesses, ∀ p ∈ acc.addresses,
      stack e p ∨ image e p ∨
      (acc.write = false ∧ spec.readable m a p) ∨
      (acc.write = true ∧ spec.writable m a p))

private theorem eventInv_append {e : Lantern.Proofs.RISCV64.Contract.Env}
    {m : Lantern.Reference.Memory} {a : Args} {l1 l2 : List Event}
    (h1 : EventInv e m a l1) (h2 : EventInv e m a l2) :
    EventInv e m a (l1 ++ l2) := by
  intro ev hev
  rcases List.mem_append.mp hev with h | h
  · exact h1 ev h
  · exact h2 ev h

private theorem eventInv_cons {e : Lantern.Proofs.RISCV64.Contract.Env}
    {m : Lantern.Reference.Memory} {a : Args} {ev : Event} {l : List Event}
    (h1 : EventInv e m a [ev]) (h2 : EventInv e m a l) :
    EventInv e m a (ev :: l) :=
  eventInv_append h1 h2

private theorem empty_ev_inv {e : Lantern.Proofs.RISCV64.Contract.Env}
    {m : Lantern.Reference.Memory} {a : Args} {pc sp : Addr}
    (hsp : (e.cpu.reg 2#5 - sp).toNat ≤ 832) :
    EventInv e m a [{ pc := pc, sp := sp, accesses := [], target := none }] := by
  intro ev hev; simp only [List.mem_singleton] at hev; subst ev
  exact ⟨hsp, fun _ h => by simp at h, fun _ h => by simp at h⟩

private theorem slot_ev_inv {e : Lantern.Proofs.RISCV64.Contract.Env}
    {m : Lantern.Reference.Memory} {a : Args} (hr : RunEnv e m a)
    (pc : Addr) (w : Bool) (k : Nat) (hk : k + 8 ≤ 208)
    (hsp : (e.cpu.reg 2#5 - (e.cpu.reg 2#5 - 208#64)).toNat ≤ 832) :
    EventInv e m a
      [{ pc := pc, sp := e.cpu.reg 2#5 - 208#64, accesses := [⟨w, (e.cpu.reg 2#5 - 208#64) + BitVec.ofNat 64 k, 8⟩], target := none }] := by
  intro ev hev; simp only [List.mem_singleton] at hev; subst ev
  refine ⟨hsp, fun _ h => by simp at h, fun acc hacc p hp => ?_⟩
  simp only [List.mem_singleton] at hacc; subst acc
  simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
  obtain ⟨j, hj, rfl⟩ := hp
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, sp1_add_eq, show 624 + (k + j) = 624 + k + j by omega]
  exact Or.inl (stack_pred_of_sub hr (624 + k + j) (by omega))

private theorem copy32Events_props (base sp0 : Addr) (srcAddr dstAddr : Addr) (off : Nat)
    {e : Lantern.Proofs.RISCV64.Contract.Env} {m : Lantern.Reference.Memory} {a : Args}
    (_hr : RunEnv e m a) (hsp : (e.cpu.reg 2#5 - sp0).toNat ≤ 832)
    (hsrc : ∀ j < 32, stack e (srcAddr + BitVec.ofNat 64 j) ∨ spec.readable m a (srcAddr + BitVec.ofNat 64 j))
    (hdst : ∀ j < 32, stack e (dstAddr + BitVec.ofNat 64 j) ∨ spec.writable m a (dstAddr + BitVec.ofNat 64 j)) :
    EventInv e m a (copy32Events base sp0 srcAddr dstAddr off) ∧
    (copy32Events base sp0 srcAddr dstAddr off).length = 8 := by
  have hacc (baseAddr : Addr) (k : Nat) (hk : k + 8 ≤ 32) (w : Bool)
      (hP : ∀ j < 32, stack e (baseAddr + BitVec.ofNat 64 j) ∨
        (if w then spec.writable m a (baseAddr + BitVec.ofNat 64 j) else spec.readable m a (baseAddr + BitVec.ofNat 64 j))) :
      ∀ p ∈ DataAccess.addresses ⟨w, baseAddr + BitVec.ofNat 64 k, 8⟩,
        stack e p ∨ image e p ∨
        (w = false ∧ spec.readable m a p) ∨ (w = true ∧ spec.writable m a p) := by
    intro p hp
    simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
    obtain ⟨j, hj, rfl⟩ := hp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rcases hP (k + j) (by omega) with hs | hp_rw
    · exact Or.inl hs
    · cases w
      · right; right; left; exact ⟨rfl, hp_rw⟩
      · right; right; right; exact ⟨rfl, hp_rw⟩
  have hacc0 (baseAddr : Addr) (w : Bool)
      (hP : ∀ j < 32, stack e (baseAddr + BitVec.ofNat 64 j) ∨
        (if w then spec.writable m a (baseAddr + BitVec.ofNat 64 j) else spec.readable m a (baseAddr + BitVec.ofNat 64 j))) :
      ∀ p ∈ DataAccess.addresses ⟨w, baseAddr, 8⟩,
        stack e p ∨ image e p ∨
        (w = false ∧ spec.readable m a p) ∨ (w = true ∧ spec.writable m a p) := by
    simpa only [BitVec.add_zero] using hacc baseAddr 0 (by omega) w hP
  refine ⟨fun ev hev => ?_, rfl⟩
  simp only [copy32Events, List.mem_cons, List.not_mem_nil, or_false] at hev
  rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨hsp, fun _ h => by simp at h, fun acc hacc p hp => by simp at hacc; subst acc; exact hacc0 srcAddr false hsrc p hp⟩
  · exact ⟨hsp, fun _ h => by simp at h, fun acc hacc p hp => by simp at hacc; subst acc; exact hacc srcAddr 8 (by omega) false hsrc p hp⟩
  · exact ⟨hsp, fun _ h => by simp at h, fun acc hacc p hp => by simp at hacc; subst acc; exact hacc0 dstAddr true hdst p hp⟩
  · exact ⟨hsp, fun _ h => by simp at h, fun acc hacc p hp => by simp at hacc; subst acc; exact hacc dstAddr 8 (by omega) true hdst p hp⟩
  · exact ⟨hsp, fun _ h => by simp at h, fun acc hacc p hp => by simp at hacc; subst acc; exact hacc srcAddr 16 (by omega) false hsrc p hp⟩
  · exact ⟨hsp, fun _ h => by simp at h, fun acc hacc p hp => by simp at hacc; subst acc; exact hacc srcAddr 24 (by omega) false hsrc p hp⟩
  · exact ⟨hsp, fun _ h => by simp at h, fun acc hacc p hp => by simp at hacc; subst acc; exact hacc dstAddr 16 (by omega) true hdst p hp⟩
  · exact ⟨hsp, fun _ h => by simp at h, fun acc hacc p hp => by simp at hacc; subst acc; exact hacc dstAddr 24 (by omega) true hdst p hp⟩

private theorem prologueEvents_props {e : Lantern.Proofs.RISCV64.Contract.Env}
    {m : Lantern.Reference.Memory} {a : Args} (hr : RunEnv e m a) :
    EventInv e m a (prologueEvents (caller e) (e.cpu.reg 2#5) a) ∧
    (prologueEvents (caller e) (e.cpu.reg 2#5) a).length = 28 := by
  have h160_le : (e.cpu.reg 2#5 - (e.cpu.reg 2#5 - 208#64)).toNat ≤ 832 := by
    rw [show e.cpu.reg 2#5 - (e.cpu.reg 2#5 - 208#64) = 208#64 by bv_omega]; decide
  have hfitLeaf : Fits a.leaf 32 := hr.hentry.2.2.2.1
  have hfitTree : a.tree + 1288 ≤ 2 ^ 64 := hr.hentry.2.1
  have htree8 (pc : Addr) (w : Bool) :
      EventInv e m a [{ pc := pc, sp := e.cpu.reg 2#5 - 208#64, accesses := [⟨w, addr a.tree, 8⟩], target := none }] := by
    intro ev hev; simp only [List.mem_singleton] at hev; subst ev
    refine ⟨h160_le, fun _ h => by simp at h, fun acc hacc p hp => ?_⟩
    simp only [List.mem_singleton] at hacc; subst acc
    simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
    obtain ⟨j, hj, rfl⟩ := hp
    rw [addr_add_eq_nat (by omega)]
    have hw_t : Within a.tree TREE_BYTES (addr (a.tree + j)) := by
      unfold Within TREE_BYTES MERKLE_DEPTH; rw [addr_toNat_eq_of_lt (by omega)]; omega
    cases w
    · right; right; left; exact ⟨rfl, Or.inl hw_t⟩
    · right; right; right; exact ⟨rfl, hw_t⟩
  have hc32 := copy32Events_props (caller e) (e.cpu.reg 2#5 - 208#64) (addr a.leaf) ((e.cpu.reg 2#5 - 208#64) + 32#64) 0x1e hr
    h160_le
    (fun j hj => by
      right; rw [addr_add_eq_nat (by unfold Fits at hfitLeaf; omega)]
      exact Or.inr (by unfold Within; rw [addr_toNat_eq_of_lt (by unfold Fits at hfitLeaf; omega)]; omega))
    (fun j hj => by
      left; rw [show (32#64 : Addr) = BitVec.ofNat 64 32 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add, sp1_add_eq,
        show 624 + (32 + j) = 624 + 32 + j by omega]
      exact stack_pred_of_sub hr (624 + 32 + j) (by omega))
  refine ⟨?_, by simp [prologueEvents, prologueSavesEvents, hc32.2]⟩
  unfold prologueEvents prologueSavesEvents
  refine eventInv_append (eventInv_append (eventInv_append ?_ ?_) hc32.1) ?_
  · refine eventInv_cons (empty_ev_inv (by simp)) (eventInv_cons (slot_ev_inv hr _ true 112 (by decide) h160_le)
      (eventInv_cons (slot_ev_inv hr _ true 120 (by decide) h160_le) (eventInv_cons (slot_ev_inv hr _ true 128 (by decide) h160_le)
      (eventInv_cons (slot_ev_inv hr _ true 136 (by decide) h160_le) (eventInv_cons (slot_ev_inv hr _ true 144 (by decide) h160_le)
      (eventInv_cons (slot_ev_inv hr _ true 152 (by decide) h160_le) (eventInv_cons (slot_ev_inv hr _ true 160 (by decide) h160_le)
      (eventInv_cons (slot_ev_inv hr _ true 168 (by decide) h160_le) (eventInv_cons (slot_ev_inv hr _ true 176 (by decide) h160_le)
      (eventInv_cons (slot_ev_inv hr _ true 184 (by decide) h160_le) (slot_ev_inv hr _ true 192 (by decide) h160_le)))))))))))
  · exact eventInv_cons (empty_ev_inv h160_le) (empty_ev_inv h160_le)
  · exact eventInv_cons (empty_ev_inv h160_le) (eventInv_cons (slot_ev_inv hr _ true 96 (by decide) h160_le)
      (eventInv_cons (htree8 _ false) (eventInv_cons (empty_ev_inv h160_le)
        (eventInv_cons (htree8 _ true) (empty_ev_inv h160_le)))))

private theorem loopHeaderEvents_props {e : Lantern.Proofs.RISCV64.Contract.Env}
    {m : Lantern.Reference.Memory} {a : Args} (_hr : RunEnv e m a) :
    EventInv e m a (loopHeaderEvents (caller e) (e.cpu.reg 2#5)) ∧
    (loopHeaderEvents (caller e) (e.cpu.reg 2#5)).length = 2 := by
  have h160_le : (e.cpu.reg 2#5 - (e.cpu.reg 2#5 - 208#64)).toNat ≤ 832 := by
    rw [show e.cpu.reg 2#5 - (e.cpu.reg 2#5 - 208#64) = 208#64 by bv_omega]; decide
  exact ⟨eventInv_cons (empty_ev_inv h160_le) (empty_ev_inv h160_le), rfl⟩

private theorem returnEvents_props {e : Lantern.Proofs.RISCV64.Contract.Env}
    {m : Lantern.Reference.Memory} {a : Args} (hr : RunEnv e m a) :
    EventInv e m a (returnEvents e) ∧
    (returnEvents e).length = 14 := by
  have h160_le : (e.cpu.reg 2#5 - (e.cpu.reg 2#5 - 208#64)).toNat ≤ 832 := by
    rw [show e.cpu.reg 2#5 - (e.cpu.reg 2#5 - 208#64) = 208#64 by bv_omega]; decide
  refine ⟨?_, rfl⟩
  unfold returnEvents restoreEvents
  refine eventInv_cons (empty_ev_inv h160_le) ?_
  refine eventInv_cons (slot_ev_inv hr _ false 112 (by decide) h160_le) ?_
  refine eventInv_cons (slot_ev_inv hr _ false 120 (by decide) h160_le) ?_
  refine eventInv_cons (slot_ev_inv hr _ false 128 (by decide) h160_le) ?_
  refine eventInv_cons (slot_ev_inv hr _ false 136 (by decide) h160_le) ?_
  refine eventInv_cons (slot_ev_inv hr _ false 144 (by decide) h160_le) ?_
  refine eventInv_cons (slot_ev_inv hr _ false 152 (by decide) h160_le) ?_
  refine eventInv_cons (slot_ev_inv hr _ false 160 (by decide) h160_le) ?_
  refine eventInv_cons (slot_ev_inv hr _ false 168 (by decide) h160_le) ?_
  refine eventInv_cons (slot_ev_inv hr _ false 176 (by decide) h160_le) ?_
  refine eventInv_cons (slot_ev_inv hr _ false 184 (by decide) h160_le) ?_
  refine eventInv_cons (slot_ev_inv hr _ false 192 (by decide) h160_le) ?_
  refine eventInv_cons (empty_ev_inv h160_le) ?_
  exact empty_ev_inv (by rw [BitVec.sub_self]; simp)

theorem eventInv_stackUse {e : Lantern.Proofs.RISCV64.Contract.Env}
    {m : Lantern.Reference.Memory} {a : Args} {evs : List Event}
    (hinv : EventInv e m a evs) : stackUse e evs ≤ 832 := by
  have hmem : ∀ ev ∈ evs, (e.cpu.reg 2 - ev.sp).toNat ≤ 832 := fun ev hev =>
    (hinv ev hev).1
  have aux : ∀ (l : List Event), (∀ ev ∈ l, (e.cpu.reg 2 - ev.sp).toNat ≤ 832) →
      ∀ init, init ≤ 832 →
      (l.map fun ev => (e.cpu.reg 2 - ev.sp).toNat).foldl max init ≤ 832 := by
    intro l
    induction l with
    | nil => intro _ init hi; exact hi
    | cons hd tl ih =>
      intro hl init hi
      simp only [List.map_cons, List.foldl_cons]
      exact ih (fun ev hev => hl ev (List.mem_cons_of_mem _ hev)) _
        (Nat.max_le.mpr ⟨hi, hl hd (List.mem_cons_self ..)⟩)
  exact aux evs hmem 0 (by omega)

theorem eventInv_dataBytes {e : Lantern.Proofs.RISCV64.Contract.Env}
    {m : Lantern.Reference.Memory} {a : Args} {evs : List Event}
    (hinv : EventInv e m a evs) :
    (∀ p ∈ dataBytes e true evs, spec.writable m a p) ∧
    (∀ p ∈ dataBytes e false evs, spec.readable m a p ∨ spec.writable m a p) := by
  constructor
  · intro p hp
    simp only [dataBytes, List.mem_filter, List.mem_flatMap, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq] at hp
    obtain ⟨⟨acc, ⟨⟨ev, hev, hacc⟩, hwr⟩, hp_mem⟩, hnst, hnim⟩ := hp
    rcases (hinv ev hev).2.2 acc hacc p hp_mem with hs | hi | ⟨hr, _⟩ | ⟨_, hw⟩
    · exact False.elim (hnst hs)
    · exact False.elim (hnim hi)
    · rw [hwr] at hr; cases hr
    · exact hw
  · intro p hp
    simp only [dataBytes, List.mem_filter, List.mem_flatMap, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq] at hp
    obtain ⟨⟨acc, ⟨⟨ev, hev, hacc⟩, hwr⟩, hp_mem⟩, hnst, hnim⟩ := hp
    rcases (hinv ev hev).2.2 acc hacc p hp_mem with hs | hi | ⟨_, hr⟩ | ⟨_, hw⟩
    · exact False.elim (hnst hs)
    · exact False.elim (hnim hi)
    · exact Or.inl hr
    · exact Or.inr hw

theorem eventInv_calls {e : Lantern.Proofs.RISCV64.Contract.Env}
    {m : Lantern.Reference.Memory} {a : Args} {evs : List Event}
    (hr : RunEnv e m a) (hinv : EventInv e m a evs) : ∀ c ∈ calls e evs, c ∈ spec.callees := by
  intro c hc
  simp only [calls, List.mem_filterMap] at hc
  obtain ⟨ev, hev, hopt⟩ := hc
  cases ht : ev.target with
  | none => rw [ht] at hopt; cases hopt
  | some tg =>
    rw [ht] at hopt; simp only [Option.map_some, Option.some.injEq] at hopt
    rw [← hopt]
    rcases (hinv ev hev).2.1 tg ht with h | h
    · rw [h, hr.layout.shortName]; simp [spec]
    · rw [h, hr.layout.cryptoName]; simp [spec]


private theorem dataBytes_mem {e : Env} {events : List Event} {ev : Event} {a : DataAccess}
    {p : Addr} (hev : ev ∈ events) (ha : a ∈ ev.accesses) (hp : p ∈ a.addresses)
    (nos : ¬stack e p) (noi : ¬image e p) : p ∈ dataBytes e a.write events := by
  simp only [dataBytes, List.mem_filter, List.mem_flatMap, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq]
  exact ⟨⟨a, ⟨⟨ev, hev, ha⟩, rfl⟩, hp⟩, nos, noi⟩

private theorem mem_le_maxFold {x : Nat} {l : List Nat} (h : x ∈ l) (z : Nat) :
    x ≤ l.foldl max z := by
  induction l generalizing z with
  | nil => cases h
  | cons a tl ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp h with hx | ht
    · subst x
      have all (l : List Nat) (b : Nat) : b ≤ l.foldl max b := by
        induction l generalizing b with
        | nil => rfl
        | cons hd tl ih =>
          rw [List.foldl_cons]; exact (Nat.le_max_left b hd).trans (ih _)
      exact (Nat.le_max_right z a).trans (all _ _)
    · exact ih ht _

private theorem localStack {e : Env} {m a} (hr : RunEnv e m a)
    (off : Nat) {p : Addr} (h : off < 208)
    (eq : p = localSP e + BitVec.ofNat 64 off) : stack e p := by
  rw [eq]
  change stack e (e.cpu.reg 2#5 - 208#64 + BitVec.ofNat 64 off)
  rw [sp1_add_eq]; exact stack_pred_of_sub hr _ (by omega)

private theorem hashEvents_props {e : Env} {m a hash}
    (hr : RunEnv e m a) (witness : HashExecution e hash) :
    EventInv e m a hash ∧ hash.length ≤ 18 + 6 * 64 + 2 * (Crypto.RISCV64.callCode 64).length := by
  obtain ⟨ms, s, f, sp, length, _, _, _, guar⟩ := witness
  have spNat : (localSP e).toNat = (e.cpu.reg 2#5).toNat - 208 := by
    obtain ⟨lo, hi⟩ := runEnv_stackRAM hr
    change (e.cpu.reg 2#5 - 208#64).toNat = _
    simpa using stack_sub_add_toNat (e.cpu.reg 2#5) 208 0 (by omega) (by decide)
  refine ⟨?_, ?_⟩
  · intro ev hev
    have used : (s.reg 2#5 - ev.sp).toNat ≤ 624 :=
      (mem_le_maxFold (List.mem_map.mpr ⟨ev, hev, rfl⟩) 0).trans guar.stack
    have shift : e.cpu.reg 2#5 - ev.sp = (s.reg 2#5 - ev.sp) + 208#64 := by
      rw [sp]; change _ = (e.cpu.reg 2#5 - 208#64 - ev.sp) + 208#64; bv_omega
    refine ⟨?_, ?_, fun acc ha p hp => ?_⟩
    · rw [shift, BitVec.toNat_add]
      have h208 : (208#64 : Addr).toNat = 208 := rfl
      rw [h208, Nat.mod_eq_of_lt (by omega)]; omega
    · intro p target
      have observed : (shortEnv e ms s).calleeName p ∈ calls (shortEnv e ms s) hash := by
        exact List.mem_filterMap.mpr ⟨ev, hev, by rw [target]; rfl⟩
      have declared := guar.calls _ observed
      have eq : p = SHA e := by
        by_contra ne
        have bne : (p == SHA e) = false := beq_eq_false_iff_ne.mpr ne
        change (if p == SHA e then "crypto_sha256" else "") ∈ ["crypto_sha256"] at declared
        simp [bne] at declared
      exact Or.inr eq
    · by_cases inStack : stack (shortEnv e ms s) p
      · left
        change (s.reg 2#5).toNat - 624 ≤ p.toNat ∧ p.toNat < (s.reg 2#5).toNat at inStack
        unfold stack
        rw [hr.hadm.stackBound]
        change (e.cpu.reg 2#5).toNat - 832 ≤ p.toNat ∧ p.toNat < (e.cpu.reg 2#5).toNat
        rw [sp, spNat] at inStack; omega
      by_cases inImage : image (shortEnv e ms s) p
      · exact Or.inr (Or.inl inImage)
      have mem := dataBytes_mem hev ha hp inStack inImage
      have within : Within (localSP e).toNat 104 p := by
        cases aw : acc.write
        · rw [aw] at mem
          rcases guar.reads p mem with rd | wr | bad
          · change Within (s.reg 2#5).toNat ((shortArgs (s.reg 2#5)).byteCount s.mem) p ∨
                Within ((s.reg 2#5).toNat + 96) 8 p at rd
            rw [length, sp] at rd
            unfold Within at *; rcases rd with h | h <;> omega
          · change Within ((s.reg 2#5).toNat + 64) 32 p at wr
            rw [sp] at wr; unfold Within at *; omega
          · cases bad
        · rw [aw] at mem
          rcases guar.writes p mem with wr | bad
          · change Within ((s.reg 2#5).toNat + 64) 32 p at wr
            rw [sp] at wr; unfold Within at *; omega
          · cases bad
      left
      apply within_sp1_stack hr (off := 0) (len := 104) (by decide) p
      simpa only [Nat.add_zero] using within
  · have steps := guar.steps
    change hash.length ≤ Lantern.RISCV64.lantern_sha256_short.stepBound s.mem (shortArgs (s.reg 2#5)) at steps
    unfold Lantern.RISCV64.lantern_sha256_short.stepBound at steps
    rwa [length] at steps

private theorem branchByte {e : Env} {m a} (hr : RunEnv e m a) {lvl j : Nat}
    (hl : lvl < MERKLE_DEPTH) (hj : j < 32) :
    Within a.tree TREE_BYTES ((addr (a.tree + 8 + 32 * lvl)) + BitVec.ofNat 64 j) := by
  have ht : a.tree + 1288 ≤ 2 ^ 64 := hr.hentry.2.1
  unfold MERKLE_DEPTH at hl
  rw [addr_add_eq_nat (by omega)]
  unfold Within TREE_BYTES MERKLE_DEPTH
  rw [addr_toNat_eq_of_lt (by omega)]
  omega

private theorem localDepth {e : Env} : (e.cpu.reg 2#5 - localSP e).toNat ≤ 832 := by
  change (e.cpu.reg 2#5 - (e.cpu.reg 2#5 - 208#64)).toNat ≤ 832
  rw [show e.cpu.reg 2#5 - (e.cpu.reg 2#5 - 208#64) = 208#64 by bv_omega]; decide

private theorem oddEvents_props {e : Env} {m a} (hr : RunEnv e m a) {lvl : Nat}
    (hl : lvl < MERKLE_DEPTH) : EventInv e m a (oddEvents e a lvl) := by
  have slots := copy32Events_props (caller e) (localSP e) (localSP e + 32#64)
    (addr (a.tree + 8 + 32 * lvl)) 0xd4 hr localDepth
    (fun j hj => Or.inl (localStack hr (32 + j) (by omega) (by rw [BitVec.add_assoc, ← BitVec.ofNat_add])))
    (fun j hj => Or.inr (branchByte hr hl hj))
  unfold oddEvents
  refine eventInv_append (eventInv_append (loopHeaderEvents_props hr).1 ?_) slots.1
  exact eventInv_cons (empty_ev_inv localDepth) (eventInv_cons (empty_ev_inv localDepth)
    (eventInv_cons (empty_ev_inv localDepth) (empty_ev_inv localDepth)))

private theorem evenEvents_props {e : Env} {m a} (hr : RunEnv e m a) {lvl : Nat} {hash : List Event}
    (hl : lvl < MERKLE_DEPTH) (witness : HashExecution e hash) :
    EventInv e m a (evenEvents e a lvl hash) ∧
    (evenEvents e a lvl hash).length ≤ 34 + (18 + 6 * 64 + 2 * (Crypto.RISCV64.callCode 64).length) := by
  have has := hashEvents_props hr witness
  have left := copy32Events_props (caller e) (localSP e) (addr (a.tree + 8 + 32 * lvl))
    (localSP e) 0x62 hr localDepth (fun j hj => Or.inr (Or.inl (branchByte hr hl hj)))
    (fun j hj => Or.inl (localStack hr j (by omega) rfl))
  have digest := copy32Events_props (caller e) (localSP e) (localSP e + 64#64)
    (localSP e + 32#64) 0x98 hr localDepth
    (fun j hj => Or.inl (localStack hr (64 + j) (by omega) (by rw [BitVec.add_assoc, ← BitVec.ofNat_add])))
    (fun j hj => Or.inl (localStack hr (32 + j) (by omega) (by rw [BitVec.add_assoc, ← BitVec.ofNat_add])))
  have setter : EventInv e m a (setupEvents e (localSP e)) := by
    unfold setupEvents
    refine eventInv_cons (empty_ev_inv localDepth) (eventInv_cons (empty_ev_inv localDepth)
      (eventInv_cons (empty_ev_inv localDepth) (eventInv_cons (empty_ev_inv localDepth) ?_)))
    intro ev mem
    simp only [List.mem_singleton] at mem; subst ev
    refine ⟨localDepth, ?_, fun acc no => by simp at no⟩
    intro p h
    simp only [Option.some.injEq] at h
    exact Or.inl h.symm
  have tail : EventInv e m a (carryEvents e (localSP e) lvl) := by
    unfold carryEvents
    apply eventInv_append
    · exact eventInv_cons (empty_ev_inv localDepth) (eventInv_cons (empty_ev_inv localDepth)
        (eventInv_cons (empty_ev_inv localDepth) (empty_ev_inv localDepth)))
    · split
      · simp [EventInv]
      · exact empty_ev_inv localDepth
  constructor
  · unfold evenEvents digestEvents
    refine eventInv_append (eventInv_append (eventInv_append (eventInv_append
      (eventInv_append (eventInv_append (loopHeaderEvents_props hr).1 ?_) left.1) setter) has.1)
        (eventInv_append ?_ digest.1)) tail
    · exact eventInv_cons (empty_ev_inv localDepth) (eventInv_cons (empty_ev_inv localDepth)
        (eventInv_cons (empty_ev_inv localDepth) (empty_ev_inv localDepth)))
    · exact eventInv_cons (empty_ev_inv localDepth) (empty_ev_inv localDepth)
  · have carryLen : (carryEvents e (localSP e) lvl).length ≤ 5 := by
      unfold carryEvents
      split
      · change 4 ≤ 5; decide
      · change 5 ≤ 5; decide
    simp only [evenEvents, List.length_append, (loopHeaderEvents_props hr).2, left.2, digestEvents, digest.2]
    have setupLen : (setupEvents e (localSP e)).length = 5 := rfl
    rw [setupLen]
    simp only [List.length_cons, List.length_nil]
    omega

def perCarryBound : Nat := 34 + (18 + 6 * 64 + 2 * (Crypto.RISCV64.callCode 64).length)

def stepBound (_m : Memory) (_a : Args) : Nat := 56 + MERKLE_DEPTH * perCarryBound

theorem traceProps {e : Env} {m a lvl sz evs} (hr : RunEnv e m a)
    (trace : LoopTrace e a lvl sz evs) :
    EventInv e m a evs ∧ evs.length ≤ 28 + (MERKLE_DEPTH - lvl) * perCarryBound := by
  induction trace with
  | out _ => exact ⟨(returnEvents_props hr).1, by rw [(returnEvents_props hr).2]; omega⟩
  | @odd i size level odd =>
    refine ⟨eventInv_append (oddEvents_props hr level) (returnEvents_props hr).1, ?_⟩
    have len : (oddEvents e a i).length = 14 := rfl
    rw [List.length_append, len, (returnEvents_props hr).2]
    omega
  | @even i size hash rest level even wit sub ih =>
    have hr := evenEvents_props hr level wit
    have bound : (evenEvents e a i hash).length ≤ perCarryBound := hr.2
    have rem : MERKLE_DEPTH - i = MERKLE_DEPTH - (i + 1) + 1 := by omega
    refine ⟨eventInv_append hr.1 ih.1, ?_⟩
    rw [List.length_append, rem, Nat.add_mul, Nat.one_mul]
    omega

theorem fullTraceProps {e : Env} {m a evs} (hr : RunEnv e m a)
    (trace : LoopTrace e a 0 (expectedSize m a.tree) evs) :
    let all := prologueEvents (caller e) (e.cpu.reg 2#5) a ++ evs
    EventInv e m a all ∧ all.length ≤ stepBound m a := by
  obtain ⟨inv, len⟩ := traceProps hr trace
  obtain ⟨pro, plen⟩ := prologueEvents_props hr
  refine ⟨eventInv_append pro inv, ?_⟩
  simp only [List.length_append, plen, stepBound, Nat.sub_zero] at *
  omega

end Lantern.Proofs.RISCV64.lantern_merkle_add
