import LanternProofs.RISCV64.WithdrawalAppend.Replay

noncomputable section

namespace Lantern.Proofs.RISCV64.WithdrawalAppend

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.WithdrawalAppend
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 13000000

set_option linter.unusedSimpArgs false



variable {k : Source}

private theorem within1 {base n off : Nat} (fit : Fits base n)
    (limit : off+1 ≤ n) {j : Nat} (hj : j < 1) :
    Within base n (addr (base+off) + BitVec.ofNat 64 j) := by
  have h : j = 0 := by omega
  subst j
  unfold Fits at fit
  unfold Within
  rw [BitVec.add_zero,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

private theorem access (e : Env) {m : Lantern.Reference.Memory} {a : Args} (he : Entry k m a)
    (w : Bool) (q : Lantern.Reference.Address) (h : q ∈ dataBytes e w (footprint k e m a)) :
    if w then (spec k).writable m a q else (spec k).readable m a q := by
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  rw [← beq_iff_eq.mp hw]
  unfold footprint at hx
  split at hx
  ·
    change x ∈ [⟨false,addr (a.index),8⟩, ⟨false,addr (countPtr a),8⟩,
    ⟨true,addr (dst a+0),8⟩, ⟨false,addr (a.validatorIndex),8⟩,
    ⟨true,addr (dst a+8),8⟩, ⟨true,addr (dst a+32),8⟩,
    ⟨false,addr (src k a+0),1⟩, ⟨true,addr (dst a+16),1⟩,
    ⟨false,addr (src k a+1),1⟩, ⟨true,addr (dst a+17),1⟩,
    ⟨false,addr (src k a+2),1⟩, ⟨true,addr (dst a+18),1⟩,
    ⟨false,addr (src k a+3),1⟩, ⟨true,addr (dst a+19),1⟩,
    ⟨false,addr (src k a+4),1⟩, ⟨true,addr (dst a+20),1⟩,
    ⟨false,addr (src k a+5),1⟩, ⟨true,addr (dst a+21),1⟩,
    ⟨false,addr (src k a+6),1⟩, ⟨true,addr (dst a+22),1⟩,
    ⟨false,addr (src k a+7),1⟩, ⟨true,addr (dst a+23),1⟩,
    ⟨false,addr (src k a+8),1⟩, ⟨true,addr (dst a+24),1⟩,
    ⟨false,addr (src k a+9),1⟩, ⟨true,addr (dst a+25),1⟩,
    ⟨false,addr (src k a+10),1⟩, ⟨true,addr (dst a+26),1⟩,
    ⟨false,addr (src k a+11),1⟩, ⟨true,addr (dst a+27),1⟩,
    ⟨false,addr (src k a+12),1⟩, ⟨true,addr (dst a+28),1⟩,
    ⟨false,addr (src k a+13),1⟩, ⟨true,addr (dst a+29),1⟩,
    ⟨false,addr (src k a+14),1⟩, ⟨true,addr (dst a+30),1⟩,
    ⟨false,addr (src k a+15),1⟩, ⟨true,addr (dst a+31),1⟩,
    ⟨false,addr (src k a+16),1⟩, ⟨true,addr (dst a+32),1⟩,
    ⟨false,addr (src k a+17),1⟩, ⟨true,addr (dst a+33),1⟩,
    ⟨false,addr (src k a+18),1⟩, ⟨true,addr (dst a+34),1⟩,
    ⟨false,addr (src k a+19),1⟩, ⟨true,addr (dst a+35),1⟩,
    ⟨false,addr (a.amount),8⟩, ⟨true,addr (dst a+40),8⟩,
    ⟨true,addr (countPtr a),8⟩] at hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
      exact Or.inr (Or.inl (addr_within_sub he.indexFit (by decide : 0+8 ≤ 8) (List.mem_range.mp hj)))
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
      exact Or.inl (addr_within_sub he.countFit (by decide : 0+8 ≤ 8) (List.mem_range.mp hj))
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
      exact Or.inr (addr_within_sub he.outFit (by decide : 0+8 ≤ 48) (List.mem_range.mp hj))
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
      exact Or.inr (Or.inr (Or.inl (addr_within_sub he.validatorFit (by decide : 0+8 ≤ 8) (List.mem_range.mp hj))))
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
      exact Or.inr (addr_within_sub he.outFit (by decide : 8+8 ≤ 48) (List.mem_range.mp hj))
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
      exact Or.inr (addr_within_sub he.outFit (by decide : 32+8 ≤ 48) (List.mem_range.mp hj))
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
      exact Or.inr (Or.inr (Or.inr (Or.inl (within1 he.srcFit (by decide : 0+1 ≤ 20) (List.mem_range.mp hj)))))
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
      exact Or.inr (within1 he.outFit (by decide : 16+1 ≤ 48) (List.mem_range.mp hj))
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
      exact Or.inr (Or.inr (Or.inr (Or.inl (within1 he.srcFit (by decide : 1+1 ≤ 20) (List.mem_range.mp hj)))))
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
      exact Or.inr (within1 he.outFit (by decide : 17+1 ≤ 48) (List.mem_range.mp hj))
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
      exact Or.inr (Or.inr (Or.inr (Or.inl (within1 he.srcFit (by decide : 2+1 ≤ 20) (List.mem_range.mp hj)))))
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
      exact Or.inr (within1 he.outFit (by decide : 18+1 ≤ 48) (List.mem_range.mp hj))
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
      exact Or.inr (Or.inr (Or.inr (Or.inl (within1 he.srcFit (by decide : 3+1 ≤ 20) (List.mem_range.mp hj)))))
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
      exact Or.inr (within1 he.outFit (by decide : 19+1 ≤ 48) (List.mem_range.mp hj))
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
      exact Or.inr (Or.inr (Or.inr (Or.inl (within1 he.srcFit (by decide : 4+1 ≤ 20) (List.mem_range.mp hj)))))
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
      exact Or.inr (within1 he.outFit (by decide : 20+1 ≤ 48) (List.mem_range.mp hj))
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
      exact Or.inr (Or.inr (Or.inr (Or.inl (within1 he.srcFit (by decide : 5+1 ≤ 20) (List.mem_range.mp hj)))))
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
      exact Or.inr (within1 he.outFit (by decide : 21+1 ≤ 48) (List.mem_range.mp hj))
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
      exact Or.inr (Or.inr (Or.inr (Or.inl (within1 he.srcFit (by decide : 6+1 ≤ 20) (List.mem_range.mp hj)))))
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
      exact Or.inr (within1 he.outFit (by decide : 22+1 ≤ 48) (List.mem_range.mp hj))
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
      exact Or.inr (Or.inr (Or.inr (Or.inl (within1 he.srcFit (by decide : 7+1 ≤ 20) (List.mem_range.mp hj)))))
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
      exact Or.inr (within1 he.outFit (by decide : 23+1 ≤ 48) (List.mem_range.mp hj))
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
      exact Or.inr (Or.inr (Or.inr (Or.inl (within1 he.srcFit (by decide : 8+1 ≤ 20) (List.mem_range.mp hj)))))
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
      exact Or.inr (within1 he.outFit (by decide : 24+1 ≤ 48) (List.mem_range.mp hj))
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
      exact Or.inr (Or.inr (Or.inr (Or.inl (within1 he.srcFit (by decide : 9+1 ≤ 20) (List.mem_range.mp hj)))))
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
      exact Or.inr (within1 he.outFit (by decide : 25+1 ≤ 48) (List.mem_range.mp hj))
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
      exact Or.inr (Or.inr (Or.inr (Or.inl (within1 he.srcFit (by decide : 10+1 ≤ 20) (List.mem_range.mp hj)))))
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
      exact Or.inr (within1 he.outFit (by decide : 26+1 ≤ 48) (List.mem_range.mp hj))
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
      exact Or.inr (Or.inr (Or.inr (Or.inl (within1 he.srcFit (by decide : 11+1 ≤ 20) (List.mem_range.mp hj)))))
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
      exact Or.inr (within1 he.outFit (by decide : 27+1 ≤ 48) (List.mem_range.mp hj))
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
      exact Or.inr (Or.inr (Or.inr (Or.inl (within1 he.srcFit (by decide : 12+1 ≤ 20) (List.mem_range.mp hj)))))
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
      exact Or.inr (within1 he.outFit (by decide : 28+1 ≤ 48) (List.mem_range.mp hj))
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
      exact Or.inr (Or.inr (Or.inr (Or.inl (within1 he.srcFit (by decide : 13+1 ≤ 20) (List.mem_range.mp hj)))))
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
      exact Or.inr (within1 he.outFit (by decide : 29+1 ≤ 48) (List.mem_range.mp hj))
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
      exact Or.inr (Or.inr (Or.inr (Or.inl (within1 he.srcFit (by decide : 14+1 ≤ 20) (List.mem_range.mp hj)))))
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
      exact Or.inr (within1 he.outFit (by decide : 30+1 ≤ 48) (List.mem_range.mp hj))
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
      exact Or.inr (Or.inr (Or.inr (Or.inl (within1 he.srcFit (by decide : 15+1 ≤ 20) (List.mem_range.mp hj)))))
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
      exact Or.inr (within1 he.outFit (by decide : 31+1 ≤ 48) (List.mem_range.mp hj))
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
      exact Or.inr (Or.inr (Or.inr (Or.inl (within1 he.srcFit (by decide : 16+1 ≤ 20) (List.mem_range.mp hj)))))
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
      exact Or.inr (within1 he.outFit (by decide : 32+1 ≤ 48) (List.mem_range.mp hj))
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
      exact Or.inr (Or.inr (Or.inr (Or.inl (within1 he.srcFit (by decide : 17+1 ≤ 20) (List.mem_range.mp hj)))))
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
      exact Or.inr (within1 he.outFit (by decide : 33+1 ≤ 48) (List.mem_range.mp hj))
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
      exact Or.inr (Or.inr (Or.inr (Or.inl (within1 he.srcFit (by decide : 18+1 ≤ 20) (List.mem_range.mp hj)))))
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
      exact Or.inr (within1 he.outFit (by decide : 34+1 ≤ 48) (List.mem_range.mp hj))
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
      exact Or.inr (Or.inr (Or.inr (Or.inl (within1 he.srcFit (by decide : 19+1 ≤ 20) (List.mem_range.mp hj)))))
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
      exact Or.inr (within1 he.outFit (by decide : 35+1 ≤ 48) (List.mem_range.mp hj))
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
      exact Or.inr (Or.inr (Or.inr (Or.inr (addr_within_sub he.amountFit (by decide : 0+8 ≤ 8) (List.mem_range.mp hj)))))
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
      exact Or.inr (addr_within_sub he.outFit (by decide : 40+8 ≤ 48) (List.mem_range.mp hj))
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
      exact Or.inl (addr_within_sub he.countFit (by decide : 0+8 ≤ 8) (List.mem_range.mp hj))
  · change x ∈ [⟨false,addr a.index,8⟩] at hx
    obtain rfl := List.mem_singleton.mp hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
    exact Or.inr (Or.inl (addr_within_sub he.indexFit (by decide : 0+8 ≤ 8) (List.mem_range.mp hj)))

private theorem stackZero (k : Source) (e : Env) (m : Lantern.Reference.Memory) (a : Args) : stackUse e (footprint k e m a) = 0 := by
  have allSp : ∀ ev ∈ footprint k e m a, ev.sp = e.cpu.reg 2 := by
    intro ev he
    unfold footprint at he
    split at he <;> simp only [successLog, List.map_cons, List.map_nil,
        List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at he <;>
      repeat' first | rfl | rcases he with rfl | he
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
    (he : Entry k m a) (r : Replay k e m a) :
    (spec k).Guarantees .riscv64 stepBound (stack e) m a (project e r.final.cpu (footprint k e m a)) := by
  refine ⟨r.written,
    fun q hq => Or.inl (access e he true q hq),
    fun q hq => Or.inl (access e he false q hq), fun q hq _ _ => r.frame q hq,
    fun hn q _ => congrFun (Result.rollback r.written hn) q, fun _ => rfl, ?_, ?_, ?_, rfl⟩
  · intro c hc
    change c ∈ calls e (footprint k e m a) at hc
    unfold footprint at hc
    split at hc <;> exact (List.not_mem_nil hc).elim
  · change stackUse e (footprint k e m a) ≤ 0
    exact Nat.le_of_eq (stackZero k e m a)
  · change (footprint k e m a).length ≤ 58
    unfold footprint
    split
    · exact Nat.le_refl 58
    · exact (by decide : 5 ≤ 58)

private theorem expectedRun (e : Env) (m : Lantern.Reference.Memory) (a : Args) (ha : admitted k e m a)
    (r : Replay k e m a) {f : Final} {run : Lantern.Contract.Run} (hx : Exec e f run) :
    f = r.final ∧ run = project e r.final.cpu (footprint k e m a) := by
  obtain ⟨es, hw, he⟩ := hx
  rw [ha.1.execRun] at hw
  obtain ⟨hs, hc, ht⟩ := GenericSailWalk.unique hw r.walk
  have hfinal : f = r.final := by
    calc
      f = ⟨f.sail, f.cpu⟩ := by cases f; rfl
      _ = ⟨r.final.sail, r.final.cpu⟩ := by rw [hs, hc]
      _ = r.final := by cases r.final; rfl
  exact ⟨hfinal, by rw [he, hfinal, ht]⟩

theorem equal (k : Source) : (spec k).Equal .riscv64 stepBound (machine k) := by
  intro e m a he ha
  obtain ⟨r⟩ := replay k e m a ha he
  let es := footprint k e m a
  have hw : e.execRun e.sail e.cpu r.final.sail r.final.cpu es := by
    rw [ha.1.execRun]
    exact r.walk
  refine ⟨⟨r.final, project e r.final.cpu es, ⟨es, hw, rfl⟩⟩, ?_⟩
  intro f run hx
  obtain ⟨hf, hrun⟩ := expectedRun e m a ha r hx
  exact ⟨hrun.symm ▸ projectedGuarantees e m a he r, hf.symm ▸ r.returnAbi⟩

theorem publicTrace (k : Source) : (spec k).PublicTrace (machine k) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ hpub hmem ex₁ ex₂
  obtain ⟨rep₁⟩ := replay k e₁ m₁ a ha₁ he₁
  obtain ⟨rep₂⟩ := replay k e₂ m₂ a ha₂ he₂
  obtain ⟨_, hr₁⟩ := expectedRun e₁ m₁ a ha₁ rep₁ ex₁
  obtain ⟨_, hr₂⟩ := expectedRun e₂ m₂ a ha₂ rep₂ ex₂
  rw [hr₁, hr₂]
  change Env at e₁ e₂
  obtain ⟨hb, ht, _, hk, _, _, hp, _⟩ := hpub
  have hd (w : Bool) : dataBytes e₁ w (footprint k e₁ m₁ a) = dataBytes e₂ w (footprint k e₂ m₂ a) := by
    simp only [dataBytes, footprint, successLog, List.map_cons, List.map_nil, rd, wr, rb, wb, quiet, pcAt, stack, image, hb, ht, hk, hp]
  refine ⟨hd false, hd true, ?_, ?_, ?_⟩ <;>
    (by_cases ok : a.number+1 < 2^64) <;> simp only [ok,project, footprint, successLog, List.map_cons, List.map_nil, rd, wr, rb, wb, quiet, pcAt, hb, hp] <;>
    rfl

def controlExecution (e : Env) (f : Final)
    (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ trace : List (Event), e.execRun e.sail e.cpu f.sail f.cpu trace ∧ pcs = trace.map Event.pc

/-- The two genuine, return-delimited traces retire the same instruction addresses. -/
abbrev ControlTrace (k : Source) := Lantern.Reference.WithdrawalAppend.ControlTrace k (machine k) controlExecution

theorem controlTrace (k : Source) : ControlTrace k := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hpub hmem hex₁ hex₂
  obtain ⟨es₁, hw₁, rfl⟩ := hex₁
  obtain ⟨es₂, hw₂, rfl⟩ := hex₂
  obtain ⟨r₁⟩ := replay k e₁ m₁ a ha₁ he₁
  obtain ⟨r₂⟩ := replay k e₂ m₂ a ha₂ he₂
  rw [ha₁.1.execRun] at hw₁
  rw [ha₂.1.execRun] at hw₂
  have h₁ := (GenericSailWalk.unique hw₁ r₁.walk).2.2
  have h₂ := (GenericSailWalk.unique hw₂ r₂.walk).2.2
  change Env at e₁ e₂
  rw [h₁, h₂]
  obtain ⟨hb, _, _, _, _, _, hp, _⟩ := hpub
  simp only [footprint, successLog, List.map_cons, List.map_nil, rd, wr, rb, wb, quiet, pcAt, hb, hp]

private theorem rangePairwise (a n : Nat) :
    (List.range' a n).Pairwise (fun x y => (x == y) = false) := by
  induction n generalizing a with
  | zero => exact .nil
  | succ n ih =>
    refine .cons (fun y hy => ?_) (ih (a + 1))
    rw [List.mem_range'] at hy
    simp [show a ≠ y by omega]

private def codeBase : Addr := 0x8018f2b0
private def wArgs : Args := ⟨.mainnet, 0x8018f400, 0x8018f480, 0x8018f488, 0x8018f490, 0x8018f510, 72, 0, 0⟩
private def wMemory (k : Source) : Memory := fun p =>
  if 0x8018f2b0 ≤ p.toNat ∧ p.toNat < 0x8018f2b0 + 232 then linkedByte k (p.toNat - 0x8018f2b0)
  else 0
private def wAddresses : List Nat := List.range' 0x8018f2b0 (0x8018f580 - 0x8018f2b0)
private def wPerm (p : Addr) (n : Nat) : Bool :=
  decide (0x8018f2b0 ≤ p.toNat ∧ p.toNat + n ≤ 0x8018f580)
private def wCpu (k : Source) : CPU := {
  pc := codeBase
  regs := fun i => if i = 1 then 0x8018f590 else if i = 2 then 0x8018f580
    else if i = 10 then addr wArgs.list else if i = 11 then addr wArgs.index
    else if i = 12 then addr wArgs.validatorIndex else if i = 13 then addr wArgs.source
    else if i = 14 then addr wArgs.amount else 0
  mem := (wMemory k)
}
private def wRam (k : Source) := Std.ExtHashMap.ofList (wAddresses.map fun q => (q, (wMemory k) (addr q)))
private def wSail (k : Source) : SailMachine := scalarStateInit codeBase (wCpu k).regs (wRam k)
private def wEnv (k : Source) : Env := {
  sail := (wSail k)
  cpu := (wCpu k)
  base := codeBase
  textBytes := 232
  entryOffset := 0
  bound := 0
  calleeName := fun _ => ""
  view := StateAgrees wPerm (wSail k) (wCpu k)
  board := ScalarBoard (wSail k)
  placed := Placed k wPerm codeBase (wMemory k)
  imageRead := ∀ q, Within codeBase.toNat 232 q → wPerm q 1 = true
  canRead := wPerm
  canWrite := wPerm
  execRun := SailWalk wPerm
}

private theorem wImage (q : Addr) (hq : Within codeBase.toNat 232 q) : wPerm q 1 = true := by
  change 0x8018f2b0 ≤ q.toNat ∧ q.toNat < 0x8018f2b0 + 232 at hq
  exact decide_eq_true (by omega)

theorem nonVacuity (k : Source) : ∃ e m a, (spec k).entry m a ∧ (machine k).admissible e m a := by
  have hram : RAMAgrees wPerm (wMemory k) (wSail k) := by
    intro p hp
    have hrange : 0x8018f2b0 ≤ p.toNat ∧ p.toNat + 1 ≤ 0x8018f580 := decide_eq_true_eq.mp hp
    have hmemIn : p.toNat ∈ wAddresses := List.mem_range'.mpr ⟨p.toNat - 0x8018f2b0, by omega, by omega⟩
    have hkv : (p.toNat, (wMemory k) p) ∈ wAddresses.map (fun q => (q, (wMemory k) (addr q))) :=
      List.mem_map.mpr ⟨p.toNat, hmemIn, by simp [addr]⟩
    have hpair : (wAddresses.map (fun q => (q, (wMemory k) (addr q)))).Pairwise
        (fun x y => (x.1 == y.1) = false) := by
      rw [List.pairwise_map]
      exact rangePairwise _ _
    change (wRam k)[p.toNat]? = some ((wMemory k) p)
    exact Std.ExtHashMap.getElem?_ofList_of_mem (beq_self_eq_true p.toNat) hpair hkv
  have hcode : ∀ i < 232, (wMemory k) (codeBase + addr i) = linkedByte k i := by
    intro i hi
    have hpc : (codeBase + addr i).toNat = 0x8018f2b0 + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show codeBase.toNat = 0x8018f2b0 from rfl,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    simp [wMemory, hpc, show 0x8018f2b0 + i < 0x8018f2b0 + 232 by omega]
  refine ⟨(wEnv k), (wMemory k), wArgs, ?_, ?_⟩
  · change Entry k (wMemory k) wArgs
    cases k <;> constructor
    all_goals first | (unfold Fits; decide) | (unfold Apart; decide) | (decide +kernel)
  · refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, fun q hq => ?_, rfl⟩,
      { board := scalarStateInit_board _ _ _
        view := ⟨scalarStateInit_regsAgree (wCpu k) _, hram⟩
        placed := ⟨by decide, by decide, hcode, wImage⟩
        imageRead := wImage
        memory := fun _ => rfl
        pc := rfl
        argCount := by decide
        argRegs := ?_
        argFit := by decide
        spAligned := by cases k <;> decide
        stackBound := rfl
        stackRAM := by cases k <;> decide
        raEven := by cases k <;> decide
        stackApart := ?_
        dataApart := ?_
        stackPerm := ?_
        readPerm := ?_
        writePerm := ?_ }, by decide, by decide, by decide, by decide, by decide⟩
    · have h : 0x8018f2b0 ≤ q.toNat ∧ q.toNat + 1 ≤ 0x8018f580 := decide_eq_true_eq.mp hq
      exact ⟨by omega, by omega⟩
    · intro i hi
      match i with
      | 0 | 1 | 2 | 3 | 4 => rfl
      | _ + 5 => change _ < 5 at hi; omega
    · intro q hq
      change 0x8018f580 - 0 ≤ q.toNat ∧ q.toNat < 0x8018f580 at hq
      omega
    · intro q hq h
      change (0x8018f410 ≤ q.toNat ∧ q.toNat < 0x8018f418) ∨ (0x8018f418 ≤ q.toNat ∧ q.toNat < 0x8018f448) at hq
      change 0x8018f2b0 ≤ q.toNat ∧ q.toNat < 0x8018f2b0 + 232 at h
      omega
    · intro q hq
      change 0x8018f580 - 0 ≤ q.toNat ∧ q.toNat < 0x8018f580 at hq
      omega
    · intro q hq
      change Readable k wArgs q at hq
      have sk : k.skip+20 ≤ 128 := by cases k <;> decide
      unfold Readable Within src countPtr at hq
      simp only [wArgs] at hq
      exact decide_eq_true (by omega)
    · intro q hq
      change (0x8018f410 ≤ q.toNat ∧ q.toNat < 0x8018f418) ∨ (0x8018f418 ≤ q.toNat ∧ q.toNat < 0x8018f448) at hq
      have h : wPerm q 1 = true := decide_eq_true (by omega)
      exact ⟨h, h⟩

end Lantern.Proofs.RISCV64.WithdrawalAppend

namespace Lantern.RISCV64.WithdrawalAppend

abbrev machine := Lantern.Proofs.RISCV64.WithdrawalAppend.machine
abbrev stepBound := Lantern.Proofs.RISCV64.WithdrawalAppend.stepBound
abbrev controlExecution := Lantern.Proofs.RISCV64.WithdrawalAppend.controlExecution
export Lantern.Proofs.RISCV64.WithdrawalAppend (equal controlTrace publicTrace nonVacuity)

end Lantern.RISCV64.WithdrawalAppend
