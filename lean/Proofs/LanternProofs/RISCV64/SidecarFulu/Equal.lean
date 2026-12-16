import LanternProofs.RISCV64.SidecarFulu.Scope
noncomputable section
set_option maxRecDepth 262144

namespace Lantern.Proofs.RISCV64.SidecarFulu

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

open Lantern.Reference.VerifyDataColumnSidecar
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

open _root_.Lantern.RISCV64.lantern_get_total_active_balance (isRet isCall mkEvent)
set_option maxRecDepth 120000

open Lantern.RISCV64.lantern_get_builder_bid_limit (adjustFrame retireAdjustFrame retireSaveSlot
  retireLoadSlot retireFrameReturn)
open Lantern.Reference (Address)

variable {g : Bool} {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : Site}
    {u v w : SailMachine} {s t f : CPU} {i n : Nat}
private theorem maxLe {α : Type} (f : α → Nat) (xs : List α) (n k : Nat)
    (hk : k ≤ n) (h : ∀ x ∈ xs, f x ≤ n) : (xs.map f).foldl max k ≤ n := by
  induction xs generalizing k with
  | nil => exact hk
  | cons x xs ih =>
    simp only [List.map_cons, List.foldl_cons]
    exact ih (max k (f x)) (Nat.max_le.mpr ⟨hk, h x (List.mem_cons_self ..)⟩) (fun y hy => h y (List.mem_cons_of_mem _ hy))


theorem guarantees (h : Layout g e a l) (v : Valid e m a) (he : Entry m a) (hf : a.era = .fulu)
    {ev} {f : Final} (x : Exit e m a e.sail e.cpu f (if outcome m a = .valid then 1 else 0) ev)
    (hk : Allowed e m a l ev) (len : ev.length ≤ 254) :
    contract.Guarantees .riscv64 stepBound (stack e) m a (project e f.cpu ev) := by
  have hdata (w : Bool) (p : Address) (hp : p ∈ dataBytes e w ev) :
      if w then Within a.out 8 p else readable m a p := by
    unfold dataBytes at hp
    obtain ⟨hin, hskip⟩ := List.mem_filter.mp hp
    obtain ⟨d, hds, hdp⟩ := List.mem_flatMap.mp hin
    obtain ⟨hd, hdw⟩ := List.mem_filter.mp hds
    have hn : ¬Within (buf e) 128 p := by
      intro h
      have hs := (frameStack v p).mp h
      simp [hs] at hskip
    have dw : d.write = w := beq_iff_eq.mp hdw

    obtain ⟨y,hy,hdy⟩ := List.mem_flatMap.mp hd
    simpa only [dw] using ((hk y hy).2.2 d hdy p hdp).resolve_left hn
  have val := x.val
  rw [← result_fulu he hf] at val
  refine ⟨⟨x.ok,val⟩,fun p hp => .inl (hdata true p hp),fun p hp => .inl (hdata false p hp),
    fun q nq _ ns => x.frame q (fun z => ns ((frameStack v q).mp z)) nq,fun _ _ h => h.elim,
    fun _ => rfl,?_,?_,len,rfl⟩
  · intro c hc
    change c ∈ calls e ev at hc
    obtain ⟨y,hy,hc⟩ := List.mem_filterMap.mp hc
    rcases (hk y hy).2.1 with hn|ht
    · simp [hn] at hc
    · rw [ht,Option.map_some,h.name] at hc
      exact List.mem_singleton.mpr (Option.some.inj hc.symm)
  · change stackUse e ev ≤ 128
    apply maxLe (fun y => (e.cpu.reg 2#5-y.sp).toNat) ev 128 0 (by decide)
    intro y hy
    have sp := (frameEntry h v).sp
    rcases (hk y hy).1 with h₀ | h₁
    · rw [sp,h₀,← frameAddr,BitVec.add_comm,BitVec.add_sub_cancel]
      decide
    · rw [sp,h₁,BitVec.sub_self]
      decide

theorem equal : contract.Equal .riscv64 stepBound machine := by
  intro z m a he ha
  change Instance at z
  obtain ⟨g,h,v⟩ : ∃ g, Layout g z.toEnv a z.link ∧ Valid z.toEnv m a := ha
  obtain ⟨hf,entry⟩ := he
  obtain ⟨xs,obs,f,hx⟩ := execution h v entry hf
  have ok := safeTrace h v entry hf (outcome m a) obs
  have len := lengthBound obs
  generalize trace z.toEnv a z.link xs (outcome m a) = ev at hx ok len
  refine ⟨⟨f,project z.toEnv f.cpu ev,ev,?_,rfl⟩,?_⟩
  · rw [h.run];exact hx.walk
  · intro t run hy
    change Final at t
    change Exec z.toEnv t run at hy
    obtain ⟨ys,wy,rfl⟩ := hy
    rw [h.run] at wy
    obtain ⟨hs,hc,rfl⟩ := unique wy hx.walk
    have eq : t = f := by cases t;cases f;simp_all only [Final.mk.injEq,and_self]
    subst t
    exact ⟨guarantees h v entry hf hx ok len,hx.ret,hx.sys⟩

end Lantern.Proofs.RISCV64.SidecarFulu
