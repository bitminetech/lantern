import LanternProofs.X86_64.lantern_merkle_add.Epilogue

/-! Memory and stack projection lemmas for the baseline wrapper trace. -/
namespace Lantern.Proofs.X86_64.lantern_merkle_add

open X86
open Lantern.Models.X86_64
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.CryptoCall
open Lantern.Reference

private theorem fnDataBytes_eq_dataBytes_of_no_vec (e : Env) (b : Bool) (obs : List (Cpu × Instr))
    (hnovec : ∀ x ∈ obs, (match x.2.op with | .vload .. | .vstore .. => true | _ => false) = false) :
    fnDataBytes e b obs = dataBytes e b obs := by
  unfold fnDataBytes dataBytes fnAccessList accessList
  have hmap : obs.flatMap (fun x => fnAccessOf x.2 x.1) = obs.flatMap (fun x => accessOf x.2 x.1) := by
    induction obs with
    | nil => rfl
    | cons hd tl ih =>
      simp only [List.flatMap_cons]
      have hhd : fnAccessOf hd.2 hd.1 = accessOf hd.2 hd.1 := by
        have hnv := hnovec hd (by simp)
        unfold fnAccessOf accessOf fnDataAccesses
        cases hop : hd.2.op
        case vload => simp [hop] at hnv
        case vstore => simp [hop] at hnv
        all_goals simp
      rw [hhd, ih (fun x hx => hnovec x (by simp [hx]))]
  rw [hmap]

private theorem shortFetchNoVec (e : Env) {s : Cpu} {i : Instr}
    (h : shortFetch e s = some i) :
    (match i.op with | .vload .. | .vstore .. => true | _ => false) = false := by
  unfold shortFetch fetchWithSha at h
  cases h1 : fetchAt (lantern_sha256_short.linkedBytes (cryptoDisp e))
    (lantern_sha256_short.instrAt (cryptoDisp e)) e.base s with
  | some j =>
    rw [h1] at h
    injection h with hij; subst hij
    unfold fetchAt at h1; dsimp only at h1
    cases h2 : lantern_sha256_short.instrAt (cryptoDisp e) (s.rip - e.base).toNat with
    | none => rw [h2] at h1; simp at h1
    | some k =>
      have hjk : k = j := by
        rw [h2] at h1
        dsimp only at h1
        split_ifs at h1
        injection h1
      subst hjk
      unfold Lantern.Proofs.X86_64.lantern_sha256_short.instrAt at h2
      split at h2 <;> first | exact (by cases h2; rfl) | cases h2
  | none =>
    rw [h1] at h; dsimp only [Option.or] at h
    have hleaf : Crypto.X86_64.ScalarLeaf i := Crypto.X86_64.fetched_scalar h
    rcases i with ⟨op, len⟩
    obtain ⟨form, hform⟩ := hleaf
    change op = form.op at hform
    subst op
    cases form <;> rfl

private theorem observeShortScalar (e : Env)
    {s f : Cpu} {tr : List (Val × Instr)}
    (hrun : Run (shortFetch e) s tr f) :
    ∀ x ∈ observe s (tr.map Prod.snd),
      (match x.2.op with | .vload .. | .vstore .. => true | _ => false) = false := by
  induction hrun with
  | nil _ => simp [observe]
  | @step s0 i rest out live fetched hrest ih =>
    intro x hx
    simp only [List.map_cons, observe, List.mem_cons] at hx
    rcases hx with rfl | htl
    · exact shortFetchNoVec e fetched
    · exact ih x htl


theorem shortOuterData (e : Env) {s f : Cpu} {tr : List (Val × Instr)}
    (ran : Run (shortFetch e) s tr f) (b : Bool)
    (insideStack : ∀ p, stack (shortEnv e s) p → stack e p)
    (insideData : ∀ p ∈ dataBytes (shortEnv e s) b (observe s (tr.map Prod.snd)), stack e p) :
    fnDataBytes e b (observe s (tr.map Prod.snd)) = [] := by
  rw [fnDataBytes_eq_dataBytes_of_no_vec e b _ (observeShortScalar e ran)]
  unfold dataBytes
  rw [List.filter_eq_nil_iff]
  intro p hp
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
  intro ⟨notStack, notCode⟩
  have notNestedStack : ¬stack (shortEnv e s) p :=
    fun inside => notStack (insideStack p inside)
  have notNestedCode : ¬code (shortEnv e s) p := notCode
  apply notStack
  apply insideData
  unfold dataBytes
  exact List.mem_filter.mpr ⟨hp, by simp [notNestedStack, notNestedCode]⟩

/-- An individual observed stack displacement is bounded by the computed peak. -/
theorem obsStackLePeak (e : Env) (obs : List (Cpu × Instr)) (x : Cpu × Instr) (hx : x ∈ obs) :
    (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ stackUse e obs := by
  unfold stackUse
  have step (l : List (Cpu × Instr)) (start : Nat) (h : x ∈ l) :
      (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤
        l.foldl (fun acc y => max acc (e.cpu.regs.get .rsp + 8 - y.1.regs.get .rsp).toNat) start := by
    have accLe (l : List (Cpu × Instr)) (start : Nat) :
        start ≤ l.foldl (fun acc y => max acc (e.cpu.regs.get .rsp + 8 - y.1.regs.get .rsp).toNat) start := by
      induction l generalizing start with
      | nil => exact Nat.le_refl _
      | cons _ tl ih => exact (Nat.le_max_left _ _).trans (ih _)
    induction l generalizing start with
    | nil => cases h
    | cons y rest ih =>
      rw [List.mem_cons] at h
      rcases h with rfl | h
      · exact (Nat.le_max_right _ _).trans (accLe rest _)
      · exact ih _ h
  exact step obs 0 hx

structure TraceSafe (e : Env) (m : Lantern.Reference.Memory) (a : MerkleAdd.Args)
    (obs : List (Cpu × Instr)) : Prop where
  reads : ∀ p ∈ fnDataBytes e false obs, MerkleAdd.spec.readable m a p
  writes : ∀ p ∈ fnDataBytes e true obs, MerkleAdd.spec.writable m a p
  calls : ∀ c ∈ Contract.calls e obs, c ∈ MerkleAdd.spec.callees
  stack : ∀ x ∈ obs, (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 864

theorem TraceSafe.append {e : Env} {m : Lantern.Reference.Memory} {a : MerkleAdd.Args}
    {x y : List (Cpu × Instr)} (hx : TraceSafe e m a x) (hy : TraceSafe e m a y) :
    TraceSafe e m a (x ++ y) := by
  constructor
  · intro p h
    rw [fnDataBytes_append, List.mem_append] at h
    exact h.elim (hx.reads p) (hy.reads p)
  · intro p h
    rw [fnDataBytes_append, List.mem_append] at h
    exact h.elim (hx.writes p) (hy.writes p)
  · intro c h
    rw [calls_append, List.mem_append] at h
    exact h.elim (hx.calls c) (hy.calls c)
  · intro r h
    rw [List.mem_append] at h
    exact h.elim (hx.stack r) (hy.stack r)

theorem TraceSafe.runAppend {e : Env} {m : Lantern.Reference.Memory} {a : MerkleAdd.Args}
    {s mid : Cpu} {left right : List (Val × Instr)} (run : Run e.fetch s left mid)
    (hx : TraceSafe e m a (observe s (left.map Prod.snd)))
    (hy : TraceSafe e m a (observe mid (right.map Prod.snd))) :
    TraceSafe e m a (observe s ((left ++ right).map Prod.snd)) := by
  rw [List.map_append, observe_append, run_foldl_eq run]
  exact hx.append hy

theorem localStackDepth (a b : Val) (fit : a.toNat + 8 ≤ 2 ^ 64)
    (lo : a.toNat - 200 ≤ b.toNat) (hi : b.toNat ≤ a.toNat) :
    (a + 8 - b).toNat ≤ 864 := by
  have small : a.toNat + 8 - b.toNat ≤ 208 := by omega
  have eq : a + 8 - b = BitVec.ofNat 64 (a.toNat + 8 - b.toNat) := by
    have split : a.toNat + 8 - b.toNat + b.toNat = a.toNat + 8 := by omega
    calc
      a + 8 - b = BitVec.ofNat 64 (a.toNat + 8) - BitVec.ofNat 64 b.toNat := by
        simp [BitVec.ofNat_add]
      _ = _ := by rw [← split, BitVec.ofNat_add]; bv_omega
  rw [eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

theorem TraceSafe.ofNoData (e : Env) (m : Lantern.Reference.Memory) (a : MerkleAdd.Args)
    (obs : List (Cpu × Instr))
    (read : fnDataBytes e false obs = []) (write : fnDataBytes e true obs = [])
    (calls : Contract.calls e obs = [])
    (stack : ∀ x ∈ obs, (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 864) :
    TraceSafe e m a obs := by
  refine ⟨?_, ?_, ?_, stack⟩
  · rw [read]; simp
  · rw [write]; simp
  · rw [calls]; simp

theorem noCallsObserved (e : Env) (s : Cpu) (tr : List (Val × Instr))
    (plain : ∀ p ∈ tr, isCall p.2 = false ∧ isReturn p.2 = false) :
    Contract.calls e (observe s (tr.map Prod.snd)) = [] := by
  apply calls_eq_nil_of_no_call
  intro x hx
  have i := observe_mem_snd hx
  rw [List.mem_map] at i
  obtain ⟨ev, inTrace, same⟩ := i
  rw [← same]
  exact (plain ev inTrace).1

def visible (e : Env) (p : Val) : Bool := !decide (stack e p) && !decide (code e p)

structure PublicView where
  reads : List Val
  writes : List Val
  calls : List String
  steps : Nat

def PublicView.append (x y : PublicView) : PublicView :=
  ⟨x.reads ++ y.reads, x.writes ++ y.writes, x.calls ++ y.calls, x.steps + y.steps⟩

def publicView (e : Env) (s : Cpu) (tr : List (Val × Instr)) : PublicView :=
  let obs := observe s (tr.map Prod.snd)
  ⟨fnDataBytes e false obs, fnDataBytes e true obs, calls e obs, tr.length⟩

theorem publicView_append {e : Env} {s mid : Cpu} {left right : List (Val × Instr)}
    (ran : Run e.fetch s left mid) :
    publicView e s (left ++ right) =
      (publicView e s left).append (publicView e mid right) := by
  simp only [publicView, PublicView.append]
  rw [List.map_append, observe_append, run_foldl_eq ran, fnDataBytes_append, fnDataBytes_append,
    calls_append, List.length_append]

end Lantern.Proofs.X86_64.lantern_merkle_add
