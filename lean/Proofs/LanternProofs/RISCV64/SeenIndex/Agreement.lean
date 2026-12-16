import LanternProofs.RISCV64.SeenIndex.Safety

noncomputable section
namespace Lantern.Proofs.RISCV64.SeenIndex

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.SeenIndex
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br mulOp mulhuOp)
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {canRead : Addr → Nat → Bool} {p : Preset}

open lantern_store_size (retireReturn evenMask retireSll retireSrl retireAddi)
open lantern_initialize_beacon_state_from_eth1_size (mulLowExact)
variable {e : Env} {u v : SailMachine} {s t : CPU} {i j k n : Nat}
  {m : Lantern.Reference.Memory} {a : Args} {h : Addr}

set_option maxHeartbeats 1600000
private theorem access {e : Env} {m : Lantern.Reference.Memory} {a : Args} (_he : Entry m a)
    {l : List Event} (hs : Safe e a l (stepBound m a))
    (w : Bool) (q : Lantern.Reference.Address) (h : q ∈ dataBytes e w l) :
    if w then contract.writable m a q else contract.readable m a q := by
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  rw [← beq_iff_eq.mp hw]
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq

  exact hs.accesses _ hx j (List.mem_range.mp hj)

variable {xs : List (Nat × Addr)} {U : Index}

structure Replay (e : Env) (m : Lantern.Reference.Memory) (a : Args) (xs : List (Nat × Addr)) where
  final : Final
  walk : SailWalk e.canRead e.sail e.cpu final.sail final.cpu (footprint e a (layout m a) xs)
  returnAbi : Returned e final ∧ SystemRegistersAgree e.sail final.sail
  written : contract.result m a (final.cpu.reg 10).toNat final.cpu.mem
  frame : ∀ q, ¬contract.writable m a q → final.cpu.mem q = m q


private theorem replay (he : Entry m a) (ha : admitted e m a)
    (p : Fill (layout m a) 0 empty xs U) : Nonempty (Replay e m a xs) := by
  obtain ⟨f,w,ret,sys,ok,frame⟩ := execution he ha p
  exact ⟨⟨f,w,⟨ret,sys⟩,ok,frame⟩⟩

private theorem stackZero (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a)
    (p : Fill (layout m a) 0 empty xs U) : stackUse e (footprint e a (layout m a) xs) = 0 := by
  have allSp := (safety e he p).sp
  have fold (l : List Event) (h : ∀ ev ∈ l, ev.sp = e.cpu.reg 2) :
      (l.map fun ev => (e.cpu.reg 2 - ev.sp).toNat).foldl max 0 = 0 := by
    induction l with
    | nil => rfl
    | cons ev rest ih =>
      simp only [List.map_cons, List.foldl_cons, h ev (List.mem_cons_self ..), BitVec.sub_self]
      change (rest.map _).foldl max 0 = _
      exact ih (fun ev hm => h ev (List.mem_cons_of_mem _ hm))
  exact fold _ allSp

attribute [local irreducible] footprint in

private theorem projectedGuarantees (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a)
    (p : Fill (layout m a) 0 empty xs U) (r : Replay e m a xs) :
    contract.Guarantees .riscv64 stepBound (stack e) m a (project e r.final.cpu (footprint e a (layout m a) xs)) := by
  refine ⟨r.written,
    fun q hq => Or.inl (access he (safety e he p) true q hq),
    fun q hq => Or.inl (access he (safety e he p) false q hq), fun q hq _ _ => r.frame q hq,
    fun bad _ _ => (bad r.written.1).elim, fun _ => rfl, ?_, Nat.le_of_eq (stackZero e m a he p), (safety e he p).steps, rfl⟩
  intro c hc
  change c ∈ calls e (footprint e a (layout m a) xs) at hc
  rw [(safety e he p).silent] at hc
  exact (List.not_mem_nil hc).elim

private theorem expectedRun (e : Env) (m : Lantern.Reference.Memory) (a : Args) (ha : admitted e m a)
    (r : Replay e m a xs) {f : Final} {run : Lantern.Contract.Run} (hx : Exec e f run) :
    f = r.final ∧ run = project e r.final.cpu (footprint e a (layout m a) xs) := by
  obtain ⟨es, hw, he⟩ := hx
  rw [ha.1.execRun] at hw
  obtain ⟨hs, hc, ht⟩ := GenericSailWalk.unique hw r.walk
  have hfinal : f = r.final := by
    calc
      f = ⟨f.sail, f.cpu⟩ := by cases f; rfl
      _ = ⟨r.final.sail, r.final.cpu⟩ := by rw [hs, hc]
      _ = r.final := by cases r.final; rfl
  exact ⟨hfinal, by rw [he, hfinal, ht]⟩

theorem equal : contract.Equal .riscv64 stepBound (machine) := by
  intro e m a he ha
  obtain ⟨xs,_,p⟩ := plan (show Entry m a from he).valid
  obtain ⟨r⟩ := replay he ha p
  let es := footprint e a (layout m a) xs
  have hw : e.execRun e.sail e.cpu r.final.sail r.final.cpu es := by
    rw [ha.1.execRun]
    exact r.walk
  refine ⟨⟨r.final, project e r.final.cpu es, ⟨es, hw, rfl⟩⟩, ?_⟩
  intro f run hx
  obtain ⟨hf, hrun⟩ := expectedRun e m a ha r hx
  exact ⟨hrun.symm ▸ projectedGuarantees e m a he p r, hf.symm ▸ r.returnAbi⟩



private theorem sameLog {e₁ e₂ : Env} {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (hp : SamePublic e₁ e₂) (sh : layout m₁ a = layout m₂ a) (xs : List (Nat × Addr)) :
    footprint e₁ a (layout m₁ a) xs = footprint e₂ a (layout m₂ a) xs := by
  rw [sh]
  let l := layout m₂ a
  have wipe (i n : Nat) : clearLog e₁ l i n = clearLog e₂ l i n := by
    induction n generalizing i with
    | zero => simp only [clearLog,quiet,readLog,indexLog,shortLog,pcAt,hp.1,hp.2.2.2.2.2.2.1]
    | succ n ih => simp only [clearLog,ih,wipeLog,quiet,readLog,indexLog,shortLog,pcAt,hp.1,hp.2.2.2.2.2.2.1]
  have scan (h : Addr) (n : Nat) :
      scanLog e₁ l h n = scanLog e₂ l h n := by
    induction n generalizing h with
    | zero => simp only [scanLog,probeLog,quiet,readLog,indexLog,shortLog,pcAt,hp.1,hp.2.2.2.2.2.2.1]
    | succ n ih => simp only [scanLog,ih,probeLog,advanceLog,quiet,readLog,indexLog,shortLog,pcAt,hp.1,hp.2.2.2.2.2.2.1]
  have fill (i) (ys : List (Nat × Addr)) : fillLog e₁ l i ys = fillLog e₂ l i ys := by
    induction ys generalizing i with
    | nil => simp only [fillLog,testLog,quiet,readLog,indexLog,shortLog,pcAt,hp.1,hp.2.2.2.2.2.2.1]
    | cons y ys ih =>
      obtain ⟨n,h⟩ := y
      simp only [fillLog,testLog,digestLog,putLog,scan,ih,quiet,readLog,indexLog,shortLog,pcAt,hp.1,hp.2.2.2.2.2.2.1]
  unfold footprint
  rw [wipe,fill]
  simp only [l,introLog,keysLog,quiet,readLog,indexLog,shortLog,pcAt,hp.1,hp.2.2.2.2.2.2.1]

private theorem publicOf {e₁ e₂ : Env} {s₁ s₂ : CPU} {l₁ l₂ : List Event}
    {r₁ r₂ : Lantern.Contract.Run} (hp : SamePublic e₁ e₂)
    (h₁ : r₁ = project e₁ s₁ l₁) (h₂ : r₂ = project e₂ s₂ l₂)
    (same : l₁ = l₂) (hs : calls e₁ l₁ = []) (ht : calls e₂ l₂ = []) :
    r₁.reads = r₂.reads ∧ r₁.writes = r₂.writes ∧ r₁.calls = r₂.calls ∧
    r₁.effects = r₂.effects ∧ r₁.steps = r₂.steps := by
  rw [h₁,h₂]
  have hd (w : Bool) : dataBytes e₁ w l₁ = dataBytes e₂ w l₂ := by
    simp only [dataBytes,same,stack,image,hp.1,hp.2.1,hp.2.2.2.1,hp.2.2.2.2.2.2.1]
  exact ⟨hd false,hd true,hs.trans ht.symm,rfl,congrArg List.length same⟩

theorem publicTrace : contract.PublicTrace (machine) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  have sh := shared (show Entry m₁ a from he₁) hm
  obtain ⟨xs,out,p⟩ := plan (show Entry m₁ a from he₁).valid
  have p' : Fill (layout m₂ a) 0 empty xs out := by rw [← sh];exact p
  obtain ⟨rep₁⟩ := replay he₁ ha₁ p
  obtain ⟨rep₂⟩ := replay he₂ ha₂ p'
  obtain ⟨_, hr₁⟩ := expectedRun e₁ m₁ a ha₁ rep₁ ex₁
  obtain ⟨_, hr₂⟩ := expectedRun e₂ m₂ a ha₂ rep₂ ex₂
  exact publicOf hp hr₁ hr₂ (sameLog hp sh xs) (safety e₁ he₁ p).silent
    (safety e₂ he₂ p').silent

def controlExecution (e : Env) (f : Final)
    (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ trace : List (Event), e.execRun e.sail e.cpu f.sail f.cpu trace ∧ pcs = trace.map Event.pc

/-- The two genuine, return-delimited traces retire the same instruction addresses. -/
abbrev ControlTrace := Lantern.Reference.SeenIndex.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hm hex₁ hex₂
  have sh := shared (show Entry m₁ a from he₁) hm
  obtain ⟨xs,out,p⟩ := plan (show Entry m₁ a from he₁).valid
  have p' : Fill (layout m₂ a) 0 empty xs out := by rw [← sh];exact p
  obtain ⟨es₁, hw₁, rfl⟩ := hex₁
  obtain ⟨es₂, hw₂, rfl⟩ := hex₂
  obtain ⟨r₁⟩ := replay he₁ ha₁ p
  obtain ⟨r₂⟩ := replay he₂ ha₂ p'
  rw [ha₁.1.execRun] at hw₁
  rw [ha₂.1.execRun] at hw₂
  have h₁ := (GenericSailWalk.unique hw₁ r₁.walk).2.2
  have h₂ := (GenericSailWalk.unique hw₂ r₂.walk).2.2
  change Env at e₁ e₂
  rw [h₁, h₂]
  exact congrArg (List.map Event.pc) (sameLog hp sh xs)

end Lantern.Proofs.RISCV64.SeenIndex
