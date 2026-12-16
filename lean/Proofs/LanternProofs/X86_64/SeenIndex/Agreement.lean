import LanternProofs.X86_64.SeenIndex.Safety

namespace Lantern.X86_64.SeenIndex

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.SeenIndex Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {e : Env} {s t : Cpu} {m : Memory} {a : Args} {j i k n : Nat} {h : Lantern.Reference.Address}
private theorem sameData {e₁ e₂ : Env} {l₁ l₂ : List (Cpu × Instr)}
    (hpub : SamePublic e₁ e₂) (hacc : accessList l₁ = accessList l₂) (w : Bool) :
    dataBytes e₁ w l₁ = dataBytes e₂ w l₂ := by
  obtain ⟨base, text, _, bound, _, sp, _⟩ := hpub
  unfold dataBytes
  rw [hacc]
  simp only [stack, stackLow, Lantern.Proofs.X86_64.Contract.code, base, text, bound, sp]
  rfl



private theorem sameLog {e₁ e₂ : Env} {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (hp : SamePublic e₁ e₂) (sh : layout m₁ a = layout m₂ a) (xs : List (Nat × Lantern.Reference.Address)) :
    footprint e₁ a (layout m₁ a) xs = footprint e₂ a (layout m₂ a) xs := by
  rw [sh]
  let l := layout m₂ a
  have wipe (n : Nat) : clearLog e₁ n = clearLog e₂ n := by
    induction n with
    | zero => simp only [clearLog,hp.1]
    | succ n ih => simp only [clearLog,ih,wipeLog,hp.1]
  have scan (h : Lantern.Reference.Address) (n : Nat) :
      scanLog e₁ l h n = scanLog e₂ l h n := by
    induction n generalizing h with
    | zero => simp only [scanLog,probeLog,hp.1]
    | succ n ih => simp only [scanLog,ih,probeLog,advanceLog,hp.1]
  have fill (i) (ys : List (Nat × Lantern.Reference.Address)) : fillLog e₁ l i ys = fillLog e₂ l i ys := by
    induction ys generalizing i with
    | nil => simp only [fillLog,testLog,hp.1]
    | cons y ys ih =>
      obtain ⟨n,h⟩ := y
      simp only [fillLog,testLog,digestLog,putLog,scan,ih,hp.1]
  unfold footprint
  rw [wipe,fill]
  simp only [l,introLog,keysLog,exitPath,hp.1]


private theorem sameAccess {e₁ e₂ : Env} {m₁ m₂ : Memory} {a : Args}
    (hp : SamePublic e₁ e₂) (sh : layout m₁ a = layout m₂ a) (xs : List (Nat × Lantern.Reference.Address)) :
    footprintData e₁ a (layout m₁ a) xs = footprintData e₂ a (layout m₂ a) xs := by
  simp only [footprintData,sh,returnData,hp.2.2.2.2.2.1]

private theorem publicOf {e₁ e₂ : Env} {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    {f₁ f₂ : Cpu} {r₁ r₂ : Lantern.Contract.Run} {t₁ t₂ : Log} {x₁ x₂ : List DataAccess} (hp : SamePublic e₁ e₂)
    (hx₁ : machine.exec e₁ f₁ r₁) (hx₂ : machine.exec e₂ f₂ r₂)
    (u : Runs e₁ m₁ a e₁.cpu t₁ x₁) (v : Runs e₂ m₂ a e₂.cpu t₂ x₂)
    (ht : t₁ = t₂) (hd : x₁ = x₂) :
    r₁.reads = r₂.reads ∧ r₁.writes = r₂.writes ∧ r₁.calls = r₂.calls ∧
    r₁.effects = r₂.effects ∧ r₁.steps = r₂.steps := by
  obtain ⟨_,hw₁,hcl₁,_,_,hacc₁,hc₁,_⟩ := u
  obtain ⟨_,hw₂,hcl₂,_,_,hacc₂,hc₂,_⟩ := v
  obtain ⟨l₁, hr₁, hclose₁, hp₁⟩ := hx₁
  obtain ⟨l₂, hr₂, hclose₂, hp₂⟩ := hx₂
  obtain ⟨rfl, rfl⟩ := closes_unique hw₁ hcl₁ hr₁ hclose₁
  obtain ⟨rfl, rfl⟩ := closes_unique hw₂ hcl₂ hr₂ hclose₂
  have heq := hacc₁.trans (hd.trans hacc₂.symm)
  rw [hp₁, hp₂]
  exact ⟨sameData hp heq false, sameData hp heq true, hc₁.trans hc₂.symm, rfl,
    congrArg List.length ht⟩

theorem publicTrace : contract.PublicTrace (machine) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ hp hm hx₁ hx₂
  have sh := shared (show Entry m₁ a from he₁) hm
  obtain ⟨xs,out,p⟩ := plan (show Entry m₁ a from he₁).valid
  have p' : Fill (layout m₂ a) 0 empty xs out := by rw [← sh];exact p

  have u := execution he₁ ha₁ p
  have v := execution he₂ ha₂ p'
  have ht := sameLog hp sh xs
  have hd := sameAccess hp sh xs
  exact publicOf hp hx₁ hx₂ u v ht hd

def controlExecution (e : Env) (f : Cpu) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ l, Run e.fetch e.cpu l f ∧ closes 0 l = true ∧ pcs = l.map Prod.fst

abbrev ControlTrace : Prop := Lantern.Reference.SeenIndex.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hm hx₁ hx₂
  have sh := shared (show Entry m₁ a from he₁) hm
  obtain ⟨xs,out,p⟩ := plan (show Entry m₁ a from he₁).valid
  have p' : Fill (layout m₂ a) 0 empty xs out := by rw [← sh];exact p
  obtain ⟨q₁, hw₁, hcl₁, _⟩ := execution he₁ ha₁ p
  obtain ⟨q₂, hw₂, hcl₂, _⟩ := execution he₂ ha₂ p'
  obtain ⟨l₁, hr₁, hclose₁, rfl⟩ := hx₁
  obtain ⟨l₂, hr₂, hclose₂, rfl⟩ := hx₂
  obtain ⟨rfl, rfl⟩ := closes_unique hw₁ hcl₁ hr₁ hclose₁
  obtain ⟨rfl, rfl⟩ := closes_unique hw₂ hcl₂ hr₂ hclose₂
  exact congrArg (List.map Prod.fst) (sameLog hp sh xs)

end Lantern.X86_64.SeenIndex
