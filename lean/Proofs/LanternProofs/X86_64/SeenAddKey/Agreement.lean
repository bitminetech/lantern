import LanternProofs.X86_64.SeenAddKey.Safety

namespace Lantern.X86_64.SeenAddKey

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.SeenProbe Lantern.Contract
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


private theorem sharedDest {m₁ m₂ : Lantern.Reference.Memory} (sh : Shared m₁ m₂ a) :
    dest m₁ a = dest m₂ a := by
  have i := sh.item 0
  rw [item,item,row,row,sh.pos] at i
  have k := Nat.add_right_cancel i
  rw [dest,dest,row,row,k,sh.count]


private theorem sameLog {e₁ e₂ : Env} {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (hp : SamePublic e₁ e₂) (sh : Shared m₁ m₂ a) (n : Nat) :
    footprint e₁ m₁ a n = footprint e₂ m₂ a n := by
  have go (h : Lantern.Reference.Address) (j : Nat) :
      loopLog e₁ m₁ a h j = loopLog e₂ m₂ a h j := by
    induction j generalizing h with
    | zero => simp only [loopLog,probeLog,appendLog,locateLog,copyLog,pairLog94,pairLog100,pairLog108,pairLog116,endLog,advanceLog,exitPath,hp.1,sh.cell,sharedDest sh]
    | succ j ih =>
      rw [loopLog,loopLog,ih,sh.next]
      simp only [probeLog,advanceLog,hp.1]
  rw [footprint,footprint,go,sh.start]
  simp only [introLog,hp.1]

private theorem sameAccess {e₁ e₂ : Env} {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (hp : SamePublic e₁ e₂) (sh : Shared m₁ m₂ a) (n : Nat) :
    footprintData e₁ m₁ a n = footprintData e₂ m₂ a n := by
  have go (h : Lantern.Reference.Address) (j : Nat) :
      loopData e₁ m₁ a h j = loopData e₂ m₂ a h j := by
    induction j generalizing h with
    | zero => simp only [loopData,probeData,appendData,locateData,copyData,pairData,endData,returnData,hp.2.2.2.2.2.1,sh.cell,sharedDest sh]
    | succ j ih =>
      rw [loopData,loopData,ih,sh.next]
      simp only [probeData,sh.cell]
  rw [footprintData,footprintData,go,sh.start]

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
  obtain ⟨n,t,vv,p,lt⟩ := seek (show Entry .add m₁ a from he₁)
  have sh := shared (show Entry .add m₁ a from he₁) hm
  have p' := p.transfer sh
  rw [sh.start] at p'

  have u := execution he₁ ha₁ p
  have v := execution he₂ ha₂ p'
  have ht := sameLog hp sh n
  have hd := sameAccess hp sh n
  exact publicOf hp hx₁ hx₂ u v ht hd

def controlExecution (e : Env) (f : Cpu) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ l, Run e.fetch e.cpu l f ∧ closes 0 l = true ∧ pcs = l.map Prod.fst

abbrev ControlTrace : Prop := Lantern.Reference.SeenAddKey.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hm hx₁ hx₂
  obtain ⟨n,t,vv,p,lt⟩ := seek (show Entry .add m₁ a from he₁)
  have sh := shared (show Entry .add m₁ a from he₁) hm
  have p' := p.transfer sh
  rw [sh.start] at p'
  obtain ⟨q₁, hw₁, hcl₁, _⟩ := execution he₁ ha₁ p
  obtain ⟨q₂, hw₂, hcl₂, _⟩ := execution he₂ ha₂ p'
  obtain ⟨l₁, hr₁, hclose₁, rfl⟩ := hx₁
  obtain ⟨l₂, hr₂, hclose₂, rfl⟩ := hx₂
  obtain ⟨rfl, rfl⟩ := closes_unique hw₁ hcl₁ hr₁ hclose₁
  obtain ⟨rfl, rfl⟩ := closes_unique hw₂ hcl₂ hr₂ hclose₂
  exact congrArg (List.map Prod.fst) (sameLog hp sh n)

end Lantern.X86_64.SeenAddKey
