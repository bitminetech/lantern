import LanternProofs.X86_64.SeenAddBits.Safety

namespace Lantern.X86_64.SeenAddBits

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.SeenAddBits Lantern.Contract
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

private theorem dataAllowed {e : Env} {m : Memory} {a : Args} {obs : List (Cpu × Instr)}
    (him : Image e a.preset) (he : Entry m a)  (hacc : accessList obs = footprintData e m a)
    (write : Bool) (q : Val) (hq : q ∈ dataBytes e write obs) :
    if write then contract.writable m a q else contract.readable m a q := by
  unfold dataBytes at hq
  rw [hacc] at hq
  have outside := (List.mem_filter.mp hq).2
  obtain ⟨x, hx, hp⟩ := List.mem_flatMap.mp (List.mem_filter.mp hq).1
  have hwrite := beq_iff_eq.mp (List.mem_filter.mp hx).2
  have hraw := (List.mem_filter.mp hx).1
  clear hx hq

  rw [← hwrite]
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
  have j8 := List.mem_range.mp hj
  rcases (safety e he).accesses x hraw with rfl|ok
  · have hstack := codeRetAddr e him j j8
    simp [hstack] at outside
  · exact ok j j8

private theorem stackExact {e : Env} {obs : List (Cpu × Instr)}
    (hsp : ∀ x ∈ obs, x.1.regs.get .rsp = e.cpu.regs.get .rsp) (hn : obs ≠ []) :
    stackUse e obs = 8 := by
  apply stackUse_eq_of_const e obs 8
  · intro x hx
    rw [hsp x hx, BitVec.add_comm, BitVec.add_sub_cancel]
    rfl
  · exact hn





private theorem contractAt (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a)
    (tr : Log) (hlen : tr.length ≤ stepBound m a) (hn : observe e.cpu (tr.map Prod.snd) ≠ [])
    (h : Runs e m a e.cpu tr (footprintData e m a)) :
    (∃ f run, machine.exec e f run) ∧
    ∀ f run, machine.exec e f run → contract.Guarantees .x86_64 stepBound (machine.stack e) m a run ∧ machine.returned e f := by
  obtain ⟨f, hr, hcl, hs, habi, hacc, hc, hsp⟩ := h
  refine ⟨⟨f, project e f tr, ⟨tr, hr, hcl, rfl⟩⟩, ?_⟩
  intro f' run ⟨tr', hr', hcl', hrun⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hr hcl hr' hcl'
  rw [hrun]
  have w := dataAllowed ha.1 he hacc true
  have r := dataAllowed ha.1 he hacc false
  have hh := stackExact hsp hn
  refine ⟨⟨?_,fun q hq => Or.inl (w q hq),fun q hq => Or.inl (r q hq),
    fun q hq _ _ => hs.2 q hq, fun bad _ _ => (bad hs.1.1).elim, fun _ => rfl, ?_, Nat.le_of_eq hh, hlen,rfl⟩,habi⟩
  · change result m a (f.regs.get .rax).toNat f.mem.read
    exact hs.1
  · intro c hmem
    change c ∈ calls e (observe e.cpu (tr.map Prod.snd)) at hmem
    rw [hc] at hmem
    exact (List.not_mem_nil hmem).elim


theorem equal : contract.Equal .x86_64 stepBound machine := by
  intro e m a he ha
  have hlen := (safety e he).steps
  have hn : observe e.cpu ((footprint e m a).map Prod.snd) ≠ [] := by
    simp only [footprint,introLog,List.cons_append,List.map_cons,observe,ne_eq,reduceCtorEq,not_false_eq_true]
  exact contractAt e m a he ha _ hlen hn (execute he ha)



private theorem shared {m f : Memory} {a : Args} (he : Entry m a)
    (hm : ∀ p, contract.readable m a p → ¬contract.secret m a p → m p = f p) :
    dest m a = dest f a := by
  have hf := he.geom.extentFits
  have fixed : 112 ≤ a.extent := he.geom.fixedFits
  unfold Fits at hf
  have hd (j : Nat) (le : j+8 ≤ 112) : u64At m (a.seen+j) = u64At f (a.seen+j) :=
    wordCongr (by unfold Fits;omega) (fun q hq => hm _ (he.header le hq) (by exact id))
  rw [dest,dest,table,table,count,count,hd 24 (by decide),hd 32 (by decide)]

private theorem sameAccess {e₁ e₂ : Env} {m₁ m₂ : Memory} {a : Args}
    (hp : SamePublic e₁ e₂) (sh : dest m₁ a = dest m₂ a) :
    footprintData e₁ m₁ a = footprintData e₂ m₂ a := by
  have go (i n : Nat) : loopData e₁ m₁ a i n = loopData e₂ m₂ a i n := by
    induction n generalizing i with
    | zero => simp only [loopData,returnData,hp.2.2.2.2.2.1,sh]
    | succ n ih =>
      rw [loopData,loopData,ih]
      simp only [returnData,hp.2.2.2.2.2.1,sh]
  rw [footprintData,footprintData,go]
  simp only [introData,copyData,pairData,returnData,hp.2.2.2.2.2.1,sh]


private theorem sameLog {e₁ e₂ : Env} {m₁ m₂ : Memory} {a : Args}
    (hp : SamePublic e₁ e₂) (_sh : dest m₁ a = dest m₂ a) :
    footprint e₁ m₁ a = footprint e₂ m₂ a := by
  have go (i n : Nat) : loopLog e₁ m₁ a i n = loopLog e₂ m₂ a i n := by
    induction n generalizing i with
    | zero => simp only [loopLog,exitPath,testLog,tailLog,hp.1]
    | succ n ih =>
      rw [loopLog,loopLog,ih]
      simp only [exitPath,testLog,tailLog,hp.1]
  rw [footprint,footprint,go]
  simp only [introLog,copyLog,spanLog,pairLog28,pairLog34,pairLog41,pairLog49,pairLog57,pairLog65,pairLog73,pairLog81,exitPath,testLog,tailLog,hp.1]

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

  have u := execute he₁ ha₁
  have v := execute he₂ ha₂
  have ht := sameLog hp sh
  have hd := sameAccess hp sh
  exact publicOf hp hx₁ hx₂ u v ht hd

def controlExecution (e : Env) (f : Cpu) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ l, Run e.fetch e.cpu l f ∧ closes 0 l = true ∧ pcs = l.map Prod.fst

abbrev ControlTrace : Prop := Lantern.Reference.SeenAddBits.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hm hx₁ hx₂
  have sh := shared (show Entry m₁ a from he₁) hm
  obtain ⟨q₁, hw₁, hcl₁, _⟩ := execute he₁ ha₁
  obtain ⟨q₂, hw₂, hcl₂, _⟩ := execute he₂ ha₂
  obtain ⟨l₁, hr₁, hclose₁, rfl⟩ := hx₁
  obtain ⟨l₂, hr₂, hclose₂, rfl⟩ := hx₂
  obtain ⟨rfl, rfl⟩ := closes_unique hw₁ hcl₁ hr₁ hclose₁
  obtain ⟨rfl, rfl⟩ := closes_unique hw₂ hcl₂ hr₂ hclose₂
  exact congrArg (List.map Prod.fst) (sameLog hp sh)

end Lantern.X86_64.SeenAddBits
