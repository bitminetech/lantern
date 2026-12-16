import LanternProofs.X86_64.SeenSuperset.Safety

namespace Lantern.X86_64.SeenSuperset

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.SeenSuperset Lantern.Contract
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
    (him : Image e a.preset) (he : Entry m a) {xs : List Nat} {ans : Nat}
    (p : Scan m a 0 xs ans) (hacc : accessList obs = footprintData e m a xs ans)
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
  rcases (safety e he p).accesses x hraw with rfl|ok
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
    {xs : List Nat} {ans : Nat} (p : Scan m a 0 xs ans)
    (tr : Log) (hlen : tr.length ≤ stepBound m a) (hn : observe e.cpu (tr.map Prod.snd) ≠ [])
    (h : Runs e m a e.cpu tr (footprintData e m a xs ans)) :
    (∃ f run, machine.exec e f run) ∧
    ∀ f run, machine.exec e f run → contract.Guarantees .x86_64 stepBound (machine.stack e) m a run ∧ machine.returned e f := by
  obtain ⟨f, hr, hcl, hs, habi, hacc, hc, hsp⟩ := h
  refine ⟨⟨f, project e f tr, ⟨tr, hr, hcl, rfl⟩⟩, ?_⟩
  intro f' run ⟨tr', hr', hcl', hrun⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hr hcl hr' hcl'
  rw [hrun]
  have w := dataAllowed ha.1 he p hacc true
  have r := dataAllowed ha.1 he p hacc false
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
  obtain ⟨xs,ans,p⟩ := scan m a (Nat.zero_le _)
  have hlen := (safety e he p).steps
  have hn : observe e.cpu ((footprint e m a xs ans).map Prod.snd) ≠ [] := by
    simp [footprint,introLog,observe]
  exact contractAt e m a he ha p _ hlen hn (execution he ha p)


attribute [local irreducible] u64At readLE same Matches in
private theorem sameLog {e₁ e₂ : Env} {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (hp : SamePublic e₁ e₂) (sh : Shared m₁ m₂ a)
    {xs : List Nat} {ans : Nat} (p : Scan m₁ a 0 xs ans) :
    footprint e₁ m₁ a xs ans = footprint e₂ m₂ a xs ans := by
  have cmp (i) (hi : i < count m₁ a) : compareLog e₁ m₁ a i = compareLog e₂ m₂ a i := by
    simp only [compareLog,pairLog20,pairLog28,pairLog38,pairLog48,pairLog58,pairLog67,pairLog77,pairLog87,sh.row,hp.1,
      sh.same i hi 0 (by decide) (a.selector+0) (by omega),
      sh.same i hi 40 (by decide) (a.selector+8) (by omega),
      sh.same i hi 48 (by decide) (a.selector+16) (by omega),
      sh.same i hi 56 (by decide) (a.selector+24) (by omega),
      sh.same i hi 8 (by decide) (a.root+0) (by omega),
      sh.same i hi 16 (by decide) (a.root+8) (by omega),
      sh.same i hi 24 (by decide) (a.root+16) (by omega)]
  have bits (i v j k) : byteLog e₁ m₁ a i v j k = byteLog e₂ m₂ a i v j k := by
    induction k generalizing j with
    | zero => simp only [byteLog,checkLog,testLog,nextLog,sh.row,hp.1]
    | succ k ih =>
      rw [byteLog,byteLog,ih]
      simp only [checkLog,testLog,nextLog,sh.row,hp.1]
  have go {i v : Nat} {l : List Nat} (w : Scan m₁ a i l v) :
      loopLog e₁ m₁ a v i l = loopLog e₂ m₂ a v i l := by
    induction w with
    | done => simp only [loopLog,spanLog,foundLog,emptyLog,advanceLog,exitPath,hp.1]
    | skip hi _ _ ih | fail hi _ _ _ ih =>
      simp only [loopLog,cmp _ hi,sh.matchEq hi,bits,ih,spanLog,foundLog,emptyLog,advanceLog,exitPath,hp.1]
    | hit hi _ _ =>
      simp only [loopLog,cmp _ hi,sh.matchEq hi,bits,↓reduceIte,true_and,spanLog,foundLog,emptyLog,advanceLog,exitPath,hp.1]
  rw [footprint,footprint,go p]
  simp only [introLog,hp.1]

attribute [local irreducible] u64At readLE same Matches in
private theorem sameAccess {e₁ e₂ : Env} {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (hp : SamePublic e₁ e₂) (sh : Shared m₁ m₂ a)
    {xs : List Nat} {ans : Nat} (p : Scan m₁ a 0 xs ans) :
    footprintData e₁ m₁ a xs ans = footprintData e₂ m₂ a xs ans := by
  have cmp (i) (hi : i < count m₁ a) : compareData m₁ a i = compareData m₂ a i := by
    simp only [compareData,pairData,sh.row,hp.2.2.2.2.2.1,
      sh.same i hi 0 (by decide) (a.selector+0) (by omega),
      sh.same i hi 40 (by decide) (a.selector+8) (by omega),
      sh.same i hi 48 (by decide) (a.selector+16) (by omega),
      sh.same i hi 56 (by decide) (a.selector+24) (by omega),
      sh.same i hi 8 (by decide) (a.root+0) (by omega),
      sh.same i hi 16 (by decide) (a.root+8) (by omega),
      sh.same i hi 24 (by decide) (a.root+16) (by omega)]
  have bits (i v j k) : byteData m₁ a i v j k = byteData m₂ a i v j k := by
    induction k generalizing j with
    | zero => simp only [byteData,checkData,sh.row,hp.2.2.2.2.2.1]
    | succ k ih =>
      rw [byteData,byteData,ih]
      simp only [checkData,sh.row,hp.2.2.2.2.2.1]
  have go {i v : Nat} {l : List Nat} (w : Scan m₁ a i l v) :
      loopData e₁ m₁ a v i l = loopData e₂ m₂ a v i l := by
    induction w with
    | done => simp only [loopData,spanData,publishData,returnData,hp.2.2.2.2.2.1]
    | skip hi _ _ ih | fail hi _ _ _ ih =>
      simp only [loopData,cmp _ hi,sh.matchEq hi,bits,ih,spanData,publishData,returnData,hp.2.2.2.2.2.1]
    | hit hi _ _ =>
      simp only [loopData,cmp _ hi,sh.matchEq hi,bits,↓reduceIte,true_and,spanData,publishData,returnData,hp.2.2.2.2.2.1]
  rw [footprintData,footprintData,go p]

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
  obtain ⟨xs,ans,p⟩ := scan m₁ a (Nat.zero_le _)
  have sh := shared (show Entry m₁ a from he₁) hm
  have p' := p.transfer sh

  have u := execution he₁ ha₁ p
  have v := execution he₂ ha₂ p'
  have ht := sameLog hp sh p
  have hd := sameAccess hp sh p
  exact publicOf hp hx₁ hx₂ u v ht hd

def controlExecution (e : Env) (f : Cpu) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ l, Run e.fetch e.cpu l f ∧ closes 0 l = true ∧ pcs = l.map Prod.fst

abbrev ControlTrace : Prop := Lantern.Reference.SeenSuperset.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hm hx₁ hx₂
  obtain ⟨xs,ans,p⟩ := scan m₁ a (Nat.zero_le _)
  have sh := shared (show Entry m₁ a from he₁) hm
  have p' := p.transfer sh
  obtain ⟨q₁, hw₁, hcl₁, _⟩ := execution he₁ ha₁ p
  obtain ⟨q₂, hw₂, hcl₂, _⟩ := execution he₂ ha₂ p'
  obtain ⟨l₁, hr₁, hclose₁, rfl⟩ := hx₁
  obtain ⟨l₂, hr₂, hclose₂, rfl⟩ := hx₂
  obtain ⟨rfl, rfl⟩ := closes_unique hw₁ hcl₁ hr₁ hclose₁
  obtain ⟨rfl, rfl⟩ := closes_unique hw₂ hcl₂ hr₂ hclose₂
  exact congrArg (List.map Prod.fst) (sameLog hp sh p)

end Lantern.X86_64.SeenSuperset
