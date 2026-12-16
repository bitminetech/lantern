import LanternProofs.X86_64.DbDiffer.Execute

namespace Lantern.X86_64.DbDiffer

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.DbDiffer Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.X86_64.lantern_node_size (shift shlStep shrStep)

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s : Cpu}

inductive Allowed (e : Env) (a : Args) : DataAccess → Prop where
  | out : Allowed e a ⟨true,addr a.out,8⟩
  | state (d w : Nat) (limit : d+w ≤ a.size) : Allowed e a ⟨false,addr (a.state+d),w⟩
  | base (d w : Nat) (limit : d+w ≤ a.common) : Allowed e a ⟨false,addr (a.base+d),w⟩
  | range (d w : Nat) (limit : d+w ≤ 24) : Allowed e a ⟨false,addr (a.range+d),w⟩
  | stackRead : Allowed e a ⟨false,e.cpu.regs.get .rsp,8⟩

theorem writeAccess {a : Args} {m : Memory} (he : Entry m a) {q : Val}
    (hq : q ∈ (DataAccess.mk true (addr a.out) 8).addresses) : contract.writable m a q := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
  exact within_of_add he.outFits (List.mem_range.mp hj)

theorem allowed (e : Env) (m : Memory) (a : Args) (he : Entry m a) (x : DataAccess)
    (h : x ∈ accesses e m a) : Allowed e a x := by
  have bounds := he.bounds
  have := he.shorter
  have endOk : ∀ y ∈ exitData e a, Allowed e a y := by
    intro y hy
    simp only [exitData,List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl
    · exact .out
    · exact .stackRead
  have aux (n i : Nat) (hi : i+n = a.stop) : x ∈ items e a i n → Allowed e a x := by
    induction n generalizing i with
    | zero => exact endOk x
    | succ n ih =>
      rw [items,roundData,List.mem_cons]
      rintro (rfl | hx)
      · exact .state i 1 (by omega)
      split at hx
      · rcases List.mem_cons.mp hx with rfl|ht
        · exact .base i 1 (by omega)
        · exact ih (i+1) (by omega) ht
      · exact ih (i+1) (by omega) hx
  simp only [accesses,List.mem_cons] at h
  rcases h with rfl|rfl|rfl|h
  · exact .range 0 8 (by decide)
  · exact .range 8 8 (by decide)
  · exact .range 16 8 (by decide)
  unfold chooseData at h
  split at h
  · exact aux _ _ (by omega) h
  · simp only [fastData,List.mem_cons] at h
    rcases h with rfl|rfl|h
    · exact .state a.start 8 (by omega)
    · exact .base a.start 8 (by omega)
    · exact endOk _ h

theorem dataAllowed {e : Env} {m : Memory} {a : Args} {obs : List (Cpu × Instr)}
    (him : Image e) (he : Entry m a) (hacc : accessList obs = accesses e m a)
    (write : Bool) (q : Val) (hq : q ∈ dataBytes e write obs) :
    if write then contract.writable m a q else contract.readable m a q := by
  unfold dataBytes at hq
  rw [hacc] at hq
  have outside := (List.mem_filter.mp hq).2
  obtain ⟨x, hx, hp⟩ := List.mem_flatMap.mp (List.mem_filter.mp hq).1
  have hwrite := beq_iff_eq.mp (List.mem_filter.mp hx).2
  have hraw := (List.mem_filter.mp hx).1
  clear hx hq

  cases allowed e m a he x hraw with
  | stackRead =>
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    have hstack := codeRetAddr e him j (List.mem_range.mp hj)
    simp [hstack] at outside
  | out => rw [← hwrite]; exact writeAccess he hp
  | base d w fit =>
    rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    have bound : j < w := List.mem_range.mp hj
    exact Or.inl (Or.inl (by simpa only [← BitVec.ofNat_add,Nat.add_assoc] using within_of_add he.baseFit (by omega : d+j < a.common)))
  | state d w fit =>
    rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    have bound : j < w := List.mem_range.mp hj
    exact Or.inl (Or.inr (by simpa only [← BitVec.ofNat_add,Nat.add_assoc] using within_of_add he.stateFit (by omega : d+j < a.size)))
  | range d w fit =>
    rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    have bound : j < w := List.mem_range.mp hj
    exact Or.inr (by simpa only [← BitVec.ofNat_add,Nat.add_assoc] using within_of_add he.rangeFit (by omega : d+j < 24))

theorem stackExact {e : Env} {obs : List (Cpu × Instr)}
    (hsp : ∀ x ∈ obs, x.1.regs.get .rsp = e.cpu.regs.get .rsp) (hn : obs ≠ []) :
    stackUse e obs = 8 := by
  apply stackUse_eq_of_const e obs 8
  · intro x hx
    rw [hsp x hx, BitVec.add_comm, BitVec.add_sub_cancel]
    rfl
  · exact hn

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a he ha

  have hrun := execution e m a he ha
  have len : (trace e m a).length ≤ stepBound m a := by

    have aux (n i : Nat) : (scan e a i n).length ≤ 10*n+6 := by
      induction n generalizing i with
      | zero => exact Nat.le_refl _
      | succ n ih =>
        have := ih (i+1)
        simp only [scan,roundLog,mergeLog]
        split <;> split <;> simp only [List.length_cons] <;> omega
    have := aux (a.stop-a.start) a.start
    have bounds := Entry.bounds he
    unfold trace stepBound chooseLog
    split <;> simp only [List.length_cons,fastLog,resultLog,endLog,List.length_nil] <;> omega
  have live : (trace e m a).map Prod.snd ≠ [] := by
    simp [trace]
  generalize trace e m a = tr at hrun len live
  obtain ⟨f,hr,hcl,hs,habi,mem,hacc,hc,hsp⟩ := hrun
  refine ⟨⟨f,project e f tr,⟨tr,hr,hcl,rfl⟩⟩,?_⟩
  intro f' run ⟨tr',hr',hcl',hrun'⟩
  obtain ⟨rfl,rfl⟩ := closes_unique hr hcl hr' hcl'
  rw [hrun']

  have holds : HoldsU64 f.mem.read a.out (ref m a) := by
    have h : ref m a < 2^64 := by unfold ref;dsimp;split <;> decide
    refine ⟨h,?_⟩
    rw [mem]
    exact (readLE_write8 e.cpu.mem a.out (addr (ref m a)) he.outFits).trans
      (show (addr (ref m a)).toNat = ref m a from Nat.mod_eq_of_lt h)
  refine ⟨{ result := ⟨hs,holds⟩
            writes := fun q hq => Or.inl (dataAllowed ha.1 he hacc true q hq)
            reads := fun q hq => Or.inl (dataAllowed ha.1 he hacc false q hq)
            unchanged := fun q hq _ _ => by change f.mem.read q = _; rw [mem,unchanged (e := e) (v := ref m a) he q hq,ha.2.memory]
            rollback := fun _ _ h => h.elim
            noFailedEffects := fun _ => rfl
            calls := by change ∀ _, _ ∈ calls e _ → _; rw [hc]; simp
            effects := rfl
            stack := ?_
            steps := ?_ }, habi⟩
  · change stackUse e _ ≤ 8
    rw [stackExact hsp]; exact Nat.le_refl _
    cases ht : tr.map Prod.snd with
    | nil => contradiction
    | cons => simp [observe]
  · exact len

theorem sameData {e₁ e₂ : Env} {l₁ l₂ : List (Cpu × Instr)}
    (hpub : SamePublic e₁ e₂) (hacc : accessList l₁ = accessList l₂) (w : Bool) :
    dataBytes e₁ w l₁ = dataBytes e₂ w l₂ := by
  obtain ⟨base, text, _, bound, _, sp, _⟩ := hpub
  unfold dataBytes
  rw [hacc]
  simp only [stack, stackLow, code, base, text, bound, sp]
  rfl

theorem samePath {e₁ e₂ : Env} {m₁ m₂ : Memory} {a : Args}
    (_he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (_hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    trace e₁ m₁ a = trace e₂ m₂ a ∧ accesses e₁ m₁ a = accesses e₂ m₂ a := by

  have log (n i : Nat) : scan e₁ a i n = scan e₂ a i n := by
    induction n generalizing i with
    | zero => simp only [scan,resultLog,endLog,hp.1]
    | succ n ih => simp only [scan,roundLog,mergeLog,hp.1,ih]
  have aux (n i : Nat) : items e₁ a i n = items e₂ a i n := by
    induction n generalizing i with
    | zero => simp only [items,exitData,hp.2.2.2.2.2.1]
    | succ n ih => simp only [items,roundData,ih]
  simp only [trace,accesses,chooseLog,chooseData,fastLog,fastData,resultLog,endLog,exitData,
    hp.1,hp.2.2.2.2.2.1,log,aux,and_self]

theorem publicTrace : contract.PublicTrace (machine) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ hpub hm hx₁ hx₂

  have u := execution e₁ m₁ a he₁ ha₁
  have v := execution e₂ m₂ a he₂ ha₂
  obtain ⟨ht,hd⟩ := samePath he₁ hpub hm
  generalize trace e₁ m₁ a = t₁ at u ht
  generalize trace e₂ m₂ a = t₂ at v ht
  generalize accesses e₁ m₁ a = x₁ at u hd
  generalize accesses e₂ m₂ a = x₂ at v hd
  obtain ⟨_,hw₁,hcl₁,_,_,_,hacc₁,hc₁,_⟩ := u
  obtain ⟨_,hw₂,hcl₂,_,_,_,hacc₂,hc₂,_⟩ := v
  obtain ⟨l₁, hr₁, hclose₁, hp₁⟩ := hx₁
  obtain ⟨l₂, hr₂, hclose₂, hp₂⟩ := hx₂
  obtain ⟨rfl, rfl⟩ := closes_unique hw₁ hcl₁ hr₁ hclose₁
  obtain ⟨rfl, rfl⟩ := closes_unique hw₂ hcl₂ hr₂ hclose₂
  have heq := hacc₁.trans (hd.trans hacc₂.symm)
  rw [hp₁, hp₂]
  exact ⟨sameData hpub heq false, sameData hpub heq true, hc₁.trans hc₂.symm, rfl,
    congrArg List.length ht⟩

def controlExecution (e : Env) (f : Cpu) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ l, Run e.fetch e.cpu l f ∧ closes 0 l = true ∧ pcs = l.map Prod.fst

abbrev ControlTrace : Prop := Lantern.Reference.DbDiffer.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hpub hm hx₁ hx₂
  obtain ⟨q₁, hw₁, hcl₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨q₂, hw₂, hcl₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨l₁, hr₁, hclose₁, rfl⟩ := hx₁
  obtain ⟨l₂, hr₂, hclose₂, rfl⟩ := hx₂
  obtain ⟨rfl, rfl⟩ := closes_unique hw₁ hcl₁ hr₁ hclose₁
  obtain ⟨rfl, rfl⟩ := closes_unique hw₂ hcl₂ hr₂ hclose₂
  exact congrArg (List.map Prod.fst) (samePath he₁ hpub hm).1

end Lantern.X86_64.DbDiffer
