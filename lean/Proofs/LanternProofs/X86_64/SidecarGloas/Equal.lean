import LanternProofs.X86_64.SidecarGloas.Execution


namespace Lantern.X86_64.SidecarGloas

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.VerifyDataColumnSidecar Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 750000
set_option maxRecDepth 8192


private theorem writeAccess {a : Args} {m : Memory} (he : Entry m a) {q : Val}
    (hq : q ∈ (DataAccess.mk true (addr a.out) 8).addresses) : contract.writable m a q := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
  exact within_of_add he.outFit (List.mem_range.mp hj)


private theorem dataAllowed {e : Env} {m : Memory} {a : Args} {obs : List (Cpu × Instr)}
    (hf : a.era = .gloas) (him : Image a.preset e) (he : Entry m a) (hacc : accessList obs = accesses e a (route m a))
    (write : Bool) (q : Val) (hq : q ∈ dataBytes e write obs) :
    if write then contract.writable m a q else contract.readable m a q := by
  unfold dataBytes at hq
  rw [hacc] at hq
  have outside := (List.mem_filter.mp hq).2
  obtain ⟨x, hx, hp⟩ := List.mem_flatMap.mp (List.mem_filter.mp hq).1
  have hwrite := beq_iff_eq.mp (List.mem_filter.mp hx).2
  have hraw := (List.mem_filter.mp hx).1
  clear hx hq

  have shape : x = ⟨false,addr (a.sidecar+8),8⟩ ∨ x = ⟨false,addr (a.sidecar+24),8⟩ ∨
      x = ⟨false,addr (a.source+208),8⟩ ∨ x = ⟨false,addr (a.sidecar+40),8⟩ ∨
      x = ⟨true,addr a.out,8⟩ ∨ x = ⟨false,e.cpu.regs.get .rsp,8⟩ := by
    cases hh : route m a <;> simp [hh,accesses] at hraw <;> grind only
  have side : sideBytes a = 48 := by simp [sideBytes,hf]
  have src : sourceBytes a = 216 := by simp [sourceBytes,hf]
  have field (p n d : Nat) (fit : Fits p n) (ok : d+8 ≤ n)
      (h : q ∈ (DataAccess.mk false (addr (p+d)) 8).addresses) : Within p n q := by
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    have h8 : j < 8 := List.mem_range.mp hj
    unfold Fits at fit
    unfold Within
    rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  rcases shape with rfl|rfl|rfl|rfl|rfl|rfl
  · rw [← hwrite];exact Or.inl (field _ _ 8 he.sideFit (by omega) hp)
  · rw [← hwrite];exact Or.inl (field _ _ 24 he.sideFit (by omega) hp)
  · rw [← hwrite];exact Or.inr (field _ _ 208 he.sourceFit (by omega) hp)
  · rw [← hwrite];exact Or.inl (field _ _ 40 he.sideFit (by omega) hp)
  · rw [← hwrite];exact writeAccess he hp
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    have hstack := codeRetAddr e him j (List.mem_range.mp hj)
    simp [hstack] at outside

private theorem stackExact {e : Env} {obs : List (Cpu × Instr)}
    (hsp : ∀ x ∈ obs, x.1.regs.get .rsp = e.cpu.regs.get .rsp) (hn : obs ≠ []) :
    stackUse e obs = 8 := by
  apply stackUse_eq_of_const e obs 8
  · intro x hx
    rw [hsp x hx, BitVec.add_comm, BitVec.add_sub_cancel]
    rfl
  · exact hn


private theorem lengthBound (e : Env) (m : Memory) (a : Args) : (trace e (route m a)).length ≤ stepBound m a := by
  cases route m a <;> simp [trace,stepBound]

theorem equal : contract.Equal .x86_64 stepBound machine := by
  intro e m a he ha

  have hrun := execution he.1 he.2 ha
  have len := lengthBound e m a
  have live : (trace e (route m a)).map Prod.snd ≠ [] := by
    cases route m a <;> simp [trace]
  generalize trace e (route m a) = tr at hrun len live
  obtain ⟨f,hr,hcl,hs,habi,mem,hacc,hc,hsp⟩ := hrun
  refine ⟨⟨f,project e f tr,⟨tr,hr,hcl,rfl⟩⟩,?_⟩
  intro f' run ⟨tr',hr',hcl',hrun'⟩
  obtain ⟨rfl,rfl⟩ := closes_unique hr hcl hr' hcl'
  rw [hrun']

  have holds : HoldsU64 f.mem.read a.out ((ref m a).toNat) := by
    have h : (ref m a).toNat < 2^64 := by cases ref m a <;> decide
    refine ⟨h,?_⟩
    rw [mem]
    exact (readLE_write8 (before e a (ref m a).toNat) a.out (addr ((ref m a).toNat)) he.2.outFit).trans
      (show (addr ((ref m a).toNat)).toNat = (ref m a).toNat from Nat.mod_eq_of_lt h)
  refine ⟨{ result := ⟨hs,holds⟩
            writes := fun q hq => Or.inl (dataAllowed he.1 ha.1 he.2 hacc true q hq)
            reads := fun q hq => Or.inl (dataAllowed he.1 ha.1 he.2 hacc false q hq)
            unchanged := fun q hq _ _ => by change f.mem.read q = _; rw [mem,unchanged (e := e) (v := (ref m a).toNat) he.2 q hq,ha.2.memory]
            rollback := fun _ _ h => h.elim
            noFailedEffects := fun _ => rfl
            calls := by change ∀ _, _ ∈ calls e _ → _; rw [hc]; simp
            effects := rfl
            stack := ?_
            steps := ?_ }, habi⟩
  · change stackUse e _ ≤ 8
    rw [stackExact hsp] <;> try exact Nat.le_refl _
    cases ht : tr.map Prod.snd with
    | nil => contradiction
    | cons => simp [observe]
  · exact len

private theorem sameData {e₁ e₂ : Env} {l₁ l₂ : List (Cpu × Instr)}
    (hpub : SamePublic e₁ e₂) (hacc : accessList l₁ = accessList l₂) (w : Bool) :
    dataBytes e₁ w l₁ = dataBytes e₂ w l₂ := by
  obtain ⟨base, text, _, bound, _, sp, _⟩ := hpub
  unfold dataBytes
  rw [hacc]
  simp only [stack, stackLow, Lantern.Proofs.X86_64.Contract.code, base, text, bound, sp]
  rfl


private theorem sameRoutes {e₁ e₂ : Env} {m₁ m₂ : Memory} {a : Args}
    (he : contract.entry m₁ a) (hp : SamePublic e₁ e₂)
    (hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    trace e₁ (route m₁ a) = trace e₂ (route m₂ a) ∧ accesses e₁ a (route m₁ a) = accesses e₂ a (route m₂ a) := by

  rw [sameRoute he.2 he.1 (fun p h => hm p h (fun z => z))]
  cases route m₂ a <;> simp only [trace,accesses,hp.1,hp.2.2.2.2.2.1,and_self]

theorem publicTrace : contract.PublicTrace (machine) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ hpub hm hx₁ hx₂

  have u := execution he₁.1 he₁.2 ha₁
  have v := execution he₂.1 he₂.2 ha₂
  obtain ⟨ht,hd⟩ := sameRoutes he₁ hpub hm
  generalize trace e₁ (route m₁ a) = t₁ at u ht
  generalize trace e₂ (route m₂ a) = t₂ at v ht
  generalize accesses e₁ a (route m₁ a) = x₁ at u hd
  generalize accesses e₂ a (route m₂ a) = x₂ at v hd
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

abbrev ControlTrace : Prop := Lantern.Reference.VerifyDataColumnSidecar.ControlTrace contract machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hpub hm hx₁ hx₂
  obtain ⟨q₁, hw₁, hcl₁, _⟩ := execution he₁.1 he₁.2 ha₁
  obtain ⟨q₂, hw₂, hcl₂, _⟩ := execution he₂.1 he₂.2 ha₂
  obtain ⟨l₁, hr₁, hclose₁, rfl⟩ := hx₁
  obtain ⟨l₂, hr₂, hclose₂, rfl⟩ := hx₂
  obtain ⟨rfl, rfl⟩ := closes_unique hw₁ hcl₁ hr₁ hclose₁
  obtain ⟨rfl, rfl⟩ := closes_unique hw₂ hcl₂ hr₂ hclose₂
  exact congrArg (List.map Prod.fst) (sameRoutes he₁ hpub hm).1

end Lantern.X86_64.SidecarGloas
