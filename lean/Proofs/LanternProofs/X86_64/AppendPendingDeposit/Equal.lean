import LanternProofs.X86_64.AppendPendingDeposit.Witness

namespace Lantern.X86_64.AppendPendingDeposit

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.AppendPendingDeposit Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 5000000


set_option maxRecDepth 12000


private theorem accessInside {p n off len : Nat} {w : Bool} {q : Val}
    (fit : Fits p n) (limit : off+len ≤ n)
    (hp : q ∈ (DataAccess.mk w (addr (p+off)) len).addresses) : Within p n q := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
  have hj' : j < len := List.mem_range.mp hj
  have hjn : off+j < n := by omega
  simpa only [← BitVec.ofNat_add,Nat.add_assoc] using within_of_add fit hjn


variable {e : Env} {m : Memory} {a : Args}

private def Safe (e : Env) (a : Args) (x : DataAccess) : Prop :=
  ∀ p ∈ x.addresses, stack e p ∨ (if x.write then Writable a p else Readable a p)

private theorem stackRead (h : Image (shape a) e) :
    Safe e a ⟨false,e.cpu.regs.get .rsp,8⟩ := by
  intro p hp
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
  exact .inl (codeRetAddr e h _ (List.mem_range.mp hj))

private theorem safeCopy (him : Image (shape a) e) (he : Entry m a) (ok : sufficient a)
    (n j : Nat) (bound : j+n ≤ 192) :
    ∀ x ∈ copyAccess e a j n, Safe e a x := by
  induction n generalizing j with
  | zero =>
    intro x hx
    rw [copyAccess,List.mem_singleton] at hx
    subst x;exact stackRead him
  | succ n ih =>
    intro x hx
    rw [copyAccess,List.mem_cons,List.mem_cons] at hx
    rcases hx with rfl|rfl|hx
    · intro p hp
      exact .inr (.inr (accessInside (w := false) (off := j) (len := 1) he.depositFit (by omega) hp))
    · intro p hp
      exact .inr ⟨ok,.inr (accessInside (w := true) (off := j) (len := 1) (he.dstFit ok) (by omega) hp)⟩
    · exact ih (j+1) (by omega) x hx

private theorem guardSafe (him : Image (shape a) e) (he : Entry m a) :
    ∀ x ∈ guardData e a, Safe e a x := by
  have full (valid : allowed a = true) : ∀ x ∈ roomData e a, Safe e a x := by
    intro x hx
    unfold roomData at hx
    split at hx
    · rename_i space
      have ok : sufficient a := ⟨valid,space⟩
      rw [publishData,List.mem_cons] at hx
      rcases hx with rfl|hx
      · intro p hp
        exact .inr ⟨ok,.inl (accessInside (w := true) (off := 0) (len := 8)
          (he.headerFit (by decide : 8+8 ≤ 24)) (by decide) hp)⟩
      · exact safeCopy him he ok 192 0 (by decide) _ hx
    · rw [List.mem_singleton] at hx;subst x;exact stackRead him
  unfold guardData
  split
  · split
    · exact full ((shape_allowed a).mpr (.inr (by assumption)))
    · intro x hx;rw [List.mem_singleton] at hx;subst x;exact stackRead him
  · exact full ((shape_allowed a).mpr (.inl (by simp [*])))

private theorem dataAllowed {e : Env} {m : Memory} {a : Args} {obs : List (Cpu × Instr)}
    (him : Image (shape a) e) (he : Entry m a) (hacc : accessList obs = accesses e a)
    (write : Bool) (q : Val) (hq : q ∈ dataBytes e write obs) :
    if write then (spec).writable m a q else (spec).readable m a q := by
  unfold dataBytes at hq
  rw [hacc] at hq
  have outside := (List.mem_filter.mp hq).2
  obtain ⟨x, hx, hp⟩ := List.mem_flatMap.mp (List.mem_filter.mp hq).1
  have hwrite := beq_iff_eq.mp (List.mem_filter.mp hx).2
  have hraw := (List.mem_filter.mp hx).1
  clear hx hq


  simp only [accesses,List.mem_cons] at hraw
  rw [← hwrite]
  rcases hraw with rfl|rfl|rfl|hx
  · exact he.readHeader (by decide : 0+8 ≤ 24) (accessInside (w := false) (off := 0) (len := 8)
      (he.headerFit (by decide : 0+8 ≤ 24)) (by decide) hp)
  · exact he.readHeader (by decide : 8+8 ≤ 24) (accessInside (w := false) (off := 0) (len := 8)
      (he.headerFit (by decide : 8+8 ≤ 24)) (by decide) hp)
  · exact he.readHeader (by decide : 16+8 ≤ 24) (accessInside (w := false) (off := 0) (len := 8)
      (he.headerFit (by decide : 16+8 ≤ 24)) (by decide) hp)

  · rcases guardSafe him he x hx q hp with hs|ok
    · simp [hs] at outside
    · exact ok

private theorem bound (e : Env) (a : Args) : (trace e a).length ≤ 210 := by
  simp only [trace,guardLog,roomLog,publishLog,failLog,copyLog]
  split <;> repeat' first | split | (simp only [List.length_cons,List.length_append,List.length_replicate,List.length_nil];decide)

private theorem rollback {status : Nat} {f : Memory} (res : result m a status f)
    (frame : ∀ q, ¬Writable a q → f q = m q) (bad : status ≠ Status.OK) (q : Val) :
    f q = m q := by
  apply frame
  intro hw
  rw [result,ite_eq_left hw.1] at res
  exact bad res.1

private theorem accEq {e f : Env} (sp : e.cpu.regs.get .rsp = f.cpu.regs.get .rsp)
    (a : Args) (n j : Nat) : copyAccess e a j n = copyAccess f a j n := by
  induction n generalizing j with
  | zero => simp [copyAccess,sp]
  | succ n ih => rw [copyAccess,copyAccess,ih]

private theorem stackExact {e : Env} {obs : List (Cpu × Instr)}
    (hsp : ∀ x ∈ obs, x.1.regs.get .rsp = e.cpu.regs.get .rsp) (hn : obs ≠ []) :
    stackUse e obs = 8 := by
  apply stackUse_eq_of_const e obs 8
  · intro x hx
    rw [hsp x hx, BitVec.add_comm, BitVec.add_sub_cancel]
    rfl
  · exact hn

theorem equal : (spec).Equal .x86_64 stepBound (machine) := by
  intro e m a he ha
  obtain ⟨f, hr, hcl, habi, ⟨hres,hframe⟩, hacc, hc, hsp⟩ := execution ha he
  refine ⟨⟨f, project e f (trace e a), ⟨trace e a, hr, hcl, rfl⟩⟩, ?_⟩
  intro f' run ⟨tr', hr', hcl', hrun⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hr hcl hr' hcl'
  rw [hrun]
  refine ⟨{ result := hres
            writes := fun q hq => Or.inl (dataAllowed ha.1 he hacc true q hq)
            reads := fun q hq => Or.inl (dataAllowed ha.1 he hacc false q hq)
            unchanged := fun q hq _ _ => hframe q hq
            rollback := fun h p _ => rollback hres hframe h p
            noFailedEffects := fun _ => rfl
            calls := by change ∀ _, _ ∈ calls e _ → _; rw [hc]; simp
            effects := rfl
            stack := by change stackUse e _ ≤ 8; rw [stackExact hsp (by simp [trace, observe])]
                        exact Nat.le_refl _
            steps := bound e a }, habi⟩

private theorem sameData {e₁ e₂ : Env} {l₁ l₂ : List (Cpu × Instr)}
    (hpub : SamePublic e₁ e₂) (hacc : accessList l₁ = accessList l₂) (w : Bool) :
    dataBytes e₁ w l₁ = dataBytes e₂ w l₂ := by
  obtain ⟨base, text, _, bound, _, sp, _⟩ := hpub
  unfold dataBytes
  rw [hacc]
  simp only [stack, stackLow, code, base, text, bound, sp]
  rfl

theorem publicTrace : (spec).PublicTrace (machine) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ hpub _ hx₁ hx₂
  obtain ⟨q₁, hw₁, hcl₁, _, _, hacc₁, hc₁, _⟩ := execution ha₁ he₁
  obtain ⟨q₂, hw₂, hcl₂, _, _, hacc₂, hc₂, _⟩ := execution ha₂ he₂
  obtain ⟨l₁, hr₁, hclose₁, hp₁⟩ := hx₁
  obtain ⟨l₂, hr₂, hclose₂, hp₂⟩ := hx₂
  obtain ⟨rfl, rfl⟩ := closes_unique hw₁ hcl₁ hr₁ hclose₁
  obtain ⟨rfl, rfl⟩ := closes_unique hw₂ hcl₂ hr₂ hclose₂
  have accessesEq : accesses e₁ a = accesses e₂ a := by
    simp only [accesses,guardData,roomData,publishData,accEq hpub.2.2.2.2.2.1,hpub.2.2.2.2.2.1]
  have heq := hacc₁.trans (accessesEq.trans hacc₂.symm)
  rw [hp₁, hp₂]
  refine ⟨sameData hpub heq false, sameData hpub heq true, hc₁.trans hc₂.symm, rfl, ?_⟩
  change (trace e₁ a).length = (trace e₂ a).length
  simp only [trace,guardLog,roomLog,failLog,publishLog,copyLog,mark,hpub.1]

def controlExecution (e : Env) (f : Cpu) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ l, Run e.fetch e.cpu l f ∧ closes 0 l = true ∧ pcs = l.map Prod.fst

abbrev ControlTrace : Prop := Lantern.Reference.AppendPendingDeposit.ControlTrace (machine) controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hpub _ hx₁ hx₂
  obtain ⟨q₁, hw₁, hcl₁, _⟩ := execution ha₁ he₁
  obtain ⟨q₂, hw₂, hcl₂, _⟩ := execution ha₂ he₂
  obtain ⟨l₁, hr₁, hclose₁, rfl⟩ := hx₁
  obtain ⟨l₂, hr₂, hclose₂, rfl⟩ := hx₂
  obtain ⟨rfl, rfl⟩ := closes_unique hw₁ hcl₁ hr₁ hclose₁
  obtain ⟨rfl, rfl⟩ := closes_unique hw₂ hcl₂ hr₂ hclose₂
  simp only [trace,guardLog,roomLog,failLog,publishLog,copyLog,mark,hpub.1]


end Lantern.X86_64.AppendPendingDeposit
