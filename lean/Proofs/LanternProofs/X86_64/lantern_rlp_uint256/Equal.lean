import LanternProofs.X86_64.lantern_rlp_uint256.Witness

namespace Lantern.Proofs.X86_64.lantern_rlp_uint256


open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.RlpUint256 Lantern.Models
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000

private abbrev observations (e : Env) (m : Memory) (a : Args) :=
  observe e.cpu ((fullPath e m a).map Prod.snd)

private def visible (e : Env) (p : Lantern.Reference.Address) := !decide (stack e p) && !decide (code e p)

private theorem returnFiltered (e : Env) (ha : Match e) :
    (returnRead e).addresses.filter (visible e) = [] := by
  rw [List.filter_eq_nil_iff]
  intro p h
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
  have hs := returnSlotStack ha (List.mem_range.mp hj)
  simp [visible, returnRead, hs]

private def bytesFor (e : Env) (w : Bool) (xs : List DataAccess) : List Lantern.Reference.Address :=
  ((xs.filter (·.write == w)).flatMap DataAccess.addresses).filter (visible e)

def data (a : Args) (v : Nat) :=
  scanReads a v 31 ++ copyAccess a v ++ [DataAccess.mk true (addr a.out) 8]

private theorem visibleData {e : Env} {m : Memory} {a : Args} (ha : Match e)
    (c : Completed e m a) (w : Bool) :
    dataBytes e w (observations e m a) = bytesFor e w (data a (value m a)) := by
  change bytesFor e w (accessList (observations e m a)) = _
  rw [c.rawAccesses]
  unfold bytesFor data
  rw [List.filter_append,List.filter_append _ [DataAccess.mk true (addr a.out) 8]]
  cases w <;> simp [returnRead,List.filter_append,List.flatMap_append,returnFiltered e ha]
  simpa only [Bool.not_eq_true,returnRead] using List.filter_eq_nil_iff.mp (returnFiltered e ha)

private theorem permitted {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : Match e)
    (c : Completed e m a) (w : Bool) (p : Lantern.Reference.Address)
    (hp : p ∈ dataBytes e w (observations e m a)) :
    if w then writable m a p else readable m a p := by
  rw [visibleData ha c] at hp
  obtain ⟨d, hd, h⟩ := List.mem_flatMap.mp (List.mem_filter.mp hp).1
  obtain ⟨inside,eq⟩ := List.mem_filter.mp hd
  have same : d.write = w := by simpa using eq
  subst w
  clear hd eq hp
  have rd (i : Nat) (hi : i < 32) (hd : d = readAt a i) :
      if d.write then writable m a p else readable m a p := by
    subst d
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    have lt : j < 1 := List.mem_range.mp hj
    rw [show j = 0 by omega]
    change readable m a (addr (a.view+i) + 0#64)
    rw [BitVec.add_zero];exact readByte he hi
  have wr (i : Nat) (hi : i ≤ 32) (hd : d = byteAccess (port a i)) :
      if d.write then writable m a p else readable m a p := by
    subst d
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    have lt : j < 1 := List.mem_range.mp hj
    rw [show j = 0 by omega]
    change writable m a (addr (port a i) + 0#64)
    rw [BitVec.add_zero];exact Lantern.Proofs.RlpUint256.inPort he hi
  have scanning (i : Nat) (hi : i < 32) (hs : d ∈ scanReads a (value m a) i) :
      if d.write then writable m a p else readable m a p := by
    induction i with
    | zero => exact rd 0 hi (List.mem_singleton.mp hs)
    | succ i ih =>
      rw [scanReads,List.mem_append] at hs
      rcases hs with first|rest
      · exact rd (i+1) hi (List.mem_singleton.mp first)
      · split at rest
        · exact ih (by omega) rest
        · exact (List.not_mem_nil rest).elim
  have aux (k j : Nat) (room : k+j ≤ 32) (hl : d ∈ loopAccess a k j) :
      if d.write then writable m a p else readable m a p := by
    induction k generalizing j with
    | zero => exact (List.not_mem_nil hl).elim
    | succ k ih =>
      rw [loopAccess,List.mem_cons,List.mem_cons] at hl
      exact hl.elim (rd j (by omega)) (fun r => r.elim (wr j (by omega)) (ih (j+1) (by omega)))
  simp only [data,copyAccess,List.mem_append] at inside
  rcases inside with (sc|lo|last)|word
  · exact scanning 31 (by decide) sc
  · exact aux _ 0 (by rw [Nat.add_zero];exact digitsLe m a) lo
  · exact wr _ (digitsLe m a) (List.mem_singleton.mp last)
  · obtain rfl := List.mem_singleton.mp word
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    exact Lantern.Proofs.RlpUint256.inWord he (d := 0) (by decide) (List.mem_range.mp hj)

theorem noCalls {e : Env} {m : Memory} {a : Args} (c : Completed e m a) :
    calls e (observations e m a) = [] := by
  apply calls_eq_nil_of_no_call
  intro x hx
  obtain ⟨row, hmem, eq⟩ := List.mem_map.mp (observe_mem_snd hx)
  rw [← eq]
  exact c.noCall row hmem

theorem stepsBound (e : Env) (m : Memory) (a : Args) :
    (fullPath e m a).length ≤ stepBound m a := by
  have size (k : Nat) : (loopRows k).length = 8*k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [loopRows,List.length_append,ih]
      change 8 + 8*k = _
      omega
  have bound := digitsLe m a
  have scanLen (v i : Nat) : (scanRows v i).length ≤ 8*(i+1) := by
    induction i with
    | zero => change 3 ≤ 8*(0+1);decide
    | succ i ih =>
      rw [scanRows,List.length_append]
      split <;> simp only [List.length_append,List.length_cons,List.length_nil] <;> omega
  have choices (v : Nat) : (routeRows v).length ≤ 6 := by
    unfold routeRows
    split <;> (try split) <;> (try split)
    all_goals simp only [List.length_append,List.length_cons,List.length_nil];omega
  have s := scanLen (value m a) 31
  have c := choices (value m a)
  simp only [fullPath,path,stemRows,initialRows,List.length_map,List.length_append,size,stepBound]
  split <;> simp only [List.length_cons,List.length_nil] <;> omega

private theorem deterministic {e : Env} {m : Memory} {a : Args} (c : Completed e m a)
    {f : Cpu} {run : Lantern.Contract.Run} (he : Exec e f run) :
    f = c.final ∧ run = project e c.final (fullPath e m a) := by
  obtain ⟨tr, hw, hc, hp⟩ := he
  obtain ⟨rfl, rfl⟩ := closes_unique hw hc c.walked c.closes
  exact ⟨rfl, hp⟩

private theorem guaranteeFor (e : Env) (m : Memory) (a : Args) (f : Cpu)
    (tr : List (Val × Instr))
    (res : result m a (get f .rax).toNat f.mem.read)
    (reads : ∀ p ∈ dataBytes e false (observe e.cpu (tr.map Prod.snd)), readable m a p)
    (writes : ∀ p ∈ dataBytes e true (observe e.cpu (tr.map Prod.snd)), writable m a p)
    (frame : ∀ p, ¬writable m a p → f.mem.read p = m p)
    (nocall : calls e (observe e.cpu (tr.map Prod.snd)) = [])
    (depth : stackUse e (observe e.cpu (tr.map Prod.snd)) ≤ 8)
    (steps : tr.length ≤ stepBound m a) :
    (spec).Guarantees .x86_64 stepBound (stack e) m a (project e f tr) := by
  refine ⟨res, fun p hp => Or.inl (writes p hp), fun p hp => Or.inl (reads p hp),
    fun p outside _ _ => frame p outside, fun _ _ h => h.elim, fun _ => rfl, ?_, depth, steps, rfl⟩
  intro name h
  change name ∈ calls e (observe e.cpu (tr.map Prod.snd)) at h
  rw [nocall] at h
  exact (List.not_mem_nil h).elim

private theorem depthBound {e : Env} {m : Memory} {a : Args} (c : Completed e m a) :
    stackUse e (observations e m a) ≤ 8 := by
  apply stackUse_le_of_all
  intro pair hp
  have hs : pair.1.regs.get .rsp = e.cpu.regs.get .rsp := c.stackAtStep pair hp
  rw [hs]
  have h : e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp = 8#64 := by bv_omega
  rw [h]
  decide

private theorem projectedGuarantees {e : Env} {m : Memory} {a : Args} (he : Entry m a)
    (ha : admitted e m a) (c : Completed e m a) :
    (spec).Guarantees .x86_64 stepBound (stack e) m a (project e c.final (fullPath e m a)) := by
  refine guaranteeFor e m a c.final (fullPath e m a) c.outcome
    (permitted he ha.1 c false) (permitted he ha.1 c true) ?_ (noCalls c) (depthBound c) (stepsBound e m a)
  exact c.frame

theorem equal : (spec).Equal .x86_64 stepBound (machine) := by
  intro e m a he ha
  change Env at e
  obtain ⟨c⟩ := execute he ha
  refine ⟨⟨c.final, project e c.final _, ⟨_, c.walked, c.closes, rfl⟩⟩, ?_⟩
  intro f run hx
  obtain ⟨rfl, rfl⟩ := deterministic c hx
  exact ⟨projectedGuarantees he ha c, c.abi⟩

private theorem projectionTrace (e₁ e₂ : Env) (f₁ f₂ : Cpu) (p₁ p₂ : List (Val × Instr))
    (r : dataBytes e₁ false (observe e₁.cpu (p₁.map Prod.snd)) =
      dataBytes e₂ false (observe e₂.cpu (p₂.map Prod.snd)))
    (w : dataBytes e₁ true (observe e₁.cpu (p₁.map Prod.snd)) =
      dataBytes e₂ true (observe e₂.cpu (p₂.map Prod.snd)))
    (no₁ : calls e₁ (observe e₁.cpu (p₁.map Prod.snd)) = [])
    (no₂ : calls e₂ (observe e₂.cpu (p₂.map Prod.snd)) = []) (same : p₁ = p₂) :
    let r₁ := project e₁ f₁ p₁
    let r₂ := project e₂ f₂ p₂
    r₁.reads = r₂.reads ∧ r₁.writes = r₂.writes ∧ r₁.calls = r₂.calls ∧
      r₁.effects = r₂.effects ∧ r₁.steps = r₂.steps :=
  ⟨r, w, no₁.trans no₂.symm, rfl, congrArg List.length same⟩

theorem publicTrace : (spec).PublicTrace (machine) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ run₁ run₂ he₁ he₂ ha₁ ha₂ pub bytes hx₁ hx₂
  change Env at e₁ e₂
  obtain ⟨c₁⟩ := execute he₁ ha₁
  obtain ⟨c₂⟩ := execute he₂ ha₂
  obtain ⟨_, rfl⟩ := deterministic c₁ hx₁
  obtain ⟨_, rfl⟩ := deterministic c₂ hx₂
  have sameRows := publicValue he₁ (fun p hp => bytes p hp (fun x => x))
  obtain ⟨hb, ht, _, hs, _, hsp, _⟩ := pub
  have same : fullPath e₁ m₁ a = fullPath e₂ m₂ a := by
    simp only [fullPath, path, hb, sameRows]
  have vis : visible e₁ = visible e₂ := by
    funext p
    have st : stack e₁ p = stack e₂ p := by simp only [stack, stackLow, hs, hsp]
    have cd : code e₁ p = code e₂ p := by simp only [code, hb, ht]
    simp only [visible, st, cd]
  have r : dataBytes e₁ false (observations e₁ m₁ a) = dataBytes e₂ false (observations e₂ m₂ a) := by
    rw [visibleData ha₁.1 c₁,visibleData ha₂.1 c₂,sameRows];unfold bytesFor;rw [vis]
  have w : dataBytes e₁ true (observations e₁ m₁ a) = dataBytes e₂ true (observations e₂ m₂ a) := by
    rw [visibleData ha₁.1 c₁,visibleData ha₂.1 c₂,sameRows];unfold bytesFor;rw [vis]
  exact projectionTrace e₁ e₂ c₁.final c₂.final (fullPath e₁ m₁ a) (fullPath e₂ m₂ a) r w
    (noCalls c₁) (noCalls c₂) same

def controlExecution (e : Env) (f : Cpu) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ tr : List (Val × Instr), Run e.fetch e.cpu tr f ∧ closes 0 tr = true ∧ pcs = tr.map Prod.fst

theorem controlTrace : RlpUint256.ControlTrace (machine) controlExecution := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ pub bytes hx₁ hx₂
  change Env at e₁ e₂
  obtain ⟨tr₁, w₁, h₁, rfl⟩ := hx₁
  obtain ⟨tr₂, w₂, h₂, rfl⟩ := hx₂
  obtain ⟨c₁⟩ := execute he₁ ha₁
  obtain ⟨c₂⟩ := execute he₂ ha₂
  rw [(closes_unique w₁ h₁ c₁.walked c₁.closes).1,
    (closes_unique w₂ h₂ c₂.walked c₂.closes).1]
  have same := publicValue he₁ bytes
  simp only [fullPath, path, pub.1, same]


end Lantern.Proofs.X86_64.lantern_rlp_uint256

namespace Lantern.X86_64.lantern_rlp_uint256

abbrev machine := Lantern.Proofs.X86_64.lantern_rlp_uint256.machine
abbrev stepBound := Lantern.Proofs.X86_64.lantern_rlp_uint256.stepBound

theorem equal : Lantern.Reference.RlpUint256.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_rlp_uint256.equal

theorem publicTrace : Lantern.Reference.RlpUint256.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_rlp_uint256.publicTrace

theorem controlTrace (e₁ e₂ : machine.Env) (m₁ m₂ : Lantern.Reference.Memory)
    (a : Lantern.Reference.RlpUint256.Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Lantern.Reference.Address) (h₁ : Lantern.Reference.RlpUint256.spec.entry m₁ a)
    (h₂ : Lantern.Reference.RlpUint256.spec.entry m₂ a)
    (ha₁ : machine.admissible e₁ m₁ a) (ha₂ : machine.admissible e₂ m₂ a)
    (pub : machine.samePublic e₁ e₂)
    (bytes : ∀ p, Lantern.Reference.RlpUint256.spec.readable m₁ a p →
      ¬Lantern.Reference.RlpUint256.spec.secret m₁ a p → m₁ p = m₂ p) :
    Lantern.Proofs.X86_64.lantern_rlp_uint256.controlExecution e₁ f₁ pcs₁ →
      Lantern.Proofs.X86_64.lantern_rlp_uint256.controlExecution e₂ f₂ pcs₂ → pcs₁ = pcs₂ :=
  Lantern.Proofs.X86_64.lantern_rlp_uint256.controlTrace e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂
    h₁ h₂ ha₁ ha₂ pub (fun p hp => bytes p hp (fun h => h))

theorem nonVacuity : ∃ e m a, Lantern.Reference.RlpUint256.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_rlp_uint256.nonVacuity

end Lantern.X86_64.lantern_rlp_uint256
