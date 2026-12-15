import LanternProofs.X86_64.lantern_payload_vote.Witness

namespace Lantern.Proofs.X86_64.lantern_payload_vote

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.PayloadVote Lantern.Models
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 15000000

private abbrev observations (e : Env) (m : Memory) (a : Args) :=
  observe e.cpu ((fullPath e m a).map Prod.snd)

private def visible (e : Env) (p : Lantern.Reference.Address) := !decide (stack e p) && !decide (code e p)

private theorem returnFiltered (e : Env) {p : Preset} (ha : Match e p) :
    (returnRead e).addresses.filter (visible e) = [] := by
  rw [List.filter_eq_nil_iff]
  intro p h
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
  have hs := returnSlotStack ha (List.mem_range.mp hj)
  simp [visible, returnRead, hs]

private def bytesFor (e : Env) (w : Bool) (xs : List DataAccess) : List Lantern.Reference.Address :=
  ((xs.filter (·.write == w)).flatMap DataAccess.addresses).filter (visible e)

private theorem readBytes {e : Env} {m : Memory} {a : Args} (ha : Match e a.preset)
    (c : Completed e m a) :
    dataBytes e false (observations e m a) = ((stemAccess m a).flatMap DataAccess.addresses).filter (visible e) := by
  change bytesFor e false (accessList (observations e m a)) = _
  rw [c.rawAccesses]
  unfold bytesFor
  have filtered : (stemAccess m a ++ writes a ++ [returnRead e]).filter (·.write == false) =
      stemAccess m a ++ [returnRead e] := rfl
  rw [filtered, List.flatMap_append, List.filter_append]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, returnFiltered e ha]

private theorem writeBytes {e : Env} {m : Memory} {a : Args} (c : Completed e m a) :
    dataBytes e true (observations e m a) = ((writes a).flatMap DataAccess.addresses).filter (visible e) := by
  change bytesFor e true (accessList (observations e m a)) = _
  rw [c.rawAccesses]
  rfl

private theorem readPermitted {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : Match e a.preset)
    (c : Completed e m a) (p : Lantern.Reference.Address) (hp : p ∈ dataBytes e false (observations e m a)) :
    readable m a p := by
  rw [readBytes ha c] at hp
  obtain ⟨d, hd, h⟩ := List.mem_flatMap.mp (List.mem_filter.mp hp).1
  simp only [stemAccess,read0Access,group0Access,count0Access,read1Access,group1Access,count1Access,read2Access,group2Access,count2Access,read3Access,group3Access,count3Access,read4Access,group4Access,count4Access,read5Access,group5Access,count5Access,read6Access,group6Access,count6Access,read7Access,group7Access,count7Access,sumAccess,verdictAccess,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,false_or,or_assoc] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
  · exact readHeader he (d := 64) (by decide) (List.mem_range.mp hj)
  · exact readHeader he (d := 32) (by decide) (List.mem_range.mp hj)
  · exact readHeader he (d := 56) (by decide) (List.mem_range.mp hj)
  · exact readHeader he (d := 0) (by decide) (List.mem_range.mp hj)
  · exact readHeader he (d := 8) (by decide) (List.mem_range.mp hj)
  · exact readHeader he (d := 16) (by decide) (List.mem_range.mp hj)
  · exact readHeader he (d := 24) (by decide) (List.mem_range.mp hj)
  · exact readHeader he (d := 80) (by decide) (List.mem_range.mp hj)
  · exact readHeader he (d := 32) (by decide) (List.mem_range.mp hj)
  · exact readHeader he (d := 72) (by decide) (List.mem_range.mp hj)
  · exact readHeader he (d := 0) (by decide) (List.mem_range.mp hj)
  · exact readHeader he (d := 8) (by decide) (List.mem_range.mp hj)
  · exact readHeader he (d := 16) (by decide) (List.mem_range.mp hj)
  · exact readHeader he (d := 24) (by decide) (List.mem_range.mp hj)
  · exact readHeader he (d := 96) (by decide) (List.mem_range.mp hj)
  · exact readHeader he (d := 32) (by decide) (List.mem_range.mp hj)
  · exact readHeader he (d := 88) (by decide) (List.mem_range.mp hj)
  · exact readHeader he (d := 0) (by decide) (List.mem_range.mp hj)
  · exact readHeader he (d := 8) (by decide) (List.mem_range.mp hj)
  · exact readHeader he (d := 16) (by decide) (List.mem_range.mp hj)
  · exact readHeader he (d := 24) (by decide) (List.mem_range.mp hj)
  · exact readHeader he (d := 112) (by decide) (List.mem_range.mp hj)
  · exact readHeader he (d := 32) (by decide) (List.mem_range.mp hj)
  · exact readHeader he (d := 104) (by decide) (List.mem_range.mp hj)
  · exact readHeader he (d := 0) (by decide) (List.mem_range.mp hj)
  · exact readHeader he (d := 8) (by decide) (List.mem_range.mp hj)
  · exact readHeader he (d := 16) (by decide) (List.mem_range.mp hj)
  · exact readHeader he (d := 24) (by decide) (List.mem_range.mp hj)
  · exact readHeader he (d := 128) (by decide) (List.mem_range.mp hj)
  · exact readHeader he (d := 32) (by decide) (List.mem_range.mp hj)
  · exact readHeader he (d := 120) (by decide) (List.mem_range.mp hj)
  · exact readHeader he (d := 0) (by decide) (List.mem_range.mp hj)
  · exact readHeader he (d := 8) (by decide) (List.mem_range.mp hj)
  · exact readHeader he (d := 16) (by decide) (List.mem_range.mp hj)
  · exact readHeader he (d := 24) (by decide) (List.mem_range.mp hj)
  · exact readHeader he (d := 144) (by decide) (List.mem_range.mp hj)
  · exact readHeader he (d := 32) (by decide) (List.mem_range.mp hj)
  · exact readHeader he (d := 136) (by decide) (List.mem_range.mp hj)
  · exact readHeader he (d := 0) (by decide) (List.mem_range.mp hj)
  · exact readHeader he (d := 8) (by decide) (List.mem_range.mp hj)
  · exact readHeader he (d := 16) (by decide) (List.mem_range.mp hj)
  · exact readHeader he (d := 24) (by decide) (List.mem_range.mp hj)
  · exact readHeader he (d := 160) (by decide) (List.mem_range.mp hj)
  · exact readHeader he (d := 32) (by decide) (List.mem_range.mp hj)
  · exact readHeader he (d := 152) (by decide) (List.mem_range.mp hj)
  · exact readHeader he (d := 0) (by decide) (List.mem_range.mp hj)
  · exact readHeader he (d := 8) (by decide) (List.mem_range.mp hj)
  · exact readHeader he (d := 16) (by decide) (List.mem_range.mp hj)
  · exact readHeader he (d := 24) (by decide) (List.mem_range.mp hj)
  · exact readHeader he (d := 176) (by decide) (List.mem_range.mp hj)
  · exact readHeader he (d := 32) (by decide) (List.mem_range.mp hj)
  · exact readHeader he (d := 168) (by decide) (List.mem_range.mp hj)
  · exact readHeader he (d := 0) (by decide) (List.mem_range.mp hj)
  · exact readHeader he (d := 8) (by decide) (List.mem_range.mp hj)
  · exact readHeader he (d := 16) (by decide) (List.mem_range.mp hj)
  · exact readHeader he (d := 24) (by decide) (List.mem_range.mp hj)
  · exact readHeader he (d := 48) (by decide) (List.mem_range.mp hj)
  · exact readHeader he (d := 32) (by decide) (List.mem_range.mp hj)
  · exact readHeader he (d := 40) (by decide) (List.mem_range.mp hj)

private theorem writePermitted {e : Env} {m : Memory} {a : Args} (he : Entry m a)
    (c : Completed e m a) (p : Lantern.Reference.Address) (hp : p ∈ dataBytes e true (observations e m a)) :
    writable m a p := by
  rw [writeBytes c] at hp
  obtain ⟨d, hd, h⟩ := List.mem_flatMap.mp (List.mem_filter.mp hp).1
  simp only [writes,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl <;> obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
  · exact Lantern.Proofs.PayloadVote.inWord he (d := 0) (by decide) (List.mem_range.mp hj)

theorem noCalls {e : Env} {m : Memory} {a : Args} (c : Completed e m a) :
    calls e (observations e m a) = [] := by
  apply calls_eq_nil_of_no_call
  intro x hx
  obtain ⟨row, hmem, eq⟩ := List.mem_map.mp (observe_mem_snd hx)
  rw [← eq]
  exact c.noCall row hmem

theorem stepsBound (e : Env) (m : Memory) (a : Args) :
    (fullPath e m a).length ≤ stepBound m a := by
  exact Nat.le_refl 261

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
    spec.Guarantees .x86_64 stepBound (stack e) m a (project e f tr) := by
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
    spec.Guarantees .x86_64 stepBound (stack e) m a (project e c.final (fullPath e m a)) := by
  refine guaranteeFor e m a c.final (fullPath e m a) c.outcome
    (readPermitted he ha.1 c) (writePermitted he c) ?_ (noCalls c) (depthBound c) (stepsBound e m a)
  exact c.frame

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a he ha
  change Env at e
  obtain ⟨c⟩ := execute e m a he ha
  refine ⟨⟨c.final, project e c.final _, ⟨_, c.walked, c.closes, rfl⟩⟩, ?_⟩
  intro f run hx
  obtain ⟨rfl, rfl⟩ := deterministic c hx
  exact ⟨projectedGuarantees he ha c, c.abi⟩

theorem bodyRowsEq {m₁ m₂ : Memory} {a : Args} (_ent : Entry m₁ a)
    (_bytes : ∀ p, readable m₁ a p → m₁ p = m₂ p) :
    stemRows m₁ a = stemRows m₂ a ∧ stemAccess m₁ a = stemAccess m₂ a := by
  exact ⟨rfl,rfl⟩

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

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ run₁ run₂ he₁ he₂ ha₁ ha₂ pub bytes hx₁ hx₂
  change Env at e₁ e₂
  obtain ⟨c₁⟩ := execute e₁ m₁ a he₁ ha₁
  obtain ⟨c₂⟩ := execute e₂ m₂ a he₂ ha₂
  obtain ⟨_, rfl⟩ := deterministic c₁ hx₁
  obtain ⟨_, rfl⟩ := deterministic c₂ hx₂
  obtain ⟨sameRows, sameAccess⟩ := bodyRowsEq he₁ (fun p hp => bytes p hp (fun x => x))
  obtain ⟨hb, ht, _, hs, _, hsp, _⟩ := pub
  have same : fullPath e₁ m₁ a = fullPath e₂ m₂ a := by
    simp only [fullPath, path, hb, sameRows]
  have vis : visible e₁ = visible e₂ := by
    funext p
    have st : stack e₁ p = stack e₂ p := by simp only [stack, stackLow, hs, hsp]
    have cd : code e₁ p = code e₂ p := by simp only [code, hb, ht]
    simp only [visible, st, cd]
  have r : dataBytes e₁ false (observations e₁ m₁ a) = dataBytes e₂ false (observations e₂ m₂ a) := by
    rw [readBytes ha₁.1 c₁, readBytes ha₂.1 c₂, vis, sameAccess]
  have w : dataBytes e₁ true (observations e₁ m₁ a) = dataBytes e₂ true (observations e₂ m₂ a) := by
    rw [writeBytes c₁, writeBytes c₂, vis]
  exact projectionTrace e₁ e₂ c₁.final c₂.final (fullPath e₁ m₁ a) (fullPath e₂ m₂ a) r w
    (noCalls c₁) (noCalls c₂) same

def controlExecution (e : Env) (f : Cpu) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ tr : List (Val × Instr), Run e.fetch e.cpu tr f ∧ closes 0 tr = true ∧ pcs = tr.map Prod.fst

theorem controlTrace : PayloadVote.ControlTrace machine controlExecution := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ pub bytes hx₁ hx₂
  change Env at e₁ e₂
  obtain ⟨tr₁, w₁, h₁, rfl⟩ := hx₁
  obtain ⟨tr₂, w₂, h₂, rfl⟩ := hx₂
  obtain ⟨c₁⟩ := execute e₁ m₁ a he₁ ha₁
  obtain ⟨c₂⟩ := execute e₂ m₂ a he₂ ha₂
  rw [(closes_unique w₁ h₁ c₁.walked c₁.closes).1,
    (closes_unique w₂ h₂ c₂.walked c₂.closes).1]
  have same := (bodyRowsEq he₁ bytes).1
  simp only [fullPath, path, pub.1, same]

end Lantern.Proofs.X86_64.lantern_payload_vote

namespace Lantern.X86_64.lantern_payload_vote

abbrev machine := Lantern.Proofs.X86_64.lantern_payload_vote.machine
abbrev stepBound := Lantern.Proofs.X86_64.lantern_payload_vote.stepBound

theorem equal : Lantern.Reference.PayloadVote.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_payload_vote.equal

theorem publicTrace : Lantern.Reference.PayloadVote.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_payload_vote.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.PayloadVote.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_payload_vote.nonVacuity

theorem controlTrace (e₁ e₂ : machine.Env) (m₁ m₂ : Lantern.Reference.Memory)
    (a : Lantern.Reference.PayloadVote.Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Lantern.Reference.Address) (h₁ : Lantern.Reference.PayloadVote.spec.entry m₁ a)
    (h₂ : Lantern.Reference.PayloadVote.spec.entry m₂ a)
    (ha₁ : machine.admissible e₁ m₁ a) (ha₂ : machine.admissible e₂ m₂ a)
    (pub : machine.samePublic e₁ e₂)
    (bytes : ∀ p, Lantern.Reference.PayloadVote.spec.readable m₁ a p →
      ¬Lantern.Reference.PayloadVote.spec.secret m₁ a p → m₁ p = m₂ p) :
    Lantern.Proofs.X86_64.lantern_payload_vote.controlExecution e₁ f₁ pcs₁ →
      Lantern.Proofs.X86_64.lantern_payload_vote.controlExecution e₂ f₂ pcs₂ → pcs₁ = pcs₂ :=
  Lantern.Proofs.X86_64.lantern_payload_vote.controlTrace e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂
    h₁ h₂ ha₁ ha₂ pub (fun p hp => bytes p hp (fun h => h))

end Lantern.X86_64.lantern_payload_vote
