import LanternProofs.X86_64.lantern_api_pending_kind.Replay

namespace Lantern.X86_64.lantern_api_pending_kind

open X86 Lantern.Models.X86_64 Lantern.Models.X86_64.lantern_api_pending_kind
open Lantern.Reference Lantern.Reference.ApiPendingKind
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.X86_64.lantern_api_pending_kind hiding machine stepBound

abbrev machine := Lantern.Proofs.X86_64.lantern_api_pending_kind.machine
abbrev stepBound := Lantern.Proofs.X86_64.lantern_api_pending_kind.stepBound

set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

private abbrev observations (e : Env) (k : Kind) := observe e.cpu ((path e k).map Prod.snd)
private def visible (e : Env) (p : Lantern.Reference.Address) : Bool := !(decide (stack e p)) && !(decide (code e p))
private def opBytes (a : Args) := (DataAccess.mk false (addr a.op) 8).addresses
private def outBytes (a : Args) := (DataAccess.mk true (addr a.out) 8).addresses

private theorem bytes (e : Env) (a : Args) (k : Kind) (r : Replay e a k) (hb : e.bound = 8) :
    dataBytes e false (observations e k) = (opBytes a).filter (visible e) ∧
    dataBytes e true (observations e k) = (outBytes a).filter (visible e) := by
  have hslot : ((DataAccess.mk false (e.cpu.regs.get .rsp) 8).addresses).filter (visible e) = [] := by
    rw [List.filter_eq_nil_iff]
    intro p hp
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    change ¬(visible e (e.cpu.regs.get .rsp + addr j) = true)
    simp [visible, slotStack e hb (List.mem_range.mp hj)]
  have h (write : Bool) : dataBytes e write (observations e k) =
      (((footprint e a).filter (·.write == write)).flatMap DataAccess.addresses).filter (visible e) := by
    unfold dataBytes
    rw [r.walked.accesses]
    rfl
  constructor
  · rw [h]
    change ((opBytes a ++ (DataAccess.mk false (e.cpu.regs.get .rsp) 8).addresses).filter (visible e)) = _
    rw [List.filter_append, hslot, List.append_nil]
  · rw [h]
    rfl

theorem noCalls (e : Env) (k : Kind) : calls e (observations e k) = [] := by
  apply calls_eq_nil_of_no_call
  intro x hx
  have hall : ((path e k).map Prod.snd).all (fun i => !isCall i) = true := by cases k <;> rfl
  simpa using List.all_eq_true.mp hall x.2 (observe_mem_snd hx)

theorem agreeTrace {run : Lantern.Contract.Run} (r : Replay e a k) (h : Exec e f run) :
    f = r.final ∧ run = project e r.final (path e k) := by
  obtain ⟨tr, hr, hc, hp⟩ := h
  obtain ⟨rfl, rfl⟩ := closes_unique hr hc r.walked.walked (pathCloses e k)
  exact ⟨rfl, hp⟩

private theorem guarantees (ha : admitted e m a) (he : Entry m a) (k : Kind)
    (hop : u64At m a.op = operation k) (r : Replay e a k) :
    spec.Guarantees .x86_64 stepBound (stack e) m a (project e r.final (path e k)) := by
  have hres : result m a (r.final.regs.get .rax).toNat r.final.mem.read := by
    rw [r.status, r.memory]
    refine ⟨rfl, k, hop ▸ select_operation k, ?_⟩
    refine ⟨by cases k <;> decide, ?_⟩
    rw [u64At, Mem.writeSize, show Size.q.bytes = 8 from rfl, readLE_write8 _ _ _ he.outFits]
    cases k <;> rfl
  have observed := bytes e a k r ha.1.bound
  refine ⟨hres, ?_, ?_, ?_, fun _ _ h => h.elim, fun _ => rfl, ?_, ?_, ?_, rfl⟩
  · intro p hp
    change p ∈ dataBytes e true (observations e k) at hp
    rw [observed.2] at hp
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hp).1
    exact Or.inl (inWord he.outFits (List.mem_range.mp hj))
  · intro p hp
    change p ∈ dataBytes e false (observations e k) at hp
    rw [observed.1] at hp
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hp).1
    exact Or.inl (inWord he.opFits (List.mem_range.mp hj))
  · intro p h _ _
    change r.final.mem.read p = m p
    rw [r.memory, ← ha.2.memory p]
    exact writeSize_q_unchanged _ _ _ he.outFits p h
  · intro c hc
    change c ∈ calls e (observations e k) at hc
    rw [noCalls] at hc
    exact (List.not_mem_nil hc).elim
  · change stackUse e (observations e k) ≤ 8
    apply stackUse_le_of_all
    intro x hx
    rw [r.walked.stack x hx, show e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp = 8#64 by bv_omega]
    decide
  · change (path e k).length ≤ 11
    simp only [path, List.length_map]
    cases k <;> decide

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a he ha
  obtain ⟨k, hk⟩ := he.valid
  obtain ⟨r⟩ := replay ha he k hk
  refine ⟨⟨r.final, project e r.final _, ⟨_, r.walked.walked, pathCloses _ _, rfl⟩⟩, ?_⟩
  intro f run hex
  obtain ⟨rfl, rfl⟩ := agreeTrace r hex
  exact ⟨guarantees ha he k hk r, r.abi⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ hpub hm ex₁ ex₂
  obtain ⟨k, hk⟩ := he₁.valid
  obtain ⟨p₁⟩ := replay ha₁ he₁ k hk
  obtain ⟨p₂⟩ := replay ha₂ he₂ k ((op_agrees he₁ hm).symm.trans hk)
  obtain ⟨_, hr₁⟩ := agreeTrace p₁ ex₁
  obtain ⟨_, hr₂⟩ := agreeTrace p₂ ex₂
  have hp : visible e₁ = visible e₂ := by
    funext p
    rcases hpub with ⟨hb, ht, _, hs, _, hsp, _⟩
    have hst : stack e₁ p = stack e₂ p := by unfold stack stackLow; rw [hsp, hs]
    have hcode : code e₁ p = code e₂ p := by unfold code; rw [hb, ht]
    by_cases hs' : stack e₂ p <;> by_cases hc' : code e₂ p <;>
      simp only [visible, hst, hcode, hs', hc', decide_true, decide_false]
  have x := bytes e₁ a k p₁ ha₁.1.bound
  have y := bytes e₂ a k p₂ ha₂.1.bound
  rw [hr₁, hr₂]
  refine ⟨x.1.trans ((congrArg (opBytes a).filter hp).trans y.1.symm),
    x.2.trans ((congrArg (outBytes a).filter hp).trans y.2.symm),
    (noCalls e₁ k).trans (noCalls e₂ k).symm, rfl, ?_⟩
  change (path e₁ k).length = (path e₂ k).length
  simp only [path, List.length_map]

def controlExecution (e : Env) (f : Cpu) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ tr, Run e.fetch e.cpu tr f ∧ closes 0 tr = true ∧ pcs = tr.map Prod.fst

theorem controlTrace : ControlTrace machine controlExecution := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hpub hm ex₁ ex₂
  obtain ⟨k, hk⟩ := he₁.valid
  obtain ⟨p₁⟩ := replay ha₁ he₁ k hk
  obtain ⟨p₂⟩ := replay ha₂ he₂ k ((op_agrees he₁ hm).symm.trans hk)
  obtain ⟨t₁, rt₁, ct₁, rfl⟩ := ex₁
  obtain ⟨t₂, rt₂, ct₂, rfl⟩ := ex₂
  rw [(closes_unique rt₁ ct₁ p₁.walked.walked (pathCloses _ _)).1,
    (closes_unique rt₂ ct₂ p₂.walked.walked (pathCloses _ _)).1]
  simp only [path, hpub.1]

private def sample : Args := ⟨.minimal, 0x2000, 0x2020⟩
private def sampleBase : Val := 0x5000
private def sampleSp : Val := 0x3008
private def sampleMem : Mem := (mkCodeMem sampleBase bytes0).writeSize .q 0x2000 14

private theorem sampleLoaded : bytesLoaded bytes0 sampleBase sampleMem := by
  have original := mkCodeMem_bytesLoaded sampleBase bytes0 (by decide) (by decide)
  refine ⟨original.1, fun i => ⟨(original.2 i).1, ?_⟩⟩
  have hi : i.val < 34 := i.isLt
  change ((mkCodeMem sampleBase bytes0).writeSize .q (addr 0x2000) 14).read
    (sampleBase + addr i.val) = _
  rw [writeSize_q_unchanged _ 0x2000 _ (by unfold Fits; decide)]
  · exact (original.2 i).2
  · unfold Within
    rw [show sampleBase + addr i.val = addr (0x5000 + i.val) by
      simp only [sampleBase, addr, BitVec.ofNat_add]; rfl,
      show (addr (0x5000 + i.val)).toNat = 0x5000 + i.val by
        simp only [addr, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)]
    omega

private def sampleEnv : Env := {
  base := sampleBase
  textSize := 34
  fetch := fetchAt bytes0 instrAt sampleBase
  loaded := bytesLoaded bytes0 sampleBase
  valid := True
  calleeName := fun _ => ""
  cpu := { regs := ((({} : Regs).set .rsp sampleSp).set .rdi (addr sample.op)).set .rsi (addr sample.out)
           rip := sampleBase, flags := {}, mem := sampleMem, ms := none }
  authority := ⟨fun _ => True, fun _ => True, fun _ => True⟩
  bound := 8
  entryOffset := 0
}

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  refine ⟨sampleEnv, sampleMem.read, sample, ?_, ?_⟩
  · change Entry sampleMem.read sample
    refine ⟨by decide, by unfold Fits; decide, by decide, by unfold Fits; decide,
      by unfold Apart; decide, ⟨.consolidations, ?_⟩⟩
    change readLE ((mkCodeMem sampleBase bytes0).writeN (addr 0x2000) 14 8).read 0x2000 8 = _
    rw [readLE_write8 _ 0x2000 _ (by unfold Fits; decide)]
    rfl
  · refine ⟨⟨?_, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
    · exact ⟨⟨none, .minimal, none, 0⟩, by decide, rfl, rfl, rfl⟩
    · refine ⟨trivial, sampleLoaded, rfl, by decide,
        fun _ => rfl, by decide, by decide, ?_, rfl, by decide, by decide, by decide, ?_, ?_,
        fun _ _ => ⟨trivial, trivial⟩, fun _ _ => ⟨trivial, trivial⟩, fun _ _ => trivial,
        fun _ _ => ⟨trivial, trivial⟩⟩
      · intro i hi
        match i with
        | 0 => rfl
        | 1 => rfl
        | i + 2 => change i + 2 < 2 at hi; omega
      · intro p hp
        change (p - 0x3008#64).toNat < 8 at hp
        rw [BitVec.toNat_sub, show (0x3008#64).toNat = 0x3008 from rfl] at hp
        have hp' : 0x3008 ≤ p.toNat ∧ p.toNat < 0x3010 := by have := p.isLt; omega
        refine ⟨?_, ?_, ?_⟩
        · intro hc
          change (p - sampleBase).toNat < 34 at hc
          rw [BitVec.toNat_sub, show sampleBase.toNat = 0x5000 from rfl] at hc
          have := p.isLt
          omega
        · intro h
          change 0x2000 ≤ p.toNat ∧ p.toNat < 0x2008 at h
          omega
        · intro h
          change 0x2020 ≤ p.toNat ∧ p.toNat < 0x2028 at h
          omega
      · intro p hp hc
        change 0x2020 ≤ p.toNat ∧ p.toNat < 0x2028 at hp
        change (p - sampleBase).toNat < 34 at hc
        rw [BitVec.toNat_sub, show sampleBase.toNat = 0x5000 from rfl] at hc
        have := p.isLt
        omega

end Lantern.X86_64.lantern_api_pending_kind
