import LanternProofs.ARM64.lantern_initialize_beacon_state_from_eth1_size.Finish

namespace Lantern.Proofs.ARM64.lantern_initialize_beacon_state_from_eth1_size

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Reference Lantern.Reference.GenesisSize Lantern.Proofs.GenesisSize

set_option maxHeartbeats 4000000

def Outcome (e : Env) (m : Lantern.Reference.Memory) (a : Args) (s : State) (expected : List Event) : Prop :=
  ∃ f ev, DWalk e.prog e.mkEvent 0 s f ev ∧ machine.returned e f ∧
    result m a (value f 0).toNat f.mem.read8 ∧
    (∀ q, ¬stack e q → ¬writable m a q → f.mem.read8 q = m q) ∧ ev = expected

theorem BodyState.reindex_state {e : Env} {p : Preset} {i j : Nat}
    (c : BodyState e p i) (h : i = j) : (c.reindex h).cursor.state = c.cursor.state := rfl

theorem Chunk.reindex_destination {e : Env} {p : Preset} {i j : Nat} {s : State}
    {c : BodyState e p i} {ev : List Event} (h : i = j)
    (k : Chunk e s ev c.cursor.state) : Chunk e s ev (c.reindex h).cursor.state :=
  (BodyState.reindex_state c h).symm ▸ k

theorem Outcome.prepend {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State} {events expected : List Event}
    (k : Chunk e s events t) (h : Outcome e m a t expected) : Outcome e m a s (events++expected) := by
  obtain ⟨f, ev, hr, ha, hx, hy, he⟩ := h
  exact ⟨f, events++ev, k.close hr, ha, hx, hy, congrArg (events++·) he⟩

theorem Outcome.reindex_source {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    {i j : Nat} (d : BodyState e a.preset i) (hi : i = j) {ev : List Event}
    (h : Outcome e m a (d.reindex hi).cursor.state ev) : Outcome e m a d.cursor.state ev :=
  BodyState.reindex_state d hi ▸ h

theorem overflowOutcome {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : entry m a) (c : BodyState e a.preset (failIndex a.preset))
    (h : 2^64 ≤ memorySize m a) : Outcome e m a c.cursor.state (failureEvents e a.preset) := by
  obtain ⟨f, ev, hr, hret, hmem, hst, hevents⟩ := finishFailure ha c
  have hf : ∀ q, ¬stack e q → f.mem.read8 q = m q := by
    intro q hq
    rw [hmem]
    exact (c.memory.outside q hq).trans (ha.2.memory q)
  refine ⟨f,ev,hr,hret,?_,fun q hq _ => hf q hq,hevents⟩
  rw [result_iff, hst, ite_eq_right (Nat.not_lt.mpr h)]
  refine ⟨rfl, ?_⟩
  intro i hi
  apply hf
  intro hs
  exact (ha.2.stackApart _ hs).2.2 (by
    change writable m a (BitVec.ofNat 64 (a.size+i))
    rw [BitVec.ofNat_add]
    exact outByte he hi)

theorem successOutcome {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : entry m a) (c : BodyState e a.preset (successIndex a.preset))
    (h : memorySize m a < 2^64) (ho : value c.cursor.state 21 = addr a.size)
    (hv : value c.cursor.state 24 = addr (memorySize m a)) : Outcome e m a c.cursor.state (successEvents e a) := by
  obtain ⟨f, ev, hr, hret, hmem, hst, hevents⟩ := finishSuccess ha he c _ ho hv
  have hs := he.2.2.2.2.2.1
  refine ⟨f, ev, hr, hret, ?_, ?_, hevents⟩
  · rw [result_iff, hst, ite_eq_left h]
    refine ⟨rfl, ?_⟩
    rw [HoldsU64, hmem]
    exact ⟨h, (readLE_write64 _ _ _ hs).trans (addr_exact h)⟩
  · intro q hstack hwrite
    rw [hmem]
    change (c.cursor.state.mem.write64 (addr a.size) _).read8 q = _
    rw [read8_write64_outside _ _ hs _ _ hwrite]
    exact (c.memory.outside q hstack).trans (ha.2.memory q)

def exactTotal (m : Lantern.Reference.Memory) (a : Args) :=
  afterAttestations a.preset (Counts.fromMemory m a)

theorem exactTotal_eq (m : Lantern.Reference.Memory) (a : Args) :
    exactTotal m a = memorySize m a := afterAttestations_exact _ _

def termEvents (e : Env) (p : Preset) (t : Term) (n : Nat) : List Event :=
  instructionsEvents e (t.start p) (if 2^64 ≤ n*t.stride then 3 else 6) (stackBase e)

theorem runBodyTerm {e : Env} {p : Preset} (h : Match e p) (t : Term)
    (c : BodyState e p (t.start p)) (n acc : Nat) (hn : n < 2^64) (ha : acc < 2^64)
    (hv : value c.cursor.state 9 = addr n) (hq : value c.cursor.state 24 = addr acc) :
    let total := acc+n*t.stride
    ∃ d : BodyState e p (if 2^64 ≤ total then failIndex p else t.start p+6), ∃ ev,
      Chunk e c.cursor.state ev d.cursor.state ∧ ev = termEvents e p t n ∧
      value d.cursor.state 20 = value c.cursor.state 20 ∧ value d.cursor.state 21 = value c.cursor.state 21 ∧
      (total < 2^64 → value d.cursor.state 24 = addr total) := by
  obtain ⟨q, ev, hrun, hevents, hm, hsp, hfp, hreg, htotal⟩ := replayTerm h t c.cursor n acc hn ha hv hq
  let d : BodyState e p _ :=
    ⟨q, ⟨hsp.trans c.ready.sp, fun j hj => hm.symm ▸ c.ready.saved j hj,
      fun j hj => hm.symm ▸ c.ready.mapped j hj, (hreg 18 (by decide) (by decide)
        (by decide) (by decide)).trans c.ready.platform, hfp.trans c.ready.floating⟩, hm.symm ▸ c.memory⟩
  exact ⟨d, ev, hrun, by rw [hevents, c.ready.sp]; rfl, hreg 20 (by decide) (by decide) (by decide) (by decide),
    hreg 21 (by decide) (by decide) (by decide) (by decide), htotal⟩

inductive LaterTerm where
  | votes | roots | attestations

def LaterTerm.term : LaterTerm → Term
  | .votes => .votes
  | .roots => .roots
  | .attestations => .attestations

def LaterTerm.offset : LaterTerm → Nat
  | .votes => 8
  | .roots => 48
  | .attestations => 56

def LaterTerm.from (l : LaterTerm) (p : Preset) : Nat := l.term.start p-1

def LaterTerm.prior (l : LaterTerm) (p : Preset) (x : Counts) : Nat :=
  match l with
  | .votes => afterValidators p x
  | .roots => afterVotes p x
  | .attestations => afterRoots p x

def LaterTerm.total (l : LaterTerm) (p : Preset) (x : Counts) : Nat :=
  match l with
  | .votes => afterVotes p x
  | .roots => afterRoots p x
  | .attestations => afterAttestations p x

def LaterTerm.quantity (l : LaterTerm) (x : Counts) : Nat :=
  match l with
  | .votes => x.voteRoom
  | .roots => x.rootRoom
  | .attestations => x.attestationRoom

def laterEvents (e : Env) (a : Args) (l : LaterTerm) (x : Counts) : List Event :=
  [fieldEvent e (l.from a.preset) a.room l.offset] ++ termEvents e a.preset l.term (l.quantity x)

def attestationEvents (e : Env) (a : Args) (x : Counts) : List Event :=
  laterEvents e a .attestations x ++
    if 2^64 ≤ afterAttestations a.preset x then failureEvents e a.preset else successEvents e a

def rootEvents (e : Env) (a : Args) (x : Counts) : List Event :=
  laterEvents e a .roots x ++
    if 2^64 ≤ afterRoots a.preset x then failureEvents e a.preset else attestationEvents e a x

def voteEvents (e : Env) (a : Args) (x : Counts) : List Event :=
  laterEvents e a .votes x ++
    if 2^64 ≤ afterVotes a.preset x then failureEvents e a.preset else rootEvents e a x

def validatorEvents (e : Env) (a : Args) (x : Counts) : List Event :=
  termEvents e a.preset .validators (validatorCount x) ++
    if 2^64 ≤ afterValidators a.preset x then failureEvents e a.preset else voteEvents e a x

def afterCountEvents (e : Env) (a : Args) (x : Counts) : List Event :=
  if 2^64 ≤ validatorCount x then failureEvents e a.preset else validatorEvents e a x

def expectedEvents (e : Env) (a : Args) (x : Counts) : List Event :=
  (saveEvents e 7 ++ (setupEvents e a.preset ++ countEvents e a)) ++ afterCountEvents e a x

theorem runLaterTerm {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : admitted e m a)
    (he : entry m a) (l : LaterTerm) (c : BodyState e a.preset (l.from a.preset))
    (hr : value c.cursor.state 20 = addr a.room) (ho : value c.cursor.state 21 = addr a.size)
    (hacc : value c.cursor.state 24 = addr (l.prior a.preset (Counts.fromMemory m a)))
    (hlt : l.prior a.preset (Counts.fromMemory m a) < 2^64) :
    let total := l.total a.preset (Counts.fromMemory m a)
    ∃ d : BodyState e a.preset (if 2^64 ≤ total then failIndex a.preset else l.term.start a.preset+6), ∃ ev,
      Chunk e c.cursor.state ev d.cursor.state ∧ ev = laterEvents e a l (Counts.fromMemory m a) ∧
      value d.cursor.state 20 = addr a.room ∧ value d.cursor.state 21 = addr a.size ∧
      (total < 2^64 → value d.cursor.state 24 = addr total) := by
  let x := Counts.fromMemory m a
  let base := l.prior a.preset x
  let read := u64At m (a.room+l.offset)
  have hdec (p : Preset) : l.from p < (words p).size ∧
      (instructions p)[l.from p]! = .ldr .W64 .X64 false (g 9) (.Offset (g 20) (addr l.offset)) := by
    cases l <;> cases p <;> decide
  have hbound : l.offset+8 ≤ 80 := by cases l <;> decide
  have hread := inputRead ha c.memory he.2.2.2.1 hbound (fun _ h => Or.inr h)
  have hf := c.cursor.atInstr ha.1 (hdec a.preset).1 (hdec a.preset).2
  obtain ⟨v, ev0, hv, he0, hvalue, hregs⟩ := argLoad ha.1 c 9 20 a.room l.offset read (by decide) (by decide) hr hf hread.1 hread.2
  have hidx (p : Preset) : l.from p+1 = l.term.start p := by cases l <;> cases p <;> decide
  let w := v.reindex (hidx a.preset)
  have hv' : value w.cursor.state 9 = addr read := hvalue
  have hb' : value w.cursor.state 24 = addr base := (hregs 24 (by decide)).trans hacc
  obtain ⟨d, ev1, hd, he1, hroom, hout, hval⟩ := runBodyTerm ha.1 l.term w read base (GenesisSize.u64At_lt _ _) hlt hv' hb'
  have hr' : value d.cursor.state 20 = addr a.room := (hroom.trans (hregs 20 (by decide))).trans hr
  have ho' : value d.cursor.state 21 = addr a.size := (hout.trans (hregs 21 (by decide))).trans ho
  rw [BodyState.reindex_state v (hidx a.preset)] at hd
  have hes : ev0++ev1 = laterEvents e a l x := by
    rw [he0,he1]
    cases l <;> rfl
  cases l <;> exact ⟨d, ev0++ev1, hv.append hd, hes, hr', ho', hval⟩

theorem runAttestations {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : admitted e m a)
    (he : entry m a) (c : BodyState e a.preset (LaterTerm.attestations.from a.preset))
    (hr : value c.cursor.state 20 = addr a.room) (ho : value c.cursor.state 21 = addr a.size)
    (hacc : value c.cursor.state 24 = addr (afterRoots a.preset (Counts.fromMemory m a)))
    (hlt : afterRoots a.preset (Counts.fromMemory m a) < 2^64) : Outcome e m a c.cursor.state (attestationEvents e a (Counts.fromMemory m a)) := by
  let total := exactTotal m a
  obtain ⟨d, ev, hrun, hevents, _, hout, hval⟩ := runLaterTerm ha he .attestations c hr ho hacc hlt
  change BodyState e a.preset (if 2^64 ≤ total then failIndex a.preset else Term.attestations.start a.preset+6) at d
  change Outcome e m a c.cursor.state ((laterEvents e a .attestations (Counts.fromMemory m a)) ++
    if 2^64 ≤ total then failureEvents e a.preset else successEvents e a)
  rw [← hevents]
  by_cases h : 2^64 ≤ total
  · rw [ite_eq_left h]
    let endFailure := d.reindex (ite_eq_left h)
    have hover : 2^64 ≤ memorySize m a := (exactTotal_eq m a) ▸ h
    exact Outcome.prepend hrun (Outcome.reindex_source d (ite_eq_left h)
      (overflowOutcome ha he endFailure hover))
  · rw [ite_eq_right h]
    have hfit : total < 2^64 := Nat.lt_of_not_ge h
    have hi (p : Preset) : Term.attestations.start p+6 = successIndex p := by cases p <;> decide
    have hidx : (if 2^64 ≤ total then failIndex a.preset else Term.attestations.start a.preset+6) =
        successIndex a.preset := (ite_eq_right h).trans (hi a.preset)
    let endSuccess := d.reindex hidx
    have hv : value endSuccess.cursor.state 24 = addr (memorySize m a) := by
      rw [BodyState.reindex_state d hidx, ← exactTotal_eq]
      exact hval hfit
    have ho' : value endSuccess.cursor.state 21 = addr a.size := by
      rw [BodyState.reindex_state d hidx]
      exact hout
    have htail : Outcome e m a endSuccess.cursor.state (successEvents e a) :=
      successOutcome ha he endSuccess ((exactTotal_eq m a) ▸ hfit) ho' hv
    exact @Outcome.prepend e m a c.cursor.state endSuccess.cursor.state ev (successEvents e a)
      (Chunk.reindex_destination (c := d) hidx hrun) htail

theorem runRoots {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : admitted e m a)
    (he : entry m a) (c : BodyState e a.preset (LaterTerm.roots.from a.preset))
    (hr : value c.cursor.state 20 = addr a.room) (ho : value c.cursor.state 21 = addr a.size)
    (hacc : value c.cursor.state 24 = addr (afterVotes a.preset (Counts.fromMemory m a)))
    (hlt : afterVotes a.preset (Counts.fromMemory m a) < 2^64) : Outcome e m a c.cursor.state (rootEvents e a (Counts.fromMemory m a)) := by
  let amount := afterRoots a.preset (Counts.fromMemory m a)
  obtain ⟨d, ev, hrun, hevents, hroom, hout, hval⟩ := runLaterTerm ha he .roots c hr ho hacc hlt
  change BodyState e a.preset (if 2^64 ≤ amount then failIndex a.preset else Term.roots.start a.preset+6) at d
  change Outcome e m a c.cursor.state ((laterEvents e a .roots (Counts.fromMemory m a)) ++
    if 2^64 ≤ amount then failureEvents e a.preset else attestationEvents e a (Counts.fromMemory m a))
  rw [← hevents]
  by_cases h : 2^64 ≤ amount
  · rw [ite_eq_left h]
    let endFailure := d.reindex (ite_eq_left h)
    have hb : amount ≤ exactTotal m a := guardBound a.preset (Counts.fromMemory m a) .rootTotal
    have hover : 2^64 ≤ memorySize m a := (exactTotal_eq m a) ▸ Nat.le_trans h hb
    exact Outcome.prepend hrun (Outcome.reindex_source d (ite_eq_left h)
      (overflowOutcome ha he endFailure hover))
  · rw [ite_eq_right h]
    have hfit : amount < 2^64 := Nat.lt_of_not_ge h
    have hi (p : Preset) : Term.roots.start p+6 = LaterTerm.attestations.from p := by cases p <;> decide
    have hidx : (if 2^64 ≤ amount then failIndex a.preset else Term.roots.start a.preset+6) =
        LaterTerm.attestations.from a.preset := (ite_eq_right h).trans (hi a.preset)
    let endSuccess := d.reindex hidx
    have hr' : value endSuccess.cursor.state 20 = addr a.room := by
      rw [BodyState.reindex_state d hidx]
      exact hroom
    have ho' : value endSuccess.cursor.state 21 = addr a.size := by
      rw [BodyState.reindex_state d hidx]
      exact hout
    have hv : value endSuccess.cursor.state 24 = addr amount := by
      rw [BodyState.reindex_state d hidx]
      exact hval hfit
    have htail : Outcome e m a endSuccess.cursor.state (attestationEvents e a (Counts.fromMemory m a)) :=
      runAttestations ha he endSuccess hr' ho' hv hfit
    exact @Outcome.prepend e m a c.cursor.state endSuccess.cursor.state ev (attestationEvents e a (Counts.fromMemory m a))
      (Chunk.reindex_destination (c := d) hidx hrun) htail

theorem runVotes {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : admitted e m a)
    (he : entry m a) (c : BodyState e a.preset (LaterTerm.votes.from a.preset))
    (hr : value c.cursor.state 20 = addr a.room) (ho : value c.cursor.state 21 = addr a.size)
    (hacc : value c.cursor.state 24 = addr (afterValidators a.preset (Counts.fromMemory m a)))
    (hlt : afterValidators a.preset (Counts.fromMemory m a) < 2^64) : Outcome e m a c.cursor.state (voteEvents e a (Counts.fromMemory m a)) := by
  let amount := afterVotes a.preset (Counts.fromMemory m a)
  obtain ⟨d, ev, hrun, hevents, hroom, hout, hval⟩ := runLaterTerm ha he .votes c hr ho hacc hlt
  change BodyState e a.preset (if 2^64 ≤ amount then failIndex a.preset else Term.votes.start a.preset+6) at d
  change Outcome e m a c.cursor.state ((laterEvents e a .votes (Counts.fromMemory m a)) ++
    if 2^64 ≤ amount then failureEvents e a.preset else rootEvents e a (Counts.fromMemory m a))
  rw [← hevents]
  by_cases h : 2^64 ≤ amount
  · rw [ite_eq_left h]
    let endFailure := d.reindex (ite_eq_left h)
    have hb : amount ≤ exactTotal m a := guardBound a.preset (Counts.fromMemory m a) .voteTotal
    have hover : 2^64 ≤ memorySize m a := (exactTotal_eq m a) ▸ Nat.le_trans h hb
    exact Outcome.prepend hrun (Outcome.reindex_source d (ite_eq_left h)
      (overflowOutcome ha he endFailure hover))
  · rw [ite_eq_right h]
    have hfit : amount < 2^64 := Nat.lt_of_not_ge h
    have hi (p : Preset) : Term.votes.start p+6 = LaterTerm.roots.from p := by cases p <;> decide
    have hidx : (if 2^64 ≤ amount then failIndex a.preset else Term.votes.start a.preset+6) =
        LaterTerm.roots.from a.preset := (ite_eq_right h).trans (hi a.preset)
    let endSuccess := d.reindex hidx
    have hr' : value endSuccess.cursor.state 20 = addr a.room := by
      rw [BodyState.reindex_state d hidx]
      exact hroom
    have ho' : value endSuccess.cursor.state 21 = addr a.size := by
      rw [BodyState.reindex_state d hidx]
      exact hout
    have hv : value endSuccess.cursor.state 24 = addr amount := by
      rw [BodyState.reindex_state d hidx]
      exact hval hfit
    have htail : Outcome e m a endSuccess.cursor.state (rootEvents e a (Counts.fromMemory m a)) :=
      runRoots ha he endSuccess hr' ho' hv hfit
    exact @Outcome.prepend e m a c.cursor.state endSuccess.cursor.state ev (rootEvents e a (Counts.fromMemory m a))
      (Chunk.reindex_destination (c := d) hidx hrun) htail

theorem runValidators {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : admitted e m a)
    (he : entry m a) (c : BodyState e a.preset (Term.validators.start a.preset))
    (hr : value c.cursor.state 20 = addr a.room) (ho : value c.cursor.state 21 = addr a.size)
    (hcount : value c.cursor.state 9 = addr (validatorCount (Counts.fromMemory m a)))
    (hacc : value c.cursor.state 24 = addr (fixedBytes a.preset))
    (hlt : validatorCount (Counts.fromMemory m a) < 2^64) : Outcome e m a c.cursor.state (validatorEvents e a (Counts.fromMemory m a)) := by
  let amount := afterValidators a.preset (Counts.fromMemory m a)
  obtain ⟨d, ev, hrun, hevents, hroom, hout, hval⟩ := runBodyTerm ha.1 .validators c _ _ hlt (fixedBytes_lt _)
    hcount hacc
  change BodyState e a.preset (if 2^64 ≤ amount then failIndex a.preset else Term.validators.start a.preset+6) at d
  change Outcome e m a c.cursor.state ((termEvents e a.preset .validators (validatorCount (Counts.fromMemory m a))) ++
    if 2^64 ≤ amount then failureEvents e a.preset else voteEvents e a (Counts.fromMemory m a))
  rw [← hevents]
  by_cases h : 2^64 ≤ amount
  · rw [ite_eq_left h]
    let endFailure := d.reindex (ite_eq_left h)
    have hb : amount ≤ exactTotal m a := guardBound a.preset (Counts.fromMemory m a) .validatorTotal
    have hover : 2^64 ≤ memorySize m a := (exactTotal_eq m a) ▸ Nat.le_trans h hb
    exact Outcome.prepend hrun (Outcome.reindex_source d (ite_eq_left h)
      (overflowOutcome ha he endFailure hover))
  · rw [ite_eq_right h]
    have hfit : amount < 2^64 := Nat.lt_of_not_ge h
    have hi (p : Preset) : Term.validators.start p+6 = LaterTerm.votes.from p := by cases p <;> decide
    have hidx : (if 2^64 ≤ amount then failIndex a.preset else Term.validators.start a.preset+6) =
        LaterTerm.votes.from a.preset := (ite_eq_right h).trans (hi a.preset)
    let endSuccess := d.reindex hidx
    have hr' : value endSuccess.cursor.state 20 = addr a.room := by
      rw [BodyState.reindex_state d hidx]
      exact hroom.trans hr
    have ho' : value endSuccess.cursor.state 21 = addr a.size := by
      rw [BodyState.reindex_state d hidx]
      exact hout.trans ho
    have hv : value endSuccess.cursor.state 24 = addr amount := by
      rw [BodyState.reindex_state d hidx]
      exact hval hfit
    have htail : Outcome e m a endSuccess.cursor.state (voteEvents e a (Counts.fromMemory m a)) :=
      runVotes ha he endSuccess hr' ho' hv hfit
    exact @Outcome.prepend e m a c.cursor.state endSuccess.cursor.state ev (voteEvents e a (Counts.fromMemory m a))
      (Chunk.reindex_destination (c := d) hidx hrun) htail

theorem executionExists {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : entry m a) : Outcome e m a e.state (expectedEvents e a (Counts.fromMemory m a)) := by
  let n := validatorCount (Counts.fromMemory m a)
  obtain ⟨frame⟩ := allocateFrame ha
  obtain ⟨c, ev1, hsetup, he1, hd, hr, ho, hfix⟩ := setupBody ha frame
  obtain ⟨v, ev2, hcount, he2, hx, hy, hz, ht⟩ := checkedCount ha he c hd hr ho hfix
  have tail : Outcome e m a v.cursor.state (afterCountEvents e a (Counts.fromMemory m a)) := by
    change Outcome e m a v.cursor.state (if 2^64 ≤ n then failureEvents e a.preset
      else validatorEvents e a (Counts.fromMemory m a))
    by_cases h : 2^64 ≤ n
    · conv => arg 5; rw [ite_eq_left h]
      have hb : n ≤ exactTotal m a := guardBound a.preset (Counts.fromMemory m a) .count
      have hover : 2^64 ≤ memorySize m a := (exactTotal_eq m a) ▸ Nat.le_trans h hb
      exact Outcome.reindex_source v (ite_eq_left h) (overflowOutcome ha he _ hover)
    · conv => arg 5; rw [ite_eq_right h]
      have hi : (if 2^64 ≤ n then failIndex a.preset else Term.validators.start a.preset) =
          Term.validators.start a.preset := ite_eq_right h
      let d := v.reindex hi
      rw [← BodyState.reindex_state v hi]
      apply runValidators ha he d
      · exact (BodyState.reindex_state v hi).symm ▸ hy
      · exact (BodyState.reindex_state v hi).symm ▸ hz
      · exact (BodyState.reindex_state v hi).symm ▸ hx
      · exact (BodyState.reindex_state v hi).symm ▸ ht
      · exact Nat.lt_of_not_ge h
  unfold expectedEvents
  rw [← frame.observed, ← he1, ← he2]
  exact Outcome.prepend (frame.run.append (hsetup.append hcount)) tail

end Lantern.Proofs.ARM64.lantern_initialize_beacon_state_from_eth1_size
