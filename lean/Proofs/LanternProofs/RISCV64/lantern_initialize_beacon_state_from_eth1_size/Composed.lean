import LanternProofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size.Finish
import LanternProofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size.Term

namespace Lantern.Proofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GenesisSize Lantern.Proofs.GenesisSize
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 6000000

def Outcome (e : Env) (m : Memory) (a : Args) (s : SailMachine) (c : CPU) (budget : Nat) (expected : List Event) : Prop :=
  ∃ f ev, SailWalk e.canRead s c f.sail f.cpu ev ∧ machine.returned e f ∧
    result m a (f.cpu.reg 10).toNat f.cpu.mem ∧ ev.length ≤ budget ∧
    (∀ q, ¬stack e q → ¬writable m a q → f.cpu.mem q = m q) ∧ ev = expected

theorem Outcome.prepend {e : Env} {m : Memory} {a : Args} {s t : SailMachine} {c d : CPU} {events expected : List Event}
    {k n : Nat} (h : Chunk e.canRead s c t d events) (hlen : events.length ≤ k)
    (o : Outcome e m a t d n expected) : Outcome e m a s c (k+n) (events++expected) := by
  obtain ⟨f, ev, hr, hret, hresult, hsize, hmemory, he⟩ := o
  exact ⟨f,events++ev,h.close hr,hret,hresult,by rw [List.length_append]; omega,hmemory,congrArg (events++·) he⟩

theorem Outcome.widen {e : Env} {m : Memory} {a : Args} {s : SailMachine} {c : CPU} {k n : Nat} {ev : List Event}
    (ho : Outcome e m a s c k ev) (h : k ≤ n) : Outcome e m a s c n ev := by
  obtain ⟨f,ev,hr,hret,hrs,hs,hm,he⟩ := ho
  exact ⟨f,ev,hr,hret,hrs,Nat.le_trans hs h,hm,he⟩

theorem overflowOutcome {e : Env} {m : Memory} {a : Args} (ha : admitted e m a) (he : entry m a)
    (s : BodyState e a.preset (overflowOffset a.preset)) (h : 2^64 ≤ memorySize m a) :
    Outcome e m a s.cursor.sail s.cursor.cpu 16 (failureEvents e a.preset) := by
  obtain ⟨f,ev,hr,hret,hmem,hstatus,hlen⟩ := finishFailure ha s
  have hm (q : Address) (hn : ¬stack e q) : f.cpu.mem q = m q := by
    rw [hmem]
    exact (s.outside q hn).trans (ha.2.memory q)
  refine ⟨f,ev,hr,hret,?_,by rw [hlen]; change 14 ≤ 16; decide,fun q hn _ => hm q hn,hlen⟩
  rw [result_iff, hstatus, ite_eq_right (Nat.not_lt.mpr h)]
  refine ⟨rfl, ?_⟩
  intro j hj
  apply hm
  intro hs
  apply (ha.2.stackApart _ hs).2.2
  have hf := he.2.2.2.2.2.1
  unfold writable Within
  unfold Fits at hf
  rw [addrExact (by omega)]
  omega

theorem successOutcome {e : Env} {m : Memory} {a : Args} (ha : admitted e m a) (he : entry m a)
    (s : BodyState e a.preset (successOffset a.preset)) (h : memorySize m a < 2^64)
    (ho : s.cursor.cpu.reg 19 = addr a.size) (ht : s.cursor.cpu.reg 22 = addr (memorySize m a)) :
    Outcome e m a s.cursor.sail s.cursor.cpu 16 (successEvents e a) := by
  obtain ⟨f,ev,hr,hret,hmem,hstatus,hlen⟩ := finishSuccess ha he s _ ho ht
  have hf := he.2.2.2.2.2.1
  refine ⟨f,ev,hr,hret,?_,by rw [hlen]; change 16 ≤ 16; decide,?_,hlen⟩
  · rw [result_iff, hstatus, ite_eq_left h]
    refine ⟨rfl,h,?_⟩
    rw [hmem, u64At_store64Mem _ _ _ hf, addrExact h]
  · intro q hs hw
    rw [hmem, store64Mem_outside _ _ _ hf _ hw]
    exact (s.outside q hs).trans (ha.2.memory q)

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

def LaterTerm.from (l : LaterTerm) (p : Preset) : Nat := bodyOffset p (l.term.start-4)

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

def LaterTerm.readRow (l : LaterTerm) (p : Preset) :
    RegisterRow p (l.from p) (bodyOffset p l.term.start) (load64 6 18 (BitVec.ofNat 12 l.offset)) 4 := by
  cases l
  · exact ⟨standard (bodyOffset p 76) 0x00893303 (load64 6 18 8), coreRow p 11 (by decide),
      rfl,rfl,rfl,bodyAdvance p 76 4 (by decide)⟩
  · exact ⟨standard (bodyOffset p 106) 0x03093303 (load64 6 18 48), coreRow p 19 (by decide),
      rfl,rfl,rfl,bodyAdvance p 106 4 (by decide)⟩
  · exact ⟨standard (bodyOffset p 136) 0x03893303 (load64 6 18 56), coreRow p 27 (by decide),
      rfl,rfl,rfl,bodyAdvance p 136 4 (by decide)⟩

theorem termLength (x y : Nat) : (if 2^64 ≤ x then 3 else if 2^64 ≤ y then 6 else 7) ≤ 7 := by
  split
  · decide
  · split <;> decide

def LaterTerm.quantity (l : LaterTerm) (x : Counts) : Nat :=
  match l with
  | .votes => x.voteRoom
  | .roots => x.rootRoom
  | .attestations => x.attestationRoom

def termCount (t : Term) (n total : Nat) : Nat :=
  if 2^64 ≤ n*t.stride then 3 else if 2^64 ≤ total then 6 else 7

def laterEvents (e : Env) (a : Args) (l : LaterTerm) (x : Counts) : List Event :=
  [fieldEvent e (l.from a.preset) (a.room+l.offset)] ++
    termEvents e a.preset l.term (termCount l.term (l.quantity x) (l.total a.preset x))

def attestationEvents (e : Env) (a : Args) (x : Counts) : List Event :=
  laterEvents e a .attestations x ++
    if 2^64 ≤ afterAttestations a.preset x then failureEvents e a.preset else successEvents e a

def rootEvents (e : Env) (a : Args) (x : Counts) : List Event :=
  laterEvents e a .roots x ++
    if 2^64 ≤ afterRoots a.preset x then failureEvents e a.preset else attestationEvents e a x

def voteEvents (e : Env) (a : Args) (x : Counts) : List Event :=
  laterEvents e a .votes x ++
    if 2^64 ≤ afterVotes a.preset x then failureEvents e a.preset else rootEvents e a x

def validatorTermEvents (e : Env) (a : Args) (x : Counts) : List Event :=
  termEvents e a.preset .validators
    (termCount .validators (validatorCount x) (afterValidators a.preset x))

def validatorEvents (e : Env) (a : Args) (x : Counts) : List Event :=
  validatorTermEvents e a x ++
    if 2^64 ≤ afterValidators a.preset x then failureEvents e a.preset else voteEvents e a x

def afterCountEvents (e : Env) (a : Args) (x : Counts) : List Event :=
  if 2^64 ≤ validatorCount x then failureEvents e a.preset else validatorEvents e a x

def expectedEvents (e : Env) (a : Args) (x : Counts) : List Event :=
  (prologueEvents e 11 ++ setupEvents e a.preset ++ countEvents e a) ++ afterCountEvents e a x

theorem laterRun {e : Env} {m : Memory} {a : Args} (ha : admitted e m a) (he : entry m a)
    (l : LaterTerm) (s : BodyState e a.preset (l.from a.preset))
    (hr : s.cursor.cpu.reg 18 = addr a.room) (ho : s.cursor.cpu.reg 19 = addr a.size)
    (ht : s.cursor.cpu.reg 22 = addr (l.prior a.preset (Counts.fromMemory m a)))
    (hlt : l.prior a.preset (Counts.fromMemory m a) < 2^64) :
    let total := l.total a.preset (Counts.fromMemory m a)
    ∃ d : BodyState e a.preset (if 2^64 ≤ total then overflowOffset a.preset else bodyOffset a.preset (l.term.start+26)),
      ∃ ev, Chunk e.canRead s.cursor.sail s.cursor.cpu d.cursor.sail d.cursor.cpu ev ∧ ev.length ≤ 8 ∧ ev = laterEvents e a l (Counts.fromMemory m a) ∧
        d.cursor.cpu.reg 18 = addr a.room ∧ d.cursor.cpu.reg 19 = addr a.size ∧
        (total < 2^64 → d.cursor.cpu.reg 22 = addr total) := by
  let off := l.offset
  have hf : off+8 ≤ 80 := by cases l <;> decide
  have hal : off % 8 = 0 := by cases l <;> decide
  have hi : (BitVec.ofNat 12 off).signExtend 64 = addr off := by cases l <;> decide
  have hp := roomFieldFits he hf
  have haddr : s.cursor.cpu.reg 18 + (BitVec.ofNat 12 off).signExtend 64 = addr (a.room+off) := by
    rw [hr,hi]
    exact (BitVec.ofNat_add _ _).symm
  obtain ⟨c,ev0,h0,hlen0,hv,hregs⟩ := readField ha s (l.readRow a.preset) hp.1
    (roomFieldAligned he hal) hp.2 (by unfold workingReg keptReg; decide) (by decide) haddr
  obtain ⟨d,ev1,h1,hlen1,hr1,ho1,ht1⟩ := l.term.replay c _ _
    (GenesisSize.u64At_lt _ _) hlt hv ((hregs 22 (by decide)).trans ht)
  have hh : ev1.length ≤ 7 := by
    rw [hlen1]
    simp only [termEvents, List.length_map, List.length_range]
    exact termLength _ _
  have hlen : (ev0++ev1).length ≤ 8 := by rw [List.length_append,hlen0]; simp only [List.length_singleton]; omega
  have hes : ev0++ev1 = laterEvents e a l (Counts.fromMemory m a) := by
    rw [hlen0, hlen1]
    cases l <;> rfl
  cases l <;> exact ⟨d,ev0++ev1,h0.append h1,hlen,hes,hr1.trans ((hregs 18 (by decide)).trans hr),
    ho1.trans ((hregs 19 (by decide)).trans ho),ht1⟩

theorem exactFinal (m : Memory) (a : Args) :
    afterAttestations a.preset (Counts.fromMemory m a) = memorySize m a := afterAttestations_exact _ _

theorem BodyState.reindex_cpu {e : Env} {p : Preset} {i j : Nat} (s : BodyState e p i) (h : i = j) :
    (s.reindex h).cursor.cpu = s.cursor.cpu := rfl

theorem BodyState.reindex_sail {e : Env} {p : Preset} {i j : Nat} (s : BodyState e p i) (h : i = j) :
    (s.reindex h).cursor.sail = s.cursor.sail := rfl

theorem Outcome.reindex_source {e : Env} {m : Memory} {a : Args} {i j n : Nat} {ev : List Event}
    (s : BodyState e a.preset i) (h : i = j)
    (k : Outcome e m a (s.reindex h).cursor.sail (s.reindex h).cursor.cpu n ev) :
    Outcome e m a s.cursor.sail s.cursor.cpu n ev := by
  rw [BodyState.reindex_sail, BodyState.reindex_cpu] at k
  exact k

theorem runAttestations {e : Env} {m : Memory} {a : Args} (ha : admitted e m a) (he : entry m a)
    (s : BodyState e a.preset (LaterTerm.attestations.from a.preset))
    (hr : s.cursor.cpu.reg 18 = addr a.room) (ho : s.cursor.cpu.reg 19 = addr a.size)
    (ht : s.cursor.cpu.reg 22 = addr (afterRoots a.preset (Counts.fromMemory m a)))
    (hf : afterRoots a.preset (Counts.fromMemory m a) < 2^64) :
    Outcome e m a s.cursor.sail s.cursor.cpu 24 (attestationEvents e a (Counts.fromMemory m a)) := by
  let amount := afterAttestations a.preset (Counts.fromMemory m a)
  obtain ⟨c,ev,hc,hlen,hseen,_,hout,htotal⟩ := laterRun ha he .attestations s hr ho ht hf
  change Outcome e m a s.cursor.sail s.cursor.cpu 24 ((laterEvents e a .attestations (Counts.fromMemory m a)) ++
    if 2^64 ≤ amount then failureEvents e a.preset else successEvents e a)
  rw [← hseen]
  apply Outcome.prepend (n := 16) hc hlen
  change BodyState e a.preset (if 2^64 ≤ amount then overflowOffset a.preset else successOffset a.preset) at c
  by_cases hg : 2^64 ≤ amount
  · conv => arg 7; rw [ite_eq_left hg]
    exact Outcome.reindex_source c (ite_eq_left hg) (overflowOutcome ha he _ (exactFinal m a ▸ hg))
  · conv => arg 7; rw [ite_eq_right hg]
    have hfit := Nat.lt_of_not_ge hg
    have hi : (if 2^64 ≤ amount then overflowOffset a.preset else successOffset a.preset) =
         successOffset a.preset := ite_eq_right hg
    apply Outcome.reindex_source c hi
    apply successOutcome ha he (c.reindex hi) (exactFinal m a ▸ hfit)
    · rw [BodyState.reindex_cpu]
      exact hout
    · rw [BodyState.reindex_cpu, ← exactFinal]
      exact htotal hfit

theorem runRoots {e : Env} {m : Memory} {a : Args} (ha : admitted e m a) (he : entry m a)
    (s : BodyState e a.preset (LaterTerm.roots.from a.preset))
    (hr : s.cursor.cpu.reg 18 = addr a.room) (ho : s.cursor.cpu.reg 19 = addr a.size)
    (ht : s.cursor.cpu.reg 22 = addr (afterVotes a.preset (Counts.fromMemory m a)))
    (hf : afterVotes a.preset (Counts.fromMemory m a) < 2^64) :
    Outcome e m a s.cursor.sail s.cursor.cpu 32 (rootEvents e a (Counts.fromMemory m a)) := by
  let amount := afterRoots a.preset (Counts.fromMemory m a)
  obtain ⟨c,ev,hc,hlen,hseen,hroom,hout,htotal⟩ := laterRun ha he .roots s hr ho ht hf
  change Outcome e m a s.cursor.sail s.cursor.cpu 32 ((laterEvents e a .roots (Counts.fromMemory m a)) ++
    if 2^64 ≤ amount then failureEvents e a.preset else attestationEvents e a (Counts.fromMemory m a))
  rw [← hseen]
  apply Outcome.prepend (n := 24) hc hlen
  change BodyState e a.preset (if 2^64 ≤ amount then overflowOffset a.preset else LaterTerm.attestations.from a.preset) at c
  by_cases hg : 2^64 ≤ amount
  · conv => arg 7; rw [ite_eq_left hg]
    have hb : amount ≤ memorySize m a := by
      rw [← exactFinal]
      exact guardBound a.preset (Counts.fromMemory m a) .rootTotal
    have hx := overflowOutcome ha he (c.reindex (ite_eq_left hg)) (Nat.le_trans hg hb)
    exact Outcome.reindex_source c (ite_eq_left hg) (hx.widen (by decide))
  · conv => arg 7; rw [ite_eq_right hg]
    have hfit := Nat.lt_of_not_ge hg
    have hi : (if 2^64 ≤ amount then overflowOffset a.preset else LaterTerm.attestations.from a.preset) =
        LaterTerm.attestations.from a.preset := ite_eq_right hg
    let d := c.reindex hi
    have hroom' : d.cursor.cpu.reg 18 = addr a.room := by rw [BodyState.reindex_cpu]; exact hroom
    have hout' : d.cursor.cpu.reg 19 = addr a.size := by rw [BodyState.reindex_cpu]; exact hout
    have ht' : d.cursor.cpu.reg 22 = addr amount := by rw [BodyState.reindex_cpu]; exact htotal hfit
    exact Outcome.reindex_source c hi (runAttestations ha he d hroom' hout' ht' hfit)

theorem runVotes {e : Env} {m : Memory} {a : Args} (ha : admitted e m a) (he : entry m a)
    (s : BodyState e a.preset (LaterTerm.votes.from a.preset))
    (hr : s.cursor.cpu.reg 18 = addr a.room) (ho : s.cursor.cpu.reg 19 = addr a.size)
    (ht : s.cursor.cpu.reg 22 = addr (afterValidators a.preset (Counts.fromMemory m a)))
    (hf : afterValidators a.preset (Counts.fromMemory m a) < 2^64) :
    Outcome e m a s.cursor.sail s.cursor.cpu 40 (voteEvents e a (Counts.fromMemory m a)) := by
  let amount := afterVotes a.preset (Counts.fromMemory m a)
  obtain ⟨c,ev,hc,hlen,hseen,hroom,hout,htotal⟩ := laterRun ha he .votes s hr ho ht hf
  change Outcome e m a s.cursor.sail s.cursor.cpu 40 ((laterEvents e a .votes (Counts.fromMemory m a)) ++
    if 2^64 ≤ amount then failureEvents e a.preset else rootEvents e a (Counts.fromMemory m a))
  rw [← hseen]
  apply Outcome.prepend (n := 32) hc hlen
  change BodyState e a.preset (if 2^64 ≤ amount then overflowOffset a.preset else LaterTerm.roots.from a.preset) at c
  by_cases hg : 2^64 ≤ amount
  · conv => arg 7; rw [ite_eq_left hg]
    have hb : amount ≤ memorySize m a := by
      rw [← exactFinal]
      exact guardBound a.preset (Counts.fromMemory m a) .voteTotal
    have hx := overflowOutcome ha he (c.reindex (ite_eq_left hg)) (Nat.le_trans hg hb)
    exact Outcome.reindex_source c (ite_eq_left hg) (hx.widen (by decide))
  · conv => arg 7; rw [ite_eq_right hg]
    have hfit := Nat.lt_of_not_ge hg
    have hi : (if 2^64 ≤ amount then overflowOffset a.preset else LaterTerm.roots.from a.preset) =
        LaterTerm.roots.from a.preset := ite_eq_right hg
    let d := c.reindex hi
    have hroom' : d.cursor.cpu.reg 18 = addr a.room := by rw [BodyState.reindex_cpu]; exact hroom
    have hout' : d.cursor.cpu.reg 19 = addr a.size := by rw [BodyState.reindex_cpu]; exact hout
    have ht' : d.cursor.cpu.reg 22 = addr amount := by rw [BodyState.reindex_cpu]; exact htotal hfit
    exact Outcome.reindex_source c hi (runRoots ha he d hroom' hout' ht' hfit)


theorem runValidators {e : Env} {m : Memory} {a : Args} (ha : admitted e m a) (he : entry m a)
    (s : BodyState e a.preset (bodyOffset a.preset Term.validators.start))
    (hr : s.cursor.cpu.reg 18 = addr a.room) (ho : s.cursor.cpu.reg 19 = addr a.size)
    (hn : s.cursor.cpu.reg 6 = addr (validatorCount (Counts.fromMemory m a)))
    (ht : s.cursor.cpu.reg 22 = addr (fixedBytes a.preset))
    (hf : validatorCount (Counts.fromMemory m a) < 2^64) :
    Outcome e m a s.cursor.sail s.cursor.cpu 47 (validatorEvents e a (Counts.fromMemory m a)) := by
  let amount := afterValidators a.preset (Counts.fromMemory m a)
  obtain ⟨c,ev,hc,hlen,hroom,hout,htotal⟩ := Term.validators.replay s _ _ hf (fixedBytes_lt _) hn ht
  have hlen' : ev.length ≤ 7 := by
    rw [hlen]
    simp only [termEvents, List.length_map, List.length_range]
    exact termLength _ _
  have hseen : ev = validatorTermEvents e a (Counts.fromMemory m a) := hlen
  change Outcome e m a s.cursor.sail s.cursor.cpu 47 ((validatorTermEvents e a (Counts.fromMemory m a)) ++
    if 2^64 ≤ amount then failureEvents e a.preset else voteEvents e a (Counts.fromMemory m a))
  rw [← hseen]
  apply Outcome.prepend (n := 40) hc hlen'
  change BodyState e a.preset (if 2^64 ≤ amount then overflowOffset a.preset else LaterTerm.votes.from a.preset) at c
  by_cases hg : 2^64 ≤ amount
  · conv => arg 7; rw [ite_eq_left hg]
    have hb : amount ≤ memorySize m a := by
      rw [← exactFinal]
      exact guardBound a.preset (Counts.fromMemory m a) .validatorTotal
    have hx := overflowOutcome ha he (c.reindex (ite_eq_left hg)) (Nat.le_trans hg hb)
    exact Outcome.reindex_source c (ite_eq_left hg) (hx.widen (by decide))
  · conv => arg 7; rw [ite_eq_right hg]
    have hfit := Nat.lt_of_not_ge hg
    have hi : (if 2^64 ≤ amount then overflowOffset a.preset else LaterTerm.votes.from a.preset) =
        LaterTerm.votes.from a.preset := ite_eq_right hg
    let d := c.reindex hi
    have hroom' : d.cursor.cpu.reg 18 = addr a.room := by rw [BodyState.reindex_cpu]; exact hroom.trans hr
    have hout' : d.cursor.cpu.reg 19 = addr a.size := by rw [BodyState.reindex_cpu]; exact hout.trans ho
    have ht' : d.cursor.cpu.reg 22 = addr amount := by rw [BodyState.reindex_cpu]; exact htotal hfit
    exact Outcome.reindex_source c hi (runVotes ha he d hroom' hout' ht' hfit)

theorem executionExists {e : Env} {m : Memory} {a : Args} (ha : admitted e m a) (he : entry m a) :
    Outcome e m a e.sail e.cpu 67 (expectedEvents e a (Counts.fromMemory m a)) := by
  let count := validatorCount (Counts.fromMemory m a)
  obtain ⟨f⟩ := saveSlots ha 11 (by decide)
  obtain ⟨s, ev0, h0, hlen0, hd, hroom, hout, hfixed⟩ := setupInput ha f
  obtain ⟨c, ev1, h1, hlen1, hn, hr, ho, ht⟩ := checkedCount ha he s hd hroom hout hfixed
  have hfirst : (f.events++ev0++ev1).length ≤ 20 := by
    rw [f.seen,hlen0,hlen1]; change 20 ≤ 20; decide
  unfold expectedEvents
  rw [← f.seen, ← hlen0, ← hlen1]
  apply Outcome.prepend (n := 47) ((f.run.append h0).append h1) hfirst
  change BodyState e a.preset (if 2^64 ≤ count then overflowOffset a.preset else bodyOffset a.preset Term.validators.start) at c
  change Outcome e m a c.cursor.sail c.cursor.cpu 47 (if 2^64 ≤ count then failureEvents e a.preset
    else validatorEvents e a (Counts.fromMemory m a))
  by_cases hg : 2^64 ≤ count
  · conv => arg 7; rw [ite_eq_left hg]
    have hb : count ≤ memorySize m a := by
      rw [← exactFinal]
      exact guardBound a.preset (Counts.fromMemory m a) .count
    have hx := overflowOutcome ha he (c.reindex (ite_eq_left hg)) (Nat.le_trans hg hb)
    exact Outcome.reindex_source c (ite_eq_left hg) (hx.widen (by decide))
  · conv => arg 7; rw [ite_eq_right hg]
    have hfit := Nat.lt_of_not_ge hg
    have hi : (if 2^64 ≤ count then overflowOffset a.preset else bodyOffset a.preset Term.validators.start) =
        bodyOffset a.preset Term.validators.start := ite_eq_right hg
    let d := c.reindex hi
    have hroom' : d.cursor.cpu.reg 18 = addr a.room := by rw [BodyState.reindex_cpu]; exact hr
    have hout' : d.cursor.cpu.reg 19 = addr a.size := by rw [BodyState.reindex_cpu]; exact ho
    have ht' : d.cursor.cpu.reg 22 = addr (fixedBytes a.preset) := by rw [BodyState.reindex_cpu]; exact ht
    have hn' : d.cursor.cpu.reg 6 = addr count := by rw [BodyState.reindex_cpu]; exact hn
    exact Outcome.reindex_source c hi (runValidators ha he d hroom' hout' hn' ht' hfit)

end Lantern.Proofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size
