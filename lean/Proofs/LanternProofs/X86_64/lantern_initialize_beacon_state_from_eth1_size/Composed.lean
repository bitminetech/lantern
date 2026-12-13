import LanternProofs.X86_64.lantern_initialize_beacon_state_from_eth1_size.Finish

namespace Lantern.Proofs.X86_64.lantern_initialize_beacon_state_from_eth1_size

open X86 Lantern.Reference Lantern.Models Lantern.Models.X86_64
open Lantern.Reference.GenesisSize Lantern.Proofs.GenesisSize
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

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

abbrev LaterTerm.load (l : LaterTerm) : Instr := move64 .rax (deref .rbp (addr l.offset)) 4

def LaterTerm.path (l : LaterTerm) (e : Env) : List (Val × Instr) :=
  [(e.base + addr (l.term.start - 4), l.load)]

def LaterTerm.observations (l : LaterTerm) (a : Args) : List Observation :=
  [(112,[⟨false,addr (a.room+l.offset),8⟩])]

theorem replayRead {e : Env} {m : Memory} {a : Args} {s : Cpu}
    (ha : admitted e m a) (he : entry m a) (h : FrameReady e s) (l : LaterTerm)
    (c : Cursor e a.preset s (l.term.start - 4)) (haddr : c.state.regs.get .rbp = addr a.room) :
    ∃ q : Cursor e a.preset s l.term.start,
      Traced e c.state (l.path e) q.state (l.observations a) ∧ q.state.regs.get .rax = addr (u64At m (a.room+l.offset)) ∧
      q.state.regs.get .rbp = c.state.regs.get .rbp ∧ q.state.regs.get .r12 = c.state.regs.get .r12 ∧
      q.state.regs.get .r15 = c.state.regs.get .r15 := by
  have hf : instrAt a.preset (l.term.start - 4) = some l.load := by cases l <;> cases a.preset <;> decide
  have hfit : (l.term.start - 4) + l.load.len ≤ 136 := by cases l <;> decide
  have hbounds : l.offset + 8 ≤ 80 := by cases l <;> decide
  have hroom := readRoomFits he hbounds
  have hread := readCursor ha h c hroom.1 hroom.2
  have hs : step l.load c.state =
      next (put c.state .rax (addr (u64At m (a.room + l.offset)))) 4 := by
    rw [nextStepRead c.state _ _ _ _ c.live, haddr, addrPlus, hread]
  obtain ⟨r, hr⟩ := retireWriteReg ha.1 c hf hfit .rax _ (by decide) hs
  have hp : l.term.start - 4 + 4 = l.term.start := by cases l <;> decide
  have haccess : accessOf l.load c.state = [⟨false,addr (a.room+l.offset),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,Ea.addr,Ea.offset,haddr,addrPlus]
  refine ⟨r.next.reindex hp, r.traced h haccess, ?_, ?_, ?_, ?_⟩
  all_goals dsimp only [Cursor.reindex]
  · rw [hr]
    change (c.state.regs.set .rax _).get .rax = _
    exact regs_set_same _ _ _
  · rw [hr]
    exact regs_set_ne _ .rax .rbp (by decide) _
  · rw [hr]
    exact regs_set_ne _ .rax .r12 (by decide) _
  · rw [hr]
    exact regs_set_ne _ .rax .r15 (by decide) _

theorem replayLater {e : Env} {m : Memory} {a : Args} {s : Cpu}
    (ha : admitted e m a) (he : entry m a) (h : FrameReady e s) (l : LaterTerm)
    (c : Cursor e a.preset s (l.term.start - 4)) (total : Nat) (ht : total < 2 ^ 64)
    (hr : c.state.regs.get .rbp = addr a.room) (ha' : c.state.regs.get .r15 = addr total) :
    let product := u64At m (a.room+l.offset) * l.term.stride
    let sum := total + product
    ∃ v : Cursor e a.preset s (if 2 ^ 64 ≤ sum then 116 else l.term.start + 15),
      Traced e c.state (l.path e ++ l.term.steps e (decide (2 ^ 64 ≤ product))) v.state
        (l.observations a ++ termObservations (decide (2 ^ 64 ≤ product))) ∧
      (sum < 2 ^ 64 → v.state.regs.get .r15 = addr sum) ∧
      v.state.regs.get .rbp = c.state.regs.get .rbp ∧ v.state.regs.get .r12 = c.state.regs.get .r12 := by
  obtain ⟨q, hread, hqx, hqr, hqo, hqa⟩ := replayRead ha he h l c hr
  have ht0 := hqa.trans ha'
  obtain ⟨v, hrun, hacc, hmem, hout⟩ := replayTerm ha.1 h l.term q _ total
    (GenesisSize.u64At_lt _ _) ht hqx ht0
  exact ⟨v, hread.append hrun, hacc, hmem.trans hqr, hout.trans hqo⟩

def productPath (e : Env) (x : Counts) (t : Term) : List (Val × Instr) :=
  match t with
  | .validators => t.steps e (decide (2 ^ 64 ≤ validatorBytes x))
  | .votes => (LaterTerm.votes.path e) ++ t.steps e (decide (2 ^ 64 ≤ voteBytes x))
  | .roots => (LaterTerm.roots.path e) ++ t.steps e (decide (2 ^ 64 ≤ rootBytes x))
  | .attestations => (LaterTerm.attestations.path e) ++ t.steps e (decide (2 ^ 64 ≤ attestationBytes x))

def expectedPath (e : Env) (p : Preset) (x : Counts) : List (Val × Instr) :=
  (prologuePath e 6 ++ [(e.base + 10, reserve)]) ++ inputPath e p ++
    if 2 ^ 64 ≤ validatorCount x then tailPath e false else
      productPath e x .validators ++
      if 2 ^ 64 ≤ afterValidators p x then tailPath e false else
        productPath e x .votes ++
        if 2 ^ 64 ≤ afterVotes p x then tailPath e false else
          productPath e x .roots ++
          if 2 ^ 64 ≤ afterRoots p x then tailPath e false else
            productPath e x .attestations ++ tailPath e (decide (afterAttestations p x < 2 ^ 64))


def productObservations (a : Args) (x : Counts) (t : Term) : List Observation :=
  match t with
  | .validators => termObservations (decide (2^64 ≤ validatorBytes x))
  | .votes => LaterTerm.votes.observations a ++ termObservations (decide (2^64 ≤ voteBytes x))
  | .roots => LaterTerm.roots.observations a ++ termObservations (decide (2^64 ≤ rootBytes x))
  | .attestations => LaterTerm.attestations.observations a ++ termObservations (decide (2^64 ≤ attestationBytes x))

def afterAttestationObservations (e : Env) (a : Args) (x : Counts) : List Observation :=
  productObservations a x .attestations ++ tailObservations e a (decide (afterAttestations a.preset x < 2^64))

def afterRootObservations (e : Env) (a : Args) (x : Counts) : List Observation :=
  productObservations a x .roots ++
    if 2^64 ≤ afterRoots a.preset x then tailObservations e a false else afterAttestationObservations e a x

def afterVoteObservations (e : Env) (a : Args) (x : Counts) : List Observation :=
  productObservations a x .votes ++
    if 2^64 ≤ afterVotes a.preset x then tailObservations e a false else afterRootObservations e a x

def afterValidatorObservations (e : Env) (a : Args) (x : Counts) : List Observation :=
  productObservations a x .validators ++
    if 2^64 ≤ afterValidators a.preset x then tailObservations e a false else afterVoteObservations e a x

def afterCountObservations (e : Env) (a : Args) (x : Counts) : List Observation :=
  if 2^64 ≤ validatorCount x then tailObservations e a false else afterValidatorObservations e a x

def expectedObservations (e : Env) (a : Args) (x : Counts) : List Observation :=
  (prologueObservations e ++ inputObservations a) ++ afterCountObservations e a x

theorem Cursor.reindex_state {e : Env} {p : Preset} {s : Cpu} {i j : Nat}
    (c : Cursor e p s i) (h : i = j) : (c.reindex h).state = c.state := rfl

theorem Traced.reindex_destination {e : Env} {p : Preset} {s t : Cpu} {i j : Nat}
    {c : Cursor e p s i} {path : List (Val × Instr)} {ev : List Observation} (h : i = j)
    (run : Traced e t path c.state ev) : Traced e t path (c.reindex h).state ev :=
  (Cursor.reindex_state c h).symm ▸ run

def SuffixOutcome (e : Env) (a : Args) (start frame : Cpu) (bytes : Nat)
    (path : List (Val × Instr)) (events : List Observation) : Prop :=
  ∃ f, Traced e start path f events ∧ machine.returned e f ∧
    f.mem = finalSizeMem frame a (if bytes < 2^64 then some bytes else none) ∧
    f.regs.get .rax = (if bytes < 2^64 then 0 else 4)

theorem SuffixOutcome.prepend {e : Env} {a : Args} {s t f : Cpu} {bytes : Nat}
    {x y : List (Val × Instr)} {ev₀ ev₁ : List Observation} (h : SuffixOutcome e a t f bytes y ev₁)
    (k : Traced e s x t ev₀) : SuffixOutcome e a s f bytes (x ++ y) (ev₀ ++ ev₁) := by
  obtain ⟨u, hu, hr, hm, hs⟩ := h
  exact ⟨u, k.append hu, hr, hm, hs⟩

def LaterTerm.result (l : LaterTerm) (p : Preset) (x : Counts) : Nat :=
  match l with
  | .votes => afterVotes p x
  | .roots => afterRoots p x
  | .attestations => afterAttestations p x

def LaterTerm.prior (l : LaterTerm) (p : Preset) (x : Counts) : Nat :=
  match l with
  | .votes => afterValidators p x
  | .roots => afterVotes p x
  | .attestations => afterRoots p x

def tailAttestations (e : Env) (p : Preset) (x : Counts) : List (Val × Instr) :=
  productPath e x .attestations ++ tailPath e (decide (afterAttestations p x < 2^64))

def tailRoots (e : Env) (p : Preset) (x : Counts) : List (Val × Instr) :=
  productPath e x .roots ++
    if 2^64 ≤ afterRoots p x then tailPath e false else tailAttestations e p x

def LaterTerm.suffix (l : LaterTerm) (e : Env) (p : Preset) (x : Counts) : List (Val × Instr) :=
  match l with
  | .votes => productPath e x .votes ++
      if 2^64 ≤ afterVotes p x then tailPath e false else tailRoots e p x
  | .roots => tailRoots e p x
  | .attestations => tailAttestations e p x

theorem failureOutcome {e : Env} {m : Memory} {a : Args} {s : Cpu} {bytes : Nat}
    (ha : admitted e m a) (hs : FrameReady e s) (c : Cursor e a.preset s 116)
    (hb : 2^64 ≤ bytes) : SuffixOutcome e a c.state s bytes (tailPath e false) (tailObservations e a false) := by
  obtain ⟨f, hr, ht, hm, hst⟩ := finishFailure ha hs c
  refine ⟨f, hr, ht, ?_, ?_⟩
  · rw [ite_eq_right (Nat.not_lt.mpr hb)]
    exact hm
  · rw [ite_eq_right (Nat.not_lt.mpr hb)]
    exact hst

theorem laterRun {e : Env} {m : Memory} {a : Args} {f : Cpu}
    (ha : admitted e m a) (he : entry m a) (hf : FrameReady e f) (l : LaterTerm)
    (c : Cursor e a.preset f (l.term.start - 4))
    (hlt : l.prior a.preset (Counts.fromMemory m a) < 2^64)
    (hr : c.state.regs.get .rbp = addr a.room) (ho : c.state.regs.get .r12 = addr a.size)
    (ht : c.state.regs.get .r15 = addr (l.prior a.preset (Counts.fromMemory m a))) :
    let x := Counts.fromMemory m a
    let amount := l.result a.preset x
    ∃ d : Cursor e a.preset f (if 2^64 ≤ amount then 116 else l.term.start+15),
      Traced e c.state (productPath e x l.term) d.state (productObservations a x l.term) ∧
      (amount < 2^64 → d.state.regs.get .r15 = addr amount) ∧
      d.state.regs.get .rbp = addr a.room ∧ d.state.regs.get .r12 = addr a.size := by
  obtain ⟨v, hv, hv0, hv1, hv2⟩ := replayLater ha he hf l c _ hlt hr ht
  cases l <;> exact ⟨v, hv, hv0, hv1.trans hr, hv2.trans ho⟩

theorem nextBound (p : Preset) (x : Counts) (l : LaterTerm) :
    l.result p x ≤ afterAttestations p x := by
  cases l with
  | votes => exact guardBound p x .voteTotal
  | roots => exact guardBound p x .rootTotal
  | attestations => exact Nat.le_refl _

theorem runAttestations {e : Env} {m : Memory} {a : Args} {f : Cpu}
    (ha : admitted e m a) (he : entry m a) (hf : FrameReady e f)
    (c : Cursor e a.preset f 89)
    (hlt : afterRoots a.preset (Counts.fromMemory m a) < 2^64)
    (hr : c.state.regs.get .rbp = addr a.room) (ho : c.state.regs.get .r12 = addr a.size)
    (ht : c.state.regs.get .r15 = addr (afterRoots a.preset (Counts.fromMemory m a))) :
    let x := Counts.fromMemory m a
    SuffixOutcome e a c.state f (afterAttestations a.preset x) (LaterTerm.attestations.suffix e a.preset x) (afterAttestationObservations e a x) := by
  let x := Counts.fromMemory m a
  let bytes := afterAttestations a.preset x
  obtain ⟨v, hv, hvalue, _, hout⟩ := laterRun ha he hf .attestations c hlt hr ho ht
  change Cursor e a.preset f (if 2^64 ≤ bytes then 116 else 108) at v
  change SuffixOutcome e a c.state f bytes (productPath e x .attestations ++ tailPath e (decide (bytes < 2^64)))
    (productObservations a x .attestations ++ tailObservations e a (decide (bytes < 2^64)))
  by_cases hg : 2^64 ≤ bytes
  · have hno : ¬bytes < 2^64 := Nat.not_lt.mpr hg
    conv => arg 6; rw [decide_eq_false hno]
    conv => arg 7; rw [decide_eq_false hno]
    exact (failureOutcome ha hf (v.reindex (ite_eq_left hg)) hg).prepend hv
  · have hyes : bytes < 2^64 := Nat.lt_of_not_ge hg
    have ht0 : v.state.regs.get .r15 = addr bytes := hvalue hyes
    let d := v.reindex (ite_eq_right hg)
    obtain ⟨f', hv', hret, hm, hst⟩ := finishSuccess ha he hf d bytes hout ht0
    conv => arg 6; rw [decide_eq_true hyes]
    conv => arg 7; rw [decide_eq_true hyes]
    refine (show SuffixOutcome e a v.state f bytes (tailPath e true) (tailObservations e a true) from ⟨f', hv', hret, ?_, ?_⟩).prepend hv
    · rw [ite_eq_left hyes]
      exact hm
    · rw [ite_eq_left hyes]
      exact hst

theorem runRoots {e : Env} {m : Memory} {a : Args} {f : Cpu}
    (ha : admitted e m a) (he : entry m a) (hf : FrameReady e f)
    (c : Cursor e a.preset f 70)
    (hlt : afterVotes a.preset (Counts.fromMemory m a) < 2^64)
    (hr : c.state.regs.get .rbp = addr a.room) (ho : c.state.regs.get .r12 = addr a.size)
    (ht : c.state.regs.get .r15 = addr (afterVotes a.preset (Counts.fromMemory m a))) :
    let x := Counts.fromMemory m a
    SuffixOutcome e a c.state f (afterAttestations a.preset x) (LaterTerm.roots.suffix e a.preset x) (afterRootObservations e a x) := by
  let x := Counts.fromMemory m a
  let bytes := afterAttestations a.preset x
  let amount := afterRoots a.preset x
  obtain ⟨v, hv, hvalue, hroom, hout⟩ := laterRun ha he hf .roots c hlt hr ho ht
  change Cursor e a.preset f (if 2^64 ≤ amount then 116 else 89) at v
  change SuffixOutcome e a c.state f bytes (productPath e x .roots ++
    if 2^64 ≤ amount then tailPath e false else tailAttestations e a.preset x)
    (productObservations a x .roots ++
      if 2^64 ≤ amount then tailObservations e a false else afterAttestationObservations e a x)
  by_cases hg : 2^64 ≤ amount
  · conv => arg 6; rw [ite_eq_left hg]
    conv => arg 7; rw [ite_eq_left hg]
    have hb : amount ≤ bytes := nextBound a.preset x .roots
    have hb' : 2^64 ≤ bytes := Nat.le_trans hg hb
    have hidx : (if 2^64 ≤ amount then 116 else 89) = 116 := ite_eq_left hg
    let d : Cursor e a.preset f 116 := v.reindex hidx
    have hsuff : SuffixOutcome e a d.state f bytes (tailPath e false) (tailObservations e a false) :=
      failureOutcome (bytes := bytes) ha hf d hb'
    have htrace : Traced e c.state (productPath e x .roots) d.state (productObservations a x .roots) :=
      Traced.reindex_destination (c := v) hidx hv
    exact @SuffixOutcome.prepend e a c.state d.state f bytes (productPath e x .roots)
      (tailPath e false) (productObservations a x .roots) (tailObservations e a false) hsuff htrace
  · conv => arg 6; rw [ite_eq_right hg]
    conv => arg 7; rw [ite_eq_right hg]
    have hyes : amount < 2^64 := Nat.lt_of_not_ge hg
    have hidx : (if 2^64 ≤ amount then 116 else 89) = 89 := ite_eq_right hg
    let d : Cursor e a.preset f 89 := v.reindex hidx
    have hsuff : SuffixOutcome e a d.state f bytes (tailAttestations e a.preset x)
        (afterAttestationObservations e a x) := runAttestations ha he hf d hyes hroom hout (hvalue hyes)
    have htrace : Traced e c.state (productPath e x .roots) d.state (productObservations a x .roots) :=
      Traced.reindex_destination (c := v) hidx hv
    exact @SuffixOutcome.prepend e a c.state d.state f bytes (productPath e x .roots)
      (tailAttestations e a.preset x) (productObservations a x .roots)
      (afterAttestationObservations e a x) hsuff htrace

theorem runVotes {e : Env} {m : Memory} {a : Args} {f : Cpu}
    (ha : admitted e m a) (he : entry m a) (hf : FrameReady e f)
    (c : Cursor e a.preset f 51)
    (hlt : afterValidators a.preset (Counts.fromMemory m a) < 2^64)
    (hr : c.state.regs.get .rbp = addr a.room) (ho : c.state.regs.get .r12 = addr a.size)
    (ht : c.state.regs.get .r15 = addr (afterValidators a.preset (Counts.fromMemory m a))) :
    let x := Counts.fromMemory m a
    SuffixOutcome e a c.state f (afterAttestations a.preset x) (LaterTerm.votes.suffix e a.preset x) (afterVoteObservations e a x) := by
  let x := Counts.fromMemory m a
  let bytes := afterAttestations a.preset x
  let amount := afterVotes a.preset x
  obtain ⟨v, hv, hvalue, hroom, hout⟩ := laterRun ha he hf .votes c hlt hr ho ht
  change Cursor e a.preset f (if 2^64 ≤ amount then 116 else 70) at v
  change SuffixOutcome e a c.state f bytes (productPath e x .votes ++
    if 2^64 ≤ amount then tailPath e false else tailRoots e a.preset x)
    (productObservations a x .votes ++
      if 2^64 ≤ amount then tailObservations e a false else afterRootObservations e a x)
  by_cases hg : 2^64 ≤ amount
  · conv => arg 6; rw [ite_eq_left hg]
    conv => arg 7; rw [ite_eq_left hg]
    have hb : amount ≤ bytes := nextBound a.preset x .votes
    have hb' : 2^64 ≤ bytes := Nat.le_trans hg hb
    have hidx : (if 2^64 ≤ amount then 116 else 70) = 116 := ite_eq_left hg
    let d : Cursor e a.preset f 116 := v.reindex hidx
    have hsuff : SuffixOutcome e a d.state f bytes (tailPath e false) (tailObservations e a false) :=
      failureOutcome (bytes := bytes) ha hf d hb'
    have htrace : Traced e c.state (productPath e x .votes) d.state (productObservations a x .votes) :=
      Traced.reindex_destination (c := v) hidx hv
    exact @SuffixOutcome.prepend e a c.state d.state f bytes (productPath e x .votes)
      (tailPath e false) (productObservations a x .votes) (tailObservations e a false) hsuff htrace
  · conv => arg 6; rw [ite_eq_right hg]
    conv => arg 7; rw [ite_eq_right hg]
    have hyes : amount < 2^64 := Nat.lt_of_not_ge hg
    have hidx : (if 2^64 ≤ amount then 116 else 70) = 70 := ite_eq_right hg
    let d : Cursor e a.preset f 70 := v.reindex hidx
    have hsuff : SuffixOutcome e a d.state f bytes (tailRoots e a.preset x)
        (afterRootObservations e a x) := runRoots ha he hf d hyes hroom hout (hvalue hyes)
    have htrace : Traced e c.state (productPath e x .votes) d.state (productObservations a x .votes) :=
      Traced.reindex_destination (c := v) hidx hv
    exact @SuffixOutcome.prepend e a c.state d.state f bytes (productPath e x .votes)
      (tailRoots e a.preset x) (productObservations a x .votes)
      (afterRootObservations e a x) hsuff htrace

def tailValidators (e : Env) (p : Preset) (x : Counts) : List (Val × Instr) :=
  productPath e x .validators ++
    if 2^64 ≤ afterValidators p x then tailPath e false else LaterTerm.votes.suffix e p x

theorem validatorRun {e : Env} {m : Memory} {a : Args} {s : Cpu}
    (ha : admitted e m a) (hf : FrameReady e s) (c : Cursor e a.preset s 36)
    (hcount : validatorCount (Counts.fromMemory m a) < 2^64)
    (hx : c.state.regs.get .rax = addr (validatorCount (Counts.fromMemory m a)))
    (hacc : c.state.regs.get .r15 = addr (fixedBytes a.preset)) :
    let x := Counts.fromMemory m a
    let sum := afterValidators a.preset x
    ∃ v : Cursor e a.preset s (if 2^64 ≤ sum then 116 else 51),
      Traced e c.state (productPath e x .validators) v.state (productObservations a x .validators) ∧
      (sum < 2^64 → v.state.regs.get .r15 = addr sum) ∧
      v.state.regs.get .rbp = c.state.regs.get .rbp ∧ v.state.regs.get .r12 = c.state.regs.get .r12 :=
  replayTerm ha.1 hf .validators c _ _ hcount (fixedBytes_lt a.preset) hx hacc

theorem runValidators {e : Env} {m : Memory} {a : Args} {s : Cpu}
    (ha : admitted e m a) (he : entry m a) (hf : FrameReady e s)
    (c : Cursor e a.preset s 36) (hcount : validatorCount (Counts.fromMemory m a) < 2^64)
    (hx : c.state.regs.get .rax = addr (validatorCount (Counts.fromMemory m a)))
    (hr : c.state.regs.get .rbp = addr a.room) (ho : c.state.regs.get .r12 = addr a.size)
    (ht : c.state.regs.get .r15 = addr (fixedBytes a.preset)) :
    let x := Counts.fromMemory m a
    SuffixOutcome e a c.state s (afterAttestations a.preset x) (tailValidators e a.preset x) (afterValidatorObservations e a x) := by
  let x := Counts.fromMemory m a
  let bytes := afterAttestations a.preset x
  let amount := afterValidators a.preset x
  obtain ⟨v, hv, hvalue, hroom, hout⟩ := validatorRun ha hf c hcount hx ht
  change Cursor e a.preset s (if 2^64 ≤ amount then 116 else 51) at v
  change Traced e c.state (productPath e x .validators) v.state (productObservations a x .validators) at hv
  change SuffixOutcome e a c.state s bytes (productPath e x .validators ++
    if 2^64 ≤ amount then tailPath e false else LaterTerm.votes.suffix e a.preset x)
    (productObservations a x .validators ++
      if 2^64 ≤ amount then tailObservations e a false else afterVoteObservations e a x)
  by_cases hg : 2^64 ≤ amount
  · conv => arg 6; rw [ite_eq_left hg]
    conv => arg 7; rw [ite_eq_left hg]
    have hb : amount ≤ bytes := guardBound a.preset x .validatorTotal
    have hb' : 2^64 ≤ bytes := Nat.le_trans hg hb
    have hidx : (if 2^64 ≤ amount then 116 else 51) = 116 := ite_eq_left hg
    let v' : Cursor e a.preset s 116 := v.reindex hidx
    have hsuff : SuffixOutcome e a v'.state s bytes (tailPath e false) (tailObservations e a false) :=
      failureOutcome (bytes := bytes) ha hf v' hb'
    have hv' : Traced e c.state (productPath e x .validators) v'.state (productObservations a x .validators) :=
      Traced.reindex_destination (c := v) hidx hv
    exact @SuffixOutcome.prepend e a c.state v'.state s bytes (productPath e x .validators)
      (tailPath e false) _ _ hsuff hv'
  · conv => arg 6; rw [ite_eq_right hg]
    conv => arg 7; rw [ite_eq_right hg]
    have hyes : amount < 2^64 := Nat.lt_of_not_ge hg
    have hidx : (if 2^64 ≤ amount then 116 else 51) = 51 := ite_eq_right hg
    let v' : Cursor e a.preset s 51 := v.reindex hidx
    have hval : v'.state.regs.get .r15 = addr amount := hvalue hyes
    have hroom' : v'.state.regs.get .rbp = addr a.room := hroom.trans hr
    have hout' : v'.state.regs.get .r12 = addr a.size := hout.trans ho
    have hsuff : SuffixOutcome e a v'.state s bytes (LaterTerm.votes.suffix e a.preset x)
        (afterVoteObservations e a x) := runVotes ha he hf v' hyes hroom' hout' hval
    have hv' : Traced e c.state (productPath e x .validators) v'.state (productObservations a x .validators) :=
      Traced.reindex_destination (c := v) hidx hv
    have hcombined := @SuffixOutcome.prepend e a c.state v'.state s bytes (productPath e x .validators)
      (LaterTerm.votes.suffix e a.preset x) _ _ hsuff hv'
    exact hcombined

theorem executionExists {e : Env} {m : Memory} {a : Args} (ha : admitted e m a) (he : entry m a) :
    let x := Counts.fromMemory m a
    let bytes := afterAttestations a.preset x
    let result := if bytes < 2 ^ 64 then some bytes else none
    ∃ f frame, Traced e e.cpu (expectedPath e a.preset x) f (expectedObservations e a x) ∧ machine.returned e f ∧
      f.mem = finalSizeMem frame a result ∧
      (∀ q, ¬stack e q → frame.mem.read q = m q) ∧
      f.regs.get .rax = (if bytes < 2 ^ 64 then 0 else 4) := by
  let x := Counts.fromMemory m a
  let bytes := afterAttestations a.preset x
  obtain ⟨s, hpro, hs⟩ := allocateFrame ha
  have hs_mem : ∀ q, ¬stack e q → s.mem.read q = m q :=
    fun q hq => (hs.outside q hq).trans (ha.2.memory q)
  obtain ⟨i, hi, hix, hir, hio, hia⟩ := replayInput ha he hs
  let head := (prologuePath e 6 ++ [(e.base + 10, reserve)]) ++ inputPath e a.preset
  have hhead : Traced e e.cpu head i.state (prologueObservations e ++ inputObservations a) := hpro.append hi
  have htail : SuffixOutcome e a i.state s bytes
      (if 2^64 ≤ validatorCount x then tailPath e false else tailValidators e a.preset x)
      (afterCountObservations e a x) := by
    unfold afterCountObservations
    change Cursor e a.preset s (if 2^64 ≤ validatorCount x then 116 else 36) at i
    by_cases hc : 2^64 ≤ validatorCount x
    · conv => arg 6; rw [ite_eq_left hc]
      conv => arg 7; rw [ite_eq_left hc]
      have hb : validatorCount x ≤ bytes := guardBound a.preset x .count
      exact failureOutcome (bytes := bytes) ha hs (i.reindex (ite_eq_left hc)) (Nat.le_trans hc hb)
    · conv => arg 6; rw [ite_eq_right hc]
      conv => arg 7; rw [ite_eq_right hc]
      exact runValidators ha he hs (i.reindex (ite_eq_right hc)) (Nat.lt_of_not_ge hc) hix hir hio hia
  obtain ⟨f, hr, hret, hm, hst⟩ := htail.prepend hhead
  exact ⟨f, s, hr, hret, hm, hs_mem, hst⟩

end Lantern.Proofs.X86_64.lantern_initialize_beacon_state_from_eth1_size
