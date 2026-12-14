import LanternProofs.X86_64.lantern_initialize_beacon_state_from_eth1_size.Witness

namespace Lantern.Proofs.X86_64.lantern_initialize_beacon_state_from_eth1_size

open X86 Lantern.Reference Lantern.Models Lantern.Models.X86_64
open Lantern.Reference.GenesisSize Lantern.Proofs.GenesisSize
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxHeartbeats 6000000

def Allowed (e : Env) (m : Memory) (a : Args) (obs : List Observation) : Prop :=
  ∀ o ∈ obs, o.1 ≤ 112 ∧ ∀ d ∈ o.2, ∀ p ∈ d.addresses,
    stack e p ∨ if d.write then writable m a p else readable m a p

theorem Allowed.append {e : Env} {m : Memory} {a : Args} {x y : List Observation}
    (hx : Allowed e m a x) (hy : Allowed e m a y) : Allowed e m a (x++y) :=
  fun o ho => (List.mem_append.mp ho).elim (hx o) (hy o)

theorem pureObservation {e : Env} {m : Memory} {a : Args} {n : Nat} (hn : n ≤ 112) :
    Allowed e m a [(n,[])] := by
  intro x hx
  have hx' := List.mem_singleton.mp hx
  subst x
  exact ⟨hn, fun _ h => (List.not_mem_nil h).elim⟩

theorem accessObservation {e : Env} {m : Memory} {a : Args} {n : Nat} {w : Bool} {q : Val}
    (hn : n ≤ 112)
    (h : ∀ j < 8, stack e (q+addr j) ∨ if w then writable m a (q+addr j) else readable m a (q+addr j)) :
    Allowed e m a [(n,[⟨w,q,8⟩])] := by
  intro x hx
  have hx' := List.mem_singleton.mp hx
  subst x
  refine ⟨hn, ?_⟩
  intro d hd p hp
  have hd' := List.mem_singleton.mp hd
  subst d
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
  exact h j (List.mem_range.mp hj)

theorem prologueAllowed {e : Env} {m : Memory} {a : Args} (ha : admitted e m a) :
    Allowed e m a (prologueObservations e) := by
  apply Allowed.append
  · intro x hx
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hx
    have hk' : k < 6 := List.mem_range.mp hk
    exact accessObservation (n := 8*(k+1)) (w := true) (q := frameSlot e.cpu k)
      (by omega) (fun j hj => Or.inl (slotInStack ha.1.bound hk' hj)) _ (List.mem_singleton_self _)
  · exact pureObservation (by decide)

theorem epilogueAllowed {e : Env} {m : Memory} {a : Args} (ha : admitted e m a) :
    Allowed e m a (epilogueObservations e) := by
  apply Allowed.append _ (accessObservation (by decide) (fun j hj => Or.inl (returnSlotInStack e ha.1.bound j hj)))
  apply Allowed.append (pureObservation (by decide))
  intro x hx
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hx
  have hk' : k < 6 := List.mem_range.mp hk
  exact accessObservation (n := 8*(6-(0+k))+8) (w := false) (q := frameSlot e.cpu (5-(0+k)))
    (by omega) (fun j hj => Or.inl (slotInStack ha.1.bound (k := 5-(0+k)) (by omega) hj))
    _ (List.mem_singleton_self _)

theorem depositsObservation {e : Env} {m : Memory} {a : Args} (he : entry m a) :
    Allowed e m a [(112,[⟨false,addr a.depositCount,8⟩])] :=
  accessObservation (by decide) (fun _ hj => Or.inr (Or.inl (within_of_add he.2.1 hj)))

theorem roomObservation {e : Env} {m : Memory} {a : Args} (he : entry m a) {off : Nat}
    (hb : off+8 ≤ 80) : Allowed e m a [(112,[⟨false,addr (a.room+off),8⟩])] := by
  apply accessObservation (by decide)
  intro j hj
  right
  have eq : addr (a.room+off)+addr j = addr (a.room+off+j) := addrPlus _ _
  rw [eq]
  exact bytesInRoom he hb hj

theorem inputAllowed {e : Env} {m : Memory} {a : Args} (he : entry m a) :
    Allowed e m a (inputObservations a) := by
  have hr := roomObservation (e := e) he (off := 0) (by decide)
  rw [Nat.add_zero] at hr
  change Allowed e m a ([(112,[])] ++ [(112,[])] ++ [(112,[])] ++
    [(112,[⟨false,addr a.depositCount,8⟩])] ++ [(112,[⟨false,addr a.room,8⟩])] ++ [(112,[])])
  exact (((((pureObservation (by decide)).append (pureObservation (by decide))).append
    (pureObservation (by decide))).append (depositsObservation he)).append hr).append (pureObservation (by decide))

theorem termAllowed {e : Env} {m : Memory} {a : Args} (b : Bool) :
    Allowed e m a (termObservations b) := by
  intro o ho
  rw [termObservations] at ho
  have h := (List.mem_replicate.mp ho).2
  subst o
  exact pureObservation (n := 112) (by decide) _ (List.mem_singleton_self _)

theorem productAllowed {e : Env} {m : Memory} {a : Args} (he : entry m a) (x : Counts) (t : Term) :
    Allowed e m a (productObservations a x t) := by
  cases t
  · exact termAllowed _
  · exact (roomObservation he (off := 8) (by decide)).append (termAllowed _)
  · exact (roomObservation he (off := 48) (by decide)).append (termAllowed _)
  · exact (roomObservation he (off := 56) (by decide)).append (termAllowed _)

theorem tailAllowed {e : Env} {m : Memory} {a : Args} (ha : admitted e m a) (he : entry m a) (b : Bool) :
    Allowed e m a (tailObservations e a b) := by
  cases b
  · exact (pureObservation (by decide)).append (epilogueAllowed ha)
  · have hw : Allowed e m a [(112,[⟨true,addr a.size,8⟩])] :=
      accessObservation (by decide) (fun _ hj => Or.inr (within_of_add he.2.2.2.2.2.1 hj))
    exact ((hw.append (pureObservation (by decide))).append (pureObservation (by decide))).append (epilogueAllowed ha)

theorem allAllowed {e : Env} {m : Memory} {a : Args} (ha : admitted e m a) (he : entry m a) (x : Counts) :
    Allowed e m a (expectedObservations e a x) := by
  apply Allowed.append ((prologueAllowed ha).append (inputAllowed he))
  unfold afterCountObservations
  split
  · exact tailAllowed ha he _
  · apply Allowed.append (productAllowed he _ .validators)
    split
    · exact tailAllowed ha he _
    · apply Allowed.append (productAllowed he _ .votes)
      split
      · exact tailAllowed ha he _
      · apply Allowed.append (productAllowed he _ .roots)
        split
        · exact tailAllowed ha he _
        · apply Allowed.append (productAllowed he _ .attestations)
          exact tailAllowed ha he _

def visible (e : Env) (p : Lantern.Reference.Address) : Bool :=
  !decide (stack e p) && !decide (code e p)

def bytesOf (e : Env) (w : Bool) (events : List Observation) : List Lantern.Reference.Address :=
  ((((events.flatMap Prod.snd).filter (·.write == w)).flatMap DataAccess.addresses).filter (visible e))

theorem dataBytes_eq {e : Env} {s : Cpu} {path : List (Val × Instr)} (w : Bool) :
    dataBytes e w (observe s (path.map Prod.snd)) = bytesOf e w (decodedObservations e s path) := by
  unfold dataBytes accessList bytesOf decodedObservations
  rw [List.flatMap_map]
  rfl

theorem bytesPermitted {e : Env} {m : Memory} {a : Args} {ev : List Observation} (h : Allowed e m a ev)
    {p : Lantern.Reference.Address} {w : Bool} (hp : p ∈ bytesOf e w ev) :
    if w then writable m a p else readable m a p := by
  simp only [bytesOf, List.mem_filter, List.mem_flatMap, beq_iff_eq] at hp
  obtain ⟨⟨d, ⟨⟨o, ho, hd⟩, rfl⟩, ha⟩, hv⟩ := hp
  rcases (h o ho).2 d hd p ha with hs | hw
  · simp [visible, hs] at hv
  · exact hw

theorem stackPermitted {e : Env} {m : Memory} {a : Args} {s : Cpu} {path : List (Val × Instr)}
    (h : Allowed e m a (decodedObservations e s path)) : stackUse e (observe s (path.map Prod.snd)) ≤ 112 := by
  apply stackUse_le_of_all
  intro o ho
  exact (h _ (List.mem_map.mpr ⟨o, ho, rfl⟩)).1

theorem pathNoCalls (e : Env) (p : Preset) (x : Counts) :
    calls e (observe e.cpu ((expectedPath e p x).map Prod.snd)) = [] := by
  apply calls_eq_nil_of_no_call
  intro o ho
  obtain ⟨row,hr,he⟩ := List.mem_map.mp (observe_mem_snd ho)
  rw [← he]
  have ht (b : Bool) : ∀ r ∈ tailPath e b, isCall r.2 = false := by
    intro r hr
    have hall : (tailPath e b).all (fun x => !isCall x.2) = true := by cases b <;> rfl
    simpa using List.all_eq_true.mp hall r hr
  unfold expectedPath at hr
  rcases List.mem_append.mp hr with h | h
  · exact (phaseLinear e p row h).2
  · split at h
    · exact ht _ _ h
    · rcases List.mem_append.mp h with h | h
      · exact (productLinear e x .validators row h).2
      · split at h
        · exact ht _ _ h
        · rcases List.mem_append.mp h with h | h
          · exact (productLinear e x .votes row h).2
          · split at h
            · exact ht _ _ h
            · rcases List.mem_append.mp h with h | h
              · exact (productLinear e x .roots row h).2
              · split at h
                · exact ht _ _ h
                · rcases List.mem_append.mp h with h | h
                  · exact (productLinear e x .attestations row h).2
                  · exact ht _ _ h

attribute [local irreducible] expectedPath expectedObservations

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a he ha
  change Env at e
  obtain ⟨f, frame, hr, hreturned, hm, hout, hstatus⟩ := executionExists ha he
  let counts := Counts.fromMemory m a
  let path := expectedPath e a.preset counts
  refine ⟨⟨f, project e f path, ⟨path, hr.run, pathCloses e a.preset counts, rfl⟩⟩, ?_⟩
  intro g run hex
  change Cpu at g
  obtain ⟨tr, hw, hc, rfl⟩ := hex
  obtain ⟨rfl, rfl⟩ := pathUnique hr.run hw hc
  have hevents := allAllowed ha he counts
  have hobs : decodedObservations e e.cpu path = expectedObservations e a counts := hr.observations
  have hf : afterAttestations a.preset counts = memorySize m a := afterAttestations_exact _ _
  rw [hf] at hm hstatus
  refine ⟨⟨finalResult ha he hm hout hstatus, ?_, ?_, fun p hp _ => finalUnchanged he hm hout p hp,
    fun _ _ h => h.elim, fun _ => rfl, ?_, ?_, pathBound e _ _, rfl⟩, hreturned⟩
  · intro p hp
    change p ∈ dataBytes e true (observe e.cpu (path.map Prod.snd)) at hp
    rw [dataBytes_eq (e := e) (s := e.cpu) (path := path), hobs] at hp
    exact Or.inl (bytesPermitted hevents hp)
  · intro p hp
    change p ∈ dataBytes e false (observe e.cpu (path.map Prod.snd)) at hp
    rw [dataBytes_eq (e := e) (s := e.cpu) (path := path), hobs] at hp
    exact Or.inl (bytesPermitted hevents hp)
  · intro c hc
    change c ∈ calls e (observe e.cpu (path.map Prod.snd)) at hc
    rw [show calls e (observe e.cpu (path.map Prod.snd)) = [] from pathNoCalls e _ counts] at hc
    exact (List.not_mem_nil hc).elim
  · change stackUse e (observe e.cpu (path.map Prod.snd)) ≤ 112
    exact stackPermitted (s := e.cpu) (path := path) (hobs.symm ▸ hevents)

attribute [local semireducible] expectedObservations

theorem publicObservations {e f : Env} (a : Args) (x : Counts)
    (h : e.cpu.regs.get .rsp = f.cpu.regs.get .rsp) :
    expectedObservations e a x = expectedObservations f a x := by
  simp only [expectedObservations, prologueObservations, afterCountObservations, afterValidatorObservations,
    afterVoteObservations, afterRootObservations, afterAttestationObservations, pushObservations,
    tailObservations, epilogueObservations, popObservations, frameSlot, h]

theorem visibleEq {e f : Env} (h : SamePublic e f) : visible e = visible f := by
  funext q
  unfold visible stack stackLow code
  simp only [h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.2.1]
  rfl

attribute [local irreducible] expectedObservations

theorem publicTrace : spec.PublicTrace machine := by
  intro e f m n a g k r t he hf hae haf hpublic hm hx hy
  change Env at e f
  change Cpu at g k
  obtain ⟨u, _, hr, _⟩ := executionExists hae he
  obtain ⟨v, _, hs, _⟩ := executionExists haf hf
  obtain ⟨p, hp, hc, rfl⟩ := hx
  obtain ⟨q, hq, hd, rfl⟩ := hy
  obtain ⟨rfl, rfl⟩ := pathUnique hr.run hp hc
  obtain ⟨rfl, rfl⟩ := pathUnique hs.run hq hd
  let x := Counts.fromMemory m a
  let y := Counts.fromMemory n a
  have hxy : x = y := countsEq he (fun p h => hm p h not_false)
  have hpath := basePathEq a.preset x hpublic.1
  have hevents := publicObservations a x hpublic.2.2.2.2.2.1
  have hbytes (b : Bool) : dataBytes e b (observe e.cpu ((expectedPath e a.preset x).map Prod.snd)) =
      dataBytes f b (observe f.cpu ((expectedPath f a.preset y).map Prod.snd)) := by
    rw [dataBytes_eq (e := e) (s := e.cpu) (path := expectedPath e a.preset x),
      dataBytes_eq (e := f) (s := f.cpu) (path := expectedPath f a.preset y),
      show decodedObservations e e.cpu (expectedPath e a.preset x) = expectedObservations e a x from hr.observations,
      show decodedObservations f f.cpu (expectedPath f a.preset y) = expectedObservations f a y from hs.observations,
      hevents, hxy]
    unfold bytesOf
    rw [visibleEq hpublic]
  exact ⟨hbytes false, hbytes true, (pathNoCalls e _ _).trans (pathNoCalls f _ _).symm,
    rfl, congrArg List.length (hpath.trans (congrArg (expectedPath f a.preset) hxy))⟩

end Lantern.Proofs.X86_64.lantern_initialize_beacon_state_from_eth1_size

namespace Lantern.X86_64.lantern_initialize_beacon_state_from_eth1_size

open Lantern.Reference.GenesisSize

abbrev machine := Lantern.Proofs.X86_64.lantern_initialize_beacon_state_from_eth1_size.machine
abbrev stepBound := Lantern.Proofs.X86_64.lantern_initialize_beacon_state_from_eth1_size.stepBound

theorem equal : spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_initialize_beacon_state_from_eth1_size.equal

theorem publicTrace : spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_initialize_beacon_state_from_eth1_size.publicTrace

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_initialize_beacon_state_from_eth1_size.nonVacuity

theorem bothPresets (p : Lantern.Models.Preset) :
    ∃ e m a, a.preset = p ∧ spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_initialize_beacon_state_from_eth1_size.bothPresetsNonVacuous p

theorem controlTrace : Lantern.Proofs.X86_64.lantern_initialize_beacon_state_from_eth1_size.ControlTrace :=
  Lantern.Proofs.X86_64.lantern_initialize_beacon_state_from_eth1_size.controlTrace

end Lantern.X86_64.lantern_initialize_beacon_state_from_eth1_size
