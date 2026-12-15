import LanternProofs.RISCV64.lantern_payload_vote.Witness

namespace Lantern.Proofs.RISCV64.lantern_payload_vote

open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.PayloadVote Lantern.Models
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.StoreSlotDivision

set_option maxRecDepth 8192

set_option maxHeartbeats 15000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

/-- The exact public event traces allow just the query reads and one count write. -/
def boundedEvent (e : Env) (a : Args) (ev : Event) : Prop :=
  ev.sp = get e.cpu 2 ∧ ev.target = none ∧
  ∀ d ∈ ev.accesses, (∃ j : Nat, j+8 ≤ 184 ∧ d = ⟨false,addr (a.view+j),8⟩) ∨ d = ⟨true,addr a.out,8⟩

theorem eventBound (e : Env) (m : Lantern.Reference.Memory) (a : Args) (ev : Event)
    (h : ev ∈ events e m a) : boundedEvent e a ev := by
  have quiet (i : Nat) : boundedEvent e a (quietEvent e i) := ⟨rfl,rfl,fun _ hd => (List.not_mem_nil hd).elim⟩
  have read (i j : Nat) (fit : j+8 ≤ 184) : boundedEvent e a (readEvent e i (a.view+j)) :=
    ⟨rfl,rfl,fun _ hd => Or.inl ⟨j,fit,List.mem_singleton.mp hd⟩⟩
  have write0 : boundedEvent e a (written e 258 a.out) :=
    ⟨rfl,rfl,fun _ hd => Or.inr (List.mem_singleton.mp hd)⟩
  have all : ∀ z ∈ events e m a, boundedEvent e a z := by
    simp only [events,pathTrace,read0Trace,group0Trace,count0Trace,read1Trace,group1Trace,count1Trace,read2Trace,group2Trace,count2Trace,read3Trace,group3Trace,count3Trace,read4Trace,group4Trace,count4Trace,read5Trace,group5Trace,count5Trace,read6Trace,group6Trace,count6Trace,read7Trace,group7Trace,count7Trace,sumTrace,verdictTrace,List.forall_mem_append,List.forall_mem_cons]
    exact ⟨⟨⟨read 0 64 (by decide),read 1 32 (by decide),quiet 2,read 3 56 (by decide),quiet 4,fun _ h => (List.not_mem_nil h).elim⟩,
      ⟨⟨quiet 5,quiet 6,read 7 0 (by decide),quiet 8,quiet 9,quiet 10,quiet 11,quiet 12,read 13 8 (by decide),quiet 14,quiet 15,quiet 16,fun _ h => (List.not_mem_nil h).elim⟩,
      ⟨⟨quiet 17,quiet 18,read 19 16 (by decide),quiet 20,quiet 21,quiet 22,quiet 23,quiet 24,read 25 24 (by decide),quiet 26,quiet 27,quiet 28,quiet 29,fun _ h => (List.not_mem_nil h).elim⟩,
      ⟨⟨read 30 80 (by decide),read 31 32 (by decide),quiet 32,read 33 72 (by decide),quiet 34,fun _ h => (List.not_mem_nil h).elim⟩,
      ⟨⟨quiet 35,quiet 36,read 37 0 (by decide),quiet 38,quiet 39,quiet 40,quiet 41,quiet 42,read 43 8 (by decide),quiet 44,quiet 45,quiet 46,fun _ h => (List.not_mem_nil h).elim⟩,
      ⟨⟨quiet 47,quiet 48,read 49 16 (by decide),quiet 50,quiet 51,quiet 52,quiet 53,quiet 54,read 55 24 (by decide),quiet 56,quiet 57,quiet 58,quiet 59,fun _ h => (List.not_mem_nil h).elim⟩,
      ⟨⟨read 60 96 (by decide),read 61 32 (by decide),quiet 62,read 63 88 (by decide),quiet 64,fun _ h => (List.not_mem_nil h).elim⟩,
      ⟨⟨quiet 65,quiet 66,read 67 0 (by decide),quiet 68,quiet 69,quiet 70,quiet 71,quiet 72,read 73 8 (by decide),quiet 74,quiet 75,quiet 76,fun _ h => (List.not_mem_nil h).elim⟩,
      ⟨⟨quiet 77,quiet 78,read 79 16 (by decide),quiet 80,quiet 81,quiet 82,quiet 83,quiet 84,read 85 24 (by decide),quiet 86,quiet 87,quiet 88,quiet 89,fun _ h => (List.not_mem_nil h).elim⟩,
      ⟨⟨read 90 112 (by decide),read 91 32 (by decide),quiet 92,read 93 104 (by decide),quiet 94,fun _ h => (List.not_mem_nil h).elim⟩,
      ⟨⟨quiet 95,quiet 96,read 97 0 (by decide),quiet 98,quiet 99,quiet 100,quiet 101,quiet 102,read 103 8 (by decide),quiet 104,quiet 105,quiet 106,fun _ h => (List.not_mem_nil h).elim⟩,
      ⟨⟨quiet 107,quiet 108,read 109 16 (by decide),quiet 110,quiet 111,quiet 112,quiet 113,quiet 114,read 115 24 (by decide),quiet 116,quiet 117,quiet 118,quiet 119,fun _ h => (List.not_mem_nil h).elim⟩,
      ⟨⟨read 120 128 (by decide),read 121 32 (by decide),quiet 122,read 123 120 (by decide),quiet 124,fun _ h => (List.not_mem_nil h).elim⟩,
      ⟨⟨quiet 125,quiet 126,read 127 0 (by decide),quiet 128,quiet 129,quiet 130,quiet 131,quiet 132,read 133 8 (by decide),quiet 134,quiet 135,quiet 136,fun _ h => (List.not_mem_nil h).elim⟩,
      ⟨⟨quiet 137,quiet 138,read 139 16 (by decide),quiet 140,quiet 141,quiet 142,quiet 143,quiet 144,read 145 24 (by decide),quiet 146,quiet 147,quiet 148,quiet 149,fun _ h => (List.not_mem_nil h).elim⟩,
      ⟨⟨read 150 144 (by decide),read 151 32 (by decide),quiet 152,read 153 136 (by decide),quiet 154,fun _ h => (List.not_mem_nil h).elim⟩,
      ⟨⟨quiet 155,quiet 156,read 157 0 (by decide),quiet 158,quiet 159,quiet 160,quiet 161,quiet 162,read 163 8 (by decide),quiet 164,quiet 165,quiet 166,fun _ h => (List.not_mem_nil h).elim⟩,
      ⟨⟨quiet 167,quiet 168,read 169 16 (by decide),quiet 170,quiet 171,quiet 172,quiet 173,quiet 174,read 175 24 (by decide),quiet 176,quiet 177,quiet 178,quiet 179,fun _ h => (List.not_mem_nil h).elim⟩,
      ⟨⟨read 180 160 (by decide),read 181 32 (by decide),quiet 182,read 183 152 (by decide),quiet 184,fun _ h => (List.not_mem_nil h).elim⟩,
      ⟨⟨quiet 185,quiet 186,read 187 0 (by decide),quiet 188,quiet 189,quiet 190,quiet 191,quiet 192,read 193 8 (by decide),quiet 194,quiet 195,quiet 196,fun _ h => (List.not_mem_nil h).elim⟩,
      ⟨⟨quiet 197,quiet 198,read 199 16 (by decide),quiet 200,quiet 201,quiet 202,quiet 203,quiet 204,read 205 24 (by decide),quiet 206,quiet 207,quiet 208,quiet 209,fun _ h => (List.not_mem_nil h).elim⟩,
      ⟨⟨read 210 176 (by decide),read 211 32 (by decide),quiet 212,read 213 168 (by decide),quiet 214,fun _ h => (List.not_mem_nil h).elim⟩,
      ⟨⟨quiet 215,quiet 216,read 217 0 (by decide),quiet 218,quiet 219,quiet 220,quiet 221,quiet 222,read 223 8 (by decide),quiet 224,quiet 225,quiet 226,fun _ h => (List.not_mem_nil h).elim⟩,
      ⟨⟨quiet 227,quiet 228,read 229 16 (by decide),quiet 230,quiet 231,quiet 232,quiet 233,quiet 234,read 235 24 (by decide),quiet 236,quiet 237,quiet 238,quiet 239,fun _ h => (List.not_mem_nil h).elim⟩,
      ⟨⟨quiet 240,quiet 241,quiet 242,quiet 243,quiet 244,quiet 245,quiet 246,quiet 247,fun _ h => (List.not_mem_nil h).elim⟩,
      ⟨read 248 48 (by decide),quiet 249,quiet 250,read 251 32 (by decide),quiet 252,quiet 253,read 254 40 (by decide),quiet 255,quiet 256,quiet 257,fun _ h => (List.not_mem_nil h).elim⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨write0,quiet 259,quiet 260,fun _ h => (List.not_mem_nil h).elim⟩⟩
  exact all ev h

theorem allowed {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    (w : Bool) (p : Lantern.Reference.Address) (hp : p ∈ dataBytes e w (events e m a)) :
    if w then writable m a p else readable m a p := by
  obtain ⟨raw, _⟩ := List.mem_filter.mp hp
  obtain ⟨d, hd, hdp⟩ := List.mem_flatMap.mp raw
  obtain ⟨hd, same⟩ := List.mem_filter.mp hd
  obtain ⟨ev, hev, hde⟩ := List.mem_flatMap.mp hd
  have kind : d.write = w := beq_iff_eq.mp same
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hdp
  rw [← kind]
  rcases (eventBound e m a ev hev).2.2 d hde with ⟨off,fit,rfl⟩ | rfl
  · exact readHeader he fit (List.mem_range.mp hj)
  · exact Lantern.Proofs.PayloadVote.inWord he (d := 0) (by decide) (List.mem_range.mp hj)

theorem noCalls (e : Env) (m : Lantern.Reference.Memory) (a : Args) : calls e (events e m a) = [] := by
  have silent : ∀ ev ∈ events e m a, ev.target = none :=
    fun ev h => (eventBound e m a ev h).2.1
  generalize events e m a = log at silent ⊢
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro name h
  obtain ⟨ev, hev, target⟩ := List.mem_filterMap.mp h
  simp only [silent ev hev, Option.map_none] at target
  contradiction

theorem noStack (e : Env) (m : Lantern.Reference.Memory) (a : Args) : stackUse e (events e m a) = 0 := by
  unfold stackUse
  have mapped : (events e m a).map (fun ev => (get e.cpu 2 - Event.sp ev).toNat) =
      (events e m a).map (fun _ => 0) := by
    apply List.map_congr_left
    intro ev h
    rw [(eventBound e m a ev h).1, BitVec.sub_self]
    rfl
  rw [mapped]
  generalize events e m a = evs
  induction evs with
  | nil => rfl
  | cons _ rest ih => exact ih

theorem stepsBound (e : Env) (m : Lantern.Reference.Memory) (a : Args) :
    (events e m a).length ≤ stepBound m a := by
  exact Nat.le_refl 261

theorem deterministic {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (c : Completed e m a) {f : Final} {run : Lantern.Contract.Run}
    (hx : Exec e f run) : f = c.final ∧ run = project e c.final.cpu (events e m a) := by
  obtain ⟨tr, w, hproj⟩ := hx
  rw [ha.1.execRun] at w
  obtain ⟨hs, hc, ht⟩ := GenericSailWalk.unique w c.walked
  have hf : f = c.final := by
    calc
      f = ⟨f.sail, f.cpu⟩ := by cases f; rfl
      _ = ⟨c.final.sail, c.final.cpu⟩ := by rw [hs, hc]
      _ = c.final := by cases c.final; rfl
  exact ⟨hf, by rw [hproj, hf, ht]⟩

private theorem guaranteeFor (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (f : CPU) (tr : List Event)
    (res : result m a (f.reg 10).toNat f.mem)
    (reads : ∀ p ∈ dataBytes e false tr, readable m a p)
    (writes : ∀ p ∈ dataBytes e true tr, writable m a p)
    (frame : ∀ p, ¬writable m a p → f.mem p = m p)
    (nocall : calls e tr = []) (depth : stackUse e tr = 0)
    (steps : tr.length ≤ stepBound m a) :
    spec.Guarantees .riscv64 stepBound (stack e) m a (project e f tr) := by
  refine ⟨res, fun p hp => Or.inl (writes p hp), fun p hp => Or.inl (reads p hp),
    fun p outside _ _ => frame p outside, fun _ _ h => h.elim, fun _ => rfl, ?_, ?_, steps, rfl⟩
  · intro name h
    change name ∈ calls e tr at h
    rw [nocall] at h
    exact (List.not_mem_nil h).elim
  · change stackUse e tr ≤ 0
    rw [depth]
    exact Nat.le_refl _

private theorem projectedGuarantees {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (_ha : admitted e m a) (c : Completed e m a) :
    spec.Guarantees .riscv64 stepBound (stack e) m a (project e c.final.cpu (events e m a)) := by
  refine guaranteeFor e m a c.final.cpu (events e m a) c.outcome
    (fun p hp => allowed (e := e) he false p hp) (fun p hp => allowed (e := e) he true p hp)
    ?_ (noCalls e m a) (noStack e m a) (stepsBound e m a)
  exact c.frame

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a he ha
  change Env at e
  obtain ⟨c⟩ := execute e m a he ha
  have eval : Exec e c.final (project e c.final.cpu (events e m a)) := by
    refine ⟨events e m a, ?_, rfl⟩
    rw [ha.1.execRun]
    exact c.walked
  refine ⟨⟨c.final, _, eval⟩, ?_⟩
  intro f run hx
  change Final at f
  obtain ⟨rfl, rfl⟩ := deterministic ha c (show Exec e f run from hx)
  exact ⟨projectedGuarantees he ha c, c.abi⟩

theorem eventsEq {e₁ e₂ : Env} {m₁ m₂ : Lantern.Reference.Memory} (a : Args)
    (_ent : Entry m₁ a) (pub : SamePublic e₁ e₂)
    (_bytes : ∀ p, readable m₁ a p → m₁ p = m₂ p) :
    events e₁ m₁ a = events e₂ m₂ a := by
  obtain ⟨hb, _, _, _, _, _, hs, _⟩ := pub
  simp only [events,pathTrace,read0Trace,group0Trace,count0Trace,read1Trace,group1Trace,count1Trace,read2Trace,group2Trace,count2Trace,read3Trace,group3Trace,count3Trace,read4Trace,group4Trace,count4Trace,read5Trace,group5Trace,count5Trace,read6Trace,group6Trace,count6Trace,read7Trace,group7Trace,count7Trace,sumTrace,verdictTrace,
    readEvent,quietEvent,written,pcAt,get,hb,hs]

private theorem projectionTrace (e₁ e₂ : Env) (f₁ f₂ : CPU) (es₁ es₂ : List Event)
    (pub : SamePublic e₁ e₂) (same : es₁ = es₂)
    (no₁ : calls e₁ es₁ = []) (no₂ : calls e₂ es₂ = []) :
    let r₁ := project e₁ f₁ es₁
    let r₂ := project e₂ f₂ es₂
    r₁.reads = r₂.reads ∧ r₁.writes = r₂.writes ∧ r₁.calls = r₂.calls ∧
      r₁.effects = r₂.effects ∧ r₁.steps = r₂.steps := by
  obtain ⟨hb, ht, _, hs, _, _, hsp, _⟩ := pub
  have data (w : Bool) : dataBytes e₁ w es₁ = dataBytes e₂ w es₂ := by
    rw [same]
    simp only [dataBytes, image, stack, hb, ht, hs, hsp]
  exact ⟨data false, data true, no₁.trans no₂.symm, rfl, congrArg List.length same⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ run₁ run₂ he₁ he₂ ha₁ ha₂ pub bytes hx₁ hx₂
  change Env at e₁ e₂
  change Final at f₁ f₂
  obtain ⟨c₁⟩ := execute e₁ m₁ a he₁ ha₁
  obtain ⟨c₂⟩ := execute e₂ m₂ a he₂ ha₂
  obtain ⟨_, rfl⟩ := deterministic ha₁ c₁ (show Exec e₁ f₁ run₁ from hx₁)
  obtain ⟨_, rfl⟩ := deterministic ha₂ c₂ (show Exec e₂ f₂ run₂ from hx₂)
  exact projectionTrace e₁ e₂ c₁.final.cpu c₂.final.cpu (events e₁ m₁ a) (events e₂ m₂ a) pub
    (eventsEq a he₁ pub fun p hp => bytes p hp (fun h => h)) (noCalls e₁ m₁ a) (noCalls e₂ m₂ a)

def controlExecution (e : Env) (f : Final) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ tr, e.execRun e.sail e.cpu f.sail f.cpu tr ∧ pcs = tr.map Event.pc

theorem controlTrace : PayloadVote.ControlTrace machine controlExecution := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ pub bytes hx₁ hx₂
  change Env at e₁ e₂
  obtain ⟨c₁⟩ := execute e₁ m₁ a he₁ ha₁
  obtain ⟨c₂⟩ := execute e₂ m₂ a he₂ ha₂
  obtain ⟨tr₁, w₁, rfl⟩ := hx₁
  obtain ⟨tr₂, w₂, rfl⟩ := hx₂
  rw [ha₁.1.execRun] at w₁
  rw [ha₂.1.execRun] at w₂
  rw [(GenericSailWalk.unique w₁ c₁.walked).2.2, (GenericSailWalk.unique w₂ c₂.walked).2.2,
    eventsEq a he₁ pub bytes]

end Lantern.Proofs.RISCV64.lantern_payload_vote

namespace Lantern.RISCV64.lantern_payload_vote

abbrev machine := Lantern.Proofs.RISCV64.lantern_payload_vote.machine
abbrev stepBound := Lantern.Proofs.RISCV64.lantern_payload_vote.stepBound

theorem equal : Lantern.Reference.PayloadVote.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.lantern_payload_vote.equal

theorem publicTrace : Lantern.Reference.PayloadVote.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.lantern_payload_vote.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.PayloadVote.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.RISCV64.lantern_payload_vote.nonVacuity

theorem controlTrace (e₁ e₂ : machine.Env) (m₁ m₂ : Lantern.Reference.Memory)
    (a : Lantern.Reference.PayloadVote.Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Lantern.Reference.Address) (h₁ : Lantern.Reference.PayloadVote.spec.entry m₁ a)
    (h₂ : Lantern.Reference.PayloadVote.spec.entry m₂ a)
    (ha₁ : machine.admissible e₁ m₁ a) (ha₂ : machine.admissible e₂ m₂ a)
    (pub : machine.samePublic e₁ e₂)
    (bytes : ∀ p, Lantern.Reference.PayloadVote.spec.readable m₁ a p →
      ¬Lantern.Reference.PayloadVote.spec.secret m₁ a p → m₁ p = m₂ p) :
    Lantern.Proofs.RISCV64.lantern_payload_vote.controlExecution e₁ f₁ pcs₁ →
      Lantern.Proofs.RISCV64.lantern_payload_vote.controlExecution e₂ f₂ pcs₂ → pcs₁ = pcs₂ :=
  Lantern.Proofs.RISCV64.lantern_payload_vote.controlTrace e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂
    h₁ h₂ ha₁ ha₂ pub (fun p hp => bytes p hp (fun h => h))

end Lantern.RISCV64.lantern_payload_vote
