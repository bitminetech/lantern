import LanternProofs.ARM64.lantern_node_eth1_check.Leave

namespace Lantern.Proofs.ARM64.lantern_node_eth1_check

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.NodeEth1Check
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

def events (e : Env) (a : Args) : List Event :=
  saveEvents e ++ openEvents e a ++ flagEvents e a ++ publishEvents e a ++ restoreEvents e a

structure Complete (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  final : State
  preReturn : State
  returned : Exited e m a preReturn final
  trace : DWalk e.prog e.mkEvent 0 e.state final (events e a)

theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a)
    (ha : admitted e m a) : Nonempty (Complete e m a) := by
  obtain ⟨_, h, enterWalk⟩ := enter ha
  obtain ⟨_, h, index, flag, openWalk⟩ := setupBody he ha h.body
  obtain ⟨_, h, index, flag, checkWalk⟩ := selectFlag he ha h index flag
  obtain ⟨_, h, publishWalk⟩ := publish he ha h index flag
  obtain ⟨pre, t, ht, final⟩ := leave ha h
  have walked := Prefix.append (Prefix.append (Prefix.append enterWalk openWalk) checkWalk) publishWalk
  unfold Prefix at walked
  exact ⟨⟨t, pre, ht, walked final⟩⟩

def stackAccess (e : Env) (w : Bool) (ns : List Nat) : List DataAccess :=
  ns.flatMap (pairAccess e w)

def inputAccess (a : Args) : List DataAccess :=
  loadAccess a (indexOffset a.preset) ++ (if compares a.fork then loadAccess a (requestsOffset a.preset) else [])

theorem rawTrace (e : Env) (a : Args) :
    (events e a).flatMap Event.accesses = stackAccess e true [0,16,32,48,64,80] ++
      inputAccess a ++ writeAccess a ++ stackAccess e false [80,64,48,32,16,0] := by
  rcases a with ⟨f,p,_,_,_⟩
  cases p <;> cases f <;> rfl

theorem eventCount (e : Env) (a : Args) (m : Lantern.Reference.Memory) :
    (events e a).length = stepBound m a := by
  rcases a with ⟨f,p,_,_,_⟩
  cases p <;> cases f <;> rfl

theorem noCalls (e : Env) (a : Args) : calls e (events e a) = [] := by
  rcases a with ⟨f,p,_,_,_⟩
  cases p <;> cases f <;> rfl

theorem stackPeak {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : admitted e m a) :
    stackUse e (events e a) = 96 := by
  have v : e.state.sp - low e = (96 : BitVec 64) := by rw [lowEq ha]; bv_omega
  have z : e.state.sp - e.state.sp = (0 : BitVec 64) := by bv_omega
  change (List.map (fun ev => (e.state.sp-ev.low).toNat) (events e a)).foldl max 0 = 96
  have pattern : (events e a).map (fun ev => (e.state.sp-ev.low).toNat) =
      List.replicate (stepBound m a-1) ((e.state.sp-low e).toNat) ++
        [(e.state.sp-e.state.sp).toNat] := by
    rcases a with ⟨f,p,_,_,_⟩
    cases p <;> cases f <;> rfl
  rw [pattern, v, z]
  rcases a with ⟨f,p,_,_,_⟩
  cases p <;> cases f <;> rfl

private theorem stackData {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {w : Bool} {ns : List Nat} (hn : ∀ n ∈ ns, n+16 ≤ 96)
    {d : DataAccess} (hd : d ∈ stackAccess e w ns) {q : Reference.Address}
    (hq : q ∈ d.addresses) : stack e q := by
  obtain ⟨n, member, access⟩ := List.mem_flatMap.mp hd
  have room := hn n member
  simp only [pairAccess, List.mem_cons, List.not_mem_nil, or_false] at access
  rcases access with rfl | rfl <;> obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
  · exact stackWordByte ha n j (by omega) (List.mem_range.mp hj)
  · exact stackWordByte ha (n+8) j (by omega) (List.mem_range.mp hj)

private theorem inputData {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    {d : DataAccess} (hd : d ∈ inputAccess a) {q : Reference.Address}
    (hq : q ∈ d.addresses) : d.write = false ∧ readable m a q := by
  simp only [inputAccess, loadAccess, List.mem_append, List.mem_singleton] at hd
  rcases hd with rfl | tail
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
    exact ⟨rfl, stateWordByte he (Nat.le_trans (indexBound a.preset a.fork) he.fixedFits) (List.mem_range.mp hj)⟩
  · cases h : compares a.fork with
    | false => simp [h] at tail
    | true =>
      have eq : d = ⟨false, addr (a.state+requestsOffset a.preset),8⟩ := by simpa [h] using tail
      subst d
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
      exact ⟨rfl, stateWordByte he (Nat.le_trans (requestsBound a.preset a.fork h) he.fixedFits) (List.mem_range.mp hj)⟩

private theorem outputData {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    {d : DataAccess} (hd : d ∈ writeAccess a) {q : Reference.Address}
    (hq : q ∈ d.addresses) : d.write = true ∧ writable m a q := by
  simp only [writeAccess, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl <;> obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
  · exact ⟨rfl, by simpa using outputByte he (n := 0) (by decide) (List.mem_range.mp hj)⟩
  · exact ⟨rfl, outputByte he (n := 8) (by decide) (List.mem_range.mp hj)⟩

private theorem allowed {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    (ha : admitted e m a) (w : Bool) (q : Reference.Address)
    (inside : q ∈ dataBytes e w (events e a)) : if w then writable m a q else readable m a q := by
  unfold dataBytes at inside
  rw [rawTrace] at inside
  obtain ⟨raw, exposed⟩ := List.mem_filter.mp inside
  obtain ⟨d, belongs, hq⟩ := List.mem_flatMap.mp raw
  obtain ⟨hd, kind⟩ := List.mem_filter.mp belongs
  have offsets (n : Nat) (hn : n ∈ [0,16,32,48,64,80]) : n + 16 ≤ 96 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  simp only [List.mem_append] at hd
  rcases hd with ((save | inputs) | output) | restore
  · have no := stackData ha offsets save hq
    simp [no] at exposed
  · obtain ⟨hr, used⟩ := inputData he inputs hq
    have hw : w = false := by simpa [hr] using kind
    simp [hw, used]
  · obtain ⟨hr, used⟩ := outputData he output hq
    have hw : w = true := by simpa [hr] using kind
    simp [hw, used]
  · have no := stackData ha (fun n hn => offsets n (by simpa [List.mem_cons, or_comm, or_assoc, or_left_comm] using hn)) restore hq
    simp [no] at exposed

private theorem deterministic {e : Env} {m : Lantern.Reference.Memory} {a : Args} (c : Complete e m a)
    {f : State} {run : Lantern.Contract.Run} (hx : Exec e f run) :
    f = c.final ∧ run = project e c.final (events e a) := by
  obtain ⟨trace, h, rfl⟩ := hx
  obtain ⟨rfl, rfl⟩ := h.unique c.trace
  exact ⟨rfl, rfl⟩

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a he ha
  change Env at e
  obtain ⟨c⟩ := execution e m a he ha
  refine ⟨⟨c.final, project e c.final (events e a), ⟨_, c.trace, rfl⟩⟩, ?_⟩
  intro f run hex
  obtain ⟨rfl, rfl⟩ := deterministic c hex
  have status : (project e c.final (events e a)).status = 0 :=
    congrArg BitVec.toNat c.returned.status
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, fun _ => rfl, ?_, ?_, ?_, rfl⟩, c.returned.preserved⟩
  · rw [status]
    exact c.returned.memory.correct
  · exact fun q h => Or.inl (allowed he ha true q h)
  · exact fun q h => Or.inl (allowed he ha false q h)
  · exact fun q ho _ hs => c.returned.memory.outside q hs ho
  · intro _ q hq
    exact c.returned.memory.outside q (fun hs => (ha.2.stackApart _ hs).2.1 hq) (stateApart he hq)
  · intro callee hc
    change callee ∈ calls e (events e a) at hc
    rw [noCalls] at hc
    exact (List.not_mem_nil hc).elim
  · change stackUse e (events e a) ≤ 96
    rw [stackPeak ha]
    exact Nat.le_refl _
  · change (events e a).length ≤ stepBound m a
    exact Nat.le_of_eq (eventCount e a m)

theorem sameEvents (e₁ e₂ : Env) (a : Args) (base : e₁.base = e₂.base)
    (sp : e₁.state.sp = e₂.state.sp) : events e₁ a = events e₂ a := by
  have lowEq : low e₁ = low e₂ := congrArg (fun sp : BitVec 64 => addr (sp.toNat-96)) sp
  have slotEq (n : Nat) : slot e₁ n = slot e₂ n := congrArg (fun sp : BitVec 64 => addr (sp.toNat-96+n)) sp
  have frameEq (n : Nat) (xs : List DataAccess) : frameEvent e₁ n xs = frameEvent e₂ n xs := by
    simp only [frameEvent, base, lowEq]
  have pairEq (w : Bool) (n : Nat) : pairAccess e₁ w n = pairAccess e₂ w n := by
    simp only [pairAccess, slotEq]
  unfold events saveEvents openEvents flagEvents publishEvents restoreEvents
  simp only [pairEq, frameEq, base, sp]

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ hpub _ ex₁ ex₂
  change Env at e₁ e₂
  obtain ⟨c₁⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨c₂⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨_, rfl⟩ := deterministic c₁ ex₁
  obtain ⟨_, rfl⟩ := deterministic c₂ ex₂
  obtain ⟨base, text, _, bound, _, sp, _⟩ := hpub
  have keep (q : Reference.Address) :
      (!(decide (stack e₁ q)) && !(decide (image e₁ q))) =
        (!(decide (stack e₂ q)) && !(decide (image e₂ q))) := by
    have hs : stack e₁ q = stack e₂ q := by unfold stack; rw [sp, bound]
    have hc : image e₁ q = image e₂ q := by unfold image; rw [base, text]
    simp [hs, hc]
  have data (w : Bool) : dataBytes e₁ w (events e₁ a) = dataBytes e₂ w (events e₂ a) := by
    unfold dataBytes
    rw [sameEvents e₁ e₂ a base sp]
    exact congrArg (fun keep => List.filter keep _) (funext keep)
  exact ⟨data false, data true, (noCalls e₁ a).trans (noCalls e₂ a).symm, rfl,
    (eventCount e₁ a m₁).trans (eventCount e₂ a m₁).symm⟩

def controlExecution (e : Env) (f : State) (pcs : List Reference.Address) : Prop :=
  ∃ trace : List Event, DWalk e.prog e.mkEvent 0 e.state f trace ∧ pcs = trace.map Event.pc

theorem controlTrace : NodeEth1Check.ControlTrace machine controlExecution := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hpub _ ex₁ ex₂
  change Env at e₁ e₂
  obtain ⟨c₁⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨c₂⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hw₁, rfl⟩ := ex₁
  obtain ⟨t₂, hw₂, rfl⟩ := ex₂
  rw [(hw₁.unique c₁.trace).2, (hw₂.unique c₂.trace).2]
  exact congrArg (List.map Event.pc) (sameEvents e₁ e₂ a hpub.1 hpub.2.2.2.2.2.1)

end Lantern.Proofs.ARM64.lantern_node_eth1_check
