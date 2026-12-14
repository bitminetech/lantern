import LanternProofs.X86_64.lantern_node_eth1_check.Leave

namespace Lantern.Proofs.X86_64.lantern_node_eth1_check

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NodeEth1Check
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000

def accesses (e : Env) (a : Args) : List DataAccess :=
  saveAccesses e ++ reads a ++ writes a ++ (restoreAccesses e ++ [returnRead e])

def heights (a : Args) : List Nat :=
  saveHeights ++ [96, 96] ++ checkHeights a.preset a.fork ++ [96, 96, 96] ++ restoreHeights

private theorem pathInstrs (e : Env) (a : Args) :
    (path e a).map Prod.snd = instructions a.preset a.fork := linearInstrs _ _ _

theorem closesPath (e : Env) (a : Args) : closes 0 (path e a) = true := by
  rcases a with ⟨f, p, _, _, _⟩
  cases p <;> cases f <;> rfl

structure Complete (e : Env) (m : Memory) (a : Args) where
  final : Cpu
  preReturn : Cpu
  walked : Walk e e.cpu final 0 (instructions a.preset a.fork) (accesses e a) (heights a)
  beforeSP : preReturn.regs.get .rsp = sp e
  beforePC : preReturn.rip = e.base + addr (bodyEnd a.preset a.fork + 14)
  beforeStack : preReturn.mem.readSize .q (sp e) = retAddr e
  returnState : final = returned preReturn (retAddr e)
  preserved : machine.returned e final
  status : final.regs.get .rax = 0
  memory : final.mem = outputMemory e m a

theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a)
    (ha : admitted e m a) : Nonempty (Complete e m a) := by
  obtain ⟨s, entered⟩ := enter ha
  obtain ⟨t, setup, ready, pc, index, flag⟩ := setup he ha entered
  obtain ⟨u, checked, selected, pc', index', flag'⟩ := selectFlag he ha ready pc index flag
  obtain ⟨v, produced, published⟩ := publish he ha selected pc' index' flag'
  obtain ⟨pre, final, exited⟩ := leave he ha published
  have first := entered.walked.append setup
  have next := first.append checked
  have spanBody : 0 + span (saves ++ setupInsts a.preset ++ checkInsts a.preset a.fork) =
      checkEnd a.preset a.fork := by
    rcases a with ⟨f, p, _, _, _⟩
    cases p <;> cases f <;> rfl
  have allBody := next.append (spanBody.symm ▸ produced)
  have spanFull : 0 + span (saves ++ setupInsts a.preset ++ checkInsts a.preset a.fork ++ resultInsts) =
      bodyEnd a.preset a.fork := by
    rcases a with ⟨f, p, _, _, _⟩
    cases p <;> cases f <;> rfl
  have complete := allBody.append (spanFull.symm ▸ exited.walked)
  refine ⟨⟨final, pre, ?_, exited.beforeSP, exited.beforePC, exited.beforeStack, exited.returnedState,
    exited.preserved, exited.status, exited.memory⟩⟩
  simpa only [instructions, setupInsts, loadIndex, accesses, reads, checkReads, indexRead,
    heights, List.append_assoc] using complete

theorem rawTrace {e : Env} {m : Memory} {a : Args} (c : Complete e m a) :
    accessList (observe e.cpu ((path e a).map Prod.snd)) = accesses e a := by
  rw [pathInstrs]
  exact c.walked.raw

theorem stackPeak {e : Env} {m : Memory} {a : Args} (c : Complete e m a) :
    stackUse e (observe e.cpu ((path e a).map Prod.snd)) = 96 := by
  rw [pathInstrs]
  unfold stackUse
  rw [← List.foldl_map, c.walked.height]
  rcases a with ⟨f, p, _, _, _⟩
  cases p <;> cases f <;> rfl

theorem pathSteps (e : Env) (m : Memory) (a : Args) : (path e a).length = stepBound m a := by
  simp [path, stepBound]

private theorem allowedRead {m : Memory} {a : Args} (he : Entry m a) {d : DataAccess}
    (hd : d ∈ reads a) {x : Val} (hx : x ∈ d.addresses) :
    d.write = false ∧ readable m a x := by
  simp only [reads, List.mem_append, List.mem_singleton] at hd
  rcases hd with rfl | hd
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    exact ⟨rfl, stateByte he _ j (Nat.le_trans (indexBound a.preset a.fork) he.fixedFits) (List.mem_range.mp hj)⟩
  · cases active : compares a.fork with
    | false => simp [active] at hd
    | true =>
      have hd' : d = ⟨false, addr (a.state + requestsOffset a.preset), 8⟩ := by simpa [active] using hd
      subst d
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      exact ⟨rfl, stateByte he _ j (Nat.le_trans (requestsBound a.preset a.fork active) he.fixedFits)
        (List.mem_range.mp hj)⟩

private theorem allowedWrite {m : Memory} {a : Args} (he : Entry m a) {d : DataAccess}
    (hd : d ∈ writes a) {x : Val} (hx : x ∈ d.addresses) :
    d.write = true ∧ writable m a x := by
  simp only [writes, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl <;> obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
  · exact ⟨rfl, by simpa using outByte he 0 j (by decide) (List.mem_range.mp hj)⟩
  · exact ⟨rfl, outByte he 8 j (by decide) (List.mem_range.mp hj)⟩

private theorem saveOnStack {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {d : DataAccess} (h : d ∈ saveAccesses e ∨ d ∈ restoreAccesses e) {p : Val}
    (hd : p ∈ d.addresses) : stack e p := by
  rcases h with h | h
  all_goals
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp h
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hd
    apply addrSlot e n j ha.1.bound _ (List.mem_range.mp hj)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem observedAllowed {e : Env} {m : Memory} {a : Args} (he : Entry m a)
    (ha : admitted e m a) (c : Complete e m a) (w : Bool) (x : Val)
    (hx : x ∈ dataBytes e w (observe e.cpu ((path e a).map Prod.snd))) :
    if w then writable m a x else readable m a x := by
  unfold dataBytes at hx
  rw [rawTrace c] at hx
  obtain ⟨raw, exposed⟩ := List.mem_filter.mp hx
  obtain ⟨d, hd, addressIn⟩ := List.mem_flatMap.mp raw
  obtain ⟨hd, sameWrite⟩ := List.mem_filter.mp hd
  simp only [accesses, List.mem_append, List.mem_singleton] at hd
  rcases hd with ((save | input) | output) | restore | ret
  · have hs := saveOnStack ha (Or.inl save) addressIn
    simp [hs] at exposed
  · obtain ⟨kind, valid⟩ := allowedRead he input addressIn
    have hw : w = false := by simpa [kind] using sameWrite
    simp [hw, valid]
  · obtain ⟨kind, valid⟩ := allowedWrite he output addressIn
    have hw : w = true := by simpa [kind] using sameWrite
    simp [hw, valid]
  · have hs := saveOnStack ha (Or.inr restore) addressIn
    simp [hs] at exposed
  · subst d
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp addressIn
    have hs : stack e (sp e + addr j) := by
      simpa [slot] using addrSlot e 0 j ha.1.bound (by decide) (List.mem_range.mp hj)
    simp [returnRead, hs] at exposed

private theorem noCalls (e : Env) (a : Args) :
    calls e (observe e.cpu ((path e a).map Prod.snd)) = [] := by
  apply calls_eq_nil_of_no_call
  intro x hx
  have hi := observe_mem_snd hx
  have h : ((path e a).map Prod.snd).all (fun i => !isCall i) = true := by
    rcases a with ⟨f, p, _, _, _⟩
    cases p <;> cases f <;> rfl
  simpa using List.all_eq_true.mp h _ hi

private theorem deterministic {e : Env} {m : Memory} {a : Args} (c : Complete e m a)
    {f : Cpu} {run : Lantern.Contract.Run} (hx : Exec e f run) :
    f = c.final ∧ run = project e c.final (path e a) := by
  obtain ⟨trace, hw, hc, hr⟩ := hx
  obtain ⟨rfl, rfl⟩ := closes_unique hw hc c.walked.run (closesPath e a)
  exact ⟨rfl, hr⟩

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a he ha
  change Env at e
  obtain ⟨c⟩ := execution e m a he ha
  refine ⟨⟨c.final, project e c.final (path e a), ⟨path e a, c.walked.run, closesPath e a, rfl⟩⟩, ?_⟩
  intro f run hex
  obtain ⟨rfl, rfl⟩ := deterministic c hex
  have out : result m a (project e c.final (path e a)).status c.final.mem.read := by
    unfold project
    rw [c.status, c.memory]
    exact outputResult he ha
  have frame (x : Val) (out : ¬writable m a x) (hs : ¬stack e x) : c.final.mem.read x = m x := by
    rw [c.memory]
    exact outputOutside he ha x out hs
  refine ⟨⟨out, ?_, ?_, ?_, ?_, fun _ => rfl, ?_, ?_, ?_, rfl⟩, c.preserved⟩
  · exact fun x hx => Or.inl (observedAllowed he ha c true x hx)
  · exact fun x hx => Or.inl (observedAllowed he ha c false x hx)
  · exact fun x hwrite _ hstack => frame x hwrite hstack
  · intro _ x hx
    apply frame x
    · intro ho
      have h := he.apart
      unfold Apart at h
      change readable m a x at hx
      unfold readable Within at hx
      unfold writable Within at ho
      omega
    · intro hs
      exact (ha.2.stackApart _ hs).2.1 hx
  · intro callee hc
    change callee ∈ calls e (observe e.cpu ((path e a).map Prod.snd)) at hc
    rw [noCalls] at hc
    exact (List.not_mem_nil hc).elim
  · simp only [project, spec]
    rw [stackPeak c]; exact Nat.le_refl _
  · change (path e a).length ≤ stepBound m a
    exact Nat.le_of_eq (pathSteps e m a)

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ hpub _ ex₁ ex₂
  change Env at e₁ e₂
  obtain ⟨c₁⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨c₂⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨_, rfl⟩ := deterministic c₁ ex₁
  obtain ⟨_, rfl⟩ := deterministic c₂ ex₂
  obtain ⟨base, text, _, bound, _, sp, _⟩ := hpub
  have keep (x : Val) :
      (!(decide (stack e₁ x)) && !(decide (code e₁ x))) =
        (!(decide (stack e₂ x)) && !(decide (code e₂ x))) := by
    have hs : stack e₁ x = stack e₂ x := by unfold stack stackLow; rw [sp, bound]
    have hc : code e₁ x = code e₂ x := by unfold code; rw [base, text]
    simp only [hs, hc]
  have raw : accesses e₁ a = accesses e₂ a := by
    simp [accesses, saveAccesses, restoreAccesses, returnRead, sp]
  have data (w : Bool) :
      dataBytes e₁ w (observe e₁.cpu ((path e₁ a).map Prod.snd)) =
      dataBytes e₂ w (observe e₂.cpu ((path e₂ a).map Prod.snd)) := by
    unfold dataBytes
    rw [rawTrace c₁, rawTrace c₂, raw]
    exact congrArg (fun keep => List.filter keep _) (funext keep)
  exact ⟨data false, data true, (noCalls e₁ a).trans (noCalls e₂ a).symm, rfl,
    (pathSteps e₁ m₁ a).trans (pathSteps e₂ m₁ a).symm⟩

def controlExecution (e : Env) (f : Cpu) (pcs : List Val) : Prop :=
  ∃ trace : List (Val × Instr), Lantern.Models.X86_64.Run e.fetch e.cpu trace f ∧ closes 0 trace = true ∧
    pcs = trace.map Prod.fst

theorem controlTrace : NodeEth1Check.ControlTrace machine controlExecution := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hpub _ ex₁ ex₂
  obtain ⟨c₁⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨c₂⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hw₁, hc₁, rfl⟩ := ex₁
  obtain ⟨t₂, hw₂, hc₂, rfl⟩ := ex₂
  have h₁ := (closes_unique hw₁ hc₁ c₁.walked.run (closesPath e₁ a)).1
  have h₂ := (closes_unique hw₂ hc₂ c₂.walked.run (closesPath e₂ a)).1
  rw [h₁, h₂]
  change SamePublic e₁ e₂ at hpub
  unfold linear
  rw [hpub.1]

end Lantern.Proofs.X86_64.lantern_node_eth1_check
