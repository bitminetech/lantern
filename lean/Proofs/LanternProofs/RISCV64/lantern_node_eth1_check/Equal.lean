import LanternProofs.RISCV64.lantern_node_eth1_check.Leave

namespace Lantern.Proofs.RISCV64.lantern_node_eth1_check

open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodeEth1Check
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2200000

def events (e : Env) (a : Args) : List Event :=
  [row e 0 (e.cpu.reg 2#5)] ++ saveRows e 11 ++ indexRows e a ++ flagRows e a ++ publishRows e a ++ leaveRows e a

structure Complete (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  final : Final
  preReturn : Cursor e a (publishEnd a+24)
  exited : Exited e m a preReturn final
  walked : SailWalk e.canRead e.sail e.cpu final.sail final.cpu (events e a)
  system : SystemRegistersAgree e.sail final.sail

theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a)
    (ha : admitted e m a) : Nonempty (Complete e m a) := by
  obtain ⟨s,sm,sc⟩ := initialCursor ha
  obtain ⟨t,setup,ht⟩ := frameBegin ha s sc
  obtain ⟨u,saved,hu⟩ := frameSaves ha t ht 11 (by decide)
  have arg : u.cpu.reg 10#5 = addr a.state := by
    have arg := ha.2.argRegs 0 (by change 0 < 2; decide)
    have preserves := hu.arg
    exact preserves.trans arg
  obtain ⟨v,opened,hv,ix,firstFlag⟩ := readIndex he ha u ⟨hu,arg⟩
  obtain ⟨w,checked,hw,ix',flag⟩ := selectFlag he ha v hv ix firstFlag
  obtain ⟨x,published,hx⟩ := publishWords he ha w hw ix' flag
  obtain ⟨pre,f,exited,returned,sys⟩ := leave ha x hx
  have all := (((setup.append saved).append opened).append checked).append published
  have walk := all.walk _ _ _ returned
  rw [sm,sc] at walk
  have system := all.sys.trans sys
  rw [sm] at system
  exact ⟨⟨f,pre,exited,walk,system⟩⟩

def stackAccess (e : Env) (w : Bool) (ns : List Nat) : List DataAccess :=
  ns.map (fun i => ⟨w,slot e (8 * i),8⟩)

def inputAccess (a : Args) : List DataAccess :=
  [⟨false,addr (a.state + indexOffset a.preset),8⟩] ++
    (if compares a.fork then [⟨false,addr (a.state+requestsOffset a.preset),8⟩] else [])

def outputAccess (a : Args) : List DataAccess := [writeAccess a 0,writeAccess a 8]

theorem rawTrace (e : Env) (a : Args) :
    (events e a).flatMap Event.accesses = stackAccess e true (List.range 11) ++
      inputAccess a ++ outputAccess a ++ stackAccess e false (List.range 11) := by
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
  have v : e.cpu.reg 2#5 - low e = (96 : BitVec 64) := by rw [lowEq ha]; bv_omega
  have z : e.cpu.reg 2#5 - e.cpu.reg 2#5 = (0 : BitVec 64) := by bv_omega
  change (List.map (fun ev => (e.cpu.reg 2#5-ev.sp).toNat) (events e a)).foldl max 0 = 96
  have pattern : (events e a).map (fun ev => (e.cpu.reg 2#5-ev.sp).toNat) =
      (e.cpu.reg 2#5-e.cpu.reg 2#5).toNat :: (List.replicate (stepBound m a-2) ((e.cpu.reg 2#5-low e).toNat) ++
        [(e.cpu.reg 2#5-e.cpu.reg 2#5).toNat]) := by
    rcases a with ⟨f,p,_,_,_⟩
    cases p <;> cases f <;> rfl
  rw [pattern, v, z]
  rcases a with ⟨f,p,_,_,_⟩
  cases p <;> cases f <;> rfl

private theorem stackData {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {w : Bool} {d : DataAccess} (hd : d ∈ stackAccess e w (List.range 11))
    {q : Address} (hq : q ∈ d.addresses) : stack e q := by
  obtain ⟨n,member,rfl⟩ := List.mem_map.mp hd
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  have hn := List.mem_range.mp member
  exact slotByte ha (n := 8*n) (by omega) (List.mem_range.mp hj)

private theorem inputData {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    {d : DataAccess} (hd : d ∈ inputAccess a) {q : Address}
    (hq : q ∈ d.addresses) : d.write = false ∧ readable m a q := by
  simp only [inputAccess, List.mem_append, List.mem_singleton] at hd
  rcases hd with rfl | tail
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
    exact ⟨rfl, addr_within_sub he.stateFits (Nat.le_trans (indexBound a.preset a.fork) he.fixedFits) (List.mem_range.mp hj)⟩
  · cases h : compares a.fork with
    | false => simp [h] at tail
    | true =>
      have eq : d = ⟨false, addr (a.state+requestsOffset a.preset),8⟩ := by simpa [h] using tail
      subst d
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
      exact ⟨rfl, addr_within_sub he.stateFits (Nat.le_trans (requestsBound a.preset a.fork h) he.fixedFits) (List.mem_range.mp hj)⟩

private theorem outputData {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    {d : DataAccess} (hd : d ∈ outputAccess a) {q : Address}
    (hq : q ∈ d.addresses) : d.write = true ∧ writable m a q := by
  simp only [outputAccess, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl <;> obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
  · exact ⟨rfl, outputWordAllowed he (j := 0) (by decide) (List.mem_range.mp hj)⟩
  · exact ⟨rfl, outputWordAllowed he (j := 8) (by decide) (List.mem_range.mp hj)⟩

private theorem allowed {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    (ha : admitted e m a) (w : Bool) (q : Address)
    (inside : q ∈ dataBytes e w (events e a)) : if w then writable m a q else readable m a q := by
  unfold dataBytes at inside
  rw [rawTrace] at inside
  obtain ⟨raw,exposed⟩ := List.mem_filter.mp inside
  obtain ⟨d,belongs,hq⟩ := List.mem_flatMap.mp raw
  obtain ⟨hd,kind⟩ := List.mem_filter.mp belongs
  simp only [List.mem_append] at hd
  rcases hd with ((save | inputs) | output) | restore
  · have no := stackData ha save hq; simp [no] at exposed
  · obtain ⟨hr,used⟩ := inputData he inputs hq
    have hw : w = false := by simpa [hr] using kind
    simp [hw,used]
  · obtain ⟨hr,used⟩ := outputData he output hq
    have hw : w = true := by simpa [hr] using kind
    simp [hw,used]
  · have no := stackData ha restore hq; simp [no] at exposed

private theorem deterministic {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (c : Complete e m a) {f : Final} {run : Lantern.Contract.Run}
    (ex : Exec e f run) : f = c.final ∧ run = project e c.final.cpu (events e a) := by
  obtain ⟨trail, walk, rfl⟩ := ex
  rw [ha.1.execRun] at walk
  obtain ⟨hss, hcpu, htrail⟩ := GenericSailWalk.unique walk c.walked
  refine ⟨?_, ?_⟩
  · have eta : c.final = ⟨c.final.sail, c.final.cpu⟩ := by cases c.final; rfl
    cases f
    rw [← hss, ← hcpu] at eta
    exact eta.symm
  · rw [hcpu, htrail]

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a he ha
  change Env at e
  obtain ⟨c⟩ := execution e m a he ha
  refine ⟨⟨c.final, project e c.final.cpu (events e a), ⟨events e a, ?_, rfl⟩⟩, ?_⟩
  · rw [ha.1.execRun]; exact c.walked
  intro f run hex
  obtain ⟨rfl,rfl⟩ := deterministic ha c hex
  have status : (project e c.final.cpu (events e a)).status = 0 :=
    congrArg BitVec.toNat c.exited.status
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, fun _ => rfl, ?_, ?_, ?_, rfl⟩, ⟨c.exited.abi,c.system⟩⟩
  · rw [status]; exact c.exited.output.result
  · exact fun q h => Or.inl (allowed he ha true q h)
  · exact fun q h => Or.inl (allowed he ha false q h)
  · exact fun q ho _ hs => c.exited.output.outside q hs ho
  · intro _ q hq
    exact c.exited.output.outside q (fun hs => (ha.2.stackApart _ hs).2.1 hq) (awayFromState he hq)
  · intro name hc
    change name ∈ calls e (events e a) at hc
    rw [noCalls] at hc
    exact (List.not_mem_nil hc).elim
  · simp only [project, spec]
    rw [stackPeak (e := e) (m := m) (a := a) ha]
    exact Nat.le_refl _
  · exact Nat.le_of_eq (eventCount e a m)

theorem sameEvents {e₁ e₂ : Env} (a : Args) (pub : SamePublic e₁ e₂) :
    events e₁ a = events e₂ a := by
  obtain ⟨base,_,_,_,_,_,sp,_⟩ := pub
  change e₁.cpu.reg 2#5 = e₂.cpu.reg 2#5 at sp
  have lowEq : low e₁ = low e₂ := congrArg (fun sp : Addr => addr (sp.toNat-96)) sp
  have slotEq (i : Nat) : slot e₁ i = slot e₂ i := congrArg (fun sp : Addr => addr (sp.toNat-96 + i)) sp
  have rowEq (i : Nat) (p : Addr) (xs : List DataAccess) : row e₁ i p xs = row e₂ i p xs := by
    simp only [row,base]
  simp only [events,saveRows,indexRows,fieldRows,flagRows,publishRows,leaveRows,loadRows,rowEq,lowEq,slotEq,sp]

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ run₁ run₂ he₁ he₂ ha₁ ha₂ pub _ ex₁ ex₂
  obtain ⟨c₁⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨c₂⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨_, rfl⟩ := deterministic ha₁ c₁ ex₁
  obtain ⟨_, rfl⟩ := deterministic ha₂ c₂ ex₂
  have eventsMatch := sameEvents a pub
  obtain ⟨hb, ht, _, hbound, _, _, hsp, _⟩ := pub
  have data (w : Bool) : dataBytes e₁ w (events e₁ a) = dataBytes e₂ w (events e₂ a) := by
    rw [eventsMatch]
    simp only [dataBytes, Lantern.Proofs.RISCV64.Contract.image, stack, hb, ht, hbound, hsp]
  exact ⟨data false, data true, (noCalls e₁ a).trans (noCalls e₂ a).symm, rfl,
    congrArg List.length eventsMatch⟩

def controlExecution (e : Env) (f : Final) (pcs : List Address) : Prop :=
  ∃ trail, SailWalk e.canRead e.sail e.cpu f.sail f.cpu trail ∧ pcs = trail.map Event.pc

theorem controlTrace : NodeEth1Check.ControlTrace machine controlExecution := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ pub _ ex₁ ex₂
  obtain ⟨c₁⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨c₂⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨e₁s, ex₁, rfl⟩ := ex₁
  obtain ⟨e₂s, ex₂, rfl⟩ := ex₂
  rw [(GenericSailWalk.unique ex₁ c₁.walked).2.2, (GenericSailWalk.unique ex₂ c₂.walked).2.2, sameEvents a pub]

end Lantern.Proofs.RISCV64.lantern_node_eth1_check
