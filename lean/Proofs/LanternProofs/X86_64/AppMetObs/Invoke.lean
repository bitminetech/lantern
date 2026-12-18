import LanternProofs.X86_64.AppMetObs.Nested
namespace Lantern.X86_64.AppMetObs

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.AppMetObs Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Lantern.Proofs.X86_64.lantern_node_eth1_check
  (slot sp retAddr push pop subSp addSp moveSp pushState popState pushStep popStep subStep addStep
    savedWords frameMemory frameWord frameReturnWord stackHeight writeOutside)

open Lantern.Proofs.X86_64.lantern_metrics_observe
  (linkedCode instructions Placement path footprint pathPublic footprintPublic pathNoCalls
   pathCloses pathLength chosenPublic replay footprintPermitted)

variable {e : Env} {m : Memory} {a : Args} {s b : Cpu} {i : Nat}

open Lantern.Proofs.X86_64.BalanceChurn
  (bytesLoaded_of_agree readSize_q_writeN_self run_mono step_call_rel run_append closes_call_compose)

private theorem run_last_ret_ms_none {fetch : Cpu → Option Instr} {calleeBase : Val}
    (hfetch_bound : ∀ s i, fetch s = some i → (s.rip - calleeBase).toNat < 75) :
    ∀ {s f : Cpu} {tr : List (Val × Instr)},
      Run fetch s tr f → (hne : tr ≠ []) →
      (tr.map Prod.snd).getLast (by simp [hne]) = Lantern.Proofs.X86_64.lantern_metrics_observe.returnInst →
      ¬((f.rip - calleeBase).toNat < 75) → f.ms = none
  | _, _, _, .nil _, hne, _, _ => absurd rfl hne
  | s, f, _, .step hlive hf hrest, _, hlast, hfrip => by
    cases hrest with
    | nil f =>
      simp only [List.map_cons, List.map_nil, List.getLast_singleton] at hlast
      subst hlast
      have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
      by_cases hcan : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
      · rw [Lantern.Proofs.X86_64.lantern_metrics_observe.retStep s hlive hcan];exact hlive
      · exfalso
        have hf_eq : X86.step Lantern.Proofs.X86_64.lantern_metrics_observe.returnInst s = s.halt (.unimplemented "non-canonical return address (#GP(0) in hardware)") := by
          simp [Lantern.Proofs.X86_64.lantern_metrics_observe.returnInst, X86.step, hstop, Op.lockIllegal, Cpu.readMem, hcan]
        have hrip_eq : (X86.step Lantern.Proofs.X86_64.lantern_metrics_observe.returnInst s).rip = s.rip := by rw [hf_eq]; simp [Cpu.halt, hlive]
        rw [hrip_eq] at hfrip
        exact hfrip (hfetch_bound s Lantern.Proofs.X86_64.lantern_metrics_observe.returnInst hf)
    | step hlive2 hf2 hrest2 =>
      exact run_last_ret_ms_none hfetch_bound (.step hlive2 hf2 hrest2) (by simp)
        (by simpa using hlast) hfrip

def calleeLog (e : Env) (m : Memory) (a : Args) := path (view e a) m a.plan
def calleeData (e : Env) (m : Memory) (a : Args) := footprint (view e a) m a.plan

def callPath (e : Env) (m : Memory) (a : Args) (tr : Log) :=
  (e.base+addr 4,i4 (displacement e a))::(calleeLog e m a ++ tr)

def callData (e : Env) (m : Memory) (a : Args) (xs : List DataAccess) :=
  ⟨true,slot e 16,8⟩::(calleeData e m a ++ xs)

structure Frame (e : Env) (a : Args) (mem : Mem) : Prop where
  outside : ∀ q, ¬Writable a q → ¬stack e q → mem.read q = e.cpu.mem.read q
  word : mem.readSize .q (sp e) = retAddr e

theorem invoke (ha : admitted e m a) (he : Entry m a) (h : At e s 4 e.cpu.mem)
    (idx : s.regs.get .rdi = addr a.plan.histogram) (ptr : s.regs.get .rsi = addr a.plan.selector)
    (out : s.regs.get .rdx = addr a.plan.value) :
    ∃ t, At e t 9 t.mem ∧ Frame e a t.mem ∧
      (∀ g ∈ sysvCalleeSaved, t.regs.get g = s.regs.get g) ∧
      result m a (t.regs.get .rax).toNat t.mem.read ∧
      ∀ ⦃tr xs names⦄, Runs e m a t tr xs names →
        Runs e m a s (callPath e m a tr) (callData e m a xs)
          ("lantern_metrics_observe"::names) := by
  have ra : s.rip + 5#64 = e.base+addr 9 := by rw [h.pc,BitVec.add_assoc];rfl
  have dest : s.rip + 5#64 + displacement e a = a.target := by
    rw [ra]; unfold displacement; bv_omega
  have loc : s.regs.get .rsp - 8#64 = slot e 16 := by rw [h.sp];unfold slot;bv_omega
  have can : canonical a.target = true := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] using
      (ha.1.sub.2 ⟨0,by rw [Lantern.Proofs.X86_64.lantern_metrics_observe.linkedCode_size];decide⟩).1
  obtain ⟨u,hu⟩ : ∃ u, u = step (i4 (displacement e a)) s := ⟨_,rfl⟩
  have facts := step_call_rel s (displacement e a) h.live (by rw [dest];exact can)
  dsimp only at facts
  change u = step (Lantern.Proofs.X86_64.BalanceChurn.i21 (displacement e a)) s at hu
  rw [← hu] at facts
  obtain ⟨live,store,pc,df,rsp,keep⟩ := facts
  rw [ra,loc,h.memory] at store
  rw [loc] at rsp
  have fp : floatingState u = floatingState s := by
    have stop : s.stopped = false := by simp [Cpu.stopped,h.live]
    have canon := dest.symm ▸ can
    rw [hu]
    simp [X86.step,stop,Cpu.push,Size.bytes,show canonical (s.rip+5#64+displacement e a) = true from canon,
      floatingState] <;> exact ⟨rfl,rfl⟩
  have fru : ∀ q, ¬stack e q → u.mem.read q = e.cpu.mem.read q := by
    intro q hs
    rw [store]
    exact writeOutside _ _ _ _ (stackAway ha 16 (by decide) q hs)
  have ret : u.mem.readSize .q (slot e 16) = e.base + addr 9 := by
    rw [store]
    have hslot := slotNat ha
    have high := (sp e).isLt
    exact readSize_q_writeN_self _ _ _ (by unfold Fits;omega)
  have ent := borrow (b := u.mem.read) he (fun q hq =>
    (fru q (fun hs => (ha.2.stackApart q hs).2.1 hq)).trans (ha.2.memory q))
  have valid := childValid ha he fru live (pc.trans dest)
    (df.trans (h.df.trans ha.2.direction)) rsp ret
    ((keep .rdi (by decide)).trans idx) ((keep .rsi (by decide)).trans ptr)
    ((keep .rdx (by decide)).trans out)
  let c := nested e a u
  have same : ∀ q, Readable a q → u.mem.read q = m q :=
    fun q hq => (fru q (fun hs => (ha.2.stackApart q hs).2.1 hq)).trans (ha.2.memory q)
  obtain ⟨ev⟩ := replay c u.mem.read a.plan ent valid
  let t := ev.final
  have abi := ev.abi
  have valT := returns he same ev.result
  have memT := ev.frame
  have run := ev.walk.ran
  have height := ev.walk.stack
  have data := ev.walk.access
  have silent := pathNoCalls c u.mem.read a.plan
  have closed := pathCloses c u.mem.read a.plan
  have liveT : t.ms = none := by
    apply run_last_ret_ms_none (calleeBase := a.target) (fun _ _ h => fetchInside (e:=e) (a:=a) (s:=u) h) run
      (by simp [path,Lantern.Proofs.X86_64.lantern_metrics_observe.finishTrace])
    · simp [path,Lantern.Proofs.X86_64.lantern_metrics_observe.finishTrace,
        Lantern.Proofs.X86_64.lantern_metrics_observe.instrPair]
    · apply fun hi => ha.1.separate _ hi ?_
      change code e t.rip
      have ht : t.rip = u.mem.readSize .q (u.regs.get .rsp) := abi.1.1
      unfold code
      rw [ht,rsp,ret,ha.1.size,bodySize,BitVec.add_comm,BitVec.add_sub_cancel];decide
  have trEq : path c u.mem.read a.plan = calleeLog e m a := pathPublic rfl (chosenEq he same)
  have dataEq : footprint c u.mem.read a.plan = calleeData e m a :=
    footprintPublic (rsp.trans viewSp.symm) (chosenEq he same)
  rw [trEq] at run closed height silent data
  rw [dataEq] at data
  have body : Run e.fetch u (calleeLog e m a) t := run_mono (fetchChild ha u) run
  change accessList (observe u ((calleeLog e m a).map Prod.snd)) = _ at data
  obtain ⟨⟨retpc,retsp,saved,dfT⟩,fpT⟩ := abi
  change t.rip = u.mem.readSize .q (u.regs.get .rsp) at retpc
  rw [rsp,ret] at retpc
  change t.regs.get .rsp = u.regs.get .rsp + 8#64 at retsp
  rw [rsp,show slot e 16 + 8#64 = slot e 8 by unfold slot;bv_omega] at retsp
  refine ⟨t,⟨retpc,retsp,liveT,rfl,fpT.trans (fp.trans h.fp),dfT.trans ha.2.direction.symm⟩,?_,?_,?_,?_⟩
  · constructor
    · intro q hw hs
      exact (memT q hw).trans (fru q hs)
    · unfold retAddr Mem.readSize
      apply Mem.readN_congr
      intro j hj
      change j < 8 at hj
      have st : stack e (sp e + addr j) := by
        simpa [slot] using addrSlot e 0 j ha.1.bound (by decide) hj
      refine (memT _ (fun hw => (ha.2.stackApart _ st).2.2 hw)).trans ?_
      rw [store]
      apply writeOutside
      intro k hk
      change k < 8 at hk
      have sj : (addr j).toNat = j := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      have sk : (addr k).toNat = k := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      unfold slot;bv_omega
  · intro g hg
    have nr : g ≠ .rsp := by intro eq;subst g;simp [sysvCalleeSaved] at hg
    exact (saved g hg).trans (keep g nr)
  · exact valT
  intro tr xs names more
  obtain ⟨f,tail,cl,done,res,frame,acc,nms,spOk⟩ := more
  have obs : observe s ((callPath e m a tr).map Prod.snd) =
      (s,i4 (displacement e a))::(observe u ((calleeLog e m a).map Prod.snd) ++ observe t (tr.map Prod.snd)) := by
    change u = step (i4 (displacement e a)) s at hu
    rw [callPath,List.map_cons,List.map_append,observe,← hu,observe_append,run_foldl_eq body]
  refine ⟨f,?_,?_,done,res,frame,?_,?_,?_⟩
  · unfold callPath
    rw [← h.pc]
    refine .step h.live (encodedFetch ha.1 (by rw [h.memory]; exact loadBytes ha) h.pc (show instrAt (displacement e a) 4 = some (i4 (displacement e a)) from rfl)
      (by rw [bodySize]; change 4+5 ≤ 14; decide)) ?_
    change u = step (i4 (displacement e a)) s at hu
    rw [← hu]
    exact run_append body tail
  · exact closes_call_compose (tPre := []) (pCall := (e.base+addr 4,i4 (displacement e a)))
      (by simp) rfl rfl closed cl
  · rw [obs]
    have one : accessOf (i4 (displacement e a)) s = [⟨true,slot e 16,8⟩] := by rw [← loc];rfl
    simp only [accessList] at data acc ⊢
    rw [List.flatMap_cons,List.flatMap_append,data,acc]
    exact congrArg (· ++ (calleeData e m a ++ xs)) one
  · rw [obs]
    have one : callName e s (i4 (displacement e a)) = some "lantern_metrics_observe" := by
      change some (e.calleeName (s.rip+5#64+(displacement e a))) = _
      rw [dest,ha.1.name]
    change calls e (observe u ((calleeLog e m a).map Prod.snd)) = [] at silent
    simp only [calls,List.filterMap_cons,List.filterMap_append,one] at silent nms ⊢
    rw [silent,nms];rfl
  · rw [obs]
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact heightAt h.sp (by decide)
    rcases List.mem_append.mp hx with hx | hx
    · have small : x.1.regs.get .rsp = u.regs.get .rsp := height x hx
      rw [small,rsp]
      unfold slot sp; bv_omega
    · exact spOk x hx

end Lantern.X86_64.AppMetObs
