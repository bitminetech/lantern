import LanternProofs.X86_64.BuilderPaymentQuorum.Steps
import LanternProofs.X86_64.CheckpointBlock.Safety


namespace Lantern.Proofs.X86_64.CheckpointBlock

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.CheckpointBlock
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem


open Lantern.Reference.Ancestor (Args argsList Shape Readable Writable)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

open Lantern.Reference.Ancestor (index target)
open BuilderPaymentQuorum (Clean Saved run_mono run_append bytesLoaded_of_agree offset_lt)
open Lantern.X86_64.Ancestor (floatingState)
variable {g : Bool} {e : Contract.Env} {m : Memory} {a : Args} {c : Val}
  {s t f : Cpu} {xs : List (Nat × Val)}

structure Instance extends Contract.Env where
  link : Val

def machine : Lantern.Contract.Machine Args where
  Env := Instance
  Final := Cpu
  admissible p m a := ∃ g, Layout g p.toEnv a p.link ∧ Valid p.toEnv m a
  stack p := stack p.toEnv
  exec p := Exec p.toEnv
  returned p f := Returned p.toEnv f ∧ floatingState f = floatingState p.toEnv.cpu
  samePublic p q := SamePublic p.toEnv q.toEnv ∧ p.link = q.link

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro p m a he ha
  obtain ⟨g,h,v⟩ := ha
  obtain ⟨u,t,pr,ok,chunk,cl⟩ := execution h v he
  have len := short g p.toEnv m a p.link u
  generalize log g p.toEnv m a p.link u = l at chunk cl len
  refine ⟨⟨t,project p.toEnv t l,l,chunk.run,cl,rfl⟩,?_⟩
  intro f run ex
  obtain ⟨tr,hw,hc,rfl⟩ := ex
  obtain ⟨rfl,rfl⟩ := closes_unique hw hc chunk.run cl
  have safe := data h v he pr chunk.data
  refine ⟨⟨ok.ok,fun q hq => Or.inl (safe true q hq),fun q hq => Or.inl (safe false q hq),
    fun q hq _ ns => ok.frame q hq ns,fun _ _ z => z.elim,fun _ => rfl,?_,?_,len,rfl⟩,ok.abi,ok.fp⟩
  · intro name mem
    change name ∈ calls p.toEnv (obs p.toEnv.cpu tr) at mem
    rw [chunk.callsEq] at mem
    unfold names at mem
    split at mem
    · exact mem
    · contradiction
  · have eq : depth g = spec.stackBound .x86_64 m a := by
      rfl
    exact Nat.le_trans (BuilderPaymentQuorum.foldl_max_le
      (fun x : Cpu × Instr => (p.toEnv.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat)
      _ 0 (depth g) (Nat.zero_le _) chunk.bound) (Nat.le_of_eq eq)

theorem same {p q : Instance} {n : Lantern.Reference.Memory}
    (he : Entry m a) (hn : Entry n a)
    (am : machine.admissible p m a) (an : machine.admissible q n a)
    (pub : machine.samePublic p q) (eq : ∀ x, Readable a x → m x = n x)
    {l r : Log} (wm : Run p.toEnv.fetch p.toEnv.cpu l s) (cm : closes 0 l = true)
    (wn : Run q.toEnv.fetch q.toEnv.cpu r t) (cn : closes 0 r = true) :
    l = r ∧ accessList (obs p.toEnv.cpu l) = accessList (obs q.toEnv.cpu r) ∧
      calls p.toEnv (obs p.toEnv.cpu l) = calls q.toEnv (obs q.toEnv.cpu r) := by
  obtain ⟨g,h,v⟩ := am
  obtain ⟨g',h',v'⟩ := an
  have ge := h'.chosen.trans h.chosen.symm
  subst g'
  obtain ⟨u,_,pr,_,walk,cl⟩ := execution h v he
  obtain ⟨u',_,pr',_,walk',cl'⟩ := execution h' v' hn
  rw [(closes_unique wm cm walk.run cl).1,(closes_unique wn cn walk'.run cl').1,
    walk.callsEq,walk'.callsEq,walk.data,walk'.data]
  have base := pub.1.1
  have sp := pub.1.2.2.2.2.2.1
  have lo : low g p.toEnv = low g q.toEnv := by rw [low,low,sp]
  have ts : tmp g p.toEnv = tmp g q.toEnv := by rw [tmp,tmp,lo]
  have sameHigh : high m a = high n a := by unfold high; rw [epoch he eq]
  by_cases test : high m a = 0
  · have test' : high n a = 0 := sameHigh.symm.trans test
    have pr := pr test
    have pr' := pr' test'
    obtain ⟨inp,ce⟩ := prepared test h v he pr.cells
    have inp' := (prepared test' h' v' hn pr'.cells).1
    rw [← ts] at inp'
    obtain ⟨st,tgt,idx⟩ := publicWords he inp inp' eq
    have b : subLog g p.toEnv a p.link u = subLog g q.toEnv a q.link u' ∧
        subData g p.toEnv a p.link u = subData g q.toEnv a q.link u' := by
      unfold subLog subData
      rw [← ts]
      exact Lantern.X86_64.Ancestor.pathByWords ce pub.2
        (pr.sp.trans (lo.trans pr'.sp.symm)) st tgt idx
    simp only [log,items,names,ite_eq_left test,ite_eq_left test',b.1,b.2]
    simp only [preLog,preData,tailLog,
      tailData,caller,disp,low,base,sp,pub.2,and_self]
  · have test' : high n a ≠ 0 := fun hn => test (sameHigh.trans hn)
    simp only [log,items,names,ite_eq_right test,ite_eq_right test',early,tailLog,tailData,
      caller,disp,low,base,sp,pub.2,and_self]

theorem publicTrace : spec.PublicTrace machine := by
  intro p q m n a s t r u he hn am an pub eq ex ex'
  obtain ⟨l,w,cl,rfl⟩ := ex
  obtain ⟨l',w',cl',rfl⟩ := ex'
  obtain ⟨hl,ha,hc⟩ := same he hn am an pub (fun x hx => eq x hx (fun z => z)) w cl w' cl'
  have hd (b : Bool) : dataBytes p.toEnv b (obs p.toEnv.cpu l) = dataBytes q.toEnv b (obs q.toEnv.cpu l') := by
    obtain ⟨base,text,_,bound,_,sp,_⟩ := pub.1
    unfold dataBytes
    rw [ha]
    simp only [stack,stackLow,Contract.code,base,text,bound,sp]
    rfl
  exact ⟨hd false,hd true,hc,rfl,congrArg List.length hl⟩

def controlExecution (p : Instance) (f : Cpu) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ tr, Run p.toEnv.fetch p.toEnv.cpu tr f ∧ closes 0 tr = true ∧ pcs = tr.map Prod.fst

abbrev ControlTrace := Lantern.Reference.CheckpointBlock.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro p q m n a s t r u he hn am an pub eq ex ex'
  obtain ⟨l,w,cl,rfl⟩ := ex
  obtain ⟨l',w',cl',rfl⟩ := ex'
  exact congrArg (List.map Prod.fst) (same he hn am an pub (fun x hx => eq x hx (fun z => z)) w cl w' cl').1

end Lantern.Proofs.X86_64.CheckpointBlock
