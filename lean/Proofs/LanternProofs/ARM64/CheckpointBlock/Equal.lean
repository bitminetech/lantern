import LanternProofs.ARM64.CheckpointBlock.Safety


namespace Lantern.Proofs.ARM64.CheckpointBlock

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.CheckpointBlock Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem


open Lantern.Reference.Ancestor (Args argsList Shape Readable Writable)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

open Lantern.Proofs.ARM64.lantern_app_store_slot (event get put getPutSame getPutOther getPc getNext pcAt advancePcAt)
open BuilderPaymentQuorum (canRead_of_perm_mono canWrite_of_perm_eq codeLoaded_of_mem_eq)
open Lantern.Reference.Ancestor (index target)

variable {g : Bool} {e : Contract.Env} {m : Lantern.Reference.Memory} {a : Args}
    {c : BitVec 64} {mem : Arm64.Memory} {xs : List (Nat × Lantern.Reference.Address)}

variable {s t : State}

open Lantern.ARM64.Ancestor (floatingState)

structure Instance extends Contract.Env where
  link : BitVec 64

def machine : Lantern.Contract.Machine Args where
  Env := Instance
  Final := State
  admissible p m a := ∃ g, Layout g p.toEnv a p.link ∧ Valid g p.toEnv m a
  stack p := stack p.toEnv
  exec p := Exec p.toEnv
  returned p f := Returned p.toEnv f ∧ floatingState f = floatingState p.toEnv.state
  samePublic p q := SamePublic p.toEnv q.toEnv ∧ p.link = q.link

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro p m a he ha
  obtain ⟨g,h,v⟩ := ha
  obtain ⟨u,t,pr,walk,retOk,fp,out,frm⟩ := execution h v he
  have safe := safety h v he pr
  generalize trace g p.toEnv m a p.link u = l at walk safe
  refine ⟨⟨t,project p.toEnv t l,l,walk,rfl⟩,?_⟩
  intro f run ex
  obtain ⟨tr,hw,rfl⟩ := ex
  obtain ⟨rfl,rfl⟩ := DWalk.unique hw walk
  refine ⟨⟨out,fun q hq => Or.inl (safe.access true q hq),fun q hq => Or.inl (safe.access false q hq),
    fun q hq _ ns => frm q hq ns,fun _ _ z => z.elim,fun _ => rfl,?_,?_,safe.bound,rfl⟩,retOk,fp⟩
  · intro name mem
    change name ∈ calls p.toEnv tr at mem
    rw [safe.invoked] at mem
    unfold names at mem
    split at mem
    · exact mem
    · contradiction
  · have eq : depth g = spec.stackBound .arm64 m a := by
      rfl
    exact Nat.le_trans safe.space (Nat.le_of_eq eq)

theorem same {p q : Instance} {n : Lantern.Reference.Memory}
    (he : Entry m a) (hn : Entry n a)
    (am : machine.admissible p m a) (an : machine.admissible q n a)
    (pub : machine.samePublic p q) (eq : ∀ x, Readable a x → m x = n x)
    {l r : List Event} (wm : DWalk p.toEnv.prog p.toEnv.mkEvent 0 p.toEnv.state s l)
    (wn : DWalk q.toEnv.prog q.toEnv.mkEvent 0 q.toEnv.state t r) :
    l = r ∧ calls p.toEnv l = calls q.toEnv r := by
  obtain ⟨g,h,v⟩ := am
  obtain ⟨g',h',v'⟩ := an
  have ge := h'.chosen.trans h.chosen.symm
  subst g'
  obtain ⟨u,_,pr,walk,_⟩ := execution h v he
  obtain ⟨u',_,pr',walk',_⟩ := execution h' v' hn
  rw [(DWalk.unique wm walk).2,(DWalk.unique wn walk').2]
  refine ⟨?_,?_⟩
  case refine_2 =>
    rw [(safety h v he pr).invoked,(safety h' v' hn pr').invoked]
    unfold names high; rw [epoch he eq]
  have base := pub.1.1
  have sp := pub.1.2.2.2.2.2.1
  have lo : low g p.toEnv = low g q.toEnv := by rw [low,low,sp]
  have ts : tmp g p.toEnv = tmp g q.toEnv := by rw [tmp,tmp,lo]
  have sameHigh : high m a = high n a := by unfold high; rw [epoch he eq]
  by_cases test : high m a = 0
  · have test' : high n a = 0 := sameHigh.symm.trans test
    have pr := pr test
    have pr' := pr' test'
    obtain ⟨inp,ce⟩ := prepared test v he pr.cells
    have inp' := (prepared test' v' hn pr'.cells).1
    rw [← ts] at inp'
    obtain ⟨st,tgt,idx⟩ := publicWords he inp inp' eq
    have b : body g p.toEnv a p.link u = body g q.toEnv a q.link u' := by
      unfold body
      rw [← ts]
      exact Lantern.ARM64.Ancestor.pathByWords ce pub.2
        (pr.sp.trans (lo.trans pr'.sp.symm)) st tgt idx
    simp only [trace,ite_eq_left test,ite_eq_left test',b]
    simp only [before,ending,pcAt,low,base,sp,pub.2]
  · have test' : high n a ≠ 0 := fun hn => test (sameHigh.trans hn)
    simp only [trace,ite_eq_right test,ite_eq_right test',early,ending,pcAt,low,base,sp,pub.2]

theorem publicTrace : spec.PublicTrace machine := by
  intro p q m n a s t r u he hn am an pub eq ex ex'
  obtain ⟨l,w,rfl⟩ := ex
  obtain ⟨l',w',rfl⟩ := ex'
  obtain ⟨hl,hc⟩ := same he hn am an pub (fun x hx => eq x hx (fun z => z)) w w'
  subst l'
  have hp := pub.1
  have hd (b : Bool) : dataBytes p.toEnv b l = dataBytes q.toEnv b l := by
    simp only [dataBytes,stack,image,hp.1,hp.2.1,hp.2.2.2.1,hp.2.2.2.2.2.1]
  exact ⟨hd false,hd true,hc,rfl,rfl⟩

def controlExecution (p : Instance) (f : State) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ tr, DWalk p.toEnv.prog p.toEnv.mkEvent 0 p.toEnv.state f tr ∧ pcs = tr.map Event.pc

abbrev ControlTrace := Lantern.Reference.CheckpointBlock.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro p q m n a s t r u he hn am an pub eq ex ex'
  obtain ⟨l,w,rfl⟩ := ex
  obtain ⟨l',w',rfl⟩ := ex'
  exact congrArg (List.map Event.pc) (same he hn am an pub (fun x hx => eq x hx (fun z => z)) w w').1

end Lantern.Proofs.ARM64.CheckpointBlock
