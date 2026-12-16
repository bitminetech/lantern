import LanternProofs.RISCV64.CheckpointBlock.Safety


noncomputable section
set_option maxRecDepth 262144

namespace Lantern.Proofs.RISCV64.CheckpointBlock

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

open Lantern.Reference.CheckpointBlock

open Lantern.Reference.Ancestor (Args argsList Shape Readable Writable)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

open _root_.Lantern.RISCV64.lantern_get_total_active_balance (isRet isCall mkEvent)
open Lantern.Reference.Ancestor (index target)
set_option maxRecDepth 120000


open _root_.Lantern.Proofs.RISCV64.BuilderPaymentQuorum (cpuPut_reg_ne cpuPut_reg_eq canReadSpan_of Saved regKept)
variable {g : Bool} {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : Site}
  {u w z : SailMachine} {s t f : CPU} {xs : List (Nat × Addr)}

structure Instance extends Contract.Env where
  link : Site

def machine : Lantern.Contract.Machine Args where
  Env := Instance
  Final := Final
  admissible p m a := ∃ g, Layout g p.toEnv a p.link ∧ Valid g p.toEnv m a
  stack p := stack p.toEnv
  exec p := Exec p.toEnv
  returned p f := Returned p.toEnv f ∧ f.cpu.reg 1 = p.toEnv.cpu.reg 1
  samePublic p q := SamePublic p.toEnv q.toEnv ∧ p.link = q.link

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro p m a he ha
  obtain ⟨g,h,v⟩ := ha
  obtain ⟨u,s,z,f,pr,ok,walk⟩ := execution h v he
  obtain ⟨call,space,bound⟩ := safety h v he pr
  have safe := data h v he pr
  generalize trace g p.toEnv m a p.link u s = es at walk call space bound safe
  refine ⟨⟨⟨z,f⟩,project p.toEnv f es,es,?_,rfl⟩,?_⟩
  · rw [h.run];exact walk
  intro fin run ex
  obtain ⟨l,hw,rfl⟩ := ex
  rw [h.run] at hw
  obtain ⟨_,eq,rfl⟩ := unique hw walk
  change fin.cpu = f at eq
  change spec.Guarantees .riscv64 stepBound (stack p.toEnv) m a (project p.toEnv fin.cpu l) ∧
    Returned p.toEnv fin ∧ fin.cpu.reg 1 = p.toEnv.cpu.reg 1
  unfold Returned
  rw [eq]
  refine ⟨⟨ok.ok,fun q hq => Or.inl (safe true q hq),fun q hq => Or.inl (safe false q hq),
    fun q hq _ ns => ok.frame q hq ns,fun _ _ x => x.elim,fun _ => rfl,?_,?_,bound,rfl⟩,
    ⟨ok.pc,ok.regs⟩,ok.ra⟩
  · intro name mem
    change name ∈ calls p.toEnv l at mem
    rw [call] at mem
    unfold names at mem
    split at mem
    · exact mem
    · contradiction
  · have eq : depth g = spec.stackBound .riscv64 m a := by
      rfl
    exact Nat.le_trans space (Nat.le_of_eq eq)

theorem same {p q : Instance} {n : Lantern.Reference.Memory}
    (he : Entry m a) (hn : Entry n a)
    (am : machine.admissible p m a) (an : machine.admissible q n a)
    (pub : machine.samePublic p q) (eq : ∀ x, Readable a x → m x = n x)
    {ys zs : List Event}
    (wm : p.toEnv.execRun p.toEnv.sail p.toEnv.cpu u s ys) (wn : q.toEnv.execRun q.toEnv.sail q.toEnv.cpu w t zs) :
    ys = zs ∧ calls p.toEnv ys = calls q.toEnv zs := by
  obtain ⟨g,h,v⟩ := am
  obtain ⟨g',h',v'⟩ := an
  have ge := h'.chosen.trans h.chosen.symm
  subst g'
  obtain ⟨b,i,_,_,pr,_,walk⟩ := execution h v he
  obtain ⟨b',i',_,_,pr',_,walk'⟩ := execution h' v' hn
  rw [h.run] at wm
  rw [h'.run] at wn
  rw [(unique wm walk).2.2,(unique wn walk').2.2]
  refine ⟨?_,?_⟩
  case refine_2 =>
    rw [(safety h v he pr).1,(safety h' v' hn pr').1]
    unfold names high; rw [epoch he eq]
  have base := pub.1.1
  have sp := pub.1.2.2.2.2.2.2.1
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
    have sub : subLog g p.toEnv a p.link b i = subLog g q.toEnv a q.link b' i' := by
      unfold subLog
      rw [← ts]
      exact Ancestor.pathByWords ce (congrArg Site.callee pub.2)
        (pr.sp.trans (lo.trans pr'.sp.symm)) st tgt idx
    simp only [trace,ite_eq_left test,ite_eq_left test',sub]
    simp only [preLog,lastLog,low,base,sp,pub.2]
  · have test' : high n a ≠ 0 := fun hn => test (sameHigh.trans hn)
    simp only [trace,ite_eq_right test,ite_eq_right test',early,lastLog,low,base,sp,pub.2]

theorem publicTrace : spec.PublicTrace machine := by
  intro p q m n a s t r u he hn am an pub eq ex ex'
  obtain ⟨l,w,rfl⟩ := ex
  obtain ⟨l',w',rfl⟩ := ex'
  obtain ⟨hl,hc⟩ := same he hn am an pub (fun x hx => eq x hx (fun z => z)) w w'
  subst l'
  have hp := pub.1
  have hd (b : Bool) : dataBytes p.toEnv b l = dataBytes q.toEnv b l := by
    simp only [dataBytes,stack,image,hp.1,hp.2.1,hp.2.2.2.1,hp.2.2.2.2.2.2.1]
  exact ⟨hd false,hd true,hc,rfl,rfl⟩

def controlExecution (p : Instance) (f : Final) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ tr, p.toEnv.execRun p.toEnv.sail p.toEnv.cpu f.sail f.cpu tr ∧ pcs = tr.map Event.pc

abbrev ControlTrace := Lantern.Reference.CheckpointBlock.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro p q m n a s t r u he hn am an pub eq ex ex'
  obtain ⟨l,w,rfl⟩ := ex
  obtain ⟨l',w',rfl⟩ := ex'
  exact congrArg (List.map Event.pc) (same he hn am an pub (fun x hx => eq x hx (fun z => z)) w w').1

end Lantern.Proofs.RISCV64.CheckpointBlock
