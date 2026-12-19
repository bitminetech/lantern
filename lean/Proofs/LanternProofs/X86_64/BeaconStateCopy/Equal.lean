import LanternProofs.StateRelocationFootprint
import LanternProofs.X86_64.BeaconStateCopy.Blocks
namespace Lantern.X86_64.BeaconStateCopy

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.BeaconStateCopy
open Lantern.Reference.StateCopySize (Cursor Scan Part tableBytes cap addrPlus addrMinus addrMul addrNat leftShift rightShift notZero)
open Lantern.Proofs.BeaconStateCopy Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Lantern.Proofs.X86_64.lantern_node_eth1_check
  (slot sp retAddr push pop subSp addSp moveSp pushState popState pushStep popStep subStep addStep
    savedWords frameMemory frameWord frameReturnWord stackHeight addrSlot writeOutside)

variable {e : Env} {m : Memory} {a : Args} {s b : Cpu} {i : Nat}

open Lantern.Proofs.X86_64.lantern_node_eth1_check
  (putRegSame putRegOther setRegSame setRegOther setSp put returned retStep retInst)

theorem returnByte (e : Env) (j : Nat) (hb : e.bound = 8) (hj : j < 8) :
    stack e (sp e + addr j) := by
  unfold stack stackLow sp
  rw [hb,show BitVec.ofNat 64 8 = (8 : Val) from rfl,BitVec.add_sub_cancel,
    BitVec.add_comm,BitVec.add_sub_cancel,addrNat (by omega)]
  exact hj

def lastPc (a : Args) := if status a.need a.capacity = 0 then 265 else if status a.need a.capacity = 1 then 271 else 277
def trace (e : Env) (a : Args) :=
  (path a .x86_64).map (entryAt e a) ++ [(e.base+addr (lastPc a),retInst)]
def accesses (e : Env) (a : Args) := dataLog (path a .x86_64) ++ [DataAccess.mk false (sp e) 8]

theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.cpu (trace e a) (accesses e a) := by
  have start : (backend e m a).start e.cpu :=
    ⟨⟨⟨by simpa using pcStart ha,rfl,ha.2.live,rfl,rfl,rfl⟩,⟨fun _ _ => rfl⟩⟩,
      ha.2.argValues 0 (by simp [argsList]),ha.2.argValues 1 (by simp [argsList]),ha.2.argValues 2 (by simp [argsList]),
      rfl,rfl,rfl,rfl,rfl,rfl,funext ha.2.memory⟩
  obtain ⟨pre,⟨h,val,g1,g2,g3,g4,g5,g6⟩,res,fr,seg⟩ := (blocks ha he).run he start
  change Ready e a (lastPc a) pre at h
  have hp := h.atPc
  let final := returned pre (retAddr e)
  have pc := hp.pc
  have saved : pre.mem.readSize .q (sp e) = retAddr e := by
    unfold retAddr Mem.readSize
    apply Mem.readN_congr
    intro j hj
    exact h.guard.outside _ (ha.2.stackApart _ (returnByte e j ha.1.bound hj)).2.2
  have step : X86.step retInst pre = final :=
    retStep pre hp.live _ (by rw [hp.sp, saved]) ha.2.returnCanonical
  have preserved : machine.returned e final := by
    refine ⟨⟨rfl, ?_, ?_, hp.df.trans ha.2.direction⟩, hp.fp⟩
    · exact (setRegSame pre .rsp _).trans (congrArg (· + 8) hp.sp)
    · intro g member
      simp only [sysvCalleeSaved,List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rw [show ∀ r, r ≠ GPR.rsp → final.regs.get r = pre.regs.get r from
          fun _ ne => setRegOther _ _ _ _ ne] <;> first | assumption | decide
  have value : final.regs.get .rax = addr (status a.need a.capacity) := (setRegOther _ _ _ _ (by decide)).trans val
  apply seg
  refine ⟨final,?_,rfl,preserved,hp.live,?_,?_,?_,rfl,?_⟩
  · have found : instrAt (displacement e a) (lastPc a) = some retInst := by
      unfold lastPc;split <;> first | rfl | split <;> rfl
    rw [← pc,← step]
    exact .step hp.live (encodedFetch ha.1 (loaded ha hp h.guard) pc found
      (by rw [bodySize];unfold lastPc;split <;> first | decide | split <;> decide)) (.nil _)
  · rw [value,addrNat (resultFits a)]
    exact res
  · exact fun q hw _ => fr q hw
  · change [DataAccess.mk false (pre.regs.get .rsp) 8] = _
    rw [hp.sp]
  · intro x hx
    change x ∈ [(pre,retInst)] at hx
    rw [List.mem_singleton.mp hx]
    exact heightAt hp.sp

theorem dataAllowed {obs : List (Cpu × Instr)}
    (him : Image e a) (he : Entry m a) (hacc : accessList obs = accesses e a)
    (write : Bool) (q : Val) (hq : q ∈ dataBytes e write obs) :
    if write then contract.writable m a q else contract.readable m a q := by
  unfold dataBytes at hq
  rw [hacc] at hq
  have outside := (List.mem_filter.mp hq).2
  obtain ⟨x, hx, hp⟩ := List.mem_flatMap.mp (List.mem_filter.mp hq).1
  have hwrite := beq_iff_eq.mp (List.mem_filter.mp hx).2
  rw [← hwrite]
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
  have hj' := List.mem_range.mp hj
  have member := (List.mem_filter.mp hx).1
  rw [accesses,List.mem_append] at member
  rcases member with pathM | stackR
  · obtain ⟨⟨k,t⟩,hr,mem⟩ := List.mem_flatMap.mp pathM
    have safe := (pathSafe .x86_64 he) _ hr
    cases t with
    | none => cases mem
    | read p =>
      cases List.mem_singleton.mp mem
      exact Grant.byte (show Grant a false p 8 from safe) hj'
    | write p =>
      cases List.mem_singleton.mp mem
      exact Grant.byte (show Grant a true p 8 from safe) hj'
    | byte wr p =>
      cases List.mem_singleton.mp mem
      exact Grant.byte (show Grant a wr p 1 from safe) hj'
    | pair wr p =>
      have g : Grant a wr p 32 := safe
      rcases List.mem_cons.mp mem with hm | hm
      · cases hm
        exact g.byte (j:=j) (by have h : j < 16 := hj';omega)
      · cases List.mem_singleton.mp hm
        exact g.back.byte hj'
    | repeatMove src dst n =>
      have g : Grant a false src n ∧ Grant a true dst n := safe
      rcases List.mem_cons.mp mem with hm | hm
      · cases hm
        exact g.1.byte hj'
      · cases List.mem_singleton.mp hm
        exact g.2.byte hj'
  · obtain rfl := List.mem_singleton.mp stackR
    have hs := returnByte e j him.bound hj'
    exact (by simp [hs] at outside)

private theorem lengthBound (e : Env) (m : Memory) (a : Args) (_he : Entry m a) :
    (trace e a).length ≤ stepBound m a := by
  simp only [trace,List.length_append,List.length_map,List.length_cons,List.length_nil,stepBound,budget]
  exact Nat.le_refl _

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a he ha

  have hrun := execution e m a he ha
  have len : (trace e a).length ≤ stepBound m a := lengthBound e m a he
  generalize trace e a = tr at hrun len
  obtain ⟨f,hr,hcl,habi,_,hs,mem,hacc,hc,hsp⟩ := hrun
  refine ⟨⟨f,project e f tr,⟨tr,hr,hcl,rfl⟩⟩,?_⟩
  intro f' run ⟨tr',hr',hcl',hrun'⟩
  obtain ⟨rfl,rfl⟩ := closes_unique hr hcl hr' hcl'
  rw [hrun']

  refine ⟨{ result := hs
            writes := fun q hq => Or.inl (dataAllowed ha.1 he hacc true q hq)
            reads := fun q hq => Or.inl (dataAllowed ha.1 he hacc false q hq)
            unchanged := fun q hq _ => mem q hq
            rollback := fun _ _ h => h.elim
            noFailedEffects := fun _ => rfl
            calls := by change ∀ _, _ ∈ calls e _ → _; rw [hc]; simp
            effects := rfl
            stack := ?_
            steps := ?_ }, habi⟩
  · exact stackUse_le_of_all e _ 8 hsp
  · exact len

private theorem sameData {e₁ e₂ : Env} {l₁ l₂ : List (Cpu × Instr)}
    (hpub : SamePublic e₁ e₂) (hacc : accessList l₁ = accessList l₂) (w : Bool) :
    dataBytes e₁ w l₁ = dataBytes e₂ w l₂ := by
  obtain ⟨base, text, _, bound, _, sp, _⟩ := hpub
  unfold dataBytes
  rw [hacc]
  simp only [stack, stackLow, code, base, text, bound, sp]
  rfl



private theorem samePath {e₁ e₂ : Env} (a : Args) (hp : SamePublic e₁ e₂) :
    trace e₁ a = trace e₂ a ∧ accesses e₁ a = accesses e₂ a := by
  obtain ⟨hb,_,_,_,_,hs,_⟩ := hp
  constructor
  · have eq : entryAt e₁ a = entryAt e₂ a := by funext x;simp only [entryAt,displacement,hb]
    simp only [trace,eq,hb]
  · simp only [accesses,sp,hs]

theorem publicTrace : contract.PublicTrace (machine) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ hpub hm hx₁ hx₂

  have u := execution e₁ m₁ a he₁ ha₁
  have v := execution e₂ m₂ a he₂ ha₂
  obtain ⟨ht,hd⟩ := samePath a hpub
  generalize trace e₁ a = t₁ at u ht
  generalize trace e₂ a = t₂ at v ht
  generalize accesses e₁ a = x₁ at u hd
  generalize accesses e₂ a = x₂ at v hd
  obtain ⟨_,hw₁,hcl₁,_,_,_,_,hacc₁,hc₁,_⟩ := u
  obtain ⟨_,hw₂,hcl₂,_,_,_,_,hacc₂,hc₂,_⟩ := v
  obtain ⟨l₁, hr₁, hclose₁, hp₁⟩ := hx₁
  obtain ⟨l₂, hr₂, hclose₂, hp₂⟩ := hx₂
  obtain ⟨rfl, rfl⟩ := closes_unique hw₁ hcl₁ hr₁ hclose₁
  obtain ⟨rfl, rfl⟩ := closes_unique hw₂ hcl₂ hr₂ hclose₂
  have heq := hacc₁.trans (hd.trans hacc₂.symm)
  rw [hp₁, hp₂]
  exact ⟨sameData hpub heq false, sameData hpub heq true, hc₁.trans hc₂.symm, rfl,
    congrArg List.length ht⟩

def controlExecution (e : Env) (f : Cpu) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ l, Run e.fetch e.cpu l f ∧ closes 0 l = true ∧ pcs = l.map Prod.fst

abbrev ControlTrace : Prop := Lantern.Reference.BeaconStateCopy.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hpub hm hx₁ hx₂
  obtain ⟨q₁, hw₁, hcl₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨q₂, hw₂, hcl₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨l₁, hr₁, hclose₁, rfl⟩ := hx₁
  obtain ⟨l₂, hr₂, hclose₂, rfl⟩ := hx₂
  obtain ⟨rfl, rfl⟩ := closes_unique hw₁ hcl₁ hr₁ hclose₁
  obtain ⟨rfl, rfl⟩ := closes_unique hw₂ hcl₂ hr₂ hclose₂
  exact congrArg (List.map Prod.fst) (samePath a hpub).1

end Lantern.X86_64.BeaconStateCopy
