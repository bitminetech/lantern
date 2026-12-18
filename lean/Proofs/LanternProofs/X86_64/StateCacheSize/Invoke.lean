import LanternProofs.X86_64.StateCacheSize.Nested
namespace Lantern.X86_64.StateCacheSize

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.StateCacheSize Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Lantern.Proofs.X86_64.lantern_node_eth1_check
  (slot sp retAddr push pop subSp addSp moveSp pushState popState pushStep popStep subStep addStep
    savedWords frameMemory frameWord frameReturnWord stackHeight writeOutside)

variable {e : Env} {m : Memory} {a : Args} {s b : Cpu} {i : Nat}

open Lantern.Proofs.X86_64.BalanceChurn
  (bytesLoaded_of_agree readSize_q_writeN_self run_mono step_call_rel run_append closes_call_compose)

def calleeLog (e : Env) (a : Args) := SrLayout.trace (view e) a.plan
def calleeData (e : Env) (a : Args) := SrLayout.accesses (view e) a.plan

def callPath (e : Env) (a : Args) (tr : Log) :=
  (e.base+addr 16,i4)::(calleeLog e a ++ tr)

def callData (e : Env) (a : Args) (xs : List DataAccess) :=
  ⟨true,slot e 32,8⟩::(calleeData e a ++ xs)

structure Frame (e : Env) (a : Args) (mem : Mem) : Prop where
  outside : ∀ q, ¬Writable a q → ¬stack e q → mem.read q = e.cpu.mem.read q
  word : mem.readSize .q (sp e) = retAddr e

theorem invoke (ha : admitted e m a) (he : Entry m a) (h : At e s 16 e.cpu.mem)
    (idx : s.regs.get .rdi = addr a.validators) (ptr : s.regs.get .rsi = addr a.table)
    (out : s.regs.get .rdx = addr a.size) (zero : s.regs.get .rcx = 0) :
    ∃ t, At e t 21 t.mem ∧ Frame e a t.mem ∧
      (∀ g ∈ sysvCalleeSaved, t.regs.get g = s.regs.get g) ∧
      result m a (t.regs.get .rax).toNat t.mem.read ∧
      ∀ ⦃tr xs names⦄, Runs e m a t tr xs names →
        Runs e m a s (callPath e a tr) (callData e a xs)
          ("lantern_sr_layout"::names) := by
  have ra : s.rip + 5#64 = e.base+addr 21 := by rw [h.pc,BitVec.add_assoc];rfl
  have dest : s.rip + 5#64 + (-293#64) = target e := by rw [ra];unfold target;bv_omega
  have loc : s.regs.get .rsp - 8#64 = slot e 32 := by rw [h.sp];unfold slot;bv_omega
  have can : canonical (target e) = true := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] using
      (ha.1.sub.2 ⟨0,by decide⟩).1
  obtain ⟨u,hu⟩ : ∃ u, u = step i4 s := ⟨_,rfl⟩
  have facts := step_call_rel s ((-293#64)) h.live (by rw [dest];exact can)
  dsimp only at facts
  change u = step (Lantern.Proofs.X86_64.BalanceChurn.i21 ((-293#64))) s at hu
  rw [← hu] at facts
  obtain ⟨live,store,pc,df,rsp,keep⟩ := facts
  rw [ra,loc,h.memory] at store
  rw [loc] at rsp
  have fp : floatingState u = floatingState s := by
    have stop : s.stopped = false := by simp [Cpu.stopped,h.live]
    have canon := dest.symm ▸ can
    rw [hu]
    simp [X86.step,stop,Cpu.push,Size.bytes,show canonical (s.rip+5#64+18446744073709551323#64) = true from canon,
      floatingState] <;> exact ⟨rfl,rfl⟩
  have fru : ∀ q, ¬stack e q → u.mem.read q = e.cpu.mem.read q := by
    intro q hs
    rw [store]
    exact writeOutside _ _ _ _ (stackAway ha 32 (by decide) q hs)
  have ret : u.mem.readSize .q (slot e 32) = e.base + addr 21 := by
    rw [store]
    have hslot := slotNat ha
    have high := (sp e).isLt
    exact readSize_q_writeN_self _ _ _ (by unfold Fits;omega)
  have ent := borrow (b := u.mem.read) he (fun q hq =>
    (fru q (fun hs => (ha.2.stackApart q hs).2.1 hq)).trans (ha.2.memory q))
  have valid := childValid ha he fru live (pc.trans dest)
    (df.trans (h.df.trans ha.2.direction)) rsp ret
    ((keep .rdi (by decide)).trans idx) ((keep .rsi (by decide)).trans ptr)
    ((keep .rdx (by decide)).trans out) ((keep .rcx (by decide)).trans zero)
  let c := nested e u
  obtain ⟨t,run,closed,abi,liveT,valT,memT,data,silent,height⟩ :=
    SrLayout.execution c u.mem.read a.plan ent valid
  have trEq : SrLayout.trace c a.plan = calleeLog e a := rfl
  have dataEq : SrLayout.accesses c a.plan = calleeData e a := by
    have equal : c.cpu.regs.get .rsp = (view e).cpu.regs.get .rsp := rsp.trans viewSp.symm
    simp only [calleeData,SrLayout.accesses,SrLayout.stackLog,slot,sp,equal]
  rw [trEq] at run closed height silent data
  rw [dataEq] at data
  have body : Run e.fetch u (calleeLog e a) t := run_mono (fetchChild ha u) run
  change accessList (observe u ((calleeLog e a).map Prod.snd)) = _ at data
  obtain ⟨⟨retpc,retsp,saved,dfT⟩,fpT⟩ := abi
  change t.rip = u.mem.readSize .q (u.regs.get .rsp) at retpc
  rw [rsp,ret] at retpc
  change t.regs.get .rsp = u.regs.get .rsp + 8#64 at retsp
  rw [rsp,show slot e 32 + 8#64 = slot e 24 by unfold slot;bv_omega] at retsp
  refine ⟨t,⟨retpc,retsp,liveT,rfl,fpT.trans (fp.trans h.fp),dfT.trans ha.2.direction.symm⟩,?_,?_,?_,?_⟩
  · constructor
    · intro q hw hs
      exact (memT q (fun hq => hw (writable.mp hq))
        (fun hq => hs (childStack ha rsp hq).1)).trans (fru q hs)
    · unfold retAddr Mem.readSize
      apply Mem.readN_congr
      intro j hj
      change j < 8 at hj
      have st : stack e (sp e + addr j) := by
        simpa [slot] using addrSlot e 0 j ha.1.bound (by decide) hj
      refine (memT _ (fun hw => (ha.2.stackApart _ st).2.2 (writable.mp hw))
        (fun hs => (childStack ha rsp hs).2 j hj rfl)).trans ?_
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
  · exact returns (m := u.mem.read) (a := a) valT
  intro tr xs names more
  obtain ⟨f,tail,cl,done,res,frame,acc,nms,spOk⟩ := more
  have obs : observe s ((callPath e a tr).map Prod.snd) =
      (s,i4)::(observe u ((calleeLog e a).map Prod.snd) ++ observe t (tr.map Prod.snd)) := by
    change u = step i4 s at hu
    rw [callPath,List.map_cons,List.map_append,observe,← hu,observe_append,run_foldl_eq body]
  refine ⟨f,?_,?_,done,res,frame,?_,?_,?_⟩
  · unfold callPath
    rw [← h.pc]
    refine .step h.live (encodedFetch ha.1 (by rw [h.memory]; exact loadBytes ha) h.pc (show instrAt (displacement e a) 16 = some i4 from rfl)
      (by rw [bodySize]; decide)) ?_
    change u = step i4 s at hu
    rw [← hu]
    exact run_append body tail
  · exact closes_call_compose (tPre := []) (pCall := (e.base+addr 16,i4))
      (by simp) rfl rfl closed cl
  · rw [obs]
    have one : accessOf i4 s = [⟨true,slot e 32,8⟩] := by rw [← loc];rfl
    simp only [accessList] at data acc ⊢
    rw [List.flatMap_cons,List.flatMap_append,data,acc]
    exact congrArg (· ++ (calleeData e a ++ xs)) one
  · rw [obs]
    have one : callName e s i4 = some "lantern_sr_layout" := by
      change some (e.calleeName (s.rip+5#64+(-293#64))) = _
      rw [dest,ha.1.name]
    change calls e (observe u ((calleeLog e a).map Prod.snd)) = [] at silent
    simp only [calls,List.filterMap_cons,List.filterMap_append,one] at silent nms ⊢
    rw [silent,nms];rfl
  · rw [obs]
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact heightAt h.sp (by decide)
    rcases List.mem_append.mp hx with hx | hx
    · have small : (u.regs.get .rsp+8-x.1.regs.get .rsp).toNat ≤ 96 := height x hx
      rw [rsp] at small
      unfold slot sp at small
      bv_omega
    · exact spOk x hx

end Lantern.X86_64.StateCacheSize
