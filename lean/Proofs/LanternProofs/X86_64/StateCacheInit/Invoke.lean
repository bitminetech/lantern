import LanternProofs.X86_64.StateCacheInit.Nested
namespace Lantern.X86_64.StateCacheInit

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.StateCacheInit Lantern.Contract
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

abbrev site (k : Bool) := if k then 82 else 27
abbrev resume (k : Bool) := if k then 87 else 32
abbrev rel (k : Bool) : Val := if k then -391 else -336
abbrev opCall (k : Bool) : Instr := ⟨.call (.rel (rel k)),5⟩

def calleeLog (e : Env) (a : Args) (k : Bool) := SrLayout.trace (view e) (plan e a k)
def calleeData (e : Env) (a : Args) (k : Bool) := SrLayout.accesses (view e) (plan e a k)
def callPath (e : Env) (a : Args) (k : Bool) (tr : Log) :=
  (e.base+addr (site k),opCall k)::(calleeLog e a k ++ tr)
def callData (e : Env) (a : Args) (k : Bool) (xs : List DataAccess) :=
  ⟨true,slot e 48,8⟩::(calleeData e a k ++ xs)

def Holds (e : Env) (m : Memory) (a : Args) (k : Bool) (s t : Cpu) :=
  if k then Prepared m a s.mem.read → result m a (t.regs.get .rax).toNat t.mem.read
  else HoldsU64 t.mem.read (temp e) a.need ∧
    (∀ q, Writable a q → t.mem.read q = s.mem.read q) ∧
    ∀ n, 32 ≤ n → n ≤ 40 → t.mem.readSize .q (slot e n) = s.mem.readSize .q (slot e n)

theorem invoke (ha : admitted e m a) (he : Entry m a) (k : Bool) (ready : Ready a k)
    (h : At e s (site k) s.mem) (fr : Frame e a s.mem)
    (idx : s.regs.get .rdi = addr a.validators) (ptr : s.regs.get .rsi = addr a.table)
    (out : s.regs.get .rdx = slot e 24) (tree : s.regs.get .rcx = addr (plan e a k).trees) :
    ∃ t, At e t (resume k) t.mem ∧ Frame e a t.mem ∧
      (∀ g ∈ sysvCalleeSaved, t.regs.get g = s.regs.get g) ∧
      Holds e m a k s t ∧
      ∀ ⦃tr xs names⦄, Runs e m a t tr xs names →
        Runs e m a s (callPath e a k tr) (callData e a k xs)
          ("lantern_sr_layout"::names) := by
  have ra : s.rip + 5#64 = e.base+addr (resume k) := by rw [h.pc,BitVec.add_assoc];cases k <;> rfl
  have dest : s.rip + 5#64 + rel k = target e := by rw [ra];unfold target; cases k <;> simp only [resume,rel,Bool.false_eq_true,ite_false,ite_true] <;> bv_omega
  have loc : s.regs.get .rsp - 8#64 = slot e 48 := by rw [h.sp];unfold slot;bv_omega
  have can : canonical (target e) = true := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] using
      (ha.1.sub.2 ⟨0,by decide⟩).1
  obtain ⟨u,hu⟩ : ∃ u, u = step (opCall k) s := ⟨_,rfl⟩
  have facts := step_call_rel s (rel k) h.live (by rw [dest];exact can)
  dsimp only at facts
  change u = step (Lantern.Proofs.X86_64.BalanceChurn.i21 (rel k)) s at hu
  rw [← hu] at facts
  obtain ⟨live,store,pc,df,rsp,keep⟩ := facts
  rw [ra,loc] at store
  rw [loc] at rsp
  have fp : floatingState u = floatingState s := by
    have stop : s.stopped = false := by simp [Cpu.stopped,h.live]
    have canon := dest.symm ▸ can
    rw [hu]
    simp [X86.step,stop,Cpu.push,Size.bytes,show canonical (s.rip+5#64+rel k) = true from canon,
      floatingState] <;> exact ⟨rfl,rfl⟩
  have unchanged (q : Val) (hi : ¬stack e q ∨ (slot e 40).toNat ≤ q.toNat) :
      u.mem.read q = s.mem.read q := by
    rw [store]
    apply writeOutside
    intro j hj eq
    rcases hi with g|g
    · exact stackAway ha 48 (by decide) q g j hj eq
    · have := slotFits ha (n:=48) (by decide)
      have := slotFits ha (n:=40) (by decide)
      have hj' : (addr j).toNat = j := SrLayout.addrNat (by omega)
      bv_omega
  have fru : ∀ q, ¬Writable a q → ¬stack e q → u.mem.read q = e.cpu.mem.read q :=
    fun q w g => (unchanged q (.inl g)).trans (fr.outside q w g)
  have ret : u.mem.readSize .q (slot e 48) = e.base + addr (resume k) := by
    rw [store]
    have hslot := slotFits ha (n:=48) (by decide)
    have high := (sp e).isLt
    exact readSize_q_writeN_self _ _ _ (by unfold Fits;omega)
  have ent := child (b := u.mem.read) he (tempOK ha) ready (fun q hq =>
    (fru q (he.inputApart hq) (fun hs => (ha.2.stackApart q hs).2.1 (.inl hq))).trans (ha.2.memory q))
  have valid := childValid ha (resume:=resume k) (by cases k <;> decide) ent ready fru live (pc.trans dest)
    (df.trans (h.df.trans ha.2.direction)) rsp ret
    ((keep .rdi (by decide)).trans idx) ((keep .rsi (by decide)).trans ptr)
    ((keep .rdx (by decide)).trans (out.trans (tempAddr e).symm)) ((keep .rcx (by decide)).trans tree)
  let c := nested e u
  obtain ⟨t,run,closed,abi,liveT,valT,memT,data,silent,height⟩ :=
    SrLayout.execution c u.mem.read (plan e a k) ent valid
  have trEq : SrLayout.trace c (plan e a k) = calleeLog e a k := rfl
  have dataEq : SrLayout.accesses c (plan e a k) = calleeData e a k := by
    have equal : c.cpu.regs.get .rsp = (view e).cpu.regs.get .rsp := rsp.trans viewSp.symm
    simp only [calleeData,SrLayout.accesses,SrLayout.stackLog,slot,sp,equal]
  rw [trEq] at run closed height silent data
  rw [dataEq] at data
  have body : Run e.fetch u (calleeLog e a k) t := run_mono (fetchChild ha u) run
  change accessList (observe u ((calleeLog e a k).map Prod.snd)) = _ at data
  obtain ⟨⟨retpc,retsp,saved,dfT⟩,fpT⟩ := abi
  change t.rip = u.mem.readSize .q (u.regs.get .rsp) at retpc
  rw [rsp,ret] at retpc
  change t.regs.get .rsp = u.regs.get .rsp + 8#64 at retsp
  rw [rsp,show slot e 48 + 8#64 = slot e 40 by unfold slot;bv_omega] at retsp
  have outside (q : Val) (w : ¬Writable a q) (g : ¬stack e q) :
      t.mem.read q = e.cpu.mem.read q := by
    refine (memT _ ?_ (fun hs => g (childStack ha rsp hs).1)).trans (fru _ w g)
    intro hw
    rcases writePlan (n:=temp e) ready hw with z|z
    · exact g (slotStack ha (n:=24) (by decide) z)
    · exact w z.2
  have word (n : Nat) (range : n = 0 ∨ 32 ≤ n ∧ n ≤ 40) :
      t.mem.readSize .q (slot e n) = s.mem.readSize .q (slot e n) := by
    unfold Mem.readSize
    apply Mem.readN_congr
    intro j hj
    change j < 8 at hj
    have st := addrSlot e n j ha.1.bound (by omega) hj
    have := slotFits ha (n:=n) (by omega)
    have := slotFits ha (n:=40) (by decide)
    have := slotFits ha (n:=24) (by decide)
    have hi : (sp e).toNat + 8 ≤ 2^64 := ha.2.stackFits.2
    have hj' : (addr j).toNat = j := SrLayout.addrNat (by omega)
    have top : (slot e 40).toNat ≤ (slot e n + addr j).toNat := by bv_omega
    refine (memT _ ?_ (fun hs => (Nat.not_le.mpr (childStack ha rsp hs).2) top)).trans
      (unchanged _ (.inr top))
    intro hw
    rcases writePlan (n:=temp e) ready hw with z|z
    · unfold Within temp at z;bv_omega
    · exact (ha.2.stackApart _ st).2.2 z.2
  have cache (q) (w : Writable a q) : u.mem.read q = s.mem.read q :=
    unchanged _ (.inl (fun g => (ha.2.stackApart _ g).2.2 w))
  have left (q) (w : Writable a q) (nw : ¬Within (plan e a k).trees (plan e a k).extent q) :
      t.mem.read q = u.mem.read q := by
    apply memT
    · rintro (z | z)
      · exact (tempOK ha).write _ z w
      · exact nw z
    · exact fun hs => (ha.2.stackApart _ (childStack ha rsp hs).1).2.2 w
  refine ⟨t,⟨retpc,retsp,liveT,rfl,fpT.trans (fp.trans h.fp),dfT.trans ha.2.direction.symm⟩,
    ⟨outside,?_⟩,?_,?_,?_⟩
  · simpa [slot] using (word 0 (.inl rfl)).trans (show s.mem.readSize .q (slot e 0) = retAddr e by
      simpa [slot] using fr.word)
  · intro g hg
    have nr : g ≠ .rsp := by intro eq;subst g;simp [sysvCalleeSaved] at hg
    exact (saved g hg).trans (keep g nr)
  · cases k
    · exact ⟨valT.2.1,fun q w => (left q w (fun h => Nat.not_lt_zero _ h.2)).trans (cache q w),
        fun n lo hi => word n (.inr ⟨lo,hi⟩)⟩
    · intro p
      apply success he (ready rfl) (p.move he (ready rfl) cache) valT
      intro q w g
      apply left q w
      change ¬Within (a.cache+24) (if a.cache+24 = 0 then 0 else a.need-24) q
      rw [ite_eq_right (by omega)]
      exact g
  intro tr xs names more
  obtain ⟨f,tail,cl,done,res,frame,acc,nms,spOk⟩ := more
  have obs : observe s ((callPath e a k tr).map Prod.snd) =
      (s,(opCall k))::(observe u ((calleeLog e a k).map Prod.snd) ++ observe t (tr.map Prod.snd)) := by
    change u = step (opCall k) s at hu
    rw [callPath,List.map_cons,List.map_append,observe,← hu,observe_append,run_foldl_eq body]
  refine ⟨f,?_,?_,done,res,frame,?_,?_,?_⟩
  · unfold callPath
    rw [← h.pc]
    refine .step h.live (encodedFetch ha.1 (loaded ha h fr) h.pc (show instrAt (displacement e a) (site k) = some (opCall k) by cases k <;> rfl)
      (by rw [bodySize];cases k <;> decide)) ?_
    change u = step (opCall k) s at hu
    rw [← hu]
    exact run_append body tail
  · exact closes_call_compose (tPre := []) (pCall := (e.base+addr (site k),(opCall k)))
      (by simp) rfl rfl closed cl
  · rw [obs]
    have one : accessOf (opCall k) s = [⟨true,slot e 48,8⟩] := by rw [← loc];rfl
    simp only [accessList] at data acc ⊢
    rw [List.flatMap_cons,List.flatMap_append,data,acc]
    exact congrArg (· ++ (calleeData e a k ++ xs)) one
  · rw [obs]
    have one : callName e s (opCall k) = some "lantern_sr_layout" := by
      change some (e.calleeName (s.rip+5#64+rel k)) = _
      rw [dest,ha.1.name]
    change calls e (observe u ((calleeLog e a k).map Prod.snd)) = [] at silent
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

end Lantern.X86_64.StateCacheInit
