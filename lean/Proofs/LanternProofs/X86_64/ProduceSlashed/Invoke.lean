import LanternProofs.X86_64.ProduceSlashed.Nested
namespace Lantern.X86_64.ProduceSlashed

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ProduceSlashed Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Lantern.Proofs.X86_64.lantern_node_eth1_check
  (slot sp retAddr push pop subSp addSp moveSp pushState popState pushStep popStep subStep addStep
    savedWords frameMemory frameWord frameReturnWord stackHeight writeOutside)

variable {e : Env} {m : Memory} {a : Args} {s b : Cpu} {i : Nat}

open Lantern.Proofs.X86_64.BalanceChurn
  (readSize_q_writeN_self run_mono step_call_rel run_append closes_call_compose)

variable {p : Nat} {z : Record} {rs : List Record} {mem : Mem}

def calleeLog (e : Env) (m : Memory) (a : Args) (p : Nat) (z : Record) :=
  ProduceInSlashing.trace (view e) m (child a p z)

def calleeData (e : Env) (m : Memory) (a : Args) (p : Nat) (z : Record) :=
  ProduceInSlashing.accesses (view e) m (child a p z)

def callPath (e : Env) (m : Memory) (a : Args) (p : Nat) (z : Record) (tr : Log) :=
  (e.base+addr 67,i25)::(calleeLog e m a p z ++ tr)

def callData (e : Env) (m : Memory) (a : Args) (p : Nat) (z : Record) (xs : List DataAccess) :=
  ⟨true,slot e 96,8⟩::(calleeData e m a p z ++ xs)

theorem invoke (ha : admitted e m a) (he : Entry m a) (cur : Cursor m a p (z::rs))
    (hk : z.kind = 6) (h : At e s 67 mem) (fr : Frame e a mem)
    (idx : s.regs.get .rdi = addr a.index) (ptr : s.regs.get .rsi = addr p)
    (out : s.regs.get .rdx = addr a.out) :
    ∃ t, At e t 72 t.mem ∧ Frame e a t.mem ∧
      (∀ g ∈ sysvCalleeSaved, t.regs.get g = s.regs.get g) ∧
      t.mem.readSize .q (addr a.out) = addr (hit a.key z).toNat ∧
      ∀ ⦃tr xs names⦄, Runs e m a t tr xs names →
        Runs e m a s (callPath e m a p z tr) (callData e m a p z xs)
          ("lantern_produce_in_slashing"::names) := by
  have ra : s.rip + 5#64 = e.base+addr 72 := by rw [h.pc,BitVec.add_assoc];rfl
  have dest : s.rip + 5#64 + 72#64 = target e := by rw [ra,BitVec.add_assoc];rfl
  have loc : s.regs.get .rsp - 8#64 = slot e 96 := by rw [h.sp];unfold slot;bv_omega
  have can : canonical (target e) = true := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] using
      (ha.1.sub.2 ⟨0,by decide⟩).1
  obtain ⟨u,hu⟩ : ∃ u, u = step i25 s := ⟨_,rfl⟩
  have facts := step_call_rel s (72#64) h.live (by rw [dest];exact can)
  dsimp only at facts
  change u = step (Lantern.Proofs.X86_64.BalanceChurn.i21 (72#64)) s at hu
  rw [← hu] at facts
  obtain ⟨live,store,pc,df,rsp,keep⟩ := facts
  rw [ra,loc,h.memory] at store
  rw [loc] at rsp
  have fp : floatingState u = floatingState s := by
    have stop : s.stopped = false := by simp [Cpu.stopped,h.live]
    have canon := dest.symm ▸ can
    rw [hu]
    simp [X86.step,stop,Cpu.push,Size.bytes,show canonical (s.rip+5#64+72#64) = true from canon,
      floatingState] <;> exact ⟨rfl,rfl⟩
  have fru : Frame e a u.mem := by rw [store];exact fr.call _
  have ret : u.mem.readSize .q (slot e 96) = e.base + addr 72 := by
    rw [store]
    have hslot := slotNat ha
    have high := (sp e).isLt
    exact readSize_q_writeN_self _ _ _ (by unfold Fits;omega)
  have input := fru.input ha he
  obtain ⟨ent,result⟩ := cur.invoke he input hk
  have valid := childValid ha he cur hk fru live (pc.trans dest)
    (df.trans (h.df.trans ha.2.direction)) rsp ret
    ((keep .rdi (by decide)).trans idx) ((keep .rsi (by decide)).trans ptr)
    ((keep .rdx (by decide)).trans out)
  let d := child a p z
  let c := nested e u
  obtain ⟨t,run,closed,_,abi,liveT,memT,data,silent,height⟩ :=
    ProduceInSlashing.execution c u.mem.read d ent valid
  have eqs : ProduceInSlashing.trace c u.mem.read d = calleeLog e m a p z ∧
      ProduceInSlashing.accesses c u.mem.read d = calleeData e m a p z :=
    ProduceInSlashing.samePath ent rfl (rsp.trans viewSp.symm)
      (fun q hq _ => input.read q (cur.covers he hk hq))
  rw [eqs.1] at run closed height silent data
  rw [eqs.2] at data
  have body : Run e.fetch u (calleeLog e m a p z) t := run_mono (fetchChild ha u) run
  change accessList (observe u ((calleeLog e m a p z).map Prod.snd)) = _ at data
  change t.mem = u.mem.writeSize .q (addr a.out)
    (addr (Lantern.Reference.ProduceInSlashing.ref u.mem.read (child a p z))) at memT
  rw [result] at memT
  obtain ⟨⟨retpc,retsp,saved,dfT⟩,fpT⟩ := abi
  change t.rip = u.mem.readSize .q (u.regs.get .rsp) at retpc
  rw [rsp,ret] at retpc
  change t.regs.get .rsp = u.regs.get .rsp + 8#64 at retsp
  rw [rsp,show slot e 96 + 8#64 = slot e 88 by unfold slot;bv_omega] at retsp
  refine ⟨t,⟨retpc,retsp,liveT,rfl,fpT.trans (fp.trans h.fp),dfT.trans ha.2.direction.symm⟩,?_,?_,?_,?_⟩
  · rw [memT];exact fru.store he _
  · intro g hg
    have nr : g ≠ .rsp := by intro eq;subst g;simp [sysvCalleeSaved] at hg
    exact (saved g hg).trans (keep g nr)
  · rw [memT]
    have small : a.out < 2^64 := by have := he.outFit;unfold Fits at this;omega
    exact readSize_q_writeN_self _ _ _ (by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt small];exact he.outFit)
  intro tr xs names more
  obtain ⟨f,tail,cl,done,res,frame,acc,nms,spOk⟩ := more
  have obs : observe s ((callPath e m a p z tr).map Prod.snd) =
      (s,i25)::(observe u ((calleeLog e m a p z).map Prod.snd) ++ observe t (tr.map Prod.snd)) := by
    change u = step i25 s at hu
    rw [callPath,List.map_cons,List.map_append,observe,← hu,observe_append,run_foldl_eq body]
  refine ⟨f,?_,?_,done,res,frame,?_,?_,?_⟩
  · unfold callPath
    rw [← h.pc]
    refine .step h.live (encodedFetch ha.1 (loaded ha h fr) h.pc (show instrAt 67 = some i25 from rfl)
      (by decide)) ?_
    change u = step i25 s at hu
    rw [← hu]
    exact run_append body tail
  · exact closes_call_compose (tPre := []) (pCall := (e.base+addr 67,i25))
      (by simp) rfl rfl closed cl
  · rw [obs]
    have one : accessOf i25 s = [⟨true,slot e 96,8⟩] := by rw [← loc];rfl
    simp only [accessList] at data acc ⊢
    rw [List.flatMap_cons,List.flatMap_append,data,acc]
    exact congrArg (· ++ (calleeData e m a p z ++ xs)) one
  · rw [obs]
    have one : callName e s i25 = some "lantern_produce_in_slashing" := by
      change some (e.calleeName (s.rip+5#64+72#64)) = _
      rw [dest,ha.1.name]
    change calls e (observe u ((calleeLog e m a p z).map Prod.snd)) = [] at silent
    simp only [calls,List.filterMap_cons,List.filterMap_append,one] at silent nms ⊢
    rw [silent,nms];rfl
  · rw [obs]
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact heightAt h.sp (by decide)
    rcases List.mem_append.mp hx with hx | hx
    · have same : x.1.regs.get .rsp = u.regs.get .rsp := height x hx
      rw [same,rsp]
      unfold slot sp
      bv_omega
    · exact spOk x hx

end Lantern.X86_64.ProduceSlashed
