import LanternProofs.X86_64.GetDomain.Prepare

namespace Lantern.X86_64.GetDomain

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.GetDomain
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.X86_64.lantern_sha256_at (shaOffset shaAddress callDisp linkedBytes)
open Lantern.Proofs.X86_64.CryptoCall (fetchWithSha)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}

def fullLog (e : Env) := prepLog e ++ [entry e 32 i32]
def target (e : Env) (s : Cpu) : Cpu := { s with rip := ComputeDomain.origin e }
abbrev nested (e : Env) (s : Cpu) := sub e (target e s)

theorem Transfer.jump (ha : admitted e m a) (h : Transfer e m a t)
    (path : Segment e e.cpu t (prepLog e) (fullAcc a)) :
    Segment e e.cpu (target e t) (fullLog e) (fullAcc a) := by
  have pc : t.rip + addr 5 + (-133) = ComputeDomain.origin e := by
    rw [h.ready.pc,origin,BitVec.add_assoc,BitVec.add_assoc,BitVec.add_assoc]
    rfl
  have can : canonical (t.rip + addr 5 + (-133)) = true := by
    rw [pc]
    have hh := bytesLoaded_canonical_at (initial ha).2.1 0 (by decide)
    change canonical (ComputeDomain.origin e + 0#64) = true at hh
    rwa [BitVec.add_zero] at hh
  have step : target e t = X86.step i32 t := by
    rw [i32,step_jmp_rel _ h.ready.live can,pc]
    rfl
  have z := path.join (single ha h.ready i32 rfl (by decide) ⟨rfl,rfl⟩ step (xs := []) rfl)
  rw [List.append_nil] at z
  exact z


theorem Ready.ret (h : Ready e a s i) :
    s.mem.readSize .q (s.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
  rw [h.mem,h.sp]

theorem Transfer.stackEq (ha : admitted e m a) (h : Transfer e m a t) (q : Val) :
    stack (nested e t) q ↔ stack e q := by simp only [stack,stackLow,nested,sub,target,h.ready.sp,ha.2.2]

private theorem regArgs (x : Nat) (ha : admitted e m a) (h : Transfer e m a t)
    (hv : t.regs.get .rsi = addr x) :
    ∀ i (hi : i < [a.kind,x,a.state+16,a.work,a.out].length),
      t.regs.get (sysvArgRegs[i]!) = addr [a.kind,x,a.state+16,a.work,a.out][i] := by
  intro i hi
  match i with
  | 0 => exact h.kind
  | 1 => exact hv
  | 2 => exact h.genesis
  | 3 => exact (h.ready.regs .rcx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (ha.2.1.argValues 3 (by simp [argsList]))
  | 4 => exact (h.ready.regs .r8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (ha.2.1.argValues 4 (by simp [argsList]))
  | _+5 => change _ < 5 at hi;omega

theorem Transfer.admissible (he : Entry m a) (ha : admitted e m a) (h : Transfer e m a t) :
    ComputeDomain.admitted (nested e t) m (child m a) := by
  have sep (q : Val) (hq : stack (nested e t) q) := ha.2.1.stackApart q ((h.stackEq ha q).mp hq)
  have img : ComputeDomain.Image (nested e t) := by
    have z := ha.1.tail
    refine ⟨rfl,z.space,⟨rfl,z.tail.space,?_,rfl,rfl⟩,z.call,rfl,rfl⟩
    obtain ⟨a,b,c,d,f,g,i,j,k⟩ := z.tail.tail
    exact ⟨a,b,c,d,f,g,i,rfl,rfl⟩
  refine ⟨img,⟨ha.2.1.valid,(h.ready.loaded ha).2,h.ready.live,
    rfl,?_,show 5 ≤ 6 by decide,?_,?_,h.ready.df,?_,?_,?_,?_,ha.2.1.dataApart,ha.2.1.codePerm,?_,?_,ha.2.1.writePerm⟩,rfl⟩
  · intro q
    change t.mem.read q = _
    rw [h.ready.mem];exact ha.2.1.memory q
  · intro p hp
    have hb := bounds m a
    have hs := he.stateFit
    have hm := he.minSize
    have hk := he.kindFit
    have hw := he.workFit
    have hg := he.header
    have ho := he.outFit
    unfold Fits at *
    simp [ComputeDomain.argsList,child] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> omega
  · simp only [ComputeDomain.argsList,child,nested,sub,target]
    exact regArgs (selected m a) ha h h.version
  · simpa only [nested,sub,target,h.ready.sp] using ha.2.1.aligned
  · simpa only [nested,sub,target,h.ready.sp,ha.2.2] using ha.2.1.stackFits
  · change canonical (t.mem.readSize .q (t.regs.get .rsp)) = true
    rw [h.ready.ret]
    exact ha.2.1.returnCanonical
  · intro q hq
    have z := sep q hq
    exact ⟨z.1,fun r => z.2.1 (he.readChild r),z.2.2⟩
  · exact fun q hq => ha.2.1.stackPerm _ ((h.stackEq ha q).mp hq)
  · exact fun q hr => ha.2.1.readPerm q (he.readChild hr)

theorem Transfer.tail (he : Entry m a) (ha : admitted e m a) (h : Transfer e m a t) :
    ∃ f l, Run (tailFetch e) (target e t) l f ∧ closes 0 l = true ∧
      ComputeDomain.spec.Guarantees .x86_64 ComputeDomain.stepBound (stack (nested e t))
        m (child m a) (project (nested e t) f l) ∧ machine.returned e f := by
  obtain ⟨f,l,w,c,g,⟨⟨pc,sp,saved,df⟩,fp⟩⟩ := ComputeDomain.realize he.childEntry (h.admissible he ha)
  refine ⟨f,l,w,c,g,⟨pc.trans h.ready.ret,sp.trans (congrArg (· + 8) h.ready.sp),
    ?_,df⟩,Eq.trans (show platform f = platform t from fp) h.ready.fp⟩
  intro r hr
  refine (saved r hr).trans (h.ready.regs r ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  all_goals simp [sysvCalleeSaved] at hr;rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem Transfer.samePublic {e' : Env} {n : Memory} {t' : Cpu}
    (h : Transfer e m a t) (h' : Transfer e' n a t') (pub : SamePublic e e')
    (sel : selected m a = selected n a) :
    SamePublic (nested e t) (nested e' t') := by
  obtain ⟨base,text,_,_,_,sp,_,regs⟩ := pub
  refine ⟨base,text,rfl,rfl,congrArg (· + 176#64) base,h.ready.sp.trans (sp.trans h'.ready.sp.symm),
    h.ready.df.trans h'.ready.df.symm,?_⟩
  intro j hj
  change t.regs.get j = t'.regs.get j
  have same := regs j hj
  simp [sysvArgRegs] at hj
  have v := h.version.trans ((congrArg addr sel).trans h'.version.symm)
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h.kind.trans h'.kind.symm
  · exact v
  · exact h.genesis.trans h'.genesis.symm
  · exact (h.ready.regs .rcx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (same.trans (h'.ready.regs .rcx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).symm)
  · exact (h.ready.regs .r8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (same.trans (h'.ready.regs .r8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).symm)
  · exact h.sixth.trans (v.trans h'.sixth.symm)

end Lantern.X86_64.GetDomain
