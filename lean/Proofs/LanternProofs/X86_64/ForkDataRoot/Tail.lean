import LanternProofs.X86_64.ForkDataRoot.Prepare

namespace Lantern.X86_64.ForkDataRoot

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ForkDataRoot
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.X86_64.lantern_sha256_at (shaOffset shaAddress callDisp linkedBytes)
open Lantern.Proofs.X86_64.CryptoCall (fetchWithSha)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}

def fullLog (e : Env) := prepLog e ++ [entry e 80 i80]
def target (e : Env) (s : Cpu) : Cpu := { s with rip := e.base }
abbrev sub (e : Env) (s : Cpu) := tailEnv e (target e s)

theorem Transfer.jump (ha : admitted e m a) (h : Transfer e m a t)
    (path : Segment e e.cpu t (prepLog e) (fullAcc a)) :
    Segment e e.cpu (target e t) (fullLog e) (fullAcc a) := by
  have pc : t.rip + addr 5 + (-165) = e.base := by
    rw [h.ready.pc,origin,BitVec.add_assoc,BitVec.add_assoc,BitVec.add_assoc]
    exact BitVec.add_zero _
  have can : canonical (t.rip + addr 5 + (-165)) = true := by
    rw [pc]
    have size : (linkedBytes (callDisp e)).size = 70 := Array.size_ofFn
    have hh := bytesLoaded_canonical_at (initial ha).2.1 0 (by rw [size];decide)
    change canonical (e.base + 0#64) = true at hh
    rwa [BitVec.add_zero] at hh
  have step : target e t = X86.step i80 t := by
    rw [i80,step_jmp_rel _ h.ready.live can,pc]
    rfl
  have z := path.join (single ha h.ready i80 rfl (by decide) ⟨rfl,rfl⟩ step (xs := []) rfl)
  rw [List.append_nil] at z
  exact z

theorem Ready.ret (ha : admitted e m a) (h : Ready e a s i) :
    s.mem.readSize .q (s.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
  rw [h.sp]
  unfold Mem.readSize
  apply Mem.readN_congr
  intro j hj
  have small : j < 8 := hj
  have within : stack e (e.cpu.regs.get .rsp + addr j) := by
    unfold stack stackLow
    rw [ha.2.2]
    have eq (x : Val) : x + addr j - (x + 8 - addr 528) = addr j + addr 520 := by bv_omega
    rw [eq,← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  exact h.frame _ (ha.2.1.stackApart _ within).2.2

theorem Transfer.stackEq (h : Transfer e m a t) (q : Val) :
    stack (sub e t) q ↔ stack e q := by simp only [stack,stackLow,sub,tailEnv,target,h.ready.sp]

theorem Transfer.admissible (he : Entry m a) (ha : admitted e m a) (space : required ≤ a.capacity)
    (h : Transfer e m a t) :
    lantern_sr_hash.machine.admissible (sub e t) t.mem.read (pair a) := by
  have sep (q : Val) (hq : stack (sub e t) q) := ha.2.1.stackApart q ((h.stackEq q).mp hq)
  refine ⟨lantern_sr_hash.bodyChecked,ha.1.tail,⟨ha.2.1.valid,(h.ready.loaded ha).2,h.ready.live,
    ?_,fun _ => rfl,show 4 ≤ 6 by decide,?_,?_,h.ready.df,?_,?_,?_,?_,?_,ha.2.1.codePerm,?_,?_,?_⟩,ha.2.2⟩
  · exact (BitVec.add_zero e.base).symm
  · intro v hv
    have w := he.workFit
    have o := he.outFit
    unfold Fits at *
    unfold required at space
    change v ∈ [a.work+32,a.work+96,a.work+8,a.out] at hv
    simp at hv
    rcases hv with rfl | rfl | rfl | rfl <;> omega
  · intro i hi
    have ih : i < 4 := hi
    have four : t.regs.get .rcx = addr a.out :=
      (h.ready.regs .rcx (by decide) (by decide) (by decide) (by decide)).trans
        (ha.2.1.argValues 3 (by simp [argsList]))
    match i with
    | 0 => exact h.first
    | 1 => exact h.count
    | 2 => exact h.header
    | 3 => exact four
    | _+4 => omega
  · simpa only [sub,tailEnv,target,h.ready.sp] using ha.2.1.aligned
  · simpa only [sub,tailEnv,target,h.ready.sp] using ha.2.1.stackFits
  · change canonical (t.mem.readSize .q (t.regs.get .rsp)) = true
    rw [h.ready.ret ha]
    exact ha.2.1.returnCanonical
  · intro q hq
    have hh := sep q hq
    exact ⟨hh.1,fun r => hh.2.1 (tailRead (b := t.mem.read) space q r),
      fun w => hh.2.2 (tailWrite (b := t.mem.read) space q w)⟩
  · exact fun q hw => ha.2.1.dataApart q (tailWrite (b := t.mem.read) space q hw)
  · exact fun q hq => ha.2.1.stackPerm q ((h.stackEq q).mp hq)
  · exact fun q hr => ha.2.1.readPerm q (tailRead (b := t.mem.read) space q hr)
  · exact fun q hw => ha.2.1.writePerm q (tailWrite (b := t.mem.read) space q hw)

theorem Transfer.tail (he : Entry m a) (ha : admitted e m a) (space : required ≤ a.capacity)
    (h : Transfer e m a t) :
    ∃ f l, Run (tailFetch e) (target e t) l f ∧ closes 0 l = true ∧
      SrHash.spec.Guarantees .x86_64 lantern_sr_hash.stepBound (stack (sub e t))
        t.mem.read (pair a) (project (sub e t) f l) ∧ machine.returned e f := by
  obtain ⟨⟨f,_,l,w,c,rfl⟩,all⟩ := lantern_sr_hash.equal (sub e t)
    t.mem.read (pair a) (tailEntry he space h.payload) (h.admissible he ha space)
  obtain ⟨g,⟨⟨pc,sp,saved,df⟩,fp⟩⟩ := all f _ ⟨l,w,c,rfl⟩
  have ret := h.ready.ret ha
  refine ⟨f,l,w,c,g,⟨pc.trans ret,sp.trans (congrArg (· + 8) h.ready.sp),
    ?_,df⟩,Eq.trans (show platform f = platform t from fp) h.ready.fp⟩
  intro r hr
  refine (saved r hr).trans (h.ready.regs r ?_ ?_ ?_ ?_)
  all_goals simp [sysvCalleeSaved] at hr;rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem Transfer.samePublic {e' : Env} {n : Memory} {t' : Cpu}
    (h : Transfer e m a t) (h' : Transfer e' n a t') (pub : SamePublic e e') :
    SamePublic (sub e t) (sub e' t') := by
  obtain ⟨base,text,_,bound,_,sp,_,regs⟩ := pub
  refine ⟨base,text,rfl,bound,base,h.ready.sp.trans (sp.trans h'.ready.sp.symm),
    h.ready.df.trans h'.ready.df.symm,?_⟩
  intro j hj
  change t.regs.get j = t'.regs.get j
  have same := regs j hj
  simp [sysvArgRegs] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h.first.trans h'.first.symm
  · exact h.count.trans h'.count.symm
  · exact h.header.trans h'.header.symm
  all_goals
    exact (h.ready.regs _ (by decide) (by decide) (by decide) (by decide)).trans
      (same.trans (h'.ready.regs _ (by decide) (by decide) (by decide) (by decide)).symm)

end Lantern.X86_64.ForkDataRoot
