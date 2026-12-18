import LanternProofs.ARM64.ComputeDomain.Enter

namespace Lantern.ARM64.ComputeDomain

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ComputeDomain
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2800000
set_option maxRecDepth 16000

open Lantern.Proofs.ARM64.lantern_sha256_at
  (linkedWords linkedArr linkedWords_length callDisp shaAddress shaOffset mkEvent fixEnv)
variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

open Lantern.ARM64.ForkDataRoot (Stable platform field store)
open Lantern.Reference.ForkDataRoot (Wrote)

def front (e : Env) := [startEvent e,ev e 1,ev e 2 (slots e true 16),ev e 3,ev e 4,ev e 5,ev e 6,callEvent e]

structure Call (e : Env) (m : Reference.Memory) (a : Args) (s : State) : Prop where
  pc : s.pc = ForkDataRoot.startPC e
  running : s.status = .Running
  sp : s.sp = addr (low e)
  fp : platform s = platform e.state
  held : ∀ j, 18 ≤ j → j ≤ 28 → get s j = get e.state j
  stable : Stable e s.mem
  saved : Saved e a s.mem.read8
  mem : ∀ q, ¬stack e q → s.mem.read8 q = m q
  version : get s 0 = addr a.version
  genesis : get s 1 = addr a.genesis
  work : get s 2 = addr a.work
  root : get s 3 = addr (dst e)
  link : get s 30 = atPC e 8
  extra : ∀ j, 4 ≤ j → j < 8 → get s j = get e.state j
  path : ∀ ⦃f log⦄, DWalk e.prog e.mkEvent 1 s f log →
    DWalk e.prog e.mkEvent 0 e.state f (front e ++ log)

theorem setup (ha : admitted e m a) :
    ∃ s, Ready e 3 s ∧ Segment e e.state s [startEvent e,ev e 1,ev e 2 (slots e true 16)] ∧
      Saved e a s.mem.read8 ∧ (∀ q, ¬stack e q → s.mem.read8 q = m q) ∧
      ∀ j, j < 8 → get s j = get e.state j := by
  obtain ⟨s,h,p,regs,mem,eq⟩ := enterStep ha
  have cpu : e.prog.evalInst frame s = (put s 29 s.sp).advancePC := by
    rw [frame,addSP,show (0 : BitVec 12).zeroExtend 64 = 0#64 from rfl,BitVec.add_zero]
  obtain ⟨t,ht,q,_,other,mt⟩ := register ha h (by decide) rfl rfl rfl 29 (by decide)
    _ cpu [] (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  have agree (j : Nat) (hj : j < 8) := (other j (by omega) (by omega)).trans (eq j)
  obtain ⟨u,hu,r,saved,frameMem,same⟩ := saveStep ha ht (mt.symm ▸ regs) (mt.symm ▸ mem)
    ((agree 0 (by decide)).trans (ha.2.argRegs 0 (by simp [argsList])))
    ((agree 4 (by decide)).trans (ha.2.argRegs 4 (by simp [argsList])))
  exact ⟨u,hu,(p.join q).join r,saved,frameMem,fun j hj => (same j).trans (agree j hj)⟩

theorem before (ha : admitted e m a) : ∃ s, Call e m a s := by
  obtain ⟨s3,h3,p,saved,mem,eq⟩ := setup ha
  obtain ⟨s4,h4,p3,x3,r3,m3⟩ := register ha h3 (by decide) (op := (mv 0 1)) rfl rfl rfl 0 (by decide)
    (get s3 1) (move _ _ 0 1) [] (Event.mk.injEq .. |>.mpr ⟨h3.pc,h3.sp,rfl,rfl⟩)
  obtain ⟨s5,h5,p4,x4,r4,m4⟩ := register ha h4 (by decide) (op := (mv 1 2)) rfl rfl rfl 1 (by decide)
    (get s4 2) (move _ _ 1 2) [] (Event.mk.injEq .. |>.mpr ⟨h4.pc,h4.sp,rfl,rfl⟩)
  obtain ⟨s6,h6,p5,x5,r5,m5⟩ := register ha h5 (by decide) (op := (mv 2 3)) rfl rfl rfl 2 (by decide)
    (get s5 3) (move _ _ 2 3) [] (Event.mk.injEq .. |>.mpr ⟨h5.pc,h5.sp,rfl,rfl⟩)
  obtain ⟨s7,h7,p6,x6,r6,m6⟩ := register ha h6 (by decide) (op := temp) rfl rfl rfl 3 (by decide)
    (addr (dst e)) (by
      rw [temp,addSP,h6.sp]
      exact congrArg (fun x => (put s6 3 x).advancePC) (BitVec.ofNat_add (low e) 32).symm) [] (Event.mk.injEq .. |>.mpr ⟨h6.pc,h6.sp,rfl,rfl⟩)

  let t := (put s7 30 (atPC e 8)).setPC (ForkDataRoot.startPC e)
  have pc : s7.pc + (-124#64) = ForkDataRoot.startPC e := by
    rw [h7.pc,atPC,startPC,BitVec.add_assoc,BitVec.add_assoc];rfl
  have cpu : e.prog.evalInst invoke s7 = t := by
    change (s7.writeReg64 .lr (s7.pc+4#64)).setPC (s7.pc+(-124#64)) = _
    rw [pc,show s7.pc+4#64 = atPC e 8 from forward h7.pc]
    rfl
  have mm := m6.trans (m5.trans (m4.trans m3))
  have other (j : Nat) (hj : j < 30) : get t j = get s7 j := by
    change get (put s7 30 (atPC e 8)) j = _
    apply getPutOther
    intro eq'
    have := congrArg BitVec.toNat eq'
    simp only [BitVec.toNat_ofNat] at this
    omega
  refine ⟨t,rfl,h7.running,h7.sp,h7.fp,fun j l u => (other j (by omega)).trans (h7.saved j l u),
    h7.stable,show Saved e a s7.mem.read8 from mm.symm ▸ saved,
    show ∀ q, ¬stack e q → s7.mem.read8 q = m q from mm.symm ▸ mem,?_,?_,?_,?_,rfl,?_,?_⟩
  · rw [other 0 (by decide),r6 _ (by decide) (by decide),r5 _ (by decide) (by decide),r4 _ (by decide) (by decide),x3,eq _ (by decide)]
    exact ha.2.argRegs 1 (by simp [argsList])
  · rw [other 1 (by decide),r6 _ (by decide) (by decide),r5 _ (by decide) (by decide),x4,r3 _ (by decide) (by decide),eq _ (by decide)]
    exact ha.2.argRegs 2 (by simp [argsList])
  · rw [other 2 (by decide),r6 _ (by decide) (by decide),x5,r4 _ (by decide) (by decide),r3 _ (by decide) (by decide),eq _ (by decide)]
    exact ha.2.argRegs 3 (by simp [argsList])
  · rw [other 3 (by decide),x6]

  · intro j l u
    rw [other j (by omega),r6 _ (by omega) (by omega),r5 _ (by omega) (by omega),
      r4 _ (by omega) (by omega),r3 _ (by omega) (by omega),eq _ u]
  · intro f log w
    have hf : e.prog.fetchMem s7.mem s7.pc = some invoke :=
      fetch ha.1 (h7.loaded ha) ⟨7,by decide⟩ h7.pc
    have call : DWalk e.prog e.mkEvent 0 s7 f (callEvent e :: log) := by
      have obs : e.mkEvent invoke s7 = callEvent e := by
        rw [ha.1.mkEvent]
        exact Event.mk.injEq .. |>.mpr ⟨h7.pc,h7.sp,rfl,congrArg some pc⟩
      rw [← obs]
      exact .step h7.running hf (by decide) (cpu.symm ▸ w)
    exact ((((p.join p3).join p4).join p5).join p6) call

end Lantern.ARM64.ComputeDomain
