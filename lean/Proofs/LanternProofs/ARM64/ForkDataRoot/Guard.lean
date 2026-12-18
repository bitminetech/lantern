import LanternProofs.ARM64.ForkDataRoot.Steps

namespace Lantern.ARM64.ForkDataRoot

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ForkDataRoot
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

open Lantern.Proofs.ARM64.lantern_sha256_at
  (linkedWords linkedArr linkedWords_length callDisp shaAddress shaOffset mkEvent fixEnv)
variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

def testTicks (a : Args) : List Tick := [(0,rd a.work 8),(1,[]),(2,[])]

structure Inputs (a : Args) (s : State) : Prop where
  version : get s 0 = addr a.version
  genesis : get s 1 = addr a.genesis
  work : get s 2 = addr a.work

theorem guardStep (he : Entry m a) (ha : admitted e m a) :
    ∃ t, Ready e (if required ≤ a.capacity then 3 else 22) t ∧
      Segment e e.state t (testTicks a) ∧ Inputs a t ∧ t.mem.read8 = m := by
  have pc : e.state.pc = atPC e 0 := by
    rw [ha.2.pc,ha.1.offset,atPC,startPC,Nat.mul_zero,show addr 0 = 0#64 from rfl,BitVec.add_zero]
  have h0 : Ready e 0 e.state :=
    ⟨pc,ha.2.running,rfl,rfl,fun _ _ _ _ => rfl,fun _ _ => rfl,fun _ => rfl,fun _ h => h⟩
  have hw : get e.state 2 = addr a.work := ha.2.argRegs 2 (by simp [argsList])
  have mem : e.state.mem.read8 = m := funext ha.2.memory
  obtain ⟨s1,h1,w0,val,k0,m0⟩ := readAt ha he h0 (by decide) 2 0 rfl
    (p := a.work) (Or.inr (Or.inr ⟨Nat.le_refl _,Nat.le_refl _⟩))
    (by rw [hw,show addr 0 = 0#64 from rfl,BitVec.add_zero]) a.capacity (by rw [mem,he.count])
  let s2 := (s1.setPState (AddWithCarry64 (get s1 9) (~~~1048576#64) true).2).advancePC
  have h2 : Ready e 2 s2 :=
    ⟨forward (s := s1.setPState _) h1.pc,h1.running,h1.sp,h1.fp,h1.saved,h1.stable⟩
  have step : e.prog.evalInst cmpLimit s1 = s2 := by rfl
  have w1 := one ha h1 (by decide) (op := cmpLimit) rfl rfl rfl step []
    (Event.mk.injEq .. |>.mpr ⟨h1.pc,h1.sp,rfl,rfl⟩)
  have cnt : a.capacity < 2^64 := he.count ▸ ComputeForkVersion.u64At_lt m a.work
  have cmp : s2.pstate.c = false ↔ ¬ required ≤ a.capacity := by
    change (AddWithCarry64 (get s1 9) (~~~1048576#64) true).2.c = false ↔ _
    rw [subC,val,decide_eq_false_iff_not,show (addr a.capacity).toNat = a.capacity % 2^64 from rfl,Nat.mod_eq_of_lt cnt]
    rfl
  have br := conditionLo e.prog s2 80
  have args : Inputs a s1 := ⟨(k0 0 (by decide) (by decide)).trans (ha.2.argRegs 0 (by simp [argsList])),
      (k0 1 (by decide) (by decide)).trans (ha.2.argRegs 1 (by simp [argsList])),
      (k0 2 (by decide) (by decide)).trans hw⟩
  have same : s1.mem.read8 = m := by rw [m0,mem]
  by_cases space : required ≤ a.capacity
  · rw [ite_eq_left space]
    rw [ite_eq_right (mt cmp.mp (by exact fun h => h space))] at br
    have w2 := one ha h2 (by decide) (op := .bCond .CC 80) rfl rfl rfl br []
      (Event.mk.injEq .. |>.mpr ⟨h2.pc,h2.sp,rfl,rfl⟩)
    exact ⟨s2.advancePC,⟨forward h2.pc,h2.running,h2.sp,h2.fp,h2.saved,h2.stable⟩,
      w0.join (w1.join w2),⟨args.version,args.genesis,args.work⟩,same⟩
  · rw [ite_eq_right space]
    rw [ite_eq_left (cmp.mpr space)] at br
    have w2 := one ha h2 (by decide) (op := .bCond .CC 80) rfl rfl rfl br []
      (Event.mk.injEq .. |>.mpr ⟨h2.pc,h2.sp,rfl,rfl⟩)
    have jump : s2.pc + 80#64 = atPC e 22 := by
      rw [h2.pc,atPC,BitVec.add_assoc]
      rfl
    exact ⟨s2.setPC (s2.pc+80),⟨jump,h2.running,h2.sp,h2.fp,h2.saved,h2.stable⟩,
      w0.join (w1.join w2),⟨args.version,args.genesis,args.work⟩,same⟩

def shortTicks (a : Args) : List Tick := testTicks a ++ [(22,[]),(23,[])]

theorem shortRun (he : Entry m a) (ha : admitted e m a) (no : ¬ required ≤ a.capacity) :
    ∃ f, DWalk e.prog e.mkEvent 0 e.state f ((shortTicks a).map (observe e)) ∧
      get f 0 = 1#64 ∧ f.mem.read8 = m ∧ Returned e f ∧ platform f = platform e.state := by
  obtain ⟨s,h,pre,_,mem⟩ := guardStep he ha
  rw [ite_eq_right no] at h
  obtain ⟨t,ht,w,ret,_,mt⟩ := register ha h (by decide)
    (op := movZ 0 1) rfl rfl rfl 0 (by decide) _ (movZStep ..) []
    (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  have f : e.prog.fetchMem t.mem t.pc = some retInst := fetch ha.1 (ht.loaded ha) ⟨23, by decide⟩ ht.pc
  have last := DWalk.last (mkEv := e.mkEvent) ht.running f rfl (by rw [retStep];exact ht.running)
  have ev : e.mkEvent retInst t = observe e (23,[]) := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨ht.pc,ht.sp,rfl,rfl⟩
  rw [ev,retStep] at last
  exact ⟨_,pre (w last),ret,show t.mem.read8 = m by rw [mt,mem],
    ⟨ht.saved 30 (by decide) (by decide) (by decide),ht.sp,
      fun k lo hi => ht.saved k (by omega) (by omega) (by omega),
      ht.saved 18 (by decide) (by decide) (by decide)⟩,ht.fp⟩

end Lantern.ARM64.ForkDataRoot
