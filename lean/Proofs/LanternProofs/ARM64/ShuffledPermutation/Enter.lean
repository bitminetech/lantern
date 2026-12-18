import LanternProofs.ARM64.ShuffledPermutation.Steps

namespace Lantern.ARM64.ShuffledPermutation

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ShuffledPermutation
open Lantern.Reference.ShuffledIndex (rounds roundBound prefixIndex prefixBound seedAt Seed inside rootExt)
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000

open Lantern.Proofs.ARM64.lantern_sha256_short
  (linkedWords linkedArr linkedWords_length shaAddress shaOffset mkEvent fixEnv)
variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

open Lantern.ARM64.ForkDataRoot (Stable platform field store)
open Lantern.Reference.ForkDataRoot (Wrote)

def savedRegs (e : Env) (b : Reference.Memory) :=
  u64At b (low e) = (get e.state 29).toNat ∧
  u64At b (low e+8) = (get e.state 30).toNat

theorem enterStep (ha : admitted e m a) :
    ∃ s, Ready e 1 s ∧ Segment e e.state s [startEvent e] ∧
      savedRegs e s.mem.read8 ∧ (∀ q, ¬Within (low e) 16 q → s.mem.read8 q = m q) ∧
      ∀ j, get s j = get e.state j := by
  have st : Stable e e.state.mem := ⟨fun _ _ => rfl,fun _ => rfl,fun _ h => h⟩
  have pc : e.state.pc = atPC e 0 := by
    rw [ha.2.pc,ha.1.offset];exact (BitVec.add_zero _).symm
  let b := pairStore e.state.mem (low e) (get e.state 29) (get e.state 30)
  let t := ((e.state.setMem b).writeReg64 .sp (addr (low e))).advancePC
  have ptr : e.state.sp + (-176#64) + 8#64 = addr (low e+8) := by
    rw [lowAddr ha]; exact (BitVec.ofNat_add _ _).symm
  have cpu : e.prog.evalInst enter e.state = t := by
    have z := exec_stp_pre_29_30 (Arm64.evalSvc e.prog.svc) e.state (-176#64) (aligned ha.2.spAligned)
      (by rw [lowAddr ha]; exact canPut ha st (i := 0) (by decide))
      (by rw [ptr]; exact canPut ha st (i := 8) (by decide))
    rw [ptr, lowAddr ha] at z
    exact z
  have stable : Stable e b := pairStable ha st (i := 0) (by decide) _ _
  have path : Segment e e.state t [startEvent e] := by
    intro f l w
    have hf : e.prog.fetchMem e.state.mem e.state.pc = some enter :=
      fetch ha.1 ha.1.loaded ⟨0,by decide⟩ pc
    have walk := dwalk_flat_step (mkEv := e.mkEvent) ha.2.running hf rfl rfl (cpu.symm ▸ w)
    have obs : mkEvent enter e.state = startEvent e := by
      change Event.mk e.state.pc e.state.sp
        [⟨true,e.state.sp+(-176#64),8⟩,⟨true,e.state.sp+(-176#64)+8#64,8⟩] none = _
      rw [pc,ptr,lowAddr ha];rfl
    rw [ha.1.mkEvent,obs] at walk
    rw [ha.1.mkEvent]
    exact walk
  obtain ⟨x,y,out⟩ := pairResult e.state.mem (get e.state 29) (get e.state 30)
    (localFit ha (i := 0) (n := 16) (by decide))
  exact ⟨t,⟨forward (s := (e.state.setMem b).writeReg64 .sp (addr (low e))) pc,
    ha.2.running,rfl,rfl,rfl,stable⟩,path,⟨x,y⟩,fun q hq => (out q hq).trans (ha.2.memory q),fun _ => rfl⟩


def Saved (e : Env) (b : Reference.Memory) (n : Nat := 6) :=
  savedRegs e b ∧ ∀ j, 1 ≤ j → j < n →
    u64At b (low e+16*j) = (get e.state (17+2*j)).toNat ∧
    u64At b (low e+16*j+8) = (get e.state (17+2*j+1)).toNat

def Original (e : Env) (m b : Reference.Memory) :=
  ∀ q, ¬stack e q → b q = m q

theorem Saved.keep {b c : Reference.Memory} (ha : admitted e m a) (h : Saved e b)
    (same : ∀ q, Within (low e) 96 q → c q = b q) : Saved e c := by
  have keep (j : Nat) (hj : j+8 ≤ 96) : u64At c (low e+j) = u64At b (low e+j) :=
    wordEq (localFit ha (by omega)) fun q hq => same q (by unfold Within at *;omega)
  refine ⟨⟨(keep 0 (by decide)).trans h.1.1,(keep 8 (by decide)).trans h.1.2⟩,fun j lo hi => ?_⟩
  exact ⟨(keep _ (by omega)).trans (h.2 j lo hi).1,
    (keep (16*j+8) (by omega)).trans (h.2 j lo hi).2⟩

theorem saveCPU (prog : Program) (s : State) (j : Nat) (o : BitVec 64) (hsp : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+o) 8 = true) (h2 : s.mem.canWrite (s.sp+o+8#64) 8 = true) :
    prog.evalInst (save j o) s =
      (s.setMem ((s.mem.write64 (s.sp+o) (get s j)).write64 (s.sp+o+8#64) (get s (j+1)))).advancePC := by
  have hc : checkAddrSPAligned s (.Offset .sp o) = true := hsp
  have hev : evalAddrMode s (.Offset .sp o) = (s.sp+o, none) := rfl
  simp only [Program.evalInst,save,execInstWithSvc,execStp,hc,Bool.not_true,Bool.false_eq_true,
    ↓reduceIte,hev,MemWidth.bytes,h1,h2,Bool.and_self,Arm64.Memory.writeSized]

def Initial (e : Env) (s : State) :=
  ∀ j, j ≠ 29 → j < 31 → get s j = get e.state j

theorem saveStep (ha : admitted e m a) (h : Ready e i s)
    (lo : 1 ≤ n) (hi : n ≤ 5) (ix : i < 114)
    (code : (ops a.preset)[i]! = save (17+2*n) (addr (16*n)))
    (regs : Saved e s.mem.read8 n) (mem : Original e m s.mem.read8) (eq : Initial e s) :
    ∃ t, Ready e (i+1) t ∧ Segment e s t [ev e i (slots e true (16*n))] ∧
      Saved e t.mem.read8 (n+1) ∧ Original e m t.mem.read8 ∧ Initial e t := by
  let j := 17+2*n
  let o := 16*n
  have jo : j+1 < 29 := by unfold j;omega
  have a1 : 16 ≤ o := by unfold o;omega
  have a2 : o+16 ≤ 96 := by unfold o;omega
  let b := pairStore s.mem (low e+o) (get e.state j) (get e.state (j+1))
  let t := (s.setMem b).advancePC
  have p1 : s.sp+addr o = addr (low e+o) := by rw [h.sp];exact (BitVec.ofNat_add _ _).symm
  have p2 : s.sp+addr o+8#64 = addr (low e+o+8) := by rw [p1];exact (BitVec.ofNat_add _ 8).symm
  have cpu : e.prog.evalInst (save j (addr o)) s = t := by
    rw [saveCPU _ _ _ _ (h.alignedSP ha)
      (by rw [p1];exact canPut ha h.stable (i := o) (by omega))
      (by rw [p2];exact canPut ha h.stable (i := o+8) (by omega)),p2,p1,
      eq j (by omega) (by omega),eq (j+1) (by omega) (by omega)]
    rfl
  have obs : mkEvent (save j (addr o)) s = ev e i (slots e true o) := by
    change Event.mk s.pc s.sp [⟨true,s.sp+addr o,8⟩,⟨true,s.sp+addr o+8#64,8⟩] none = _
    rw [p2,p1,h.sp,h.pc];rfl
  have stable : Stable e b := pairStable ha h.stable (i := o) (by omega) _ _
  obtain ⟨x,y,out⟩ := pairResult s.mem (get e.state j) (get e.state (j+1))
    (localFit ha (i := o) (n := 16) (by omega))
  have tmp (k : Nat) (hk : k+8 ≤ o) : u64At b.read8 (low e+k) = u64At s.mem.read8 (low e+k) :=
    wordEq (localFit ha (by omega)) (fun q hq => out q (by unfold Within at *;omega))
  refine ⟨t,⟨forward (s := s.setMem b) h.pc,h.running,h.sp,h.fp,h.saved,stable⟩,
    one ha h ix code rfl rfl cpu _ obs,
    ⟨⟨(tmp 0 (by omega)).trans regs.1.1,(tmp 8 (by omega)).trans regs.1.2⟩,?_⟩,?_,eq⟩
  · intro k hk le
    by_cases z : k = n
    · subst k;exact ⟨x,y⟩
    obtain ⟨l,r⟩ := regs.2 k hk (by omega)
    exact ⟨(tmp (16*k) (by unfold o;omega)).trans l,(tmp (16*k+8) (by unfold o;omega)).trans r⟩
  · intro q ns
    have hh : ¬Within (low e) 176 q := mt (localStack ha) ns
    exact (out q (by unfold Within at *;omega)).trans (mem q ns)

def front (e : Env) :=
  [startEvent e,ev e 1,ev e 2 (slots e true 16),ev e 3 (slots e true 32),
    ev e 4 (slots e true 48),ev e 5 (slots e true 64),ev e 6 (slots e true 80)]

theorem setup (ha : admitted e m a) :
    ∃ s, Ready e 7 s ∧ Segment e e.state s (front e) ∧
      Saved e s.mem.read8 ∧ Original e m s.mem.read8 ∧ Initial e s := by
  obtain ⟨s,h,p,regs,mem,eq⟩ := enterStep ha
  have cpu : e.prog.evalInst frame s = (put s 29 s.sp).advancePC := by
    rw [frame,addSP,show (0 : BitVec 12).zeroExtend 64 = 0#64 from rfl,BitVec.add_zero]
  obtain ⟨t,ht,q,_,other,mt⟩ := register ha h (by decide) rfl rfl rfl 29 (by decide)
    _ cpu [] (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)

  have e2 : Initial e t := fun j nej hj => (other j hj nej).trans (eq j)
  have r2 : Saved e t.mem.read8 1 := by rw [mt]; exact ⟨regs,by intro j lo hi;omega⟩
  have m2 : Original e m t.mem.read8 := by
    rw [mt]
    intro q ns
    have hq := _root_.mt (localStack ha (q := q)) ns
    exact mem q (by unfold Within at *;omega)
  obtain ⟨s3,h3,p2,r3,m3,e3⟩ := saveStep ha ht (n := 1) (by decide)
    (by decide) (by decide) rfl r2 m2 e2
  obtain ⟨s4,h4,p3,r4,m4,e4⟩ := saveStep ha h3 (n := 2) (by decide)
    (by decide) (by decide) rfl r3 m3 e3
  obtain ⟨s5,h5,p4,r5,m5,e5⟩ := saveStep ha h4 (n := 3) (by decide)
    (by decide) (by decide) rfl r4 m4 e4
  obtain ⟨s6,h6,p5,r6,m6,e6⟩ := saveStep ha h5 (n := 4) (by decide)
    (by decide) (by decide) rfl r5 m5 e5
  obtain ⟨s7,h7,p6,r7,m7,e7⟩ := saveStep ha h6 (n := 5) (by decide)
    (by decide) (by decide) rfl r6 m6 e6
  exact ⟨_,h7,(((((p.join q).join p2).join p3).join p4).join p5).join p6,r7,m7,e7⟩

end Lantern.ARM64.ShuffledPermutation
