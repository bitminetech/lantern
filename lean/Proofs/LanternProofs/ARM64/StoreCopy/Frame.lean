import LanternProofs.ForkDataRoot
import LanternProofs.ARM64.StoreCopy.Program

namespace Lantern.Proofs.ARM64.StoreCopy

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.StoreCopy
open Lantern.Proofs.ARM64.lantern_get_total_active_balance (mkEvent)
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

open Lantern.ARM64.ForkDataRoot (Stable platform field store)
open Lantern.Reference.ForkDataRoot (Wrote)
open Lantern.ARM64


def program (e : Env) (a : Args) := Program.ofWords e.base (words a.preset).toList
def inst (a : Args) (i : Nat) : Instr := (ops a.preset)[i]!
abbrev atPC (e : Env) (i : Nat) := e.base + addr (4*i)

structure Image (e : Env) (a : Args) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 420
  prog : e.prog = program e a
  mkEvent : e.mkEvent = lantern_get_total_active_balance.mkEvent
  loaded : (program e a).CodeLoaded e.state.mem

abbrev admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  Image e a ∧ Admissible (argsList a) 0 (Readable a) (Writable a) e m

theorem fetch (hm : Image e a) (hload : (program e a).CodeLoaded s.mem) (i : Fin 105)
    (hpc : s.pc = atPC e i.val) : e.prog.fetchMem s.mem s.pc = some (inst a i.val) := by
  have lt : i.val < (words a.preset).size := by
    rw [size];exact i.isLt
  rw [hm.prog,hpc]
  have hw := fetch_word_at e.base (words a.preset) s.mem hload ⟨i.val,lt⟩
  exact hw.trans (decoded a.preset i)

theorem forward (h : s.pc = atPC e i) : s.advancePC.pc = atPC e (i+1) := by
  change s.pc + 4#64 = _
  rw [h,atPC,atPC,Nat.mul_add,Nat.mul_one,addr,addr,BitVec.ofNat_add,BitVec.add_assoc]

/-- Preserve the full 128 bits of v8 through v15 and the status register. -/
def VectorFrame (s b : State) : Prop :=
  s.fpsr = b.fpsr ∧ ∀ j : BitVec 5, 8 ≤ j.toNat → j.toNat ≤ 15 →
    s.readVReg128 j = b.readVReg128 j

theorem VectorFrame.refl (s : State) : VectorFrame s s := ⟨rfl,fun _ _ _ => rfl⟩

theorem VectorFrame.pair {s b : State} (h : VectorFrame s b)
    (i k : BitVec 5) (hi : i.toNat < 8) (hk : k.toNat < 8) (x y : BitVec 128) :
    VectorFrame (((s.writeVReg128 i x).writeVReg128 k y).advancePC) b := by
  refine ⟨h.1,fun j lo up => ?_⟩
  have ni : j ≠ i := by intro eq;subst j;omega
  have nk : j ≠ k := by intro eq;subst j;omega
  change ((s.writeVReg128 i x).writeVReg128 k y).readVReg128 j = _
  simpa only [State.readVReg128,State.writeVReg128,VRegFile.read,VRegFile.write,
    ni,nk,ite_false,Ne.symm ni,Ne.symm nk] using h.2 j lo up

structure Ready (e : Env) (i : Nat) (s : State) : Prop where
  pc : s.pc = atPC e i
  running : s.status = .Running
  sp : s.sp = e.state.sp
  vectors : VectorFrame s e.state
  saved : ∀ j, 18 ≤ j → j ≤ 30 → get s j = get e.state j
  stable : Stable e s.mem

theorem Ready.loaded (ha : admitted e m a) (h : Ready e i s) :
    (program e a).CodeLoaded s.mem := by
  apply h.stable.keep ha.1.loaded (Nat.le_refl _)
  have len : (program e a).code.length = 420 := by
    rw [program,ofWords_code_length,Array.length_toList,size]
  rw [len,ha.1.size]
  exact Nat.le_refl _

abbrev rd (p n : Nat) : List DataAccess := [⟨false,addr p,n⟩]
abbrev wr (p n : Nat) : List DataAccess := [⟨true,addr p,n⟩]
def ev (e : Env) (i : Nat) (ds : List DataAccess := []) : Event :=
  ⟨atPC e i,e.state.sp,ds,none⟩
def Segment (e : Env) (s t : State) (l : List Event) :=
  ∀ ⦃f log⦄, DWalk e.prog e.mkEvent 0 t f log →
    DWalk e.prog e.mkEvent 0 s f (l ++ log)

theorem Segment.join {u : State} {xs ys : List Event}
    (x : Segment e s t xs) (y : Segment e t u ys) : Segment e s u (xs++ys) := by
  intro f l w
  rw [List.append_assoc]
  exact x (y w)

theorem one (ha : admitted e m a) (h : Ready e i s) (hi : i < 105)
    {op : Instr} (code : inst a i = op) (nr : isReturn op = false) (nc : isCall op = false)
    (cpu : e.prog.evalInst op s = t) (kind : List DataAccess)
    (obs : mkEvent op s = ⟨atPC e i,e.state.sp,kind,none⟩) :
    Segment e s t [ev e i kind] := by
  intro f l w
  have fetch := (fetch ha.1 (h.loaded ha) ⟨i,hi⟩ h.pc).trans (congrArg some code)
  have walk := dwalk_flat_step (mkEv := e.mkEvent) h.running fetch nr nc (cpu.symm ▸ w)
  rw [ha.1.mkEvent] at walk ⊢
  rw [obs] at walk
  exact walk

theorem register (ha : admitted e m a) (h : Ready e i s) (hi : i < 105)
    {op : Instr} (code : inst a i = op) (nr : isReturn op = false) (nc : isCall op = false)
    (j : Nat) (small : j < 18) (v : BitVec 64)
    (cpu : e.prog.evalInst op s = (put s j v).advancePC)
    (kind : List DataAccess) (obs : mkEvent op s = ⟨atPC e i,e.state.sp,kind,none⟩) :
    ∃ t, Ready e (i+1) t ∧ Segment e s t [ev e i kind] ∧ get t j = v ∧
      (∀ b, b < 31 → b ≠ j → get t b = get s b) ∧ t.mem = s.mem := by
  have same (b : Nat) (hb : b < 31) (hne : b ≠ j) :
      get (put s j v).advancePC b = get s b := by
    have ne : BitVec.ofNat 5 b ≠ BitVec.ofNat 5 j := by
      intro heq
      have := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat] at this
      omega
    rw [getNext,getPutOther _ _ _ _ ne]
  refine ⟨_,⟨forward (s := put s j v) h.pc,h.running,h.sp,⟨h.vectors.1,h.vectors.2⟩,?_,h.stable⟩,one ha h hi code nr nc cpu kind obs,?_,same,rfl⟩
  · intro r l u
    exact (same r (by omega) (by omega)).trans (h.saved r l u)
  · rw [getNext,getPutSame _ _ _ (by intro hh;have := congrArg BitVec.toNat hh;simp only [BitVec.toNat_ofNat] at this;omega)]



theorem stableWrite {b : Arm64.Memory} (h : Stable e b) (fit : Fits p 8)
    (safe : ∀ q, Within p 8 q → ¬image e q) (x : BitVec 64) :
    Stable e (b.write64 (addr p) x) :=
  ⟨fun q im => (read8_write64_outside b p fit x q (fun z => safe q z im)).trans (h.unchanged q im),
    fun q => (perm_write64 b _ q x).trans (h.perm q),
    fun q hz => isLazyFree_write64_false b _ q x (h.lazy q hz)⟩

private theorem loadField (p : Program) (s : State) (dst base : Nat) (off : BitVec 64)
    (hc : s.mem.canRead (get s base + off) 8 = true) :
    p.evalInst (field dst base off) s =
      (put s dst (s.mem.read64 (get s base + off))).advancePC := by
  change s.mem.canRead (s.readReg64 (.gpr (BitVec.ofNat 5 base)) + off) 8 = true at hc
  simp [Program.evalInst, execInstWithSvc, field, execLdr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.readSized, argReg, hc]
  rfl

theorem readAt (ha : admitted e m a) (h : Ready e i s) (hi : i < 105)
    (d b off : Nat) (small : d < 18) (code : inst a i = field d b (addr off))
    (perm : s.mem.canRead (addr p) 8 = true) (loc : get s b + addr off = addr p) (v : Nat) (val : u64At s.mem.read8 p = v) :
    ∃ t, Ready e (i+1) t ∧ Segment e s t [ev e i (rd p 8)] ∧ get t d = addr v ∧
      (∀ k, k < 31 → k ≠ d → get t k = get s k) ∧ t.mem = s.mem := by
  have data : s.mem.read64 (addr p) = addr v := by
    apply BitVec.eq_of_toNat_eq
    rw [read64_toNat_eq_u64At s.mem s.mem.read8 (fun _ => rfl),← val,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (ComputeForkVersion.u64At_lt _ _)]
  refine register ha h hi code rfl rfl d small _ ?_ _ ?_
  · rw [loadField _ _ _ _ _ (loc.symm ▸ perm),loc,data]
  · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun p => [DataAccess.mk false p 8]) loc,rfl⟩


theorem inRead (ha : admitted e m a) (h : Ready e i s)
    (fit : Fits p 8) (rd : ∀ q, Within p 8 q → Readable a q) :
    s.mem.canRead (addr p) 8 = true :=
  canRead8_of_canRead1 _ _ fun _ hj => h.stable.read (ha.2.readPerm _ (rd _ (ForkDataRoot.byteIn fit hj)))

private theorem storeStep (p : Program) (s : State) (src base : Nat) (off : BitVec 64)
    (hc : s.mem.canWrite (get s base + off) 8 = true) :
    p.evalInst (store src base off) s =
      (s.setMem (s.mem.write64 (get s base + off) (if src = 31 then 0 else get s src))).advancePC := by
  change s.mem.canWrite (s.readReg64 (.gpr (BitVec.ofNat 5 base)) + off) 8 = true at hc
  by_cases hz : src = 31 <;> simp [hz,Program.evalInst, store, execInstWithSvc, execStr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.writeSized, argReg, hc] <;> rfl




theorem outWrite (ha : admitted e m a) (h : Ready e i s)
    (fit : Fits p 8) (out : ∀ q, Within p 8 q → Writable a q) :
    s.mem.canWrite (addr p) 8 = true :=
  canWrite8_of_canWrite1 _ _ (fun _ hj => h.stable.write
    (ha.2.writePerm _ (out _ (ForkDataRoot.byteIn fit hj))).2)


theorem publish (ha : admitted e m a) (h : Ready e i s) (hi : i < 105)
    (fit : Fits p 8) (out : ∀ q, Within p 8 q → Writable a q)
    (src dest off : Nat) (op : inst a i = store src dest (addr off))
    (eq : get s dest + addr off = addr p) {v : Nat} (valid : v < 2^64)
    (val : (if src = 31 then 0 else get s src) = addr v) :
    ∃ t, Ready e (i+1) t ∧ Segment e s t [ev e i (wr p 8)] ∧
      Wrote s.mem.read8 t.mem.read8 p 8 v ∧ ∀ j, get t j = get s j := by
  let b := s.mem.write64 (addr p) (addr v)
  have stable : Stable e b := stableWrite h.stable fit (fun q hq => ha.2.dataApart q (out q hq)) _
  have cpu := storeStep e.prog s src dest (addr off) (eq.symm ▸ outWrite ha h fit out)
  rw [eq,val] at cpu
  have obs : mkEvent (store src dest (addr off)) s = ev e i (wr p 8) :=
    Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun p => [DataAccess.mk true p 8]) eq,rfl⟩
  have same := read8_write64_outside s.mem p fit (addr v)
  exact ⟨(s.setMem b).advancePC,⟨forward (s := s.setMem b) h.pc,h.running,h.sp,⟨h.vectors.1,h.vectors.2⟩,h.saved,stable⟩,
    one ha h hi op rfl rfl cpu _ obs,⟨(readLE_write64 s.mem _ (addr v) fit).trans
      (Nat.mod_eq_of_lt valid),same⟩,fun _ => rfl⟩

variable {j : Nat}

def Jumped (e : Env) (s : State) (i j : Nat) :=
  ∃ t, Ready e j t ∧ Segment e s t [ev e i] ∧ t.mem = s.mem ∧ ∀ d, get t d = get s d

theorem branch (ha : admitted e m a) (h : Ready e i s) (hi : i < 105)
    (cc : CondCode) (o : BitVec 64) (dest : atPC e i + o = atPC e j)
    (code : inst a i = .bCond cc o) (flag : Prop) [Decidable flag]
    (test : ConditionHolds cc s.pstate = true ↔ flag) :
    Jumped e s i (if flag then j else i+1) := by
  let t := s.setPC (atPC e (if flag then j else i+1))
  have cpu : e.prog.evalInst (.bCond cc o) s = t := by
    change (if ConditionHolds cc s.pstate then s.setPC (s.pc+o) else s.advancePC) = _
    unfold t
    by_cases yes : flag
    · rw [ite_eq_left (test.mpr yes),ite_eq_left yes,h.pc,dest]
    · rw [ite_eq_right (mt test.mp yes),ite_eq_right yes]
      exact congrArg s.setPC (forward h.pc)
  refine ⟨t,⟨rfl,h.running,h.sp,⟨h.vectors.1,h.vectors.2⟩,h.saved,h.stable⟩,
    one ha h hi code rfl rfl cpu [] ?_,rfl,fun _ => rfl⟩
  exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩

end Lantern.Proofs.ARM64.StoreCopy
