import LanternProofs.ARM64.ForkDataRoot.Program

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

private theorem loadField (p : Program) (s : State) (dst base : Nat) (off : BitVec 64)
    (hc : s.mem.canRead (get s base + off) 8 = true) :
    p.evalInst (field dst base off) s =
      (put s dst (s.mem.read64 (get s base + off))).advancePC := by
  change s.mem.canRead (s.readReg64 (.gpr (BitVec.ofNat 5 base)) + off) 8 = true at hc
  simp [Program.evalInst, execInstWithSvc, field, execLdr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.readSized, argReg, hc]
  rfl

private theorem storeStep (p : Program) (s : State) (src base : Nat) (off : BitVec 64)
    (hc : s.mem.canWrite (get s base + off) 8 = true) :
    p.evalInst (store src base off) s =
      (s.setMem (s.mem.write64 (get s base + off) (if src = 31 then 0 else get s src))).advancePC := by
  change s.mem.canWrite (s.readReg64 (.gpr (BitVec.ofNat 5 base)) + off) 8 = true at hc
  by_cases hz : src = 31 <;> simp [hz,Program.evalInst, store, execInstWithSvc, execStr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.writeSized, argReg, hc] <;> rfl

theorem addImm (p : Program) (s : State) (d x : Nat) (v : BitVec 12) :
    p.evalInst (immOp .ADD d x v) s = (put s d (get s x + v.zeroExtend 64)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,evalAddSub,State.readReg,State.writeReg,addWithCarry64_false_res]


theorem byteIn {j : Nat} (fit : Fits p n) (hj : j < n) : Within p n (addr p + addr j) := by
  unfold Fits at fit
  unfold Within
  rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

structure Stable (e : Env) (b : Arm64.Memory) : Prop where
  unchanged : ∀ q, image e q → b.read8 q = e.state.mem.read8 q
  perm : ∀ q, b.perm q = e.state.mem.perm q
  lazy : ∀ q, e.state.mem.isLazyFree q = false → b.isLazyFree q = false

theorem Stable.read {b : Arm64.Memory} (h : Stable e b) {q : Reference.Address}
    (hr : e.state.mem.canRead q 1 = true) : b.canRead q 1 = true := by
  simp only [Arm64.Memory.canRead,Arm64.Memory.allPerm,Arm64.Memory.allNoLazyFree,
    Bool.and_true,Bool.and_eq_true,h.perm] at hr ⊢
  exact ⟨hr.1,by simp [h.lazy q (by simpa using hr.2)]⟩

theorem Stable.write {b : Arm64.Memory} (h : Stable e b) {q : Reference.Address}
    (hw : e.state.mem.canWrite q 1 = true) : b.canWrite q 1 = true := by
  simpa only [Arm64.Memory.canWrite,Arm64.Memory.allPerm,h.perm] using hw

theorem Stable.keep {b : Arm64.Memory} (h : Stable e b) {prog : Program}
    (hc : prog.CodeLoaded e.state.mem)
    (lo : e.base.toNat ≤ prog.base.toNat)
    (hi : prog.base.toNat + prog.code.length ≤ e.base.toNat + e.textBytes) :
    prog.CodeLoaded b := by
  rw [Program.CodeLoaded] at hc ⊢
  obtain ⟨hal,fit,bytes⟩ := hc
  refine ⟨hal,fit, fun j hj => ?_⟩
  have loc : image e (prog.base + addr j) := by
    unfold image Within
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : j < 2^64),
      Nat.mod_eq_of_lt (by omega)]
    omega
  obtain ⟨x,y,z⟩ := bytes j hj
  exact ⟨(h.unchanged _ loc).trans x, (h.perm _).trans y, h.lazy _ z⟩

structure Ready (e : Env) (i : Nat) (s : State) : Prop where
  pc : s.pc = atPC e i
  running : s.status = .Running
  sp : s.sp = e.state.sp
  fp : platform s = platform e.state
  saved : ∀ j, 3 ≤ j → j ≤ 30 → j ≠ 9 → get s j = get e.state j
  stable : Stable e s.mem

theorem Ready.loaded (ha : admitted e m a) (h : Ready e i s) :
    (program e).CodeLoaded s.mem := by
  have r := ha.1.space
  unfold shaOffset at r
  have fit := ha.2.placed
  have len : (program e).code.length = 96 := by rw [program, ofWords_code_length];rfl
  have base : (program e).base.toNat = e.base.toNat + 80 := by
    change (e.base + 80#64).toNat = _
    rw [BitVec.toNat_add,show (80#64).toNat = 80 by rfl,Nat.mod_eq_of_lt (by omega)]
  apply h.stable.keep ha.1.loaded <;> omega

abbrev Tick := Nat × List DataAccess
def observe (e : Env) (x : Tick) : Event := ⟨atPC e x.1,e.state.sp,x.2,none⟩
abbrev rd (p n : Nat) : List DataAccess := [⟨false,addr p,n⟩]
abbrev wr (p : Nat) : List DataAccess := [⟨true,addr p,8⟩]
def Segment (e : Env) (s t : State) (l : List Tick) :=
  ∀ ⦃f log⦄, DWalk e.prog e.mkEvent 0 t f log →
    DWalk e.prog e.mkEvent 0 s f (l.map (observe e) ++ log)

theorem Segment.join {u : State} {xs ys : List Tick}
    (x : Segment e s t xs) (y : Segment e t u ys) : Segment e s u (xs++ys) := by
  intro f l w
  rw [List.map_append,List.append_assoc]
  exact x (y w)

theorem one (ha : admitted e m a) (h : Ready e i s) (hi : i < 24)
    {op : Instr} (code : ops[i]! = op) (nr : isReturn op = false) (nc : isCall op = false)
    (cpu : e.prog.evalInst op s = t) (kind : List DataAccess)
    (obs : mkEvent op s = ⟨atPC e i,e.state.sp,kind,none⟩) :
    Segment e s t [(i,kind)] := by
  intro f l w
  have fetch := (fetch ha.1 (h.loaded ha) ⟨i,hi⟩ h.pc).trans (congrArg some code)
  have walk := dwalk_flat_step (mkEv := e.mkEvent) h.running fetch nr nc (cpu.symm ▸ w)
  rw [ha.1.mkEvent] at walk ⊢
  rw [obs] at walk
  exact walk

theorem register (ha : admitted e m a) (h : Ready e i s) (hi : i < 24)
    {op : Instr} (code : ops[i]! = op) (nr : isReturn op = false) (nc : isCall op = false)
    (j : Nat) (small : j < 3 ∨ j = 9) (v : BitVec 64)
    (cpu : e.prog.evalInst op s = (put s j v).advancePC)
    (kind : List DataAccess) (obs : mkEvent op s = ⟨atPC e i,e.state.sp,kind,none⟩) :
    ∃ t, Ready e (i+1) t ∧ Segment e s t [(i,kind)] ∧ get t j = v ∧
      (∀ b, b < 31 → b ≠ j → get t b = get s b) ∧ t.mem = s.mem := by
  have same (b : Nat) (hb : b < 31) (hne : b ≠ j) :
      get (put s j v).advancePC b = get s b := by
    have ne : BitVec.ofNat 5 b ≠ BitVec.ofNat 5 j := by
      intro heq
      have := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat] at this
      omega
    rw [getNext,getPutOther _ _ _ _ ne]
  refine ⟨_,⟨forward (s := put s j v) h.pc,h.running,h.sp,h.fp,?_,h.stable⟩,one ha h hi code nr nc cpu kind obs,?_,same,rfl⟩
  · intro r l u ne
    exact (same r (by omega) (by omega)).trans (h.saved r l u ne)
  · rw [getNext,getPutSame _ _ _ (by intro hh;have := congrArg BitVec.toNat hh;simp only [BitVec.toNat_ofNat] at this;omega)]


theorem readAt (ha : admitted e m a) (he : Entry m a) (h : Ready e i s) (hi : i < 24)
    (b off : Nat) (code : ops[i]! = field 9 b (addr off))
    (g : Inside a p 8) (loc : get s b + addr off = addr p) (v : Nat) (val : u64At s.mem.read8 p = v) :
    ∃ t, Ready e (i+1) t ∧ Segment e s t [(i,rd p 8)] ∧ get t 9 = addr v ∧
      (∀ k, k < 31 → k ≠ 9 → get t k = get s k) ∧ t.mem = s.mem := by
  have perm : s.mem.canRead (get s b + addr off) 8 = true := by
    rw [loc]
    exact canRead8_of_canRead1 _ _ (fun _ hj =>
      h.stable.read (ha.2.readPerm _ (g.rd he _ (byteIn (g.fits he) hj))))
  have data : s.mem.read64 (addr p) = addr v := by
    apply BitVec.eq_of_toNat_eq
    rw [read64_toNat_eq_u64At s.mem s.mem.read8 (fun _ => rfl),← val,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (ComputeForkVersion.u64At_lt _ _)]
  refine register ha h hi code rfl rfl 9 (Or.inr rfl) _ ?_ _ ?_
  · rw [loadField _ _ _ _ _ perm,loc,data]
  · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun p => [DataAccess.mk false p 8]) loc,rfl⟩

private theorem loadShort (p : Program) (s : State) (hc : s.mem.canRead (get s 0) 4 = true) :
    p.evalInst shortField s =
      (put s 9 ((s.mem.read32 (get s 0)).zeroExtend 64)).advancePC := by
  change s.mem.canRead (s.readReg64 (.gpr 0#5)) 4 = true at hc
  simp [Program.evalInst,shortField,execInstWithSvc,execLdr,checkAddrSPAligned,checkRegSPAligned,
    evalAddrMode,AddrMode.baseReg,MemWidth.bytes,Memory.readSized,argReg,hc,State.writeReg]
  rfl

theorem readShort (ha : admitted e m a) (he : Entry m a) (h : Ready e 3 s)
    (loc : get s 0 = addr a.version) (mem : s.mem.read8 = m) :
    ∃ t, Ready e 4 t ∧ Segment e s t [(3,rd a.version 4)] ∧ get t 9 = addr (u32At m a.version) ∧
      (∀ k, k < 31 → k ≠ 9 → get t k = get s k) ∧ t.mem = s.mem := by
  have perm : s.mem.canRead (get s 0) 4 = true := by
    rw [loc]
    exact SeenFindKey.canRead4_of_canRead1 _ _ (fun _ hj =>
      h.stable.read (ha.2.readPerm _ (Or.inl (byteIn he.versionFit hj))))
  apply register ha h (by decide) (op := shortField) rfl rfl rfl 9 (Or.inr rfl)
  · have eq : ((s.mem.read32 (addr a.version)).zeroExtend 64) = addr (u32At m a.version) := by
      rw [← SeenFindKey.read32_toNat_eq_u32At s.mem m (congrFun mem)]
      apply BitVec.eq_of_toNat_eq
      simp [addr]
    rw [loadShort _ _ perm,loc,eq]
  · have loc' : get s 0 + 0#64 = addr a.version := by rw [loc,BitVec.add_zero]
    exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun p => [DataAccess.mk false p 4]) loc',rfl⟩
theorem writeAt (ha : admitted e m a) (h : Ready e i s) (hi : i < 24)
    (src base off : Nat) (code : ops[i]! = store src base (addr off))
    (he : Entry m a) (space : required ≤ a.capacity) (g : Mutable a p 8) (loc : get s base + addr off = addr p)
    (v : Nat) (hv : v < 2^64) (val : (if src = 31 then (0 : BitVec 64) else get s src) = addr v) :
    ∃ t, Ready e (i+1) t ∧ Segment e s t [(i,wr p)] ∧
      (∀ k, get t k = get s k) ∧ Wrote s.mem.read8 t.mem.read8 p 8 v := by
  let post := s.mem.write64 (addr p) (addr v)
  let t := (s.setMem post).advancePC
  have perm : s.mem.canWrite (get s base + addr off) 8 = true := by
    rw [loc]
    exact canWrite8_of_canWrite1 _ _ (fun _ hj => h.stable.write (ha.2.writePerm _ (g.wr space _ (byteIn (g.fits he space) hj))).2)
  have cpu : e.prog.evalInst (store src base (addr off)) s = t := by
    rw [storeStep _ _ _ _ _ perm,loc,val]
  have same := read8_write64_outside s.mem p (g.fits he space) (addr v)
  refine ⟨t,⟨forward (s := s.setMem post) h.pc,h.running,h.sp,h.fp,h.saved,?_,?_,?_⟩,
    one ha h hi code rfl rfl cpu _ (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,
      congrArg (fun q => [DataAccess.mk true q 8]) loc,rfl⟩),
    fun _ => rfl,⟨(readLE_write64 s.mem _ (addr v) (g.fits he space)).trans (Nat.mod_eq_of_lt hv), same⟩⟩
  · intro q im
    exact (same q (fun hq => ha.2.dataApart q (g.wr space q hq) im)).trans (h.stable.unchanged q im)
  · exact fun q => (perm_write64 s.mem (addr p) q (addr v)).trans (h.stable.perm q)
  · exact fun q g => isLazyFree_write64_false s.mem (addr p) q (addr v) (h.stable.lazy q g)

end Lantern.ARM64.ForkDataRoot
