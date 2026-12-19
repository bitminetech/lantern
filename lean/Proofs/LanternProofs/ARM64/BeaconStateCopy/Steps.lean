import LanternProofs.ARM64.BeaconStateCopy.Program

namespace Lantern.ARM64.BeaconStateCopy

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.BeaconStateCopy
open Lantern.Reference.StateCopySize (Cursor Scan Part tableBytes cap addrPlus addrMinus addrMul addrNat leftShift rightShift notZero)
open Lantern.Reference.StateCopySize (byteIn)
open Lantern.Proofs.BeaconStateCopy
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p h pos n x y : Nat} {z : Part} {rs : List Part}

private theorem loadField (p : Program) (s : State) (dst base : Nat) (off : BitVec 64)
    (hc : s.mem.canRead (get s base + off) 8 = true) :
    p.evalInst (field dst base off) s =
      (put s dst (s.mem.read64 (get s base + off))).advancePC := by
  change s.mem.canRead (s.readReg64 (.gpr (BitVec.ofNat 5 base)) + off) 8 = true at hc
  simp [Program.evalInst, execInstWithSvc, field, execLdr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.readSized, argReg, hc]
  <;> rfl

private theorem storeStep (p : Program) (s : State) (src base : Nat) (off : BitVec 64)
    (hc : s.mem.canWrite (get s base + off) 8 = true) :
    p.evalInst (store src base off) s =
      (s.setMem (s.mem.write64 (get s base + off) (if src = 31 then 0 else get s src))).advancePC := by
  change s.mem.canWrite (s.readReg64 (.gpr (BitVec.ofNat 5 base)) + off) 8 = true at hc
  by_cases hz : src = 31 <;> simp [hz,Program.evalInst, store, execInstWithSvc, execStr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.writeSized, argReg, hc] <;> rfl

private theorem codeAfterStore {e : Env} (h : Image e a) {mem : Arm64.Memory} {out : Nat}
    (hf : Fits out 8) (v : BitVec 64) (apart : ∀ p, Within out 8 p → ¬image e p)
    (hc : e.prog.CodeLoaded mem) : e.prog.CodeLoaded (mem.write64 (addr out) v) := by
  rw [Program.CodeLoaded] at hc ⊢
  obtain ⟨hal, hfit, hcells⟩ := hc
  refine ⟨hal, hfit, fun i hi => ?_⟩
  obtain ⟨hread, hp, hl⟩ := hcells i hi
  have hsize : e.prog.code.length = 404 := by
    rw [h.prog, program, ofWords_code_length]
    rfl
  have hbase : e.prog.base = e.base := by rw [h.prog, program]; rfl
  have hout : ¬Within out 8 (e.prog.base + addr i) := fun hw => by
    apply apart _ hw
    rw [hbase, hsize] at hfit
    have hi' : i < 404 := hsize ▸ hi
    unfold image Within
    rw [h.size, hbase, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨?_, ?_, ?_⟩
  · rwa [read8_write64_outside _ out hf v _ hout]
  · rwa [perm_write64]
  · exact isLazyFree_write64_false _ _ _ _ hl

private theorem apartReg {k j : Nat} (lo : 18 ≤ k) (hi : k ≤ 30) (small : j < 18) :
    BitVec.ofNat 5 k ≠ BitVec.ofNat 5 j := by
  intro heq
  have h := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_ofNat] at h
  omega

def access : Touch → List DataAccess
  | .none => []
  | .read p => [⟨false,addr p,8⟩]
  | .write p => [⟨true,addr p,8⟩]
  | .byte wr p => [⟨wr,addr p,1⟩]
  | .pair wr p => [⟨wr,addr p,16⟩,⟨wr,addr (p+16),16⟩]
  | .repeatMove src dst n => [⟨false,addr src,n⟩,⟨true,addr dst,n⟩]

def observe (e : Env) (x : Tick) : Event := ⟨e.base+addr x.1,e.state.sp,access x.2,none⟩

def Prefix (e : Env) (s t : State) (l : List Tick) :=
  ∀ ⦃f log⦄, DWalk e.prog e.mkEvent 0 t f log →
    DWalk e.prog e.mkEvent 0 s f (l.map (observe e) ++ log)

theorem Prefix.join {u : State} {xs ys : List Tick}
    (x : Prefix e s t xs) (y : Prefix e t u ys) : Prefix e s u (xs++ys) := by
  intro f l w
  rw [List.map_append,List.append_assoc]
  exact x (y w)

private theorem cells_write8_ne (m : Arm64.Memory) (a p : BitVec 64) (v : BitVec 8) (h : p ≠ a) :
    (m.write8 a v).cells p = m.cells p := by
  simp [Arm64.Memory.write8, h]

private theorem cells_write64_outside (m : Arm64.Memory) (a p : BitVec 64) (v : BitVec 64)
    (h : ∀ j < 8, p ≠ a + BitVec.ofNat 64 j) :
    (m.write64 a v).cells p = m.cells p := by
  simp only [Arm64.Memory.write64]
  rw [cells_write8_ne _ _ _ _ (h 7 (by omega)), cells_write8_ne _ _ _ _ (h 6 (by omega)),
    cells_write8_ne _ _ _ _ (h 5 (by omega)), cells_write8_ne _ _ _ _ (h 4 (by omega)),
    cells_write8_ne _ _ _ _ (h 3 (by omega)), cells_write8_ne _ _ _ _ (h 2 (by omega)),
    cells_write8_ne _ _ _ _ (h 1 (by omega)), cells_write8_ne _ _ _ _ (by simpa using h 0 (by omega))]

structure Ready (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (i : Nat) (s : State) : Prop where
  pc : s.pc = pcAt e i
  running : s.status = .Running
  sp : s.sp = e.state.sp
  vectors : VectorFrame s e.state
  saved : ∀ j, 18 ≤ j → j ≤ 30 → get s j = get e.state j
  loaded : e.prog.CodeLoaded s.mem
  read : ∀ p, Readable a p → s.mem.canRead p 1 = true
  write : ∀ p, Writable a p → s.mem.canWrite p 1 = true
  outside : ∀ q, ¬Writable a q → s.mem.read8 q = m q
  perms : ∀ q, s.mem.perm q = e.state.mem.perm q
  lazy : ∀ q, e.state.mem.isLazyFree q = false → s.mem.isLazyFree q = false
  cells : ∀ q, ¬Writable a q → s.mem.cells q = e.state.mem.cells q

theorem one (ha : admitted e m a) (h : Ready e m a i s) (hi : i < 101)
    {op : Instr} (code : (ops e a)[i]! = op) (nr : isReturn op = false) (nc : isCall op = false)
    (cpu : e.prog.evalInst op s = t) (kind : Touch)
    (obs : event op s = ⟨pcAt e i,e.state.sp,access kind,none⟩) :
    Prefix e s t [(4*i,kind)] := by
  intro f l w
  have fetch := (fetch ha.1 h.loaded ⟨i,hi⟩ h.pc).trans (congrArg some code)
  have walk := dwalk_flat_step (mkEv := e.mkEvent) h.running fetch nr nc (cpu.symm ▸ w)
  rw [ha.1.mkEvent] at walk ⊢
  rw [obs] at walk
  exact walk

theorem register (ha : admitted e m a) (h : Ready e m a i s) (hi : i < 101)
    {op : Instr} (code : (ops e a)[i]! = op) (nr : isReturn op = false) (nc : isCall op = false)
    (j : Nat) (small : j < 18) (v : BitVec 64)
    (cpu : e.prog.evalInst op s = (put s j v).advancePC)
    (kind : Touch) (obs : event op s = ⟨pcAt e i,e.state.sp,access kind,none⟩) :
    ∃ t, Ready e m a (i+1) t ∧ Prefix e s t [(4*i,kind)] ∧ get t j = v ∧
      (∀ b, b < 31 → b ≠ j → get t b = get s b) ∧ t.mem = s.mem := by
  have same (b : Nat) (hb : b < 31) (hne : b ≠ j) :
      get (put s j v).advancePC b = get s b := by
    have ne : BitVec.ofNat 5 b ≠ BitVec.ofNat 5 j := by
      intro heq
      have := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat] at this
      omega
    rw [getNext,getPutOther _ _ _ _ ne]
  refine ⟨_,⟨advancePcAt (s := put s j v) h.pc,h.running,h.sp,⟨h.vectors.1,h.vectors.2⟩,?_,h.loaded,
    h.read,h.write,h.outside,h.perms,h.lazy,h.cells⟩,one ha h hi code nr nc cpu kind obs,?_,same,rfl⟩
  · intro r l u
    exact (same r (by omega) (by omega)).trans (h.saved r l u)
  · rw [getNext,getPutSame _ _ _ (by intro hh;have := congrArg BitVec.toNat hh;simp only [BitVec.toNat_ofNat] at this;omega)]

theorem readAt (ha : admitted e m a) (he : Entry m a) (h : Ready e m a i s) (hi : i < 101)
    (j b off : Nat) (small : j < 18) (code : (ops e a)[i]! = field j b (addr off))
    (g : StateCopySize.Grant a.plan false p) (loc : get s b + addr off = addr p) (v : Nat) (val : u64At m p = v) :
    ∃ t, Ready e m a (i+1) t ∧ Prefix e s t [(4*i,.read p)] ∧ get t j = addr v ∧
      (∀ k, k < 31 → k ≠ j → get t k = get s k) ∧ t.mem = s.mem := by
  have perm : s.mem.canRead (get s b + addr off) 8 = true := by
    rw [loc]
    exact canRead8_of_canRead1 _ _ (fun _ hj => h.read _ (.inl (g.byte hj)))
  have same : u64At s.mem.read8 p = u64At m p := SaturatingSub.u64At_of_sameBytes
    (fun j hj => h.outside _ (separate he (.inl (g.inside _ (byteIn g.fits hj)))))
  have data : s.mem.read64 (addr p) = addr v := by
    apply BitVec.eq_of_toNat_eq
    rw [read64_toNat_eq_u64At s.mem s.mem.read8 (fun _ => rfl),same,
      ← val,addrNat (SaturatingSub.u64At_lt _ _)]
  refine register ha h hi code rfl rfl j small _ ?_ _ ?_
  · rw [loadField _ _ _ _ _ perm,loc,data]
  · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun p => [DataAccess.mk false p 8]) loc,rfl⟩

theorem readAtSpan (ha : admitted e m a) (he : Entry m a) (h : Ready e m a i s) (hi : i < 101)
    (j b off : Nat) (small : j < 18) (code : (ops e a)[i]! = field j b (addr off))
    (g : Grant a false p 8) (loc : get s b + addr off = addr p) (v : Nat) (val : u64At m p = v) :
    ∃ t, Ready e m a (i+1) t ∧ Prefix e s t [(4*i,.read p)] ∧ get t j = addr v ∧
      (∀ k, k < 31 → k ≠ j → get t k = get s k) ∧ t.mem = s.mem := by
  have perm : s.mem.canRead (get s b + addr off) 8 = true := by
    rw [loc]
    exact canRead8_of_canRead1 _ _ (fun _ hj => h.read _ (g.inside _ (by rw [← BitVec.ofNat_add];exact byteIn g.fits hj)))
  have same : u64At s.mem.read8 p = u64At m p := SaturatingSub.u64At_of_sameBytes
    (fun j hj => h.outside _ (separate he (g.inside _ (byteIn g.fits hj))))
  have data : s.mem.read64 (addr p) = addr v := by
    apply BitVec.eq_of_toNat_eq
    rw [read64_toNat_eq_u64At s.mem s.mem.read8 (fun _ => rfl),same,
      ← val,addrNat (SaturatingSub.u64At_lt _ _)]
  refine register ha h hi code rfl rfl j small _ ?_ _ ?_
  · rw [loadField _ _ _ _ _ perm,loc,data]
  · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun p => [DataAccess.mk false p 8]) loc,rfl⟩


theorem writeAt (ha : admitted e m a) (h : Ready e m a i s) (hi : i < 101)
    (src base off : Nat) (code : (ops e a)[i]! = store src base (addr off))
    (g : Grant a true p 8) (loc : get s base + addr off = addr p)
    (v : Nat) (hv : v < 2^64) (val : (if src = 31 then (0 : BitVec 64) else get s src) = addr v) :
    ∃ t, Ready e m a (i+1) t ∧ Prefix e s t [(4*i,.write p)] ∧
      (∀ k, get t k = get s k) ∧ ForkDataRoot.Wrote s.mem.read8 t.mem.read8 p 8 v := by
  let post := s.mem.write64 (addr p) (addr v)
  let t := (s.setMem post).advancePC
  have perm : s.mem.canWrite (get s base + addr off) 8 = true := by
    rw [loc]
    exact canWrite8_of_canWrite1 _ _ (fun _ hj => h.write _ (g.inside _ (by rw [← BitVec.ofNat_add];exact byteIn g.fits hj)))
  have cpu : e.prog.evalInst (store src base (addr off)) s = t := by
    rw [storeStep _ _ _ _ _ perm,loc,val]
  have same := read8_write64_outside s.mem p g.fits (addr v)
  refine ⟨t,⟨advancePcAt (s := s.setMem post) h.pc,h.running,h.sp,⟨h.vectors.1,h.vectors.2⟩,h.saved,
    codeAfterStore ha.1 g.fits _ (fun q hq => ha.2.dataApart q (g.inside q hq)) h.loaded,?_,?_,?_,?_,?_,?_⟩,
    one ha h hi code rfl rfl cpu _ (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,
      congrArg (fun q => [DataAccess.mk true q 8]) loc,rfl⟩),
    fun _ => rfl,⟨(readLE_write64 s.mem _ (addr v) g.fits).trans (Nat.mod_eq_of_lt hv),same⟩⟩
  · intro q hp
    have hr := h.read q hp
    change post.canRead q 1 = true
    simp only [post,Arm64.Memory.canRead,Arm64.Memory.allPerm,Arm64.Memory.allNoLazyFree,
      Bool.and_true,Bool.and_eq_true,perm_write64] at hr ⊢
    refine ⟨hr.1,?_⟩
    have hl : s.mem.isLazyFree q = false := by simpa using hr.2
    simp [isLazyFree_write64_false s.mem (addr p) q (addr v) hl]
  · intro q hp
    change post.canWrite q 1 = true
    simpa only [post,Arm64.Memory.canWrite,Arm64.Memory.allPerm,perm_write64] using h.write q hp
  · intro q hw
    exact (same q (fun hq => hw (g.inside q hq))).trans (h.outside q hw)

  · exact fun q => (perm_write64 s.mem (addr p) q (addr v)).trans (h.perms q)
  · exact fun q g => isLazyFree_write64_false s.mem (addr p) q (addr v) (h.lazy q g)
  · intro q hw
    refine (cells_write64_outside _ (addr p) q (addr v) ?_).trans (h.cells q hw)
    intro j hj eq
    subst q
    exact hw (g.inside _ (by rw [← BitVec.ofNat_add];exact byteIn g.fits hj))

end Lantern.ARM64.BeaconStateCopy
