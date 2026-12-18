import LanternProofs.ARM64.StateCacheInit.Call
namespace Lantern.ARM64.StateCacheInit

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.StateCacheInit
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_node_eth1_check
  (value putValue putOther putPC putMemPC pcNext putMemValue putSameMem wordCanRead wordCanWrite
   read64_eq_of_read8_eq read64_write64 r movz setFp iRet saves restores put putMem moveZero retStep
   step_stp_sp_pre step_stp_sp_off step_ldp_sp_off step_ldp_sp_post step_add_imm_zero)
open Lantern.Proofs.ARM64.lantern_app_store_slot (event immOp regOp)

set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}

open Lantern.Proofs.ARM64.lantern_app_store_slot (cmpStep)
variable {i : Nat}

private theorem loadField (p : Program) (s : State) (dst base : Nat) (off : BitVec 64)
    (hc : s.mem.canRead (value s base + off) 8 = true) :
    p.evalInst (SrLayout.field dst base off) s =
      put s dst (s.mem.read64 (value s base + off)) := by
  change s.mem.canRead (s.readReg64 (.gpr (BitVec.ofNat 5 base)) + off) 8 = true at hc
  simp [Program.evalInst, execInstWithSvc, SrLayout.field, execLdr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.readSized, argReg,Lantern.Proofs.ARM64.lantern_app_store_slot.r, hc]
  <;> rfl

private theorem storeStep (p : Program) (s : State) (src base : Nat) (off : BitVec 64)
    (hc : s.mem.canWrite (value s base + off) 8 = true) :
    p.evalInst (SrLayout.store src base off) s =
      (s.setMem (s.mem.write64 (value s base + off) (if src = 31 then 0 else value s src))).advancePC := by
  change s.mem.canWrite (s.readReg64 (.gpr (BitVec.ofNat 5 base)) + off) 8 = true at hc
  by_cases hz : src = 31 <;> simp [hz,Program.evalInst, SrLayout.store, execInstWithSvc, execStr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.writeSized, argReg,Lantern.Proofs.ARM64.lantern_app_store_slot.r, hc] <;> rfl

theorem readReg (ha : admitted e m a) (h : At e a s i) (hi : i < 26) (ins : Instr)
    (code : (ops e a)[i]! = ins) (nr : isReturn ins = false) (nc : isCall ins = false)
    (q : BitVec 64) (quiet : event ins s = frameEvent e i [⟨false,q,8⟩]) (d : Nat) (hd : d < 18) (v : BitVec 64)
    (step : e.prog.evalInst ins s = put s d v) :
    ∃ t, At e a t (i+1) ∧ Prefix e s t [frameEvent e i [⟨false,q,8⟩]] ∧ t.mem = s.mem ∧ value t d = v ∧
      ∀ k, k < 32 → k ≠ d → value t k = value s k := by
  have same := fun k hk ne => putOther s d k v (by omega) hk ne
  exact ⟨put s d v,⟨pcNext h.pc,h.live,h.sp,h.fp,fun k lo up =>
    (same _ (by omega) (by omega)).trans (h.regs k lo up),h.memory⟩,
    stepAt ha.1 h.live h.memory.permissions.loaded h.pc hi code nr nc quiet step,
    rfl,putValue s d v (by omega),same⟩

theorem wordValue {mem : Arm64.Memory} {n v} (eq : u64At mem.read8 n = v) :
    mem.read64 (addr n) = addr v := by
  apply BitVec.eq_of_toNat_eq
  rw [read64_toNat_eq_u64At mem mem.read8 (fun _ => rfl),← eq,
    Lantern.Reference.SrLayout.addrNat (SeenSize.u64At_lt _ _)]

theorem readAt (ha : admitted e m a) (h : At e a s i) (hi : i < 26)
    (j b : Nat) (small : j < 18) (code : (ops e a)[i]! = SrLayout.field j b 0#64)
    {p : Nat} (fit : Fits p 8) (loc : value s b = addr p)
    (rd : ∀ q, Within p 8 q → Readable a q) {v : Nat} (val : u64At s.mem.read8 p = v) :
    ∃ t, At e a t (i+1) ∧ Prefix e s t [frameEvent e i [⟨false,addr p,8⟩]] ∧
      t.mem = s.mem ∧ value t j = addr v ∧ ∀ k, k < 32 → k ≠ j → value t k = value s k := by
  have perm : s.mem.canRead (value s b + 0#64) 8 = true := by
    rw [loc,BitVec.add_zero]
    apply canRead8_of_canRead1
    intro n hn
    apply canReadOne h.memory.permissions (ha.2.readPerm _ (rd _ ?_))
    rw [← BitVec.ofNat_add]
    exact Lantern.Reference.SrLayout.byteIn fit hn
  refine readReg ha h hi _ code rfl rfl _ ?_ j small _ ?_
  · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun p => [DataAccess.mk false p 8])
      (show value s b + 0#64 = addr p by rw [loc,BitVec.add_zero]),rfl⟩
  · rw [loadField _ _ _ _ _ perm,loc,BitVec.add_zero,wordValue val]

theorem storeAt (ha : admitted e m a) (he : Entry m a) (ok : a.need ≤ a.room)
    (h : At e a s i) (hi : i < 26) (src d : Nat) (bound : d+8 ≤ 24)
    (code : (ops e a)[i]! = SrLayout.store src 1 (addr d)) (loc : value s 1 = addr a.cache)
    (v : Nat) (val : (if src = 31 then (0 : BitVec 64) else value s src) = addr v) :
    ∃ t, At e a t (i+1) ∧ Prefix e s t [frameEvent e i [⟨true,addr (a.cache+d),8⟩]] ∧
      t.mem = s.mem.write64 (addr (a.cache+d)) (addr v) ∧ (∀ k, value t k = value s k) := by
  have fit := he.roomFit
  have := needBounds a
  unfold Fits at fit
  have f : Fits (a.cache+d) 8 := by unfold Fits;omega
  have grant (q) (g : Within (a.cache+d) 8 q) : Writable a q := by unfold Writable Within at *;omega
  have ptr : value s 1 + addr d = addr (a.cache+d) := by rw [loc,← BitVec.ofNat_add]
  have perm : s.mem.canWrite (value s 1 + addr d) 8 = true := by
    rw [ptr]
    apply canWrite8_of_canWrite1
    intro n hn
    apply canWriteOne h.memory.permissions (ha.2.writePerm _ (grant _ ?_)).2
    rw [← BitVec.ofNat_add]
    exact Lantern.Reference.SrLayout.byteIn f hn
  let post := s.mem.write64 (addr (a.cache+d)) (addr v)
  have keep (q) (w : ¬Writable a q) : post.read8 q = s.mem.read8 q :=
    read8_write64_outside _ _ f _ _ (fun g => w (grant _ g))
  have rel : MemoryOK e a post := by
    refine ⟨h.memory.permissions.write ha f _ (fun q hi g => ha.2.dataApart q (grant q g) hi)
      (fun q hi g => (ha.1.apart q hi).2 (grant q g)),
      fun q w g => (keep q w).trans (h.memory.outside _ w g),?_⟩
    intro n j g
    refine (read64_eq_of_read8_eq post s.mem (slot e n) ?_).trans (h.memory.saved n j g)
    intro k hk
    exact keep _ (ha.2.stackApart _ (stackWordByte ha n k (savedBound g) hk)).2.2
  refine ⟨putMem s post,⟨pcNext h.pc,h.live,h.sp,h.fp,h.regs,rel⟩,
    stepAt ha.1 h.live h.memory.permissions.loaded h.pc hi code rfl rfl ?_ ?_,rfl,fun _ => rfl⟩
  · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun p => [DataAccess.mk true p 8]) ptr,rfl⟩
  · rw [storeStep _ _ _ _ _ perm,ptr,val];rfl

end Lantern.ARM64.StateCacheInit
