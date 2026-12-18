import LanternProofs.RISCV64.StateCacheInit.Start
noncomputable section
namespace Lantern.Proofs.RISCV64.StateCacheInit

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.StateCacheInit
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)

open lantern_zero_deltas (csave crestore cimm cmove caddi wideAdd ret auipcInst jalrInst)
variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n : Nat}
  {m b : Lantern.Reference.Memory} {a : Args}
theorem readWord {mem : Lantern.Reference.Memory} {n v : Nat} (hf : Fits n 8)
    (eq : u64At mem n = v) : read64Mem mem (addr n) = addr v := by
  apply BitVec.eq_of_toNat_eq
  rw [read64Mem_eq_u64At _ _ hf,← eq,Lantern.Reference.SrLayout.addrNat (SeenSize.u64At_lt _ _)]

theorem loadWord (h : Live e a i u s) (even : i%2 = 0) (lim : i+4 ≤ 90)
    (base : Reg) (off : BitVec 12) (wide : isRVC (half (reloc e.base a) i) = false)
    (dec : Dec32 (reloc e.base a) u i (SrLayout.readAt 5 base off)) (loc : s.reg base + off.signExtend 64 = addr p)
    (win : RAMWindow (addr p) 8) (align : (addr p).toNat % 8 = 0)
    (can : canReadSpan e.canRead (addr p) 8 = true) (x : Addr)
    (word : read64Mem s.mem (addr p) = x) :
    ∃ v t, Live e a (i+4) v t ∧ Segment e u s v t [rd e i p] ∧
      t.reg 5 = x ∧ (∀ k, k ≠ 5 → t.reg k = s.reg k) ∧ t.mem = s.mem := by
  have rt : Retired e.canRead u s 4 (SrLayout.readAt 5 base off) :=
    lantern_validator_room.retire_load_8 u s h.ready.agree h.ready.board 4 base 5 off
      (loc.symm ▸ win) (loc.symm ▸ align) (loc.symm ▸ can)
  let t := cpuPut (cpuAdvance s 4) 5 x
  have eq : cpuStep s (SrLayout.readAt 5 base off) = t := by
    change cpuPut _ 5 (read64Mem s.mem (s.reg base + off.signExtend 64)) = _
    rw [loc,word]
  have pc : t.pc = e.base + addr (i+4) := by unfold t;rw [cpuPut_pc];exact advanceAt h.ready.pc 4
  have mem : t.mem = s.mem := cpuPut_mem ..
  obtain ⟨v,hv,w⟩ := execute h.ready even lim _ wide dec rt rfl rfl eq pc
    (mem.symm ▸ h.ready.code) (ev := rd e i p)
    (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,congrArg (fun q => [DataAccess.mk false q 8]) loc,rfl⟩)
  exact ⟨_,_,⟨hv,(putOther _ _ 5 2 _ (by decide)).trans h.sp,fun k hk ne =>
    (putOther s 4 5 _ x (distinct hk ne 5 (by decide))).trans (h.held k hk ne),mem.symm ▸ h.memory⟩,w,
    putSelf _ _ _ _ (by decide),fun k hk => putOther _ _ _ _ _ hk,mem⟩

theorem loadSlot (ha : admitted e m a) (h : Live e a i u s)
    (even : i%2 = 0) (lim : i+2 ≤ 90) (d : Reg) (off : BitVec 6)
    (ok : d = 1 ∨ d = 6 ∨ d = 10 ∨ d = 11)
    (wide : isRVC (half (reloc e.base a) i) = true) (dec : Dec16 (reloc e.base a) u i (crestore off d))
    (n : Nat) (bound : n+8 ≤ 48) (al : n%8 = 0)
    (pos : (off.append (0#3)).zeroExtend 64 = addr n)
    (x : Addr) (word : read64Mem s.mem (slot e n) = x) :
    ∃ v t, Live e a (i+2) v t ∧ Segment e u s v t [rd e i (bottom e+n)] ∧
      t.reg d = x ∧ (∀ k, k ≠ d → t.reg k = s.reg k) ∧ t.mem = s.mem := by
  obtain ⟨win,align,can⟩ := slotGeom ha bound al
  have loc : s.reg 2 + (off.append (0#3)).zeroExtend 64 = slot e n := by
    rw [h.sp,pos,slotAddress]
  have rt := lantern_zero_deltas.retireCRestore u s h.ready.agree h.ready.board off d
    (loc.symm ▸ win) (loc.symm ▸ align) (loc.symm ▸ can)
  let t := cpuPut (cpuAdvance s 2) d x
  have eq : cpuStep s (crestore off d) = t := by
    change cpuPut _ d (read64Mem s.mem (s.reg 2 + (off.append (0#3)).zeroExtend 64)) = _
    rw [loc,word]
  have pc : t.pc = e.base + addr (i+2) := by unfold t;rw [cpuPut_pc];exact advanceAt h.ready.pc 2
  have mem : t.mem = s.mem := cpuPut_mem ..
  obtain ⟨v,hv,w⟩ := execute16 h.ready even lim _ wide dec rt rfl rfl eq pc
    (mem.symm ▸ h.ready.code) (ev := rd e i (bottom e+n))
    (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,congrArg (fun q => [DataAccess.mk false q 8]) loc,rfl⟩)
  have free (k) (hk : k ∈ lp64dPreservedRegs) (ne : k ≠ 2) : BitVec.ofNat 5 k ≠ d := by
    apply distinct hk ne
    rcases ok with rfl|rfl|rfl|rfl <;> decide
  exact ⟨_,_,⟨hv,(putOther _ _ _ 2 _ (by rcases ok with rfl|rfl|rfl|rfl <;> decide)).trans h.sp,
    fun k hk ne => (putOther s 2 d _ x (free k hk ne)).trans (h.held k hk ne),mem.symm ▸ h.memory⟩,
    w,putSelf _ _ _ _ (by rcases ok with rfl|rfl|rfl|rfl <;> decide),
    fun k hk => putOther _ _ _ _ _ hk,mem⟩

theorem storeWord (ha : admitted e m a) (he : Entry m a) (ok : a.need ≤ a.room)
    (h : Live e a i u s) (even : i%2 = 0) (lim : i+4 ≤ 90) (d : Reg) (off : BitVec 12)
    (wide : isRVC (half (reloc e.base a) i) = false)
    (dec : Dec32 (reloc e.base a) u i (SrLayout.publish d 11 off))
    (loc : s.reg 11 + off.signExtend 64 = addr p)
    (lo : a.cache ≤ p) (hi : p+8 ≤ a.cache+24) (al : p%8 = 0)
    (n : Nat) (val : s.reg d = addr n) :
    ∃ v t, Live e a (i+4) v t ∧ Segment e u s v t [rwEvent e i true p] ∧
      t.reg = s.reg ∧ t.mem = store64Mem s.mem (addr p) (addr n) := by
  have := needBounds a
  have fit := he.roomFit
  unfold Fits at fit
  have f : Fits p 8 := by unfold Fits;omega
  have grant (q) (g : Within p 8 q) : Writable a q := by unfold Writable Within at *;omega
  have win := ramOfWord _ f (fun j hj => ha.1.readableRAM _ (ha.2.1.writePerm _
    (grant _ (addr_within_sub f (off:=0) (by decide) hj))).1)
  have rt : Retired e.canRead u s 4 (SrLayout.publish d 11 off) :=
    lantern_validator_room.retire_store_8 u s h.ready.agree h.ready.board 4 d 11 off
      (loc.symm ▸ win) (loc.symm ▸ addrAligned f al)
  let t := {cpuAdvance s 4 with mem := store64Mem s.mem (addr p) (addr n)}
  have eq : cpuStep s (SrLayout.publish d 11 off) = t := by
    change {cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 11 + off.signExtend 64) (s.reg d)} = _
    rw [loc,val]
  have memory : MemoryOK e a t.mem := h.memory.modify ha (fun _ w _ =>
    store64Mem_outside _ _ _ f _ (fun g => w (grant _ g)))
  obtain ⟨v,hv,w⟩ := execute h.ready even lim _ wide dec rt rfl rfl eq (advanceAt h.ready.pc 4)
    (clean ha memory.outside) (ev := rwEvent e i true p)
    (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,congrArg (fun q => [DataAccess.mk true q 8]) loc,rfl⟩)
  exact ⟨v,t,⟨hv,h.sp,h.held,memory⟩,w,rfl,rfl⟩

end Lantern.Proofs.RISCV64.StateCacheInit
