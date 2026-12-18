import LanternProofs.RISCV64.ProduceSlashed.Frame

noncomputable section
namespace Lantern.Proofs.RISCV64.ProduceSlashed

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProduceSlashed
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)

open lantern_store_size (accesses)

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {z : Record} {rs : List Record}

abbrev Free (d : Reg) := d ≠ 0 ∧ d ≠ 2 ∧ d ≠ 3 ∧ d ≠ 4 ∧ d ≠ 8 ∧ d ≠ 27

theorem Held.put (h : Held e s) (d : Reg) (x : Addr) (ok : Free d) :
    Held e (cpuPut (cpuAdvance s 4) d x) :=
  ⟨(putOther s 4 d 2 x (Ne.symm ok.2.1)).trans h.sp,
   (putOther s 4 d 3 x (Ne.symm ok.2.2.1)).trans h.gp,
   (putOther s 4 d 4 x (Ne.symm ok.2.2.2.1)).trans h.tp,
   (putOther s 4 d 8 x (Ne.symm ok.2.2.2.2.1)).trans h.fp,
   (putOther s 4 d 27 x (Ne.symm ok.2.2.2.2.2)).trans h.last⟩

theorem writeReg (h : Live e a i u s) (even : i%2 = 0) (lim : i+4 ≤ 228)
    (ins : instruction) (wide : isRVC (half i) = false) (dec : Dec32 u i ins)
    (rt : Retired e.canRead u s 4 ins) (nr : instRet ins = false) (nc : instCall ins = false)
    (d : Reg) (ok : Free d) (x : Addr) (eq : cpuStep s ins = cpuPut (cpuAdvance s 4) d x)
    (nd : accesses s ins = []) :
    ∃ v t, Live e a (i+4) v t ∧ Segment e u s v t [quiet e i] ∧
      t.reg d = x ∧ (∀ k, k ≠ d → t.reg k = s.reg k) ∧ t.mem = s.mem := by
  obtain ⟨v,hv,seg⟩ := putStep h.ready even lim ins wide dec rt nr nc d x eq nd
  rw [h.held.sp] at seg
  exact ⟨_,_,⟨hv,h.held.put d x ok,by rw [cpuPut_mem];exact h.memory⟩,seg,
    putSelf _ _ _ _ ok.1,fun k hk => putOther _ _ _ _ _ hk,cpuPut_mem ..⟩

theorem jumpStep (h : Live e a i u s) (even : i%2 = 0) (lim : i+4 ≤ 228)
    (ins : instruction) (wide : isRVC (half i) = false) (dec : Dec32 u i ins)
    (rt : Retired e.canRead u s 4 ins) (j : Nat)
    (nr : instRet ins = false) (nc : instCall ins = false)
    (eq : cpuStep s ins = {s with pc := e.base+addr j}) (nd : accesses s ins = []) :
    ∃ v t, Live e a j v t ∧ Segment e u s v t [quiet e i] ∧
      (∀ k, t.reg k = s.reg k) ∧ t.mem = s.mem := by
  obtain ⟨v,hv,seg⟩ := transfer h.ready even lim ins wide dec rt nr nc eq nd h.held.sp
  exact ⟨_,_,⟨hv,⟨h.held.sp,h.held.gp,h.held.tp,h.held.fp,h.held.last⟩,h.memory⟩,seg,
    fun _ => rfl,rfl⟩

theorem loadWord (h : Live e a i u s) (even : i%2 = 0) (lim : i+4 ≤ 228)
    (d base : Reg) (off : BitVec 12) (ok : Free d) (wide : isRVC (half i) = false)
    (dec : Dec32 u i (readAt d base off)) (loc : s.reg base + off.signExtend 64 = addr p)
    (win : RAMWindow (addr p) 8) (align : (addr p).toNat % 8 = 0)
    (can : canReadSpan e.canRead (addr p) 8 = true) (x : Addr)
    (word : read64Mem s.mem (addr p) = x) :
    ∃ v t, Live e a (i+4) v t ∧ Segment e u s v t [rd e i p] ∧
      t.reg d = x ∧ (∀ k, k ≠ d → t.reg k = s.reg k) ∧ t.mem = s.mem := by
  have rt : Retired e.canRead u s 4 (readAt d base off) :=
    NodeForkLimit.retire_load_8 u s h.ready.agree h.ready.board 4 base d off
      (loc.symm ▸ win) (loc.symm ▸ align) (loc.symm ▸ can)
  let t := cpuPut (cpuAdvance s 4) d x
  have eq : cpuStep s (readAt d base off) = t := by
    change cpuPut _ d (read64Mem s.mem (s.reg base + off.signExtend 64)) = _
    rw [loc,word]
  have pc : t.pc = e.base + addr (i+4) := by unfold t;rw [cpuPut_pc];exact advanceAt h.ready.pc 4
  have mem : t.mem = s.mem := cpuPut_mem ..
  obtain ⟨v,hv,w⟩ := execute h.ready even lim _ wide dec rt rfl rfl eq pc
    (mem.symm ▸ h.ready.code) (ev := rd e i p)
    (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.held.sp,congrArg (fun q => [DataAccess.mk false q 8]) loc,rfl⟩)
  exact ⟨_,_,⟨hv,h.held.put d x ok,mem.symm ▸ h.memory⟩,w,
    putSelf _ _ _ _ ok.1,fun k hk => putOther _ _ _ _ _ hk,mem⟩

theorem loadInput (ha : admitted e m a) (he : Entry m a) (h : Live e a i u s)
    (even : i%2 = 0) (lim : i+4 ≤ 228) (d base : Reg) (off : BitVec 12) (ok : Free d)
    (wide : isRVC (half i) = false) (dec : Dec32 u i (readAt d base off))
    (sp : Span a p 8) (loc : s.reg base + off.signExtend 64 = addr p)
    (n : Nat) (word : u64At m p = n) :
    ∃ v t, Live e a (i+4) v t ∧ Segment e u s v t [rd e i p] ∧
      t.reg d = addr n ∧ (∀ k, k ≠ d → t.reg k = s.reg k) ∧ t.mem = s.mem := by
  have can (j : Nat) (hj : j < 8) := ha.2.1.readPerm _ (sp.add hj)
  refine loadWord h even lim d base off ok wide dec loc
    (ramOfWord p sp.fits (fun j hj => ha.1.readableRAM _ (can j hj)))
    (addrAligned sp.fits sp.aligned) (bytePermissions can) (addr n) ?_
  rw [read64Mem_eq_ofNat_u64At _ _ sp.fits,(h.memory.input ha he).word sp,word]

structure Core (s : CPU) (a : Args) (p : Nat) (rs : List Record) : Prop where
  idx : s.reg 9 = addr a.index
  ptr : s.reg 18 = addr p
  rem : s.reg 19 = addr (used rs)
  out : s.reg 20 = addr a.out

theorem wordEq {n v : Nat} (hn : n < 2^64) (hv : v < 2^64) :
    addr n = addr v ↔ n = v := by
  rw [← BitVec.toNat_inj,addr,addr,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hn,Nat.mod_eq_of_lt hv]

theorem zeroReg (s : CPU) : s.reg 0 = 0 := rfl

end Lantern.Proofs.RISCV64.ProduceSlashed
