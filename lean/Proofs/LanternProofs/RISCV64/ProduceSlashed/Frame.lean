import LanternProofs.RISCV64.ProduceSlashed.Steps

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

structure MemoryOK (e : Env) (a : Args) (b : Lantern.Reference.Memory) : Prop where
  outside : ∀ q, ¬stack e q → ¬Within a.out 8 q → b q = e.cpu.mem q
  saved : ∀ k < 11, read64Mem b (slot e (8*k)) = e.cpu.reg (saveReg k)

theorem MemoryOK.input (ha : admitted e m a) (he : Entry m a) (h : MemoryOK e a b) :
    Input a m b := by
  refine ⟨fun q hr => ?_⟩
  exact (h.outside q (fun st => (ha.2.1.stackApart q st).2.1 hr) (he.outside hr)).trans
    (ha.2.1.memory q)

theorem MemoryOK.modify (ha : admitted e m a) (h : MemoryOK e a b)
    {b' : Lantern.Reference.Memory} (same : ∀ q, ¬Within a.out 8 q → b' q = b q) :
    MemoryOK e a b' := by
  refine ⟨fun q ns no => (same q no).trans (h.outside q ns no),?_⟩
  intro k hk
  have fit := slotFits (e := e) (n := 8*k) (by omega)
  refine Eq.trans ?_ (h.saved k hk)
  apply BitVec.eq_of_toNat_eq
  rw [read64Mem_eq_u64At _ _ fit,read64Mem_eq_u64At _ _ fit]
  apply Lantern.Reference.SaturatingSub.u64At_of_sameBytes
  intro j hj
  rw [show addr (bottom e+8*k+j) = slot e (8*k)+addr j from BitVec.ofNat_add ..]
  exact same _ (ha.2.1.stackApart _ (slotByte ha (n := 8*k) (by omega) hj)).2.2

structure Held (e : Env) (s : CPU) : Prop where
  sp : s.reg 2 = low e
  gp : s.reg 3 = e.cpu.reg 3
  tp : s.reg 4 = e.cpu.reg 4
  fp : s.reg 8 = e.cpu.reg 8
  last : s.reg 27 = e.cpu.reg 27

structure Live (e : Env) (a : Args) (i : Nat) (u : SailMachine) (s : CPU) : Prop where
  ready : Ready e i u s
  held : Held e s
  memory : MemoryOK e a s.mem

structure Saving (e : Env) (n : Nat) (u : SailMachine) (s : CPU) : Prop where
  ready : Ready e (4+4*n) u s
  sp : s.reg 2 = low e
  regs : ∀ d, d ≠ 2 → s.reg d = e.cpu.reg d
  mem : FrameMem e n s.mem

theorem allocate (ha : admitted e m a) :
    ∃ u s, Saving e 0 u s ∧ Segment e e.sail e.cpu u s [row e 0 (e.cpu.reg 2) []] := by
  have outer := ha.2.1
  have ag : StateAgrees e.canRead e.sail e.cpu := ha.1.view ▸ outer.view
  have bd : ScalarBoard e.sail := ha.1.board ▸ outer.board
  have h : Ready e 0 e.sail e.cpu :=
    ⟨by rw [outer.pc,ha.1.entryOffset],ha.1.placed ▸ outer.placed,ag,bd⟩
  obtain ⟨v,hv,wv⟩ := putStep h (by decide) (by decide) _ (by decide) (decode0 _ bd)
    (lantern_store_size.retireAddi _ _ ag bd 2 2 4000) rfl rfl 2 (low e) (by
      change cpuPut _ 2 (e.cpu.reg 2 + (-96#64)) = _
      rw [lowEq ha,BitVec.sub_eq_add_neg];rfl) rfl
  exact ⟨_,_,⟨hv,putSelf _ _ _ _ (by decide),fun d hd => putOther _ _ _ _ _ hd,
    by rw [cpuPut_mem];exact ⟨fun _ _ => rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩⟩,wv⟩

def pairEvent (e : Env) (i : Nat) (wr : Bool) (k : Nat) :=
  row e i (low e) [⟨wr,slot e (8*k),8⟩]

theorem save (ha : admitted e m a) (h : Saving e n u s) (hn : n < 11)
    (wide : isRVC (half (4+4*n)) = false)
    (dec : Dec32 u (4+4*n) (publish (saveReg n) 2 (BitVec.ofNat 12 (8*n)))) :
    ∃ v t, Saving e (n+1) v t ∧ Segment e u s v t [pairEvent e (4+4*n) true n] := by
  let off := BitVec.ofNat 12 (8*n)
  have disp : off.signExtend 64 = addr (8*n) :=
    (show ∀ j : Fin 11, (BitVec.ofNat 12 (8*j.val)).signExtend 64 = addr (8*j.val) by decide) ⟨n,hn⟩
  have loc : s.reg 2 + off.signExtend 64 = slot e (8*n) := by rw [h.sp,disp,slotAddress]
  have geom := slotGeom (n := 8*n) ha (by omega) (by omega)
  have val := h.regs (saveReg n)
    ((show ∀ j : Fin 11, saveReg j.val ≠ 2 by decide) ⟨n,hn⟩)
  let ins := publish (saveReg n) 2 off
  let b := store64Mem s.mem (slot e (8*n)) (e.cpu.reg (saveReg n))
  let t := {cpuAdvance s 4 with mem := b}
  have rt : Retired e.canRead u s 4 ins :=
    NodeForkLimit.retire_store_8 u s h.ready.agree h.ready.board 4 (saveReg n) 2 off
      (loc.symm ▸ geom.1) (loc.symm ▸ geom.2.1)
  have cpu : cpuStep s ins = t := by
    change ({cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 2 + off.signExtend 64) (s.reg (saveReg n))} : CPU) = _
    rw [loc,val]
  have after : FrameMem e (n+1) b := FrameMem.push ha hn h.mem
  have pc : t.pc = e.base + addr (4+4*(n+1)) := by
    rw [show 4+4*(n+1)=4+4*n+4 by omega]
    exact advanceAt h.ready.pc 4
  have code : Placed e.canRead e.base t.mem := clean ha (fun q ns _ => after.1 q ns)
  obtain ⟨v,hv,w⟩ := execute h.ready (by omega) (by omega) ins wide dec rt rfl rfl cpu pc code
    (ev := pairEvent e (4+4*n) true n) (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,
      congrArg (fun a => [DataAccess.mk true a 8]) loc,rfl⟩)
  exact ⟨v,t,⟨hv,h.sp,h.regs,after⟩,w⟩

def prologue (e : Env) := [row e 0 (e.cpu.reg 2) [],
  pairEvent e 4 true 0,
  pairEvent e 8 true 1,
  pairEvent e 12 true 2,
  pairEvent e 16 true 3,
  pairEvent e 20 true 4,
  pairEvent e 24 true 5,
  pairEvent e 28 true 6,
  pairEvent e 32 true 7,
  pairEvent e 36 true 8,
  pairEvent e 40 true 9,
  pairEvent e 44 true 10]

theorem enter (ha : admitted e m a) :
    ∃ u s, Live e a 48 u s ∧ (∀ d, d ≠ 2 → s.reg d = e.cpu.reg d) ∧
      Segment e e.sail e.cpu u s (prologue e) := by
  obtain ⟨_,_,h0,w0⟩ := allocate ha
  obtain ⟨_,_,h1,w1⟩ := save ha h0 (by decide) (by decide) (decode4 _ h0.ready.board)
  obtain ⟨_,_,h2,w2⟩ := save ha h1 (by decide) (by decide) (decode8 _ h1.ready.board)
  obtain ⟨_,_,h3,w3⟩ := save ha h2 (by decide) (by decide) (decode12 _ h2.ready.board)
  obtain ⟨_,_,h4,w4⟩ := save ha h3 (by decide) (by decide) (decode16 _ h3.ready.board)
  obtain ⟨_,_,h5,w5⟩ := save ha h4 (by decide) (by decide) (decode20 _ h4.ready.board)
  obtain ⟨_,_,h6,w6⟩ := save ha h5 (by decide) (by decide) (decode24 _ h5.ready.board)
  obtain ⟨_,_,h7,w7⟩ := save ha h6 (by decide) (by decide) (decode28 _ h6.ready.board)
  obtain ⟨_,_,h8,w8⟩ := save ha h7 (by decide) (by decide) (decode32 _ h7.ready.board)
  obtain ⟨_,_,h9,w9⟩ := save ha h8 (by decide) (by decide) (decode36 _ h8.ready.board)
  obtain ⟨_,_,h10,w10⟩ := save ha h9 (by decide) (by decide) (decode40 _ h9.ready.board)
  obtain ⟨_,_,h11,w11⟩ := save ha h10 (by decide) (by decide) (decode44 _ h10.ready.board)
  exact ⟨_,_,⟨h11.ready,⟨h11.sp,h11.regs 3 (by decide),h11.regs 4 (by decide),
    h11.regs 8 (by decide),h11.regs 27 (by decide)⟩,
    ⟨fun q st _ => h11.mem.1 q st,h11.mem.2⟩⟩,h11.regs,(((((((((((w0.join w1).join w2).join w3).join w4).join w5).join w6).join w7).join w8).join w9).join w10).join w11)⟩

end Lantern.Proofs.RISCV64.ProduceSlashed
