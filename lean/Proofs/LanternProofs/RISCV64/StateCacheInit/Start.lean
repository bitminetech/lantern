import LanternProofs.RISCV64.StateCacheInit.Invoke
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
theorem advance (h : Live e a i u s) {bytes : Nat} {d : Reg} {val : Addr}
    (hd : d = 1 ∨ d = 5 ∨ d = 6 ∨ d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 13)
    (step : ∃ v, Ready e a (i+bytes) v (cpuPut (cpuAdvance s bytes) d val) ∧
      Segment e u s v (cpuPut (cpuAdvance s bytes) d val) [row e i (s.reg 2) []]) :
    ∃ v t, Live e a (i+bytes) v t ∧ Segment e u s v t [quiet e i] ∧ t.mem = s.mem ∧ t.reg d = val ∧
      ∀ g, g ≠ d → t.reg g = s.reg g := by
  obtain ⟨v,hv,w⟩ := step
  have nd : d ≠ 2 := by rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have dz : d ≠ 0 := by rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have eq := putOther s bytes d
  rw [h.sp] at w
  exact ⟨v,cpuPut (cpuAdvance s bytes) d val,⟨hv,(eq 2 val (Ne.symm nd)).trans h.sp,fun k hk ne =>
    (eq _ val (distinct hk ne d (hd.imp_right Or.inr))).trans (h.held k hk ne),
    by rw [cpuPut_mem];exact h.memory⟩,w,cpuPut_mem ..,putSelf _ _ _ _ dz,fun g hg => eq g val hg⟩

theorem save10 (ha : admitted e m a) (h : Live e a 4 u s) :
    ∃ v t, Live e a 6 v t ∧ Segment e u s v t [rwEvent e 4 true (bottom e+0)] ∧
      t.mem = store64Mem s.mem (slot e 0) (s.reg 10) ∧ t.reg = s.reg := by
  have sp := h.sp
  have hu := h.ready
  have loc : s.reg 2 + ((0#6).append (0#3)).zeroExtend 64 = slot e 0 := by
    rw [sp];exact slotAddress e 0
  obtain ⟨win,al,_⟩ := slotGeom ha (n:=0) (by decide) (by decide)
  have rt := lantern_zero_deltas.retireCSave _ _ hu.agree hu.board 0#6 10
    (by change RAMWindow (s.reg 2 + ((0#6).append (0#3)).zeroExtend 64) 8; rwa [loc]) (by change (s.reg 2 + ((0#6).append (0#3)).zeroExtend 64).toNat%8 = 0; rwa [loc])
  let b := store64Mem s.mem (slot e 0) (s.reg 10)
  let t := {s with pc := (cpuAdvance s 2).pc,mem := b}
  have unchanged (q) (out : ¬Within (bottom e+0) 8 q) : b q = s.mem q :=
    store64Mem_outside _ _ _ (slotFits (e:=e) (n:=0) (by decide)) q out
  have mem : MemoryOK e a b :=
    ⟨fun q ns no => (unchanged q (fun w => ns (withinSlot ha (by decide : 0+8 ≤ 48) w))).trans
      (h.memory.outside q ns no), (equalWord (n:=32) (by decide) (fun q hq =>
      unchanged q (by unfold Within at *;omega))).trans h.memory.saved⟩
  have changeMem : cpuStep s (csave 0 10) = t := by
    change ({s with pc := (cpuAdvance s 2).pc,mem := store64Mem s.mem (s.reg 2 + ((0#6).append (0#3)).zeroExtend 64) (s.reg 10)} : CPU) = _
    rw [loc]
  obtain ⟨v,hv,w⟩ := execute16 (j:=6) (ev:=rwEvent e 4 true (bottom e+0)) hu (by decide) (by decide)
    (csave 0 10) (width4 _) (decode4 _ _ hu.board) rt rfl rfl changeMem (advanceAt hu.pc 2)
    (clean ha mem.outside) (Event.mk.injEq .. |>.mpr ⟨hu.pc,sp,by
      change [DataAccess.mk true (s.reg 2 + ((0#6).append (0#3)).zeroExtend 64) 8] = _
      rw [loc],rfl⟩)
  exact ⟨v,t,⟨hv,sp,h.held,mem⟩,w,rfl,rfl⟩

theorem save11 (ha : admitted e m a) (h : Live e a 6 u s) :
    ∃ v t, Live e a 8 v t ∧ Segment e u s v t [rwEvent e 6 true (bottom e+8)] ∧
      t.mem = store64Mem s.mem (slot e 8) (s.reg 11) ∧ t.reg = s.reg := by
  have sp := h.sp
  have hu := h.ready
  have loc : s.reg 2 + ((1#6).append (0#3)).zeroExtend 64 = slot e 8 := by
    rw [sp];exact slotAddress e 8
  obtain ⟨win,al,_⟩ := slotGeom ha (n:=8) (by decide) (by decide)
  have rt := lantern_zero_deltas.retireCSave _ _ hu.agree hu.board 1#6 11
    (by change RAMWindow (s.reg 2 + ((1#6).append (0#3)).zeroExtend 64) 8; rwa [loc]) (by change (s.reg 2 + ((1#6).append (0#3)).zeroExtend 64).toNat%8 = 0; rwa [loc])
  let b := store64Mem s.mem (slot e 8) (s.reg 11)
  let t := {s with pc := (cpuAdvance s 2).pc,mem := b}
  have unchanged (q) (out : ¬Within (bottom e+8) 8 q) : b q = s.mem q :=
    store64Mem_outside _ _ _ (slotFits (e:=e) (n:=8) (by decide)) q out
  have mem : MemoryOK e a b :=
    ⟨fun q ns no => (unchanged q (fun w => ns (withinSlot ha (by decide : 8+8 ≤ 48) w))).trans
      (h.memory.outside q ns no), (equalWord (n:=32) (by decide) (fun q hq =>
      unchanged q (by unfold Within at *;omega))).trans h.memory.saved⟩
  have changeMem : cpuStep s (csave 1 11) = t := by
    change ({s with pc := (cpuAdvance s 2).pc,mem := store64Mem s.mem (s.reg 2 + ((1#6).append (0#3)).zeroExtend 64) (s.reg 11)} : CPU) = _
    rw [loc]
  obtain ⟨v,hv,w⟩ := execute16 (j:=8) (ev:=rwEvent e 6 true (bottom e+8)) hu (by decide) (by decide)
    (csave 1 11) (width6 _) (decode6 _ _ hu.board) rt rfl rfl changeMem (advanceAt hu.pc 2)
    (clean ha mem.outside) (Event.mk.injEq .. |>.mpr ⟨hu.pc,sp,by
      change [DataAccess.mk true (s.reg 2 + ((1#6).append (0#3)).zeroExtend 64) 8] = _
      rw [loc],rfl⟩)
  exact ⟨v,t,⟨hv,sp,h.held,mem⟩,w,rfl,rfl⟩

def beforeCall (e : Env) : List Event :=
  [row e 0 (e.cpu.reg 2) [],frameEvent e 2 true,rwEvent e 4 true (bottom e+0),
    rwEvent e 6 true (bottom e+8),quiet e 8,quiet e 12,quiet e 16,quiet e 18,quiet e 20]

structure Inputs (e : Env) (m : Lantern.Reference.Memory) (a : Args) (s : CPU) : Prop where
  idx : read64Mem s.mem (slot e 0) = addr a.validators
  cache : read64Mem s.mem (slot e 8) = addr a.cache
  same : ∀ q, Writable a q → s.mem q = m q

theorem enter (ha : admitted e m a) :
    ∃ u s, Live e a 24 u s ∧ Segment e e.sail e.cpu u s (beforeCall e) ∧ Inputs e m a s ∧
      s.reg 1 = e.base + addr 20 ∧ s.reg 10 = addr a.validators ∧ s.reg 11 = addr a.table ∧
      s.reg 12 = slot e 16 ∧ s.reg 13 = 0 := by
  obtain ⟨u4,s4,h4,idx,ptr,keep,w⟩ := save ha
  obtain ⟨u6,s6,h6,w4,m4,k4⟩ := save10 ha h4
  obtain ⟨u8,s8,h8,w6,m6,k6⟩ := save11 ha h6
  let d := reloc e.base a
  obtain ⟨u12,s12,h12,w8,m8,v8,k8⟩ := advance h8 (d:=11) (by decide)
    (putStep h8.ready (by decide) (by decide) (tablePC d.hi) (wide8 _) (decode8 _ _ h8.ready.board)
      (retireUpper _ _ h8.ready.agree h8.ready.board _) rfl rfl 11 (s8.pc + (d.hi.append (0#12)).signExtend 64) rfl rfl)
  obtain ⟨u16,s16,h16,w12,m12,v12,k12⟩ := advance h12 (d:=11) (by decide)
    (putStep h12.ready (by decide) (by decide) (wideAdd d.lo 11 11) (wide12 _) (decode12 _ _ h12.ready.board)
      (retireLower _ _ h12.ready.agree h12.ready.board _) rfl rfl 11 (s12.reg 11 + d.lo.signExtend 64) rfl rfl)
  obtain ⟨u18,s18,h18,w16,m16,v16,k16⟩ := advance h16 (d:=12) (by decide)
    (putShort h16.ready (by decide) (by decide) (point) (width16 _) (decode16 _ _ h16.ready.board)
      (retirePoint _ _ h16.ready.agree h16.ready.board) rfl rfl 12 (s16.reg 2 + 16) rfl rfl)
  obtain ⟨u20,s20,h20,w18,m18,v18,k18⟩ := advance h18 (d:=13) (by decide)
    (putShort h18.ready (by decide) (by decide) (cimm 0 13) (width18 _) (decode18 _ _ h18.ready.board)
      (lantern_zero_deltas.retireCLi _ _ h18.ready.agree h18.ready.board 0 13) rfl rfl 13 (0) rfl rfl)
  obtain ⟨u24,s24,h24,w20,m20,v20,k20⟩ := advance h20 (d:=1) (by decide)
    (putStep h20.ready (by decide) (by decide) (auipcInst 0) (width20 _) (decode20 _ _ h20.ready.board)
      (lantern_zero_deltas.retireAuipc _ _ h20.ready.agree h20.ready.board _) rfl rfl 1 (s20.pc+0#64) rfl rfl)
  refine ⟨_,_,h24,(((((((w.join w4).join w6).join w8).join w12).join w16).join w18).join w20),?_,?_,?_,?_,?_,?_⟩
  · have mem : s24.mem = store64Mem (store64Mem s4.mem (slot e 0) (addr a.validators))
        (slot e 8) (addr a.cache) := by rw [m20,m18,m16,m12,m8,m6,m4,k4,idx,ptr]
    constructor
    · rw [mem]
      refine (equalWord (n:=0) (by decide) ?_).trans (readStored (mem:=s4.mem) _ _ (slotFits (e:=e) (n:=0) (by decide)))
      intro q g
      exact store64Mem_outside _ _ _ (slotFits (e:=e) (n:=8) (by decide)) _ (by unfold Within at *;omega)
    · rw [mem];exact readStored _ _ (slotFits (e:=e) (n:=8) (by decide))
    · intro q w
      have ns := fun st => (ha.2.1.stackApart q st).2.2 w
      rw [mem,store64Mem_outside _ _ _ (slotFits (e:=e) (n:=8) (by decide)) q
        (fun h => ns (withinSlot ha (by decide : 8+8 ≤ 48) h)),
        store64Mem_outside _ _ _ (slotFits (e:=e) (n:=0) (by decide)) q
        (fun h => ns (withinSlot ha (by decide : 0+8 ≤ 48) h)),keep q ns,ha.2.1.memory]
  · rw [v20,BitVec.add_zero];exact h20.ready.pc
  · rw [k20 _ (by decide),k18 _ (by decide),k16 _ (by decide),k12 _ (by decide),
      k8 _ (by decide),k6,k4,idx]
  · rw [k20 _ (by decide),k18 _ (by decide),k16 _ (by decide),v12,v8,h8.ready.pc]
    exact ha.1.reach
  · rw [k20 _ (by decide),k18 _ (by decide),v16,h16.sp];exact slotAddress e 16
  · rw [k20 _ (by decide),v18]

end Lantern.Proofs.RISCV64.StateCacheInit
