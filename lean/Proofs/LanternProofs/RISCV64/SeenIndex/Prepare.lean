import LanternProofs.RISCV64.SeenIndex.Put

noncomputable section
namespace Lantern.Proofs.RISCV64.SeenIndex

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.SeenIndex
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br mulOp mulhuOp)
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {canRead : Addr → Nat → Bool} {p : Preset}

open lantern_store_size (retireReturn evenMask retireSll retireSrl retireAddi)
open lantern_initialize_beacon_state_from_eth1_size (mulLowExact)
variable {e : Env} {u v : SailMachine} {s t : CPU} {i j k n : Nat}
  {m : Lantern.Reference.Memory} {a : Args} {h : Addr}

set_option maxHeartbeats 1600000

variable {l : Layout} {T : Index}

def Path (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (u : SailMachine) (s : CPU) (v : SailMachine) (t : CPU) (log : List Event) :=
  ∀ z, Runs e m a v t z → Runs e m a u s (log ++ z)

theorem test8 (hv : Valid l a) (hi : i ≤ l.slots)
    (b : Clear e a l i u s 8) :
    let dest := if i < l.slots then 12 else 26
    ∃ v t, Clear e a l i v t dest ∧ t.mem = s.mem ∧ Fragment e u s v t (quiet e 8) := by
  intro dest
  have H := b.live
  have cpu : cpuStep s i8 = {s with pc := pcAt e dest} := by
    have := hv.slotsLt
    change (if decide ((s.reg 11).toNat ≤ (s.reg 13).toNat) then {s with pc := s.pc + 18} else cpuAdvance s 4) = _
    rw [b.lim,b.num]
    simp only [decide_eq_true_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64),
      Nat.mod_eq_of_lt (by omega : l.slots < 2^64),← Nat.not_lt,ite_not]
    unfold dest
    split
    · change {s with pc := (cpuAdvance s 4).pc} = _
      rw [advanceAt (s := s) H.pc];rfl
    · rw [H.pc,pcAt,BitVec.add_assoc];rfl
  obtain ⟨v,f,rdy⟩ := branch H (by decide) (by cases a.preset <;> decide)
    i8 (by cases a.preset <;> decide) (decode8 _ _ H.board)
    (retireBgeu _ _ H.agree H.board 13 11 18 (by decide) (H.even (by decide)
      (by cases a.preset <;> decide))) rfl dest cpu rfl
  exact ⟨_,_,⟨rdy,b.seen,b.lim,b.tab,b.num⟩,rfl,f⟩

theorem test44 (hv : Valid l a) (hi : i ≤ l.count)
    (b : Row e a l i u s 44) :
    let dest := if i < l.count then 48 else 124
    ∃ v t, Row e a l i v t dest ∧ t.mem = s.mem ∧ Fragment e u s v t (quiet e 44) := by
  intro dest
  have H := b.live
  have cpu : cpuStep s i44 = {s with pc := pcAt e dest} := by
    have := hv.count64
    change (if decide ((s.reg 14).toNat ≤ (s.reg 15).toNat) then {s with pc := s.pc + 80} else cpuAdvance s 4) = _
    rw [b.lim,b.num]
    simp only [decide_eq_true_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64),
      Nat.mod_eq_of_lt (by omega : l.count < 2^64),← Nat.not_lt,ite_not]
    unfold dest
    split
    · change {s with pc := (cpuAdvance s 4).pc} = _
      rw [advanceAt (s := s) H.pc];rfl
    · rw [H.pc,pcAt,BitVec.add_assoc];rfl
  obtain ⟨v,f,rdy⟩ := branch H (by decide) (by cases a.preset <;> decide)
    i44 (by cases a.preset <;> decide) (decode44 _ _ H.board)
    (retireBgeu _ _ H.agree H.board 15 14 80 (by decide) (H.even (by decide)
      (by cases a.preset <;> decide))) rfl dest cpu rfl
  exact ⟨_,_,⟨rdy,b.mask,b.tab,b.ptr,b.lim,b.num,b.mul⟩,rfl,f⟩

def introLog (e : Env) (a : Args) :=
  [readLog e 0 (a.seen+88),readLog e 2 (a.seen+80),quiet e 4,quiet e 6]

theorem prepare (he : Entry m a) (ha : admitted e m a) :
    ∃ u s, Clear e a (layout m a) 0 u s 8 ∧ s.mem = m ∧
      Path e m a e.sail e.cpu u s (introLog e a) := by
  have h := ha.2.1
  let s0 := e.cpu
  let u0 := e.sail
  have ag0 : StateAgrees e.canRead u0 s0 := by rw [← ha.1.view]; exact h.view
  have bd0 : ScalarBoard u0 := ha.1.board ▸ h.board
  have code : Placed a.preset e.canRead e.base e.cpu.mem := ha.1.placed ▸ h.placed
  have pc0 : s0.pc = pcAt e 0 := by rw [show s0.pc = _ from h.pc, ha.1.entryOffset]; rfl

  have H0 : Ready e a.preset 0 u0 s0 := ⟨pc0,code,fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl,ag0,bd0⟩
  have mem : s0.mem = m := funext h.memory
  have arg0 : s0.reg 10 = addr a.seen := h.argRegs 0 (by simp [argsList])

  have fixed : 112 ≤ a.extent := he.geom.fixedFits
  have argAt0 : s0.reg 10 = addr a.seen := arg0
  have win0 : RAMWindow (s0.reg 10 + addr 88) 8 := by rw [argAt0];exact ha.2.2.offset (by omega)
  have al0 : (s0.reg 10 + addr 88).toNat % 8 = 0 := by
    have hf := he.geom.extentFits
    have := he.geom.baseAligned
    unfold Fits at hf
    rw [argAt0,← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : a.seen+88 < 2^64)]
    omega
  have can0 : canReadSpan e.canRead (s0.reg 10 + addr 88) 8 = true := by
    rw [argAt0,← BitVec.ofNat_add]
    exact bytePermissions (fun _ hj => ha.2.1.readPerm _ (cwWithin he.geom.extentFits (off := 88) (by omega) hj))
  have val0 : read64Mem s0.mem (s0.reg 10 + addr 88) = addr (u64At m (a.seen+88)) := by
    have hf := he.geom.extentFits
    unfold Fits at hf
    rw [argAt0,← BitVec.ofNat_add,read64Mem_eq_ofNat_u64At _ _ (by unfold Fits;omega),mem]
  have ptr0 : s0.reg 10 + addr 88 = addr (a.seen+88) := by rw [argAt0,← BitVec.ofNat_add]
  obtain ⟨u2,f0,H2⟩ := setShort (s := s0) H0 (by decide) (by cases a.preset <;> decide) i0
    (by cases a.preset <;> decide) (decode0 _ _ H0.board)
    (retire0 _ _ H0.agree H0.board win0 al0 can0) rfl 11 (addr (u64At m (a.seen+88))) (by decide) (by
      change cpuPut (cpuAdvance s0 2) 11 (read64Mem s0.mem (s0.reg 10 + addr 88)) = _
      rw [val0])
    (ev := readLog e 0 (a.seen+88)) (Event.mk.injEq .. |>.mpr
      ⟨H0.pc,H0.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr0,rfl⟩)
  let s2 := cpuPut (cpuAdvance s0 2) 11 (addr (u64At m (a.seen+88)))
  have argAt2 : s2.reg 10 = addr a.seen := by simp (config := {decide := true}) only [s2,arg0,putOther,putSelf]
  have win2 : RAMWindow (s2.reg 10 + addr 80) 8 := by rw [argAt2];exact ha.2.2.offset (by omega)
  have al2 : (s2.reg 10 + addr 80).toNat % 8 = 0 := by
    have hf := he.geom.extentFits
    have := he.geom.baseAligned
    unfold Fits at hf
    rw [argAt2,← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : a.seen+80 < 2^64)]
    omega
  have can2 : canReadSpan e.canRead (s2.reg 10 + addr 80) 8 = true := by
    rw [argAt2,← BitVec.ofNat_add]
    exact bytePermissions (fun _ hj => ha.2.1.readPerm _ (cwWithin he.geom.extentFits (off := 80) (by omega) hj))
  have val2 : read64Mem s2.mem (s2.reg 10 + addr 80) = addr (u64At m (a.seen+80)) := by
    have hf := he.geom.extentFits
    unfold Fits at hf
    rw [argAt2,← BitVec.ofNat_add,read64Mem_eq_ofNat_u64At _ _ (by unfold Fits;omega),show s2.mem = m from mem]
  have ptr2 : s2.reg 10 + addr 80 = addr (a.seen+80) := by rw [argAt2,← BitVec.ofNat_add]
  obtain ⟨u4,f2,H4⟩ := setShort (s := s2) H2 (by decide) (by cases a.preset <;> decide) i2
    (by cases a.preset <;> decide) (decode2 _ _ H2.board)
    (retire2 _ _ H2.agree H2.board win2 al2 can2) rfl 12 (addr (u64At m (a.seen+80))) (by decide) (by
      change cpuPut (cpuAdvance s2 2) 12 (read64Mem s2.mem (s2.reg 10 + addr 80)) = _
      rw [val2])
    (ev := readLog e 2 (a.seen+80)) (Event.mk.injEq .. |>.mpr
      ⟨H2.pc,H2.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr2,rfl⟩)
  let s4 := cpuPut (cpuAdvance s2 2) 12 (addr (u64At m (a.seen+80)))
  obtain ⟨u6,f4,H6⟩ := setShort (s := s4) H4 (by decide)
    (by cases a.preset <;> decide) i4 (by cases a.preset <;> decide) (decode4 _ _ H4.board)
    (retire4 _ _ H4.agree H4.board) rfl 12 (s4.reg 12 + s4.reg 10) (by decide) (rfl)
    (ev := quiet e 4) (Event.mk.injEq .. |>.mpr ⟨H4.pc,H4.sp,rfl,rfl⟩)
  let s6 := cpuPut (cpuAdvance s4 2) 12 (s4.reg 12 + s4.reg 10)
  obtain ⟨u8,f6,H8⟩ := setShort (s := s6) H6 (by decide)
    (by cases a.preset <;> decide) i6 (by cases a.preset <;> decide) (decode6 _ _ H6.board)
    (retire6 _ _ H6.agree H6.board) rfl 13 (0) (by decide) (rfl)
    (ev := quiet e 6) (Event.mk.injEq .. |>.mpr ⟨H6.pc,H6.sp,rfl,rfl⟩)
  let s8 := cpuPut (cpuAdvance s6 2) 13 (0)
  refine ⟨u8,s8,⟨H8,?_,?_,?_,?_⟩,mem,fun _ run => f0.pre (f2.pre (f4.pre (f6.pre (run))))⟩
  all_goals simp (config := {decide := true}) only [s8,s6,s4,s2,layout,SeenProbe.slots,SeenProbe.table,SeenProbe.keys,SeenProbe.count,Args.base,arg0,putOther,putSelf] <;> simp only [addr,BitVec.ofNat_add] <;> first | rfl | exact BitVec.add_comm _ _

end Lantern.Proofs.RISCV64.SeenIndex
