import LanternProofs.RISCV64.SeenAddBits.Copy

noncomputable section
namespace Lantern.Proofs.RISCV64.SeenAddBits

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.SeenAddBits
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

structure Cursor (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i k : Nat)
    (u : SailMachine) (s : CPU) : Prop where
  live : Ready e a.preset k u s
  progress : Filled m a s.mem i
  ptr : s.reg 5 = addr (dest m a)
  num : s.reg 6 = addr i
  lim : s.reg 7 = addr (span a)
  bits : s.reg 13 = addr a.bits
  last : s.reg 30 = 256

def spanLog (e : Env) := [quiet e 90,quiet e 92,quiet e 96,quiet e 98]

theorem prepareSpan (he : Entry m a) {u90 : SailMachine} {s90 : CPU}
    (b : Moving e m a 90 64 u90 s90) (val : s90.reg 7 = addr (u64At m (a.selector+24))) :
    ∃ w t, Cursor e m a 0 102 w t ∧
      ∀ l, Runs e m a w t l → Runs e m a u90 s90 (spanLog e ++ l) := by
  have H90 := b.live
  obtain ⟨u92,f90,H92⟩ := setShort (s := s90) H90 (by decide)
    (by cases a.preset <;> decide) i90 (by cases a.preset <;> decide) (decode90 _ _ H90.board)
    (retire90 _ _ H90.agree H90.board) rfl 7 (s90.reg 7 + 7) (by decide) (rfl)
    (ev := quiet e 90) (Event.mk.injEq .. |>.mpr ⟨H90.pc,H90.sp,rfl,rfl⟩)
  let s92 := cpuPut (cpuAdvance s90 2) 7 (s90.reg 7 + 7)
  obtain ⟨u96,f92,H96⟩ := setReg (s := s92) H92 (by decide)
    (by cases a.preset <;> decide) i92 (by cases a.preset <;> decide) (decode92 _ _ H92.board)
    (retireSrl _ _ H92.agree H92.board _ _ _) rfl 7 (s92.reg 7 >>> (3 : Nat)) (by decide) (rfl)
    (ev := quiet e 92) (Event.mk.injEq .. |>.mpr ⟨H92.pc,H92.sp,rfl,rfl⟩)
  let s96 := cpuPut (cpuAdvance s92 4) 7 (s92.reg 7 >>> (3 : Nat))
  obtain ⟨u98,f96,H98⟩ := setShort (s := s96) H96 (by decide)
    (by cases a.preset <;> decide) i96 (by cases a.preset <;> decide) (decode96 _ _ H96.board)
    (retire96 _ _ H96.agree H96.board) rfl 6 (addr 0) (by decide) (rfl)
    (ev := quiet e 96) (Event.mk.injEq .. |>.mpr ⟨H96.pc,H96.sp,rfl,rfl⟩)
  let s98 := cpuPut (cpuAdvance s96 2) 6 (addr 0)
  obtain ⟨u102,f98,H102⟩ := setReg (s := s98) H98 (by decide)
    (by cases a.preset <;> decide) i98 (by cases a.preset <;> decide) (decode98 _ _ H98.board)
    (retireAddi _ _ H98.agree H98.board _ _ _) rfl 30 (256) (by decide) (by change cpuPut (cpuAdvance s98 4) 30 (s98.reg 0 + 256) = _;rw [show s98.reg 0 = 0#64 from rfl,BitVec.zero_add])
    (ev := quiet e 98) (Event.mk.injEq .. |>.mpr ⟨H98.pc,H98.sp,rfl,rfl⟩)
  let s102 := cpuPut (cpuAdvance s98 4) 30 (256)

  refine ⟨u102,s102,⟨H102,⟨b.copy,by intros;omega⟩,?_,?_,?_,?_,?_⟩,fun _ run => f90.pre (f92.pre (f96.pre (f98.pre run)))⟩
  all_goals simp (config := {decide := true}) only [s102,s98,s96,s92,putOther,putSelf,val,he.spanEq,b.ptr,b.bits]

theorem clear {u102 : SailMachine} {s102 : CPU} (b : Cursor e m a i 102 u102 s102) :
    ∃ v t, Cursor e m a i 104 v t ∧ t.reg 28 = 0 ∧ Fragment e u102 s102 v t (quiet e 102) := by
  have H102 := b.live
  obtain ⟨u104,f102,H104⟩ := setShort (s := s102) H102 (by decide)
    (by cases a.preset <;> decide) i102 (by cases a.preset <;> decide) (decode102 _ _ H102.board)
    (retire102 _ _ H102.agree H102.board) rfl 28 (0) (by decide) (rfl)
    (ev := quiet e 102) (Event.mk.injEq .. |>.mpr ⟨H102.pc,H102.sp,rfl,rfl⟩)
  let s104 := cpuPut (cpuAdvance s102 2) 28 (0)

  refine ⟨u104,s104,⟨H104,b.progress,?_,?_,?_,?_,?_⟩,?_,f102⟩
  all_goals simp (config := {decide := true}) only [s104,putOther,putSelf,b.ptr,b.num,b.lim,b.bits,b.last]

theorem testByte (he : Entry m a) (hi : i < 256)
    (b : Cursor e m a i 104 u s) (zero : s.reg 28 = 0) :
    let dest := if i < (span a) then 108 else 116
    ∃ v t, Cursor e m a i dest v t ∧ t.reg 28 = 0 ∧ Fragment e u s v t (quiet e 104) := by
  intro dest
  have H := b.live
  have cpu : cpuStep s i104 = {s with pc := pcAt e dest} := by
    have := show span a ≤ 256 by have := he.limit;unfold span;omega
    change (if decide ((s.reg 7).toNat ≤ (s.reg 6).toNat) then {s with pc := s.pc + 12} else cpuAdvance s 4) = _
    rw [b.lim,b.num]
    simp only [decide_eq_true_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64),
      Nat.mod_eq_of_lt (by omega : (span a) < 2^64),← Nat.not_lt,ite_not]
    unfold dest
    split
    · change {s with pc := (cpuAdvance s 4).pc} = _
      rw [advanceAt (s := s) H.pc];rfl
    · rw [H.pc,pcAt,BitVec.add_assoc];rfl
  obtain ⟨v,f,rdy⟩ := branch H (by decide) (by cases a.preset <;> decide)
    i104 (by cases a.preset <;> decide) (decode104 _ _ H.board)
    (retireBgeu _ _ H.agree H.board 6 7 12 (by decide) (H.even (by decide)
      (by cases a.preset <;> decide))) rfl dest cpu rfl
  exact ⟨_,_,⟨rdy,b.progress,b.ptr,b.num,b.lim,b.bits,b.last⟩,zero,f⟩

end Lantern.Proofs.RISCV64.SeenAddBits
