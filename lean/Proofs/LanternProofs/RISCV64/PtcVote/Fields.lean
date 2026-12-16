import LanternProofs.RISCV64.PtcVote.Byte

noncomputable section
namespace Lantern.Proofs.RISCV64.PtcVote

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.PtcVote
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br mulOp mulhuOp)
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {canRead : Addr → Nat → Bool} {p : Preset}


open lantern_store_size (retireReturn evenMask retireSll retireSrl retireAddi)
open Lantern.Reference.ProduceCopyBits (octetIndex bitIndex)
variable {e : Env} {u v : SailMachine} {s t : CPU} {i j k n : Nat}
  {m : Lantern.Reference.Memory} {a : Args}

set_option maxHeartbeats 1200000
structure Values (m : Lantern.Reference.Memory) (a : Args) (i n : Nat) (s : CPU) : Prop where
  node : s.reg 10 = addr a.node
  ptc : s.reg 11 = addr a.ptc
  validator : s.reg 12 = addr (key m a)
  payload : s.reg 13 = addr (present m a)
  data : s.reg 14 = addr (available m a)
  yes : s.reg 15 = addr (record m a)
  ix : s.reg 5 = addr i
  total : s.reg 6 = addr n
  out : s.reg 17 = addr a.out

structure Row (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i n j : Nat)
    (u : SailMachine) (s : CPU) : Prop extends Values m a i n s where
  atPC : Ready e a.preset j u s
  done : Progress m a s.mem i

structure Bits (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i n j : Nat)
    (u : SailMachine) (s : CPU) : Prop extends Values m a i n s where
  atPC : Ready e a.preset j u s
  ptr : s.reg 7 = addr (a.node + i/8)
  bitIx : s.reg 28 = addr (i%8)
  value : s.reg 29 = 1#64 <<< (i%8)
  neg : s.reg 31 = ~~~(1#64 <<< (i%8))

theorem transfer (h : Values m a i n s) (rd : Ready e a.preset j u t)
    (eq : t.reg = s.reg)
    (ptr : s.reg 7 = addr (a.node + i/8))
    (bitIx : s.reg 28 = addr (i%8))
    (value : s.reg 29 = 1#64 <<< (i%8))
    (neg : s.reg 31 = ~~~(1#64 <<< (i%8))) :
    Bits e m a i n j u t := by
  refine ⟨?_,rd,eq.symm ▸ ptr,eq.symm ▸ bitIx,eq.symm ▸ value,eq.symm ▸ neg⟩
  constructor <;> rw [eq]
  · exact h.node
  · exact h.ptc
  · exact h.validator
  · exact h.payload
  · exact h.data
  · exact h.yes
  · exact h.ix
  · exact h.total
  · exact h.out

theorem merge (x : BitVec 8) (i : Nat) :
    ((x.zeroExtend 64 ||| (1#64 <<< (i%8))).setWidth 8) = replace true i x := by
  simp [replace,mask]

theorem overwrite (x : BitVec 8) (i : Nat) (y : Nat) (b : y < 2^64) :
    (((x.zeroExtend 64 &&& ~~~(1#64 <<< (i%8))) |||
      ((if (0#64).toNat < (addr y).toNat then 1#64 else 0#64) <<< (i%8))).setWidth 8) =
      replace (decide (y ≠ 0)) i x := by
  rw [← masked]
  by_cases h : y = 0
  · simp [h,mask]
  · simp [h,mask,Nat.mod_eq_of_lt b,Nat.pos_of_ne_zero h]

theorem field0 (he : Entry m a) (ha : admitted e m a) (hi : i < size a)
    {s58 : CPU} {u58 : SailMachine} (h : Bits e m a i n (off a.preset 58) u58 s58) :
    ∃ w t, Bits e m a i n (off a.preset 70) w t ∧ Changed a 0 i true s58.mem t.mem ∧
      ∀ l, Runs e m a w t l → Runs e m a u58 s58 ([rb e (off a.preset 58) (loc a 0 i),quiet e (off a.preset 62),wb e (off a.preset 66) (loc a 0 i)] ++ l) := by
  have H58 := h.atPC
  obtain ⟨u62,f58,H62⟩ := loadByte he ha hi (k := 0) (by decide) H58 h.ptr
    (by cases a.preset <;> decide) (by cases a.preset <;> decide)
    (by cases a.preset <;> decide) (decode58 _ _ H58.board)
  let s62 := cpuPut (cpuAdvance s58 4) 30 ((s58.mem (addr (loc a 0 i))).zeroExtend 64)
  obtain ⟨u66,f62,H66⟩ := setReg (s := s62) H62 (by cases a.preset <;> decide)
    (by cases a.preset <;> decide) (i62) (by cases a.preset <;> decide) (decode62 _ _ H62.board)
    (retire62 _ _ H62.agree H62.board) rfl 30 (s62.reg 30 ||| s62.reg 29) (by decide) (rfl)
    (ev := quiet e (off a.preset 62)) (Event.mk.injEq .. |>.mpr ⟨H62.pc,H62.sp,rfl,rfl⟩)
  let s66 := cpuPut (cpuAdvance s62 4) 30 (s62.reg 30 ||| s62.reg 29)
  have ptr : s66.reg 7 = addr (a.node + i/8) := by simp (config := {decide := true}) only [s66,s62,h.node,h.ptc,h.validator,h.payload,h.data,h.yes,h.ix,h.total,h.out,h.bitIx,h.value,h.ptr,h.neg,putOther,putSelf]
  have val : (s66.reg 30).setWidth 8 = replace true i (s66.mem (addr (loc a 0 i))) := by
    simp (config := {decide := true}) only [s66,s62,h.node,h.ptc,h.validator,h.payload,h.data,h.yes,h.ix,h.total,h.out,h.bitIx,h.value,h.ptr,h.neg,putOther,putSelf]
    exact merge _ _
  obtain ⟨u70,f66,ht,hc⟩ := storeByte he ha hi (k := 0) (by decide) H66 ptr true val
    (by cases a.preset <;> decide) (by cases a.preset <;> decide)
    (by cases a.preset <;> decide) (decode66 _ _ H66.board)
  have vals : Values m a i n s66 := by constructor <;> simp (config := {decide := true}) only [s66,s62,h.node,h.ptc,h.validator,h.payload,h.data,h.yes,h.ix,h.total,h.out,h.bitIx,h.value,h.ptr,h.neg,putOther,putSelf]
  have bitIx : s66.reg 28 = addr (i%8) := by simp (config := {decide := true}) only [s66,s62,h.node,h.ptc,h.validator,h.payload,h.data,h.yes,h.ix,h.total,h.out,h.bitIx,h.value,h.ptr,h.neg,putOther,putSelf]
  have value : s66.reg 29 = 1#64 <<< (i%8) := by simp (config := {decide := true}) only [s66,s62,h.node,h.ptc,h.validator,h.payload,h.data,h.yes,h.ix,h.total,h.out,h.bitIx,h.value,h.ptr,h.neg,putOther,putSelf]
  have neg : s66.reg 31 = ~~~(1#64 <<< (i%8)) := by simp (config := {decide := true}) only [s66,s62,h.node,h.ptc,h.validator,h.payload,h.data,h.yes,h.ix,h.total,h.out,h.bitIx,h.value,h.ptr,h.neg,putOther,putSelf]
  refine ⟨_,_,transfer vals ht rfl ptr bitIx value neg,?_,fun l tail => f58.pre (f62.pre (f66.pre (tail)))⟩
  exact hc

theorem field2 (he : Entry m a) (ha : admitted e m a) (hi : i < size a)
    {s70 : CPU} {u70 : SailMachine} (h : Bits e m a i n (off a.preset 70) u70 s70) :
    ∃ w t, Bits e m a i n (off a.preset 82) w t ∧ Changed a 2 i true s70.mem t.mem ∧
      ∀ l, Runs e m a w t l → Runs e m a u70 s70 ([rb e (off a.preset 70) (loc a 2 i),quiet e (off a.preset 74),wb e (off a.preset 78) (loc a 2 i)] ++ l) := by
  have H70 := h.atPC
  obtain ⟨u74,f70,H74⟩ := loadByte he ha hi (k := 2) (by decide) H70 h.ptr
    (by cases a.preset <;> decide) (by cases a.preset <;> decide)
    (by cases a.preset <;> decide) (decode70 _ _ H70.board)
  let s74 := cpuPut (cpuAdvance s70 4) 30 ((s70.mem (addr (loc a 2 i))).zeroExtend 64)
  obtain ⟨u78,f74,H78⟩ := setReg (s := s74) H74 (by cases a.preset <;> decide)
    (by cases a.preset <;> decide) (i74) (by cases a.preset <;> decide) (decode74 _ _ H74.board)
    (retire62 _ _ H74.agree H74.board) rfl 30 (s74.reg 30 ||| s74.reg 29) (by decide) (rfl)
    (ev := quiet e (off a.preset 74)) (Event.mk.injEq .. |>.mpr ⟨H74.pc,H74.sp,rfl,rfl⟩)
  let s78 := cpuPut (cpuAdvance s74 4) 30 (s74.reg 30 ||| s74.reg 29)
  have ptr : s78.reg 7 = addr (a.node + i/8) := by simp (config := {decide := true}) only [s78,s74,h.node,h.ptc,h.validator,h.payload,h.data,h.yes,h.ix,h.total,h.out,h.bitIx,h.value,h.ptr,h.neg,putOther,putSelf]
  have val : (s78.reg 30).setWidth 8 = replace true i (s78.mem (addr (loc a 2 i))) := by
    simp (config := {decide := true}) only [s78,s74,h.node,h.ptc,h.validator,h.payload,h.data,h.yes,h.ix,h.total,h.out,h.bitIx,h.value,h.ptr,h.neg,putOther,putSelf]
    exact merge _ _
  obtain ⟨u82,f78,ht,hc⟩ := storeByte he ha hi (k := 2) (by decide) H78 ptr true val
    (by cases a.preset <;> decide) (by cases a.preset <;> decide)
    (by cases a.preset <;> decide) (decode78 _ _ H78.board)
  have vals : Values m a i n s78 := by constructor <;> simp (config := {decide := true}) only [s78,s74,h.node,h.ptc,h.validator,h.payload,h.data,h.yes,h.ix,h.total,h.out,h.bitIx,h.value,h.ptr,h.neg,putOther,putSelf]
  have bitIx : s78.reg 28 = addr (i%8) := by simp (config := {decide := true}) only [s78,s74,h.node,h.ptc,h.validator,h.payload,h.data,h.yes,h.ix,h.total,h.out,h.bitIx,h.value,h.ptr,h.neg,putOther,putSelf]
  have value : s78.reg 29 = 1#64 <<< (i%8) := by simp (config := {decide := true}) only [s78,s74,h.node,h.ptc,h.validator,h.payload,h.data,h.yes,h.ix,h.total,h.out,h.bitIx,h.value,h.ptr,h.neg,putOther,putSelf]
  have neg : s78.reg 31 = ~~~(1#64 <<< (i%8)) := by simp (config := {decide := true}) only [s78,s74,h.node,h.ptc,h.validator,h.payload,h.data,h.yes,h.ix,h.total,h.out,h.bitIx,h.value,h.ptr,h.neg,putOther,putSelf]
  refine ⟨_,_,transfer vals ht rfl ptr bitIx value neg,?_,fun l tail => f70.pre (f74.pre (f78.pre (tail)))⟩
  exact hc

theorem prepare1 (he : Entry m a) (ha : admitted e m a) (hi : i < size a)
    {s82 : CPU} {u82 : SailMachine} (h : Bits e m a i n (off a.preset 82) u82 s82) :
    ∃ w t, Bits e m a i n (off a.preset 94) w t ∧ t.mem = s82.mem ∧
      t.reg 30 = ((t.mem (addr (loc a 1 i))).zeroExtend 64 &&& ~~~(1#64 <<< (i%8))) ∧
      t.reg 16 = (if (0#64).toNat < (addr (present m a)).toNat then 1#64 else 0#64) ∧
      ∀ l, Runs e m a w t l → Runs e m a u82 s82 ([rb e (off a.preset 82) (loc a 1 i),quiet e (off a.preset 86),quiet e (off a.preset 90)] ++ l) := by
  have H82 := h.atPC
  obtain ⟨u86,f82,H86⟩ := loadByte he ha hi (k := 1) (by decide) H82 h.ptr
    (by cases a.preset <;> decide) (by cases a.preset <;> decide)
    (by cases a.preset <;> decide) (decode82 _ _ H82.board)
  let s86 := cpuPut (cpuAdvance s82 4) 30 ((s82.mem (addr (loc a 1 i))).zeroExtend 64)
  obtain ⟨u90,f86,H90⟩ := setReg (s := s86) H86 (by cases a.preset <;> decide)
    (by cases a.preset <;> decide) (i86) (by cases a.preset <;> decide) (decode86 _ _ H86.board)
    (retire86 _ _ H86.agree H86.board) rfl 30 (s86.reg 30 &&& s86.reg 31) (by decide) (rfl)
    (ev := quiet e (off a.preset 86)) (Event.mk.injEq .. |>.mpr ⟨H86.pc,H86.sp,rfl,rfl⟩)
  let s90 := cpuPut (cpuAdvance s86 4) 30 (s86.reg 30 &&& s86.reg 31)
  obtain ⟨u94,f90,H94⟩ := setReg (s := s90) H90 (by cases a.preset <;> decide)
    (by cases a.preset <;> decide) (i90) (by cases a.preset <;> decide) (decode90 _ _ H90.board)
    (retire90 _ _ H90.agree H90.board) rfl 16 (if (0#64).toNat < (s90.reg 13).toNat then 1#64 else 0#64) (by decide) (rfl)
    (ev := quiet e (off a.preset 90)) (Event.mk.injEq .. |>.mpr ⟨H90.pc,H90.sp,rfl,rfl⟩)
  let s94 := cpuPut (cpuAdvance s90 4) 16 (if (0#64).toNat < (s90.reg 13).toNat then 1#64 else 0#64)
  refine ⟨_,s94,⟨?_,H94,?_,?_,?_,?_⟩,rfl,?_,?_,fun l tail => f82.pre (f86.pre (f90.pre (tail)))⟩
  · constructor <;> simp (config := {decide := true}) only [s94,s90,s86,h.node,h.ptc,h.validator,h.payload,h.data,h.yes,h.ix,h.total,h.out,h.bitIx,h.value,h.ptr,h.neg,putOther,putSelf]
  all_goals simp (config := {decide := true}) only [s94,s90,s86,h.node,h.ptc,h.validator,h.payload,h.data,h.yes,h.ix,h.total,h.out,h.bitIx,h.value,h.ptr,h.neg,putOther,putSelf] <;> rfl

theorem field1 (he : Entry m a) (ha : admitted e m a) (hi : i < size a)
    {s82 : CPU} {u82 : SailMachine} (h0 : Bits e m a i n (off a.preset 82) u82 s82) :
    ∃ w t, Bits e m a i n (off a.preset 106) w t ∧ Changed a 1 i (decide (present m a ≠ 0)) s82.mem t.mem ∧
      ∀ l, Runs e m a w t l → Runs e m a u82 s82 ([rb e (off a.preset 82) (loc a 1 i),quiet e (off a.preset 86),quiet e (off a.preset 90),
        quiet e (off a.preset 94),quiet e (off a.preset 98),wb e (off a.preset 102) (loc a 1 i)] ++ l) := by
  obtain ⟨u94,s94,h,mem,raw,flag,pre⟩ := prepare1 he ha hi h0
  have H94 := h.atPC
  obtain ⟨u98,f94,H98⟩ := setReg (s := s94) H94 (by cases a.preset <;> decide)
    (by cases a.preset <;> decide) (i94) (by cases a.preset <;> decide) (decode94 _ _ H94.board)
    (retire94 _ _ H94.agree H94.board) rfl 16 (s94.reg 16 <<< ((s94.reg 28).toNat % 64)) (by decide) (rfl)
    (ev := quiet e (off a.preset 94)) (Event.mk.injEq .. |>.mpr ⟨H94.pc,H94.sp,rfl,rfl⟩)
  let s98 := cpuPut (cpuAdvance s94 4) 16 (s94.reg 16 <<< ((s94.reg 28).toNat % 64))
  obtain ⟨u102,f98,H102⟩ := setReg (s := s98) H98 (by cases a.preset <;> decide)
    (by cases a.preset <;> decide) (i98) (by cases a.preset <;> decide) (decode98 _ _ H98.board)
    (retire98 _ _ H98.agree H98.board) rfl 30 (s98.reg 30 ||| s98.reg 16) (by decide) (rfl)
    (ev := quiet e (off a.preset 98)) (Event.mk.injEq .. |>.mpr ⟨H98.pc,H98.sp,rfl,rfl⟩)
  let s102 := cpuPut (cpuAdvance s98 4) 30 (s98.reg 30 ||| s98.reg 16)
  have ptr : s102.reg 7 = addr (a.node + i/8) := by simp (config := {decide := true}) only [s102,s98,raw,flag,h.node,h.ptc,h.validator,h.payload,h.data,h.yes,h.ix,h.total,h.out,h.bitIx,h.value,h.ptr,h.neg,putOther,putSelf]
  have val : (s102.reg 30).setWidth 8 = replace (decide (present m a ≠ 0)) i (s102.mem (addr (loc a 1 i))) := by
    simp (config := {decide := true}) only [s102,s98,raw,flag,h.node,h.ptc,h.validator,h.payload,h.data,h.yes,h.ix,h.total,h.out,h.bitIx,h.value,h.ptr,h.neg,putOther,putSelf]
    rw [show (addr (i%8)).toNat = i%8 % 2^64 from BitVec.toNat_ofNat ..,Nat.mod_eq_of_lt (by omega : i%8 < 2^64),Nat.mod_eq_of_lt (by omega : i%8 < 64)]
    exact overwrite _ _ (present m a) (GetBalanceAfterWithdrawals.u64At_lt _ _)
  obtain ⟨u106,f102,ht,hc⟩ := storeByte he ha hi (k := 1) (by decide) H102 ptr (decide (present m a ≠ 0)) val
    (by cases a.preset <;> decide) (by cases a.preset <;> decide)
    (by cases a.preset <;> decide) (decode102 _ _ H102.board)
  have vals : Values m a i n s102 := by constructor <;> simp (config := {decide := true}) only [s102,s98,raw,flag,h.node,h.ptc,h.validator,h.payload,h.data,h.yes,h.ix,h.total,h.out,h.bitIx,h.value,h.ptr,h.neg,putOther,putSelf]
  have bitIx : s102.reg 28 = addr (i%8) := by simp (config := {decide := true}) only [s102,s98,raw,flag,h.node,h.ptc,h.validator,h.payload,h.data,h.yes,h.ix,h.total,h.out,h.bitIx,h.value,h.ptr,h.neg,putOther,putSelf]
  have value : s102.reg 29 = 1#64 <<< (i%8) := by simp (config := {decide := true}) only [s102,s98,raw,flag,h.node,h.ptc,h.validator,h.payload,h.data,h.yes,h.ix,h.total,h.out,h.bitIx,h.value,h.ptr,h.neg,putOther,putSelf]
  have neg : s102.reg 31 = ~~~(1#64 <<< (i%8)) := by simp (config := {decide := true}) only [s102,s98,raw,flag,h.node,h.ptc,h.validator,h.payload,h.data,h.yes,h.ix,h.total,h.out,h.bitIx,h.value,h.ptr,h.neg,putOther,putSelf]
  refine ⟨_,_,transfer vals ht rfl ptr bitIx value neg,?_,fun l tail => pre _ (f94.pre (f98.pre (f102.pre (tail))))⟩
  rw [← mem];exact hc

theorem prepare3 (he : Entry m a) (ha : admitted e m a) (hi : i < size a)
    {s106 : CPU} {u106 : SailMachine} (h : Bits e m a i n (off a.preset 106) u106 s106) :
    ∃ w t, Bits e m a i n (off a.preset 118) w t ∧ t.mem = s106.mem ∧
      t.reg 30 = ((t.mem (addr (loc a 3 i))).zeroExtend 64 &&& ~~~(1#64 <<< (i%8))) ∧
      t.reg 16 = (if (0#64).toNat < (addr (available m a)).toNat then 1#64 else 0#64) ∧
      ∀ l, Runs e m a w t l → Runs e m a u106 s106 ([rb e (off a.preset 106) (loc a 3 i),quiet e (off a.preset 110),quiet e (off a.preset 114)] ++ l) := by
  have H106 := h.atPC
  obtain ⟨u110,f106,H110⟩ := loadByte he ha hi (k := 3) (by decide) H106 h.ptr
    (by cases a.preset <;> decide) (by cases a.preset <;> decide)
    (by cases a.preset <;> decide) (decode106 _ _ H106.board)
  let s110 := cpuPut (cpuAdvance s106 4) 30 ((s106.mem (addr (loc a 3 i))).zeroExtend 64)
  obtain ⟨u114,f110,H114⟩ := setReg (s := s110) H110 (by cases a.preset <;> decide)
    (by cases a.preset <;> decide) (i110) (by cases a.preset <;> decide) (decode110 _ _ H110.board)
    (retire86 _ _ H110.agree H110.board) rfl 30 (s110.reg 30 &&& s110.reg 31) (by decide) (rfl)
    (ev := quiet e (off a.preset 110)) (Event.mk.injEq .. |>.mpr ⟨H110.pc,H110.sp,rfl,rfl⟩)
  let s114 := cpuPut (cpuAdvance s110 4) 30 (s110.reg 30 &&& s110.reg 31)
  obtain ⟨u118,f114,H118⟩ := setReg (s := s114) H114 (by cases a.preset <;> decide)
    (by cases a.preset <;> decide) (i114) (by cases a.preset <;> decide) (decode114 _ _ H114.board)
    (retire114 _ _ H114.agree H114.board) rfl 16 (if (0#64).toNat < (s114.reg 14).toNat then 1#64 else 0#64) (by decide) (rfl)
    (ev := quiet e (off a.preset 114)) (Event.mk.injEq .. |>.mpr ⟨H114.pc,H114.sp,rfl,rfl⟩)
  let s118 := cpuPut (cpuAdvance s114 4) 16 (if (0#64).toNat < (s114.reg 14).toNat then 1#64 else 0#64)
  refine ⟨_,s118,⟨?_,H118,?_,?_,?_,?_⟩,rfl,?_,?_,fun l tail => f106.pre (f110.pre (f114.pre (tail)))⟩
  · constructor <;> simp (config := {decide := true}) only [s118,s114,s110,h.node,h.ptc,h.validator,h.payload,h.data,h.yes,h.ix,h.total,h.out,h.bitIx,h.value,h.ptr,h.neg,putOther,putSelf]
  all_goals simp (config := {decide := true}) only [s118,s114,s110,h.node,h.ptc,h.validator,h.payload,h.data,h.yes,h.ix,h.total,h.out,h.bitIx,h.value,h.ptr,h.neg,putOther,putSelf] <;> rfl

theorem field3 (he : Entry m a) (ha : admitted e m a) (hi : i < size a)
    {s106 : CPU} {u106 : SailMachine} (h0 : Bits e m a i n (off a.preset 106) u106 s106) :
    ∃ w t, Bits e m a i n (off a.preset 130) w t ∧ Changed a 3 i (decide (available m a ≠ 0)) s106.mem t.mem ∧
      ∀ l, Runs e m a w t l → Runs e m a u106 s106 ([rb e (off a.preset 106) (loc a 3 i),quiet e (off a.preset 110),quiet e (off a.preset 114),
        quiet e (off a.preset 118),quiet e (off a.preset 122),wb e (off a.preset 126) (loc a 3 i)] ++ l) := by
  obtain ⟨u118,s118,h,mem,raw,flag,pre⟩ := prepare3 he ha hi h0
  have H118 := h.atPC
  obtain ⟨u122,f118,H122⟩ := setReg (s := s118) H118 (by cases a.preset <;> decide)
    (by cases a.preset <;> decide) (i118) (by cases a.preset <;> decide) (decode118 _ _ H118.board)
    (retire94 _ _ H118.agree H118.board) rfl 16 (s118.reg 16 <<< ((s118.reg 28).toNat % 64)) (by decide) (rfl)
    (ev := quiet e (off a.preset 118)) (Event.mk.injEq .. |>.mpr ⟨H118.pc,H118.sp,rfl,rfl⟩)
  let s122 := cpuPut (cpuAdvance s118 4) 16 (s118.reg 16 <<< ((s118.reg 28).toNat % 64))
  obtain ⟨u126,f122,H126⟩ := setReg (s := s122) H122 (by cases a.preset <;> decide)
    (by cases a.preset <;> decide) (i122) (by cases a.preset <;> decide) (decode122 _ _ H122.board)
    (retire98 _ _ H122.agree H122.board) rfl 30 (s122.reg 30 ||| s122.reg 16) (by decide) (rfl)
    (ev := quiet e (off a.preset 122)) (Event.mk.injEq .. |>.mpr ⟨H122.pc,H122.sp,rfl,rfl⟩)
  let s126 := cpuPut (cpuAdvance s122 4) 30 (s122.reg 30 ||| s122.reg 16)
  have ptr : s126.reg 7 = addr (a.node + i/8) := by simp (config := {decide := true}) only [s126,s122,raw,flag,h.node,h.ptc,h.validator,h.payload,h.data,h.yes,h.ix,h.total,h.out,h.bitIx,h.value,h.ptr,h.neg,putOther,putSelf]
  have val : (s126.reg 30).setWidth 8 = replace (decide (available m a ≠ 0)) i (s126.mem (addr (loc a 3 i))) := by
    simp (config := {decide := true}) only [s126,s122,raw,flag,h.node,h.ptc,h.validator,h.payload,h.data,h.yes,h.ix,h.total,h.out,h.bitIx,h.value,h.ptr,h.neg,putOther,putSelf]
    rw [show (addr (i%8)).toNat = i%8 % 2^64 from BitVec.toNat_ofNat ..,Nat.mod_eq_of_lt (by omega : i%8 < 2^64),Nat.mod_eq_of_lt (by omega : i%8 < 64)]
    exact overwrite _ _ (available m a) (GetBalanceAfterWithdrawals.u64At_lt _ _)
  obtain ⟨u130,f126,ht,hc⟩ := storeByte he ha hi (k := 3) (by decide) H126 ptr (decide (available m a ≠ 0)) val
    (by cases a.preset <;> decide) (by cases a.preset <;> decide)
    (by cases a.preset <;> decide) (decode126 _ _ H126.board)
  have vals : Values m a i n s126 := by constructor <;> simp (config := {decide := true}) only [s126,s122,raw,flag,h.node,h.ptc,h.validator,h.payload,h.data,h.yes,h.ix,h.total,h.out,h.bitIx,h.value,h.ptr,h.neg,putOther,putSelf]
  have bitIx : s126.reg 28 = addr (i%8) := by simp (config := {decide := true}) only [s126,s122,raw,flag,h.node,h.ptc,h.validator,h.payload,h.data,h.yes,h.ix,h.total,h.out,h.bitIx,h.value,h.ptr,h.neg,putOther,putSelf]
  have value : s126.reg 29 = 1#64 <<< (i%8) := by simp (config := {decide := true}) only [s126,s122,raw,flag,h.node,h.ptc,h.validator,h.payload,h.data,h.yes,h.ix,h.total,h.out,h.bitIx,h.value,h.ptr,h.neg,putOther,putSelf]
  have neg : s126.reg 31 = ~~~(1#64 <<< (i%8)) := by simp (config := {decide := true}) only [s126,s122,raw,flag,h.node,h.ptc,h.validator,h.payload,h.data,h.yes,h.ix,h.total,h.out,h.bitIx,h.value,h.ptr,h.neg,putOther,putSelf]
  refine ⟨_,_,transfer vals ht rfl ptr bitIx value neg,?_,fun l tail => pre _ (f118.pre (f122.pre (f126.pre (tail))))⟩
  rw [← mem];exact hc

end Lantern.Proofs.RISCV64.PtcVote
