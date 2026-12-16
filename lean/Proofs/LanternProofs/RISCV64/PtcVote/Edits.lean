import LanternProofs.RISCV64.PtcVote.Fields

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

set_option maxHeartbeats 2000000
def edits (e : Env) (a : Args) (i : Nat) :=
  [quiet e (off a.preset 38),quiet e (off a.preset 42),quiet e (off a.preset 44),
        quiet e (off a.preset 48),quiet e (off a.preset 50),quiet e (off a.preset 54),
        rb e (off a.preset 58) (loc a 0 i),quiet e (off a.preset 62),wb e (off a.preset 66) (loc a 0 i),
        rb e (off a.preset 70) (loc a 2 i),quiet e (off a.preset 74),wb e (off a.preset 78) (loc a 2 i),
        rb e (off a.preset 82) (loc a 1 i),quiet e (off a.preset 86),quiet e (off a.preset 90),
        quiet e (off a.preset 94),quiet e (off a.preset 98),wb e (off a.preset 102) (loc a 1 i),
        rb e (off a.preset 106) (loc a 3 i),quiet e (off a.preset 110),quiet e (off a.preset 114),
        quiet e (off a.preset 118),quiet e (off a.preset 122),wb e (off a.preset 126) (loc a 3 i)]

theorem updateFields (he : Entry m a) (ha : admitted e m a) (hi : i < size a)
    {s38 : CPU} {u38 : SailMachine} (h : Row e m a i n (off a.preset 38) u38 s38)
    (same : member m a i = key m a) (yes : record m a ≠ 0) :
    ∃ w t, Values m a i n t ∧ Ready e a.preset (off a.preset 130) w t ∧ Progress m a t.mem (i+1) ∧
      ∀ l, Runs e m a w t l → Runs e m a u38 s38 (edits e a i ++ l) := by
  have H38 := h.atPC
  have := sizes a
  have ix : i < 2^64 := by omega
  obtain ⟨u42,f38,H42⟩ := setReg (s := s38) H38 (by cases a.preset <;> decide)
    (by cases a.preset <;> decide) (i38) (by cases a.preset <;> decide) (decode38 _ _ H38.board)
    (retireSrl _ _ H38.agree H38.board _ _ _) rfl 7 (addr (i/8)) (by decide) (by
      change cpuPut (cpuAdvance s38 4) 7 (s38.reg 5 >>> (3 : Nat)) = _
      rw [h.ix,octetIndex ix])
    (ev := quiet e (off a.preset 38)) (Event.mk.injEq .. |>.mpr ⟨H38.pc,H38.sp,rfl,rfl⟩)
  let s42 := cpuPut (cpuAdvance s38 4) 7 (addr (i/8))
  obtain ⟨u44,f42,H44⟩ := setShort (s := s42) H42 (by cases a.preset <;> decide)
    (by cases a.preset <;> decide) (i42) (by cases a.preset <;> decide) (decode42 _ _ H42.board)
    (retire42 _ _ H42.agree H42.board) rfl 7 (addr (a.node + i/8)) (by decide) (by
      change cpuPut (cpuAdvance s42 2) 7 (s42.reg 7 + s42.reg 10) = _
      rw [show s42.reg 7 = addr (i/8) by simp (config := {decide := true}) only [s42,h.node,h.ptc,h.validator,h.payload,h.data,h.yes,h.ix,h.total,h.out,putOther,putSelf] <;> rfl,show s42.reg 10 = addr a.node by simp (config := {decide := true}) only [s42,h.node,h.ptc,h.validator,h.payload,h.data,h.yes,h.ix,h.total,h.out,putOther,putSelf] <;> rfl,BitVec.add_comm,← BitVec.ofNat_add])
    (ev := quiet e (off a.preset 42)) (Event.mk.injEq .. |>.mpr ⟨H42.pc,H42.sp,rfl,rfl⟩)
  let s44 := cpuPut (cpuAdvance s42 2) 7 (addr (a.node + i/8))
  obtain ⟨u48,f44,H48⟩ := setReg (s := s44) H44 (by cases a.preset <;> decide)
    (by cases a.preset <;> decide) (i44) (by cases a.preset <;> decide) (decode44 _ _ H44.board)
    (retire44 _ _ H44.agree H44.board) rfl 28 (addr (i%8)) (by decide) (by
      change cpuPut (cpuAdvance s44 4) 28 (s44.reg 5 &&& 7) = _
      rw [show s44.reg 5 = addr i by simp (config := {decide := true}) only [s44,s42,h.node,h.ptc,h.validator,h.payload,h.data,h.yes,h.ix,h.total,h.out,putOther,putSelf] <;> rfl,bitIndex ix])
    (ev := quiet e (off a.preset 44)) (Event.mk.injEq .. |>.mpr ⟨H44.pc,H44.sp,rfl,rfl⟩)
  let s48 := cpuPut (cpuAdvance s44 4) 28 (addr (i%8))
  obtain ⟨u50,f48,H50⟩ := setShort (s := s48) H48 (by cases a.preset <;> decide)
    (by cases a.preset <;> decide) (i48) (by cases a.preset <;> decide) (decode48 _ _ H48.board)
    (retire48 _ _ H48.agree H48.board) rfl 29 (1#64) (by decide) (rfl)
    (ev := quiet e (off a.preset 48)) (Event.mk.injEq .. |>.mpr ⟨H48.pc,H48.sp,rfl,rfl⟩)
  let s50 := cpuPut (cpuAdvance s48 2) 29 (1#64)
  obtain ⟨u54,f50,H54⟩ := setReg (s := s50) H50 (by cases a.preset <;> decide)
    (by cases a.preset <;> decide) (i50) (by cases a.preset <;> decide) (decode50 _ _ H50.board)
    (retire50 _ _ H50.agree H50.board) rfl 29 (1#64 <<< (i%8)) (by decide) (by
      change cpuPut (cpuAdvance s50 4) 29 (s50.reg 29 <<< ((s50.reg 28).toNat % 64)) = _
      rw [show s50.reg 29 = 1#64 by simp (config := {decide := true}) only [s50,s48,h.node,h.ptc,h.validator,h.payload,h.data,h.yes,h.ix,h.total,h.out,putOther,putSelf] <;> rfl,show s50.reg 28 = addr (i%8) by simp (config := {decide := true}) only [s50,s48,h.node,h.ptc,h.validator,h.payload,h.data,h.yes,h.ix,h.total,h.out,putOther,putSelf] <;> rfl,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : i%8 < 2^64),Nat.mod_eq_of_lt (by omega : i%8 < 64)])
    (ev := quiet e (off a.preset 50)) (Event.mk.injEq .. |>.mpr ⟨H50.pc,H50.sp,rfl,rfl⟩)
  let s54 := cpuPut (cpuAdvance s50 4) 29 (1#64 <<< (i%8))
  obtain ⟨u58,f54,H58⟩ := setReg (s := s54) H54 (by cases a.preset <;> decide)
    (by cases a.preset <;> decide) (i54) (by cases a.preset <;> decide) (decode54 _ _ H54.board)
    (retire54 _ _ H54.agree H54.board) rfl 31 (~~~(1#64 <<< (i%8))) (by decide) (by
      change cpuPut (cpuAdvance s54 4) 31 (s54.reg 29 ^^^ BitVec.allOnes 64) = _
      rw [show s54.reg 29 = (1#64 <<< (i%8)) by simp (config := {decide := true}) only [s54,h.node,h.ptc,h.validator,h.payload,h.data,h.yes,h.ix,h.total,h.out,putOther,putSelf] <;> rfl,BitVec.xor_allOnes])
    (ev := quiet e (off a.preset 54)) (Event.mk.injEq .. |>.mpr ⟨H54.pc,H54.sp,rfl,rfl⟩)
  let s58 := cpuPut (cpuAdvance s54 4) 31 (~~~(1#64 <<< (i%8)))
  have h58 : Bits e m a i n (off a.preset 58) u58 s58 := by
    refine ⟨?_,H58,?_,?_,?_,?_⟩
    · constructor <;> simp (config := {decide := true}) only [s58,s54,s50,s48,s44,s42,h.node,h.ptc,h.validator,h.payload,h.data,h.yes,h.ix,h.total,h.out,putOther,putSelf]
    all_goals simp (config := {decide := true}) only [s58,s54,s50,s48,s44,s42,h.node,h.ptc,h.validator,h.payload,h.data,h.yes,h.ix,h.total,h.out,putOther,putSelf]
  obtain ⟨u70,s70,h70,w0,c0⟩ := field0 he ha hi h58
  obtain ⟨u82,s82,h82,w2,c2⟩ := field2 he ha hi h70
  obtain ⟨u106,s106,h106,w1,c1⟩ := field1 he ha hi h82
  obtain ⟨u130,s130,h130,w3,c3⟩ := field3 he ha hi h106
  refine ⟨u130,s130,h130.toValues,h130.atPC,Progress.applyVote he h.done hi same yes w0 w2 w1 w3,?_⟩
  intro l tail
  exact f38.pre (f42.pre (f44.pre (f48.pre (f50.pre (f54.pre (c0 _ (c2 _ (c1 _ (c3 _ tail)))))))))

end Lantern.Proofs.RISCV64.PtcVote
