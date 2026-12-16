import LanternProofs.RISCV64.PtcVote.Hit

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

set_option maxHeartbeats 1400000

theorem fetchMember (he : Entry m a) (ha : admitted e m a) (hi : i < size a)
    {s20 : CPU} {u20 : SailMachine} (h : Row e m a i n (off a.preset 20) u20 s20) :
    ∃ w t, Row e m a i n (off a.preset 30) w t ∧ t.reg 7 = addr (member m a i) ∧
      ∀ l, Runs e m a w t l → Runs e m a u20 s20
        (quiet e (off a.preset 20) :: quiet e (off a.preset 24) ::
          readLog e (off a.preset 26) (a.ptc + i*8) :: l) := by
  have H20 := h.atPC
  obtain ⟨u24,f20,H24⟩ := setReg (s := s20) H20 (by cases a.preset <;> decide)
    (by cases a.preset <;> decide) (i20) (by cases a.preset <;> decide) (decode20 _ _ H20.board)
    (retireSll _ _ H20.agree H20.board _ _ _) rfl 7 (addr (i*8)) (by decide) (by
      change cpuPut (cpuAdvance s20 4) 7 (s20.reg 5 <<< (3 : Nat)) = _
      rw [h.ix,BitVec.shiftLeft_eq_mul_twoPow];unfold addr; rw [BitVec.ofNat_mul];rfl)
    (ev := quiet e (off a.preset 20)) (Event.mk.injEq .. |>.mpr ⟨H20.pc,H20.sp,rfl,rfl⟩)
  let s24 := cpuPut (cpuAdvance s20 4) 7 (addr (i*8))
  obtain ⟨u26,f24,H26⟩ := setShort (s := s24) H24 (by cases a.preset <;> decide)
    (by cases a.preset <;> decide) (i24) (by cases a.preset <;> decide) (decode24 _ _ H24.board)
    (retire24 _ _ H24.agree H24.board) rfl 7 (addr (a.ptc + i*8)) (by decide) (by
      change cpuPut (cpuAdvance s24 2) 7 (s24.reg 7 + s24.reg 11) = _
      rw [show s24.reg 7 = addr (i*8) by simp (config := {decide := true}) only [s24,h.node,h.ptc,h.validator,h.payload,h.data,h.yes,h.ix,h.total,h.out,putOther,putSelf] <;> rfl,show s24.reg 11 = addr a.ptc by simp (config := {decide := true}) only [s24,h.node,h.ptc,h.validator,h.payload,h.data,h.yes,h.ix,h.total,h.out,putOther,putSelf] <;> rfl,BitVec.add_comm,← BitVec.ofNat_add])
    (ev := quiet e (off a.preset 24)) (Event.mk.injEq .. |>.mpr ⟨H24.pc,H24.sp,rfl,rfl⟩)
  let s26 := cpuPut (cpuAdvance s24 2) 7 (addr (a.ptc + i*8))

  have ptr : s26.reg 7 + (0#12).signExtend 64 = addr (a.ptc + i*8) := by
    rw [show s26.reg 7 = addr (a.ptc + i*8) by simp (config := {decide := true}) only [s26,s24,h.node,h.ptc,h.validator,h.payload,h.data,h.yes,h.ix,h.total,h.out,putOther,putSelf] <;> rfl];exact BitVec.add_zero _
  have val : u64At s26.mem (a.ptc + i*8) = member m a i := memberAt he hi (Progress.inputs he h.done)
  obtain ⟨u30,f26,H30⟩ := read ha H26 (by cases a.preset <;> decide)
    (by cases a.preset <;> decide) 7 a.ptc (size a * 8) (i*8) (member m a i) val he.ptcFit
    (by have := he.ptcAligned;omega) ha.2.2.2.1 (fun _ hq => .inl (.inl hq)) 7 (by omega) 0 ptr
    (by decide) (by cases a.preset <;> decide) (decode26 _ _ H26.board)
  let s30 := cpuPut (cpuAdvance s26 4) 7 (addr (member m a i))
  refine ⟨u30,s30,⟨?_,H30,h.done⟩,putSelf _ _ _ _ (by decide),fun _ tail => f20.pre (f24.pre (f26.pre tail))⟩
  constructor <;> simp (config := {decide := true}) only [s30,s26,s24,h.node,h.ptc,h.validator,h.payload,h.data,h.yes,h.ix,h.total,h.out,putOther,putSelf]

end Lantern.Proofs.RISCV64.PtcVote
