import LanternProofs.RISCV64.PtcVote.Body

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

theorem setLimit (h : Ready e p 14 u s) :
    ∃ v t, Ready e p (off p 16) v t ∧ t.reg 7 = addr (limit p) ∧
      (∀ r, r ≠ 7 → t.reg r = s.reg r) ∧ t.mem = s.mem ∧ Fragment e u s v t (quiet e 14) := by
  cases p
  case minimal =>
    obtain ⟨v,f,rdy⟩ := setShort h (by decide) (by decide) _ (by decide) (decode14minimal _ h.board)
      (retire14 _ _ h.agree h.board) rfl 7 (addr 16) (by decide) rfl
      (ev := quiet e 14) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
    exact ⟨v,_,rdy,putSelf _ _ _ _ (by decide),fun _ ne => putOther _ _ _ _ _ ne,rfl,f⟩
  case mainnet =>
    obtain ⟨v,f,rdy⟩ := setReg h (by decide) (by decide) _ (by decide) (decode14mainnet _ h.board)
      (retireAddi _ _ h.agree h.board 7 0 512) rfl 7 (addr 512) (by decide) rfl
      (ev := quiet e 14) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
    exact ⟨v,_,rdy,putSelf _ _ _ _ (by decide),fun _ ne => putOther _ _ _ _ _ ne,rfl,f⟩

theorem compareLimit (hi : i ≤ size a)
    (h : Row e m a i n (off a.preset 16) u s) (z : s.reg 7 = addr (size a)) :
    let dest := if i < size a then off a.preset 20 else off a.preset 134
    ∃ v t, Row e m a i n dest v t ∧ Fragment e u s v t (quiet e (off a.preset 16)) := by
  intro dest
  have H := h.atPC
  have cpu : cpuStep s i16 = {s with pc := pcAt e dest} := by
    have := sizes a
    change (if decide ((s.reg 7).toNat ≤ (s.reg 5).toNat) then {s with pc := s.pc + 118} else cpuAdvance s 4) = _
    rw [z,h.ix]
    simp only [decide_eq_true_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64),
      Nat.mod_eq_of_lt (by omega : size a < 2^64),← Nat.not_lt,ite_not]
    unfold dest
    split
    · change {s with pc := (cpuAdvance s 4).pc} = _
      rw [advanceAt (s := s) H.pc];rfl
    · rw [H.pc,pcAt,BitVec.add_assoc];cases a.preset <;> rfl
  obtain ⟨v,f16,rdy⟩ := branch H (by cases a.preset <;> decide) (by cases a.preset <;> decide)
    i16 (by cases a.preset <;> decide) (decode16 _ _ H.board)
    (retireBgeu _ _ H.agree H.board 5 7 118 (by decide) (H.even (by cases a.preset <;> decide)
      (by cases a.preset <;> decide))) rfl dest cpu rfl
  exact ⟨_,_,moved h.toValues rdy h.done rfl rfl,f16⟩

theorem head (hi : i ≤ size a) (h : Row e m a i n 14 u s) :
    ∃ w t, Row e m a i n (if i < size a then off a.preset 20 else off a.preset 134) w t ∧
      ∀ l, Runs e m a w t l → Runs e m a u s (quiet e 14 :: quiet e (off a.preset 16) :: l) := by
  obtain ⟨v,t,rdy,z,regs,mem,f14⟩ := setLimit h.atPC
  rw [sizeLimit] at z
  have h16 : Row e m a i n (off a.preset 16) v t := by
    refine ⟨?_,rdy,by rw [mem];exact h.done⟩
    constructor <;> simp (config := {decide := true}) only [regs,h.node,h.ptc,h.validator,h.payload,h.data,h.yes,h.ix,h.total,h.out]
  obtain ⟨w,b,hb,f16⟩ := compareLimit hi h16 z
  exact ⟨w,b,hb,fun _ tail => f14.pre (f16.pre tail)⟩

end Lantern.Proofs.RISCV64.PtcVote
