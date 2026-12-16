import LanternProofs.RISCV64.SeenSuperset.Words

noncomputable section
namespace Lantern.Proofs.RISCV64.SeenSuperset

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.SeenSuperset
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

theorem test (he : Entry m a) (hi : i ≤ count m a) (b : Row e a m i 10 u s) :
    ∃ v t, Row e a m i (if i = count m a then 166 else 14) v t ∧ Fragment e u s v t (quiet e 10) := by
  let dest := if i = count m a then 166 else 14
  have H := b.live
  have cpu : cpuStep s i10 = {s with pc := pcAt e dest} := by
    have := he.bounds
    have eq : s.reg 6 = s.reg 0 ↔ i = count m a := by
      rw [b.rem,show s.reg 0 = 0#64 by rfl,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      change count m a - i = 0 ↔ _
      omega
    change (if decide (s.reg 6 = s.reg 0) then {s with pc := s.pc + 156} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,eq,dest]
    split
    · rw [H.pc,pcAt,BitVec.add_assoc];rfl
    · change {s with pc := (cpuAdvance s 4).pc} = _
      rw [advanceAt (s := s) H.pc];rfl
  obtain ⟨v,f,rdy⟩ := branch H (by decide) (by cases a.preset <;> decide)
    i10 (by cases a.preset <;> decide) (decode10 _ _ H.board)
    (retire10 _ _ H.agree H.board (H.even (by decide)
      (by cases a.preset <;> decide))) rfl dest cpu rfl
  exact ⟨_,_,⟨rdy,b.mem,b.ptr,b.rem,b.sel,b.root,b.bits,b.out⟩,f⟩

structure ByteRow (e : Env) (a : Args) (m : Lantern.Reference.Memory)
    (i j k : Nat) (u : SailMachine) (s : CPU) : Prop extends Row e a m i k u s where
  lim : s.reg 7 = addr (span a)
  num : s.reg 28 = addr j

def spanLog (e : Env) (a : Args) := [readLog e 110 (a.selector+24),quiet e 114,quiet e 116,quiet e 120]

theorem prepareSpan (he : Entry m a) (ha : admitted e m a) (hi : i < count m a)
    (hm : Matches m a i) {u110 : SailMachine} {s110 : CPU} (b : Row e a m i 110 u110 s110) :
    ∃ v t, ByteRow e a m i 0 122 v t ∧
      ∀ l, Runs e m a v t l → Runs e m a u110 s110 (spanLog e a ++ l) := by
  have H := b.live
  obtain ⟨u114,f110,H114⟩ := read ha H (by decide) (by cases a.preset <;> decide) 11 a.selector 32 24
    (u64At m (a.selector+24)) (by rw [b.mem]) he.selFit (by have := he.selAlign;omega)
    ha.2.2.2.1 (fun _ q => Or.inr (Or.inl q)) 7 (by decide) 24
    (by rw [b.sel];unfold addr;rw [BitVec.ofNat_add];rfl)
    (by decide) (by cases a.preset <;> decide) (decode110 _ _ H.board)
  let s114 := cpuPut (cpuAdvance s110 4) 7 (addr (u64At m (a.selector+24)))
  obtain ⟨u116,f114,H116⟩ := setShort (s := s114) H114 (by decide)
    (by cases a.preset <;> decide) i114 (by cases a.preset <;> decide) (decode114 _ _ H114.board)
    (retire114 _ _ H114.agree H114.board) rfl 7 (s114.reg 7 + 7) (by decide) (rfl)
    (ev := quiet e 114) (Event.mk.injEq .. |>.mpr ⟨H114.pc,H114.sp,rfl,rfl⟩)
  let s116 := cpuPut (cpuAdvance s114 2) 7 (s114.reg 7 + 7)
  obtain ⟨u120,f116,H120⟩ := setReg (s := s116) H116 (by decide)
    (by cases a.preset <;> decide) i116 (by cases a.preset <;> decide) (decode116 _ _ H116.board)
    (retireSrl _ _ H116.agree H116.board _ _ _) rfl 7 (s116.reg 7 >>> (3 : Nat)) (by decide) (rfl)
    (ev := quiet e 116) (Event.mk.injEq .. |>.mpr ⟨H116.pc,H116.sp,rfl,rfl⟩)
  let s120 := cpuPut (cpuAdvance s116 4) 7 (s116.reg 7 >>> (3 : Nat))
  obtain ⟨u122,f120,H122⟩ := setShort (s := s120) H120 (by decide)
    (by cases a.preset <;> decide) i120 (by cases a.preset <;> decide) (decode120 _ _ H120.board)
    (retire120 _ _ H120.agree H120.board) rfl 28 (addr 0) (by decide) (rfl)
    (ev := quiet e 120) (Event.mk.injEq .. |>.mpr ⟨H120.pc,H120.sp,rfl,rfl⟩)
  let s122 := cpuPut (cpuAdvance s120 2) 28 (addr 0)

  refine ⟨_,_,⟨⟨H122,b.mem,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩,fun _ run => f110.pre (f114.pre (f116.pre (f120.pre run)))⟩
  all_goals simp (config := {decide := true}) only [s122,s120,s116,s114,putOther,putSelf,
    he.spanEq hi hm,b.ptr,b.rem,b.sel,b.root,b.bits,b.out]

theorem testByte (he : Entry m a) (hn : n < count m a) (hm : Matches m a n) (hi : i ≤ (span a))
    (b : ByteRow e a m n i 122 u s) :
    let dest := if i < (span a) then 126 else 174
    ∃ v t, ByteRow e a m n i dest v t ∧ Fragment e u s v t (quiet e 122) := by
  intro dest
  have H := b.live
  have cpu : cpuStep s i122 = {s with pc := pcAt e dest} := by
    have := he.limit hn hm
    change (if decide ((s.reg 7).toNat ≤ (s.reg 28).toNat) then {s with pc := s.pc + 52} else cpuAdvance s 4) = _
    rw [b.lim,b.num]
    simp only [decide_eq_true_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64),
      Nat.mod_eq_of_lt (by omega : (span a) < 2^64),← Nat.not_lt,ite_not]
    unfold dest
    split
    · change {s with pc := (cpuAdvance s 4).pc} = _
      rw [advanceAt (s := s) H.pc];rfl
    · rw [H.pc,pcAt,BitVec.add_assoc];rfl
  obtain ⟨v,f,rdy⟩ := branch H (by decide) (by cases a.preset <;> decide)
    i122 (by cases a.preset <;> decide) (decode122 _ _ H.board)
    (retireBgeu _ _ H.agree H.board 28 7 52 (by decide) (H.even (by decide)
      (by cases a.preset <;> decide))) rfl dest cpu rfl
  exact ⟨_,_,⟨⟨rdy,b.mem,b.ptr,b.rem,b.sel,b.root,b.bits,b.out⟩,b.lim,b.num⟩,f⟩

end Lantern.Proofs.RISCV64.SeenSuperset
