import LanternProofs.RISCV64.SeenAddBits.Store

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
private theorem mod2_add_even {a b : Addr} (ha : a.toNat % 2 = 0) (hb : b.toNat % 2 = 0) :
    (a + b).toNat % 2 = 0 := by
  rw [BitVec.toNat_add]
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64)]
  omega

private theorem access0_of_mod2 {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have hb : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
    simp [h]
  exact congrArg BitVec.ofBool hb


def tailLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) :=
  [quiet e 116,wb e 120 (dest m a+64 + i),quiet e 124,quiet e 126]

theorem advance (he : Entry m a) (ha : admitted e m a) (hi : i < 256)
    {s116 : CPU} {u116 : SailMachine} (b : Cursor e m a i 116 u116 s116)
    (val : (s116.reg 28).setWidth 8 = payload m a i) :
    ∃ v t, Cursor e m a (i+1) (if i+1 < 256 then 102 else 130) v t ∧
      ∀ l, Runs e m a v t l → Runs e m a u116 s116 (tailLog e m a i ++ l) := by
  have H116 := b.live
  obtain ⟨u120,f116,H120⟩ := setReg (s := s116) H116 (by decide)
    (by cases a.preset <;> decide) i116 (by cases a.preset <;> decide) (decode116 _ _ H116.board)
    (retire116 _ _ H116.agree H116.board) rfl 29 (s116.reg 5 + s116.reg 6) (by decide) (rfl)
    (ev := quiet e 116) (Event.mk.injEq .. |>.mpr ⟨H116.pc,H116.sp,rfl,rfl⟩)
  let s120 := cpuPut (cpuAdvance s116 4) 29 (s116.reg 5 + s116.reg 6)

  have ptr : s120.reg 29 + (64#12).signExtend 64 = addr (dest m a+64 + i) := by
    simp (config := {decide := true}) only [s120,putSelf,b.ptr,b.num]
    rw [BitVec.add_assoc,BitVec.add_comm (addr i),← BitVec.add_assoc]
    unfold addr;rw [BitVec.ofNat_add,BitVec.ofNat_add];rfl
  have x : s120.reg 28 = s116.reg 28 := by simp (config := {decide := true}) only [s120,putOther]
  obtain ⟨u124,f120,H124,post⟩ := storeByte he ha hi H120 ptr b.progress (by rw [x];exact val)
  let s124 := {cpuAdvance s120 4 with mem := writeMem1 s120.mem (addr (dest m a+64 + i)) ((s120.reg 28).setWidth 8)}
  have num : s124.reg 6 = addr i := by
    change s120.reg 6 = _
    simp (config := {decide := true}) only [s120,putOther,b.num]
  obtain ⟨u126,f124,H126⟩ := setShort (s := s124) H124 (by decide)
    (by cases a.preset <;> decide) i124 (by cases a.preset <;> decide) (decode124 _ _ H124.board)
    (retire124 _ _ H124.agree H124.board) rfl 6 (addr (i+1)) (by decide) (by change cpuPut (cpuAdvance s124 2) 6 (s124.reg 6+1) = _;rw [num];unfold addr;rw [BitVec.ofNat_add];rfl)
    (ev := quiet e 124) (Event.mk.injEq .. |>.mpr ⟨H124.pc,H124.sp,rfl,rfl⟩)
  let s126 := cpuPut (cpuAdvance s124 2) 6 (addr (i+1))

  let k := if i+1 < 256 then 102 else 130
  have cpu : cpuStep s126 i126 = {s126 with pc := pcAt e k} := by
    have n : s126.reg 6 = addr (i+1) := by simp (config := {decide := true}) only [s126,putSelf]
    have z : s126.reg 30 = 256 := by
      rw [putOther _ _ _ _ _ (by decide)]
      change s120.reg 30 = _
      simp (config := {decide := true}) only [s120,putOther,b.last]
    change (if decide ((s126.reg 6).toNat < (s126.reg 30).toNat) then
      {s126 with pc := s126.pc + (-24)} else cpuAdvance s126 4) = _
    rw [n,z,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i+1 < 2^64)]
    simp only [decide_eq_true_eq,show (256 : Addr).toNat = 256 by decide]
    unfold k
    split
    · rw [H126.pc,pcAt,BitVec.add_assoc];rfl
    · change {s126 with pc := (cpuAdvance s126 4).pc} = _
      rw [advanceAt (s := s126) H126.pc];rfl
  obtain ⟨v,f,rdy⟩ := branch H126 (by decide) (by cases a.preset <;> decide)
    i126 (by cases a.preset <;> decide) (decode126 _ _ H126.board)
    (retireBltu _ _ H126.agree H126.board 6 30 (-24) (access0_of_mod2 (mod2_add_even
      (H126.even (by decide) (by cases a.preset <;> decide)) (by decide)))) rfl k cpu rfl
  refine ⟨_,_,⟨rdy,post,?_,?_,?_,?_,?_⟩,fun _ run => f116.pre (f120.pre (f124.pre (f.pre run)))⟩
  all_goals change s126.reg _ = _;simp (config := {decide := true}) only [s126,putSelf,putOther]
  all_goals change s120.reg _ = _;simp (config := {decide := true}) only [s120,putOther,b.ptr,b.bits,b.lim,b.last]
theorem close (ha : admitted e m a) (h : Ready e a.preset 132 u s)
    (ok : Post m a (s.reg 10).toNat s.mem) :
    Runs e m a u s [quiet e 132] := by
  have even : (s.reg 1).toNat % 2 = 0 := by
    rw [h.unchanged 1 (by decide)];exact ha.2.1.raEven
  obtain ⟨v,rt,_,ag,sys⟩ := retireReturn u s h.agree h.board even
  have step := step16 h.agree h.board h.code _ (by cases a.preset <;> decide)
    (by cases a.preset <;> decide) h.pc (by cases a.preset <;> decide) i132
    (by cases a.preset <;> decide) (decode132 _ _ h.board) rt
  let final : Final := ⟨v,cpuStep s i132⟩
  have obs : (⟨s.pc,s.reg 2,accesses s i132,none⟩ : Event) = quiet e 132 := by
    rw [h.pc,h.sp];rfl
  refine ⟨final,?_,⟨?_,?_⟩,sys,ok⟩
  · rw [← obs]
    exact .last rfl step rfl ag
  · change s.reg 1 &&& ~~~(1#64) = e.cpu.reg 1
    rw [evenMask _ even,h.unchanged 1 (by decide)]
  · intro r hr
    apply h.unchanged
    obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hr
    exact avoid ⟨l,hl⟩



theorem exitRun (he : Entry m a) (ha : admitted e m a) {s130 : CPU} {u130 : SailMachine}
    (b : Cursor e m a 256 130 u130 s130) :
    Runs e m a u130 s130 [quiet e 130,quiet e 132] := by
  have H130 := b.live
  obtain ⟨u132,f130,H132⟩ := setShort (s := s130) H130 (by decide)
    (by cases a.preset <;> decide) i130 (by cases a.preset <;> decide) (decode130 _ _ H130.board)
    (retire130 _ _ H130.agree H130.board) rfl 10 (addr 0) (by decide) (rfl)
    (ev := quiet e 130) (Event.mk.injEq .. |>.mpr ⟨H130.pc,H130.sp,rfl,rfl⟩)
  let s132 := cpuPut (cpuAdvance s130 2) 10 (addr 0)

  apply f130.pre
  apply close ha H132
  rw [show s132.reg 10 = addr 0 by simp (config := {decide := true}) only [s132,putSelf]]
  exact b.progress.finish he

end Lantern.Proofs.RISCV64.SeenAddBits
