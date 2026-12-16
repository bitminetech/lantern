import LanternProofs.RISCV64.SeenSuperset.Byte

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

def checkLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i j : Nat) :=
  [quiet e 126,rb e 130 (row m a i+64+j),quiet e 134,rb e 138 (a.bits+j),quiet e 142,quiet e 146,quiet e 150]

theorem checkByte (he : Entry m a) (ha : admitted e m a) (hi : i < count m a)
    (hm : Matches m a i) (hj : j < span a) {s126 : CPU} {u126 : SailMachine}
    (b : ByteRow e a m i j 126 u126 s126) :
    ∃ v t, ByteRow e a m i j (if missing m a i j = 0 then 154 else 158) v t ∧
      ∀ l, Runs e m a v t l → Runs e m a u126 s126 (checkLog e m a i j ++ l) := by
  have H126 := b.live
  obtain ⟨u130,f126,H130⟩ := setReg (s := s126) H126 (by decide)
    (by cases a.preset <;> decide) i126 (by cases a.preset <;> decide) (decode126 _ _ H126.board)
    (retire126 _ _ H126.agree H126.board) rfl 29 (s126.reg 5 + s126.reg 28) (by decide) (rfl)
    (ev := quiet e 126) (Event.mk.injEq .. |>.mpr ⟨H126.pc,H126.sp,rfl,rfl⟩)
  let s130 := cpuPut (cpuAdvance s126 4) 29 (s126.reg 5 + s126.reg 28)

  have loc130 : s130.reg 29 + (64#12).signExtend 64 = addr (row m a i+64+j) := by
    simp (config := {decide := true}) only [s130,putSelf,b.ptr,b.num]
    rw [show row m a i + 64 + j = row m a i + j + 64 by omega]
    unfold addr;rw [BitVec.ofNat_add,BitVec.ofNat_add];rfl
  obtain ⟨u134,f130,H134⟩ := load130 ha H130 _ loc130 (he.priorByte hi hm hj)
  let s134 := cpuPut (cpuAdvance s130 4) 29 ((s130.mem (addr (row m a i+64+j))).zeroExtend 64)
  obtain ⟨u138,f134,H138⟩ := setReg (s := s134) H134 (by decide)
    (by cases a.preset <;> decide) i134 (by cases a.preset <;> decide) (decode134 _ _ H134.board)
    (retire134 _ _ H134.agree H134.board) rfl 30 (s134.reg 13 + s134.reg 28) (by decide) (rfl)
    (ev := quiet e 134) (Event.mk.injEq .. |>.mpr ⟨H134.pc,H134.sp,rfl,rfl⟩)
  let s138 := cpuPut (cpuAdvance s134 4) 30 (s134.reg 13 + s134.reg 28)

  have loc138 : s138.reg 30 + (0#12).signExtend 64 = addr (a.bits+j) := by
    simp (config := {decide := true}) only [s138,s134,s130,putSelf,putOther,b.bits,b.num]
    rw [show (0#12).signExtend 64 = 0#64 by rfl,BitVec.add_zero,← BitVec.ofNat_add]
  obtain ⟨u142,f138,H142⟩ := load138 ha H138 _ loc138 (he.bitsByte hj)
  let s142 := cpuPut (cpuAdvance s138 4) 30 ((s138.mem (addr (a.bits+j))).zeroExtend 64)
  obtain ⟨u146,f142,H146⟩ := setReg (s := s142) H142 (by decide)
    (by cases a.preset <;> decide) i142 (by cases a.preset <;> decide) (decode142 _ _ H142.board)
    (retire142 _ _ H142.agree H142.board) rfl 31 (s142.reg 29 ^^^ (-1#64)) (by decide) (rfl)
    (ev := quiet e 142) (Event.mk.injEq .. |>.mpr ⟨H142.pc,H142.sp,rfl,rfl⟩)
  let s146 := cpuPut (cpuAdvance s142 4) 31 (s142.reg 29 ^^^ (-1#64))
  obtain ⟨u150,f146,H150⟩ := setReg (s := s146) H146 (by decide)
    (by cases a.preset <;> decide) i146 (by cases a.preset <;> decide) (decode146 _ _ H146.board)
    (retire146 _ _ H146.agree H146.board) rfl 31 (s146.reg 31 &&& s146.reg 30) (by decide) (rfl)
    (ev := quiet e 146) (Event.mk.injEq .. |>.mpr ⟨H146.pc,H146.sp,rfl,rfl⟩)
  let s150 := cpuPut (cpuAdvance s146 4) 31 (s146.reg 31 &&& s146.reg 30)

  let idx := if missing m a i j = 0 then 154 else 158
  have eq : s150.reg 31 = s150.reg 0 ↔ missing m a i j = 0 := by
    rw [show s150.reg 0 = 0#64 by rfl]
    have mem1 : s130.mem = m := b.mem
    have mem2 : s138.mem = m := b.mem
    have x : s150.reg 31 = (missing m a i j).zeroExtend 64 := by
      simp (config := {decide := true}) only [s150,s146,s142,s138,s134,s130,putSelf,putOther]
      change (((s130.mem _).zeroExtend 64 ^^^ (-1#64)) &&& (s138.mem _).zeroExtend 64) = _
      rw [mem1,mem2,clearByte];rfl
    rw [x]
    exact (show ∀ x : BitVec 8, x.zeroExtend 64 = 0 ↔ x = 0 by decide) _
  have cpu : cpuStep s150 i150 = {s150 with pc := pcAt e idx} := by
    change (if decide (s150.reg 31 ≠ s150.reg 0) then {s150 with pc := s150.pc + 8} else cpuAdvance s150 4) = _
    have here : s150.pc = pcAt e 150 := H150.pc
    simp only [decide_eq_true_eq,ne_eq,eq,idx,here,pcAt,cpuAdvance]
    by_cases f : missing m a i j = 0 <;> simp only [f,not_true_eq_false,not_false_eq_true,↓reduceIte,BitVec.add_assoc] <;> rfl
  obtain ⟨w,d,H'⟩ := branch H150 (by decide) (by cases a.preset <;> decide) i150 (by cases a.preset <;> decide)
    (decode150 _ _ H150.board) (retire150 _ _ H150.agree H150.board
      (H150.even (by decide) (by cases a.preset <;> decide))) rfl idx cpu rfl
  refine ⟨w,_,⟨⟨H',b.mem,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩,fun _ run =>
    f126.pre (f130.pre (f134.pre (f138.pre (f142.pre (f146.pre (d.pre run))))))⟩
  all_goals change s150.reg _ = _;simp (config := {decide := true}) only
    [s150,s146,s142,s138,s134,s130,putOther,b.ptr,b.rem,b.sel,b.root,b.bits,b.out,b.lim,b.num]

end Lantern.Proofs.RISCV64.SeenSuperset
