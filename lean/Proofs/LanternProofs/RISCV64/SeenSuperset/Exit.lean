import LanternProofs.RISCV64.SeenSuperset.Advance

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
theorem close166 (ha : admitted e m a) (h : Ready e a.preset 172 u s)
    (ok : Post m a (s.reg 10).toNat s.mem) :
    Runs e m a u s [quiet e 172] := by
  have even : (s.reg 1).toNat % 2 = 0 := by
    rw [h.unchanged 1 (by decide)];exact ha.2.1.raEven
  obtain ⟨v,rt,_,ag,sys⟩ := retireReturn u s h.agree h.board even
  have step := step16 h.agree h.board h.code _ (by cases a.preset <;> decide)
    (by cases a.preset <;> decide) h.pc (by cases a.preset <;> decide) i172
    (by cases a.preset <;> decide) (decode172 _ _ h.board) rt
  let final : Final := ⟨v,cpuStep s i172⟩
  have obs : (⟨s.pc,s.reg 2,accesses s i172,none⟩ : Event) = quiet e 172 := by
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


def emptyLog (e : Env) (a : Args) := [writeLog e 166 a.out,quiet e 170,quiet e 172]

theorem emptyRun (he : Entry m a) (ha : admitted e m a) {s166 : CPU}
    (b : Row e a m i 166 u s166) (eq : ref m a = 0) :
    Runs e m a u s166 (emptyLog e a) := by
  have H166 := b.live
  have out : s166.reg 14 = addr a.out := by exact b.out
  have val : s166.reg 0 = addr 0 := by rfl
  obtain ⟨u170,f166,H170,w⟩ := write ha H166 (by decide) (by cases a.preset <;> decide) 0 14 0 a.out 0
    (by rw [out];exact BitVec.add_zero _) val he.outFit he.outAlign ha.2.2.2.2.2.2 (by decide) (fun _ => id)
    (by cases a.preset <;> decide) (decode166 _ _ H166.board)
  let s170 := {cpuAdvance s166 4 with mem := store64Mem s166.mem (addr a.out) (addr 0)}
  obtain ⟨u172,f170,H172⟩ := setShort (s := s170) H170 (by decide)
    (by cases a.preset <;> decide) i170 (by cases a.preset <;> decide) (decode170 _ _ H170.board)
    (retire170 _ _ H170.agree H170.board) rfl 10 (addr 0) (by decide) (rfl)
    (ev := quiet e 170) (Event.mk.injEq .. |>.mpr ⟨H170.pc,H170.sp,rfl,rfl⟩)
  let s172 := cpuPut (cpuAdvance s170 2) 10 (addr 0)
  have ok : Post m a (s172.reg 10).toNat s172.mem := by
    have mem : s166.mem = m := b.mem
    have wr : Write s166.mem a.out 0 s172.mem := w
    rw [mem] at wr
    refine ⟨⟨?_,?_⟩,wr.frame⟩
    · rw [show s172.reg 10 = addr 0 by simp (config := {decide := true}) only [s172,putSelf]];rfl
    · rw [eq];exact wr.holds
  have run := close166 ha H172 ok
  exact f166.pre (f170.pre (run))
theorem close176 (ha : admitted e m a) (h : Ready e a.preset 182 u s)
    (ok : Post m a (s.reg 10).toNat s.mem) :
    Runs e m a u s [quiet e 182] := by
  have even : (s.reg 1).toNat % 2 = 0 := by
    rw [h.unchanged 1 (by decide)];exact ha.2.1.raEven
  obtain ⟨v,rt,_,ag,sys⟩ := retireReturn u s h.agree h.board even
  have step := step16 h.agree h.board h.code _ (by cases a.preset <;> decide)
    (by cases a.preset <;> decide) h.pc (by cases a.preset <;> decide) i182
    (by cases a.preset <;> decide) (decode182 _ _ h.board) rt
  let final : Final := ⟨v,cpuStep s i182⟩
  have obs : (⟨s.pc,s.reg 2,accesses s i182,none⟩ : Event) = quiet e 182 := by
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


def foundLog (e : Env) (a : Args) := [quiet e 174,writeLog e 176 a.out,quiet e 180,quiet e 182]

theorem foundRun (he : Entry m a) (ha : admitted e m a) {s174 : CPU}
    (b : Row e a m i 174 u s174) (eq : ref m a = 1) :
    Runs e m a u s174 (foundLog e a) := by
  have H174 := b.live
  obtain ⟨u176,f174,H176⟩ := setShort (s := s174) H174 (by decide)
    (by cases a.preset <;> decide) i174 (by cases a.preset <;> decide) (decode174 _ _ H174.board)
    (retire174 _ _ H174.agree H174.board) rfl 28 (addr 1) (by decide) (rfl)
    (ev := quiet e 174) (Event.mk.injEq .. |>.mpr ⟨H174.pc,H174.sp,rfl,rfl⟩)
  let s176 := cpuPut (cpuAdvance s174 2) 28 (addr 1)
  have out : s176.reg 14 = addr a.out := by simp (config := {decide := true}) only [s176,putOther,b.out]
  have val : s176.reg 28 = addr 1 := by simp (config := {decide := true}) only [s176,putSelf]
  obtain ⟨u180,f176,H180,w⟩ := write ha H176 (by decide) (by cases a.preset <;> decide) 28 14 0 a.out 1
    (by rw [out];exact BitVec.add_zero _) val he.outFit he.outAlign ha.2.2.2.2.2.2 (by decide) (fun _ => id)
    (by cases a.preset <;> decide) (decode176 _ _ H176.board)
  let s180 := {cpuAdvance s176 4 with mem := store64Mem s176.mem (addr a.out) (addr 1)}
  obtain ⟨u182,f180,H182⟩ := setShort (s := s180) H180 (by decide)
    (by cases a.preset <;> decide) i180 (by cases a.preset <;> decide) (decode180 _ _ H180.board)
    (retire180 _ _ H180.agree H180.board) rfl 10 (addr 0) (by decide) (rfl)
    (ev := quiet e 180) (Event.mk.injEq .. |>.mpr ⟨H180.pc,H180.sp,rfl,rfl⟩)
  let s182 := cpuPut (cpuAdvance s180 2) 10 (addr 0)
  have ok : Post m a (s182.reg 10).toNat s182.mem := by
    have mem : s176.mem = m := b.mem
    have wr : Write s176.mem a.out 1 s182.mem := w
    rw [mem] at wr
    refine ⟨⟨?_,?_⟩,wr.frame⟩
    · rw [show s182.reg 10 = addr 0 by simp (config := {decide := true}) only [s182,putSelf]];rfl
    · rw [eq];exact wr.holds
  have run := close176 ha H182 ok
  exact f174.pre (f176.pre (f180.pre (run)))

end Lantern.Proofs.RISCV64.SeenSuperset
