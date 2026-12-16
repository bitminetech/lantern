import LanternProofs.RISCV64.CheckpointBlock.Invoke


noncomputable section
set_option maxRecDepth 262144

namespace Lantern.Proofs.RISCV64.CheckpointBlock

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

open Lantern.Reference.CheckpointBlock

open Lantern.Reference.Ancestor (Args argsList Shape Readable Writable)
open Lantern.Reference.GetAncestor (Slots loc word byte address location)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

open _root_.Lantern.RISCV64.lantern_get_total_active_balance (isRet isCall mkEvent)
open Lantern.Reference.Ancestor (index target)
set_option maxRecDepth 120000


open _root_.Lantern.Proofs.RISCV64.BuilderPaymentQuorum (cpuPut_reg_ne cpuPut_reg_eq canReadSpan_of Saved regKept)
variable {g : Bool} {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : Site}
  {u w z : SailMachine} {s t f : CPU} {xs : List (Nat × Addr)}

structure Ready (bad g : Bool) (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (u : SailMachine) (s : CPU) : Prop where
  board : ScalarBoard u
  view : StateAgrees e.canRead u s
  pc : s.pc = e.base + addr (if bad then 34 else 26)
  sp : s.reg 2#5 = low g e
  kept : Saved e s
  ra : read64Mem s.mem (low g e + addr 16) = e.cpu.reg 1
  frame : ∀ p, ¬Writable a p → ¬stack e p → s.mem p = m p
  ok : result m a (s.reg 10#5).toNat s.mem

structure ReturnedOK (e : Env) (m : Lantern.Reference.Memory) (a : Args) (f : CPU) : Prop where
  pc : f.pc = e.cpu.reg 1
  ra : f.reg 1 = e.cpu.reg 1
  regs : ∀ r ∈ lp64dPreservedRegs, f.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)
  frame : ∀ p, ¬Writable a p → ¬stack e p → f.mem p = m p
  ok : result m a (f.reg 10#5).toNat f.mem

def lastLog (bad g : Bool) (e : Env) : List Event :=
  if bad then [
    ⟨e.base + addr 34,low g e,[⟨false,low g e + addr 16,8⟩],none⟩,
    ⟨e.base + addr 36,low g e,[],none⟩,
    ⟨e.base + addr 38,e.cpu.reg 2,[],none⟩] else [
    ⟨e.base + addr 26,low g e,[⟨false,low g e + addr 16,8⟩],none⟩,
    ⟨e.base + addr 28,low g e,[],none⟩,
    ⟨e.base + addr 30,e.cpu.reg 2,[],none⟩]

theorem savedRA (v : Valid g e m a) (res : Resume g e m a s w t) :
    read64Mem t.mem (low g e + addr 16) = e.cpu.reg 1 :=
  slotRead (lowFit v) (by cases g <;> decide) res.slots (by cases g <;> simp [keptSlots,saved])

theorem free (e : Env) (g : Bool) : low g e + addr (depth g) = e.cpu.reg 2 := by
  unfold low;bv_omega

theorem finishtruetrue (h : Layout true e a l) (v : Valid true e m a) (done : Ready true true e m a u s) :
    ∃ w t, ReturnedOK e m a t ∧ Walk e.canRead u s w t (lastLog true true e) := by
  obtain ⟨win,al,_⟩ := placed h v
  have read := imageReads h v
  let u34 := u
  let s34 := s
  have b34 := done.board
  have ag34 := done.view
  have ld34 := reload h v done.frame
  have sp34 : s34.reg 2#5 = low true e := done.sp
  have pc34 : s34.pc = e.base + addr 34 := done.pc
  have save34 := done.kept
  obtain ⟨u36,hs34,b36,ag36⟩ := stept34 u34 s34 e.base l.hi l.lo b34 ag34 win al read ld34 pc34
    (by rw [sp34]; exact (cell v 16 (by decide) (by decide)).1)
    (by rw [sp34]; exact (cell v 16 (by decide) (by decide)).2.1)
    (by rw [sp34]; exact (cell v 16 (by decide) (by decide)).2.2)
  obtain ⟨s36,eq34⟩ : ∃ x, x = cpuStep s34 t34 := ⟨_,rfl⟩
  rw [← eq34] at ag36
  have ev34 : mkEvent s34 t34 = ⟨e.base + addr 34,low true e,[⟨false,low true e + addr 16,8⟩],none⟩ := by
    unfold mkEvent
    rw [pc34,sp34]
    change Event.mk _ _ [⟨false,s34.reg 2#5 + 16#64,8⟩] none = _
    rw [sp34]
  have seg34 := Segment.one (e := e) (i := t34) (s := s34) rfl rfl hs34 eq34 ag36
  rw [ev34] at seg34
  have reg36 : ∀ x, x ≠ 0#5 → x ≠ 1#5 → s36.reg x = s34.reg x := by
    intro x nz ne
    rw [eq34]
    exact cpuPut_reg_ne (cpuAdvance s34 2) nz ne (read64Mem s34.mem (s34.reg 2#5 + 16#64))
  have save36 := regKept (r := 1#5) (by decide) save34 reg36
  have val36 : s36.reg 1#5 = read64Mem s34.mem (s34.reg 2#5 + 16#64) := by
    rw [eq34]
    exact cpuPut_reg_eq (cpuAdvance s34 2) (r := 1#5) (by decide) (read64Mem s34.mem (s34.reg 2#5 + 16#64))
  have sp36 := (reg36 2#5 (by decide) (by decide)).trans sp34
  have pc36 : s36.pc = e.base + addr 36 := by
    rw [eq34]
    exact advance pc34 2
  have ra36 : s36.reg 1#5 = e.cpu.reg 1 := by rw [val36,sp34];exact done.ra
  have mem36 : s36.mem = s.mem := by rw [eq34];rfl
  have ld36 : Loaded true e l s36 := by unfold Loaded;rw [mem36];exact ld34
  obtain ⟨u38,hs36,b38,ag38⟩ := stept36 u36 s36 e.base l.hi l.lo b36 ag36 win al read ld36 pc36
  obtain ⟨s38,eq36⟩ : ∃ x, x = cpuStep s36 t36 := ⟨_,rfl⟩
  rw [← eq36] at ag38
  have ev36 : mkEvent s36 t36 = ⟨e.base + addr 36,low true e,[],none⟩ := by
    unfold mkEvent
    rw [pc36,sp36]
    rfl
  have seg36 := Segment.one (e := e) (i := t36) (s := s36) rfl rfl hs36 eq36 ag38
  rw [ev36] at seg36
  have reg38 : ∀ x, x ≠ 0#5 → x ≠ 2#5 → s38.reg x = s36.reg x := by
    intro x nz ne
    rw [eq36]
    exact cpuPut_reg_ne (cpuAdvance s36 2) nz ne (s36.reg 2#5 + 32#64)
  have save38 := regKept (r := 2#5) (by decide) save36 reg38
  have val38 : s38.reg 2#5 = s36.reg 2#5 + 32#64 := by
    rw [eq36]
    exact cpuPut_reg_eq (cpuAdvance s36 2) (r := 2#5) (by decide) (s36.reg 2#5 + 32#64)
  have pc38 : s38.pc = e.base + addr 38 := by
    rw [eq36]
    exact advance pc36 2
  have sp38 : s38.reg 2#5 = e.cpu.reg 2 := by rw [val38,sp36];exact free e true
  have ra38 := (reg38 1#5 (by decide) (by decide)).trans ra36
  have mem38 : s38.mem = s.mem := by rw [eq36];exact mem36
  have ld38 : Loaded true e l s38 := by unfold Loaded;rw [mem38];exact ld34
  obtain ⟨u100,hs38,b100,ag100⟩ := stept38 u38 s38 e.base l.hi l.lo b38 ag38 win al read ld38 pc38 (by rw [ra38];exact v.raEven)
  obtain ⟨s100,eq38⟩ : ∃ x, x = cpuStep s38 t38 := ⟨_,rfl⟩
  rw [← eq38] at ag100
  have ev38 : mkEvent s38 t38 = ⟨e.base + addr 38,e.cpu.reg 2,[],none⟩ := by
    unfold mkEvent
    rw [pc38,sp38]
    rfl
  have tail := Walk.last (cr := e.canRead) (s := s38) (i := t38) rfl hs38 eq38 ag100
  rw [ev38] at tail
  refine ⟨u100,s100,⟨?_,?_,?_,?_,?_⟩,seg34 (seg36 tail)⟩
  · rw [eq38]
    change s38.reg 1#5 &&& ~~~(1 : Addr) = _
    rw [ra38];exact _root_.Lantern.Proofs.RISCV64.BuilderPaymentQuorum.mask1_eq_of_even _ v.raEven
  · rw [eq38];exact ra38
  · intro r hr
    rw [eq38]
    by_cases eq : r = 2
    · subst r;exact sp38
    exact save38 _ hr eq
  · rw [eq38]
    change ∀ p, ¬Writable a p → ¬stack e p → s38.mem p = m p
    rw [mem38];exact done.frame
  · rw [eq38]
    change result m a (s38.reg 10#5).toNat s38.mem
    rw [reg38 _ (by decide) (by decide),reg36 _ (by decide) (by decide),mem38]
    exact done.ok

theorem finishtruefalse (h : Layout true e a l) (v : Valid true e m a) (done : Ready false true e m a u s) :
    ∃ w t, ReturnedOK e m a t ∧ Walk e.canRead u s w t (lastLog false true e) := by
  obtain ⟨win,al,_⟩ := placed h v
  have read := imageReads h v
  let u26 := u
  let s26 := s
  have b26 := done.board
  have ag26 := done.view
  have ld26 := reload h v done.frame
  have sp26 : s26.reg 2#5 = low true e := done.sp
  have pc26 : s26.pc = e.base + addr 26 := done.pc
  have save26 := done.kept
  obtain ⟨u28,hs26,b28,ag28⟩ := stept26 u26 s26 e.base l.hi l.lo b26 ag26 win al read ld26 pc26
    (by rw [sp26]; exact (cell v 16 (by decide) (by decide)).1)
    (by rw [sp26]; exact (cell v 16 (by decide) (by decide)).2.1)
    (by rw [sp26]; exact (cell v 16 (by decide) (by decide)).2.2)
  obtain ⟨s28,eq26⟩ : ∃ x, x = cpuStep s26 t26 := ⟨_,rfl⟩
  rw [← eq26] at ag28
  have ev26 : mkEvent s26 t26 = ⟨e.base + addr 26,low true e,[⟨false,low true e + addr 16,8⟩],none⟩ := by
    unfold mkEvent
    rw [pc26,sp26]
    change Event.mk _ _ [⟨false,s26.reg 2#5 + 16#64,8⟩] none = _
    rw [sp26]
  have seg26 := Segment.one (e := e) (i := t26) (s := s26) rfl rfl hs26 eq26 ag28
  rw [ev26] at seg26
  have reg28 : ∀ x, x ≠ 0#5 → x ≠ 1#5 → s28.reg x = s26.reg x := by
    intro x nz ne
    rw [eq26]
    exact cpuPut_reg_ne (cpuAdvance s26 2) nz ne (read64Mem s26.mem (s26.reg 2#5 + 16#64))
  have save28 := regKept (r := 1#5) (by decide) save26 reg28
  have val28 : s28.reg 1#5 = read64Mem s26.mem (s26.reg 2#5 + 16#64) := by
    rw [eq26]
    exact cpuPut_reg_eq (cpuAdvance s26 2) (r := 1#5) (by decide) (read64Mem s26.mem (s26.reg 2#5 + 16#64))
  have sp28 := (reg28 2#5 (by decide) (by decide)).trans sp26
  have pc28 : s28.pc = e.base + addr 28 := by
    rw [eq26]
    exact advance pc26 2
  have ra28 : s28.reg 1#5 = e.cpu.reg 1 := by rw [val28,sp26];exact done.ra
  have mem28 : s28.mem = s.mem := by rw [eq26];rfl
  have ld28 : Loaded true e l s28 := by unfold Loaded;rw [mem28];exact ld26
  obtain ⟨u30,hs28,b30,ag30⟩ := stept28 u28 s28 e.base l.hi l.lo b28 ag28 win al read ld28 pc28
  obtain ⟨s30,eq28⟩ : ∃ x, x = cpuStep s28 t28 := ⟨_,rfl⟩
  rw [← eq28] at ag30
  have ev28 : mkEvent s28 t28 = ⟨e.base + addr 28,low true e,[],none⟩ := by
    unfold mkEvent
    rw [pc28,sp28]
    rfl
  have seg28 := Segment.one (e := e) (i := t28) (s := s28) rfl rfl hs28 eq28 ag30
  rw [ev28] at seg28
  have reg30 : ∀ x, x ≠ 0#5 → x ≠ 2#5 → s30.reg x = s28.reg x := by
    intro x nz ne
    rw [eq28]
    exact cpuPut_reg_ne (cpuAdvance s28 2) nz ne (s28.reg 2#5 + 32#64)
  have save30 := regKept (r := 2#5) (by decide) save28 reg30
  have val30 : s30.reg 2#5 = s28.reg 2#5 + 32#64 := by
    rw [eq28]
    exact cpuPut_reg_eq (cpuAdvance s28 2) (r := 2#5) (by decide) (s28.reg 2#5 + 32#64)
  have pc30 : s30.pc = e.base + addr 30 := by
    rw [eq28]
    exact advance pc28 2
  have sp30 : s30.reg 2#5 = e.cpu.reg 2 := by rw [val30,sp28];exact free e true
  have ra30 := (reg30 1#5 (by decide) (by decide)).trans ra28
  have mem30 : s30.mem = s.mem := by rw [eq28];exact mem28
  have ld30 : Loaded true e l s30 := by unfold Loaded;rw [mem30];exact ld26
  obtain ⟨u100,hs30,b100,ag100⟩ := stept30 u30 s30 e.base l.hi l.lo b30 ag30 win al read ld30 pc30 (by rw [ra30];exact v.raEven)
  obtain ⟨s100,eq30⟩ : ∃ x, x = cpuStep s30 t30 := ⟨_,rfl⟩
  rw [← eq30] at ag100
  have ev30 : mkEvent s30 t30 = ⟨e.base + addr 30,e.cpu.reg 2,[],none⟩ := by
    unfold mkEvent
    rw [pc30,sp30]
    rfl
  have tail := Walk.last (cr := e.canRead) (s := s30) (i := t30) rfl hs30 eq30 ag100
  rw [ev30] at tail
  refine ⟨u100,s100,⟨?_,?_,?_,?_,?_⟩,seg26 (seg28 tail)⟩
  · rw [eq30]
    change s30.reg 1#5 &&& ~~~(1 : Addr) = _
    rw [ra30];exact _root_.Lantern.Proofs.RISCV64.BuilderPaymentQuorum.mask1_eq_of_even _ v.raEven
  · rw [eq30];exact ra30
  · intro r hr
    rw [eq30]
    by_cases eq : r = 2
    · subst r;exact sp30
    exact save30 _ hr eq
  · rw [eq30]
    change ∀ p, ¬Writable a p → ¬stack e p → s30.mem p = m p
    rw [mem30];exact done.frame
  · rw [eq30]
    change result m a (s30.reg 10#5).toNat s30.mem
    rw [reg30 _ (by decide) (by decide),reg28 _ (by decide) (by decide),mem30]
    exact done.ok

theorem finishfalsetrue (h : Layout false e a l) (v : Valid false e m a) (done : Ready true false e m a u s) :
    ∃ w t, ReturnedOK e m a t ∧ Walk e.canRead u s w t (lastLog true false e) := by
  obtain ⟨win,al,_⟩ := placed h v
  have read := imageReads h v
  let u34 := u
  let s34 := s
  have b34 := done.board
  have ag34 := done.view
  have ld34 := reload h v done.frame
  have sp34 : s34.reg 2#5 = low false e := done.sp
  have pc34 : s34.pc = e.base + addr 34 := done.pc
  have save34 := done.kept
  obtain ⟨u36,hs34,b36,ag36⟩ := stepf34 u34 s34 e.base l.hi l.lo b34 ag34 win al read ld34 pc34
    (by rw [sp34]; exact (cell v 16 (by decide) (by decide)).1)
    (by rw [sp34]; exact (cell v 16 (by decide) (by decide)).2.1)
    (by rw [sp34]; exact (cell v 16 (by decide) (by decide)).2.2)
  obtain ⟨s36,eq34⟩ : ∃ x, x = cpuStep s34 f34 := ⟨_,rfl⟩
  rw [← eq34] at ag36
  have ev34 : mkEvent s34 f34 = ⟨e.base + addr 34,low false e,[⟨false,low false e + addr 16,8⟩],none⟩ := by
    unfold mkEvent
    rw [pc34,sp34]
    change Event.mk _ _ [⟨false,s34.reg 2#5 + 16#64,8⟩] none = _
    rw [sp34]
  have seg34 := Segment.one (e := e) (i := f34) (s := s34) rfl rfl hs34 eq34 ag36
  rw [ev34] at seg34
  have reg36 : ∀ x, x ≠ 0#5 → x ≠ 1#5 → s36.reg x = s34.reg x := by
    intro x nz ne
    rw [eq34]
    exact cpuPut_reg_ne (cpuAdvance s34 2) nz ne (read64Mem s34.mem (s34.reg 2#5 + 16#64))
  have save36 := regKept (r := 1#5) (by decide) save34 reg36
  have val36 : s36.reg 1#5 = read64Mem s34.mem (s34.reg 2#5 + 16#64) := by
    rw [eq34]
    exact cpuPut_reg_eq (cpuAdvance s34 2) (r := 1#5) (by decide) (read64Mem s34.mem (s34.reg 2#5 + 16#64))
  have sp36 := (reg36 2#5 (by decide) (by decide)).trans sp34
  have pc36 : s36.pc = e.base + addr 36 := by
    rw [eq34]
    exact advance pc34 2
  have ra36 : s36.reg 1#5 = e.cpu.reg 1 := by rw [val36,sp34];exact done.ra
  have mem36 : s36.mem = s.mem := by rw [eq34];rfl
  have ld36 : Loaded false e l s36 := by unfold Loaded;rw [mem36];exact ld34
  obtain ⟨u38,hs36,b38,ag38⟩ := stepf36 u36 s36 e.base l.hi l.lo b36 ag36 win al read ld36 pc36
  obtain ⟨s38,eq36⟩ : ∃ x, x = cpuStep s36 f36 := ⟨_,rfl⟩
  rw [← eq36] at ag38
  have ev36 : mkEvent s36 f36 = ⟨e.base + addr 36,low false e,[],none⟩ := by
    unfold mkEvent
    rw [pc36,sp36]
    rfl
  have seg36 := Segment.one (e := e) (i := f36) (s := s36) rfl rfl hs36 eq36 ag38
  rw [ev36] at seg36
  have reg38 : ∀ x, x ≠ 0#5 → x ≠ 2#5 → s38.reg x = s36.reg x := by
    intro x nz ne
    rw [eq36]
    exact cpuPut_reg_ne (cpuAdvance s36 2) nz ne (s36.reg 2#5 + 32#64)
  have save38 := regKept (r := 2#5) (by decide) save36 reg38
  have val38 : s38.reg 2#5 = s36.reg 2#5 + 32#64 := by
    rw [eq36]
    exact cpuPut_reg_eq (cpuAdvance s36 2) (r := 2#5) (by decide) (s36.reg 2#5 + 32#64)
  have pc38 : s38.pc = e.base + addr 38 := by
    rw [eq36]
    exact advance pc36 2
  have sp38 : s38.reg 2#5 = e.cpu.reg 2 := by rw [val38,sp36];exact free e false
  have ra38 := (reg38 1#5 (by decide) (by decide)).trans ra36
  have mem38 : s38.mem = s.mem := by rw [eq36];exact mem36
  have ld38 : Loaded false e l s38 := by unfold Loaded;rw [mem38];exact ld34
  obtain ⟨u100,hs38,b100,ag100⟩ := stepf38 u38 s38 e.base l.hi l.lo b38 ag38 win al read ld38 pc38 (by rw [ra38];exact v.raEven)
  obtain ⟨s100,eq38⟩ : ∃ x, x = cpuStep s38 f38 := ⟨_,rfl⟩
  rw [← eq38] at ag100
  have ev38 : mkEvent s38 f38 = ⟨e.base + addr 38,e.cpu.reg 2,[],none⟩ := by
    unfold mkEvent
    rw [pc38,sp38]
    rfl
  have tail := Walk.last (cr := e.canRead) (s := s38) (i := f38) rfl hs38 eq38 ag100
  rw [ev38] at tail
  refine ⟨u100,s100,⟨?_,?_,?_,?_,?_⟩,seg34 (seg36 tail)⟩
  · rw [eq38]
    change s38.reg 1#5 &&& ~~~(1 : Addr) = _
    rw [ra38];exact _root_.Lantern.Proofs.RISCV64.BuilderPaymentQuorum.mask1_eq_of_even _ v.raEven
  · rw [eq38];exact ra38
  · intro r hr
    rw [eq38]
    by_cases eq : r = 2
    · subst r;exact sp38
    exact save38 _ hr eq
  · rw [eq38]
    change ∀ p, ¬Writable a p → ¬stack e p → s38.mem p = m p
    rw [mem38];exact done.frame
  · rw [eq38]
    change result m a (s38.reg 10#5).toNat s38.mem
    rw [reg38 _ (by decide) (by decide),reg36 _ (by decide) (by decide),mem38]
    exact done.ok

theorem finishfalsefalse (h : Layout false e a l) (v : Valid false e m a) (done : Ready false false e m a u s) :
    ∃ w t, ReturnedOK e m a t ∧ Walk e.canRead u s w t (lastLog false false e) := by
  obtain ⟨win,al,_⟩ := placed h v
  have read := imageReads h v
  let u26 := u
  let s26 := s
  have b26 := done.board
  have ag26 := done.view
  have ld26 := reload h v done.frame
  have sp26 : s26.reg 2#5 = low false e := done.sp
  have pc26 : s26.pc = e.base + addr 26 := done.pc
  have save26 := done.kept
  obtain ⟨u28,hs26,b28,ag28⟩ := stepf26 u26 s26 e.base l.hi l.lo b26 ag26 win al read ld26 pc26
    (by rw [sp26]; exact (cell v 16 (by decide) (by decide)).1)
    (by rw [sp26]; exact (cell v 16 (by decide) (by decide)).2.1)
    (by rw [sp26]; exact (cell v 16 (by decide) (by decide)).2.2)
  obtain ⟨s28,eq26⟩ : ∃ x, x = cpuStep s26 f26 := ⟨_,rfl⟩
  rw [← eq26] at ag28
  have ev26 : mkEvent s26 f26 = ⟨e.base + addr 26,low false e,[⟨false,low false e + addr 16,8⟩],none⟩ := by
    unfold mkEvent
    rw [pc26,sp26]
    change Event.mk _ _ [⟨false,s26.reg 2#5 + 16#64,8⟩] none = _
    rw [sp26]
  have seg26 := Segment.one (e := e) (i := f26) (s := s26) rfl rfl hs26 eq26 ag28
  rw [ev26] at seg26
  have reg28 : ∀ x, x ≠ 0#5 → x ≠ 1#5 → s28.reg x = s26.reg x := by
    intro x nz ne
    rw [eq26]
    exact cpuPut_reg_ne (cpuAdvance s26 2) nz ne (read64Mem s26.mem (s26.reg 2#5 + 16#64))
  have save28 := regKept (r := 1#5) (by decide) save26 reg28
  have val28 : s28.reg 1#5 = read64Mem s26.mem (s26.reg 2#5 + 16#64) := by
    rw [eq26]
    exact cpuPut_reg_eq (cpuAdvance s26 2) (r := 1#5) (by decide) (read64Mem s26.mem (s26.reg 2#5 + 16#64))
  have sp28 := (reg28 2#5 (by decide) (by decide)).trans sp26
  have pc28 : s28.pc = e.base + addr 28 := by
    rw [eq26]
    exact advance pc26 2
  have ra28 : s28.reg 1#5 = e.cpu.reg 1 := by rw [val28,sp26];exact done.ra
  have mem28 : s28.mem = s.mem := by rw [eq26];rfl
  have ld28 : Loaded false e l s28 := by unfold Loaded;rw [mem28];exact ld26
  obtain ⟨u30,hs28,b30,ag30⟩ := stepf28 u28 s28 e.base l.hi l.lo b28 ag28 win al read ld28 pc28
  obtain ⟨s30,eq28⟩ : ∃ x, x = cpuStep s28 f28 := ⟨_,rfl⟩
  rw [← eq28] at ag30
  have ev28 : mkEvent s28 f28 = ⟨e.base + addr 28,low false e,[],none⟩ := by
    unfold mkEvent
    rw [pc28,sp28]
    rfl
  have seg28 := Segment.one (e := e) (i := f28) (s := s28) rfl rfl hs28 eq28 ag30
  rw [ev28] at seg28
  have reg30 : ∀ x, x ≠ 0#5 → x ≠ 2#5 → s30.reg x = s28.reg x := by
    intro x nz ne
    rw [eq28]
    exact cpuPut_reg_ne (cpuAdvance s28 2) nz ne (s28.reg 2#5 + 32#64)
  have save30 := regKept (r := 2#5) (by decide) save28 reg30
  have val30 : s30.reg 2#5 = s28.reg 2#5 + 32#64 := by
    rw [eq28]
    exact cpuPut_reg_eq (cpuAdvance s28 2) (r := 2#5) (by decide) (s28.reg 2#5 + 32#64)
  have pc30 : s30.pc = e.base + addr 30 := by
    rw [eq28]
    exact advance pc28 2
  have sp30 : s30.reg 2#5 = e.cpu.reg 2 := by rw [val30,sp28];exact free e false
  have ra30 := (reg30 1#5 (by decide) (by decide)).trans ra28
  have mem30 : s30.mem = s.mem := by rw [eq28];exact mem28
  have ld30 : Loaded false e l s30 := by unfold Loaded;rw [mem30];exact ld26
  obtain ⟨u100,hs30,b100,ag100⟩ := stepf30 u30 s30 e.base l.hi l.lo b30 ag30 win al read ld30 pc30 (by rw [ra30];exact v.raEven)
  obtain ⟨s100,eq30⟩ : ∃ x, x = cpuStep s30 f30 := ⟨_,rfl⟩
  rw [← eq30] at ag100
  have ev30 : mkEvent s30 f30 = ⟨e.base + addr 30,e.cpu.reg 2,[],none⟩ := by
    unfold mkEvent
    rw [pc30,sp30]
    rfl
  have tail := Walk.last (cr := e.canRead) (s := s30) (i := f30) rfl hs30 eq30 ag100
  rw [ev30] at tail
  refine ⟨u100,s100,⟨?_,?_,?_,?_,?_⟩,seg26 (seg28 tail)⟩
  · rw [eq30]
    change s30.reg 1#5 &&& ~~~(1 : Addr) = _
    rw [ra30];exact _root_.Lantern.Proofs.RISCV64.BuilderPaymentQuorum.mask1_eq_of_even _ v.raEven
  · rw [eq30];exact ra30
  · intro r hr
    rw [eq30]
    by_cases eq : r = 2
    · subst r;exact sp30
    exact save30 _ hr eq
  · rw [eq30]
    change ∀ p, ¬Writable a p → ¬stack e p → s30.mem p = m p
    rw [mem30];exact done.frame
  · rw [eq30]
    change result m a (s30.reg 10#5).toNat s30.mem
    rw [reg30 _ (by decide) (by decide),reg28 _ (by decide) (by decide),mem30]
    exact done.ok

end Lantern.Proofs.RISCV64.CheckpointBlock
