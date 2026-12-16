import LanternProofs.RISCV64.GetAncestor.Invoke


noncomputable section
set_option maxRecDepth 262144

namespace Lantern.Proofs.RISCV64.GetAncestor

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

open Lantern.Reference.GetAncestor

open Lantern.Reference.Ancestor (Args argsList Shape)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

open _root_.Lantern.RISCV64.lantern_get_total_active_balance (isRet isCall mkEvent)
open Lantern.Reference.Ancestor (index target)
set_option maxRecDepth 120000


open _root_.Lantern.Proofs.RISCV64.BuilderPaymentQuorum (cpuPut_reg_ne cpuPut_reg_eq canReadSpan_of Saved regKept)
variable {g : Bool} {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : Site}
  {u w z : SailMachine} {s t f : CPU} {xs : List (Nat × Addr)}

structure Ready (g : Bool) (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (u : SailMachine) (s : CPU) : Prop where
  board : ScalarBoard u
  view : StateAgrees e.canRead u s
  pc : s.pc = e.base + addr (if g then 12 else 44)
  sp : s.reg 2#5 = low g e
  kept : Saved e s
  ra : read64Mem s.mem (low g e + addr (if g then 0 else 48)) = e.cpu.reg 1
  frame : ∀ p, ¬Writable a p → ¬stack e p → s.mem p = m p
  ok : result m a (s.reg 10#5).toNat s.mem

structure ReturnedOK (e : Env) (m : Lantern.Reference.Memory) (a : Args) (f : CPU) : Prop where
  pc : f.pc = e.cpu.reg 1
  ra : f.reg 1 = e.cpu.reg 1
  regs : ∀ r ∈ lp64dPreservedRegs, f.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)
  frame : ∀ p, ¬Writable a p → ¬stack e p → f.mem p = m p
  ok : result m a (f.reg 10#5).toNat f.mem

def lastLog (g : Bool) (e : Env) : List Event :=
  if g then [
    ⟨e.base + addr 12,low true e,[⟨false,low true e + addr 0,8⟩],none⟩,
    ⟨e.base + addr 14,low true e,[],none⟩,
    ⟨e.base + addr 16,e.cpu.reg 2,[],none⟩] else [
    ⟨e.base + addr 44,low false e,[⟨false,low false e + addr 48,8⟩],none⟩,
    ⟨e.base + addr 46,low false e,[],none⟩,
    ⟨e.base + addr 48,e.cpu.reg 2,[],none⟩]

theorem savedRA (v : Valid g e m a) (res : Resume g e m a s w t) :
    read64Mem t.mem (low g e + addr (if g then 0 else 48)) = e.cpu.reg 1 :=
  slotRead (lowFit v) (by cases g <;> decide) res.slots (by cases g <;> simp [keptSlots,saved])

theorem free (e : Env) (g : Bool) : low g e + addr (depth g) = e.cpu.reg 2 := by
  unfold low;bv_omega

theorem finishtrue (h : Layout true e a l) (v : Valid true e m a) (done : Ready true e m a u s) :
    ∃ w t, ReturnedOK e m a t ∧ Walk e.canRead u s w t (lastLog true e) := by
  obtain ⟨win,al,_⟩ := placed h v
  have read := imageReads h v
  let u12 := u
  let s12 := s
  have b12 := done.board
  have ag12 := done.view
  have ld12 := reload h v done.frame
  have sp12 : s12.reg 2#5 = low true e := done.sp
  have pc12 : s12.pc = e.base + addr 12 := done.pc
  have save12 := done.kept
  obtain ⟨u14,hs12,b14,ag14⟩ := stept12 u12 s12 e.base l.hi l.lo b12 ag12 win al read ld12 pc12
    (by rw [sp12]; exact (cell v 0 (by decide) (by decide)).1)
    (by rw [sp12]; exact (cell v 0 (by decide) (by decide)).2.1)
    (by rw [sp12]; exact (cell v 0 (by decide) (by decide)).2.2)
  obtain ⟨s14,eq12⟩ : ∃ x, x = cpuStep s12 t12 := ⟨_,rfl⟩
  rw [← eq12] at ag14
  have ev12 : mkEvent s12 t12 = ⟨e.base + addr 12,low true e,[⟨false,low true e + addr 0,8⟩],none⟩ := by
    unfold mkEvent
    rw [pc12,sp12]
    change Event.mk _ _ [⟨false,s12.reg 2#5 + 0#64,8⟩] none = _
    rw [sp12]
  have seg12 := Segment.one (e := e) (i := t12) (s := s12) rfl rfl hs12 eq12 ag14
  rw [ev12] at seg12
  have reg14 : ∀ x, x ≠ 0#5 → x ≠ 1#5 → s14.reg x = s12.reg x := by
    intro x nz ne
    rw [eq12]
    exact cpuPut_reg_ne (cpuAdvance s12 2) nz ne (read64Mem s12.mem (s12.reg 2#5 + 0#64))
  have save14 := regKept (r := 1#5) (by decide) save12 reg14
  have val14 : s14.reg 1#5 = read64Mem s12.mem (s12.reg 2#5 + 0#64) := by
    rw [eq12]
    exact cpuPut_reg_eq (cpuAdvance s12 2) (r := 1#5) (by decide) (read64Mem s12.mem (s12.reg 2#5 + 0#64))
  have sp14 := (reg14 2#5 (by decide) (by decide)).trans sp12
  have pc14 : s14.pc = e.base + addr 14 := by
    rw [eq12]
    exact advance pc12 2
  have ra14 : s14.reg 1#5 = e.cpu.reg 1 := by rw [val14,sp12];exact done.ra
  have mem14 : s14.mem = s.mem := by rw [eq12];rfl
  have ld14 : Loaded true e l s14 := by unfold Loaded;rw [mem14];exact ld12
  obtain ⟨u16,hs14,b16,ag16⟩ := stept14 u14 s14 e.base l.hi l.lo b14 ag14 win al read ld14 pc14
  obtain ⟨s16,eq14⟩ : ∃ x, x = cpuStep s14 t14 := ⟨_,rfl⟩
  rw [← eq14] at ag16
  have ev14 : mkEvent s14 t14 = ⟨e.base + addr 14,low true e,[],none⟩ := by
    unfold mkEvent
    rw [pc14,sp14]
    rfl
  have seg14 := Segment.one (e := e) (i := t14) (s := s14) rfl rfl hs14 eq14 ag16
  rw [ev14] at seg14
  have reg16 : ∀ x, x ≠ 0#5 → x ≠ 2#5 → s16.reg x = s14.reg x := by
    intro x nz ne
    rw [eq14]
    exact cpuPut_reg_ne (cpuAdvance s14 2) nz ne (s14.reg 2#5 + 16#64)
  have save16 := regKept (r := 2#5) (by decide) save14 reg16
  have val16 : s16.reg 2#5 = s14.reg 2#5 + 16#64 := by
    rw [eq14]
    exact cpuPut_reg_eq (cpuAdvance s14 2) (r := 2#5) (by decide) (s14.reg 2#5 + 16#64)
  have pc16 : s16.pc = e.base + addr 16 := by
    rw [eq14]
    exact advance pc14 2
  have sp16 : s16.reg 2#5 = e.cpu.reg 2 := by rw [val16,sp14];exact free e true
  have ra16 := (reg16 1#5 (by decide) (by decide)).trans ra14
  have mem16 : s16.mem = s.mem := by rw [eq14];exact mem14
  have ld16 : Loaded true e l s16 := by unfold Loaded;rw [mem16];exact ld12
  obtain ⟨u100,hs16,b100,ag100⟩ := stept16 u16 s16 e.base l.hi l.lo b16 ag16 win al read ld16 pc16 (by rw [ra16];exact v.raEven)
  obtain ⟨s100,eq16⟩ : ∃ x, x = cpuStep s16 t16 := ⟨_,rfl⟩
  rw [← eq16] at ag100
  have ev16 : mkEvent s16 t16 = ⟨e.base + addr 16,e.cpu.reg 2,[],none⟩ := by
    unfold mkEvent
    rw [pc16,sp16]
    rfl
  have tail := Walk.last (cr := e.canRead) (s := s16) (i := t16) rfl hs16 eq16 ag100
  rw [ev16] at tail
  refine ⟨u100,s100,⟨?_,?_,?_,?_,?_⟩,seg12 (seg14 tail)⟩
  · rw [eq16]
    change s16.reg 1#5 &&& ~~~(1 : Addr) = _
    rw [ra16];exact _root_.Lantern.Proofs.RISCV64.BuilderPaymentQuorum.mask1_eq_of_even _ v.raEven
  · rw [eq16];exact ra16
  · intro r hr
    rw [eq16]
    by_cases eq : r = 2
    · subst r;exact sp16
    exact save16 _ hr eq
  · rw [eq16]
    change ∀ p, ¬Writable a p → ¬stack e p → s16.mem p = m p
    rw [mem16];exact done.frame
  · rw [eq16]
    change result m a (s16.reg 10#5).toNat s16.mem
    rw [reg16 _ (by decide) (by decide),reg14 _ (by decide) (by decide),mem16]
    exact done.ok

theorem finishfalse (h : Layout false e a l) (v : Valid false e m a) (done : Ready false e m a u s) :
    ∃ w t, ReturnedOK e m a t ∧ Walk e.canRead u s w t (lastLog false e) := by
  obtain ⟨win,al,_⟩ := placed h v
  have read := imageReads h v
  let u44 := u
  let s44 := s
  have b44 := done.board
  have ag44 := done.view
  have ld44 := reload h v done.frame
  have sp44 : s44.reg 2#5 = low false e := done.sp
  have pc44 : s44.pc = e.base + addr 44 := done.pc
  have save44 := done.kept
  obtain ⟨u46,hs44,b46,ag46⟩ := stepf44 u44 s44 e.base l.hi l.lo b44 ag44 win al read ld44 pc44
    (by rw [sp44]; exact (cell v 48 (by decide) (by decide)).1)
    (by rw [sp44]; exact (cell v 48 (by decide) (by decide)).2.1)
    (by rw [sp44]; exact (cell v 48 (by decide) (by decide)).2.2)
  obtain ⟨s46,eq44⟩ : ∃ x, x = cpuStep s44 f44 := ⟨_,rfl⟩
  rw [← eq44] at ag46
  have ev44 : mkEvent s44 f44 = ⟨e.base + addr 44,low false e,[⟨false,low false e + addr 48,8⟩],none⟩ := by
    unfold mkEvent
    rw [pc44,sp44]
    change Event.mk _ _ [⟨false,s44.reg 2#5 + 48#64,8⟩] none = _
    rw [sp44]
  have seg44 := Segment.one (e := e) (i := f44) (s := s44) rfl rfl hs44 eq44 ag46
  rw [ev44] at seg44
  have reg46 : ∀ x, x ≠ 0#5 → x ≠ 1#5 → s46.reg x = s44.reg x := by
    intro x nz ne
    rw [eq44]
    exact cpuPut_reg_ne (cpuAdvance s44 2) nz ne (read64Mem s44.mem (s44.reg 2#5 + 48#64))
  have save46 := regKept (r := 1#5) (by decide) save44 reg46
  have val46 : s46.reg 1#5 = read64Mem s44.mem (s44.reg 2#5 + 48#64) := by
    rw [eq44]
    exact cpuPut_reg_eq (cpuAdvance s44 2) (r := 1#5) (by decide) (read64Mem s44.mem (s44.reg 2#5 + 48#64))
  have sp46 := (reg46 2#5 (by decide) (by decide)).trans sp44
  have pc46 : s46.pc = e.base + addr 46 := by
    rw [eq44]
    exact advance pc44 2
  have ra46 : s46.reg 1#5 = e.cpu.reg 1 := by rw [val46,sp44];exact done.ra
  have mem46 : s46.mem = s.mem := by rw [eq44];rfl
  have ld46 : Loaded false e l s46 := by unfold Loaded;rw [mem46];exact ld44
  obtain ⟨u48,hs46,b48,ag48⟩ := stepf46 u46 s46 e.base l.hi l.lo b46 ag46 win al read ld46 pc46
  obtain ⟨s48,eq46⟩ : ∃ x, x = cpuStep s46 f46 := ⟨_,rfl⟩
  rw [← eq46] at ag48
  have ev46 : mkEvent s46 f46 = ⟨e.base + addr 46,low false e,[],none⟩ := by
    unfold mkEvent
    rw [pc46,sp46]
    rfl
  have seg46 := Segment.one (e := e) (i := f46) (s := s46) rfl rfl hs46 eq46 ag48
  rw [ev46] at seg46
  have reg48 : ∀ x, x ≠ 0#5 → x ≠ 2#5 → s48.reg x = s46.reg x := by
    intro x nz ne
    rw [eq46]
    exact cpuPut_reg_ne (cpuAdvance s46 2) nz ne (s46.reg 2#5 + 64#64)
  have save48 := regKept (r := 2#5) (by decide) save46 reg48
  have val48 : s48.reg 2#5 = s46.reg 2#5 + 64#64 := by
    rw [eq46]
    exact cpuPut_reg_eq (cpuAdvance s46 2) (r := 2#5) (by decide) (s46.reg 2#5 + 64#64)
  have pc48 : s48.pc = e.base + addr 48 := by
    rw [eq46]
    exact advance pc46 2
  have sp48 : s48.reg 2#5 = e.cpu.reg 2 := by rw [val48,sp46];exact free e false
  have ra48 := (reg48 1#5 (by decide) (by decide)).trans ra46
  have mem48 : s48.mem = s.mem := by rw [eq46];exact mem46
  have ld48 : Loaded false e l s48 := by unfold Loaded;rw [mem48];exact ld44
  obtain ⟨u100,hs48,b100,ag100⟩ := stepf48 u48 s48 e.base l.hi l.lo b48 ag48 win al read ld48 pc48 (by rw [ra48];exact v.raEven)
  obtain ⟨s100,eq48⟩ : ∃ x, x = cpuStep s48 f48 := ⟨_,rfl⟩
  rw [← eq48] at ag100
  have ev48 : mkEvent s48 f48 = ⟨e.base + addr 48,e.cpu.reg 2,[],none⟩ := by
    unfold mkEvent
    rw [pc48,sp48]
    rfl
  have tail := Walk.last (cr := e.canRead) (s := s48) (i := f48) rfl hs48 eq48 ag100
  rw [ev48] at tail
  refine ⟨u100,s100,⟨?_,?_,?_,?_,?_⟩,seg44 (seg46 tail)⟩
  · rw [eq48]
    change s48.reg 1#5 &&& ~~~(1 : Addr) = _
    rw [ra48];exact _root_.Lantern.Proofs.RISCV64.BuilderPaymentQuorum.mask1_eq_of_even _ v.raEven
  · rw [eq48];exact ra48
  · intro r hr
    rw [eq48]
    by_cases eq : r = 2
    · subst r;exact sp48
    exact save48 _ hr eq
  · rw [eq48]
    change ∀ p, ¬Writable a p → ¬stack e p → s48.mem p = m p
    rw [mem48];exact done.frame
  · rw [eq48]
    change result m a (s48.reg 10#5).toNat s48.mem
    rw [reg48 _ (by decide) (by decide),reg46 _ (by decide) (by decide),mem48]
    exact done.ok

end Lantern.Proofs.RISCV64.GetAncestor
