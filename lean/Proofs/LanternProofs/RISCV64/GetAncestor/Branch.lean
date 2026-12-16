import LanternProofs.RISCV64.GetAncestor.Finish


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

theorem copying (h : Layout false e a l) (v : Valid false e m a) (he : Entry m a)
    (pre : Pre false e m a l u s) (res : Resume false e m a s w t)
    (hz : (t.reg 10#5).toNat = 0)
    (wr : f.mem = store64Mem t.mem (addr a.out) (read64Mem t.mem (low false e + addr 24))) :
    result m a (t.reg 10#5).toNat f.mem ∧
    (∀ p, ¬Writable a p → ¬stack e p → f.mem p = m p) ∧
    read64Mem f.mem (low false e + addr 48) = e.cpu.reg 1 := by
  have ng : a.fork ≠ .gloas := by simpa using h.chosen.symm
  have widthEq : width a = 8 := by simp [width,ng]
  have out := he.outFits
  rw [widthEq] at out
  have inp := (prepared h.chosen v he pre.cells).1
  rw [wr]
  let value := read64Mem t.mem (low false e + addr 24)
  have no := store64Mem_outside t.mem a.out value out
  refine ⟨inp.early he ng res.post.1 ?_ (fun nz => (nz hz).elim),?_,?_⟩
  · intro _
    have fit := (location (lowFit v) (d := 24) (by decide)).2
    refine Eq.trans (u64At_store64Mem _ _ _ out) ?_
    rw [← address (low false e) 24,read64Mem_eq_u64At _ _ fit]
    rfl
  · intro x nw ns
    exact (no x (by simpa [Writable,widthEq] using nw)).trans (res.frame x nw ns)
  · have fit := (location (lowFit v) (d := 48) (by decide)).2
    refine Eq.trans ?_ (savedRA v res)
    change read64Mem _ (low false e + addr 48) = read64Mem _ (low false e + addr 48)
    rw [← address (low false e) 48]
    apply BitVec.eq_of_toNat_eq
    rw [read64Mem_eq_u64At _ _ fit,read64Mem_eq_u64At _ _ fit]
    apply word fit (Nat.le_refl _) (Nat.le_refl _)
    intro x hx
    have ns : stack e x := lowStack v (by simp only [Within,loc,depth,Bool.false_eq_true,↓reduceIte] at hx ⊢;omega)
    exact no x (by simpa [Writable,widthEq] using (v.stackApart _ ns).2.2)

theorem jump {pc base x : Addr} {n : Nat} (eq : pc = base + addr n) :
    (if x ≠ 0 then pc + 6 else pc + 2) = base + addr (if x.toNat = 0 then n+2 else n+6) := by
  rw [eq]
  by_cases h : x = 0
  · simp [h,addr,BitVec.ofNat_add,BitVec.add_assoc]
  · have ne : x.toNat ≠ 0 := by intro hx;exact h (BitVec.eq_of_toNat_eq hx)
    simp [ne,h,addr,BitVec.ofNat_add,BitVec.add_assoc]
    exact h

def hitLog (e : Env) (a : Args) : List Event := [
    ⟨e.base + addr 32,low false e,[],none⟩,
    ⟨e.base + addr 34,low false e,[⟨false,low false e + addr 24,8⟩],none⟩,
    ⟨e.base + addr 36,low false e,[⟨false,low false e + addr 32,8⟩],none⟩,
    ⟨e.base + addr 38,low false e,[],none⟩,
    ⟨e.base + addr 40,low false e,[⟨false,low false e + addr 40,8⟩],none⟩,
    ⟨e.base + addr 42,low false e,[⟨true,addr a.out,8⟩],none⟩]

theorem hit (h : Layout false e a l) (v : Valid false e m a) (he : Entry m a)
    (pre : Pre false e m a l u s) (res : Resume false e m a s w t)
    (hz : (t.reg 10#5).toNat = 0) :
    ∃ z f, Ready false e m a z f ∧ Segment e w t z f (hitLog e a) := by
  obtain ⟨win,al,_⟩ := placed h v
  have read := imageReads h v
  let u32 := w
  let s32 := t
  have b32 := res.board
  have ag32 := res.view
  have ld32 := reload h v res.frame
  have sp32 : s32.reg 2#5 = low false e := res.sp
  have pc32 : s32.pc = e.base + addr 32 := res.pc
  have save32 := res.kept
  have mem32 : s32.mem = t.mem := rfl
  have ax32 : s32.reg 10#5 = t.reg 10#5 := rfl
  obtain ⟨u34,hs32,b34,ag34⟩ := stepf32 u32 s32 e.base l.hi l.lo b32 ag32 win al read ld32 pc32
  obtain ⟨s34,eq32⟩ : ∃ x, x = cpuStep s32 f32 := ⟨_,rfl⟩
  rw [← eq32] at ag34
  have ev32 : mkEvent s32 f32 = ⟨e.base + addr 32,low false e,[],none⟩ := by
    unfold mkEvent
    rw [pc32,sp32]
    rfl
  have seg32 := Segment.one (e := e) (i := f32) (s := s32) rfl rfl hs32 eq32 ag34
  rw [ev32] at seg32
  have reg34 : ∀ x, s34.reg x = s32.reg x := by intro x;rw [eq32];rfl
  have save34 : Saved e s34 := fun x hx ne => (reg34 _).trans (save32 x hx ne)
  have sp34 := (reg34 2#5).trans sp32
  have pc34 : s34.pc = e.base + addr 34 := by
    rw [eq32]
    change (if s32.reg 10#5 ≠ 0 then s32.pc + 6 else s32.pc + 2) = _
    rw [jump pc32,ax32]
    simp only [hz,↓reduceIte]
  have ax34 := (reg34 10#5).trans ax32
  have mem34 : s34.mem = t.mem := by rw [eq32];exact mem32
  have ld34 : Loaded false e l s34 := by unfold Loaded;rw [mem34];exact ld32
  obtain ⟨u36,hs34,b36,ag36⟩ := stepf34 u34 s34 e.base l.hi l.lo b34 ag34 win al read ld34 pc34
    (by rw [sp34]; exact (cell v 24 (by decide) (by decide)).1)
    (by rw [sp34]; exact (cell v 24 (by decide) (by decide)).2.1)
    (by rw [sp34]; exact (cell v 24 (by decide) (by decide)).2.2)
  obtain ⟨s36,eq34⟩ : ∃ x, x = cpuStep s34 f34 := ⟨_,rfl⟩
  rw [← eq34] at ag36
  have ev34 : mkEvent s34 f34 = ⟨e.base + addr 34,low false e,[⟨false,low false e + addr 24,8⟩],none⟩ := by
    unfold mkEvent
    rw [pc34,sp34]
    change Event.mk _ _ [⟨false,s34.reg 2#5 + 24#64,8⟩] none = _
    rw [sp34]
  have seg34 := Segment.one (e := e) (i := f34) (s := s34) rfl rfl hs34 eq34 ag36
  rw [ev34] at seg34
  have reg36 : ∀ x, x ≠ 0#5 → x ≠ 11#5 → s36.reg x = s34.reg x := by
    intro x nz ne
    rw [eq34]
    exact cpuPut_reg_ne (cpuAdvance s34 2) nz ne (read64Mem s34.mem (s34.reg 2#5 + 24#64))
  have save36 := regKept (r := 11#5) (by decide) save34 reg36
  have val36 : s36.reg 11#5 = read64Mem s34.mem (s34.reg 2#5 + 24#64) := by
    rw [eq34]
    exact cpuPut_reg_eq (cpuAdvance s34 2) (r := 11#5) (by decide) (read64Mem s34.mem (s34.reg 2#5 + 24#64))
  have sp36 := (reg36 2#5 (by decide) (by decide)).trans sp34
  have pc36 : s36.pc = e.base + addr 36 := by
    rw [eq34]
    exact advance pc34 2
  have ax36 := (reg36 10#5 (by decide) (by decide)).trans ax34
  have mem36 : s36.mem = t.mem := by rw [eq34];exact mem34
  have ld36 : Loaded false e l s36 := by unfold Loaded;rw [mem36];exact ld32
  obtain ⟨u38,hs36,b38,ag38⟩ := stepf36 u36 s36 e.base l.hi l.lo b36 ag36 win al read ld36 pc36
    (by rw [sp36]; exact (cell v 32 (by decide) (by decide)).1)
    (by rw [sp36]; exact (cell v 32 (by decide) (by decide)).2.1)
    (by rw [sp36]; exact (cell v 32 (by decide) (by decide)).2.2)
  obtain ⟨s38,eq36⟩ : ∃ x, x = cpuStep s36 f36 := ⟨_,rfl⟩
  rw [← eq36] at ag38
  have ev36 : mkEvent s36 f36 = ⟨e.base + addr 36,low false e,[⟨false,low false e + addr 32,8⟩],none⟩ := by
    unfold mkEvent
    rw [pc36,sp36]
    change Event.mk _ _ [⟨false,s36.reg 2#5 + 32#64,8⟩] none = _
    rw [sp36]
  have seg36 := Segment.one (e := e) (i := f36) (s := s36) rfl rfl hs36 eq36 ag38
  rw [ev36] at seg36
  have reg38 : ∀ x, x ≠ 0#5 → x ≠ 7#5 → s38.reg x = s36.reg x := by
    intro x nz ne
    rw [eq36]
    exact cpuPut_reg_ne (cpuAdvance s36 2) nz ne (read64Mem s36.mem (s36.reg 2#5 + 32#64))
  have save38 := regKept (r := 7#5) (by decide) save36 reg38
  have val38 : s38.reg 7#5 = read64Mem s36.mem (s36.reg 2#5 + 32#64) := by
    rw [eq36]
    exact cpuPut_reg_eq (cpuAdvance s36 2) (r := 7#5) (by decide) (read64Mem s36.mem (s36.reg 2#5 + 32#64))
  have sp38 := (reg38 2#5 (by decide) (by decide)).trans sp36
  have pc38 : s38.pc = e.base + addr 38 := by
    rw [eq36]
    exact advance pc36 2
  have ax38 := (reg38 10#5 (by decide) (by decide)).trans ax36
  have mem38 : s38.mem = t.mem := by rw [eq36];exact mem36
  have ld38 : Loaded false e l s38 := by unfold Loaded;rw [mem38];exact ld32
  obtain ⟨u40,hs38,b40,ag40⟩ := stepf38 u38 s38 e.base l.hi l.lo b38 ag38 win al read ld38 pc38
  obtain ⟨s40,eq38⟩ : ∃ x, x = cpuStep s38 f38 := ⟨_,rfl⟩
  rw [← eq38] at ag40
  have ev38 : mkEvent s38 f38 = ⟨e.base + addr 38,low false e,[],none⟩ := by
    unfold mkEvent
    rw [pc38,sp38]
    rfl
  have seg38 := Segment.one (e := e) (i := f38) (s := s38) rfl rfl hs38 eq38 ag40
  rw [ev38] at seg38
  have reg40 : ∀ x, s40.reg x = s38.reg x := by intro x;rw [eq38];rfl
  have save40 : Saved e s40 := fun x hx ne => (reg40 _).trans (save38 x hx ne)
  have sp40 := (reg40 2#5).trans sp38
  have pc40 : s40.pc = e.base + addr 40 := by
    rw [eq38]
    change (if s38.reg 10#5 ≠ 0 then s38.pc + 6 else s38.pc + 2) = _
    rw [jump pc38,ax38]
    simp only [hz,↓reduceIte]
  have ax40 := (reg40 10#5).trans ax38
  have mem40 : s40.mem = t.mem := by rw [eq38];exact mem38
  have ld40 : Loaded false e l s40 := by unfold Loaded;rw [mem40];exact ld32
  obtain ⟨u42,hs40,b42,ag42⟩ := stepf40 u40 s40 e.base l.hi l.lo b40 ag40 win al read ld40 pc40
    (by rw [sp40]; exact (cell v 40 (by decide) (by decide)).1)
    (by rw [sp40]; exact (cell v 40 (by decide) (by decide)).2.1)
    (by rw [sp40]; exact (cell v 40 (by decide) (by decide)).2.2)
  obtain ⟨s42,eq40⟩ : ∃ x, x = cpuStep s40 f40 := ⟨_,rfl⟩
  rw [← eq40] at ag42
  have ev40 : mkEvent s40 f40 = ⟨e.base + addr 40,low false e,[⟨false,low false e + addr 40,8⟩],none⟩ := by
    unfold mkEvent
    rw [pc40,sp40]
    change Event.mk _ _ [⟨false,s40.reg 2#5 + 40#64,8⟩] none = _
    rw [sp40]
  have seg40 := Segment.one (e := e) (i := f40) (s := s40) rfl rfl hs40 eq40 ag42
  rw [ev40] at seg40
  have reg42 : ∀ x, x ≠ 0#5 → x ≠ 13#5 → s42.reg x = s40.reg x := by
    intro x nz ne
    rw [eq40]
    exact cpuPut_reg_ne (cpuAdvance s40 2) nz ne (read64Mem s40.mem (s40.reg 2#5 + 40#64))
  have save42 := regKept (r := 13#5) (by decide) save40 reg42
  have val42 : s42.reg 13#5 = read64Mem s40.mem (s40.reg 2#5 + 40#64) := by
    rw [eq40]
    exact cpuPut_reg_eq (cpuAdvance s40 2) (r := 13#5) (by decide) (read64Mem s40.mem (s40.reg 2#5 + 40#64))
  have sp42 := (reg42 2#5 (by decide) (by decide)).trans sp40
  have pc42 : s42.pc = e.base + addr 42 := by
    rw [eq40]
    exact advance pc40 2
  have ax42 := (reg42 10#5 (by decide) (by decide)).trans ax40
  have mem42 : s42.mem = t.mem := by rw [eq40];exact mem40
  have ld42 : Loaded false e l s42 := by unfold Loaded;rw [mem42];exact ld32
  have out42 : s42.reg 13#5 = addr a.out := by
    rw [val42,sp40,mem40]
    exact slotRead (d := 40) (lowFit v) (by decide) res.slots (by simp [keptSlots])
  have value42 : s42.reg 11#5 = read64Mem t.mem (low false e + addr 24) := by
    rw [reg42 _ (by decide) (by decide),reg40,reg38 _ (by decide) (by decide),val36,mem34,sp34]
  have ng : a.fork ≠ .gloas := by simpa using h.chosen.symm
  have wo : width a = 8 := by simp [width,ng]
  have fit := he.outFits
  rw [wo] at fit
  obtain ⟨u44,hs42,b44,ag44⟩ := stepf42 u42 s42 e.base l.hi l.lo b42 ag42 win al read ld42 pc42
    (by rw [BitVec.add_zero,out42,← wo];exact h.out)
    (by rw [BitVec.add_zero,out42,addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by unfold Fits at fit;omega : a.out < 2^64)];exact he.outAligned)
  obtain ⟨s44,eq42⟩ : ∃ x, x = cpuStep s42 f42 := ⟨_,rfl⟩
  rw [← eq42] at ag44
  have ev42 : mkEvent s42 f42 = ⟨e.base + addr 42,low false e,[⟨true,addr a.out,8⟩],none⟩ := by
    unfold mkEvent
    rw [pc42,sp42]
    change Event.mk _ _ [⟨true,s42.reg 13#5 + 0#64,8⟩] none = _
    rw [BitVec.add_zero,out42]
  have seg42 := Segment.one (e := e) (i := f42) (s := s42) rfl rfl hs42 eq42 ag44
  rw [ev42] at seg42
  have reg44 : ∀ x, s44.reg x = s42.reg x := by intro x;rw [eq42];rfl
  have save44 : Saved e s44 := fun x hx ne => (reg44 _).trans (save42 x hx ne)
  have sp44 := (reg44 2#5).trans sp42
  have pc44 : s44.pc = e.base + addr 44 := by
    rw [eq42]
    exact advance pc42 2
  have ax44 := (reg44 10#5).trans ax42
  have mem44 : s44.mem = store64Mem t.mem (addr a.out) (read64Mem t.mem (low false e + addr 24)) := by
    rw [eq42]
    change store64Mem s42.mem (s42.reg 13#5) (s42.reg 11#5) = _
    rw [mem42,out42,value42]
  obtain ⟨ok,fr,ret⟩ := copying h v he pre res hz mem44
  have trace := seg32.join (seg34.join (seg36.join (seg38.join (seg40.join (seg42)))))
  exact ⟨u44,s44,⟨b44,ag44,pc44,sp44,save44,ret,fr,by rw [ax44];exact ok⟩,trace⟩

def missLog (e : Env) (_a : Args) : List Event := [
    ⟨e.base + addr 32,low false e,[],none⟩,
    ⟨e.base + addr 38,low false e,[],none⟩]

theorem miss (h : Layout false e a l) (v : Valid false e m a) (he : Entry m a)
    (pre : Pre false e m a l u s) (res : Resume false e m a s w t)
    (hz : (t.reg 10#5).toNat ≠ 0) :
    ∃ z f, Ready false e m a z f ∧ Segment e w t z f (missLog e a) := by
  obtain ⟨win,al,_⟩ := placed h v
  have read := imageReads h v
  let u32 := w
  let s32 := t
  have b32 := res.board
  have ag32 := res.view
  have ld32 := reload h v res.frame
  have sp32 : s32.reg 2#5 = low false e := res.sp
  have pc32 : s32.pc = e.base + addr 32 := res.pc
  have save32 := res.kept
  have mem32 : s32.mem = t.mem := rfl
  have ax32 : s32.reg 10#5 = t.reg 10#5 := rfl
  obtain ⟨u38,hs32,b38,ag38⟩ := stepf32 u32 s32 e.base l.hi l.lo b32 ag32 win al read ld32 pc32
  obtain ⟨s38,eq32⟩ : ∃ x, x = cpuStep s32 f32 := ⟨_,rfl⟩
  rw [← eq32] at ag38
  have ev32 : mkEvent s32 f32 = ⟨e.base + addr 32,low false e,[],none⟩ := by
    unfold mkEvent
    rw [pc32,sp32]
    rfl
  have seg32 := Segment.one (e := e) (i := f32) (s := s32) rfl rfl hs32 eq32 ag38
  rw [ev32] at seg32
  have reg38 : ∀ x, s38.reg x = s32.reg x := by intro x;rw [eq32];rfl
  have save38 : Saved e s38 := fun x hx ne => (reg38 _).trans (save32 x hx ne)
  have sp38 := (reg38 2#5).trans sp32
  have pc38 : s38.pc = e.base + addr 38 := by
    rw [eq32]
    change (if s32.reg 10#5 ≠ 0 then s32.pc + 6 else s32.pc + 2) = _
    rw [jump pc32,ax32]
    simp only [hz,↓reduceIte]
  have ax38 := (reg38 10#5).trans ax32
  have mem38 : s38.mem = t.mem := by rw [eq32];exact mem32
  have ld38 : Loaded false e l s38 := by unfold Loaded;rw [mem38];exact ld32
  obtain ⟨u44,hs38,b44,ag44⟩ := stepf38 u38 s38 e.base l.hi l.lo b38 ag38 win al read ld38 pc38
  obtain ⟨s44,eq38⟩ : ∃ x, x = cpuStep s38 f38 := ⟨_,rfl⟩
  rw [← eq38] at ag44
  have ev38 : mkEvent s38 f38 = ⟨e.base + addr 38,low false e,[],none⟩ := by
    unfold mkEvent
    rw [pc38,sp38]
    rfl
  have seg38 := Segment.one (e := e) (i := f38) (s := s38) rfl rfl hs38 eq38 ag44
  rw [ev38] at seg38
  have reg44 : ∀ x, s44.reg x = s38.reg x := by intro x;rw [eq38];rfl
  have save44 : Saved e s44 := fun x hx ne => (reg44 _).trans (save38 x hx ne)
  have sp44 := (reg44 2#5).trans sp38
  have pc44 : s44.pc = e.base + addr 44 := by
    rw [eq38]
    change (if s38.reg 10#5 ≠ 0 then s38.pc + 6 else s38.pc + 2) = _
    rw [jump pc38,ax38]
    simp only [hz,↓reduceIte]
  have ax44 := (reg44 10#5).trans ax38
  have mem44 : s44.mem = t.mem := by rw [eq38];exact mem38
  have trace := seg32.join (seg38)
  refine ⟨u44,s44,⟨b44,ag44,pc44,sp44,save44,?_,?_,?_⟩,trace⟩
  · rw [mem44];exact savedRA v res
  · rw [mem44];exact res.frame
  · rw [mem44,ax44]
    have ng : a.fork ≠ .gloas := by simpa using h.chosen.symm
    refine (prepared h.chosen v he pre.cells).1.early he ng res.post.1
      (fun eq => (hz eq).elim) ?_
    intro _ x w
    have ns : ¬stack e x := fun st => (v.stackApart _ st).2.2 w
    refine (res.post.2 _ ?_).trans (pre.cells.outside _ ns)
    intro ww
    simp only [Ancestor.Writable,inner,ite_eq_right ng,tmp,loc,Within] at ww
    exact ns (lowStack v (by simp [Within,depth];omega))

end Lantern.Proofs.RISCV64.GetAncestor
