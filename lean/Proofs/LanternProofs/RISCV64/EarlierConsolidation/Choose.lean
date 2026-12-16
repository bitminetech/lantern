import LanternProofs.RISCV64.EarlierConsolidation.Load

noncomputable section
set_option maxRecDepth 262144

namespace Lantern.Proofs.RISCV64.EarlierConsolidation

open Lantern.Proofs.RISCV64.BalanceChurn (cpuPut_reg_eq cpuPut_reg_ne cpuStep mkEvent pc_step)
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

open Lantern.Reference.EarlierConsolidation

variable {e d : Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : CPU} {u w z : SailMachine}


theorem step_sub {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base (extent)) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat (extent) p → canRead p 1 = true)
    (hCode : ∀ i < (length), s.mem (base + BitVec.ofNat 64 i) = linkedByte hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 (body + 24)) :
    ∃ m', stepScalar.run m = .ok (some iSub) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iSub) := by
  obtain ⟨hm2,hWin4,hSpan4,hSpan2,hSpan2b⟩ := caller_base_pre hPlaced hBase4 hImgRead hPc
    (by decide) (by decide)
  have hw32 : readValue s.mem s.pc 4 = 0x406282b3#32 := by
    rw [hPc, read32_linked s base hi lo (body + 24) (by decide) hCode]
    simp [linkedByte,body] <;> decide
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hPc, read16_linked s base hi lo (body + 24) (by decide) hCode]
    simp [linkedByte,body] <;> decide

  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have he := exec_RTYPE next s (hAgree.regs.next pc') 6#5 5#5 5#5 .SUB
  obtain ⟨m',hret,hb',ha'⟩ :=
    retire_gpr m s hAgree hBoard 4 iSub 5#5 (s.reg 5#5 - s.reg 6#5) he
  exact ⟨m',stepScalar_base m m' s hAgree hBoard hm2 hWin4 hSpan4 hSpan2 hSpan2b
    0x406282b3#32 hw32 hnrvc iSub (dec_sub m hBoard) hret,hb',ha'⟩

def selectEv (e : Env) (m : Lantern.Reference.Memory) (a : Args) : List Event :=
  if cap .balance m a < Lantern.Reference.BalanceChurn.rounded .balance m a then [⟨e.base + BitVec.ofNat 64 (body + 18),frame e,[],none⟩]
  else [⟨e.base + BitVec.ofNat 64 (body + 18),frame e,[],none⟩,⟨e.base + BitVec.ofNat 64 (body + 22),frame e,[],none⟩]

theorem selectMin (h : Layout e a l) (v : Valid e m a) (ready : Ready e l u0 s0 (body + 18))
    (q : (s0.reg 5#5).toNat = Lantern.Reference.BalanceChurn.rounded .balance m a) (low : (s0.reg 6#5).toNat = cap .balance m a) :
    ∃ u s, Segment e u0 s0 u s (selectEv e m a) ∧ Ready e l u s (body + 24) ∧
      s.mem = s0.mem ∧ (s.reg 5#5).toNat = full m a ∧ (s.reg 6#5).toNat = capped m a := by
  obtain ⟨win,al,_⟩ := placed h v
  have read := imageReads h v
  obtain ⟨b0,a0,pc0,sp0,save0,ld0⟩ := ready
  obtain ⟨u1,hs0,b1,a1⟩ := step_bltu u0 s0 e.base l.hi l.lo b0 a0 win al read ld0 pc0
  obtain ⟨s1,eq0⟩ : ∃ x, x = cpuStep s0 iBltu := ⟨_,rfl⟩
  rw [← eq0] at a1
  have event0 : mkEvent s0 iBltu = ⟨e.base + BitVec.ofNat 64 (body + 18),frame e,[],none⟩ := by
    unfold mkEvent _root_.Lantern.RISCV64.lantern_get_total_active_balance.mkEvent
    rw [pc0,sp0]
    rfl
  have p0 := Segment.one (e := e) (i := iBltu) (s := s0) rfl rfl hs0 eq0 a1
  rw [event0] at p0
  have reg1 : ∀ x, s1.reg x = s0.reg x := by intro x; rw [eq0]; rfl
  have save1 : Saved e s1 := by intro x hx nx; rw [reg1]; exact save0 x hx nx
  have sp1 : s1.reg 2#5 = frame e := by rw [reg1,sp0]
  have mem1 : s1.mem = s0.mem := by rw [eq0]; rfl
  have next : s1.pc = if cap .balance m a < Lantern.Reference.BalanceChurn.rounded .balance m a then e.base + BitVec.ofNat 64 (body + 24)
      else e.base + BitVec.ofNat 64 (body + 22) := by
    rw [eq0]
    change (if (s0.reg 6#5).toNat < (s0.reg 5#5).toNat then s0.pc + BitVec.ofNat 64 6
      else s0.pc + BitVec.ofNat 64 4) = _
    rw [pc0,pc_step,pc_step,q,low]
  have ld1 : Loaded e l s1 := by unfold Loaded; rw [mem1]; exact ld0
  unfold selectEv capped Lantern.Reference.ActivationChurn.limit
  by_cases ht : cap .balance m a < Lantern.Reference.BalanceChurn.rounded .balance m a
  · rw [ite_eq_left ht] at next ⊢
    refine ⟨_,_,p0,⟨b1,a1,next,sp1,save1,ld1⟩,mem1,by rw [reg1]; exact q,?_⟩
    rw [reg1,low]
    exact (Nat.min_eq_left (Nat.le_of_lt ht)).symm
  rw [ite_eq_right ht] at next ⊢
  have pc1 := next
  obtain ⟨u2,hs1,b2,a2⟩ := step_cmv6_5 u1 s1 e.base l.hi l.lo b1 a1 win al read ld1 pc1
  obtain ⟨s2,eq1⟩ : ∃ x, x = cpuStep s1 iCmv6_5 := ⟨_,rfl⟩
  rw [← eq1] at a2
  have event1 : mkEvent s1 iCmv6_5 = ⟨e.base + BitVec.ofNat 64 (body + 22),frame e,[],none⟩ := by
    unfold mkEvent _root_.Lantern.RISCV64.lantern_get_total_active_balance.mkEvent
    rw [pc1,sp1]
    rfl
  have p1 := Segment.one (e := e) (i := iCmv6_5) (s := s1) rfl rfl hs1 eq1 a2
  rw [event1] at p1
  have reg2 : ∀ x, x ≠ 0#5 → x ≠ 6#5 → s2.reg x = s1.reg x := by
    intro x nz ne
    rw [eq1]
    exact cpuPut_reg_ne (cpuAdvance s1 2) nz ne (s1.reg 5#5)
  have save2 := regKept (r := 6#5) (by decide) save1 reg2
  have val2 : s2.reg 6#5 = s1.reg 5#5 := by
    rw [eq1]
    exact cpuPut_reg_eq (cpuAdvance s1 2) (r := 6#5) (by decide) (s1.reg 5#5)
  have sp2 : s2.reg 2#5 = frame e := by rw [reg2 _ (by decide) (by decide),sp1]
  have mem2 : s2.mem = s1.mem := by rw [eq1]; rfl
  have pc2 : s2.pc = e.base + BitVec.ofNat 64 (body + 24) := by
    rw [eq1]
    change s1.pc + BitVec.ofNat 64 2 = _
    rw [pc1,pc_step] <;> rfl
  have ld2 : Loaded e l s2 := by unfold Loaded; rw [mem2]; exact ld1
  refine ⟨_,_,p0.join p1,⟨b2,a2,pc2,sp2,save2,ld2⟩,mem2.trans mem1,?_,?_⟩
  · rw [reg2 _ (by decide) (by decide),reg1]; exact q
  rw [val2,reg1,q]
  exact (Nat.min_eq_right (Nat.le_of_not_gt ht)).symm

def chooseEv (e : Env) (m : Lantern.Reference.Memory) (a : Args) : List Event :=
  selectEv e m a ++ [⟨e.base + BitVec.ofNat 64 (body + 24),frame e,[],none⟩]

theorem chooseMin (h : Layout e a l) (v : Valid e m a) (ready : Ready e l u0 s0 (body + 18))
    (q : (s0.reg 5#5).toNat = Lantern.Reference.BalanceChurn.rounded .balance m a) (low : (s0.reg 6#5).toNat = cap .balance m a) :
    ∃ u s, Segment e u0 s0 u s (chooseEv e m a) ∧ Ready e l u s (body + 28) ∧
      s.mem = s0.mem ∧ (s.reg 5#5).toNat = difference m a := by
  obtain ⟨win,al,_⟩ := placed h v
  have read := imageReads h v
  obtain ⟨u1,s1,p0,rd1,mem1,val5,val6⟩ := selectMin h v ready q low
  obtain ⟨b1,a1,pc1,sp1,save1,ld1⟩ := rd1
  obtain ⟨u2,hs1,b2,a2⟩ := step_sub u1 s1 e.base l.hi l.lo b1 a1 win al read ld1 pc1
  obtain ⟨s2,eq1⟩ : ∃ x, x = cpuStep s1 iSub := ⟨_,rfl⟩
  rw [← eq1] at a2
  have event1 : mkEvent s1 iSub = ⟨e.base + BitVec.ofNat 64 (body + 24),frame e,[],none⟩ := by
    unfold mkEvent _root_.Lantern.RISCV64.lantern_get_total_active_balance.mkEvent
    rw [pc1,sp1]
    rfl
  have p1 := Segment.one (e := e) (i := iSub) (s := s1) rfl rfl hs1 eq1 a2
  rw [event1] at p1
  have reg2 : ∀ x, x ≠ 0#5 → x ≠ 5#5 → s2.reg x = s1.reg x := by
    intro x nz ne
    rw [eq1]
    exact cpuPut_reg_ne (cpuAdvance s1 4) nz ne (s1.reg 5#5 - s1.reg 6#5)
  have save2 := regKept (r := 5#5) (by decide) save1 reg2
  have val2 : s2.reg 5#5 = s1.reg 5#5 - s1.reg 6#5 := by
    rw [eq1]
    exact cpuPut_reg_eq (cpuAdvance s1 4) (r := 5#5) (by decide) (s1.reg 5#5 - s1.reg 6#5)
  have sp2 : s2.reg 2#5 = frame e := by rw [reg2 _ (by decide) (by decide),sp1]
  have mem2 : s2.mem = s1.mem := by rw [eq1]; rfl
  have pc2 : s2.pc = e.base + BitVec.ofNat 64 (body + 28) := by
    rw [eq1]
    change s1.pc + BitVec.ofNat 64 4 = _
    rw [pc1,pc_step] <;> rfl
  have ld2 : Loaded e l s2 := by unfold Loaded; rw [mem2]; exact ld1
  refine ⟨_,_,p0.join p1,⟨b2,a2,pc2,sp2,save2,ld2⟩,mem2.trans mem1,?_⟩
  have le := capped_le m a
  have bound : full m a < 2^64 := val5 ▸ (s1.reg 5#5).isLt
  rw [val2,BitVec.toNat_sub,val5,val6]
  change _ = full m a - capped m a
  omega

end Lantern.Proofs.RISCV64.EarlierConsolidation
