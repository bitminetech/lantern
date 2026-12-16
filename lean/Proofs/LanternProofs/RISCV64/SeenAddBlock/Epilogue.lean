import LanternProofs.RISCV64.SeenAddBlock.Copy

noncomputable section
namespace Lantern.Proofs.RISCV64.SeenAddBlock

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

open Lantern.Reference.SeenAddBlock

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

set_option maxRecDepth 120000
set_option linter.unusedSimpArgs false

open _root_.Lantern.Proofs.RISCV64.BaseReward (access0_of_mod2_local sail_update_even retire_store_8_expanded signExtend_auipc_shift
  read64Mem_congr read64Mem_store64Mem apart_of_not_both_within apart_zero_of_mod8 addr_add_nat pc_step
  cpuPut_reg_ne cpuPut_reg_eq lp64d_preserved_ne mask1_eq_of_even canReadSpan_of ramWindow_of_canRead8
  byteIn Saved)
open _root_.Lantern.RISCV64.lantern_get_total_active_balance (isRet isCall SailDWalk iAuipc iJalr)

variable {e d : Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : CPU} {u w z : SailMachine}



structure Post (e : Env) (m : Lantern.Reference.Memory) (a : Args) (s : CPU) : Prop where
  caller : read64Mem s.mem (cell e a (save a)) = e.cpu.reg 1#5
  outside : Unchanged (stack e) m a s.mem
  valid : result m a (s.reg 10#5).toNat s.mem

variable {s0 : CPU} {u0 : SailMachine}

def epiEv (e : Env) (a : Args) (j : Nat) : List Event :=
  [⟨e.base + addr j,frame e a,[⟨false,cell e a (save a),8⟩],none⟩,⟨e.base + addr (j+2),frame e a,[],none⟩,
    ⟨e.base + addr (j+2+2),sp e,[],none⟩]

theorem leaveFrame {j : Nat} (h : Layout e a l) (v : Valid e m a) (ready : Cursor e a l u0 s0 j)
    (post : Post e m a s0) (ld : At l j 2 op7086) (add : At l (j+2) 2 op6165) (ret : At l (j+2+2) 2 op8082) :
    ∃ u s, Walk e.canRead u0 s0 u s (epiEv e a j) ∧ Returned e ⟨u,s⟩ ∧ ScalarBoard u ∧ Post e m a s := by
  have dim := dims a
  have H0 := ready.act h v
  have ret0 := retire_7086 H0 (by rw [ready.stack];exact cellWin v 96 (by omega))
    (by rw [ready.stack];exact cellAligned v 96 (by omega) (by decide))
    (by rw [ready.stack];exact cellSpan v 96 (by omega))
  obtain ⟨u1,s1,R1,p0,mem1,val1,reg1⟩ := putStep (pc := j+2) h v ready ld ret0 1#5
    (read64Mem s0.mem (cell e a (save a))) [⟨false,cell e a (save a),8⟩]
    (by decide) (by decide) (by decide) (by rfl) (by rfl)
    (by unfold cell;rw [← ready.stack];rfl)
    (by unfold cell;rw [← ready.stack];rfl)
    (by rfl)
  have ra1 := val1.trans post.caller
  have H1 := R1.act h v
  have ret1 := retire_6165 H1
  have step1 : cpuStep s1 (op6165) = cpuPut (cpuAdvance s1 2) 2#5 (s1.reg 2#5 + addr (own a)) := by
    rfl
  obtain ⟨b1,a1,pc1,sp1,save1,ld1⟩ := R1
  obtain ⟨u2,hs1,b2,a2⟩ := execute H1 pc1 add ret1
  obtain ⟨s2,eq1⟩ : ∃ x, x = cpuStep s1 (op6165) := ⟨_,rfl⟩
  rw [← eq1] at a2
  have event1 : mkEvent s1 (op6165) = ⟨e.base + addr (j+2),frame e a,[],none⟩ := by
    have aux : mkEvent s1 (op6165) = ⟨s1.pc,s1.reg 2#5,[],none⟩ := by rfl
    rw [aux,pc1,sp1]
  have p1 := Segment.one (e := e) (i := (op6165)) (s := s1) (by rfl) (by rfl) hs1 eq1 a2
  rw [event1] at p1
  have reg2 : ∀ x, x ≠ 0#5 → x ≠ 2#5 → s2.reg x = s1.reg x := by
    intro x nz ne
    rw [eq1,step1]
    exact cpuPut_reg_ne (cpuAdvance s1 2) nz ne (s1.reg 2#5 + addr (own a))
  have save2 := regKept (r := 2#5) (by decide) save1 reg2
  have val2 : s2.reg 2#5 = s1.reg 2#5 + addr (own a) := by
    rw [eq1,step1]
    exact cpuPut_reg_eq (cpuAdvance s1 2) (r := 2#5) (by decide) (s1.reg 2#5 + addr (own a))
  have mem2 : s2.mem = s1.mem := by rw [eq1,step1];rfl
  have pc2 : s2.pc = e.base + addr (j+2+2) := by
    rw [eq1,step1]
    change s1.pc + BitVec.ofNat 64 2 = _
    rw [pc1,pc_step] <;> (rfl)
  have ld2 : Loaded e l s2 := by unfold Loaded; rw [mem2]; exact ld1
  have sp2 : s2.reg 2#5 = sp e := by rw [val2,sp1,frame,BitVec.sub_add_cancel]
  have ra2 : s2.reg 1#5 = e.cpu.reg 1#5 := by rw [reg2 _ (by decide) (by decide),ra1]
  have even : (s2.reg 1#5).toNat % 2 = 0 := ra2.symm ▸ v.raEven
  have H2 := active h v b2 a2 ld2
  obtain ⟨u3,hs2,b3,a3⟩ := execute H2 pc2 ret (retire_8082 H2 even)
  obtain ⟨s3,eq2⟩ : ∃ x, x = cpuStep s2 op8082 := ⟨_,rfl⟩
  rw [← eq2] at a3
  have event2 : mkEvent s2 op8082 = ⟨e.base + addr (j+2+2),sp e,[],none⟩ := by
    change Event.mk s2.pc (s2.reg 2#5) [] none = _
    rw [pc2,sp2]
  have last : Walk e.canRead u2 s2 u3 s3 [mkEvent s2 op8082] := .last rfl hs2 eq2 a3
  rw [event2] at last
  have done : s3 = { s2 with pc := e.cpu.reg 1#5 } := by
    rw [eq2]
    change { s2 with pc := s2.reg 1#5 &&& ~~~(1 : Addr) } = _
    rw [mask1_eq_of_even _ even,ra2]
  refine ⟨_,_,p0 (p1 last),⟨?_,?_⟩,b3,?_,?_,?_⟩
  · rw [done]; rfl
  · intro x hx
    rw [done]
    by_cases hx2 : x = 2
    · subst x; exact sp2
    exact save2 _ hx hx2
  · rw [done]; change read64Mem s2.mem _ = _
    rw [mem2,mem1]; exact post.caller
  · rw [done]; change ∀ p, _ → _ → s2.mem p = _
    rw [mem2,mem1]; exact post.outside
  · rw [done]; change result m a (s2.reg 10#5).toNat s2.mem
    rw [mem2,mem1,reg2 _ (by decide) (by decide),reg1 _ (by decide) (by decide)]
    with_reducible exact post.valid

end Lantern.Proofs.RISCV64.SeenAddBlock
