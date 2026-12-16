import LanternProofs.RISCV64.ValidatorReward.Store

noncomputable section
namespace Lantern.Proofs.RISCV64.ValidatorReward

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

open Lantern.Reference.GetBaseReward

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000


set_option maxRecDepth 120000
set_option linter.unusedSimpArgs false

open _root_.Lantern.Proofs.RISCV64.BaseReward (access0_of_mod2_local sail_update_even retire_store_8_expanded signExtend_auipc_shift
  read64Mem_congr read64Mem_store64Mem apart_of_not_both_within apart_zero_of_mod8 addr_add_nat pc_step
  cpuPut_reg_ne cpuPut_reg_eq lp64d_preserved_ne mask1_eq_of_even canReadSpan_of ramWindow_of_canRead8
  byteIn Saved)
open _root_.Lantern.RISCV64.lantern_get_total_active_balance (isRet isCall SailDWalk iAuipc iJalr)
variable {e d viewer : Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : CPU} {u w z : SailMachine}

open _root_.Lantern.Proofs.RISCV64.BaseReward (visible span8 readsAt activeReadsEq mem_stackUse_le_of_foldl agreed)

open BalanceCall (Inputs inputs status)

open GetTotalActiveBalance (validatorsOffset validatorsCountOffset validatorsPartOffset)

variable {s0 : CPU} {u0 : SailMachine}
def epiEv (e : Env) (a : Args) (l : Site) : List Event :=
  [⟨e.base + addr (off106 l),frame e a,[⟨false,cell e a (save a),8⟩],none⟩,⟨e.base + addr (off108 l),frame e a,[],none⟩,⟨e.base + addr (off110 l),sp e,[],none⟩]

theorem leaveFrame (h : Layout e a l) (v : Valid e m a) (ready : Ready e a l u0 s0 (off106 l))
    (post : Post e m a s0) :
    ∃ u s, Walk e.canRead u0 s0 u s (epiEv e a l) ∧ Returned e ⟨u,s⟩ ∧ ScalarBoard u ∧ Post e m a s := by
  have dim := dims a
  have H0 := ready.act h v
  have ret0 : Retires e 2 (i106 l) u0 s0 := by
    unfold i106;split
    next hk =>
      have own64 : own a = 64 := by unfold own;rw [← h.fork,hk];rfl
      exact retire_70c2 H0 (by rw [ready.stack];exact cellWin v 48 (by omega))
        (by rw [ready.stack];exact cellAligned v 48 (by omega) (by decide))
        (by rw [ready.stack];exact cellSpan v 48 (by omega))
    next =>
      exact retire_7082 H0 (by rw [ready.stack];exact cellWin v 32 (by omega))
        (by rw [ready.stack];exact cellAligned v 32 (by omega) (by decide))
        (by rw [ready.stack];exact cellSpan v 32 (by omega))
  obtain ⟨u1,s1,R1,p0,mem1,val1,reg1⟩ := putStep (pc := off108 l) h v ready (at106 l) ret0 1#5
    (read64Mem s0.mem (cell e a (save a))) [⟨false,cell e a (save a),8⟩]
    (by decide) (by decide) (by decide) (by unfold i106;split <;> rfl) (by unfold i106;split <;> rfl)
    (by unfold cell;rw [← ready.stack];unfold i106 save own;rw [← h.fork];cases l.k <;> rfl)
    (by unfold cell;rw [← ready.stack];unfold i106 save own;rw [← h.fork];cases l.k <;> rfl)
    (by unfold off106 off108;cases l.k <;> cases l.preset <;> rfl)
  have ra1 := val1.trans post.caller
  have H1 := R1.act h v
  have ret1 : Retires e 2 (i108 l) u1 s1 := by
    unfold i108;split
    · exact retire_6121 H1
    · exact retire_6145 H1
  have step1 : cpuStep s1 (i108 l) = cpuPut (cpuAdvance s1 2) 2#5 (s1.reg 2#5 + addr (own a)) := by
    unfold i108 own;rw [← h.fork];cases l.k <;> rfl
  obtain ⟨b1,a1,pc1,sp1,save1,ld1⟩ := R1
  obtain ⟨u2,hs1,b2,a2⟩ := execute H1 pc1 (at108 l) ret1
  obtain ⟨s2,eq1⟩ : ∃ x, x = cpuStep s1 (i108 l) := ⟨_,rfl⟩
  rw [← eq1] at a2
  have event1 : mkEvent s1 (i108 l) = ⟨e.base + addr (off108 l),frame e a,[],none⟩ := by
    have aux : mkEvent s1 (i108 l) = ⟨s1.pc,s1.reg 2#5,[],none⟩ := by unfold i108;split <;> rfl
    rw [aux,pc1,sp1]
  have p1 := Segment.one (e := e) (i := (i108 l)) (s := s1) (by unfold i108;split <;> first | rfl | split <;> rfl) (by unfold i108;split <;> first | rfl | split <;> rfl) hs1 eq1 a2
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
  have pc2 : s2.pc = e.base + addr (off110 l) := by
    rw [eq1,step1]
    change s1.pc + BitVec.ofNat 64 2 = _
    rw [pc1,BitVec.add_assoc] <;> (unfold off108 off110;cases l.k <;> cases l.preset <;> rfl)
  have ld2 : Loaded e l s2 := by unfold Loaded; rw [mem2]; exact ld1
  have sp2 : s2.reg 2#5 = sp e := by rw [val2,sp1,frame,BitVec.sub_add_cancel]
  have ra2 : s2.reg 1#5 = e.cpu.reg 1#5 := by rw [reg2 _ (by decide) (by decide),ra1]
  have even : (s2.reg 1#5).toNat % 2 = 0 := ra2.symm ▸ v.raEven
  have H2 := active h v b2 a2 ld2
  obtain ⟨u3,hs2,b3,a3⟩ := execute H2 pc2 (at110 l) (retire_8082 H2 even)
  obtain ⟨s3,eq2⟩ : ∃ x, x = cpuStep s2 op8082 := ⟨_,rfl⟩
  rw [← eq2] at a3
  have event2 : mkEvent s2 op8082 = ⟨e.base + addr (off110 l),sp e,[],none⟩ := by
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
    with_reducible exact post.result

end Lantern.Proofs.RISCV64.ValidatorReward
