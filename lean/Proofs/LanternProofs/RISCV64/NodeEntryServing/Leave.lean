import LanternProofs.RISCV64.NodeEntryServing.Pre

noncomputable section
namespace Lantern.Proofs.RISCV64.NodeEntryServing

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

open Lantern.Reference.NodeEntryServing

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

open _root_.Lantern.Proofs.RISCV64.BaseReward (visible span8 readsAt activeReadsEq mem_stackUse_le_of_foldl agreed)





variable {s0 : CPU} {u0 : SailMachine}
theorem Cursor.act {off : Nat} (rd : Cursor e a l u s off) (h : Layout e a l) (v : Valid e m a) :
    Active e l u s := active h v rd.board rd.view rd.code

theorem putStep {off n pc : Nat} {i : instruction} (h : Layout e a l) (v : Valid e m a)
    (ready : Cursor e a l u s off) (atPc : At l off n i) (ret : Retires e n i u s)
    (r : Reg) (x : Addr) (ds : List DataAccess)
    (free : r = 1#5 ∨ r = 5#5 ∨ r = 6#5 ∨ r = 7#5 ∨ r = 10#5 ∨ r = 11#5 ∨
      r = 12#5 ∨ r = 13#5 ∨ r = 17#5 ∨ r = 28#5 ∨ r = 2#5)
    (nz : r ≠ 0#5) (ns : r ≠ 2#5)
    (nc : isCall i = false) (nr : isRet i = false)
    (step : cpuStep s i = cpuPut (cpuAdvance s n) r x)
    (ev : mkEvent s i = ⟨s.pc,s.reg 2#5,ds,none⟩) (next : off + n = pc) :
    ∃ w t, Cursor e a l w t pc ∧
      Segment e u s w t [⟨e.base + addr off,frame e a,ds,none⟩] ∧ t.mem = s.mem ∧
      t.reg r = x ∧ ∀ j, j ≠ 0#5 → j ≠ r → t.reg j = s.reg j := by
  obtain ⟨w,run,b,ag⟩ := execute (ready.act h v) ready.pc atPc ret
  have one := Segment.one (e := e) nc nr run (s := s) rfl ag
  rw [step,ev,ready.pc,ready.stack] at one
  rw [step] at ag
  let t := cpuPut (cpuAdvance s n) r x
  have keep : ∀ j, j ≠ 0#5 → j ≠ r → t.reg j = s.reg j :=
    fun _ zero ne => cpuPut_reg_ne (cpuAdvance s n) zero ne x
  refine ⟨w,t,⟨b,ag,?_,(keep _ (by decide) (Ne.symm ns)).trans ready.stack,
    regKept free ready.saved keep,?_⟩,one,?_,cpuPut_reg_eq _ nz x,keep⟩
  · rw [show t.pc = (cpuAdvance s n).pc by unfold t;rw [cpuPut_pc]]
    change s.pc + addr n = _
    rw [ready.pc,pc_step,next]
  · unfold Loaded t;rw [cpuPut_mem];exact ready.code
  · unfold t;rw [cpuPut_mem];rfl


set_option linter.constructorNameAsVariable false in
structure Post (e : Env) (m : Lantern.Reference.Memory) (a : Args) (s : CPU) : Prop where
  caller : read64Mem s.mem (cell e a (save a)) = e.cpu.reg 1#5
  outside : ∀ p, ¬Within a.out 8 p → ¬stack e p → s.mem p = m p
  result : result m a (s.reg 10#5).toNat s.mem

def epiEv (e : Env) (a : Args) (_l : Site) : List Event :=
  [⟨e.base + addr (52),frame e a,[⟨false,cell e a (save a),8⟩],none⟩,⟨e.base + addr (54),frame e a,[],none⟩,⟨e.base + addr (56),sp e,[],none⟩]

theorem leaveFrame (h : Layout e a l) (v : Valid e m a) (ready : Cursor e a l u0 s0 (52))
    (post : Post e m a s0) :
    ∃ u s, Walk e.canRead u0 s0 u s (epiEv e a l) ∧ Returned e ⟨u,s⟩ ∧ ScalarBoard u ∧ Post e m a s := by
  have dim := dims a
  have H0 := ready.act h v
  have ret0 := retire_7082 H0 (by rw [ready.stack];exact cellWin v 32 (by omega))
    (by rw [ready.stack];exact cellAligned v 32 (by omega) (by decide))
    (by rw [ready.stack];exact cellSpan v 32 (by omega))
  obtain ⟨u1,s1,R1,p0,mem1,val1,reg1⟩ := putStep (pc := 54) h v ready (at52 l) ret0 1#5
    (read64Mem s0.mem (cell e a (save a))) [⟨false,cell e a (save a),8⟩]
    (by decide) (by decide) (by decide) (by rfl) (by rfl)
    (by unfold cell;rw [← ready.stack];rfl)
    (by unfold cell;rw [← ready.stack];rfl)
    (by rfl)
  have ra1 := val1.trans post.caller
  have H1 := R1.act h v
  have ret1 := retire_6145 H1
  have step1 : cpuStep s1 (op6145) = cpuPut (cpuAdvance s1 2) 2#5 (s1.reg 2#5 + addr (own a)) := by
    rfl
  obtain ⟨b1,a1,pc1,sp1,save1,ld1⟩ := R1
  obtain ⟨u2,hs1,b2,a2⟩ := execute H1 pc1 (at54 l) ret1
  obtain ⟨s2,eq1⟩ : ∃ x, x = cpuStep s1 (op6145) := ⟨_,rfl⟩
  rw [← eq1] at a2
  have event1 : mkEvent s1 (op6145) = ⟨e.base + addr (54),frame e a,[],none⟩ := by
    have aux : mkEvent s1 (op6145) = ⟨s1.pc,s1.reg 2#5,[],none⟩ := by rfl
    rw [aux,pc1,sp1]
  have p1 := Segment.one (e := e) (i := (op6145)) (s := s1) (by rfl) (by rfl) hs1 eq1 a2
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
  have pc2 : s2.pc = e.base + addr (56) := by
    rw [eq1,step1]
    change s1.pc + BitVec.ofNat 64 2 = _
    rw [pc1,BitVec.add_assoc] <;> (rfl)
  have ld2 : Loaded e l s2 := by unfold Loaded; rw [mem2]; exact ld1
  have sp2 : s2.reg 2#5 = sp e := by rw [val2,sp1,frame,BitVec.sub_add_cancel]
  have ra2 : s2.reg 1#5 = e.cpu.reg 1#5 := by rw [reg2 _ (by decide) (by decide),ra1]
  have even : (s2.reg 1#5).toNat % 2 = 0 := ra2.symm ▸ v.raEven
  have H2 := active h v b2 a2 ld2
  obtain ⟨u3,hs2,b3,a3⟩ := execute H2 pc2 (at56 l) (retire_8082 H2 even)
  obtain ⟨s3,eq2⟩ : ∃ x, x = cpuStep s2 op8082 := ⟨_,rfl⟩
  rw [← eq2] at a3
  have event2 : mkEvent s2 op8082 = ⟨e.base + addr (56),sp e,[],none⟩ := by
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

end Lantern.Proofs.RISCV64.NodeEntryServing
