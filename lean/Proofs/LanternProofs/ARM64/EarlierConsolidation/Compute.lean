import LanternProofs.ARM64.EarlierConsolidation.Math

namespace Lantern.Proofs.ARM64.EarlierConsolidation

open Lantern.Proofs.ARM64.BalanceChurn (bv64_sub48_add32 bv64_sub48_aligned bv64_sub_off_add_j_toNat canRead_of_perm_mono canWrite_of_perm_eq codeLoaded_write64_outside dwalk_flat_step_state step_cmp step_ldr_off step_ldr_sp step_movz step_str_off within_of_add)
open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.EarlierConsolidation Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem


variable {e : Contract.Env} {m : Lantern.Reference.Memory} {a : Args}
    {l : Site} {t : Arm64.State}

private theorem sub_carry64_sum (x y : BitVec 64) :
    (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).toNat = 2 ^ 64 + x.toNat - y.toNat := by
  have hx := x.isLt; have hy := y.isLt
  have hny : (~~~y).toNat = 2 ^ 64 - 1 - y.toNat := by rw [BitVec.toNat_not]
  have hny65 : ((~~~y).setWidth 65).toNat = 2 ^ 64 - 1 - y.toNat := by
    rw [BitVec.toNat_setWidth, hny]; exact Nat.mod_eq_of_lt (by omega)
  have hx65 : (x.setWidth 65).toNat = x.toNat := by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  have h165 : (1#65 : BitVec 65).toNat = 1 := rfl
  have hinner : ((~~~y).setWidth 65 + x.setWidth 65).toNat = 2 ^ 64 - 1 - y.toNat + x.toNat := by
    rw [BitVec.toNat_add, hny65, hx65]; exact Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_add, h165, hinner, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem addWithCarry64_sub_res (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).1 = x - y := by
  unfold AddWithCarry64; dsimp only
  apply BitVec.eq_of_toNat_eq
  change ((1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).setWidth 64).toNat = (x - y).toNat
  rw [BitVec.toNat_setWidth, sub_carry64_sum, BitVec.toNat_sub]
  have hx := x.isLt; have hy := y.isLt
  by_cases h : y.toNat ≤ x.toNat
  · rw [show 2 ^ 64 + x.toNat - y.toNat = (x.toNat - y.toNat) + 2 ^ 64 by omega,
      show 2 ^ 64 - y.toNat + x.toNat = (x.toNat - y.toNat) + 2 ^ 64 by omega]
  · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

private theorem step_sub_shift (prog : Arm64.Program) (s : Arm64.State)
    (rd rn rm : BitVec 5) (hrd : rd ≠ 31#5) :
    let s' := prog.evalInst (.addSubShift .W64 .SUB (.gpr rd) (.gpr rn) (.gpr rm) .LSL 0) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧ s'.readReg64 (.gpr rd) = s.readReg64 (.gpr rn) - s.readReg64 (.gpr rm) ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst (.addSubShift .W64 .SUB (.gpr rd) (.gpr rn) (.gpr rm) .LSL 0) s =
      (s.writeReg64 (.gpr rd) (s.readReg64 (.gpr rn) - s.readReg64 (.gpr rm))).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execAddSubShift, evalAddSub,
      shiftVal, shift64, Nat.zero_mod, BitVec.shiftLeft_zero, Bool.false_eq_true,
      Arm64.State.readReg, Arm64.State.writeReg, ite_true, ite_false]
    rw [addWithCarry64_sub_res]
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrd _

open BalanceCode


set_option maxHeartbeats 900000 in
theorem compute {s9 : Arm64.State} (h : Layout e a l) (v : Valid e m a) (ent : Entry m a)
    (r : Resume e m a t) (good : (t.readReg64 (argReg 0)).toNat = Status.OK)
    (ld : Loaded e m a t s9) : ∃ u, Computed e m a t s9 u := by
  have fetch := caller_fetchAt h.code
  have loaded := reloaded h v r
  have fit : Fits a.out 8 := ent.balance.2.2.2.2.2.2.2.1

  obtain ⟨crQ,rdQ⟩ := readConfig v ent r _ rfl
  let z := Lantern.Reference.BalanceChurn.rounded .balance m a
  let q := cap .balance m a
  have zlt : z < 2^64 := (r.result good).1
  have qlt : q < 2^64 := GetTotalActiveBalance.u64At_lt _ _
  have small : difference m a < 2^64 := Nat.lt_of_le_of_lt (Nat.sub_le z _) zlt
  have pc9 : s9.pc = e.base + 36#64 := ld.pc
  have mem9 := ld.mem
  have run9 := ld.run
  have sp9 := ld.sp
  have a9 : s9.readReg64 (.gpr 1#5) + 184#64 =
      addr (a.config + capOffset .balance) := by rw [ld.cfg]; exact (BitVec.ofNat_add _ _).symm
  have fetch9 : e.prog.fetchMem s9.mem s9.pc = some i9 := by
    rw [pc9,mem9]
    exact fetch ⟨9,by decide⟩ t.mem (h.code ▸ loaded) i9 (dec9 _ _)
  obtain ⟨s10,eq10⟩ : ∃ u, u = e.prog.evalInst i9 s9 := ⟨_,rfl⟩
  have step10 := step_ldr_off e.prog s9 10#5 1#5 (by decide) _ _ a9 (by rw [mem9]; exact crQ)
  rw [← eq10] at step10
  obtain ⟨pp10,mm10,rr10,ss10,_,val10,reg10⟩ := step10
  have pc10 : s10.pc = e.base + 40#64 := by rw [pp10,pc9,BitVec.add_assoc]; rfl
  have run10 := rr10.trans run9
  have sp10 := ss10.trans sp9
  have mem10 := mm10.trans mem9
  have q10 : s10.readReg64 (.gpr 10#5) = BitVec.ofNat 64 q := by
    rw [val10,mem9]; exact rdQ
  have fetch10 : e.prog.fetchMem s10.mem s10.pc = some i10 := by
    rw [pc10,mem10]
    exact fetch ⟨10,by decide⟩ t.mem (h.code ▸ loaded) i10 (dec10 _ _)
  obtain ⟨s13,eq13⟩ : ∃ u, u = e.prog.evalInst i10 s10 := ⟨_,rfl⟩
  have step13 := step_cmp e.prog s10 9#5 10#5
  rw [← eq13] at step13
  obtain ⟨pp13,mm13,rr13,ss13,_,flag,reg13⟩ := step13
  have pc13 : s13.pc = e.base + 44#64 := by rw [pp13,pc10,BitVec.add_assoc]; rfl
  have run13 := rr13.trans run10
  have sp13 := ss13.trans sp10
  have mem13 := mm13.trans mem10
  have cmp : ConditionHolds .CC s13.pstate = decide (z < q) := by
    rw [flag,reg10 9#5 (by decide),ld.total,q10,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt zlt,Nat.mod_eq_of_lt qlt]
  have fetch11 : e.prog.fetchMem s13.mem s13.pc = some i11 := by
    rw [pc13,mem13]
    exact fetch ⟨11,by decide⟩ t.mem (h.code ▸ loaded) i11 (dec11 _ _)
  obtain ⟨s14,eq14⟩ : ∃ u, u = e.prog.evalInst i11 s13 := ⟨_,rfl⟩
  have step14 := step_csel_cc e.prog s13 10#5 9#5 10#5 (by decide)
  rw [← eq14] at step14
  obtain ⟨pp14,mm14,rr14,ss14,_,val14,reg14⟩ := step14
  have pc14 : s14.pc = e.base + 48#64 := by rw [pp14,pc13,BitVec.add_assoc]; rfl
  have run14 := rr14.trans run13
  have sp14 := ss14.trans sp13
  have mem14 := mm14.trans mem13
  have chosen : s14.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (capped m a) := by
    rw [val14,cmp,reg13,reg13,reg10 9#5 (by decide),ld.total,q10]
    change _ = BitVec.ofNat 64 (min q z)
    by_cases lt : z < q
    · simp [lt,Nat.min_eq_right (Nat.le_of_lt lt)]; rfl
    · simp [lt,Nat.min_eq_left (Nat.le_of_not_gt lt)]

  have fetch12 : e.prog.fetchMem s14.mem s14.pc = some i12 := by
    rw [pc14,mem14]
    exact fetch ⟨12,by decide⟩ t.mem (h.code ▸ loaded) i12 (dec12 _ _)
  obtain ⟨s15,eq15⟩ : ∃ u, u = e.prog.evalInst i12 s14 := ⟨_,rfl⟩
  have step15 := step_sub_shift e.prog s14 9#5 9#5 10#5 (by decide)
  rw [← eq15] at step15
  obtain ⟨pp15,mm15,rr15,ss15,_,val15,reg15⟩ := step15
  have pc15 : s15.pc = e.base + 52#64 := by rw [pp15,pc14,BitVec.add_assoc]; rfl
  have run15 := rr15.trans run14
  have mem15 := mm15.trans mem14
  have sp15 := ss15.trans sp14
  have amt : s15.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (difference m a) := by
    rw [val15,chosen,reg14 _ (by decide),reg13,reg10 _ (by decide),ld.total]
    have le := capped_le m a
    have bound : full m a < 2^64 := zlt
    change BitVec.ofNat 64 (full m a) - BitVec.ofNat 64 (capped m a) = BitVec.ofNat 64 (full m a - capped m a)
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have fetch13 : e.prog.fetchMem s15.mem s15.pc = some i13 := by
    rw [pc15,mem15]
    exact fetch ⟨13,by decide⟩ t.mem (h.code ▸ loaded) i13 (dec13 _ _)
  have ha : checkAddrSPAligned s15 (.Offset .sp 32#64) = true := by
    change s15.spAligned = true
    unfold Arm64.State.spAligned
    rw [sp15]
    exact bv64_sub48_aligned _ (Nat.le_trans (by decide : 48 ≤ 160) v.stackRoom) v.spAligned
  have can : s15.mem.canRead (e.state.sp - 16#64) 8 = true := by
    rw [mem15]
    apply canRead_of_perm_mono r.perm r.lazy
    apply canRead8_of_canRead1
    intro j hj
    apply (v.stackPerm _ _).1
    unfold stack
    rw [v.stackBytes,bv64_sub_off_add_j_toNat _ (by have := v.stackRoom; omega) 16 (by decide) (by decide) j hj]
    have := v.stackRoom
    omega
  obtain ⟨s18,eq18⟩ : ∃ u, u = e.prog.evalInst i13 s15 := ⟨_,rfl⟩
  have step18 := step_ldr_sp e.prog s15 3#5 (by decide) 32#64 (e.state.sp - 16#64) ha
    (by rw [sp15]; exact bv64_sub48_add32 _) can
  rw [← eq18] at step18
  obtain ⟨pp18,mm18,rr18,ss18,_,val18,reg18⟩ := step18
  have pc18 : s18.pc = e.base + 56#64 := by rw [pp18,pc15,BitVec.add_assoc]; rfl
  have run18 := rr18.trans run15
  have sp18 := ss18.trans sp15
  have mem18 := mm18.trans mem15
  have out18 : s18.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (difference m a) := by
    rw [reg18 _ (by decide),amt]
  have a18 : s18.readReg64 (.gpr 3#5) + 0#64 = addr a.out := by
    rw [BitVec.add_zero,val18,mem15]; exact r.saved.dst
  have cw : s18.mem.canWrite (addr a.out) 8 = true := by
    rw [mem18,canWrite_of_perm_eq r.perm]
    exact canWrite8_of_canWrite1 _ _ fun j hj => (v.writePerm _ (within_of_add fit hj)).2
  have fetch14 : e.prog.fetchMem s18.mem s18.pc = some i14 := by
    rw [pc18,mem18]
    exact fetch ⟨14,by decide⟩ t.mem (h.code ▸ loaded) i14 (dec14 _ _)
  obtain ⟨s19,eq19⟩ : ∃ u, u = e.prog.evalInst i14 s18 := ⟨_,rfl⟩
  have step19 := step_str_off e.prog s18 9#5 3#5 0#64 _ _ a18 out18 cw
  rw [← eq19] at step19
  obtain ⟨pp19,mm19,rr19,ss19,reg19⟩ := step19
  have pc19 : s19.pc = e.base + 60#64 := by rw [pp19,pc18,BitVec.add_assoc]; rfl
  have run19 := rr19.trans run18
  have sp19 := ss19.trans sp18
  have mem19 := mm19
  rw [mem18] at mem19
  have after : e.prog.CodeLoaded s19.mem := by
    rw [mem19]
    exact codeLoaded_write64_outside loaded (progBounds h).1 (progBounds h).2 _ _ fit v.dataApart
  have fetch15 : e.prog.fetchMem s19.mem s19.pc = some i15 := by
    rw [pc19]
    exact fetch ⟨15,by decide⟩ s19.mem (h.code ▸ after) i15 (dec15 _ _)
  obtain ⟨s20,eq20⟩ : ∃ u, u = e.prog.evalInst i15 s19 := ⟨_,rfl⟩
  have step20 := step_movz e.prog s19 0#5 (by decide) 0#16 0
  rw [← eq20] at step20
  obtain ⟨pp20,mm20,rr20,ss20,_,val20,reg20⟩ := step20
  have pc20 : s20.pc = e.base + 64#64 := by rw [pp20,pc19,BitVec.add_assoc]; rfl
  have run20 := rr20.trans run19
  have sp20 := ss20.trans sp19
  have mem20 := mm20.trans mem19

  refine ⟨s20,run20,pc20,sp20,mem20,?_,?_,small,?_⟩
  · intro j lo hi
    have ne (q : BitVec 5) (hq : q.toNat < 18) : BitVec.ofNat 5 j ≠ q := by
      intro eq
      have hlt : (BitVec.ofNat 5 j).toNat = j := Nat.mod_eq_of_lt (by omega)
      rw [eq] at hlt; omega
    unfold argReg
    rw [reg20 _ (ne 0#5 (by decide)),reg19,reg18 _ (ne 3#5 (by decide)),reg15 _ (ne 9#5 (by decide)),reg14 _ (ne 10#5 (by decide)),
      reg13,reg10 _ (ne 10#5 (by decide))]
    exact ld.saved _ lo hi
  · change (s20.readReg64 (.gpr 0#5)).toNat = _
    rw [val20]; rfl
  · intro f ev walk
    have ev9 : e.mkEvent i9 s9 = ⟨e.base + 36#64,e.state.sp - 48#64,[⟨false,addr (a.config + capOffset .balance),8⟩],none⟩ := by
      rw [h.events]
      dsimp only [mkEvent,lantern_get_total_active_balance.mkEvent,dataAccesses,i9,evalAddrMode]
      rw [pc9,sp9]; exact congrArg (fun p => Event.mk (e.base + 36#64) (e.state.sp - 48#64) [⟨false,p,8⟩] none) a9
    have ev10 : e.mkEvent i10 s10 = ⟨e.base + 40#64,e.state.sp - 48#64,[],none⟩ := by
      rw [h.events]
      dsimp only [mkEvent,lantern_get_total_active_balance.mkEvent,dataAccesses,i10]
      rw [pc10,sp10]
    have ev11 : e.mkEvent i11 s13 = ⟨e.base + 44#64,e.state.sp - 48#64,[],none⟩ := by
      rw [h.events]
      dsimp only [mkEvent,lantern_get_total_active_balance.mkEvent,dataAccesses,i11]
      rw [pc13,sp13]

    have evSub : e.mkEvent i12 s14 = ⟨e.base + 48#64,e.state.sp - 48#64,[],none⟩ := by
      rw [h.events]
      dsimp only [mkEvent,lantern_get_total_active_balance.mkEvent,dataAccesses,i12]
      rw [pc14,sp14]
    have ev12 : e.mkEvent i13 s15 = ⟨e.base + 52#64,e.state.sp - 48#64,[⟨false,e.state.sp - 16#64,8⟩],none⟩ := by
      rw [h.events]
      dsimp only [mkEvent,lantern_get_total_active_balance.mkEvent,dataAccesses,i13,evalAddrMode,State.readReg64]
      rw [pc15,sp15,bv64_sub48_add32]
    have ev13 : e.mkEvent i14 s18 = ⟨e.base + 56#64,e.state.sp - 48#64,[⟨true,addr a.out,8⟩],none⟩ := by
      rw [h.events]
      dsimp only [mkEvent,lantern_get_total_active_balance.mkEvent,dataAccesses,i14,evalAddrMode]
      rw [pc18,sp18,a18]
    have ev14 : e.mkEvent i15 s19 = ⟨e.base + 60#64,e.state.sp - 48#64,[],none⟩ := by
      rw [h.events]
      dsimp only [mkEvent,lantern_get_total_active_balance.mkEvent,dataAccesses,i15]
      rw [pc19,sp19]
    have w19 := dwalk_flat_step_state run19 fetch15 rfl rfl eq20 walk
    have w18 := dwalk_flat_step_state run18 fetch14 rfl rfl eq19 w19
    have w14 := dwalk_flat_step_state run15 fetch13 rfl rfl eq18 w18
    have wSub := dwalk_flat_step_state run14 fetch12 rfl rfl eq15 w14
    have w13 := dwalk_flat_step_state run13 fetch11 rfl rfl eq14 wSub
    have w12 := dwalk_flat_step_state run10 fetch10 rfl rfl eq13 w13
    have w9 := dwalk_flat_step_state run9 fetch9 rfl rfl eq10 w12
    rw [ev9,ev10,ev11,evSub,ev12,ev13,ev14] at w9
    exact w9



end Lantern.Proofs.ARM64.EarlierConsolidation
