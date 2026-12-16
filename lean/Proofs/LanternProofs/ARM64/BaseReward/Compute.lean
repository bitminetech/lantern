import LanternProofs.ARM64.BaseReward.Epilogue

namespace Lantern.Proofs.ARM64.BaseReward

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.GetBaseRewardPerIncrement Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem


variable {e : Contract.Env} {m : Lantern.Reference.Memory} {a : Args}
    {l : Site} {t : Arm64.State}

theorem rootLoaded (h : Layout e a l) (v : Valid e m a) (r : RootDone e m a t) :
    e.prog.CodeLoaded t.mem := by
  refine codeLoaded_of_mem_eq v.loaded (fun i hi => ?_) r.perm r.lazy
  rw [v.memory]
  apply r.outside
  apply fun hs => (v.stackApart _ hs).1 ?_
  have len : e.prog.code.length = e.textBytes := by
    rw [h.code, ofWords_code_length,h.text]; rfl
  have placed := v.placed
  rw [len] at hi
  have hb : e.prog.base = e.base := by rw [h.code]; rfl
  unfold image Within
  rw [hb, BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64),
    Nat.mod_eq_of_lt (by omega)]
  omega

def mathTrace (a : Args) (b sp : BitVec 64) : List Event :=
  [⟨b+36#64,sp-48#64,[⟨false,sp-16#64,8⟩],none⟩,
   ⟨b+40#64,sp-48#64,[],none⟩,⟨b+44#64,sp-48#64,[],none⟩,
   ⟨b+48#64,sp-48#64,[],none⟩,⟨b+52#64,sp-48#64,[],none⟩,
   ⟨b+56#64,sp-48#64,[⟨false,sp-32#64,8⟩],none⟩,
   ⟨b+60#64,sp-48#64,[⟨true,addr a.out,8⟩],none⟩,⟨b+64#64,sp-48#64,[],none⟩]

structure Computed (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (t start stop : Arm64.State) : Prop where
  run : stop.status = .Running
  pc : stop.pc = e.base + 68#64
  sp : stop.sp = e.state.sp - 48#64
  mem : stop.mem = t.mem.write64 (addr a.out) (BitVec.ofNat 64 (reward (total m a)))
  saved : ∀ i, 18 ≤ i → i ≤ 28 → stop.readReg64 (argReg i) = e.state.readReg64 (argReg i)
  status : (stop.readReg64 (argReg 0)).toNat = Status.OK
  small : reward (total m a) < 2^64
  lift : ∀ f ev, DWalk e.prog e.mkEvent 0 stop f ev →
    DWalk e.prog e.mkEvent 0 start f (mathTrace a e.base e.state.sp ++ ev)

theorem progBounds (h : Layout e a l) : e.prog.base = e.base ∧ e.prog.code.length = e.textBytes := by
  rw [h.code,ofWords_code_length,h.text]
  exact ⟨rfl,by rfl⟩

set_option maxHeartbeats 1500000 in
theorem compute (h : Layout e a l) (v : Valid e m a) (ent : Entry m a)
    (r : RootDone e m a t) : ∃ u, Computed e m a t t u := by
  have loaded := rootLoaded h v r
  have fetch := caller_fetchAt h.code
  have fit : Fits a.out 8 := ent.balance.2.2.2.2.2.2.2.1
  have small : reward (total m a) < 2^64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by decide : numerator < 2^64)
  have aligned := bv64_sub48_aligned e.state.sp (Nat.le_trans (by decide : 48 ≤ 112) v.stackRoom) v.spAligned
  let s9 := t
  have mem9 : s9.mem = t.mem := rfl
  have run9 := r.run
  have sp9 := r.sp
  have pc9 := r.pc
  have ad9 : s9.sp + 32#64 = e.state.sp - 16#64 := by rw [sp9]; bv_omega
  have al9 : checkAddrSPAligned s9 (.Offset .sp 32#64) = true := by
    change (s9.sp &&& 15#64 == 0#64) = true
    rw [sp9]; exact aligned
  have cr9 : s9.mem.canRead (e.state.sp - 16#64) 8 = true := by
    rw [mem9]
    apply canRead_of_perm_mono r.perm r.lazy
    exact canRead8_of_canRead1 _ _ fun i hi => (v.stackPerm _ (inFrame v (.inr (.inr (.inr (.inr rfl)))) i hi)).1
  have fetch9 : e.prog.fetchMem s9.mem s9.pc = some i9 := by
    rw [pc9,mem9]
    exact fetch ⟨9,by decide⟩ t.mem (h.code ▸ loaded) i9 (dec9 _ _ _)
  obtain ⟨s10,eq10⟩ : ∃ u, u = e.prog.evalInst i9 s9 := ⟨_,rfl⟩
  have step10 := step_ldr_sp e.prog s9 9#5 (by decide) 32#64 _ al9 ad9 cr9
  rw [← eq10] at step10
  obtain ⟨pp10,mm10,rr10,ss10,_,val10,reg10⟩ := step10
  have pc10 : s10.pc = e.base + 40#64 := by rw [pp10,pc9,BitVec.add_assoc]; rfl
  have run10 := rr10.trans run9
  have sp10 := ss10.trans sp9
  have mem10 := mm10.trans mem9
  have fetch10 : e.prog.fetchMem s10.mem s10.pc = some i10 := by
    rw [pc10,mem10]
    exact fetch ⟨10,by decide⟩ t.mem (h.code ▸ loaded) i10 (dec10 _ _ _)
  obtain ⟨s11,eq11⟩ : ∃ u, u = e.prog.evalInst i10 s10 := ⟨_,rfl⟩
  have step11 := step_movz e.prog s10 10#5 (by decide) 0x8000#16 0
  rw [← eq11] at step11
  obtain ⟨pp11,mm11,rr11,ss11,_,val11,reg11⟩ := step11
  have pc11 : s11.pc = e.base + 44#64 := by rw [pp11,pc10,BitVec.add_assoc]; rfl
  have run11 := rr11.trans run10
  have sp11 := ss11.trans sp10
  have mem11 := mm11.trans mem10
  have fetch11 : e.prog.fetchMem s11.mem s11.pc = some i11 := by
    rw [pc11,mem11]
    exact fetch ⟨11,by decide⟩ t.mem (h.code ▸ loaded) i11 (dec11 _ _ _)
  obtain ⟨s12,eq12⟩ : ∃ u, u = e.prog.evalInst i11 s11 := ⟨_,rfl⟩
  have step12 := step_movk e.prog s11 10#5 (by decide) 0xe6b2#16 16 _ val11
  rw [← eq12] at step12
  obtain ⟨pp12,mm12,rr12,ss12,_,val12,reg12⟩ := step12
  have pc12 : s12.pc = e.base + 48#64 := by rw [pp12,pc11,BitVec.add_assoc]; rfl
  have run12 := rr12.trans run11
  have sp12 := ss12.trans sp11
  have mem12 := mm12.trans mem11
  have fetch12 : e.prog.fetchMem s12.mem s12.pc = some i12 := by
    rw [pc12,mem12]
    exact fetch ⟨12,by decide⟩ t.mem (h.code ▸ loaded) i12 (dec12 _ _ _)
  obtain ⟨s13,eq13⟩ : ∃ u, u = e.prog.evalInst i12 s12 := ⟨_,rfl⟩
  have step13 := step_movk e.prog s12 10#5 (by decide) 0xe#16 32 _ val12
  rw [← eq13] at step13
  obtain ⟨pp13,mm13,rr13,ss13,_,val13,reg13⟩ := step13
  have pc13 : s13.pc = e.base + 52#64 := by rw [pp13,pc12,BitVec.add_assoc]; rfl
  have run13 := rr13.trans run12
  have sp13 := ss13.trans sp12
  have mem13 := mm13.trans mem12
  have root13 : (s13.readReg64 (.gpr 9#5)).toNat = divisor m a := by
    rw [reg13 _ (by decide),reg12 _ (by decide),reg11 _ (by decide),val10,mem9,r.root,
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt r.upper]
  have nz : s13.readReg64 (.gpr 9#5) ≠ 0#64 := by
    intro bad; rw [bad] at root13; exact (Nat.ne_of_gt r.lower) root13.symm
  have fetch13 : e.prog.fetchMem s13.mem s13.pc = some i13 := by
    rw [pc13,mem13]
    exact fetch ⟨13,by decide⟩ t.mem (h.code ▸ loaded) i13 (dec13 _ _ _)
  obtain ⟨s14,eq14⟩ : ∃ u, u = e.prog.evalInst i13 s13 := ⟨_,rfl⟩
  have step14 := step_udiv e.prog 10#5 10#5 9#5 s13 (by decide) nz
  rw [← eq14] at step14
  obtain ⟨pp14,mm14,rr14,ss14,_,val14,reg14⟩ := step14
  have pc14 : s14.pc = e.base + 56#64 := by rw [pp14,pc13,BitVec.add_assoc]; rfl
  have run14 := rr14.trans run13
  have sp14 := ss14.trans sp13
  have mem14 := mm14.trans mem13
  have ad14 : s14.sp + 16#64 = e.state.sp - 32#64 := by rw [sp14]; bv_omega
  have al14 : checkAddrSPAligned s14 (.Offset .sp 16#64) = true := by
    change (s14.sp &&& 15#64 == 0#64) = true
    rw [sp14]; exact aligned
  have cr14 : s14.mem.canRead (e.state.sp - 32#64) 8 = true := by
    rw [mem14]
    apply canRead_of_perm_mono r.perm r.lazy
    exact canRead8_of_canRead1 _ _ fun i hi => (v.stackPerm _ (inFrame v (.inr (.inr (.inl rfl))) i hi)).1
  have fetch14 : e.prog.fetchMem s14.mem s14.pc = some i14 := by
    rw [pc14,mem14]
    exact fetch ⟨14,by decide⟩ t.mem (h.code ▸ loaded) i14 (dec14 _ _ _)
  obtain ⟨s15,eq15⟩ : ∃ u, u = e.prog.evalInst i14 s14 := ⟨_,rfl⟩
  have step15 := step_ldr_sp e.prog s14 11#5 (by decide) 16#64 _ al14 ad14 cr14
  rw [← eq15] at step15
  obtain ⟨pp15,mm15,rr15,ss15,_,val15,reg15⟩ := step15
  have pc15 : s15.pc = e.base + 60#64 := by rw [pp15,pc14,BitVec.add_assoc]; rfl
  have run15 := rr15.trans run14
  have sp15 := ss15.trans sp14
  have mem15 := mm15.trans mem14
  have out15 : s15.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (reward (total m a)) := by
    have amount : s13.readReg64 (.gpr 10#5) = 64000000000#64 := val13
    rw [reg15 _ (by decide),val14,root13,amount]; rfl
  have a15 : s15.readReg64 (.gpr 11#5) + 0#64 = addr a.out := by
    rw [BitVec.add_zero,val15,mem14]; exact r.saved.dst
  have cw : s15.mem.canWrite (addr a.out) 8 = true := by
    rw [mem15,canWrite_of_perm_eq r.perm]
    exact canWrite8_of_canWrite1 _ _ fun j hj => (v.writePerm _ (within_of_add fit hj)).2
  have fetch15 : e.prog.fetchMem s15.mem s15.pc = some i15 := by
    rw [pc15,mem15]
    exact fetch ⟨15,by decide⟩ t.mem (h.code ▸ loaded) i15 (dec15 _ _ _)
  obtain ⟨s16,eq16⟩ : ∃ u, u = e.prog.evalInst i15 s15 := ⟨_,rfl⟩
  have step16 := step_str_off e.prog s15 10#5 11#5 0#64 _ _ a15 out15 cw
  rw [← eq16] at step16
  obtain ⟨pp16,mm16,rr16,ss16,reg16⟩ := step16
  have pc16 : s16.pc = e.base + 64#64 := by rw [pp16,pc15,BitVec.add_assoc]; rfl
  have run16 := rr16.trans run15
  have sp16 := ss16.trans sp15
  have mem16 := mm16
  rw [mem15] at mem16
  have after : e.prog.CodeLoaded s16.mem := by
    rw [mem16]
    exact codeLoaded_write64_outside loaded (progBounds h).1 (progBounds h).2 _ _ fit v.dataApart
  have fetch16 : e.prog.fetchMem s16.mem s16.pc = some i16 := by
    rw [pc16]
    exact fetch ⟨16,by decide⟩ s16.mem (h.code ▸ after) i16 (dec16 _ _ _)
  obtain ⟨s17,eq17⟩ : ∃ u, u = e.prog.evalInst i16 s16 := ⟨_,rfl⟩
  have step17 := step_movz e.prog s16 0#5 (by decide) 0#16 0
  rw [← eq17] at step17
  obtain ⟨pp17,mm17,rr17,ss17,_,val17,reg17⟩ := step17
  have pc17 : s17.pc = e.base + 68#64 := by rw [pp17,pc16,BitVec.add_assoc]; rfl
  have run17 := rr17.trans run16
  have sp17 := ss17.trans sp16
  have mem17 := mm17.trans mem16

  refine ⟨s17,run17,pc17,sp17,mem17,?_,?_,small,?_⟩
  · intro j lo hi
    have ne (q : BitVec 5) (hq : q.toNat < 18) : BitVec.ofNat 5 j ≠ q := by
      intro eq
      have hlt : (BitVec.ofNat 5 j).toNat = j := Nat.mod_eq_of_lt (by omega)
      rw [eq] at hlt; omega
    unfold argReg
    rw [reg17 _ (ne 0#5 (by decide)),reg16,reg15 _ (ne 11#5 (by decide)),reg14 _ (ne 10#5 (by decide)),
      reg13 _ (ne 10#5 (by decide)),reg12 _ (ne 10#5 (by decide)),reg11 _ (ne 10#5 (by decide)),reg10 _ (ne 9#5 (by decide))]
    exact r.preserved _ lo hi
  · change (s17.readReg64 (.gpr 0#5)).toNat = _
    rw [val17]; rfl
  · intro f ev walk
    have ev9 : e.mkEvent i9 s9 = ⟨e.base + 36#64,e.state.sp - 48#64,[⟨false,e.state.sp - 16#64,8⟩],none⟩ := by
      rw [h.events]
      dsimp only [mkEvent,lantern_get_total_active_balance.mkEvent,dataAccesses,i9,evalAddrMode,State.readReg64]
      rw [pc9,ad9,sp9]
    have ev10 : e.mkEvent i10 s10 = ⟨e.base + 40#64,e.state.sp - 48#64,[],none⟩ := by
      rw [h.events]
      dsimp only [mkEvent,lantern_get_total_active_balance.mkEvent,dataAccesses,i10]
      rw [pc10,sp10]
    have ev11 : e.mkEvent i11 s11 = ⟨e.base + 44#64,e.state.sp - 48#64,[],none⟩ := by
      rw [h.events]
      dsimp only [mkEvent,lantern_get_total_active_balance.mkEvent,dataAccesses,i11]
      rw [pc11,sp11]
    have ev12 : e.mkEvent i12 s12 = ⟨e.base + 48#64,e.state.sp - 48#64,[],none⟩ := by
      rw [h.events]
      dsimp only [mkEvent,lantern_get_total_active_balance.mkEvent,dataAccesses,i12]
      rw [pc12,sp12]
    have ev13 : e.mkEvent i13 s13 = ⟨e.base + 52#64,e.state.sp - 48#64,[],none⟩ := by
      rw [h.events]
      dsimp only [mkEvent,lantern_get_total_active_balance.mkEvent,dataAccesses,i13]
      rw [pc13,sp13]
    have ev14 : e.mkEvent i14 s14 = ⟨e.base + 56#64,e.state.sp - 48#64,[⟨false,e.state.sp - 32#64,8⟩],none⟩ := by
      rw [h.events]
      dsimp only [mkEvent,lantern_get_total_active_balance.mkEvent,dataAccesses,i14,evalAddrMode,State.readReg64]
      rw [pc14,ad14,sp14]
    have ev15 : e.mkEvent i15 s15 = ⟨e.base + 60#64,e.state.sp - 48#64,[⟨true,addr a.out,8⟩],none⟩ := by
      rw [h.events]
      dsimp only [mkEvent,lantern_get_total_active_balance.mkEvent,dataAccesses,i15,evalAddrMode]
      rw [pc15,a15,sp15]
    have ev16 : e.mkEvent i16 s16 = ⟨e.base + 64#64,e.state.sp - 48#64,[],none⟩ := by
      rw [h.events]
      dsimp only [mkEvent,lantern_get_total_active_balance.mkEvent,dataAccesses,i16]
      rw [pc16,sp16]
    have w16 := dwalk_flat_step_state run16 fetch16 rfl rfl eq17 walk
    have w15 := dwalk_flat_step_state run15 fetch15 rfl rfl eq16 w16
    have w14 := dwalk_flat_step_state run14 fetch14 rfl rfl eq15 w15
    have w13 := dwalk_flat_step_state run13 fetch13 rfl rfl eq14 w14
    have w12 := dwalk_flat_step_state run12 fetch12 rfl rfl eq13 w13
    have w11 := dwalk_flat_step_state run11 fetch11 rfl rfl eq12 w12
    have w10 := dwalk_flat_step_state run10 fetch10 rfl rfl eq11 w11
    have w9 := dwalk_flat_step_state run9 fetch9 rfl rfl eq10 w10
    rw [ev9,ev10,ev11,ev12,ev13,ev14,ev15,ev16] at w9
    exact w9

end Lantern.Proofs.ARM64.BaseReward
