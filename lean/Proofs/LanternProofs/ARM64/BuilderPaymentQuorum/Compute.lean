import LanternProofs.ARM64.BuilderPaymentQuorum.Load

namespace Lantern.Proofs.ARM64.BuilderPaymentQuorum

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.BuilderPaymentQuorum Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem


variable {k : Preset} {e : Contract.Env} {m : Lantern.Reference.Memory} {a : Args}
    {l : Site} {t : Arm64.State}


def mathTrace (_k : Preset) (a : Args) (b sp : BitVec 64) : List Event :=
  [⟨b + 48#64,sp - 112#64,[],none⟩,
   ⟨b + 52#64,sp - 112#64,[],none⟩,
   ⟨b + 56#64,sp - 112#64,[],none⟩,
   ⟨b + 60#64,sp - 112#64,[],none⟩,
   ⟨b + 64#64,sp - 112#64,[],none⟩,
   ⟨b + 68#64,sp - 112#64,[],none⟩,
   ⟨b + 72#64,sp - 112#64,[],none⟩,
   ⟨b + 76#64,sp - 112#64,[⟨true,addr a.out,8⟩],none⟩,
   ⟨b + 80#64,sp - 112#64,[],none⟩]

structure Computed (k : Preset) (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (t start stop : Arm64.State) : Prop where
  run : stop.status = .Running
  pc : stop.pc = e.base + 84#64
  sp : stop.sp = e.state.sp - 112#64
  mem : stop.mem = t.mem.write64 (addr a.out) (BitVec.ofNat 64 (quorum a.preset (GetTotalActiveBalance.expectedTotalActiveBalance m a)))
  x18 : stop.readReg64 (argReg 18) = e.state.readReg64 (argReg 18)
  status : (stop.readReg64 (argReg 0)).toNat = Status.OK
  small : quorum a.preset (GetTotalActiveBalance.expectedTotalActiveBalance m a) < 2^64
  lift : ∀ f ev, DWalk e.prog e.mkEvent 0 stop f ev →
    DWalk e.prog e.mkEvent 0 start f (mathTrace k a e.base e.state.sp ++ ev)

theorem progBounds (h : Layout k e a l) : e.prog.base = e.base ∧ e.prog.code.length = e.textBytes := by
  rw [h.code,ofWords_code_length,h.text]
  exact ⟨rfl,by cases k <;> rfl⟩

set_option maxHeartbeats 1500000 in
theorem compute {s12 : Arm64.State} (h : Layout k e a l) (v : Valid k e m a) (ent : Entry m a)
    (r : Resume e m a t) (good : (t.readReg64 (argReg 0)).toNat = Status.OK)
    (ld : Loaded e m a t s12) : ∃ u, Computed k e m a t s12 u := by
  have fetch := caller_fetchAt h.code
  have loaded := reloaded h v r
  have fit : Fits a.out 8 := ent.balance.2.2.2.2.2.2.2.1

  let z := GetTotalActiveBalance.expectedTotalActiveBalance m a
  have zlt : z < 2^64 := (r.result good).1
  have small := fitsQuorum a.preset zlt
  have fit6 := fitsProduct a.preset zlt
  have pc12 := ld.pc
  have mem12 := ld.mem
  have run12 := ld.run
  have sp12 := ld.sp

  have fetch12 : e.prog.fetchMem s12.mem s12.pc = some (i12 k) := by
    rw [pc12,mem12]
    exact fetch ⟨12,by decide⟩ t.mem (h.code ▸ loaded) _ (dec12 k _ _)
  obtain ⟨s13,eq13⟩ : ∃ u, u = e.prog.evalInst (i12 k) s12 := ⟨_,rfl⟩
  have step13 := step_ubfm_lsr e.prog 9#5 9#5 (by decide) (if k = .mainnet then 5 else 3) (by cases k <;> decide) s12
  erw [← eq13] at step13
  obtain ⟨pp13,mm13,rr13,ss13,val13,reg13⟩ := step13
  have pc13 : s13.pc = e.base + 52#64 := by rw [pp13,pc12,BitVec.add_assoc]; rfl
  have run13 := rr13.trans run12
  have sp13 := ss13.trans sp12
  have mem13 := mm13.trans mem12

  have per : (s13.readReg64 (.gpr 9#5)).toNat = z / slots a.preset := by
    rw [val13,ld.total,BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,Nat.mod_eq_of_lt zlt,
      Nat.shiftRight_eq_div_pow,← h.chosen]
    cases k <;> rfl

  have fetch13 : e.prog.fetchMem s13.mem s13.pc = some i13 := by
    rw [pc13,mem13]
    exact fetch ⟨13,by decide⟩ t.mem (h.code ▸ loaded) _ (dec13 k _ _)
  obtain ⟨s14,eq14⟩ : ∃ u, u = e.prog.evalInst i13 s13 := ⟨_,rfl⟩
  have step14 := step_movz e.prog s13 10#5 (by decide) 6#16 0
  erw [← eq14] at step14
  obtain ⟨pp14,mm14,rr14,ss14,_,val14,reg14⟩ := step14
  have pc14 : s14.pc = e.base + 56#64 := by rw [pp14,pc13,BitVec.add_assoc]; rfl
  have run14 := rr14.trans run13
  have sp14 := ss14.trans sp13
  have mem14 := mm14.trans mem13

  have six : s14.readReg64 (.gpr 10#5) = 6#64 := val14
  have per14 : (s14.readReg64 (.gpr 9#5)).toNat = z / slots a.preset := by
    rw [reg14 9#5 (by decide),per]

  have fetch14 : e.prog.fetchMem s14.mem s14.pc = some i14 := by
    rw [pc14,mem14]
    exact fetch ⟨14,by decide⟩ t.mem (h.code ▸ loaded) _ (dec14 k _ _)
  obtain ⟨s15,eq15⟩ : ∃ u, u = e.prog.evalInst i14 s14 := ⟨_,rfl⟩
  have step15 := step_umulh e.prog 11#5 9#5 10#5 (by decide) s14
  erw [← eq15] at step15
  obtain ⟨pp15,mm15,rr15,ss15,val15,reg15⟩ := step15
  have pc15 : s15.pc = e.base + 60#64 := by rw [pp15,pc14,BitVec.add_assoc]; rfl
  have run15 := rr15.trans run14
  have sp15 := ss15.trans sp14
  have mem15 := mm15.trans mem14

  have hi0 : s15.readReg64 (.gpr 11#5) = 0#64 := by
    rw [val15,per14,six,show (6#64 : BitVec 64).toNat = 6 from rfl,Nat.div_eq_of_lt fit6]

  have fetch15 : e.prog.fetchMem s15.mem s15.pc = some i15 := by
    rw [pc15,mem15]
    exact fetch ⟨15,by decide⟩ t.mem (h.code ▸ loaded) _ (dec15 k _ _)
  obtain ⟨s16,eq16⟩ : ∃ u, u = e.prog.evalInst i15 s15 := ⟨_,rfl⟩
  have step16 := step_cbnz e.prog s15 11#5 52#64
  erw [← eq16] at step16
  obtain ⟨pp16,mm16,rr16,ss16,reg16⟩ := step16
  have pc16 : s16.pc = e.base + 64#64 := by rw [pp16,hi0,beq_self_eq_true,ite_eq_left rfl,pc15,BitVec.add_assoc]; rfl
  have run16 := rr16.trans run15
  have sp16 := ss16.trans sp15
  have mem16 := mm16.trans mem15

  have fetch16 : e.prog.fetchMem s16.mem s16.pc = some i16 := by
    rw [pc16,mem16]
    exact fetch ⟨16,by decide⟩ t.mem (h.code ▸ loaded) _ (dec16 k _ _)
  obtain ⟨s17,eq17⟩ : ∃ u, u = e.prog.evalInst i16 s16 := ⟨_,rfl⟩
  have step17 := step_madd e.prog s16 9#5 9#5 10#5 (by decide)
  erw [← eq17] at step17
  obtain ⟨pp17,mm17,rr17,ss17,_,val17,reg17⟩ := step17
  have pc17 : s17.pc = e.base + 68#64 := by rw [pp17,pc16,BitVec.add_assoc]; rfl
  have run17 := rr17.trans run16
  have sp17 := ss17.trans sp16
  have mem17 := mm17.trans mem16

  have prod : (s17.readReg64 (.gpr 9#5)).toNat = z / slots a.preset * 6 := by
    rw [val17,show s16.readReg64 .xzr = 0#64 from rfl,BitVec.zero_add,BitVec.toNat_mul,
      reg16,reg16,reg15 9#5 (by decide),reg15 10#5 (by decide),six,per14]
    exact Nat.mod_eq_of_lt fit6

  have fetch17 : e.prog.fetchMem s17.mem s17.pc = some i17 := by
    rw [pc17,mem17]
    exact fetch ⟨17,by decide⟩ t.mem (h.code ▸ loaded) _ (dec17 k _ _)
  obtain ⟨s18,eq18⟩ : ∃ u, u = e.prog.evalInst i17 s17 := ⟨_,rfl⟩
  have step18 := step_movz e.prog s17 10#5 (by decide) 10#16 0
  erw [← eq18] at step18
  obtain ⟨pp18,mm18,rr18,ss18,_,val18,reg18⟩ := step18
  have pc18 : s18.pc = e.base + 72#64 := by rw [pp18,pc17,BitVec.add_assoc]; rfl
  have run18 := rr18.trans run17
  have sp18 := ss18.trans sp17
  have mem18 := mm18.trans mem17

  have ten : s18.readReg64 (.gpr 10#5) = 10#64 := val18

  have fetch18 : e.prog.fetchMem s18.mem s18.pc = some i18 := by
    rw [pc18,mem18]
    exact fetch ⟨18,by decide⟩ t.mem (h.code ▸ loaded) _ (dec18 k _ _)
  obtain ⟨s19,eq19⟩ : ∃ u, u = e.prog.evalInst i18 s18 := ⟨_,rfl⟩
  have step19 := step_udiv e.prog 9#5 9#5 10#5 s18 (by decide) (by rw [ten];decide)
  erw [← eq19] at step19
  obtain ⟨pp19,mm19,rr19,ss19,_,val19,reg19⟩ := step19
  have pc19 : s19.pc = e.base + 76#64 := by rw [pp19,pc18,BitVec.add_assoc]; rfl
  have run19 := rr19.trans run18
  have sp19 := ss19.trans sp18
  have mem19 := mm19.trans mem18

  have out19 : s19.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (quorum a.preset z) := by
    rw [val19,reg18 9#5 (by decide),prod,ten];rfl
  have a19 : s19.readReg64 (.gpr 19#5) + 0#64 = addr a.out := by
    rw [BitVec.add_zero,reg19 19#5 (by decide),reg18 19#5 (by decide),reg17 19#5 (by decide),
      reg16,reg15 19#5 (by decide),reg14 19#5 (by decide),reg13 19#5 (by decide),ld.out]
  have cw : s19.mem.canWrite (addr a.out) 8 = true := by
    rw [mem19,canWrite_of_perm_eq r.perm]
    exact canWrite8_of_canWrite1 _ _ fun j hj => (v.writePerm _ (within_of_add fit hj)).2
  have fetch19 : e.prog.fetchMem s19.mem s19.pc = some i19 := by
    rw [pc19,mem19]
    exact fetch ⟨19,by decide⟩ t.mem (h.code ▸ loaded) i19 (dec19 k _ _)
  obtain ⟨s20,eq20⟩ : ∃ u, u = e.prog.evalInst i19 s19 := ⟨_,rfl⟩
  have step20 := step_str_off e.prog s19 9#5 19#5 0#64 _ _ a19 out19 cw
  rw [← eq20] at step20
  obtain ⟨pp20,mm20,rr20,ss20,reg20⟩ := step20
  have pc20 : s20.pc = e.base + 80#64 := by rw [pp20,pc19,BitVec.add_assoc]; rfl
  have run20 := rr20.trans run19
  have sp20 := ss20.trans sp19
  have mem20 := mm20
  rw [mem19] at mem20
  have after : e.prog.CodeLoaded s20.mem := by
    rw [mem20]
    exact codeLoaded_write64_outside loaded (progBounds h).1 (progBounds h).2 _ _ fit v.dataApart
  have fetch20 : e.prog.fetchMem s20.mem s20.pc = some i20 := by
    rw [pc20]
    exact fetch ⟨20,by decide⟩ s20.mem (h.code ▸ after) i20 (dec20 k _ _)
  obtain ⟨s21,eq21⟩ : ∃ u, u = e.prog.evalInst i20 s20 := ⟨_,rfl⟩
  have step21 := step_movz e.prog s20 0#5 (by decide) 0#16 0
  rw [← eq21] at step21
  obtain ⟨pp21,mm21,rr21,ss21,_,val21,reg21⟩ := step21
  have pc21 : s21.pc = e.base + 84#64 := by rw [pp21,pc20,BitVec.add_assoc]; rfl
  have run21 := rr21.trans run20
  have sp21 := ss21.trans sp20
  have mem21 := mm21.trans mem20

  refine ⟨s21,run21,pc21,sp21,mem21,?_,?_,small,?_⟩

  · change s21.readReg64 (.gpr 18#5) = _
    rw [reg21 18#5 (by decide),reg20,reg19 18#5 (by decide),reg18 18#5 (by decide),
      reg17 18#5 (by decide),reg16,reg15 18#5 (by decide),reg14 18#5 (by decide),reg13 18#5 (by decide)]
    exact ld.x18
  · change (s21.readReg64 (.gpr 0#5)).toNat = _
    rw [val21];rfl
  · intro f ev walk
    have ev12 : e.mkEvent (i12 k) s12 = ⟨e.base + 48#64,e.state.sp - 112#64,[],none⟩ := by
      rw [h.events]
      dsimp only [mkEvent,lantern_get_total_active_balance.mkEvent,dataAccesses,i12,evalAddrMode]
      rw [pc12,sp12]
    have ev13 : e.mkEvent i13 s13 = ⟨e.base + 52#64,e.state.sp - 112#64,[],none⟩ := by
      rw [h.events]
      dsimp only [mkEvent,lantern_get_total_active_balance.mkEvent,dataAccesses,i13,evalAddrMode]
      rw [pc13,sp13]
    have ev14 : e.mkEvent i14 s14 = ⟨e.base + 56#64,e.state.sp - 112#64,[],none⟩ := by
      rw [h.events]
      dsimp only [mkEvent,lantern_get_total_active_balance.mkEvent,dataAccesses,i14,evalAddrMode]
      rw [pc14,sp14]
    have ev15 : e.mkEvent i15 s15 = ⟨e.base + 60#64,e.state.sp - 112#64,[],none⟩ := by
      rw [h.events]
      dsimp only [mkEvent,lantern_get_total_active_balance.mkEvent,dataAccesses,i15,evalAddrMode]
      rw [pc15,sp15]
    have ev16 : e.mkEvent i16 s16 = ⟨e.base + 64#64,e.state.sp - 112#64,[],none⟩ := by
      rw [h.events]
      dsimp only [mkEvent,lantern_get_total_active_balance.mkEvent,dataAccesses,i16,evalAddrMode]
      rw [pc16,sp16]
    have ev17 : e.mkEvent i17 s17 = ⟨e.base + 68#64,e.state.sp - 112#64,[],none⟩ := by
      rw [h.events]
      dsimp only [mkEvent,lantern_get_total_active_balance.mkEvent,dataAccesses,i17,evalAddrMode]
      rw [pc17,sp17]
    have ev18 : e.mkEvent i18 s18 = ⟨e.base + 72#64,e.state.sp - 112#64,[],none⟩ := by
      rw [h.events]
      dsimp only [mkEvent,lantern_get_total_active_balance.mkEvent,dataAccesses,i18,evalAddrMode]
      rw [pc18,sp18]
    have ev19 : e.mkEvent i19 s19 = ⟨e.base + 76#64,e.state.sp - 112#64,[⟨true,addr a.out,8⟩],none⟩ := by
      rw [h.events]
      dsimp only [mkEvent,lantern_get_total_active_balance.mkEvent,dataAccesses,i19,evalAddrMode]
      rw [pc19,sp19,a19]
    have ev20 : e.mkEvent i20 s20 = ⟨e.base + 80#64,e.state.sp - 112#64,[],none⟩ := by
      rw [h.events]
      dsimp only [mkEvent,lantern_get_total_active_balance.mkEvent,dataAccesses,i20,evalAddrMode]
      rw [pc20,sp20]
    have w20 := dwalk_flat_step_state run20 fetch20 rfl rfl eq21 walk
    have w19 := dwalk_flat_step_state run19 fetch19 rfl rfl eq20 w20
    have w18 := dwalk_flat_step_state run18 fetch18 rfl rfl eq19 w19
    have w17 := dwalk_flat_step_state run17 fetch17 rfl rfl eq18 w18
    have w16 := dwalk_flat_step_state run16 fetch16 rfl rfl eq17 w17
    have w15 := dwalk_flat_step_state run15 fetch15 rfl rfl eq16 w16
    have w14 := dwalk_flat_step_state run14 fetch14 rfl rfl eq15 w15
    have w13 := dwalk_flat_step_state run13 fetch13 rfl rfl eq14 w14
    have w12 := dwalk_flat_step_state run12 fetch12 rfl rfl eq13 w13
    rw [ev12,ev13,ev14,ev15,ev16,ev17,ev18,ev19,ev20] at w12
    exact w12

end Lantern.Proofs.ARM64.BuilderPaymentQuorum
