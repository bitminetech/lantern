import LanternProofs.ARM64.BalanceChurn.Load

namespace Lantern.Proofs.ARM64.BalanceChurn

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.BalanceChurn Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem


variable {k : Kind} {e : Contract.Env} {m : Lantern.Reference.Memory} {a : Args}
    {l : Site} {t : Arm64.State}

theorem configFit (ent : Entry k m a) (off : Nat) (ok : off = divisorOffset k ∨ off = 176) :
    Fits (a.config + off) 8 := by
  have cfg : a.config + 1928 ≤ 2^64 := ent.cfg
  have ub : divisorOffset k ≤ 1368 := by cases k <;> decide
  unfold Fits
  omega

theorem readConfig (v : Valid k e m a) (ent : Entry k m a) (r : Resume e m a t)
    (off : Nat) (ok : off = divisorOffset k ∨ off = 176) :
    t.mem.canRead (addr (a.config + off)) 8 = true ∧
    t.mem.read64 (addr (a.config + off)) = BitVec.ofNat 64 (u64At m (a.config + off)) := by
  have fit := configFit ent off ok
  have inc (j : Nat) (hj : j < 8) : readable k m a (addr (a.config + off) + BitVec.ofNat 64 j) := by
    right
    rcases ok with rfl|rfl
    · exact .inl (within_of_add fit hj)
    · exact .inr (within_of_add fit hj)
  refine ⟨canRead_of_perm_mono r.perm r.lazy _ _ (canRead8_of_canRead1 _ _ fun j hj =>
    v.readPerm _ (inc j hj)),?_⟩
  have lt := GetTotalActiveBalance.u64At_lt m (a.config + off)
  apply read64_of_holdsU64 _ _ _ fit lt
  refine ⟨lt,u64At_eq_of_agree ?_⟩
  intro j hj
  unfold addr
  rw [BitVec.ofNat_add (a.config + off)]
  exact r.outside _ (fun hs => (v.stackApart _ hs).2.1 (inc j hj))

def mathTrace (k : Kind) (a : Args) (b sp : BitVec 64) : List Event :=
  [⟨b + 36#64,sp - 48#64,[⟨false,addr (a.config + divisorOffset k),8⟩],none⟩,
   ⟨b + 40#64,sp - 48#64,[],none⟩,
   ⟨b + 44#64,sp - 48#64,[⟨false,addr (a.config + 176),8⟩],none⟩,
   ⟨b + 48#64,sp - 48#64,[],none⟩,
   ⟨b + 52#64,sp - 48#64,[],none⟩,
   ⟨b + 56#64,sp - 48#64,[],none⟩,
   ⟨b + 60#64,sp - 48#64,[],none⟩,
   ⟨b + 64#64,sp - 48#64,[],none⟩,
   ⟨b + 68#64,sp - 48#64,[],none⟩,
   ⟨b + 72#64,sp - 48#64,[⟨true,addr a.out,8⟩],none⟩,
   ⟨b + 76#64,sp - 48#64,[],none⟩]

structure Computed (k : Kind) (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (t start stop : Arm64.State) : Prop where
  run : stop.status = .Running
  pc : stop.pc = e.base + 80#64
  sp : stop.sp = e.state.sp - 48#64
  mem : stop.mem = t.mem.write64 (addr a.out) (BitVec.ofNat 64 (rounded k m a))
  saved : ∀ i, 18 ≤ i → i ≤ 28 → stop.readReg64 (argReg i) = e.state.readReg64 (argReg i)
  status : (stop.readReg64 (argReg 0)).toNat = Status.OK
  small : rounded k m a < 2^64
  lift : ∀ f ev, DWalk e.prog e.mkEvent 0 stop f ev →
    DWalk e.prog e.mkEvent 0 start f (mathTrace k a e.base e.state.sp ++ ev)

theorem progBounds (h : Layout k e a l) : e.prog.base = e.base ∧ e.prog.code.length = e.textBytes := by
  rw [h.code,ofWords_code_length,h.text]
  exact ⟨rfl,by cases k <;> rfl⟩

set_option maxHeartbeats 1500000 in
theorem compute {s9 : Arm64.State} (h : Layout k e a l) (v : Valid k e m a) (ent : Entry k m a)
    (r : Resume e m a t) (good : (t.readReg64 (argReg 0)).toNat = Status.OK)
    (ld : Loaded e m a t s9) : ∃ u, Computed k e m a t s9 u := by
  have fetch := caller_fetchAt h.code
  have loaded := reloaded h v r
  have fit : Fits a.out 8 := ent.balance.2.2.2.2.2.2.2.1
  obtain ⟨crQ,rdQ⟩ := readConfig v ent r _ (.inl rfl)
  obtain ⟨crM,rdM⟩ := readConfig v ent r 176 (.inr rfl)
  let z := GetTotalActiveBalance.expectedTotalActiveBalance m a.toBalance
  let q := divisor k m a
  let low := minimum m a
  have zlt : z < 2^64 := (r.result good).1
  have qlt : q < 2^64 := GetTotalActiveBalance.u64At_lt _ _
  have lowlt : low < 2^64 := GetTotalActiveBalance.u64At_lt _ _
  have dlt : z / q < 2^64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) zlt
  have alt : amount k m a < 2^64 := by change max low (z / q) < 2^64; omega
  have small : rounded k m a < 2^64 := Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) alt
  have pc9 := ld.pc
  have mem9 := ld.mem
  have run9 := ld.run
  have sp9 := ld.sp
  have a9 : s9.readReg64 (.gpr 1#5) + BitVec.ofNat 64 (divisorOffset k) =
      addr (a.config + divisorOffset k) := by rw [ld.cfg]; exact (BitVec.ofNat_add _ _).symm
  have fetch9 : e.prog.fetchMem s9.mem s9.pc = some (i9 k) := by
    rw [pc9,mem9]
    exact fetch ⟨9,by decide⟩ t.mem (h.code ▸ loaded) (i9 k) (dec9 k _ _)
  obtain ⟨s10,eq10⟩ : ∃ u, u = e.prog.evalInst (i9 k) s9 := ⟨_,rfl⟩
  have step10 := step_ldr_off e.prog s9 10#5 1#5 (by decide) _ _ a9 (by rw [mem9]; exact crQ)
  rw [← eq10] at step10
  obtain ⟨pp10,mm10,rr10,ss10,_,val10,reg10⟩ := step10
  have pc10 : s10.pc = e.base + 40#64 := by rw [pp10,pc9,BitVec.add_assoc]; rfl
  have run10 := rr10.trans run9
  have sp10 := ss10.trans sp9
  have mem10 := mm10.trans mem9
  have q10 : s10.readReg64 (.gpr 10#5) = BitVec.ofNat 64 q := by
    rw [val10,mem9]; exact rdQ
  have nz : s10.readReg64 (.gpr 10#5) ≠ 0#64 := by
    intro hz
    have eq := congrArg BitVec.toNat (q10.symm.trans hz)
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt qlt] at eq
    exact (Nat.ne_of_gt ent.positive) eq
  have fetch10 : e.prog.fetchMem s10.mem s10.pc = some i10 := by
    rw [pc10,mem10]
    exact fetch ⟨10,by decide⟩ t.mem (h.code ▸ loaded) i10 (dec10 k _ _)
  obtain ⟨s11,eq11⟩ : ∃ u, u = e.prog.evalInst i10 s10 := ⟨_,rfl⟩
  have step11 := step_udiv e.prog 9#5 9#5 10#5 s10 (by decide) nz
  rw [← eq11] at step11
  obtain ⟨pp11,mm11,rr11,ss11,_,val11,reg11⟩ := step11
  have pc11 : s11.pc = e.base + 44#64 := by rw [pp11,pc10,BitVec.add_assoc]; rfl
  have run11 := rr11.trans run10
  have sp11 := ss11.trans sp10
  have mem11 := mm11.trans mem10
  have d11 : s11.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (z / q) := by
    have z9 : s9.readReg64 (.gpr 9#5) = BitVec.ofNat 64 z := ld.total
    rw [val11,reg10 _ (by decide : 9#5 ≠ 10#5),z9,q10,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt zlt,Nat.mod_eq_of_lt qlt]
  have a11 : s11.readReg64 (.gpr 1#5) + 176#64 = addr (a.config + 176) := by
    rw [reg11 1#5 (by decide),reg10 1#5 (by decide),ld.cfg]
    exact (BitVec.ofNat_add _ 176).symm
  have fetch11 : e.prog.fetchMem s11.mem s11.pc = some i11 := by
    rw [pc11,mem11]
    exact fetch ⟨11,by decide⟩ t.mem (h.code ▸ loaded) i11 (dec11 k _ _)
  obtain ⟨s12,eq12⟩ : ∃ u, u = e.prog.evalInst i11 s11 := ⟨_,rfl⟩
  have step12 := step_ldr_off e.prog s11 10#5 1#5 (by decide) _ _ a11 (by rw [mem11]; exact crM)
  rw [← eq12] at step12
  obtain ⟨pp12,mm12,rr12,ss12,_,val12,reg12⟩ := step12
  have pc12 : s12.pc = e.base + 48#64 := by rw [pp12,pc11,BitVec.add_assoc]; rfl
  have run12 := rr12.trans run11
  have sp12 := ss12.trans sp11
  have mem12 := mm12.trans mem11
  have low12 : s12.readReg64 (.gpr 10#5) = BitVec.ofNat 64 low := by
    rw [val12,mem11]; exact rdM
  have d12 : s12.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (z / q) := by
    rw [reg12 9#5 (by decide),d11]
  have fetch12 : e.prog.fetchMem s12.mem s12.pc = some i12 := by
    rw [pc12,mem12]
    exact fetch ⟨12,by decide⟩ t.mem (h.code ▸ loaded) i12 (dec12 k _ _)
  obtain ⟨s13,eq13⟩ : ∃ u, u = e.prog.evalInst i12 s12 := ⟨_,rfl⟩
  have step13 := step_cmp e.prog s12 9#5 10#5
  rw [← eq13] at step13
  obtain ⟨pp13,mm13,rr13,ss13,flag,_,reg13⟩ := step13
  have pc13 : s13.pc = e.base + 52#64 := by rw [pp13,pc12,BitVec.add_assoc]; rfl
  have run13 := rr13.trans run12
  have sp13 := ss13.trans sp12
  have mem13 := mm13.trans mem12
  have cmp : ConditionHolds .HI s13.pstate = decide (low < z / q) := by
    change (s13.pstate.c && !s13.pstate.z) = _
    rw [flag,low12,d12,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt lowlt,Nat.mod_eq_of_lt dlt]
  have fetch13 : e.prog.fetchMem s13.mem s13.pc = some i13 := by
    rw [pc13,mem13]
    exact fetch ⟨13,by decide⟩ t.mem (h.code ▸ loaded) i13 (dec13 k _ _)
  obtain ⟨s14,eq14⟩ : ∃ u, u = e.prog.evalInst i13 s13 := ⟨_,rfl⟩
  have step14 := step_csel_hi e.prog s13 9#5 9#5 10#5 (by decide)
  rw [← eq14] at step14
  obtain ⟨pp14,mm14,rr14,ss14,_,val14,reg14⟩ := step14
  have pc14 : s14.pc = e.base + 56#64 := by rw [pp14,pc13,BitVec.add_assoc]; rfl
  have run14 := rr14.trans run13
  have sp14 := ss14.trans sp13
  have mem14 := mm14.trans mem13
  have amt : s14.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (amount k m a) := by
    rw [val14,cmp,reg13,reg13,d12,low12]
    change _ = BitVec.ofNat 64 (max low (z / q))
    by_cases lt : low < z / q
    · simp [lt,Nat.max_eq_right (Nat.le_of_lt lt)]
    · simp [lt,Nat.max_eq_left (Nat.le_of_not_gt lt)]
  have fetch14 : e.prog.fetchMem s14.mem s14.pc = some i14 := by
    rw [pc14,mem14]
    exact fetch ⟨14,by decide⟩ t.mem (h.code ▸ loaded) i14 (dec14 k _ _)
  obtain ⟨s15,eq15⟩ : ∃ u, u = e.prog.evalInst i14 s14 := ⟨_,rfl⟩
  have step15 := step_movz e.prog s14 10#5 (by decide) 0xca00#16 0
  rw [← eq15] at step15
  obtain ⟨pp15,mm15,rr15,ss15,_,val15,reg15⟩ := step15
  have pc15 : s15.pc = e.base + 60#64 := by rw [pp15,pc14,BitVec.add_assoc]; rfl
  have run15 := rr15.trans run14
  have sp15 := ss15.trans sp14
  have mem15 := mm15.trans mem14
  have fetch15 : e.prog.fetchMem s15.mem s15.pc = some i15 := by
    rw [pc15,mem15]
    exact fetch ⟨15,by decide⟩ t.mem (h.code ▸ loaded) i15 (dec15 k _ _)
  obtain ⟨s16,eq16⟩ : ∃ u, u = e.prog.evalInst i15 s15 := ⟨_,rfl⟩
  have step16 := step_movk e.prog s15 10#5 (by decide) 0x3b9a#16 16 _ val15
  rw [← eq16] at step16
  obtain ⟨pp16,mm16,rr16,ss16,_,val16,reg16⟩ := step16
  have pc16 : s16.pc = e.base + 64#64 := by rw [pp16,pc15,BitVec.add_assoc]; rfl
  have run16 := rr16.trans run15
  have sp16 := ss16.trans sp15
  have mem16 := mm16.trans mem15
  have inc16 : s16.readReg64 (.gpr 10#5) = 1000000000#64 := val16
  have fetch16 : e.prog.fetchMem s16.mem s16.pc = some i16 := by
    rw [pc16,mem16]
    exact fetch ⟨16,by decide⟩ t.mem (h.code ▸ loaded) i16 (dec16 k _ _)
  obtain ⟨s17,eq17⟩ : ∃ u, u = e.prog.evalInst i16 s16 := ⟨_,rfl⟩
  have step17 := step_udiv e.prog 11#5 9#5 10#5 s16 (by decide) (by rw [inc16]; decide)
  rw [← eq17] at step17
  obtain ⟨pp17,mm17,rr17,ss17,_,val17,reg17⟩ := step17
  have pc17 : s17.pc = e.base + 68#64 := by rw [pp17,pc16,BitVec.add_assoc]; rfl
  have run17 := rr17.trans run16
  have sp17 := ss17.trans sp16
  have mem17 := mm17.trans mem16
  have quot : s17.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (amount k m a / 1000000000) := by
    rw [val17,inc16,reg16 9#5 (by decide),reg15 9#5 (by decide),amt,BitVec.toNat_ofNat,Nat.mod_eq_of_lt alt]
    rfl
  have fetch17 : e.prog.fetchMem s17.mem s17.pc = some i17 := by
    rw [pc17,mem17]
    exact fetch ⟨17,by decide⟩ t.mem (h.code ▸ loaded) i17 (dec17 k _ _)
  obtain ⟨s18,eq18⟩ : ∃ u, u = e.prog.evalInst i17 s17 := ⟨_,rfl⟩
  have step18 := step_madd e.prog s17 9#5 11#5 10#5 (by decide)
  rw [← eq18] at step18
  obtain ⟨pp18,mm18,rr18,ss18,_,val18,reg18⟩ := step18
  have pc18 : s18.pc = e.base + 72#64 := by rw [pp18,pc17,BitVec.add_assoc]; rfl
  have run18 := rr18.trans run17
  have sp18 := ss18.trans sp17
  have mem18 := mm18.trans mem17
  have out18 : s18.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (rounded k m a) := by
    rw [val18,quot,reg17 10#5 (by decide),inc16,show s17.readReg64 .xzr = 0#64 from rfl,BitVec.zero_add]
    exact (BitVec.ofNat_mul _ 1000000000).symm
  have a18 : s18.readReg64 (.gpr 3#5) + 0#64 = addr a.out := by
    rw [BitVec.add_zero,reg18 3#5 (by decide),reg17 3#5 (by decide),reg16 3#5 (by decide),
      reg15 3#5 (by decide),reg14 3#5 (by decide),reg13,reg12 3#5 (by decide),reg11 3#5 (by decide),
      reg10 3#5 (by decide),ld.out]
  have cw : s18.mem.canWrite (addr a.out) 8 = true := by
    rw [mem18,canWrite_of_perm_eq r.perm]
    exact canWrite8_of_canWrite1 _ _ fun j hj => (v.writePerm _ (within_of_add fit hj)).2
  have fetch18 : e.prog.fetchMem s18.mem s18.pc = some i18 := by
    rw [pc18,mem18]
    exact fetch ⟨18,by decide⟩ t.mem (h.code ▸ loaded) i18 (dec18 k _ _)
  obtain ⟨s19,eq19⟩ : ∃ u, u = e.prog.evalInst i18 s18 := ⟨_,rfl⟩
  have step19 := step_str_off e.prog s18 9#5 3#5 0#64 _ _ a18 out18 cw
  rw [← eq19] at step19
  obtain ⟨pp19,mm19,rr19,ss19,reg19⟩ := step19
  have pc19 : s19.pc = e.base + 76#64 := by rw [pp19,pc18,BitVec.add_assoc]; rfl
  have run19 := rr19.trans run18
  have sp19 := ss19.trans sp18
  have mem19 := mm19
  rw [mem18] at mem19
  have after : e.prog.CodeLoaded s19.mem := by
    rw [mem19]
    exact codeLoaded_write64_outside loaded (progBounds h).1 (progBounds h).2 _ _ fit v.dataApart
  have fetch19 : e.prog.fetchMem s19.mem s19.pc = some i19 := by
    rw [pc19]
    exact fetch ⟨19,by decide⟩ s19.mem (h.code ▸ after) i19 (dec19 k _ _)
  obtain ⟨s20,eq20⟩ : ∃ u, u = e.prog.evalInst i19 s19 := ⟨_,rfl⟩
  have step20 := step_movz e.prog s19 0#5 (by decide) 0#16 0
  rw [← eq20] at step20
  obtain ⟨pp20,mm20,rr20,ss20,_,val20,reg20⟩ := step20
  have pc20 : s20.pc = e.base + 80#64 := by rw [pp20,pc19,BitVec.add_assoc]; rfl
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
    rw [reg20 _ (ne 0#5 (by decide)),reg19,reg18 _ (ne 9#5 (by decide)),reg17 _ (ne 11#5 (by decide)),
      reg16 _ (ne 10#5 (by decide)),reg15 _ (ne 10#5 (by decide)),reg14 _ (ne 9#5 (by decide)),
      reg13,reg12 _ (ne 10#5 (by decide)),reg11 _ (ne 9#5 (by decide)),reg10 _ (ne 10#5 (by decide))]
    exact ld.saved _ lo hi
  · change (s20.readReg64 (.gpr 0#5)).toNat = _
    rw [val20]; rfl
  · intro f ev walk
    have ev9 : e.mkEvent (i9 k) s9 = ⟨e.base + 36#64,e.state.sp - 48#64,[⟨false,addr (a.config + divisorOffset k),8⟩],none⟩ := by
      rw [h.events]
      dsimp only [mkEvent,lantern_get_total_active_balance.mkEvent,dataAccesses,i9,evalAddrMode]
      rw [pc9,sp9,a9]
    have ev10 : e.mkEvent i10 s10 = ⟨e.base + 40#64,e.state.sp - 48#64,[],none⟩ := by
      rw [h.events]
      dsimp only [mkEvent,lantern_get_total_active_balance.mkEvent,dataAccesses,i10]
      rw [pc10,sp10]
    have ev11 : e.mkEvent i11 s11 = ⟨e.base + 44#64,e.state.sp - 48#64,[⟨false,addr (a.config + 176),8⟩],none⟩ := by
      rw [h.events]
      dsimp only [mkEvent,lantern_get_total_active_balance.mkEvent,dataAccesses,i11,evalAddrMode]
      rw [pc11,sp11,a11]
    have ev12 : e.mkEvent i12 s12 = ⟨e.base + 48#64,e.state.sp - 48#64,[],none⟩ := by
      rw [h.events]
      dsimp only [mkEvent,lantern_get_total_active_balance.mkEvent,dataAccesses,i12]
      rw [pc12,sp12]
    have ev13 : e.mkEvent i13 s13 = ⟨e.base + 52#64,e.state.sp - 48#64,[],none⟩ := by
      rw [h.events]
      dsimp only [mkEvent,lantern_get_total_active_balance.mkEvent,dataAccesses,i13]
      rw [pc13,sp13]
    have ev14 : e.mkEvent i14 s14 = ⟨e.base + 56#64,e.state.sp - 48#64,[],none⟩ := by
      rw [h.events]
      dsimp only [mkEvent,lantern_get_total_active_balance.mkEvent,dataAccesses,i14]
      rw [pc14,sp14]
    have ev15 : e.mkEvent i15 s15 = ⟨e.base + 60#64,e.state.sp - 48#64,[],none⟩ := by
      rw [h.events]
      dsimp only [mkEvent,lantern_get_total_active_balance.mkEvent,dataAccesses,i15]
      rw [pc15,sp15]
    have ev16 : e.mkEvent i16 s16 = ⟨e.base + 64#64,e.state.sp - 48#64,[],none⟩ := by
      rw [h.events]
      dsimp only [mkEvent,lantern_get_total_active_balance.mkEvent,dataAccesses,i16]
      rw [pc16,sp16]
    have ev17 : e.mkEvent i17 s17 = ⟨e.base + 68#64,e.state.sp - 48#64,[],none⟩ := by
      rw [h.events]
      dsimp only [mkEvent,lantern_get_total_active_balance.mkEvent,dataAccesses,i17]
      rw [pc17,sp17]
    have ev18 : e.mkEvent i18 s18 = ⟨e.base + 72#64,e.state.sp - 48#64,[⟨true,addr a.out,8⟩],none⟩ := by
      rw [h.events]
      dsimp only [mkEvent,lantern_get_total_active_balance.mkEvent,dataAccesses,i18,evalAddrMode]
      rw [pc18,sp18,a18]
    have ev19 : e.mkEvent i19 s19 = ⟨e.base + 76#64,e.state.sp - 48#64,[],none⟩ := by
      rw [h.events]
      dsimp only [mkEvent,lantern_get_total_active_balance.mkEvent,dataAccesses,i19]
      rw [pc19,sp19]
    have w19 := dwalk_flat_step_state run19 fetch19 rfl rfl eq20 walk
    have w18 := dwalk_flat_step_state run18 fetch18 rfl rfl eq19 w19
    have w17 := dwalk_flat_step_state run17 fetch17 rfl rfl eq18 w18
    have w16 := dwalk_flat_step_state run16 fetch16 rfl rfl eq17 w17
    have w15 := dwalk_flat_step_state run15 fetch15 rfl rfl eq16 w16
    have w14 := dwalk_flat_step_state run14 fetch14 rfl rfl eq15 w15
    have w13 := dwalk_flat_step_state run13 fetch13 rfl rfl eq14 w14
    have w12 := dwalk_flat_step_state run12 fetch12 rfl rfl eq13 w13
    have w11 := dwalk_flat_step_state run11 fetch11 rfl rfl eq12 w12
    have w10 := dwalk_flat_step_state run10 fetch10 rfl rfl eq11 w11
    have w9 := dwalk_flat_step_state run9 fetch9 rfl rfl eq10 w10
    rw [ev9,ev10,ev11,ev12,ev13,ev14,ev15,ev16,ev17,ev18,ev19] at w9
    exact w9

end Lantern.Proofs.ARM64.BalanceChurn
