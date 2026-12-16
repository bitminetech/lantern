import LanternProofs.ARM64.BaseReward.Pre

namespace Lantern.Proofs.ARM64.BaseReward

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.GetBaseRewardPerIncrement Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem


variable {e : Contract.Env} {m : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s : Arm64.State}

theorem bv64_sub24_toNat (sp : BitVec 64) (h : 48 ≤ sp.toNat) :
    (sp - 24#64).toNat = sp.toNat - 24 := by bv_omega

theorem bv64_sub24_aligned8 (sp : BitVec 64) (h48 : 48 ≤ sp.toNat) (hal : sp.toNat % 16 = 0) :
    (sp - 24#64).toNat % 8 = 0 := by
  rw [bv64_sub24_toNat sp h48]; omega

def tmp (e : Contract.Env) := (e.state.sp - 24#64).toNat

def args (e : Contract.Env) (a : Args) := Lantern.Reference.BalanceCall.redirect a (tmp e)

theorem tmpAddr (e : Contract.Env) : addr (tmp e) = e.state.sp - 24#64 := by
  unfold tmp addr; rw [BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem migrate {b : BitVec 64} {ws : List (BitVec 32)} {n : Nat}
    (loaded : (Arm64.Program.ofWords b ws).CodeLoaded e.state.mem)
    (len : 4 * ws.length = n) (valid : Fits b.toNat n)
    (apart : ∀ p, Within b.toNat n p → ¬stack e p) (pre : Pre e a l s) :
    (Arm64.Program.ofWords b ws).CodeLoaded s.mem := by
  refine codeLoaded_of_mem_eq loaded (fun i hi => pre.outside _ (apart _ ?_)) pre.perm pre.lazy
  rw [ofWords_code_length] at hi
  unfold Fits at valid
  change Within b.toNat n (b + BitVec.ofNat 64 i)
  unfold Within
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2^64),
    Nat.mod_eq_of_lt (by omega)]
  omega

theorem spNat (v : Valid e m a) (pre : Pre e a l s) :
    s.sp.toNat = e.state.sp.toNat - 48 := by
  rw [pre.sp]; exact bv64_sub48_toNat _ (Nat.le_trans (by decide : 48 ≤ 112) v.stackRoom)

theorem stackSub (v : Valid e m a) (pre : Pre e a l s) (p : Lantern.Reference.Address)
    (hp : stack (child e l s) p) : stack e p := by
  change s.sp.toNat - 64 ≤ p.toNat ∧ p.toNat < s.sp.toNat at hp
  unfold stack
  rw [v.stackBytes]
  have := spNat v pre
  omega

theorem tmpIn (v : Valid e m a) (p : Lantern.Reference.Address) (hp : Within (tmp e) 8 p) : stack e p := by
  have room := v.stackRoom
  unfold Within tmp at hp
  rw [bv64_sub24_toNat _ (by omega)] at hp
  unfold stack
  rw [v.stackBytes]
  omega

theorem noTmp (v : Valid e m a) (pre : Pre e a l s) (p : Lantern.Reference.Address)
    (hp : stack (child e l s) p) : ¬Within (tmp e) 8 p := by
  change s.sp.toNat - 64 ≤ p.toNat ∧ p.toNat < s.sp.toNat at hp
  have := spNat v pre
  have room := v.stackRoom
  unfold Within tmp
  rw [bv64_sub24_toNat _ (by omega)]
  omega

theorem tmpSlot (h : Layout e a l) (v : Valid e m a) (ent : Entry m a) :
    Lantern.Reference.BalanceCall.Slot a (tmp e) := by
  have room := v.stackRoom
  have ft : Fits (tmp e) 8 := by
    unfold Fits tmp
    rw [bv64_sub24_toNat _ (by omega)]
    have := e.state.sp.isLt
    omega
  rcases ent.balance with ⟨_,_,lo,_,_,scr,_,_,_,_,_,_,_,_,st,_,_,en,_,be,sz,_⟩
  have scr2 := scr.2
  change 8 ≤ GetTotalActiveBalance.scratchSize m a ∧
    Fits a.scratch (GetTotalActiveBalance.scratchSize m a) at scr2
  have ht : 0 < a.stateBytes := by
    have pos : 0 < GetTotalActiveBalance.beaconStateMinBytes a.preset := by
      cases a.preset <;> decide
    omega
  refine ⟨bv64_sub24_aligned8 _ (by omega) v.spAligned,ft,?_,?_⟩
  · exact apart_of_not_both_within ft st (by decide) ht
      (fun p t u => h.separate p (.inl u) (tmpIn v p t))
  · exact apart_of_not_both_within ft (by rw [sz]; exact scr2.2) (by decide) (by omega)
      (fun p t u => h.separate p (.inr (.inl u)) (tmpIn v p t))

theorem inputEq (v : Valid e m a) (ent : Entry m a) (pre : Pre e a l s) :
    Lantern.Reference.BalanceCall.Inputs m s.mem.read8 a :=
  Lantern.Reference.BalanceCall.inputs ent.balance fun p hp =>
    ((pre.outside p (fun u => (v.stackApart p u).2.1 hp)).trans (v.memory p)).symm

set_option maxHeartbeats 700000 in
theorem enter (h : Layout e a l) (v : Valid e m a) (ent : Entry m a)
    (pre : Pre e a l s) :
    GetTotalActiveBalance.entry s.mem.read8 (args e a) ∧
    lantern_get_total_active_balance.machine.admissible (child e l s) s.mem.read8 (args e a) ∧
    lantern_get_total_active_balance.LinkedAt (child e l s) (args e a).preset l.epoch l.slot := by
  have inp := inputEq v ent pre
  have loaded : (child e l s).prog.CodeLoaded s.mem := by
    apply migrate (e := e) (n := l.extent) h.loaded _ h.fits
      (fun p hp => (h.images p (.inl hp)).1) pre
    unfold Site.extent lantern_get_total_active_balance.linkedWords lantern_get_total_active_balance.linkedArr
    simp [Array.set!]
  have c1 := migrate (e := e) h.l1 (by rfl) h.fit1
    (fun p hp => (h.images p (.inr (.inl hp))).1) pre
  have c3 := migrate (e := e) h.l3 (by cases l.preset <;> rfl) h.fit3
    (fun p hp => (h.images p (.inr (.inr hp))).1) pre
  have eq : (args e a).preset = l.preset := h.preset.symm
  have lk : lantern_get_total_active_balance.LinkedAt (child e l s) (args e a).preset l.epoch l.slot := by
    rw [eq]
    exact ⟨rfl,h.current,h.atSlot,h.n1,h.n3,c1,c3,
      fun p hp hs => (h.images p (.inr (.inl hp))).1 (stackSub v pre p hs),
      fun p hp hs => (h.images p (.inr (.inr hp))).1 (stackSub v pre p hs),
      h.fit1,h.fit3,h.sep1,h.sep3,h.sep13⟩
  have cp : lantern_get_total_active_balance.HasCalleePreset (child e l s) (args e a).preset :=
    ⟨by rw [eq]; rfl,rfl,rfl,l.epoch,l.slot,lk⟩
  have move (p : Lantern.Reference.Address) (good : e.state.mem.canRead p 1 = true ∧ e.state.mem.canWrite p 1 = true) :
      s.mem.canRead p 1 = true ∧ s.mem.canWrite p 1 = true :=
    ⟨canRead_of_perm_mono pre.perm pre.lazy _ _ good.1,(canWrite_of_perm_eq pre.perm p 1).trans good.2⟩
  refine ⟨inp.enter ent.balance (tmpSlot h v ent),⟨⟨⟨_,cp⟩,?_⟩,cp,?_⟩,lk⟩
  · have sp := spNat v pre
    have room := v.stackRoom
    refine ⟨loaded,h.fits,pre.run,by change s.pc = l.callee + 0#64; rw [pre.pc,BitVec.add_zero],
      fun _ => rfl,by change 3 ≤ 8; decide,?_,?_,?_,rfl,?_,?_,?_,?_,?_,?_⟩
    · intro i hi
      change i < 3 at hi
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl|rfl|rfl
      · exact pre.x0
      · exact pre.x1
      · exact pre.x2.trans (tmpAddr e).symm
    · intro x hx
      change x ∈ [a.state,a.scratch,tmp e] at hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with hx|hx|rfl
      · exact v.argFit x (by simp [argsList,hx])
      · exact v.argFit x (by simp [argsList,hx])
      · exact (e.state.sp - 24#64).isLt
    · change s.sp.toNat % 16 = 0
      have := v.spAligned
      omega
    · change 64 ≤ s.sp.toNat
      omega
    · intro p hp
      have he := stackSub v pre p hp
      exact ⟨fun hi => (h.images p (.inl hi)).1 he,
        fun hr => (v.stackApart p he).2.1 ((inp.readable_iff (tmp e) p).mp hr),noTmp v pre p hp⟩
    · exact fun p hp hi => (h.images p (.inl hi)).1 (tmpIn v p hp)
    · exact fun p hp => move p (v.stackPerm p (stackSub v pre p hp))
    · exact fun p hp => canRead_of_perm_mono pre.perm pre.lazy p 1
        (v.readPerm p ((inp.readable_iff (tmp e) p).mp hp))
    · exact fun p hp => move p (v.stackPerm p (tmpIn v p hp))
  · refine ⟨?_,fun p hp => canRead_of_perm_mono pre.perm pre.lazy p 1 (h.state p hp),
      fun p hp => move p (h.scratch p hp)⟩
    intro p hp hs
    rcases hp with u|u|u
    · exact h.separate p (.inl u) (stackSub v pre p hs)
    · exact h.separate p (.inr (.inl u)) (stackSub v pre p hs)
    · exact noTmp v pre p hs u

end Lantern.Proofs.ARM64.BaseReward
