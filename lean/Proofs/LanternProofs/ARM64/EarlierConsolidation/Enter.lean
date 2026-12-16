import LanternProofs.ARM64.EarlierConsolidation.Pre

namespace Lantern.Proofs.ARM64.EarlierConsolidation

open Lantern.Proofs.ARM64.BalanceChurn (apart_of_not_both_within bv64_sub48_toNat bv64_sub_toNat canRead_of_perm_mono canWrite_of_perm_eq codeLoaded_of_mem_eq)
open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.EarlierConsolidation Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem


variable {e : Contract.Env} {m : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s : Arm64.State}


def tmp (e : Contract.Env) := (e.state.sp - BitVec.ofNat 64 (dist)).toNat
def args (e : Contract.Env) (a : Args) := Lantern.Reference.ActivationCall.redirect a (tmp e)

theorem tmpAddr (e : Contract.Env) : addr (tmp e) = e.state.sp - BitVec.ofNat 64 (dist) := by
  unfold tmp addr; rw [BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem distBounds : 8 ≤ dist ∧ dist ≤ 16 := by decide

theorem tmpNat (v : Valid e m a) : tmp e = e.state.sp.toNat - dist :=
  bv64_sub_toNat _ _ (Nat.le_trans (distBounds).2 (by decide)) (Nat.le_trans (by decide : 48 ≤ 160) v.stackRoom)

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
  rw [pre.sp]; exact bv64_sub48_toNat _ (Nat.le_trans (by decide : 48 ≤ 160) v.stackRoom)

theorem stackSub (v : Valid e m a) (pre : Pre e a l s) (p : Lantern.Reference.Address)
    (hp : stack (child e l s) p) : stack e p := by
  change s.sp.toNat - 112 ≤ p.toNat ∧ p.toNat < s.sp.toNat at hp
  unfold stack
  rw [v.stackBytes]
  have := spNat v pre
  omega

theorem tmpIn (v : Valid e m a) (p : Lantern.Reference.Address) (hp : Within (tmp e) 8 p) : stack e p := by
  have room := v.stackRoom
  have db := distBounds
  unfold Within at hp
  rw [tmpNat v] at hp
  unfold stack
  rw [v.stackBytes]
  omega

theorem noTmp (v : Valid e m a) (pre : Pre e a l s) (p : Lantern.Reference.Address)
    (hp : stack (child e l s) p) : ¬Within (tmp e) 8 p := by
  change s.sp.toNat - 112 ≤ p.toNat ∧ p.toNat < s.sp.toNat at hp
  have := spNat v pre
  have room := v.stackRoom
  have db := distBounds
  unfold Within
  rw [tmpNat v]
  omega

theorem tmpSlot (h : Layout e a l) (v : Valid e m a) (ent : Entry m a) :
    Lantern.Reference.ActivationCall.Slot a (tmp e) := by
  have room := v.stackRoom
  have db := distBounds
  have ft : Fits (tmp e) 8 := by
    unfold Fits
    rw [tmpNat v]
    have := e.state.sp.isLt
    omega
  rcases ent.balance with ⟨_,_,lo,_,_,scr,_,_,_,_,_,_,_,_,st,_,_,en,_,be,sz,_⟩
  have scr2 := scr.2
  change 8 ≤ GetTotalActiveBalance.scratchSize m a.toBalance ∧
    Fits a.scratch (GetTotalActiveBalance.scratchSize m a.toBalance) at scr2
  have ht : 0 < a.stateBytes := by
    have pos : 0 < GetTotalActiveBalance.beaconStateMinBytes a.preset := by
      cases a.toBalance.preset <;> decide
    omega

  have aligned : tmp e % 8 = 0 := by
    rw [tmpNat v]
    have := v.spAligned
    have : dist = 8 ∨ dist = 16 := by decide
    omega
  refine ⟨⟨aligned,ft,?_,?_⟩,?_⟩
  · exact apart_of_not_both_within ft st (by decide) ht
      (fun p t u => h.separate p (.inl (.inl u)) (tmpIn v p t))
  · exact apart_of_not_both_within ft (by rw [sz]; exact scr2.2) (by decide) (by omega)
      (fun p t u => h.separate p (.inl (.inr (.inl u))) (tmpIn v p t))

  · exact apart_of_not_both_within ft ent.cfg (by decide) (by decide)
      (fun p t u => h.separate p (.inr u) (tmpIn v p t))

theorem inputEq (v : Valid e m a) (ent : Entry m a) (pre : Pre e a l s) :
    Lantern.Reference.ActivationCall.Inputs .balance m s.mem.read8 a :=
  Lantern.Reference.ActivationCall.inputs ent.toEntry fun p hp =>
    ((pre.outside p (fun u => (v.stackApart p u).2.1 (.inl hp))).trans (v.memory p)).symm

set_option maxHeartbeats 700000 in
theorem enter (h : Layout e a l) (v : Valid e m a) (ent : Entry m a)
    (pre : Pre e a l s) :

    Lantern.Reference.BalanceChurn.Entry .balance s.mem.read8 (args e a) ∧
    Lantern.Proofs.ARM64.BalanceChurn.Valid .balance (child e l s) s.mem.read8 (args e a) ∧
    Lantern.Proofs.ARM64.BalanceChurn.Layout .balance (child e l s) (args e a) l.toSite := by
  have inp := inputEq v ent pre
  have loaded : (child e l s).prog.CodeLoaded s.mem := by
    apply migrate (e := e) (n := 88) h.parent _ h.room (fun p hp => (h.free p hp).1) pre
    rfl
  have hg := h.inner
  have gta := migrate (e := e) (n := l.extent) hg.loaded (by
    unfold Lantern.Proofs.ARM64.BalanceChurn.Site.extent lantern_get_total_active_balance.linkedWords lantern_get_total_active_balance.linkedArr
    simp [Array.set!]) hg.fits (fun p hp => (h.images p (.inl hp)).1) pre
  have c1 := migrate (e := e) hg.l1 (by rfl) hg.fit1
    (fun p hp => (h.images p (.inr (.inl hp))).1) pre
  have c3 := migrate (e := e) hg.l3 (by cases l.preset <;> rfl) hg.fit3
    (fun p hp => (h.images p (.inr (.inr hp))).1) pre
  have move (p : Lantern.Reference.Address) (good : e.state.mem.canRead p 1 = true ∧ e.state.mem.canWrite p 1 = true) :
      s.mem.canRead p 1 = true ∧ s.mem.canWrite p 1 = true :=
    ⟨canRead_of_perm_mono pre.perm pre.lazy _ _ good.1,(canWrite_of_perm_eq pre.perm p 1).trans good.2⟩
  refine ⟨inp.enter ent.toEntry (tmpSlot h v ent),?_,?_⟩
  · have sp := spNat v pre
    have room := v.stackRoom
    refine ⟨loaded,h.room,pre.run,by change s.pc = l.target + 0#64; rw [pre.pc,BitVec.add_zero],
      fun _ => rfl,by change 4 ≤ 8; decide,?_,?_,?_,rfl,?_,?_,?_,?_,?_,?_⟩
    · intro i hi
      change i < 4 at hi
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases this with rfl|rfl|rfl|rfl
      · exact pre.x0
      · exact pre.x1
      · exact pre.x2
      · exact pre.x3.trans (tmpAddr e).symm
    · intro x hx
      change x ∈ [a.state,a.config,a.scratch,tmp e] at hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with hx|hx|hx|rfl
      · exact v.argFit x (by simp [argsList,BalanceChurn.argsList,Lantern.Reference.BalanceChurn.argsList,hx])
      · exact v.argFit x (by simp [argsList,BalanceChurn.argsList,Lantern.Reference.BalanceChurn.argsList,hx])
      · exact v.argFit x (by simp [argsList,BalanceChurn.argsList,Lantern.Reference.BalanceChurn.argsList,hx])
      · exact (e.state.sp - BitVec.ofNat 64 (dist)).isLt
    · change s.sp.toNat % 16 = 0
      have := v.spAligned
      omega
    · change 112 ≤ s.sp.toNat
      omega
    · intro p hp
      have he := stackSub v pre p hp
      exact ⟨fun hi => (h.free p hi).1 he,
        fun hr => (v.stackApart p he).2.1 (.inl ((inp.readable_iff (tmp e) p).mp hr)),noTmp v pre p hp⟩
    · exact fun p hp hi => (h.free p hi).1 (tmpIn v p hp)
    · exact fun p hp => move p (v.stackPerm p (stackSub v pre p hp))
    · exact fun p hp => canRead_of_perm_mono pre.perm pre.lazy p 1
        (v.readPerm p (.inl ((inp.readable_iff (tmp e) p).mp hp)))
    · exact fun p hp => move p (v.stackPerm p (tmpIn v p hp))
  · refine ⟨hg.preset,rfl,rfl,rfl,rfl,hg.reach,hg.name,gta,hg.fits,hg.current,hg.atSlot,hg.n1,hg.n3,
      c1,c3,hg.fit1,hg.fit3,hg.sep1,hg.sep3,hg.sep13,?_,?_,
      fun p hp => canRead_of_perm_mono pre.perm pre.lazy p 1 (h.state p hp),fun p hp => move p (h.scratch p hp)⟩
    · intro p hp
      exact ⟨fun hs => (h.images p hp).1 (stackSub v pre p hs),
        fun ht => (h.images p hp).1 (tmpIn v p ht),(hg.images p hp).2.2⟩
    intro p hp hs
    rcases hp with (u|u|u)|u
    · exact h.separate p (.inl (.inl u)) (stackSub v pre p hs)
    · exact h.separate p (.inl (.inr (.inl u))) (stackSub v pre p hs)
    · exact noTmp v pre p hs u
    · exact h.separate p (.inr u) (stackSub v pre p hs)

end Lantern.Proofs.ARM64.EarlierConsolidation
