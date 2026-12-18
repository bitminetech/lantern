import LanternProofs.ARM64.ConsolidationUpdate.Child

namespace Lantern.Proofs.ARM64.ConsolidationUpdate

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ChurnUpdate Lantern.Proofs.ChurnUpdate
open Lantern.Proofs.ARM64.lantern_get_total_active_balance (mkEvent)
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

open Lantern.ARM64.ForkDataRoot (Stable platform field store)
open Lantern.Reference.ForkDataRoot (Wrote)
open Lantern.ARM64


variable {l : Site}

theorem migrateBalance (ha : admitted e m a) (hl : Layout e a l) (h : Call e m a s)
    {w : Env} {b : Lantern.Reference.BalanceChurn.Kind} (hw : w.state = e.state)
    (hstack : w.stackBytes = 112)
    (hg : Lantern.Proofs.ARM64.BalanceChurn.Layout b w a.toLimit l.toSite) :
    Lantern.Proofs.ARM64.BalanceChurn.Layout b {w with state := s} (childArgs a (tmp e)) l.toSite := by
  have hg0 := hg.loaded
  have hg1 := hg.l1
  have hg3 := hg.l3
  rw [hw] at hg0 hg1 hg3
  have gta := migrate (e := e) (n := l.extent) hg0 (by
    unfold Lantern.Proofs.ARM64.BalanceChurn.Site.extent lantern_get_total_active_balance.linkedWords lantern_get_total_active_balance.linkedArr
    simp [Array.set!]) hg.fits (fun p hp => (hl.images p (.inl hp)).1) ha h
  have c1 := migrate (e := e) hg1 (by rfl) hg.fit1
    (fun p hp => (hl.images p (.inr (.inl hp))).1) ha h
  have c3 := migrate (e := e) hg3 (by cases l.preset <;> rfl) hg.fit3
    (fun p hp => (hl.images p (.inr (.inr hp))).1) ha h
  have inc (p : Reference.Address) (hp : stack {w with state := s} p) : stack (sub e a l s) p := by
    change s.sp.toNat - w.stackBytes ≤ p.toNat ∧ p.toNat < s.sp.toNat at hp
    change s.sp.toNat - depth a ≤ p.toNat ∧ p.toNat < s.sp.toNat
    unfold depth;split <;> omega
  refine ⟨hg.preset,hg.text,hg.entry,hg.events,hg.code,hg.reach,hg.name,gta,hg.fits,
    hg.current,hg.atSlot,hg.n1,hg.n3,c1,c3,hg.fit1,hg.fit3,hg.sep1,hg.sep3,hg.sep13,?_,?_,?_,
    fun p hp => movePerm h p (hl.scratch p hp)⟩
  · intro p hp
    exact ⟨fun hs => (hl.images p hp).1 (stackSub ha h (inc p hs)).1,
      fun ht => (hl.images p hp).1 (tmpIn ha ht),(hg.images p hp).2.2⟩
  · exact fun p hp hs => separate ha hl h p hp (inc p hs)
  · intro p hp
    apply h.stable.read
    rw [← hw]
    exact hg.state p hp

theorem migrateGloas (ha : admitted e m a) (hl : Layout e a l) (h : Call e m a s)
    {w : Env} (hw : w.state = e.state)
    (hstack : w.stackBytes = 112)
    (hg : Lantern.Proofs.ARM64.GloasConsolidation.Layout a.preset w a.toLimit (lateSite l)) :
    Lantern.Proofs.ARM64.GloasConsolidation.Layout a.preset {w with state := s} (childArgs a (tmp e)) (lateSite l) := by
  have hg0 := hg.loaded
  have hg1 := hg.l1
  have hg3 := hg.l3
  rw [hw] at hg0 hg1 hg3
  have gta := migrate (e := e) (n := l.extent) hg0 (by
    change 4 * (lantern_get_total_active_balance.linkedWords l.preset l.callee l.epoch).length = l.extent
    unfold Lantern.Proofs.ARM64.BalanceChurn.Site.extent lantern_get_total_active_balance.linkedWords lantern_get_total_active_balance.linkedArr
    simp [Array.set!]) hg.fits (fun p hp => (hl.images p (.inl hp)).1) ha h
  have c1 := migrate (e := e) hg1 (by rfl) hg.fit1
    (fun p hp => (hl.images p (.inr (.inl hp))).1) ha h
  have c3 := migrate (e := e) hg3 (by cases (lateSite l).preset <;> rfl) hg.fit3
    (fun p hp => (hl.images p (.inr (.inr hp))).1) ha h
  have inc (p : Reference.Address) (hp : stack {w with state := s} p) : stack (sub e a l s) p := by
    change s.sp.toNat - w.stackBytes ≤ p.toNat ∧ p.toNat < s.sp.toNat at hp
    change s.sp.toNat - depth a ≤ p.toNat ∧ p.toNat < s.sp.toNat
    unfold depth;split <;> omega
  refine ⟨hg.preset,hg.text,hg.entry,hg.events,hg.code,hg.reach,hg.name,gta,hg.fits,
    hg.current,hg.atSlot,hg.n1,hg.n3,c1,c3,hg.fit1,hg.fit3,hg.sep1,hg.sep3,hg.sep13,?_,?_,?_,
    fun p hp => movePerm h p (hl.scratch p hp)⟩
  · intro p hp
    exact ⟨fun hs => (hl.images p hp).1 (stackSub ha h (inc p hs)).1,
      fun ht => (hl.images p hp).1 (tmpIn ha ht),(hg.images p hp).2.2⟩
  · exact fun p hp hs => separate ha hl h p hp (inc p hs)
  · intro p hp
    apply h.stable.read
    rw [← hw]
    exact hg.state p hp

theorem migrateLayer (ha : admitted e m a) (hl : Layout e a l) (h : Call e m a s) :
    layer e a l s (childArgs a (tmp e)) := by
  have inner := hl.inner
  unfold layer at inner ⊢
  split
  next late =>
    rw [ite_eq_left late] at inner
    exact migrateGloas (w:=sub e a l e.state) ha hl h rfl (by change depth a = 112;unfold depth;rw [ite_eq_left late]) inner
  next early =>
    rw [ite_eq_right early] at inner
    have mid := hl.middle (Bool.eq_false_iff.mpr early)
    have ld := migrate (e := e) (n:=88) inner.parent rfl inner.room (fun p hp => (mid p hp).1) ha h
    refine ⟨inner.text,inner.entry,inner.events,inner.code,inner.call,inner.callee,ld,inner.room,?_,
      migrateBalance (w:=Lantern.Proofs.ARM64.EarlierConsolidation.child (sub e a l e.state) l e.state) ha hl h rfl rfl inner.inner,?_,separate ha hl h,
      fun p hp => h.stable.read (ha.2.readPerm p (.inl hp)),fun p hp => movePerm h p (hl.scratch p hp)⟩
    · intro p hp
      exact ⟨fun hs => (mid p hp).1 (stackSub ha h hs).1,
        fun ht => (mid p hp).1 (tmpIn ha ht),(inner.free p hp).2.2⟩
    · intro p hp
      exact ⟨fun hs => (hl.images p hp).1 (stackSub ha h hs).1,
        fun ht => (hl.images p hp).1 (tmpIn ha ht),(inner.images p hp).2.2⟩

end Lantern.Proofs.ARM64.ConsolidationUpdate
