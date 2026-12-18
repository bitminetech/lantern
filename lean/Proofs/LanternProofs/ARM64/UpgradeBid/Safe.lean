import LanternProofs.ARM64.UpgradeBid.Part1
import LanternProofs.ARM64.UpgradeBid.Part2
import LanternProofs.ARM64.UpgradeBid.Part3
import LanternProofs.ARM64.UpgradeBid.Part4
import LanternProofs.ARM64.UpgradeBid.Part5
import LanternProofs.ARM64.UpgradeBid.Part6
import LanternProofs.ARM64.UpgradeBid.Part7
import LanternProofs.ARM64.UpgradeBid.Part8
import LanternProofs.ARM64.UpgradeBid.Part9
import LanternProofs.ARM64.UpgradeBid.Part10
import LanternProofs.UpgradeBid
import LanternProofs.ARM64.UpgradeBid.Part0

namespace Lantern.Proofs.ARM64.UpgradeBid

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.UpgradeBid hiding field
open Lantern.Proofs.UpgradeBid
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


abbrev allowed (a : Args) (w : Bool) (q : Reference.Address) :=
  if w then Writable a q else Readable a q ∨ Writable a q

structure Safe (e : Env) (a : Args) (l : List Event) : Prop where
  access : ∀ w q, q ∈ dataBytes e w l → allowed a w q
  low : ∀ x ∈ l, (e.state.sp-x.low).toNat ≤ 0
  names : ∀ c ∈ calls e l, c ∈ spec.callees

variable {l r : List Event}

theorem callsApp (e : Env) (x y : List Event) : calls e (x++y) = calls e x ++ calls e y :=
  List.filterMap_append

theorem Safe.join (h : Safe e a l) (k : Safe e a r) : Safe e a (l++r) := by
  constructor
  · intro w q hq
    rw [ForkDataRoot.bytesAppend,List.mem_append] at hq
    exact hq.elim (h.access w q) (k.access w q)
  · exact fun x hx => (List.mem_append.mp hx).elim (h.low x) (k.low x)
  · intro c hc
    rw [callsApp,List.mem_append] at hc
    exact hc.elim (h.names c) (k.names c)

def Permitted (e : Env) (a : Args) (x : DataAccess) :=
  ∀ q ∈ x.addresses, ¬stack e q → allowed a x.write q

theorem localSafe (_ha : admitted e m a)
    (whereSP : ∀ x ∈ l, x.low = e.state.sp)
    (rw : ∀ x ∈ l.flatMap Event.accesses, Permitted e a x)
    (names : ∀ c ∈ calls e l, c ∈ spec.callees) : Safe e a l := by
  refine ⟨?_,?_,names⟩
  · intro w q hq
    obtain ⟨raw,filt⟩ := List.mem_filter.mp hq
    have ns : ¬stack e q := by intro sk;simp [sk] at filt
    obtain ⟨x,hx,inside⟩ := List.mem_flatMap.mp raw
    obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
    rw [← beq_iff_eq.mp hw]
    exact rw x hx q inside ns
  · intro x hx
    rw [whereSP x hx,BitVec.sub_self];decide

theorem readPerm (fit : Fits p n) (read : ∀ q, Within p n q → Readable a q) :
    Permitted e a ⟨false,addr p,n⟩ := by
  intro q hq _
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  exact Or.inl (read _ (ForkDataRoot.byteIn fit (List.mem_range.mp hj)))



theorem writePerm (fit : Fits p 8) (dest : ∀ q, Within p 8 q → Writable a q) :
    Permitted e a ⟨true,addr p,8⟩ := by
  intro q hq _
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  exact dest _ (ForkDataRoot.byteIn fit (List.mem_range.mp hj))



def routeLog (e : Env) (a : Args) :=
  log0 e a ++ log1 e a ++ log2 e a ++ log3 e a ++ log4 e a ++ log5 e a ++ log6 e a ++ log7 e a ++ log8 e a ++ log9 e a ++ log10 e a

theorem safe0 (ha : admitted e m a) (he : Entry m a) : Safe e a (log0 e a) := by
  apply localSafe ha
  · simp [log0,ev,rd,wr]
  · intro d hd
    simp only [log0,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl
    · have span : Input a (a.pre + descriptor a.preset) 8 := by
        have := he.headerFits
        have := Lantern.Proofs.UpgradeBid.fixed he
        constructor <;> omega
      exact readPerm (span.fit he) span.read
    · exact writePerm (he.wordFits (d:=0*8) (by decide)) (output (j:=0) (by decide))
  · simp [log0,ev,rd,wr,calls]


theorem safe1 (ha : admitted e m a) (he : Entry m a) : Safe e a (log1 e a) := by
  apply localSafe ha
  · simp [log1,ev,rd,wr]
  · intro d hd
    simp only [log1,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · have span : Input a (header a + 8) 8 := by
        have := he.headerFits
        have := Lantern.Proofs.UpgradeBid.fixed he
        constructor <;> unfold header <;> omega
      exact readPerm (span.fit he) span.read
    · exact writePerm (he.wordFits (d:=1*8) (by decide)) (output (j:=1) (by decide))
    · have span : Input a (header a + 16) 8 := by
        have := he.headerFits
        have := Lantern.Proofs.UpgradeBid.fixed he
        constructor <;> unfold header <;> omega
      exact readPerm (span.fit he) span.read
    · exact writePerm (he.wordFits (d:=2*8) (by decide)) (output (j:=2) (by decide))
    · have span : Input a (header a + 24) 8 := by
        have := he.headerFits
        have := Lantern.Proofs.UpgradeBid.fixed he
        constructor <;> unfold header <;> omega
      exact readPerm (span.fit he) span.read
    · exact writePerm (he.wordFits (d:=3*8) (by decide)) (output (j:=3) (by decide))
    · have span : Input a (header a + 32) 8 := by
        have := he.headerFits
        have := Lantern.Proofs.UpgradeBid.fixed he
        constructor <;> unfold header <;> omega
      exact readPerm (span.fit he) span.read
    · exact writePerm (he.wordFits (d:=4*8) (by decide)) (output (j:=4) (by decide))
  · simp [log1,ev,rd,wr,calls]


theorem safe2 (ha : admitted e m a) (he : Entry m a) : Safe e a (log2 e a) := by
  apply localSafe ha
  · simp [log2,ev,rd,wr]
  · intro d hd
    simp only [log2,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · have span : Input a (a.pre + 88) 8 := by
        have := he.headerFits
        have := Lantern.Proofs.UpgradeBid.fixed he
        constructor <;> omega
      exact readPerm (span.fit he) span.read
    · exact writePerm (he.wordFits (d:=5*8) (by decide)) (output (j:=5) (by decide))
    · have span : Input a (a.pre + 96) 8 := by
        have := he.headerFits
        have := Lantern.Proofs.UpgradeBid.fixed he
        constructor <;> omega
      exact readPerm (span.fit he) span.read
    · exact writePerm (he.wordFits (d:=6*8) (by decide)) (output (j:=6) (by decide))
    · have span : Input a (a.pre + 104) 8 := by
        have := he.headerFits
        have := Lantern.Proofs.UpgradeBid.fixed he
        constructor <;> omega
      exact readPerm (span.fit he) span.read
    · exact writePerm (he.wordFits (d:=7*8) (by decide)) (output (j:=7) (by decide))
    · have span : Input a (a.pre + 112) 8 := by
        have := he.headerFits
        have := Lantern.Proofs.UpgradeBid.fixed he
        constructor <;> omega
      exact readPerm (span.fit he) span.read
    · exact writePerm (he.wordFits (d:=8*8) (by decide)) (output (j:=8) (by decide))
  · simp [log2,ev,rd,wr,calls]


theorem safe3 (ha : admitted e m a) (he : Entry m a) : Safe e a (log3 e a) := by
  apply localSafe ha
  · simp [log3,ev,rd,wr]
  · intro d hd
    simp only [log3,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · have span : Input a (header a + 496) 8 := by
        have := he.headerFits
        have := Lantern.Proofs.UpgradeBid.fixed he
        constructor <;> unfold header <;> omega
      exact readPerm (span.fit he) span.read
    · exact writePerm (he.wordFits (d:=9*8) (by decide)) (output (j:=9) (by decide))
    · have span : Input a (header a + 504) 8 := by
        have := he.headerFits
        have := Lantern.Proofs.UpgradeBid.fixed he
        constructor <;> unfold header <;> omega
      exact readPerm (span.fit he) span.read
    · exact writePerm (he.wordFits (d:=10*8) (by decide)) (output (j:=10) (by decide))
    · have span : Input a (header a + 512) 8 := by
        have := he.headerFits
        have := Lantern.Proofs.UpgradeBid.fixed he
        constructor <;> unfold header <;> omega
      exact readPerm (span.fit he) span.read
    · exact writePerm (he.wordFits (d:=11*8) (by decide)) (output (j:=11) (by decide))
    · have span : Input a (header a + 520) 8 := by
        have := he.headerFits
        have := Lantern.Proofs.UpgradeBid.fixed he
        constructor <;> unfold header <;> omega
      exact readPerm (span.fit he) span.read
    · exact writePerm (he.wordFits (d:=12*8) (by decide)) (output (j:=12) (by decide))
  · simp [log3,ev,rd,wr,calls]


theorem safe4 (ha : admitted e m a) (he : Entry m a) : Safe e a (log4 e a) := by
  apply localSafe ha
  · simp [log4,ev,rd,wr]
  · intro d hd
    simp only [log4,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · have span : Input a (header a + 380 + 0) 8 := by
        have := he.headerFits
        have := Lantern.Proofs.UpgradeBid.fixed he
        constructor <;> unfold header <;> omega
      exact readPerm (span.fit he) span.read
    · exact writePerm (he.wordFits (d:=13*8) (by decide)) (output (j:=13) (by decide))
    · have span : Input a (header a + 380 + 8) 8 := by
        have := he.headerFits
        have := Lantern.Proofs.UpgradeBid.fixed he
        constructor <;> unfold header <;> omega
      exact readPerm (span.fit he) span.read
    · exact writePerm (he.wordFits (d:=14*8) (by decide)) (output (j:=14) (by decide))
    · have span : Input a (header a + 380 + 16) 8 := by
        have := he.headerFits
        have := Lantern.Proofs.UpgradeBid.fixed he
        constructor <;> unfold header <;> omega
      exact readPerm (span.fit he) span.read
    · exact writePerm (he.wordFits (d:=15*8) (by decide)) (output (j:=15) (by decide))
    · have span : Input a (header a + 380 + 24) 8 := by
        have := he.headerFits
        have := Lantern.Proofs.UpgradeBid.fixed he
        constructor <;> unfold header <;> omega
      exact readPerm (span.fit he) span.read
    · exact writePerm (he.wordFits (d:=16*8) (by decide)) (output (j:=16) (by decide))
  · simp [log4,ev,rd,wr,calls]


theorem safe5 (ha : admitted e m a) (he : Entry m a) : Safe e a (log5 e a) := by
  apply localSafe ha
  · simp [log5,ev,rd,wr]
  · intro d hd
    simp only [log5,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl
    · exact writePerm (he.wordFits (d:=17*8) (by decide)) (output (j:=17) (by decide))
    · exact writePerm (he.wordFits (d:=18*8) (by decide)) (output (j:=18) (by decide))
    · exact writePerm (he.wordFits (d:=19*8) (by decide)) (output (j:=19) (by decide))
    · have span : Input a (header a + 424) 8 := by
        have := he.headerFits
        have := Lantern.Proofs.UpgradeBid.fixed he
        constructor <;> unfold header <;> omega
      exact readPerm (span.fit he) span.read
    · exact writePerm (he.wordFits (d:=20*8) (by decide)) (output (j:=20) (by decide))
    · exact writePerm (he.wordFits (d:=21*8) (by decide)) (output (j:=21) (by decide))
  · simp [log5,ev,rd,wr,calls]


theorem safe6 (ha : admitted e m a) (he : Entry m a) : Safe e a (log6 e a) := by
  apply localSafe ha
  · simp [log6,ev,rd,wr]
  · intro d hd
    simp only [log6,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl
    · have span : Input a (a.pre + 72) 8 := by
        have := he.headerFits
        have := Lantern.Proofs.UpgradeBid.fixed he
        constructor <;> omega
      exact readPerm (span.fit he) span.read
    · exact writePerm (he.wordFits (d:=22*8) (by decide)) (output (j:=22) (by decide))
    · exact writePerm (he.wordFits (d:=23*8) (by decide)) (output (j:=23) (by decide))
    · exact writePerm (he.wordFits (d:=24*8) (by decide)) (output (j:=24) (by decide))
    · exact writePerm (he.wordFits (d:=25*8) (by decide)) (output (j:=25) (by decide))
    · exact writePerm (he.wordFits (d:=26*8) (by decide)) (output (j:=26) (by decide))
  · simp [log6,ev,rd,wr,calls]


theorem safe7 (ha : admitted e m a) (he : Entry m a) : Safe e a (log7 e a) := by
  apply localSafe ha
  · simp [log7,ev,rd,wr]
  · intro d hd
    simp only [log7,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact writePerm (he.wordFits (d:=27*8) (by decide)) (output (j:=27) (by decide))
  · simp [log7,ev,rd,wr,calls]


theorem safe8 (ha : admitted e m a) (he : Entry m a) : Safe e a (log8 e a) := by
  apply localSafe ha
  · simp [log8,ev,rd,wr]
  · intro d hd
    simp only [log8,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact writePerm (he.wordFits (d:=28*8) (by decide)) (output (j:=28) (by decide))
  · simp [log8,ev,rd,wr,calls]


theorem safe9 (ha : admitted e m a) (he : Entry m a) : Safe e a (log9 e a) := by
  apply localSafe ha
  · simp [log9,ev,rd,wr]
  · intro d hd
    simp only [log9,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact writePerm (he.wordFits (d:=29*8) (by decide)) (output (j:=29) (by decide))
  · simp [log9,ev,rd,wr,calls]


theorem safe10 (ha : admitted e m a) (he : Entry m a) : Safe e a (log10 e a) := by
  apply localSafe ha
  · simp [log10,ev,rd,wr]
  · intro d hd
    simp only [log10,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact writePerm (he.wordFits (d:=30*8) (by decide)) (output (j:=30) (by decide))
  · simp [log10,ev,rd,wr,calls]


theorem safeRoute (ha : admitted e m a) (he : Entry m a) : Safe e a (routeLog e a) :=
  (((((((((((safe0 ha he).join (safe1 ha he)).join (safe2 ha he)).join (safe3 ha he)).join (safe4 ha he)).join (safe5 ha he)).join (safe6 ha he)).join (safe7 ha he)).join (safe8 ha he)).join (safe9 ha he)).join (safe10 ha he))

end Lantern.Proofs.ARM64.UpgradeBid
