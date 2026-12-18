import LanternProofs.X86_64.UpgradeBid.Part1
import LanternProofs.X86_64.UpgradeBid.Part2
import LanternProofs.X86_64.UpgradeBid.Part3
import LanternProofs.X86_64.UpgradeBid.Part4
import LanternProofs.X86_64.UpgradeBid.Part5
import LanternProofs.X86_64.UpgradeBid.Part6
import LanternProofs.X86_64.UpgradeBid.Part7
import LanternProofs.X86_64.UpgradeBid.Part8
import LanternProofs.X86_64.UpgradeBid.Part9
import LanternProofs.X86_64.UpgradeBid.Part10
import LanternProofs.UpgradeBid
import LanternProofs.X86_64.UpgradeBid.Part0

namespace Lantern.Proofs.X86_64.UpgradeBid

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.UpgradeBid
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.UpgradeBid
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


abbrev allowed (a : Args) (w : Bool) (q : Val) :=
  if w then Writable a q else Readable a q ∨ Writable a q
def Safe (e : Env) (a : Args) (x : DataAccess) :=
  ∀ q ∈ x.addresses, ¬stack e q → allowed a x.write q


abbrev Events := List (Cpu × Instr)
structure SafeLog (e : Env) (a : Args) (xs : Events) : Prop where
  access : ∀ w q, q ∈ dataBytes e w xs → allowed a w q
  low : ∀ x ∈ xs, shallow e x.1
  names : ∀ c ∈ calls e xs, c ∈ spec.callees

variable {xs ys : Events} {l : Log}

theorem SafeLog.join (h : SafeLog e a xs) (k : SafeLog e a ys) : SafeLog e a (xs++ys) := by
  constructor
  · intro w q hq
    rw [dataBytes_append,List.mem_append] at hq
    exact hq.elim (h.access w q) (k.access w q)
  · exact fun x hx => (List.mem_append.mp hx).elim (h.low x) (k.low x)
  · intro c hc
    rw [calls_append,List.mem_append] at hc
    exact hc.elim (h.names c) (k.names c)

theorem localSafeLog {ds : List DataAccess} (low : ∀ x ∈ xs, shallow e x.1)
    (acc : accessList xs = ds) (ok : ∀ x ∈ ds, Safe e a x) (names : ∀ c ∈ calls e xs, c ∈ spec.callees) :
    SafeLog e a xs := by
  refine ⟨?_,low,names⟩
  intro w q hq
  obtain ⟨raw,filt⟩ := List.mem_filter.mp hq
  have ns : ¬stack e q := by intro sk;simp [sk] at filt
  obtain ⟨x,hx,inside⟩ := List.mem_flatMap.mp raw
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  rw [← beq_iff_eq.mp hw]
  exact ok x (acc ▸ hx) q inside ns

theorem Segment.good {ds : List DataAccess} (h : Segment e s t l ds) (ok : ∀ x ∈ ds, Safe e a x) :
    SafeLog e a (obs s l) := by
  apply localSafeLog h.sp h.accesses ok
  rw [h.silent];simp

theorem readPerm (fit : Fits p n) (read : ∀ q, Within p n q → Readable a q) :
    Safe e a (rd p n) := by
  intro q hq _
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  exact Or.inl (read _ (within_of_add fit (List.mem_range.mp hj)))


theorem writePerm (fit : Fits p 8) (dest : ∀ q, Within p 8 q → Writable a q) :
    Safe e a ⟨true,addr p,8⟩ := by
  intro q hq _
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  exact dest _ (within_of_add fit (List.mem_range.mp hj))


def All (e : Env) (a : Args) (ds : List DataAccess) := ∀ d ∈ ds, Safe e a d
theorem All.app {ds us : List DataAccess} (h : All e a ds) (g : All e a us) : All e a (ds++us) :=
  fun _ hx => (List.mem_append.mp hx).elim (h _) (g _)


def routeLog (e : Env) (a : Args) :=
  log0 e a ++ log1 e a ++ log2 e a ++ log3 e a ++ log4 e a ++ log5 e a ++ log6 e a ++ log7 e a ++ log8 e a ++ log9 e a ++ log10 e a
def routeData (e : Env) (a : Args) :=
  data0 e a ++ data1 e a ++ data2 e a ++ data3 e a ++ data4 e a ++ data5 e a ++ data6 e a ++ data7 e a ++ data8 e a ++ data9 e a ++ data10 e a

theorem safe0 (_ha : admitted e m a) (he : Entry m a) : All e a (data0 e a) := by
  intro d hd
  simp only [data0,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl
  · have span : Input a (a.pre + descriptor a.preset) 8 := by
      have := he.headerFits
      have := Lantern.Proofs.UpgradeBid.fixed he
      constructor <;> omega
    exact readPerm (span.fit he) span.read
  · exact writePerm (he.wordFits (d:=0*8) (by decide)) (output (j:=0) (by decide))

theorem safe1 (_ha : admitted e m a) (he : Entry m a) : All e a (data1 e a) := by
  intro d hd
  simp only [data1,List.mem_cons,List.not_mem_nil,or_false] at hd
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

theorem safe2 (_ha : admitted e m a) (he : Entry m a) : All e a (data2 e a) := by
  intro d hd
  simp only [data2,List.mem_cons,List.not_mem_nil,or_false] at hd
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

theorem safe3 (_ha : admitted e m a) (he : Entry m a) : All e a (data3 e a) := by
  intro d hd
  simp only [data3,List.mem_cons,List.not_mem_nil,or_false] at hd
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

theorem safe4 (_ha : admitted e m a) (he : Entry m a) : All e a (data4 e a) := by
  intro d hd
  simp only [data4,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have span : Input a (header a + 380) 8 := by
      have := he.headerFits
      have := Lantern.Proofs.UpgradeBid.fixed he
      constructor <;> unfold header <;> omega
    exact readPerm (span.fit he) span.read
  · exact writePerm (he.wordFits (d:=13*8) (by decide)) (output (j:=13) (by decide))
  · have span : Input a (header a + 388) 8 := by
      have := he.headerFits
      have := Lantern.Proofs.UpgradeBid.fixed he
      constructor <;> unfold header <;> omega
    exact readPerm (span.fit he) span.read
  · exact writePerm (he.wordFits (d:=14*8) (by decide)) (output (j:=14) (by decide))
  · have span : Input a (header a + 396) 8 := by
      have := he.headerFits
      have := Lantern.Proofs.UpgradeBid.fixed he
      constructor <;> unfold header <;> omega
    exact readPerm (span.fit he) span.read
  · exact writePerm (he.wordFits (d:=15*8) (by decide)) (output (j:=15) (by decide))
  · have span : Input a (header a + 404) 8 := by
      have := he.headerFits
      have := Lantern.Proofs.UpgradeBid.fixed he
      constructor <;> unfold header <;> omega
    exact readPerm (span.fit he) span.read
  · exact writePerm (he.wordFits (d:=16*8) (by decide)) (output (j:=16) (by decide))

theorem safe5 (_ha : admitted e m a) (he : Entry m a) : All e a (data5 e a) := by
  intro d hd
  simp only [data5,List.mem_cons,List.not_mem_nil,or_false] at hd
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

theorem safe6 (_ha : admitted e m a) (he : Entry m a) : All e a (data6 e a) := by
  intro d hd
  simp only [data6,List.mem_cons,List.not_mem_nil,or_false] at hd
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

theorem safe7 (_ha : admitted e m a) (he : Entry m a) : All e a (data7 e a) := by
  intro d hd
  simp only [data7,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact writePerm (he.wordFits (d:=27*8) (by decide)) (output (j:=27) (by decide))

theorem safe8 (_ha : admitted e m a) (he : Entry m a) : All e a (data8 e a) := by
  intro d hd
  simp only [data8,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact writePerm (he.wordFits (d:=28*8) (by decide)) (output (j:=28) (by decide))

theorem safe9 (_ha : admitted e m a) (he : Entry m a) : All e a (data9 e a) := by
  intro d hd
  simp only [data9,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact writePerm (he.wordFits (d:=29*8) (by decide)) (output (j:=29) (by decide))

theorem safe10 (_ha : admitted e m a) (he : Entry m a) : All e a (data10 e a) := by
  intro d hd
  simp only [data10,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact writePerm (he.wordFits (d:=30*8) (by decide)) (output (j:=30) (by decide))

theorem safeRoute (ha : admitted e m a) (he : Entry m a) : All e a (routeData e a) :=
  (((((((((((safe0 ha he).app (safe1 ha he)).app (safe2 ha he)).app (safe3 ha he)).app (safe4 ha he)).app (safe5 ha he)).app (safe6 ha he)).app (safe7 ha he)).app (safe8 ha he)).app (safe9 ha he)).app (safe10 ha he))

end Lantern.Proofs.X86_64.UpgradeBid
