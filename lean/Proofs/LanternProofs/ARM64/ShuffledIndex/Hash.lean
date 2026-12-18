import LanternProofs.ARM64.ShuffledIndex.Call
import LanternProofs.ARM64.ShuffledIndex.Init

namespace Lantern.ARM64.ShuffledIndex

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ShuffledIndex
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000

open Lantern.Proofs.ARM64.lantern_sha256_short
  (linkedWords linkedArr linkedWords_length shaAddress shaOffset mkEvent fixEnv)
variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

open Lantern.ARM64.ForkDataRoot (Stable platform field store)
open Lantern.Reference.ForkDataRoot (Wrote)


variable {u : State} {l : List Event}
abbrev Walk (e : Env) (s t : State) := DWalk e.prog e.mkEvent 0 s t
abbrev Guarantee (e : Env) (s t : State) (l : List Event) :=
  Sha256Short.spec.Guarantees .arm64 Lantern.Proofs.ARM64.lantern_sha256_short.stepBound
    (stack (sub e s)) s.mem.read8 (hashArgs (buf e)) (project (sub e s) t l)

structure HashRun (e : Env) (i n : Nat) (s t : State) (l : List Event) : Prop where
  call : Call e i s
  len : u64At s.mem.read8 (buf e+72) = n
  small : n ≤ 40
  entry : Sha256Short.entry s.mem.read8 (hashArgs (buf e))
  path : Walk e s t l
  result : Guarantee e s t l

theorem hash (ha : admitted e m a) (h : Call e i s)
    (saved : ∀ j, j = 18 ∨ 25 ≤ j → j ≤ 28 → get s j = get e.state j)
    (len : u64At s.mem.read8 (buf e+72) = n) (small : n ≤ 40) :
    ∃ t l, HashRun e i n s t l ∧ Ready e (i+1) t ∧
      (∀ j, 19 ≤ j → j ≤ 28 → get t j = get s j) ∧
      (∀ q, ¬stack e q ∨ Within (low e) 136 q → t.mem.read8 q = s.mem.read8 q) := by
  have entry := hashEntry (localFit ha (by decide : 96+80 ≤ 176)) (by
    have := lowAligned ha;omega) len small
  obtain ⟨l,t,w,g,⟨pc,sp,held,x18⟩,alive,fp⟩ := Lantern.Proofs.ARM64.lantern_sha256_short.runPreserved
    (sub e s) s.mem.read8 (hashArgs (buf e)) entry (h.admissible ha len small)
  change Walk e s t l at w
  change Guarantee e s t l at g
  have same (q : Reference.Address) (hq : ¬stack e q ∨ Within (low e) 136 q) :
      t.mem.read8 q = s.mem.read8 q := by
    apply g.unchanged q _ (fun no => no.elim)
    · intro hs
      obtain ⟨hs,hno⟩ := childStack ha h.sp hs
      exact hq.elim (fun ns => ns hs) (fun hh => hno (by unfold Within at *;omega))
    · intro hw
      obtain ⟨inside,notSaved⟩ := callWrite (b := s.mem.read8) hw
      exact hq.elim (fun ns => ns (localStack ha inside)) notSaved
  have runPerm : DWalk e.prog e.mkEvent 0 s t l := w
  rw [ha.1.prog] at runPerm
  obtain ⟨perm,lazy⟩ := Lantern.Proofs.ARM64.lantern_merkle_add.dwalk_noSyscalls_perm_lazy runPerm
  have stable : Stable e t.mem := by
    refine ⟨?_,fun q => (perm q).trans (h.stable.perm q),fun q hq => lazy q (h.stable.lazy q hq)⟩
    intro q im
    exact (same q (.inl (fun hs => (ha.2.stackApart q hs).1 im))).trans (h.stable.unchanged q im)
  have fp' : platform t = platform s := fp
  refine ⟨t,l,⟨h,len,small,entry,w,g⟩,⟨pc.trans h.link,alive,sp.trans h.sp,fp'.trans h.fp,?_,stable⟩,
    fun j lo hi => held j lo (by omega),same⟩
  intro j lo hi
  rcases lo with rfl | lo
  · exact x18.trans (saved _ (.inl rfl) (by decide))
  · exact (held j (by omega) (by omega)).trans (saved _ (.inr lo) hi)

end Lantern.ARM64.ShuffledIndex
