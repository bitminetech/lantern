import LanternProofs.X86_64.AddValidatorToRegistry.Execution
import LanternProofs.AddValidatorToRegistry.Finish
import LanternProofs.X86_64.AddValidatorToRegistry.Basic

namespace Lantern.Proofs.X86_64.AddValidatorToRegistry

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.AddValidatorToRegistry
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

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


theorem writePerm (fit : Fits p n) (dest : ∀ q, Within p n q → Writable a q) :
    Safe e a ⟨true,addr p,n⟩ := by
  intro q hq _
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  exact dest _ (within_of_add fit (List.mem_range.mp hj))


def All (e : Env) (a : Args) (ds : List DataAccess) := ∀ d ∈ ds, Safe e a d
theorem All.app {ds us : List DataAccess} (h : All e a ds) (g : All e a us) : All e a (ds++us) :=
  fun _ hx => (List.mem_append.mp hx).elim (h _) (g _)





theorem retSafe (ha : admitted e m a) : Safe e a ⟨false,e.cpu.regs.get .rsp,8⟩ := by
  intro q hq ns
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  exact (ns (returnByte ha j (List.mem_range.mp hj))).elim

theorem safeEnd (ha : admitted e m a) (he : Entry m a) (hs : sufficient a) :
    All e a (endAccess e m a) := by
  have he' := constructorEntry he hs m
  intro d hd
  rcases lantern_get_validator_from_deposit.allowed (enter e e.cpu a) m a.deposit he' d hd with
    rfl|⟨q,hq,rfl⟩|⟨p,hp,rfl⟩|⟨p,hp,rfl⟩
  · exact retSafe ha
  · intro x hx _
    simp [DataAccess.addresses] at hx
    subst x
    exact Or.inl (Or.inr hq)
  · exact readPerm (hp.fits he') (fun q hq => Or.inr (hp.rd q hq))
  · exact writePerm (hp.fits he') (fun q hq => constructorWritable he hs q (hp.wr q hq))

theorem okLimit (_ha : admitted e m a) (he : Entry m a) :
    All e a (pathLimitData e a) := by
  intro d hd
  simp only [pathLimitData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact readPerm (countLoc he).fit (countLoc he).rd

theorem okValidators (_ha : admitted e m a) (he : Entry m a) :
    All e a (pathValidatorsData e a) := by
  intro d hd
  simp only [pathValidatorsData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl
  · exact readPerm (balLoc he).fit (balLoc he).rd
  · exact readPerm (valLoc he).fit (valLoc he).rd

theorem okBalances (_ha : admitted e m a) (he : Entry m a) :
    All e a (pathBalancesData e a) := by
  intro d hd
  simp only [pathBalancesData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl
  · exact readPerm (prevLoc he).fit (prevLoc he).rd
  · exact readPerm (balLoc he).fit (balLoc he).rd

theorem okChoose (_ha : admitted e m a) (_he : Entry m a) :
    All e a (pathChooseData e a) := by
  intro d hd
  simp only [pathChooseData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem okPrevious (_ha : admitted e m a) (he : Entry m a) (hf : flags a) :
    All e a (pathPreviousData e a) := by
  intro d hd
  simp only [pathPreviousData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl
  · exact readPerm (currLoc he hf).fit (currLoc he hf).rd
  · exact readPerm (prevLoc he).fit (prevLoc he).rd

theorem okCurrent (_ha : admitted e m a) (he : Entry m a) (hf : flags a) :
    All e a (pathCurrentData e a) := by
  intro d hd
  simp only [pathCurrentData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl
  · exact readPerm (scoreLoc he hf).fit (scoreLoc he hf).rd
  · exact readPerm (currLoc he hf).fit (currLoc he hf).rd

theorem okScores (_ha : admitted e m a) (he : Entry m a) (hf : flags a) :
    All e a (pathScoresData e a) := by
  intro d hd
  simp only [pathScoresData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl
  · exact readPerm (stopLoc he hf).fit (stopLoc he hf).rd
  · exact readPerm (scoreLoc he hf).fit (scoreLoc he hf).rd

theorem okPrevWrite (_ha : admitted e m a) (he : Entry m a) (hs : sufficient a) (hf : flags a) :
    All e a (pathPrevWriteData e a) := by
  intro d hd
  simp only [pathPrevWriteData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl
  · exact readPerm (prevLoc he).fit (prevLoc he).rd
  · exact writePerm (previousLoc he hs hf).fit (previousLoc he hs hf).wr
  · exact writePerm (prevCountLoc he hf).fit (prevCountLoc he hf).wr

theorem okCurrWrite (_ha : admitted e m a) (he : Entry m a) (hs : sufficient a) (hf : flags a) :
    All e a (pathCurrWriteData e a) := by
  intro d hd
  simp only [pathCurrWriteData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl
  · exact readPerm (currLoc he hf).fit (currLoc he hf).rd
  · exact writePerm (currentLoc he hs hf).fit (currentLoc he hs hf).wr
  · exact writePerm (currCountLoc he hf).fit (currCountLoc he hf).wr

theorem okScoreWrite (_ha : admitted e m a) (he : Entry m a) (hs : sufficient a) (hf : flags a) :
    All e a (pathScoreWriteData e a) := by
  intro d hd
  simp only [pathScoreWriteData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl
  · exact readPerm (scoreLoc he hf).fit (scoreLoc he hf).rd
  · exact writePerm (inactivityLoc he hs hf).fit (inactivityLoc he hs hf).wr
  · exact writePerm (scoreCountLoc he hf).fit (scoreCountLoc he hf).wr

theorem okBalanceWrite (_ha : admitted e m a) (he : Entry m a) (hs : sufficient a) :
    All e a (pathBalanceWriteData e a) := by
  intro d hd
  simp only [pathBalanceWriteData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl
  · exact readPerm (balLoc he).fit (balLoc he).rd
  · exact readPerm he.amountFit (fun _ hq => Or.inr (.inr (.inr hq)))
  · exact writePerm (balanceLoc he hs).fit (balanceLoc he hs).wr
  · exact writePerm (balCountLoc he).fit (balCountLoc he).wr

theorem okRecord (_ha : admitted e m a) (he : Entry m a) :
    All e a (pathRecordData e a) := by
  intro d hd
  simp only [pathRecordData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl
  · exact readPerm (valLoc he).fit (valLoc he).rd
  · exact writePerm (countLoc he).fit (countLoc he).wr

end Lantern.Proofs.X86_64.AddValidatorToRegistry
