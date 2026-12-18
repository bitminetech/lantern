import LanternProofs.ComputeCommitteeBounds
import LanternProofs.X86_64.ComputeCommittee.Store

namespace Lantern.X86_64.ComputeCommittee

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ComputeCommittee
open Lantern.Reference.ShuffledIndex (rounds roundBound prefixIndex prefixBound seedAt Seed inside rootExt)
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.X86_64.lantern_sha256_at (shaOffset shaAddress)
open Lantern.Proofs.X86_64.lantern_sha256_short (linkedBytes)
open Lantern.Proofs.X86_64.CryptoCall (fetchWithSha)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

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

theorem sk (ha : admitted e m a) (w : Bool) (i : Nat) (hi : i+8 ≤ 136) :
    Safe e a ⟨w,addr (low e+i),8⟩ := by
  intro q hq ns
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  have z := within_of_add (lowFit ha hi) (List.mem_range.mp hj)
  have small := room ha
  apply False.elim
  apply ns
  rw [stackWithin ha]
  change Within _ 960 (addr (low e+i) + BitVec.ofNat 64 j)
  unfold Within low at *
  omega

theorem readPerm (fit : Fits p 8) (read : ∀ q, Within p 8 q → Readable a q) :
    Safe e a (rd p 8) := by
  intro q hq _
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  exact Or.inl (read _ (within_of_add fit (List.mem_range.mp hj)))

theorem Call.good (ha : admitted e m a) (h : Call e a s t) : SafeLog e a (obs s (front e)) := by
  apply localSafeLog h.shallow h.access
  · intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact sk ha true 0 (by decide)
  · rw [h.names];intro c hc;obtain rfl := List.mem_singleton.mp hc;exact .head _

theorem returnSafe (ha : admitted e m a) : Safe e a ⟨false,e.cpu.regs.get .rsp,8⟩ := by
  have top : e.cpu.regs.get .rsp = addr (low e+128) := by rw [lowAddr ha];exact (BitVec.ofNat_add _ _).symm
  rw [top];exact sk ha false 128 (by decide)


theorem writePerm (fit : Fits p 8) (dest : ∀ q, Within p 8 q → Writable a q) :
    Safe e a ⟨true,addr p,8⟩ := by
  intro q hq _
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  exact dest _ (within_of_add fit (List.mem_range.mp hj))

variable {j : Nat} {f : Cpu}
theorem ChildTrace.safe (ha : admitted e m a) (h : ChildTrace e a m j s t f l) :
    SafeLog e a (obs t l) := by
  have g := h.path.good
  constructor
  · intro w q hq
    have filt := (List.mem_filter.mp hq).2
    have ns : ¬stack e q := by intro sk;simp [sk] at filt
    have ni : ¬code e q := by intro im;simp [im] at filt
    have nsub : ¬stack (tailEnv a.preset e t) q := fun z => ns (inStack ha (childStack ha h.call.sp z).1)
    have nimg : ¬code (tailEnv a.preset e t) q := ni
    have z' : q ∈ dataBytes (tailEnv a.preset e t) w (obs t l) :=
      List.mem_filter.mpr ⟨(List.mem_filter.mp hq).1,by simp [nsub,nimg]⟩
    have nw (hw : ShuffledIndex.Writable (child e a) q) := ns (inStack ha (inBuffer ha (callWrite hw).1))
    have ok := g.access w q z'
    cases w
    · rcases ok with r|w
      · rcases callRead r with st|rd
        · exact (ns (inStack ha (inBuffer ha st))).elim
        · exact Or.inl rd
      · exact (nw w).elim
    · exact (nw ok).elim
  · intro x hx
    have b := g.low x hx

    change (t.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 832 at b
    rw [h.call.sp] at b
    unfold shallow;rw [lowAddr ha];bv_omega
  · intro c hc;exact List.mem_cons.mpr (.inr (g.names c hc))

end Lantern.X86_64.ComputeCommittee
