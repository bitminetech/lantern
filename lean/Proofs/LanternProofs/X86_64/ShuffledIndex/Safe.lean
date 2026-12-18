import LanternProofs.X86_64.ShuffledIndex.Admissible
import LanternProofs.X86_64.ShuffledIndex.ExitBad
import LanternProofs.X86_64.ShuffledIndex.Next
import LanternProofs.X86_64.ShuffledIndex.Pack

namespace Lantern.X86_64.ShuffledIndex

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ShuffledIndex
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
structure Good (e : Env) (a : Args) (xs : Events) : Prop where
  access : ∀ w q, q ∈ dataBytes e w xs → allowed a w q
  low : ∀ x ∈ xs, shallow e x.1
  names : ∀ c ∈ calls e xs, c ∈ spec.callees

variable {xs ys : Events} {l : Log}

theorem Good.join (h : Good e a xs) (k : Good e a ys) : Good e a (xs++ys) := by
  constructor
  · intro w q hq
    rw [dataBytes_append,List.mem_append] at hq
    exact hq.elim (h.access w q) (k.access w q)
  · exact fun x hx => (List.mem_append.mp hx).elim (h.low x) (k.low x)
  · intro c hc
    rw [calls_append,List.mem_append] at hc
    exact hc.elim (h.names c) (k.names c)

theorem localGood {ds : List DataAccess} (low : ∀ x ∈ xs, shallow e x.1)
    (acc : accessList xs = ds) (ok : ∀ x ∈ ds, Safe e a x) (names : ∀ c ∈ calls e xs, c ∈ spec.callees) :
    Good e a xs := by
  refine ⟨?_,low,names⟩
  intro w q hq
  obtain ⟨raw,filt⟩ := List.mem_filter.mp hq
  have ns : ¬stack e q := by intro sk;simp [sk] at filt
  obtain ⟨x,hx,inside⟩ := List.mem_flatMap.mp raw
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  rw [← beq_iff_eq.mp hw]
  exact ok x (acc ▸ hx) q inside ns

theorem Segment.good {ds : List DataAccess} (h : Segment e s t l ds) (ok : ∀ x ∈ ds, Safe e a x) :
    Good e a (obs s l) := by
  apply localGood h.sp h.accesses ok
  rw [h.silent];simp

private theorem depth {before : Events} (x : Cpu × Instr) (hx : x ∈ before) (e : Env) :
    (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ stackUse e before := by
  unfold stackUse
  generalize 0 = init
  induction before generalizing init with
  | nil => simp at hx
  | cons y ys ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | h
    · have hge : ∀ (xs : List (Cpu × Instr)) (a0 : Nat), a0 ≤
          xs.foldl (fun acc v => max acc (e.cpu.regs.get .rsp + 8 - v.1.regs.get .rsp).toNat) a0 := by
        intro xs
        induction xs with
        | nil => exact fun _ => le_rfl
        | cons _ _ ihy => intro a0;exact le_trans (le_max_left _ _) (ihy _)
      exact le_trans (le_max_right _ _) (hge _ _)
    · exact ih h _

theorem HashRun.good (ha : admitted e m a) (h : HashRun e a s t b n l) : Good e a (obs t l) := by
  constructor
  · intro w q hq
    have filt := (List.mem_filter.mp hq).2
    have ns : ¬stack e q := by intro sk;simp [sk] at filt
    have ni : ¬code e q := by intro im;simp [im] at filt
    have nsub : ¬stack (tailEnv e t) q := fun z => ns (inStack ha (childStack ha h.call.sp z).1)
    have nimg : ¬code (tailEnv e t) q := ni
    have z' : q ∈ dataBytes (tailEnv e t) w (obs t l) :=
      List.mem_filter.mpr ⟨(List.mem_filter.mp hq).1,by simp [nsub,nimg]⟩
    have nw (hw : Sha256Short.spec.writable t.mem.read (hashArgs (buf e)) q) :=
      ns (inStack ha (inDigest ha hw))
    exfalso
    cases w
    · rcases h.result.reads q z' with hr | hw | no
      · exact ns (inStack ha (inBuffer ha (hashRead h.size h.small hr)))
      · exact nw hw
      · exact no.elim
    · exact nw ((h.result.writes q z').resolve_right id)
  · intro x hx
    have z := (depth x hx (tailEnv e t)).trans h.result.stack
    change (t.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 656 at z
    rw [h.call.sp] at z
    unfold shallow;rw [lowAddr ha];bv_omega
  · intro c hc;exact List.mem_cons.mpr (.inr (h.result.calls c hc))

theorem sk (ha : admitted e m a) (w : Bool) (i : Nat) (hi : i+8 ≤ 184) :
    Safe e a ⟨w,addr (low e+i),8⟩ := by
  intro q hq ns
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  have z := within_of_add (lowFit ha hi) (List.mem_range.mp hj)
  have small := room ha
  apply False.elim
  apply ns
  rw [stackWithin ha]
  change Within _ 832 (addr (low e+i) + BitVec.ofNat 64 j)
  unfold Within low at *
  omega

theorem readPerm (fit : Fits p 8) (read : ∀ q, Within p 8 q → Readable a q) :
    Safe e a (rd p 8) := by
  intro q hq _
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  exact Or.inl (read _ (within_of_add fit (List.mem_range.mp hj)))

theorem Call.good (ha : admitted e m a) (h : Call e a s t n) : Good e a (obs s (front e n)) := by
  apply localGood h.shallow h.access
  · intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact sk ha true 0 (by decide)
  · rw [h.names];intro c hc;obtain rfl := List.mem_singleton.mp hc;exact .head _

theorem returnSafe (ha : admitted e m a) : Safe e a ⟨false,e.cpu.regs.get .rsp,8⟩ := by
  have top : e.cpu.regs.get .rsp = addr (low e+176) := by rw [lowAddr ha];exact (BitVec.ofNat_add _ _).symm
  rw [top];exact sk ha false 176 (by decide)

theorem retSafe (ha : admitted e m a) :
    ∀ z ∈ retAcc e, Safe e a z := by
  intro z hx
  simp only [prefixAcc,savedAcc,retAcc,restoreAcc,
    List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact sk ha false 128 (by decide)
  · exact sk ha false 136 (by decide)
  · exact sk ha false 144 (by decide)
  · exact sk ha false 152 (by decide)
  · exact sk ha false 160 (by decide)
  · exact sk ha false 168 (by decide)
  · exact returnSafe ha


theorem prefixSafe (ha : admitted e m a) (he : Entry m a) :
    ∀ z ∈ prefixAcc e a, Safe e a z := by
  intro z hx
  simp only [prefixAcc,savedAcc,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact sk ha true 168 (by decide)
  · exact sk ha true 160 (by decide)
  · exact sk ha true 152 (by decide)
  · exact sk ha true 144 (by decide)
  · exact sk ha true 136 (by decide)
  · exact sk ha true 128 (by decide)
  · exact readPerm he.indexFit (fun _ h => .inl h)
  · exact readPerm he.countFit (fun _ h => .inr (.inl h))

theorem seedSafe (ha : admitted e m a) (he : Entry m a) :
    ∀ z ∈ seedAcc e a, Safe e a z := by
  have seed (i) (hi : i+8 ≤ 32) : Safe e a (rd (a.seed+i) 8) := by
    have := he.seedFit
    exact readPerm (by unfold Fits at *;omega) (fun _ h => .inr (.inr (.inl (by unfold Within at *;omega))))
  intro z hx
  simp only [seedAcc,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact seed 0 (by decide)
  · exact sk ha true 40 (by decide)
  · exact seed 8 (by decide)
  · exact sk ha true 48 (by decide)
  · exact seed 16 (by decide)
  · exact sk ha true 56 (by decide)
  · exact seed 24 (by decide)
  · exact sk ha true 64 (by decide)

theorem movesSafe (ha : admitted e m a) :
    ∀ z ∈ movesAcc e, Safe e a z := by
  intro z hz
  simp only [movesAcc,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact sk ha true 72 (by decide)
  · exact sk ha true 112 (by decide)

theorem byteSafe (ha : admitted e m a) (p : Nat) :
    ∀ z ∈ byteAcc e p, Safe e a z := by
  intro z hz
  obtain rfl := List.mem_singleton.mp hz
  intro q hq ns
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  have := byteBound p
  rw [Nat.add_assoc (low e) 80] at ns
  exact (ns (inStack ha (localByte ha (i := 80+jbyte p) (n := 1) (by omega)
    (within_of_add (lowFit ha (by omega)) (List.mem_range.mp hj))))).elim

end Lantern.X86_64.ShuffledIndex
