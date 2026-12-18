import LanternProofs.X86_64.MerkleRoot.Publish

namespace Lantern.X86_64.MerkleRoot

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.MerkleRoot
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.X86_64.lantern_sha256_at (shaOffset shaAddress callDisp linkedBytes)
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

theorem HashRun.good (ha : admitted e m a) (h : HashRun e a s t b l) : Good e a (obs t l) := by
  constructor
  · intro w q hq
    have filt := (List.mem_filter.mp hq).2
    have ns : ¬stack e q := by intro sk;simp [sk] at filt
    have ni : ¬code e q := by intro im;simp [im] at filt
    have nsub : ¬stack (tailEnv e t) q := fun z => ns (inStack ha (childStack ha h.call.sp z).1)
    have nimg : ¬code (tailEnv e t) q := ni
    have z' : q ∈ dataBytes (tailEnv e t) w (obs t l) :=
      List.mem_filter.mpr ⟨(List.mem_filter.mp hq).1,by simp [nsub,nimg]⟩
    have nw (hw : SrHash.spec.writable t.mem.read (pair (buf e)) q) :=
      ns (inStack ha (inBuffer ha (pairWrite (b := t.mem.read) hw)))
    exfalso
    cases w
    · rcases h.result.reads q z' with hr | hw | no
      · exact ns (inStack ha (localByte ha (i := 40) (n := 96) (by decide) (pairRead (b := t.mem.read) hr)))
      · exact nw hw
      · exact no.elim
    · exact nw ((h.result.writes q z').resolve_right id)
  · intro x hx
    have z := (depth x hx (tailEnv e t)).trans h.result.stack
    change (t.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 528 at z
    rw [h.call.sp] at z
    unfold shallow;rw [lowAddr ha];bv_omega
  · intro c hc;exact List.mem_cons.mpr (.inr (h.result.calls c hc))

theorem sk (ha : admitted e m a) (w : Bool) (i : Nat) (hi : i+8 ≤ 264) :
    Safe e a ⟨w,addr (low e+i),8⟩ := by
  intro q hq ns
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  have z := within_of_add (lowFit ha hi) (List.mem_range.mp hj)
  have small := room ha
  apply False.elim
  apply ns
  rw [stackWithin ha]
  change Within _ 784 (addr (low e+i) + BitVec.ofNat 64 j)
  unfold Within low at *
  omega

theorem fromSource (ha : admitted e m a) (src : Source e a p) (i : Nat) (hi : i+8 ≤ 32) :
    Safe e a (rd (p+i) 8) := by
  intro q hq ns
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  have fit : Fits (p+i) 8 := by have := src.fit ha;unfold Fits at *;omega
  have z := within_of_add fit (List.mem_range.mp hj)
  exact Or.inl ((src.safe ha (addr (p+i) + BitVec.ofNat 64 j) (by unfold Within at *;omega)).2.resolve_right ns)

theorem readPerm (fit : Fits p 8) (read : ∀ q, Within p 8 q → Readable a q) :
    Safe e a (rd p 8) := by
  intro q hq _
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  exact Or.inl (read _ (within_of_add fit (List.mem_range.mp hj)))

theorem writePerm (he : Entry m a) (i : Nat) (hi : i+8 ≤ 32) : Safe e a (wr (a.out+i) 8) := by
  intro q hq _
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  have fit : Fits (a.out+i) 8 := by have := he.outFit;unfold Fits at *;omega
  have z := within_of_add fit (List.mem_range.mp hj)
  change Within a.out 32 (addr (a.out+i) + BitVec.ofNat 64 j)
  unfold Within at *
  omega

end Lantern.X86_64.MerkleRoot
