import LanternProofs.RISCV64.MerkleRoot.Exit

noncomputable section
namespace Lantern.Proofs.RISCV64.MerkleRoot

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.MerkleRoot
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open lantern_sha256_at.Steps (shaOffset CodeLoaded)
open lantern_sha256_at (shaAddress)

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args}
private theorem depth {l : List Event} (x : Event) (hx : x ∈ l) (e : Env) :
    (e.cpu.reg 2-x.sp).toNat ≤ stackUse e l := by
  unfold stackUse
  generalize 0 = init
  induction l generalizing init with
  | nil => simp at hx
  | cons y ys ih =>
    rw [List.map_cons,List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | h
    · have hge : ∀ (xs : List Nat) (a0 : Nat), a0 ≤ xs.foldl max a0 := by
        intro xs
        induction xs with
        | nil => exact fun _ => le_rfl
        | cons _ _ ihy => intro a0; exact le_trans (le_max_left _ _) (ihy _)
      exact le_trans (le_max_right _ _) (hge _ _)
    · exact ih h _

abbrev allowed (a : Args) (w : Bool) (q : Reference.Address) :=
  if w then Writable a q else Readable a q ∨ Writable a q

structure Safe (e : Env) (a : Args) (l : List Event) : Prop where
  access : ∀ w q, q ∈ dataBytes e w l → allowed a w q
  low : ∀ x ∈ l, (e.cpu.reg 2-x.sp).toNat ≤ 752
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

theorem HashRun.safe {f : Final} (ha : admitted e m a) (h : HashRun e u s f l) : Safe e a l := by
  constructor
  · intro w q hq
    have filt := (List.mem_filter.mp hq).2
    have ns : ¬stack e q := by intro sk;simp [sk] at filt
    have ni : ¬image e q := by intro im;simp [im] at filt
    have nsub : ¬stack (sub e u s) q := fun z => ns (childStack ha h.call.sp z).1
    have nimg : ¬image (sub e u s) q := ni
    have z' : q ∈ dataBytes (sub e u s) w l :=
      List.mem_filter.mpr ⟨(List.mem_filter.mp hq).1,by simp [nsub,nimg]⟩
    have nw (hw : SrHash.spec.writable s.mem (pair (buf e)) q) :=
      ns (inLocal ha (pairWrite (b := s.mem) hw))
    exfalso
    cases w
    · rcases h.result.reads q z' with hr | hw | no
      · exact ns (localByte ha (i := 0) (n := 96) (by decide) (pairRead (b := s.mem) hr))
      · exact nw hw
      · exact no.elim
    · exact nw ((h.result.writes q z').resolve_right id)
  · intro x hx
    have top : e.cpu.reg 2 = addr (low e)+256#64 := by rw [← lowAddr ha,BitVec.add_assoc];exact (BitVec.add_zero _).symm
    have b := (depth x hx (sub e u s)).trans h.result.stack
    change (s.reg 2-x.sp).toNat ≤ 496 at b
    rw [h.call.sp] at b
    rw [top];bv_omega
  · intro c hc
    obtain ⟨x,hx,eq⟩ := List.mem_filterMap.mp hc
    change x.target.map e.calleeName = some c at eq
    cases ht : x.target with
    | none => rw [ht] at eq;contradiction
    | some y =>
      have name : (sub e u s).calleeName y ∈ SrHash.spec.callees :=
        h.result.calls _ (List.mem_filterMap.mpr ⟨x,hx,by rw [ht];rfl⟩)
      change (if y == shaAddress e then "crypto_sha256" else "") ∈ ["crypto_sha256"] at name
      rw [ht,Option.map_some,ha.1.names,Option.some.injEq] at eq
      by_cases hy : (y == shaAddress e) = true
      · simp only [hy,ite_true] at eq
        rw [← eq];decide
      · rw [ite_eq_right hy] at name
        contradiction

def Permitted (e : Env) (a : Args) (x : DataAccess) :=
  ∀ q ∈ x.addresses, ¬stack e q → allowed a x.write q

theorem localSafe (ha : admitted e m a)
    (whereSP : ∀ x ∈ l, x.sp = e.cpu.reg 2 ∨ x.sp = addr (low e))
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
    have top : e.cpu.reg 2 = addr (low e)+256#64 := by rw [← lowAddr ha,BitVec.add_assoc];exact (BitVec.add_zero _).symm
    rcases whereSP x hx with z|z
    · rw [z,BitVec.sub_self];decide
    · rw [z,top];bv_omega

theorem onStack (ha : admitted e m a) (w : Bool) (i : Nat) (hi : i+8 ≤ 256) :
    Permitted e a ⟨w,addr (low e + i),8⟩ := by
  intro q hq ns
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  exact (ns (localByte ha hi (ForkDataRoot.byteIn (localFit ha hi) (List.mem_range.mp hj)))).elim

theorem fromSource (ha : admitted e m a) (src : Source e a p) (i : Nat) (hi : i+8 ≤ 32) :
    Permitted e a ⟨false,addr (p + i),8⟩ := by
  intro q hq ns
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  have ci : j < 8 := List.mem_range.mp hj
  have fit := src.fit ha
  have sub := (src.safe ha _ (Reference.MerkleRoot.inside fit (i := i+j) (by omega))).2
  rw [← BitVec.ofNat_add,Nat.add_assoc] at ns ⊢
  exact Or.inl (sub.resolve_right ns)

theorem readPerm (fit : Fits p 8) (read : ∀ q, Within p 8 q → Readable a q) :
    Permitted e a ⟨false,addr p,8⟩ := by
  intro q hq _
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  exact Or.inl (read _ (ForkDataRoot.byteIn fit (List.mem_range.mp hj)))

theorem writePerm (he : Entry m a) (i : Nat) (hi : i+8 ≤ 32) : Permitted e a ⟨true,addr (a.out + i),8⟩ := by
  intro q hq _
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  have ci : j < 8 := List.mem_range.mp hj
  rw [← BitVec.ofNat_add,Nat.add_assoc]
  exact Reference.MerkleRoot.inside he.outFit (by omega)


theorem callName (ha : admitted e m a) : e.calleeName e.base = "lantern_sr_hash" := by
  have ne : e.base ≠ shaAddress e := by
    have small := (ha.1.placed.mp ha.2.placed).noWrap
    have lo := ha.1.space
    have small' : shaOffset e.textBytes < 2^64 := by
      unfold shaOffset lantern_sha256_at.Linked.shaDelta;omega
    unfold shaAddress
    intro eq
    have same : 0#64 = addr (shaOffset e.textBytes) := by bv_omega
    have := congrArg BitVec.toNat same
    rw [show (0#64).toNat = 0 by decide,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small'] at this
    omega
  rw [ha.1.names]
  simp [ne]

end Lantern.Proofs.RISCV64.MerkleRoot
