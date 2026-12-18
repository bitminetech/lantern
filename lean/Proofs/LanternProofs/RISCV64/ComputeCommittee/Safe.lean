import LanternProofs.ComputeCommitteeBounds
import LanternProofs.RISCV64.ComputeCommittee.Store

noncomputable section
namespace Lantern.Proofs.RISCV64.ComputeCommittee

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ComputeCommittee
open Lantern.Reference.ShuffledIndex (rounds roundBound prefixIndex prefixBound seedAt Seed inside rootExt)
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.RISCV64.lantern_sha256_short (shaOffset CodeLoaded shaAddress)

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}

abbrev allowed (a : Args) (w : Bool) (q : Reference.Address) :=
  if w then Writable a q else Readable a q ∨ Writable a q

structure Safe (e : Env) (a : Args) (l : List Event) : Prop where
  access : ∀ w q, q ∈ dataBytes e w l → allowed a w q
  low : ∀ x ∈ l, (e.cpu.reg 2-x.sp).toNat ≤ 928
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
    have top : e.cpu.reg 2 = addr (low e)+128#64 := by rw [← lowAddr ha,BitVec.add_assoc];exact (BitVec.add_zero _).symm
    rcases whereSP x hx with z|z
    · rw [z,BitVec.sub_self];decide
    · rw [z,top];bv_omega

theorem onStack (ha : admitted e m a) (w : Bool) (i : Nat) (hi : i+8 ≤ 128) :
    Permitted e a ⟨w,addr (low e + i),8⟩ := by
  intro q hq ns
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  exact (ns (localByte ha hi (ForkDataRoot.byteIn (localFit ha hi) (List.mem_range.mp hj)))).elim

theorem readPerm (fit : Fits p 8) (read : ∀ q, Within p 8 q → Readable a q) :
    Permitted e a ⟨false,addr p,8⟩ := by
  intro q hq _
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  exact Or.inl (read _ (ForkDataRoot.byteIn fit (List.mem_range.mp hj)))



theorem writePerm (fit : Fits p 8) (dest : ∀ q, Within p 8 q → Writable a q) :
    Permitted e a ⟨true,addr p,8⟩ := by
  intro q hq _
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  exact dest _ (ForkDataRoot.byteIn fit (List.mem_range.mp hj))

theorem ChildTrace.safe (ha : admitted e m a) (h : ChildTrace e a m j v t l) : Safe e a l := by
  have g := (ShuffledIndex.traceBounds h.entry h.adm h.hist).1
  constructor
  · intro w q hq
    have filt := (List.mem_filter.mp hq).2
    have ns : ¬stack e q := by intro sk;simp [sk] at filt
    have ni : ¬image e q := by intro im;simp [im] at filt
    have nsub : ¬stack (sub a.preset e v t) q := fun z => ns (childStack ha h.call.sp z).1
    have nimg : ¬image (sub a.preset e v t) q := ni
    have z' : q ∈ dataBytes (sub a.preset e v t) w l :=
      List.mem_filter.mpr ⟨(List.mem_filter.mp hq).1,by simp [nsub,nimg]⟩
    have nw (hw : ShuffledIndex.Writable (child e a) q) := ns (inLocal ha (callWrite hw).1)
    have ok := g.access w q z'
    cases w
    · rcases ok with r|w
      · rcases callRead r with st|rd
        · exact (ns (inLocal ha st)).elim
        · exact Or.inl rd
      · exact (nw w).elim
    · exact (nw ok).elim
  · intro x hx
    have b := g.low x hx
    change (t.reg 2-x.sp).toNat ≤ 800 at b
    rw [h.call.sp] at b
    rw [← lowAddr ha] at b
    bv_omega

  · intro c hc
    obtain ⟨x,hx,eq⟩ := List.mem_filterMap.mp hc
    change x.target.map e.calleeName = some c at eq
    cases ht : x.target with
    | none => rw [ht] at eq;contradiction
    | some y =>
      have name : (sub a.preset e v t).calleeName y ∈ ShuffledIndex.spec.callees :=
        g.names _ (List.mem_filterMap.mpr ⟨x,hx,by rw [ht];rfl⟩)
      change (if y == shaAddress e then "crypto_sha256" else if y == e.base then "lantern_sha256_short" else "") ∈
        ["lantern_sha256_short","crypto_sha256"] at name
      rw [ht,Option.map_some,ha.1.names,Option.some.injEq] at eq
      rw [← eq]
      dsimp only
      split
      · decide
      · split
        · decide
        · split
          · decide
          · rename_i hz
            simp_all only [ite_false]
            contradiction

end Lantern.Proofs.RISCV64.ComputeCommittee
