import LanternProofs.RISCV64.ConsolidationUpdate.Output

noncomputable section
namespace Lantern.Proofs.RISCV64.ConsolidationUpdate

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ChurnUpdate
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ChurnUpdate

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Mode}
abbrev allowed (a : Args) (w : Bool) (q : Reference.Address) :=
  if w then writable .consolidation a q else readable a q ∨ writable .consolidation a q

structure Safe (e : Env) (a : Args) (l : List Event) : Prop where
  access : ∀ w q, q ∈ dataBytes e w l → allowed a w q
  low : ∀ x ∈ l, (e.cpu.reg 2-x.sp).toNat ≤ 288
  names : ∀ c ∈ calls e l, c ∈ (spec .consolidation).callees

variable {l r : List Event}

theorem callsApp (e : Env) (x y : List Event) : calls e (x++y) = calls e x ++ calls e y :=
  List.filterMap_append

theorem Safe.join (h : Safe e a l) (k : Safe e a r) : Safe e a (l++r) := by
  constructor
  · intro w q hq
    rw [Lantern.Proofs.RISCV64.ActivationChurn.dataAppend,List.mem_append] at hq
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
    (names : ∀ c ∈ calls e l, c ∈ (spec .consolidation).callees) : Safe e a l := by
  refine ⟨?_,?_,names⟩
  · intro w q hq
    obtain ⟨raw,filt⟩ := List.mem_filter.mp hq
    have ns : ¬stack e q := by intro sk;simp [sk] at filt
    obtain ⟨x,hx,inside⟩ := List.mem_flatMap.mp raw
    obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
    rw [← beq_iff_eq.mp hw]
    exact rw x hx q inside ns
  · intro x hx
    have top : e.cpu.reg 2 = addr (low e)+64#64 := by rw [← lowAddr ha,BitVec.add_assoc];exact (BitVec.add_zero _).symm
    rcases whereSP x hx with z|z
    · rw [z,BitVec.sub_self];decide
    · rw [z,top];bv_omega

theorem onStack (ha : admitted e m a) (w : Bool) (i : Nat) (hi : i+8 ≤ 64) :
    Permitted e a ⟨w,addr (low e + i),8⟩ := by
  intro q hq ns
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  exact (ns (localByte ha hi (ForkDataRoot.byteIn (localFit ha hi) (List.mem_range.mp hj)))).elim

theorem readPerm (fit : Fits p 8) (read : ∀ q, Within p 8 q → readable a q) :
    Permitted e a ⟨false,addr p,8⟩ := by
  intro q hq _
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  exact Or.inl (read _ (ForkDataRoot.byteIn fit (List.mem_range.mp hj)))



theorem writePerm (fit : Fits p 8) (dest : ∀ q, Within p 8 q → writable .consolidation a q) :
    Permitted e a ⟨true,addr p,8⟩ := by
  intro q hq _
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  exact dest _ (ForkDataRoot.byteIn fit (List.mem_range.mp hj))


variable {site : Site}
theorem childSafe (ha : admitted e m a) (he : Entry .consolidation m a) (h : Call e m a u s)
    (ran : Ran e m a site u s v t l) : Safe e a l := by
  constructor
  · intro w q hq
    have filt := (List.mem_filter.mp hq).2
    have ns : ¬stack e q := by intro sk;simp [sk] at filt
    have ni : ¬image e q := by intro im;simp [im] at filt
    have nsub : ¬stack (sub e a site u s) q := fun z => ns (childStack ha h z).1
    have nimg : ¬image (sub e a site u s) q := fun im => ni (inImage ha im)
    have z' : q ∈ dataBytes (sub e a site u s) w l :=
      List.mem_filter.mpr ⟨(List.mem_filter.mp hq).1,by simp [nsub,nimg]⟩
    cases w
    · rcases ran.readsOk _ z' with rd|tmp
      · exact .inl (childRead he (h.inputs ha he) rd)
      · exact (ns (tmpIn ha tmp)).elim
    · exact (ns (tmpIn ha (ran.writesOk _ z'))).elim
  · intro x hx
    have bd := Lantern.Proofs.RISCV64.BalanceChurn.mem_stackUse_le_of_foldl ran.shallow x hx
    have mem : (sub e a site u s).cpu = s := by unfold sub;split <;> rfl
    change ((sub e a site u s).cpu.reg 2 - x.sp).toNat ≤ 224 at bd
    rw [mem,h.sp,← lowAddr ha] at bd
    bv_omega
  · exact ran.callsOk
theorem quietSafe (ha : admitted e m a) (i : Nat) : Safe e a [quiet e i] := by
  apply localSafe ha
  · intro x hx
    obtain rfl := List.mem_singleton.mp hx
    change atSP e i = _ ∨ atSP e i = _
    unfold atSP;split <;> simp
  · change ∀ x ∈ ([] : List DataAccess), Permitted e a x
    simp
  · change ∀ c ∈ ([] : List String), c ∈ (spec .consolidation).callees
    simp

theorem nilSafe : Safe e a [] := by
  constructor <;> simp [dataBytes,calls]

end Lantern.Proofs.RISCV64.ConsolidationUpdate
