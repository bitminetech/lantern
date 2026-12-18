import LanternProofs.ShuffledPermutationHeaders
import LanternProofs.RISCV64.ShuffledPermutation.Swap

noncomputable section
namespace Lantern.Proofs.RISCV64.ShuffledPermutation

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ShuffledPermutation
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


open EthLib.Consensus.Shuffle

theorem beginSwap (h : Round e m a u s 312 n j) :
    ∃ v t, Round e m a v t 320 n j ∧ Segment e u s v t [quiet e 312,quiet e 316] ∧
      t.reg 5 = addr 0 ∧ t.reg 31 = addr (slot a 0) ∧ t.reg 23 = s.reg 23 ∧ t.mem = s.mem := by
  let s312 := s
  have h312 : Ready e a.preset 312 u s312 := h.toReady
  obtain ⟨u316,s316,h316,w312,z312⟩ := writeReg h312 (by decide) (by decide) (addi 5 0 0) (by cases a.preset <;> decide) (decode312 a.preset _ h312.board)
    (lantern_store_size.retireAddi _ _ h312.agree h312.board 5 0 0) rfl 5 (by decide) (s312.reg 0) (by change cpuPut (cpuAdvance s312 4) 5 (s312.reg 0 + 0#64) = _;rw [BitVec.add_zero]) (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h312.pc,h312.sp,rfl,rfl⟩)
  obtain ⟨u320,s320,h320,w316,z316⟩ := writeReg h316 (by decide) (by decide) (addi 31 21 0) (by cases a.preset <;> decide) (decode316 a.preset _ h316.board)
    (lantern_store_size.retireAddi _ _ h316.agree h316.board 31 21 0) rfl 31 (by decide) (s316.reg 21) (by change cpuPut (cpuAdvance s316 4) 31 (s316.reg 21 + 0#64) = _;rw [BitVec.add_zero]) (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h316.pc,h316.sp,rfl,rfl⟩)

  have mm := z316.mem.trans z312.mem
  have keep : Same s s320 := ((show Same s s from fun _ _ => rfl).put z312 (by decide)).put z316 (by decide)
  exact ⟨_,_,h.carry h320 mm (fun d hd _ _ => keep d hd),w312.join w316,
    (z316.other _ (by decide)).trans z312.value,z316.value.trans ((z312.other _ (by decide)).trans h.out),
    keep _ (by decide),mm⟩

theorem advance (h : Round e m a u s 400 n j) :
    ∃ v t, Round e m a v t 204 n (j+1) ∧ Segment e u s v t [quiet e 400,quiet e 404] ∧ t.mem = s.mem := by
  let s400 := s
  have h400 : Ready e a.preset 400 u s400 := h.toReady
  obtain ⟨u404,s404,h404,w400,z400⟩ := writeReg h400 (by decide) (by decide) (addi 22 22 1) (by cases a.preset <;> decide) (decode400 a.preset _ h400.board)
    (lantern_store_size.retireAddi _ _ h400.agree h400.board 22 22 1) rfl 22 (by decide) (s400.reg 22 + (1#64)) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h400.pc,h400.sp,rfl,rfl⟩)
  have rt : Retired u404 s404 (jump (-200)) := ProduceInSlashing.retireJump _ _ h404.agree h404.board _
    (by decide) (by rw [h404.pc,pcNat h404.code (by decide)];have := h404.code.aligned;omega)
  let t := {s404 with pc := start e + addr 204}
  have cpu : effect s404 (jump (-200)) = t := by
    change {s404 with pc := s404.pc + (-200#64)} = _
    rw [h404.pc,BitVec.add_assoc];rfl
  obtain ⟨v,live,w404⟩ := execute h404 (by decide) (by decide) _ (by cases a.preset <;> decide) (decode404 a.preset _ h404.board)
    rt rfl cpu h404.code (quiet e 404) (Event.mk.injEq .. |>.mpr ⟨h404.pc,h404.sp,rfl,rfl⟩)

  have hr : Ready e a.preset 204 v t := ⟨live,rfl,h404.sp⟩

  have mm : t.mem = s.mem := z400.mem
  have reg (d) (ne : d ≠ 22) : t.reg d = s.reg d := z400.other d ne
  refine ⟨_,_,⟨hr,⟨⟨⟨mm.symm ▸ h.saved,mm.symm ▸ h.frame,
    fun d hd => (reg d (by rcases hd with rfl|rfl|rfl|rfl <;> decide)).trans (h.held d hd),mm.symm ▸ h.heads⟩,
    (reg _ (by decide)).trans h.count,(reg _ (by decide)).trans h.seed,
    (reg _ (by decide)).trans h.work,(reg _ (by decide)).trans h.out,(reg _ (by decide)).trans h.bc⟩,?_,
    (reg _ (by decide)).trans h.data,mm.symm ▸ h.copied⟩⟩,w400.join w404,mm⟩
  change s404.reg 22 = _
  rw [z400.value,h.number];exact (BitVec.ofNat_add _ 1).symm

def pass (e : Env) (a : Args) (seed : Seed) (n j : Nat) (l r : List Event) :=
  [quiet e 204,quiet e 208] ++ pivotEvents e l ++ r ++ [quiet e 256,quiet e 312,quiet e 316] ++
    swapLog e a seed n j n ++ [quiet e 400,quiet e 404]

inductive History (e : Env) (a : Args) (seed : Seed) (n : Nat) : Nat → List Event → Prop where
  | start : History e a seed n 0 []
  | step {u w f l r xs j} : History e a seed n j xs → HashRun e a 33 (low e+40) u w f l →
      BucketLog e a (buckets n) r → History e a seed n (j+1) (xs ++ pass e a seed n j l r)

theorem iter (l : Layout m a n) (ha : admitted e m a) (pos : 0 < n) (h : Round e m a u s 204 n j)
    (hj : j < rounds a.preset) (arr : Table a s.mem (seedAt m a.seed) n j 0) :
    ∃ y z f log r v t, HashRun e a 33 (low e+40) y z f log ∧ BucketLog e a (buckets n) r ∧
      Round e m a v t 204 n (j+1) ∧ Segment e u s v t (pass e a (seedAt m a.seed) n j log r) ∧
      Table a t.mem (seedAt m a.seed) n (j+1) 0 := by
  have small := Nat.lt_trans hj (roundBound _)
  obtain ⟨_,_,h1,m1,p1⟩ := testRounds h (Nat.le_of_lt hj)
  rw [ite_eq_right (by omega : ¬rounds a.preset ≤ j)] at h1
  obtain ⟨_,_,_,_,_,_,run,h2,p2,pv,c2,d2⟩ := startRound l ha h1 small pos (by rw [m1];exact arr)
  obtain ⟨_,_,_,history,h3,p3,v3,c3,d3,g3⟩ := bucketsLoop l ha h2 small (Nat.le_refl _) c2 d2
  obtain ⟨_,_,h4,p4,m4,_,v4⟩ := bucketCheck h3 l.limit (Nat.le_refl _) c3
  rw [ite_eq_right (Nat.lt_irrefl _)] at h4
  obtain ⟨_,_,h5,p5,x5,r5,v5,m5⟩ := beginSwap h4
  obtain ⟨_,_,h6,p6,_,_,_,d6,_⟩ := swapLoop l ha h5 pos (Nat.le_refl _) x5 r5 (v5.trans (v4.trans (v3.trans pv)))
    (by rw [m5,m4];exact d3) (by rw [m5,m4];exact g3)
  rw [ite_eq_right (Nat.lt_irrefl _)] at h6
  obtain ⟨_,_,ht,p7,m7⟩ := advance h6
  exact ⟨_,_,_,_,_,_,_,run,history,ht,((((p1.join p2).join p3).join (p4.join p5)).join p6).join p7,
    by rw [m7];exact d6.done⟩

theorem repeatRounds (l : Layout m a n) (ha : admitted e m a) (pos : 0 < n)
    (h : Round e m a u s 204 n 0) (arr : Table a s.mem (seedAt m a.seed) n 0 0)
    (le : j ≤ rounds a.preset) :
    ∃ v t log, Round e m a v t 204 n j ∧ Segment e u s v t log ∧ History e a (seedAt m a.seed) n j log ∧
      Table a t.mem (seedAt m a.seed) n j 0 := by
  induction j with
  | zero => exact ⟨_,_,[],h,⟨fun _ _ _ w => w,SystemRegistersAgree.refl _⟩,.start,arr⟩
  | succ j ih =>
    obtain ⟨_,_,_,h',p,hist,arr'⟩ := ih (by omega)
    obtain ⟨_,_,_,_,_,_,_,run,buckets,ht,q,data⟩ := iter l ha pos h' (by omega) arr'
    exact ⟨_,_,_,ht,p.join q,.step hist run buckets,data⟩

end Lantern.Proofs.RISCV64.ShuffledPermutation
