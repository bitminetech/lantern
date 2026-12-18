import LanternProofs.ShuffledPermutationHeaders
import LanternProofs.RISCV64.ShuffledPermutation.Choose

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
open Lantern.Reference.ShuffledIndex (candidate candidateValue candidateBound position positionBound bitLocation indexValue)
variable {x : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

def writeLog (e : Env) (a : Args) (k : Nat) :=
  [rwEvent e 384 true (slot a k) 8,quiet e 388,quiet e 392,quiet e 396]

theorem commitValue (l : Layout m a n) (ha : admitted e m a) (h : Round e m a u s 384 n j)
    (hk : k < n) (ix : s.reg 5 = addr k) (ptr : s.reg 31 = addr (slot a k))
    (lt : x < n) (val : s.reg 6 = addr x) :
    ∃ v t, Round e m a v t (if k+1 < n then 320 else 400) n j ∧ Segment e u s v t (writeLog e a k) ∧
      t.reg 5 = addr (k+1) ∧ t.reg 31 = addr (slot a (k+1)) ∧ t.reg 23 = s.reg 23 ∧
      Wrote s.mem t.mem (slot a k) 8 x := by
  let s384 := s
  have h384 : Ready e a.preset 384 u s384 := h.toReady
  have small := l.limit
  obtain ⟨u388,s388,h388,w384,r384,wr,save,frame⟩ := storeOutput ha h384 (by decide)
    (by decide) (by decide) 6 31 0 (by cases a.preset <;> decide) (decode384 a.preset _ h384.board)
    (l.slotFit hk) (by have := l.entry.outAlign;unfold slot;omega)
    (by change s384.reg 31 + 0#64 = _;rw [ptr,BitVec.add_zero])
    (fun _ z => l.slotRange hk z) val (by omega) h.saved h.frame
  obtain ⟨u392,s392,h392,w388,z388⟩ := writeReg h388 (by decide) (by decide) (addi 31 31 8) (by cases a.preset <;> decide) (decode388 a.preset _ h388.board)
    (lantern_store_size.retireAddi _ _ h388.agree h388.board 31 31 8) rfl 31 (by decide) (s388.reg 31 + (8#64)) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h388.pc,h388.sp,rfl,rfl⟩)
  obtain ⟨u396,s396,h396,w392,z392⟩ := writeReg h392 (by decide) (by decide) (addi 5 5 1) (by cases a.preset <;> decide) (decode392 a.preset _ h392.board)
    (lantern_store_size.retireAddi _ _ h392.agree h392.board 5 5 1) rfl 5 (by decide) (s392.reg 5 + (1#64)) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h392.pc,h392.sp,rfl,rfl⟩)

  have next : s396.reg 5 = addr (k+1) := by
    rw [z392.value,z388.other _ (by decide),r384,ix];exact (BitVec.ofNat_add _ 1).symm
  have base : s396.reg 31 = addr (slot a (k+1)) := by
    rw [z392.other _ (by decide),z388.value,r384,ptr]
    rw [show slot a (k+1) = slot a k+8 by unfold slot;omega]
    exact (BitVec.ofNat_add _ 8).symm
  obtain ⟨v,t,ht,w396,mm,rr⟩ := jump396 h396 (k+1 < n) (by
    rw [next,z392.other _ (by decide),z388.other _ (by decide),r384,h.count,
      BitVec.toNat_ofNat,BitVec.toNat_ofNat];omega)
  have mem : t.mem = s388.mem := by rw [mm,z392.mem,z388.mem]
  have keep : Same s t := ((((show Same s s from fun _ _ => rfl).regs r384).put z388
    (by decide)).put z392 (by decide)).regs rr
  have seed : seedAt s388.mem (low e) = seedAt s.mem (low e) :=
    seedEq ha (fun q hq => wr.frame q fun z =>
      (ha.2.stackApart q (localByte ha (i := 0) (n := 32) (by decide) hq)).2.2 (.inr (l.slotRange hk z)))
  exact ⟨_,_,⟨ht,⟨⟨⟨mem.symm ▸ save,mem.symm ▸ frame,fun d hd => (keep d (.inl hd)).trans (h.held d hd),
    mem.symm ▸ h.heads.write l hk wr⟩,(keep _ (by decide)).trans h.count,(keep _ (by decide)).trans h.seed,
    (keep _ (by decide)).trans h.work,(keep _ (by decide)).trans h.out,(keep _ (by decide)).trans h.bc⟩,
    (keep _ (by decide)).trans h.number,(keep _ (by decide)).trans h.data,
    by rw [mem,seed,h.copied]⟩⟩,((w384.join w388).join w392).join w396,(rr _).trans next,
    (rr _).trans base,keep _ (by decide),by rw [mem];exact wr⟩

variable {seed : Seed}
def stepLog (e : Env) (a : Args) (seed : Seed) (n j k : Nat) :=
  chooseLog e a k (prefixIndex seed n k j) n (pivot seed j n) seed j ++ writeLog e a k

def swapLog (e : Env) (a : Args) (seed : Seed) (n j k : Nat) :=
  (List.range k).flatMap (stepLog e a seed n j)

theorem swapLoop (l : Layout m a n) (ha : admitted e m a) (h : Round e m a u s 320 n j)
    (pos : 0 < n) (le : k ≤ n) (ix : s.reg 5 = addr 0) (ptr : s.reg 31 = addr (slot a 0))
    (pv : s.reg 23 = addr (pivot seed j n)) (arr : Table a s.mem seed n j 0)
    (dg : Digests a s.mem seed j (buckets n)) :
    ∃ v t, Round e m a v t (if k < n then 320 else 400) n j ∧ Segment e u s v t (swapLog e a seed n j k) ∧
      t.reg 5 = addr k ∧ t.reg 31 = addr (slot a k) ∧ t.reg 23 = addr (pivot seed j n) ∧
      Table a t.mem seed n j k ∧ Digests a t.mem seed j (buckets n) := by
  induction k with
  | zero =>
    rw [ite_eq_left pos]
    exact ⟨u,s,h,⟨fun _ _ _ r => r,SystemRegistersAgree.refl _⟩,ix,ptr,pv,arr,dg⟩
  | succ k ih =>
    have hk : k < n := by omega
    obtain ⟨v,t,ht,path,idx,loc,reg,data,digs⟩ := ih (by omega)
    rw [ite_eq_left hk] at ht
    obtain ⟨w,r,hr,p1,x1,m1,r1⟩ := choose l ha ht hk loc reg (prefixBound seed hk j) (data.get hk) digs
    have bound : indexRound seed n j (prefixIndex seed n k j) < n := by
      rw [← ShuffledIndex.prefixNext];exact prefixBound seed hk _
    obtain ⟨_,_,fin,p2,i2,b2,v2,wr⟩ := commitValue l ha hr hk ((r1 _ (by decide)).trans idx)
      ((r1 _ (by decide)).trans loc) bound x1
    rw [m1] at wr
    rw [swapLog,List.range_succ,List.flatMap_append,List.flatMap_singleton]
    refine ⟨_,_,fin,path.join (p1.join p2),i2,b2,v2.trans ((r1 _ (by decide)).trans reg),
      data.step l wr,digs.keep l (Nat.le_refl _) ?_⟩
    intro q hw
    exact wr.frame q (fun ho => Lantern.Reference.ShuffledPermutation.disjoint l.entry hw (l.slotRange hk ho))

end Lantern.Proofs.RISCV64.ShuffledPermutation
