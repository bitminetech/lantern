import LanternProofs.ShuffledPermutationHeaders
import LanternProofs.RISCV64.ShuffledPermutation.Output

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


structure Prepared (e : Env) (m : Reference.Memory) (a : Args) (s : CPU) (n : Nat) : Prop
    extends Output e m a s n where
  count : s.reg 9 = addr n
  seed : s.reg 18 = addr a.seed
  work : s.reg 19 = addr a.work
  out : s.reg 21 = addr (a.out+24)
  bc : s.reg 24 = addr (buckets n)

theorem prepare {s132 : CPU} (h132 : Ready e a.preset 132 u s132) (h : Output e m a s132 n)
    (ct : s132.reg 9 = addr n) (src : s132.reg 18 = addr a.seed) (work : s132.reg 19 = addr a.work)
    (out : s132.reg 20 = addr a.out) (bc : s132.reg 24 = addr (buckets n)) :
    ∃ v t, Ready e a.preset 144 v t ∧ Segment e u s132 v t [quiet e 132,quiet e 136,quiet e 140] ∧
      Prepared e m a t n ∧ t.reg 5 = addr 0 ∧ t.reg 6 = addr (slot a 0) := by
  obtain ⟨u136,s136,h136,w132,z132⟩ := writeReg h132 (by decide) (by decide) (addi 21 20 24) (by cases a.preset <;> decide) (decode132 a.preset _ h132.board)
    (lantern_store_size.retireAddi _ _ h132.agree h132.board 21 20 24) rfl 21 (by decide) (s132.reg 20 + (24#64)) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h132.pc,h132.sp,rfl,rfl⟩)
  obtain ⟨u140,s140,h140,w136,z136⟩ := writeReg h136 (by decide) (by decide) (addi 5 0 0) (by cases a.preset <;> decide) (decode136 a.preset _ h136.board)
    (lantern_store_size.retireAddi _ _ h136.agree h136.board 5 0 0) rfl 5 (by decide) (s136.reg 0) (by change cpuPut (cpuAdvance s136 4) 5 (s136.reg 0 + 0#64) = _;rw [BitVec.add_zero]) (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h136.pc,h136.sp,rfl,rfl⟩)
  obtain ⟨u144,s144,h144,w140,z140⟩ := writeReg h140 (by decide) (by decide) (addi 6 21 0) (by cases a.preset <;> decide) (decode140 a.preset _ h140.board)
    (lantern_store_size.retireAddi _ _ h140.agree h140.board 6 21 0) rfl 6 (by decide) (s140.reg 21) (by change cpuPut (cpuAdvance s140 4) 6 (s140.reg 21 + 0#64) = _;rw [BitVec.add_zero]) (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h140.pc,h140.sp,rfl,rfl⟩)
  have mm : s144.mem = s132.mem := by rw [z140.mem,z136.mem,z132.mem]
  have base : s144.reg 21 = addr (a.out+24) := by
    rw [z140.other _ (by decide),z136.other _ (by decide),z132.value,out];exact (BitVec.ofNat_add _ 24).symm
  refine ⟨_,_,h144,((w132.join w136).join w140),⟨⟨mm.symm ▸ h.saved,mm.symm ▸ h.frame,
    h.held |>.put z132 (by decide) |>.put z136 (by decide) |>.put z140 (by decide),mm.symm ▸ h.heads⟩,?_,?_,?_,base,?_⟩,?_,?_⟩
  · rw [z140.other _ (by decide),z136.other _ (by decide),z132.other _ (by decide),ct]
  · rw [z140.other _ (by decide),z136.other _ (by decide),z132.other _ (by decide),src]
  · rw [z140.other _ (by decide),z136.other _ (by decide),z132.other _ (by decide),work]
  · rw [z140.other _ (by decide),z136.other _ (by decide),z132.other _ (by decide),bc]
  · rw [z140.other _ (by decide),z136.value];rfl
  · rw [z140.value,← z140.other 21 (by decide),base];rfl

def initEvents (e : Env) (a : Args) (k : Nat) := [rwEvent e 144 true (slot a k) 8,
  quiet e 148,quiet e 152,quiet e 156]

theorem initStep {s144 : CPU} (l : Layout m a n) (ha : admitted e m a)
    (h144 : Ready e a.preset 144 u s144) (h : Prepared e m a s144 n)
    (hk : k < n) (ix : s144.reg 5 = addr k) (ptr : s144.reg 6 = addr (slot a k))
    (init : Init a s144.mem k) :
    ∃ v t, Ready e a.preset (if k+1 < n then 144 else 160) v t ∧
      Segment e u s144 v t (initEvents e a k) ∧ Prepared e m a t n ∧
      t.reg 5 = addr (k+1) ∧ t.reg 6 = addr (slot a (k+1)) ∧ Init a t.mem (k+1) := by
  have small := l.limit
  obtain ⟨u148,s148,h148,w144,r144,wr,save,frame⟩ := storeOutput ha h144 (by decide)
    (by decide) (by decide) 5 6 0 (by cases a.preset <;> decide) (decode144 a.preset _ h144.board)
    (l.slotFit hk) (by have := l.entry.outAlign;unfold slot;omega)
    (by change s144.reg 6 + 0#64 = _;rw [ptr,BitVec.add_zero])
    (fun _ z => l.slotRange hk z) ix (by omega) h.saved h.frame
  obtain ⟨u152,s152,h152,w148,z148⟩ := writeReg h148 (by decide) (by decide) (addi 6 6 8) (by cases a.preset <;> decide) (decode148 a.preset _ h148.board)
    (lantern_store_size.retireAddi _ _ h148.agree h148.board 6 6 8) rfl 6 (by decide) (s148.reg 6 + (8#64)) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h148.pc,h148.sp,rfl,rfl⟩)
  obtain ⟨u156,s156,h156,w152,z152⟩ := writeReg h152 (by decide) (by decide) (addi 5 5 1) (by cases a.preset <;> decide) (decode152 a.preset _ h152.board)
    (lantern_store_size.retireAddi _ _ h152.agree h152.board 5 5 1) rfl 5 (by decide) (s152.reg 5 + (1#64)) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h152.pc,h152.sp,rfl,rfl⟩)

  have next : s156.reg 5 = addr (k+1) := by
    rw [z152.value,z148.other _ (by decide),r144,ix];exact (BitVec.ofNat_add _ 1).symm
  have base : s156.reg 6 = addr (slot a (k+1)) := by
    rw [z152.other _ (by decide),z148.value,r144,ptr]
    rw [show slot a (k+1) = slot a k+8 by unfold slot;omega]
    exact (BitVec.ofNat_add _ 8).symm
  obtain ⟨v,t,ht,w156,mm,rr⟩ := jump156 h156 (k+1 < n) (by
    rw [next,z152.other _ (by decide),z148.other _ (by decide),r144,h.count,
      BitVec.toNat_ofNat,BitVec.toNat_ofNat];omega)
  have same : t.mem = s148.mem := by rw [mm,z152.mem,z148.mem]
  have reg (d : Reg) (ne : d ≠ 5) (ne' : d ≠ 6) : t.reg d = s144.reg d := by
    rw [rr,z152.other _ ne,z148.other _ ne',r144]
  have keep : Held e t := fun d hd => (reg d (by rcases hd with rfl|rfl|rfl|rfl <;> decide)
    (by rcases hd with rfl|rfl|rfl|rfl <;> decide)).trans (h.held d hd)
  refine ⟨_,_,ht,((w144.join w148).join w152).join w156,⟨⟨same.symm ▸ save,same.symm ▸ frame,
    keep,same.symm ▸ h.heads.write l hk wr⟩,?_,?_,?_,?_,?_⟩,
    (rr _).trans next,(rr _).trans base,by rw [same];exact init.step l hk wr⟩
  · exact (reg _ (by decide) (by decide)).trans h.count
  · exact (reg _ (by decide) (by decide)).trans h.seed
  · exact (reg _ (by decide) (by decide)).trans h.work
  · exact (reg _ (by decide) (by decide)).trans h.out
  · exact (reg _ (by decide) (by decide)).trans h.bc

def identityLog (e : Env) (a : Args) (k : Nat) := (List.range k).flatMap (initEvents e a)

theorem initLoop (l : Layout m a n) (ha : admitted e m a)
    (start : Ready e a.preset 144 u s) (h : Prepared e m a s n)
    (pos : 0 < n) (ix : s.reg 5 = addr 0) (ptr : s.reg 6 = addr (slot a 0)) (le : k ≤ n) :
    ∃ v t, Ready e a.preset (if k < n then 144 else 160) v t ∧
      Segment e u s v t (identityLog e a k) ∧ Prepared e m a t n ∧
      t.reg 5 = addr k ∧ t.reg 6 = addr (slot a k) ∧ Init a t.mem k := by
  induction k with
  | zero =>
    rw [ite_eq_left pos];exact ⟨_,_,start,⟨fun _ _ _ w => w,SystemRegistersAgree.refl _⟩,h,ix,ptr,by intro i hi;omega⟩
  | succ k ih =>
    obtain ⟨v,t,ht,path,pre,idx,loc,arr⟩ := ih (by omega)
    rw [ite_eq_left (show k < n by omega)] at ht
    obtain ⟨w,r,hr,step,fin,val,addr',xs⟩ := initStep l ha ht pre (by omega) idx loc arr
    rw [identityLog,List.range_succ,List.flatMap_append,List.flatMap_singleton]
    exact ⟨_,_,hr,path.join step,fin,val,addr',xs⟩

end Lantern.Proofs.RISCV64.ShuffledPermutation
