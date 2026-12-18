import LanternProofs.RISCV64.MerkleRoot.Pop
import LanternProofs.RISCV64.MerkleRoot.Decode7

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
variable {idx cur : Nat} {value : Reference.MerkleRoot.Root}

def outEvents (e : Env) (a : Args) (i k : Nat) :=
  [rwEvent e i false (low e+96+k) 8,rwEvent e (i+4) true (a.out+k) 8]

theorem emit (he : Entry m a) (ha : admitted e m a) (h : Ready e i u s)
    (hi : i+8 < 328) (lt : 0 < i) (even : i%2 = 0) (hk : k+8 ≤ 32) (al : k%8 = 0)
    (off : BitVec 12) (offset : off.signExtend 64 = addr k)
    (wide : isRVC (half i) = false) (wide' : isRVC (half (i+4)) = false)
    (load : ∀ v, ScalarBoard v → Dec32 v i (readAt 6 22 off))
    (save : ∀ v, ScalarBoard v → Dec32 v (i+4) (publish 6 21 off))
    (root : s.reg 22 = addr (low e+96)) (out : s.reg 21 = addr a.out)
    (held : Held e s) (same : ∀ q, stack e q → s.mem q = b q) :
    ∃ v t, Ready e (i+8) v t ∧ Segment e u s v t (outEvents e a i k) ∧
      t.reg 22 = addr (low e+96) ∧ t.reg 21 = addr a.out ∧ Held e t ∧
      (∀ q, stack e q → t.mem q = b q) ∧
      Reference.ForkDataRoot.Wrote s.mem t.mem (a.out+k) 8 (u64At b (low e+96+k)) := by
  have fit : Fits (a.out+k) 8 := by have := he.outFit;unfold Fits at *;omega
  have safe (q) (hz : Within (a.out+k) 8 q) : Writable a q := by unfold Writable Within at *;omega
  have localW (q) (z : Within (low e+96+k) 8 q) : stack e q :=
    localByte ha (i := 96+k) (n := 8) (by omega) (by rw [← Nat.add_assoc];exact z)
  have lf : Fits (low e+96+k) 8 := by rw [Nat.add_assoc];exact localFit ha (by omega)
  have rd (q) (z : Within (low e+96+k) 8 q) : ramWindowPred q 1 = true := by
    rw [← ha.1.read];exact (ha.2.stackPerm q (localW q z)).1
  obtain ⟨v,t,ht,path,put⟩ := load8 h even (by omega) lt 6 (by decide) 22 off wide (load u h.board)
    _ lf (by have := lowAligned ha;omega) rd (by rw [root,offset,← BitVec.ofNat_add])
  have ptr : t.reg 21 + off.signExtend 64 = addr (a.out+k) := by
    rw [put.other _ (by decide),out,offset,← BitVec.ofNat_add]
  have can (q : Addr) (z : Within (a.out+k) 8 q) : ramWindowPred q 1 = true := by
    rw [← ha.1.read];exact (ha.2.writePerm q (safe q z)).1
  obtain ⟨win,align,_⟩ := span fit can (by decide) (by have := he.outAlign;omega) ptr
  have rt : Retired v t (publish 6 21 off) :=
    lantern_validator_room.retire_store_8 _ _ ht.agree ht.board 4 6 21 off win align
  let c := store64Mem t.mem (addr (a.out+k)) (t.reg 6)
  have eq : effect t (publish 6 21 off) = {cpuAdvance t 4 with mem := c} := by
    change {cpuAdvance t 4 with mem := store64Mem t.mem (t.reg 21 + off.signExtend 64) (t.reg 6)} = _
    rw [ptr]
  have wr : Reference.ForkDataRoot.Wrote t.mem c (a.out+k) 8 (t.reg 6).toNat :=
    ⟨u64At_store64Mem _ _ _ fit,store64Mem_outside _ _ _ fit⟩
  obtain ⟨z,f,hf,wf,regs,write⟩ := putWord ha ht (by omega) hi (by omega) _
    wide' (save v ht.board) rt rfl eq (fun q hq => ha.2.dataApart q (safe q hq)) wr
    (Event.mk.injEq .. |>.mpr ⟨ht.pc,ht.sp,congrArg (fun q => [DataAccess.mk true q 8]) ptr,rfl⟩)
  have data : u64At s.mem (low e+96+k) = u64At b (low e+96+k) :=
    wordEq lf (fun q hq => same q (localW _ hq))
  have reg : (t.reg 6).toNat = u64At b (low e+96+k) := by
    rw [put.value,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (ComputeForkVersion.readLE_lt _ _ 8)]
    exact data
  rw [put.mem,reg] at write
  refine ⟨_,_,hf,path.join wf,?_,?_,fun j hj => (regs j).trans ((held.put put (by decide)) j hj),
    fun q hq => ?_,write⟩
  · rw [regs,put.other _ (by decide),root]
  · rw [regs,put.other _ (by decide),out]
  · exact (write.frame q (fun hz => (ha.2.stackApart q hq).2.2 (safe q hz))).trans (same q hq)

def postEvents (e : Env) (a : Args) :=
  [quiet e 216,quiet e 220] ++ outEvents e a 244 0 ++ outEvents e a 252 8 ++
  outEvents e a 260 16 ++ outEvents e a 268 24 ++ [quiet e 276] ++ back e

theorem done (he : Entry m a) (ha : admitted e m a) (h : Resume e m a u s p idx 0 value) :
    ∃ f : Final, Walk e.base (shaAddress e) e.textBytes u s f.sail f.cpu (postEvents e a) ∧
      Returned e f ∧ f.cpu.reg 1 = e.cpu.reg 1 ∧ f.cpu.reg 10 = 0 ∧
      rootAt f.cpu.mem a.out = combine m a p idx 0 value ∧
      ∀ q, ¬Writable a q → ¬stack e q → f.cpu.mem q = m q := by
  have h216 := h.ready
  let s216 := s
  obtain ⟨u220,s220,h220,w216,z216⟩ := writeReg h216 (by decide) (by decide) (addi 22 2 (96)) (by decide) (decode216 _ h216.board)
    (lantern_store_size.retireAddi _ _ h216.agree h216.board 22 2 (96)) rfl 22 (by decide) (s216.reg 2 + 96#64) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h216.pc,h216.sp,rfl,rfl⟩)
  obtain ⟨u244,s244,h244,w220,m244,r244⟩ := test220 h220 (i := 244)
    (.inr ⟨by rw [z216.other _ (by decide),h.depth];rfl,rfl⟩)
  have mm := m244.trans z216.mem
  have a244 : s244.reg 22 = addr (low e+96) := by
    rw [r244,z216.value,h216.sp];exact (BitVec.ofNat_add (low e) 96).symm
  have b244 : s244.reg 21 = addr a.out := by rw [r244,z216.other _ (by decide),h.out]
  have c244 : Held e s244 := fun d hd => (r244 d).trans ((h.held.put z216 (by decide)) d hd)
  have d244 : ∀ q, stack e q → s244.mem q = s.mem q := by rw [mm];intros;rfl
  obtain ⟨u252,s252,h252,w244,a252,b252,c252,d252,p244⟩ := emit he ha h244
    (by decide) (by decide) (by decide) (k := 0) (by decide) (by decide) 0 rfl
    (by decide) (by decide) decode244 decode248 a244 b244 c244 d244
  obtain ⟨u260,s260,h260,w252,a260,b260,c260,d260,p252⟩ := emit he ha h252
    (by decide) (by decide) (by decide) (k := 8) (by decide) (by decide) 8 rfl
    (by decide) (by decide) decode252 decode256 a252 b252 c252 d252
  obtain ⟨u268,s268,h268,w260,a268,b268,c268,d268,p260⟩ := emit he ha h260
    (by decide) (by decide) (by decide) (k := 16) (by decide) (by decide) 16 rfl
    (by decide) (by decide) decode260 decode264 a260 b260 c260 d260
  obtain ⟨u276,s276,h276,w268,_,_,c276,d276,p268⟩ := emit he ha h268
    (by decide) (by decide) (by decide) (k := 24) (by decide) (by decide) 24 rfl
    (by decide) (by decide) decode268 decode272 a268 b268 c268 d268
  obtain ⟨u280,s280,h280,w276,z276⟩ := writeReg h276 (by decide) (by decide) (addi 10 0 (0)) (by decide) (decode276 _ h276.board)
    (lantern_store_size.retireAddi _ _ h276.agree h276.board 10 0 (0)) rfl 10 (by decide) (0#64) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h276.pc,h276.sp,rfl,rfl⟩)
  have save : Saved e s280.mem := by
    rw [z276.mem]
    exact h.saved.keep ha (by decide) (fun q hq => d276 q (localByte ha (by decide) hq))
  obtain ⟨f,w,ret,ra,mf,zero⟩ := finish ha h280 (c276.put z276 (by decide)) save
  have stores := four he.outFit p244 p252 p260 p268
  refine ⟨f,?_,ret,ra,zero.trans z276.value,?_,?_⟩
  · exact w216.1 (w220.1 (w244.1 (w252.1 (w260.1 (w268.1 (w276.1 w))))))
  · rw [mf,z276.mem]
    exact (sameRoot _ _ _ _ stores.first stores.second stores.third stores.fourth).trans h.digest
  · intro q nw ns;rw [mf,z276.mem,stores.frame q nw,mm];exact h.original q ns

end Lantern.Proofs.RISCV64.MerkleRoot
