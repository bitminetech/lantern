import LanternProofs.RISCV64.MerkleBranch.Pop
import LanternProofs.RISCV64.MerkleBranch.Finish

noncomputable section
namespace Lantern.Proofs.RISCV64.MerkleBranch

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.MerkleBranch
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
variable {idx cur : Nat} {value : Reference.MerkleBranch.Root}

def postEvents (e : Env) (a : Args) (cur : Nat) :=
  comparison e a cur ++ [rwEvent e 288 true a.out 8,quiet e 292] ++ back e

theorem done (he : Entry m a) (ha : admitted e m a) (h : Loop e m a u s p idx 0 cur value) :
    ∃ f : Final, Walk e.base (shaAddress e) e.textBytes u s f.sail f.cpu (postEvents e a cur) ∧
      Returned e f ∧ f.cpu.reg 1 = e.cpu.reg 1 ∧ f.cpu.reg 10 = 0 ∧
      HoldsU64 f.cpu.mem a.out (value == rootAt m a.root).toNat ∧
      ∀ q, ¬Writable a q → ¬stack e q → f.cpu.mem q = m q := by
  obtain ⟨v,t,ht,path,held,mem,out,val⟩ := finalCompare he ha h
  have ptr : t.reg 21 + (0#12).signExtend 64 = addr a.out := by
    change t.reg 21 + 0#64 = _
    rw [out,BitVec.add_zero]
  have can (q : Addr) (z : Within a.out 8 q) : ramWindowPred q 1 = true := by
    rw [← ha.1.read];exact (ha.2.writePerm q z).1
  obtain ⟨win,align,_⟩ := span he.outFit can (by decide) he.outAlign ptr
  have rt : Retired v t (publish 5 21 0) :=
    lantern_validator_room.retire_store_8 _ _ ht.agree ht.board 4 5 21 0 win align
  let b := store64Mem t.mem (addr a.out) (t.reg 5)
  have eq : effect t (publish 5 21 0) = {cpuAdvance t 4 with mem := b} := by
    change {cpuAdvance t 4 with mem := store64Mem t.mem (t.reg 21 + (0#12).signExtend 64) (t.reg 5)} = _
    rw [ptr]
  have wr : Reference.ForkDataRoot.Wrote t.mem b a.out 8 (t.reg 5).toNat :=
    ⟨u64At_store64Mem _ _ _ he.outFit,store64Mem_outside _ _ _ he.outFit⟩
  obtain ⟨u292,s292,h292,w288,regs,write⟩ := putWord ha ht (by decide) (by decide) (by decide) _
    (by decide) (decode288 _ ht.board) rt rfl eq ha.2.dataApart wr
    (Event.mk.injEq .. |>.mpr ⟨ht.pc,ht.sp,congrArg (fun q => [DataAccess.mk true q 8]) ptr,rfl⟩)
  obtain ⟨u296,s296,h296,w292,z292⟩ := writeReg h292 (by decide) (by decide) (addi 10 0 (0)) (by decide) (decode292 _ h292.board)
    (lantern_store_size.retireAddi _ _ h292.agree h292.board 10 0 (0)) rfl 10 (by decide) (0#64) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h292.pc,h292.sp,rfl,rfl⟩)
  have stay : Held e s292 := fun j hj => (regs j).trans (held j hj)
  have same (q) (nw : ¬Writable a q) : s296.mem q = s.mem q := by
    rw [z292.mem,write.frame q nw,mem]
  have save : Saved e s296.mem := by
    refine h.saved.keep ha (by decide) fun q hq => same q ?_
    exact (ha.2.stackApart q (localByte ha (by decide) hq)).2.2
  obtain ⟨f,w,ret,ra,mf,zero⟩ := finish ha h296 (stay.put z292 (by decide)) save
  have small : (value == rootAt m a.root).toNat < 2^64 := by cases (value == rootAt m a.root) <;> decide
  refine ⟨f,?_,ret,ra,zero.trans z292.value,⟨small,?_⟩,?_⟩
  · rw [postEvents,List.append_assoc]
    exact path.1 ((w288.join w292).1 w)
  · rw [mf,z292.mem]
    refine write.value.trans ?_
    rw [val,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
  · intro q nw ns;rw [mf];exact (same q nw).trans (h.original q ns)

def passEvents (e : Env) (p idx cur : Nat) (l : List Event) :=
  prepareEvents e p idx cur ++ (setupEvents e ++ l) ++ advanceEvents e

inductive History (e : Env) (a : Args) : Nat → Nat → Nat → Nat → List Event → Prop
  | stop {p idx cur : Nat} (loc : Source e a cur) : History e a p idx 0 cur (postEvents e a cur)
  | more {u : SailMachine} {s : CPU} {f : Final} {l : List Event} {p idx n cur : Nat} {tail : List Event}
      (loc : Source e a cur) (branch : Source e a p) (hash : HashRun e u s f l)
      (rest : History e a (p+32) (idx/2) n (low e+96) tail) :
      History e a p idx (n+1) cur (passEvents e p idx cur l ++ tail)

theorem runLoop (he : Entry m a) (ha : admitted e m a) (h : Loop e m a u s p idx n cur value) :
    ∃ (f : Final) (l : List Event), Walk e.base (shaAddress e) e.textBytes u s f.sail f.cpu l ∧
      History e a p idx n cur l ∧ Returned e f ∧ f.cpu.reg 1 = e.cpu.reg 1 ∧ f.cpu.reg 10 = 0 ∧
      HoldsU64 f.cpu.mem a.out (ascend m p idx value n == rootAt m a.root).toNat ∧
      ∀ q, ¬Writable a q → ¬stack e q → f.cpu.mem q = m q := by
  have loc : Source e a cur := h.loc.elim (fun eq => eq.symm ▸
    (show Source e a a.leaf from .inl ⟨he.leafFit,he.leafAlign,fun _ hq => .inl hq⟩)) Or.inr
  induction n generalizing p idx cur value u s with
  | zero =>
    obtain ⟨f,w,ret,ra,z,output,frame⟩ := done he ha h
    exact ⟨f,_,w,.stop loc,ret,ra,z,output,frame⟩
  | succ n ih =>
    obtain ⟨v,t,prep,path⟩ := prepare he ha h
    obtain ⟨w,r,g,l,hash,resume,call⟩ := hashStep ha prep
    obtain ⟨v',t',next,after⟩ := advance resume h.idxFit h.even h.range
    obtain ⟨f,tail,walk,history,ret,ra,z,output,frame⟩ := ih next (.inr rfl)
    have src := (h.sources he).2.2
    exact ⟨f,_,((path.join call).join after).1 walk,.more loc (.inl ⟨src.1,h.even,src.2⟩) hash history,
      ret,ra,z,output,frame⟩

end Lantern.Proofs.RISCV64.MerkleBranch
