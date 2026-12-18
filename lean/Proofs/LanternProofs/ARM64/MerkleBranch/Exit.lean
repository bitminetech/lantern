import LanternProofs.ARM64.MerkleBranch.Pop
import LanternProofs.ARM64.MerkleBranch.Compare

namespace Lantern.ARM64.MerkleBranch

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.MerkleBranch
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2800000
set_option maxRecDepth 16000

open Lantern.Proofs.ARM64.lantern_sha256_at
  (linkedWords linkedArr linkedWords_length callDisp shaAddress shaOffset mkEvent fixEnv)
variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

open Lantern.ARM64.ForkDataRoot (Stable platform field store)
open Lantern.Reference.ForkDataRoot (Wrote)

private theorem storeStep (p : Program) (s : State) (src base : Nat) (off : BitVec 64)
    (hc : s.mem.canWrite (get s base + off) 8 = true) :
    p.evalInst (store src base off) s =
      (s.setMem (s.mem.write64 (get s base + off) (if src = 31 then 0 else get s src))).advancePC := by
  change s.mem.canWrite (s.readReg64 (.gpr (BitVec.ofNat 5 base)) + off) 8 = true at hc
  by_cases hz : src = 31 <;> simp [hz,Program.evalInst, store, execInstWithSvc, execStr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.writeSized, argReg, hc] <;> rfl

variable {cur idx : Nat} {v : Reference.MerkleBranch.Root}

def postEvents (e : Env) (a : Args) (cur : Nat) :=
  comparison e a cur ++ [ev e 66 (wr a.out 8),ev e 67] ++ recover e

theorem done (he : Entry m a) (ha : admitted e m a) (h : Loop e m a s p idx 0 cur v) :
    ∃ f, Walk e s f (postEvents e a cur) ∧ machine.returned e f ∧ get f 0 = 0 ∧
      HoldsU64 f.mem.read8 a.out (v == rootAt m a.root).toNat ∧
      ∀ q, ¬Writable a q → ¬stack e q → f.mem.read8 q = m q := by
  obtain ⟨t,ht,path,mem,out,val⟩ := finalCompare he ha h
  let z := (v == rootAt m a.root).toNat
  have hz : z < 2^64 := by unfold z;cases (v == rootAt m a.root) <;> decide
  let b := t.mem.write64 (addr a.out) (addr z)
  let u := (t.setMem b).advancePC
  have loc : get t 23 + 0#64 = addr a.out := by rw [out,BitVec.add_zero]
  have perm : t.mem.canWrite (get t 23 + 0#64) 8 = true := by
    rw [loc]
    exact canWrite8_of_canWrite1 _ _ (fun _ hj => ht.stable.write
      (ha.2.writePerm _ (ForkDataRoot.byteIn he.outFit hj)).2)
  have cpu : e.prog.evalInst (store 9 23 0#64) t = u := by
    rw [storeStep e.prog t 9 23 0#64 perm,loc,ite_eq_right (by decide : ¬(9 : Nat) = 31),val]
  have same : ∀ q, ¬Writable a q → b.read8 q = s.mem.read8 q :=
    fun q hq => (read8_write64_outside t.mem _ he.outFit (addr z) q hq).trans (congrFun mem q)
  have stable : Stable e b := stableWrite ht.stable he.outFit ha.2.dataApart _
  have hu : Ready e 67 u := ⟨forward (s := t.setMem b) ht.pc,ht.running,ht.sp,ht.fp,ht.saved,stable⟩
  have p66 := one ha ht (by decide) (op := store 9 23 0#64) rfl rfl rfl cpu _
    (Event.mk.injEq .. |>.mpr ⟨ht.pc,ht.sp,congrArg (fun q => [DataAccess.mk true q 8]) loc,rfl⟩)
  obtain ⟨w,hw,p67,zero,_,mem'⟩ := register ha hu (by decide) (op := movZ 0 0)
    rfl rfl rfl 0 (by decide) _ (movZStep ..) [] (Event.mk.injEq .. |>.mpr ⟨hu.pc,hu.sp,rfl,rfl⟩)
  have reg : Saved e w.mem.read8 := by
    rw [mem']
    refine h.saved.keep ha fun q hq => same q ?_
    exact (ha.2.stackApart q (localStack ha (by unfold Within at *;omega))).2.2
  have rs : Restoring e w 5 := ⟨hw,reg,zero,by intro j lo hi;omega⟩
  obtain ⟨f,back,ret,mf,status⟩ := returnAll ha rs
  have final : f.mem = b := mf.trans mem'
  refine ⟨f,?_,ret,status,⟨hz,?_⟩,?_⟩
  · rw [postEvents,List.append_assoc]
    exact path (p66 (p67 back))
  · rw [final]
    exact (readLE_write64 t.mem _ (addr z) he.outFit).trans (Nat.mod_eq_of_lt hz)
  · intro q nw ns;rw [final];exact (same q nw).trans (h.original q ns)

def passEvents (e : Env) (p idx cur : Nat) (l : List Event) :=
  prepareEvents e p idx cur ++ (setupEvents e ++ l) ++ advanceEvents e

inductive History (e : Env) (a : Args) : Nat → Nat → Nat → Nat → List Event → Prop
  | stop {p idx cur : Nat} (loc : Source e a cur) : History e a p idx 0 cur (postEvents e a cur)
  | more {s t : State} {l : List Event} {p idx n cur : Nat} {tail : List Event} (loc : Source e a cur) (branch : Source e a p)
      (hash : HashRun e s t l) (rest : History e a (p+32) (idx/2) n (low e+192) tail) :
      History e a p idx (n+1) cur (passEvents e p idx cur l ++ tail)

theorem runLoop (he : Entry m a) (ha : admitted e m a) (h : Loop e m a s p idx n cur v) :
    ∃ f l, Walk e s f l ∧ History e a p idx n cur l ∧ machine.returned e f ∧ get f 0 = 0 ∧
      HoldsU64 f.mem.read8 a.out (ascend m p idx v n == rootAt m a.root).toNat ∧
      ∀ q, ¬Writable a q → ¬stack e q → f.mem.read8 q = m q := by
  have loc : Source e a cur := h.loc.elim (fun eq => eq.symm ▸
    (show Source e a a.leaf from .inl ⟨he.leafFit,fun _ hq => .inl hq⟩)) Or.inr
  induction n generalizing p idx cur v s with
  | zero =>
    obtain ⟨f,w,ret,z,output,frame⟩ := done he ha h
    exact ⟨f,_,w,.stop loc,ret,z,output,frame⟩
  | succ n ih =>
    obtain ⟨u,prep,path⟩ := prepare he ha h
    obtain ⟨b,c,l,hash,resume,call⟩ := hashStep ha prep
    obtain ⟨d,next,after⟩ := advance ha resume h.idxFit h.range
    obtain ⟨f,tail,w,history,ret,z,output,frame⟩ := ih next (.inr rfl)
    exact ⟨f,_,((path.join call).join after) w,.more loc (.inl (h.sources he).2.2) hash history,
      ret,z,output,frame⟩

end Lantern.ARM64.MerkleBranch
