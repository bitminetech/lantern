import LanternProofs.ARM64.MerkleRoot.Pop

namespace Lantern.ARM64.MerkleRoot

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.MerkleRoot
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

variable {cur idx : Nat} {v : Reference.MerkleRoot.Root}

def outEvents (e : Env) (a : Args) (i k : Nat) :=
  [ev e i (rd (low e+192+k) 8),ev e (i+1) (wr (a.out+k) 8)]

theorem publish (he : Entry m a) (ha : admitted e m a) (h : Ready e i s)
    (hi : i+1 < 70) (hk : k+8 ≤ 32)
    (load : ops[i]! = field 10 24 (addr k)) (save : ops[i+1]! = store 10 23 (addr k))
    (root : get s 24 = addr (low e+192)) (out : get s 23 = addr a.out)
    {b : Reference.Memory} (same : ∀ q, stack e q → s.mem.read8 q = b q) :
    ∃ u, Ready e (i+2) u ∧ Segment e s u (outEvents e a i k) ∧
      get u 24 = addr (low e+192) ∧ get u 23 = addr a.out ∧
      (∀ q, stack e q → u.mem.read8 q = b q) ∧
      Wrote s.mem.read8 u.mem.read8 (a.out+k) 8 (u64At b (low e+192+k)) := by
  have hf : Fits (a.out+k) 8 := by have := he.outFit; unfold Fits at *;omega
  have safe (q) (h : Within (a.out+k) 8 q) : Writable a q := by
    unfold Writable Within at *;omega
  let z := u64At b (low e+192+k)
  have src : Source e a (low e+192) := .inr (.inl rfl)
  have data : u64At s.mem.read8 (low e+192+k) = z := by
    unfold z
    rw [Nat.add_assoc]
    refine wordEq (localFit ha (i := 192+k) (n := 8) (by omega)) fun q hq =>
      same q (localByte ha (by omega : 192+k+8 ≤ 256) hq)
  obtain ⟨t,ht,path,val,kept,mem⟩ := readAt ha h (by omega) 10 24 k (by decide) load
    (src.read ha h hk) (by rw [root,← BitVec.ofNat_add]) z data
  let b' := t.mem.write64 (addr (a.out+k)) (addr z)
  let u := (t.setMem b').advancePC
  have loc : get t 23 + addr k = addr (a.out+k) := by
    rw [kept _ (by decide) (by decide),out,← BitVec.ofNat_add]
  have perm : t.mem.canWrite (get t 23 + addr k) 8 = true := by
    rw [loc]
    exact canWrite8_of_canWrite1 _ _ (fun _ hj => ht.stable.write
      (ha.2.writePerm _ (safe _ (ForkDataRoot.byteIn hf hj))).2)
  have cpu : e.prog.evalInst (store 10 23 (addr k)) t = u := by
    rw [storeStep _ _ _ _ _ perm,loc,ite_eq_right (by decide : ¬(10 : Nat) = 31),val]
  have stable : Stable e b' := stableWrite ht.stable hf (fun q hq => ha.2.dataApart q (safe q hq)) _
  have hu : Ready e (i+2) u := ⟨forward (s := t.setMem b') ht.pc,ht.running,ht.sp,ht.fp,ht.saved,stable⟩
  have evs := one ha ht hi save rfl rfl cpu _
    (Event.mk.injEq .. |>.mpr ⟨ht.pc,ht.sp,congrArg (fun q => [DataAccess.mk true q 8]) loc,rfl⟩)
  have wr : Wrote s.mem.read8 u.mem.read8 (a.out+k) 8 z := by
    rw [← mem]
    exact ⟨(readLE_write64 t.mem _ (addr z) hf).trans (Nat.mod_eq_of_lt
      (ComputeForkVersion.u64At_lt _ _)), read8_write64_outside t.mem _ hf (addr z)⟩
  refine ⟨u,hu,path.join evs,(kept _ (by decide) (by decide)).trans root,
    (kept _ (by decide) (by decide)).trans out,fun q hq => ?_,wr⟩
  exact (wr.frame q (fun hx => (ha.2.stackApart q hq).2.2 (safe q hx))).trans (same q hq)

def postEvents (e : Env) (a : Args) :=
  [ev e 47,ev e 48] ++ outEvents e a 54 0 ++ outEvents e a 56 8 ++ outEvents e a 58 16 ++
  outEvents e a 60 24 ++ [ev e 62] ++ recover e

theorem complete (he : Entry m a) (ha : admitted e m a) (h : Resume e m a s p idx 0 v) :
    ∃ f, Walk e s f (postEvents e a) ∧ machine.returned e f ∧ get f 0 = 0 ∧
      rootAt f.mem.read8 a.out = combine m a p idx 0 v ∧
      ∀ q, ¬Writable a q → ¬stack e q → f.mem.read8 q = m q := by
  have h47 := h.ready
  obtain ⟨s48,h48,p47,x47,r47,m47⟩ := register ha h47 (by decide)
    (op := spReg 24 192) rfl rfl rfl 24 (by decide) (addr (low e+192)) (by
      rw [spReg,addSP,h47.sp]
      exact congrArg (fun x => (put s 24 x).advancePC) (BitVec.ofNat_add (low e) 192).symm)
    [] (Event.mk.injEq .. |>.mpr ⟨h47.pc,h47.sp,rfl,rfl⟩)
  obtain ⟨s54,h54,p48,m48,r48⟩ := doneStep ha h48 (i := 54)
    (.inl ⟨by rw [r47 _ (by decide) (by decide),h.depth];rfl,rfl⟩)
  have mm := m48.trans m47
  have root : get s54 24 = addr (low e+192) := by rw [r48,x47]
  have out : get s54 23 = addr a.out := by rw [r48,r47 _ (by decide) (by decide),h.out]
  obtain ⟨s56,h56,p54,x54,y54,b54,w54⟩ := publish he ha h54 (by decide) (k := 0)
    (by decide) rfl rfl root out (b := s.mem.read8) (by rw [mm];intros;rfl)
  obtain ⟨s58,h58,p56,x56,y56,b56,w56⟩ := publish he ha h56 (by decide) (k := 8)
    (by decide) rfl rfl x54 y54 b54
  obtain ⟨s60,h60,p58,x58,y58,b58,w58⟩ := publish he ha h58 (by decide) (k := 16)
    (by decide) rfl rfl x56 y56 b56
  obtain ⟨s62,h62,p60,_,_,b60,w60⟩ := publish he ha h60 (by decide) (k := 24)
    (by decide) rfl rfl x58 y58 b58
  obtain ⟨w,hw,p62,zero,_,mem'⟩ := register ha h62 (by decide) (op := movZ 0 0)
    rfl rfl rfl 0 (by decide) _ (movZStep ..) [] (Event.mk.injEq .. |>.mpr ⟨h62.pc,h62.sp,rfl,rfl⟩)
  have reg : Saved e w.mem.read8 := by
    rw [mem']
    exact h.saved.keep ha (fun q hq => b60 q (localStack ha (by unfold Within at *;omega)))
  have rs : Restoring e w 5 := ⟨hw,reg,zero,by intro j lo hi;omega⟩
  obtain ⟨f,back,ret,mf,status⟩ := returnAll ha rs
  have final := mf.trans mem'
  have stores := four he.outFit w54 w56 w58 w60
  refine ⟨f,?_,ret,status,?_,?_⟩
  · exact p47 (p48 (p54 (p56 (p58 (p60 (p62 back))))))
  · rw [final]
    exact (sameRoot _ _ _ _ stores.first stores.second stores.third stores.fourth).trans h.digest
  · intro q nw ns
    rw [final,stores.frame q nw,mm]
    exact h.original q ns

end Lantern.ARM64.MerkleRoot
