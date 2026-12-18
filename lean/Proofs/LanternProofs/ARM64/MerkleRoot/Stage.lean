import LanternProofs.MerkleRootRound
import LanternProofs.ARM64.MerkleRoot.Pick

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

abbrev buf (e : Env) := low e + 96

def Source (e : Env) (a : Args) (p : Nat) : Prop :=
  (Fits p 32 ∧ ∀ q, Within p 32 q → Readable a q) ∨ p = low e+192 ∨ p = low e+224

theorem Source.fit (ha : admitted e m a) (h : Source e a p) : Fits p 32 := by
  rcases h with h|rfl|rfl
  · exact h.1
  all_goals exact localFit ha (by decide)

theorem Source.safe (ha : admitted e m a) (h : Source e a p)
    (q : Reference.Address) (hq : Within p 32 q) :
    ¬Within (buf e+24) 72 q ∧ (Readable a q ∨ stack e q) := by
  rcases h with h|rfl|rfl
  · have rd := h.2 q hq
    exact ⟨fun bad => (ha.2.stackApart q
      (localStack ha (by unfold buf Within at *;omega))).2.1 rd,.inl rd⟩
  all_goals exact ⟨by unfold buf Within at *;omega,.inr (localByte ha (by decide) hq)⟩

theorem Source.read (ha : admitted e m a) (h : Source e a p)
    (r : Ready e i s) (hk : k+8 ≤ 32) : s.mem.canRead (addr (p+k)) 8 = true := by
  have fit := h.fit ha
  apply canRead8_of_canRead1
  intro j hj
  rw [← BitVec.ofNat_add]
  have hz := (h.safe ha _ (inside fit (i := k+j) (by omega))).2
  rw [Nat.add_assoc]
  exact r.stable.read (hz.elim (ha.2.readPerm _) (fun hs => (ha.2.stackPerm _ hs).1))

theorem storeSP (prog : Program) (s : State) (o : BitVec 64)
    (al : s.spAligned = true) (perm : s.mem.canWrite (s.sp+o) 8 = true) :
    prog.evalInst (saveWord o) s = (s.setMem (s.mem.write64 (s.sp+o) (get s 11))).advancePC := by
  have hc : checkAddrSPAligned s (.Offset .sp o) = true := al
  have hev : evalAddrMode s (.Offset .sp o) = (s.sp+o, none) := rfl
  simp only [Program.evalInst,saveWord,execInstWithSvc,execStr,hc,Bool.not_true,Bool.false_eq_true,
    ↓reduceIte,hev,MemWidth.bytes,perm,Arm64.Memory.writeSized]

theorem saveOne (ha : admitted e m a) (h : Ready e i s) (hi : i < 70)
    (o : Nat) (code : ops[i]! = saveWord (addr o)) (ho : o+8 ≤ 256)
    (v : Nat) (hv : v < 2^64) (val : get s 11 = addr v) :
    ∃ t, Ready e (i+1) t ∧ Segment e s t [ev e i (wr (low e+o) 8)] ∧
      (∀ j, get t j = get s j) ∧ Wrote s.mem.read8 t.mem.read8 (low e+o) 8 v := by
  let b := s.mem.write64 (addr (low e+o)) (addr v)
  let t := (s.setMem b).advancePC
  have loc : s.sp + addr o = addr (low e+o) := by rw [h.sp,← BitVec.ofNat_add]
  have cpu : e.prog.evalInst (saveWord (addr o)) s = t := by
    rw [storeSP _ _ _ (h.alignedSP ha) (by rw [loc];exact canPut ha h.stable ho),loc,val]
  have obs : mkEvent (saveWord (addr o)) s = ev e i (wr (low e+o) 8) := by
    change Event.mk s.pc s.sp [⟨true,s.sp+addr o,8⟩] none = _
    rw [loc,h.sp,h.pc];rfl
  have stable : Stable e b := stableWrite h.stable (localFit ha ho)
    (fun q hq => (ha.2.stackApart q (localByte ha ho hq)).1) _
  exact ⟨t,⟨forward (s := s.setMem b) h.pc,h.running,h.sp,h.fp,h.saved,stable⟩,
    one ha h hi code rfl rfl cpu _ obs,fun _ => rfl,
    (readLE_write64 s.mem _ (addr v) (localFit ha ho)).trans (Nat.mod_eq_of_lt hv),
    read8_write64_outside s.mem _ (localFit ha ho) _⟩

variable {x y : Nat} {b : Reference.Memory}

def copyEvents (e : Env) (x y n : Nat) :=
  [ev e (24+2*n) (rd (src x y n) 8),ev e (24+2*n+1) (wr (dest (buf e) n) 8)]

structure Copying (e : Env) (b : Reference.Memory) (s : State) (x y n : Nat) : Prop where
  ready : Ready e (24+2*n) s
  first : get s 9 = addr x
  second : get s 10 = addr y
  partialPair : Staged b s.mem.read8 (buf e) x y n

theorem stage (ha : admitted e m a) (h : Copying e b s x y n) (hn : n < 8)
    (l : Source e a x) (r : Source e a y)
    (loadCode : ops[24+2*n]! = field 11 (if n%2 = 0 then 9 else 10) (addr (8*(n/2))))
    (saveCode : ops[24+2*n+1]! = saveWord (addr (96+24+32*(n%2)+8*(n/2)))) :
    ∃ t, Copying e b t x y (n+1) ∧ Segment e s t (copyEvents e x y n) ∧
      ∀ j, 19 ≤ j → j ≤ 24 → get t j = get s j := by
  let p := if n%2 = 0 then x else y
  have ok : Source e a p := by unfold p;split <;> assumption
  have fit := ok.fit ha
  have srcFit : Fits (src x y n) 8 := by
    change Fits (p+8*(n/2)) 8
    unfold Fits at *;omega
  have loc : get s (if n%2 = 0 then 9 else 10) + addr (8*(n/2)) = addr (src x y n) := by
    unfold src
    split
    · rw [h.first,← BitVec.ofNat_add]
    · rw [h.second,← BitVec.ofNat_add]
  have old : u64At s.mem.read8 (src x y n) = u64At b (src x y n) := by
    refine wordEq srcFit fun q hq => h.partialPair.frame q (ok.safe ha _ ?_).1
    change Within (p+8*(n/2)) 8 q at hq
    unfold Within at *;omega
  obtain ⟨u,hu,path,value,other,mem⟩ := readAt ha h.ready (by omega) 11 _ _ (by decide) loadCode
    (ok.read ha h.ready (k := 8*(n/2)) (by omega)) loc _ old
  obtain ⟨t,ht,wp,regs,w⟩ := saveOne ha hu (by omega) _ saveCode (by omega)
    _ (ComputeForkVersion.u64At_lt _ _) value
  rw [mem] at w
  have start : low e+(96+24+32*(n%2)+8*(n/2)) = dest (buf e) n := by unfold dest buf;omega
  rw [start] at w wp
  rw [show 24+2*n+1+1 = 24+2*(n+1) by omega] at ht
  refine ⟨t,⟨ht,?_,?_,h.partialPair.next (localFit ha (i := 96) (by decide)) hn w⟩,path.join wp,?_⟩
  · rw [regs,other _ (by decide) (by decide),h.first]
  · rw [regs,other _ (by decide) (by decide),h.second]
  · intro j lo hi;rw [regs,other _ (by omega) (by omega)]

end Lantern.ARM64.MerkleRoot
