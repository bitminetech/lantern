import LanternProofs.ARM64.ShuffledIndex.Compare

namespace Lantern.ARM64.ShuffledIndex

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ShuffledIndex
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000

open Lantern.Proofs.ARM64.lantern_sha256_short
  (linkedWords linkedArr linkedWords_length shaAddress shaOffset mkEvent fixEnv)
variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

open Lantern.ARM64.ForkDataRoot (Stable platform field store)
open Lantern.Reference.ForkDataRoot (Wrote)


variable {x o : Nat}

def seedEvents (e : Env) (a : Args) (i o : Nat) :=
  [ev e i [⟨false,addr (a.seed+o),8⟩,⟨false,addr (a.seed+o+8),8⟩],
   ev e (i+1) (slots e true (96+o))]

set_option maxHeartbeats 280000 in
theorem seedPair (he : Entry m a) (ha : admitted e m a) (h : Base e m a s i x)
    (hi : i+1 < 75) (ho : o+16 ≤ 32)
    (ld : (ops a.preset)[i]! = getPair (addr o)) (st : (ops a.preset)[i+1]! = putPair (addr o))
    (src : get s 2 = addr a.seed) (dst : get s 9 = addr (low e + 96)) :
    ∃ t, Base e m a t (i+2) x ∧ Segment e s t (seedEvents e a i o) ∧
      get t 2 = addr a.seed ∧ get t 9 = addr (low e+96) ∧
      u64At t.mem.read8 (low e+(96+o)) = u64At m (a.seed+o) ∧
      u64At t.mem.read8 (low e+(96+o)+8) = u64At m (a.seed+o+8) ∧
      ∀ q, ¬Within (low e+(96+o)) 16 q → t.mem.read8 q = s.mem.read8 q := by
  have perm (j) (hj : j+8 ≤ 32) :
      s.mem.canRead (addr (a.seed+j)) 8 = true ∧
      (s.mem.read64 (addr (a.seed+j))).toNat = u64At m (a.seed+j) := by
    have fit := he.seedFit
    have fits : Fits (a.seed+j) 8 := by unfold Fits at *;omega
    have rd (q) (hq : Within (a.seed+j) 8 q) : Readable a q :=
      .inr (.inr (.inl (by unfold Within at *;omega)))
    exact ⟨inRead ha h.toReady fits rd,(read64_toNat_eq_u64At _ _ (fun _ => rfl) _).trans
      (h.mem.input ha fits rd)⟩
  obtain ⟨c1,v1⟩ := perm o (by omega)
  obtain ⟨c2,v2⟩ := perm (o+8) ho
  rw [← Nat.add_assoc] at c2 v2
  let x1 := s.mem.read64 (addr (a.seed+o))
  let x2 := s.mem.read64 (addr (a.seed+o+8))
  let u := (put (put s 16 x1) 17 x2).advancePC
  have pc1 : get s 2 + addr o = addr (a.seed+o) := by rw [src,← BitVec.ofNat_add]
  have pc2 : get s 2 + addr o + 8#64 = addr (a.seed+o+8) := by rw [pc1];exact (BitVec.ofNat_add _ 8).symm
  have cpu : e.prog.evalInst (getPair (addr o)) s = u := by
    have hc : checkAddrSPAligned s (.Offset (r 2) (addr o)) = true := rfl
    have hev : evalAddrMode s (.Offset (r 2) (addr o)) = (get s 2+addr o, none) := rfl
    simp only [Program.evalInst,getPair,execInstWithSvc,execLdp,hc,Bool.not_true,Bool.false_eq_true,
      ↓reduceIte,hev,MemWidth.bytes,pc1,← BitVec.ofNat_add,c1,c2,Bool.and_self,Arm64.Memory.readSized,State.writeReg]
    rfl
  have obs : mkEvent (getPair (addr o)) s = ev e i
      [⟨false,addr (a.seed+o),8⟩,⟨false,addr (a.seed+o+8),8⟩] := by
    change Event.mk s.pc s.sp [⟨false,get s 2+addr o,8⟩,⟨false,get s 2+addr o+8#64,8⟩] none = _
    rw [pc2,pc1,h.sp,h.pc];rfl
  have path := one ha h.toReady (by omega) ld rfl rfl cpu _ obs
  have same (j) (l : 18 ≤ j) (r : j ≤ 28) : get u j = get s j := by
    have neq (k : Nat) (hk : k < 18) : BitVec.ofNat 5 j ≠ BitVec.ofNat 5 k := by
      intro hx
      have := congrArg BitVec.toNat hx
      simp only [BitVec.toNat_ofNat] at this
      omega
    rw [show get u j = get (put (put s 16 x1) 17 x2) j from rfl,
      getPutOther _ _ _ _ (neq 17 (by decide)),getPutOther _ _ _ _ (neq 16 (by decide))]
  have hu : Ready e (i+1) u :=
    ⟨forward (s := put (put s 16 x1) 17 x2) h.pc,h.running,h.sp,h.fp,
      fun j l r => (same j (by omega) r).trans (h.saved j l r),h.stable⟩
  let b := pairStore s.mem (low e+(96+o)) x1 x2
  let t := (u.setMem b).advancePC
  have d1 : get u 9 + addr o = addr (low e+(96+o)) := by
    rw [← Nat.add_assoc,show get u 9 = get s 9 from rfl,dst,← BitVec.ofNat_add]
  have d2 : get u 9 + addr o + 8#64 = addr (low e+(96+o)+8) := by rw [d1];exact (BitVec.ofNat_add _ 8).symm
  have w1 := canPut ha hu.stable (i := 96+o) (by omega)
  have w2 := canPut ha hu.stable (i := 96+o+8) (by omega)
  rw [← Nat.add_assoc (low e) (96+o) 8] at w2
  have storeCPU : e.prog.evalInst (putPair (addr o)) u = t := by
    have hc : checkAddrSPAligned u (.Offset (r 9) (addr o)) = true := rfl
    have hev : evalAddrMode u (.Offset (r 9) (addr o)) = (get u 9+addr o, none) := rfl
    simp only [Program.evalInst,putPair,execInstWithSvc,execStp,hc,Bool.not_true,Bool.false_eq_true,
      ↓reduceIte,hev,MemWidth.bytes,d1,← BitVec.ofNat_add,w1,w2,Bool.and_self,Arm64.Memory.writeSized]
    rfl
  have storeObs : mkEvent (putPair (addr o)) u = ev e (i+1) (slots e true (96+o)) := by
    change Event.mk u.pc u.sp [⟨true,get u 9+addr o,8⟩,⟨true,get u 9+addr o+8#64,8⟩] none = _
    rw [d2,d1,hu.sp,hu.pc];simp only [ev,slots,Nat.add_assoc]
  have p2 := one ha hu hi st rfl rfl storeCPU _ storeObs
  have stable : Stable e b := pairStable ha h.stable (i := 96+o) (by omega) _ _
  have ht : Ready e (i+2) t := ⟨forward (s := u.setMem b) hu.pc,hu.running,hu.sp,hu.fp,hu.saved,stable⟩
  obtain ⟨left,right,keep⟩ := pairResult s.mem x1 x2 (localFit ha (i := 96+o) (by omega))
  have saved : Saved e t.mem.read8 := Saved.keep ha h.regs (fun q hq => keep q (by unfold Within at *;omega))
  refine ⟨t,⟨ht,(same 23 (by decide) (by decide)).trans h.output,
    (same 19 (by decide) (by decide)).trans h.idx,(same 20 (by decide) (by decide)).trans h.count,
    saved,?_⟩,path.join p2,src,dst,left.trans v1,right.trans v2,keep⟩
  · intro q ns
    have := mt (localStack ha (q := q)) ns
    exact (keep q (by unfold Within at *;omega)).trans (h.mem q ns)

end Lantern.ARM64.ShuffledIndex
