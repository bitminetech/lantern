import LanternProofs.ARM64.ShuffledPermutation.Init

namespace Lantern.ARM64.ShuffledPermutation

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ShuffledPermutation
open Lantern.Reference.ShuffledIndex (rounds roundBound prefixIndex prefixBound seedAt Seed inside rootExt)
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




variable {o : Nat}

def seedEvents (e : Env) (a : Args) (i o : Nat) :=
  [ev e i [⟨false,addr (a.seed+o),8⟩,⟨false,addr (a.seed+o+8),8⟩],
   ev e (i+1) (slots e true (96+o))]

set_option maxHeartbeats 280000 in
theorem seedPair (l : Layout m a n) (ha : admitted e m a) (h : Ready e i s) (pre : Prepared e m a s n)
    (hi : i+1 < 114) (ho : o+16 ≤ 32)
    (ld : (ops a.preset)[i]! = getPair (addr o)) (st : (ops a.preset)[i+1]! = putPair (addr o))
    (src : get s 20 = addr a.seed) (dst : get s 9 = addr (low e + 96)) :
    ∃ t, Ready e (i+2) t ∧ Prepared e m a t n ∧ get t 27 = get s 27 ∧ Segment e s t (seedEvents e a i o) ∧
      get t 20 = addr a.seed ∧ get t 9 = addr (low e+96) ∧
      u64At t.mem.read8 (low e+(96+o)) = u64At m (a.seed+o) ∧
      u64At t.mem.read8 (low e+(96+o)+8) = u64At m (a.seed+o+8) ∧
      ∀ q, ¬Within (low e+(96+o)) 16 q → t.mem.read8 q = s.mem.read8 q := by
  have perm (j) (hj : j+8 ≤ 32) :
      s.mem.canRead (addr (a.seed+j)) 8 = true ∧
      (s.mem.read64 (addr (a.seed+j))).toNat = u64At m (a.seed+j) := by
    have fit := l.entry.seedFit
    have fits : Fits (a.seed+j) 8 := by unfold Fits at *;omega
    have rd (q) (hq : Within (a.seed+j) 8 q) : Readable a q :=
      .inr (.inl (by unfold Within at *;omega))
    exact ⟨inRead ha h fits rd,(read64_toNat_eq_u64At _ _ (fun _ => rfl) _).trans
      (wordEq fits fun q hq => pre.frame q (by
        have within : Within a.seed 32 q := by unfold Within at *;omega
        have ow := l.entry.outSeed
        have ws := l.entry.workSeed
        unfold Apart at *
        unfold Writable;unfold Within at *;omega) (fun hs => (ha.2.stackApart q hs).2.1 (rd q hq)))⟩
  obtain ⟨c1,v1⟩ := perm o (by omega)
  obtain ⟨c2,v2⟩ := perm (o+8) ho
  rw [← Nat.add_assoc] at c2 v2
  let x1 := s.mem.read64 (addr (a.seed+o))
  let x2 := s.mem.read64 (addr (a.seed+o+8))
  let u := (put (put s 16 x1) 17 x2).advancePC
  have pc1 : get s 20 + addr o = addr (a.seed+o) := by rw [src,← BitVec.ofNat_add]
  have pc2 : get s 20 + addr o + 8#64 = addr (a.seed+o+8) := by rw [pc1];exact (BitVec.ofNat_add _ 8).symm
  have cpu : e.prog.evalInst (getPair (addr o)) s = u := by
    have hc : checkAddrSPAligned s (.Offset (r 20) (addr o)) = true := rfl
    have hev : evalAddrMode s (.Offset (r 20) (addr o)) = (get s 20+addr o, none) := rfl
    simp only [Program.evalInst,getPair,execInstWithSvc,execLdp,hc,Bool.not_true,Bool.false_eq_true,
      ↓reduceIte,hev,MemWidth.bytes,pc1,← BitVec.ofNat_add,c1,c2,Bool.and_self,Arm64.Memory.readSized,State.writeReg]
    rfl
  have obs : mkEvent (getPair (addr o)) s = ev e i
      [⟨false,addr (a.seed+o),8⟩,⟨false,addr (a.seed+o+8),8⟩] := by
    change Event.mk s.pc s.sp [⟨false,get s 20+addr o,8⟩,⟨false,get s 20+addr o+8#64,8⟩] none = _
    rw [pc2,pc1,h.sp,h.pc];rfl
  have path := one ha h (by omega) ld rfl rfl cpu _ obs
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
      (same 18 (by decide) (by decide)).trans h.saved,h.stable⟩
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
  have saved : Saved e t.mem.read8 := Saved.keep ha pre.regs (fun q hq => keep q (by unfold Within at *;omega))

  have frame : Frame e a m t.mem.read8 := by
    intro q nw ns
    have := mt (localStack ha (q := q)) ns
    exact (keep q (by unfold Within at *;omega)).trans (pre.frame q nw ns)
  have heads : Headers a t.mem.read8 n := by
    apply pre.heads.keep l
    intro q hq
    have wf := l.entry.workHeader
    have ofit := l.enough.2
    have hw : Writable a q := by unfold Writable;unfold Within at *;omega
    have ns : ¬Within (low e) 176 q :=
      fun hl => (ha.2.stackApart q (localStack ha hl)).2.2 hw
    exact keep q (by unfold Within at *;omega)
  exact ⟨t,ht,⟨pre.args.keep (t := t) (fun j lo hi => same j (by omega) (by omega)),
    (same 26 (by decide) (by decide)).trans pre.bc,(same 23 (by decide) (by decide)).trans pre.base,
    saved,frame,heads⟩,same 27 (by decide) (by decide),path.join p2,
    (same 20 (by decide) (by decide)).trans src,dst,left.trans v1,right.trans v2,keep⟩

end Lantern.ARM64.ShuffledPermutation
