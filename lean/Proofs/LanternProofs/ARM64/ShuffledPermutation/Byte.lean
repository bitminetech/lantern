import LanternProofs.ARM64.ShuffledPermutation.Bits
import LanternProofs.ARM64.ShuffledPermutation.Flip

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



open EthLib.Consensus.Shuffle
open ShuffledIndex (candidate candidateBound position positionBound bitLocation indexValue)
variable {j x y : Nat} {v : Seed}

abbrev fetchByte : Instr := .ldr .W32 .B8 false (r 13) (.RegOffset (r 27) (r 13) .UXTX 0)

private theorem offset (s : State) :
    evalAddrMode s (.RegOffset (r 27) (r 13) .UXTX 0) = (get s 27 + get s 13, none) := by
  simp [evalAddrMode,extendVal]

theorem loadByte (prog : Program) (s : State)
    (hc : s.mem.canRead (get s 27 + get s 13) 1 = true) :
    prog.evalInst fetchByte s = (put s 13 ((s.mem.read8 (get s 27 + get s 13)).zeroExtend 64)).advancePC := by
  simp only [Program.evalInst,fetchByte,execInstWithSvc,execLdr,checkAddrSPAligned,
    checkRegSPAligned,AddrMode.baseReg,offset,MemWidth.bytes,Arm64.Memory.readSized,
    hc,Bool.not_true,Bool.false_eq_true,ite_false]
  have eq (v : BitVec 8) : ((v.zeroExtend 64).truncate 32).zeroExtend 64 = v.zeroExtend 64 := by
    apply BitVec.eq_of_toNat_eq
    change (((v.setWidth 64).setWidth 32).setWidth 64).toNat = (v.setWidth 64).toNat
    simp only [BitVec.toNat_setWidth]
    omega
  change (put s 13 (((s.mem.read8 (get s 27 + get s 13)).zeroExtend 64).truncate 32 |>.zeroExtend 64)).advancePC = _
  rw [eq]


def byteLog (e : Env) (a : Args) (p : Nat) :=
  [ev e 78,ev e 79 (rd (a.work+8+p/8) 1),ev e 80]
theorem lookupByte (l : Layout m a n) (ha : admitted e m a) (h : Round e m a s 78 n j)
    (hp : p < n) (pos : get s 12 = addr p) (dg : Digests a s.mem.read8 v j (buckets n)) :
    ∃ t, Round e m a t 81 n j ∧ Segment e s t (byteLog e a p) ∧
      get t 13 = ((bucketBits v j (p/256))[jbyte p]'(byteBound p)).toBitVec.zeroExtend 64 ∧
      get t 12 = addr (p%8) ∧ t.mem = s.mem ∧
      ∀ d, d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 25 → get t d = get s d := by
  have small : p < 2^64 := by have := l.limit;omega
  obtain ⟨u,hu,p78,x78,r78,m78⟩ := h.write ha (by decide)
    (op := .bitfield .W64 .UBFM (r 13) (r 12) 3 63) rfl rfl rfl 13 (by decide) (addr (p/8)) (by
      change (put s 13 (get s 12 >>> 3)).advancePC = _
      rw [pos];congr 2
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small,
        Nat.shiftRight_eq_div_pow,BitVec.toNat_ofNat];omega)
    [] (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  let q := a.work+8+p/8
  have loc : get u 27 + get u 13 = addr q := by rw [hu.work,x78,← BitVec.ofNat_add]
  have perm := hu.stable.read (ha.2.writePerm _ (.inl (byteRange l hp).2)).1
  have val : u.mem.read8 (addr q) = ((bucketBits v j (p/256))[jbyte p]'(byteBound p)).toBitVec := by
    rw [m78];exact congrArg UInt8.toBitVec (dg.get hp)
  obtain ⟨w,hw,p79,x79,r79,m79⟩ := hu.write ha (by decide) (op := fetchByte) rfl rfl rfl 13 (by decide)
    (((bucketBits v j (p/256))[jbyte p]'(byteBound p)).toBitVec.zeroExtend 64)
    (by rw [loadByte _ _ (loc.symm ▸ perm),loc,val])
    (rd q 1) (by
      change Event.mk u.pc u.sp [⟨false,(evalAddrMode u (.RegOffset (r 27) (r 13) .UXTX 0)).1,1⟩] none = _
      rw [offset];simp only [loc,hu.pc,hu.sp];rfl)
  obtain ⟨t,ht,p80,x80,r80,m80⟩ := hw.write ha (by decide)
    (op := .logicalImm .W64 .AND (r 12) (r 12) 7) rfl rfl rfl 12 (by decide) (addr (p%8)) (by
      change (put w 12 (get w 12 &&& 7#64)).advancePC = _
      rw [r79 _ (by decide) (by decide),r78 _ (by decide) (by decide),pos,bitLocation small])
    [] (Event.mk.injEq .. |>.mpr ⟨hw.pc,hw.sp,rfl,rfl⟩)
  refine ⟨_,ht,(p78.join p79).join p80,(r80 _ (by decide) (by decide)).trans x79,x80,
    by rw [m80,m79,m78],?_⟩
  intro d hd
  rw [r80 _ (by omega) (by omega),r79 _ (by omega) (by omega),r78 _ (by omega) (by omega)]

def chooseLog (e : Env) (a : Args) (k x n p : Nat) := firstLoad e a k ++
  flipEvents e (p+n-x) n ++ [ev e 76,ev e 77] ++ byteLog e a (position x n p) ++ [ev e 81,ev e 82,ev e 83]

theorem choose (l : Layout m a n) (ha : admitted e m a) (h : Round e m a s 70 n j)
    (hk : k < n) (ix : get s 9 = addr k) (pv : get s 25 = addr (pivot v j n))
    (lt : x < n) (val : u64At s.mem.read8 (slot a k) = x)
    (dg : Digests a s.mem.read8 v j (buckets n)) :
    ∃ t, Round e m a t 84 n j ∧ Segment e s t (chooseLog e a k x n (pivot v j n)) ∧
      get t 10 = addr (indexRound v n j x) ∧ get t 9 = addr k ∧ get t 25 = addr (pivot v j n) ∧
      t.mem = s.mem := by
  have bound := l.limit
  have pl : pivot v j n < n := Nat.mod_lt _ (by omega)
  have cl := candidateBound (p := pivot v j n) lt
  obtain ⟨u,hu,p1,v1,f1,i1,b1,m1⟩ := loadIndex l ha h hk ix pv lt val
  obtain ⟨w,hw,p2,f2,m2,r2⟩ := flipStep ha hu lt bound pl f1
  obtain ⟨c,hc,p3,z3,f3,m3,r3⟩ := larger ha hw (by omega : x < 2^64)
    (Nat.lt_trans cl (by omega)) ((r2 _ (by decide)).trans v1) f2
  obtain ⟨d,hd,p4,x4,y4,m4,r4⟩ := lookupByte l ha hc (positionBound lt) z3
    (v := v) (by rw [m3,m2,m1];exact dg)
  have v4 : get d 10 = addr x := by rw [r4 _ (by decide),r3 _ (by decide),r2 _ (by decide),v1]
  obtain ⟨t,ht,p5,out,i5,b5,m5⟩ := update ha hd v4 x4 y4 ((r4 _ (by decide)).trans f3)
  exact ⟨_,ht,(((p1.join p2).join p3).join p4).join p5,out,
    by rw [i5,r4 _ (by decide),r3 _ (by decide),r2 _ (by decide),i1],
    by rw [b5,r4 _ (by decide),r3 _ (by decide),r2 _ (by decide),b1],by rw [m5,m4,m3,m2,m1]⟩

end Lantern.ARM64.ShuffledPermutation
