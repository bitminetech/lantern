import LanternProofs.ARM64.ShuffledPermutation.Compare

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



theorem checkLimit (ha : admitted e m a) (h : Ready e 12 s) (args : Inputs a n s)
    (limit : get s 9 = addr (2^40)) (fit : n < 2^64) :
    ∃ t, Ready e (if n ≤ 2^40 then 14 else 98) t ∧ Segment e s t [ev e 12,ev e 13] ∧
      t.mem = s.mem ∧ Inputs a n t := by
  obtain ⟨t,ht,path,mem,regs⟩ := compareBranch ha h (by decide)
    (cmp 19 9) rfl rfl rfl (x := n) (y := 2^40) fit (by decide)
    (by rw [← args.count,← limit];exact cmpStep _ _ _ _)
    (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩) .HI 340 98 rfl
    (by rw [atPC,atPC,BitVec.add_assoc];rfl)
    (j := if n ≤ 2^40 then 14 else 98)
    (.inr (.inr ⟨rfl,fun lt => ite_eq_right (by omega),fun le => ite_eq_left le⟩))
  exact ⟨_,ht,path,mem,args.keep (fun j _ _ => regs j)⟩

theorem countBuckets {s14 : State} (ha : admitted e m a) (h14 : Ready e 14 s14) (args : Inputs a n s14)
    (small : n ≤ 2^40) :
    ∃ t, Ready e 16 t ∧ Segment e s14 t [ev e 14,ev e 15] ∧
      t.mem = s14.mem ∧ Inputs a n t ∧ get t 26 = addr (buckets n) := by
  obtain ⟨s15,h15,p14,x14,r14,m14⟩ := register ha h14 (by decide)
    (op := immOp .ADD 26 19 255) rfl rfl rfl 26 (by decide) (addr (n+255)) (by
      rw [ForkDataRoot.addImm,args.count]
      exact congrArg (fun v => (put s14 26 v).advancePC) (BitVec.ofNat_add (n) 255).symm) [] (Event.mk.injEq .. |>.mpr ⟨h14.pc,h14.sp,rfl,rfl⟩)
  obtain ⟨s16,h16,p15,x15,r15,m15⟩ := register ha h15 (by decide)
    (op := .bitfield .W64 .UBFM (r 26) (r 26) 8 63) rfl rfl rfl 26 (by decide) (addr (buckets n)) (by
      change (put s15 26 (get s15 26 >>> 8)).advancePC = _
      rw [x14];congr 2
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : n+255 < 2^64),
        Nat.shiftRight_eq_div_pow,BitVec.toNat_ofNat,buckets];omega) [] (Event.mk.injEq .. |>.mpr ⟨h15.pc,h15.sp,rfl,rfl⟩)

  exact ⟨_,h16,p14.join p15,m15.trans m14,args.keep (fun k lo hi =>
    (r15 k (by omega) (by omega)).trans (r14 k (by omega) (by omega))),x15⟩

theorem checkWork {s16 : State} (he : Entry m a) (ha : admitted e m a)
    (h16 : Ready e 16 s16) (args : Inputs a n s16) (small : n ≤ 2^40)
    (mem : Original e m s16.mem.read8) (bc : get s16 26 = addr (buckets n)) :
    ∃ t, Ready e (if 8+32*(buckets n) ≤ a.workBytes then 21 else 106) t ∧
      Segment e s16 t [ev e 16,ev e 17,ev e 18 (rd a.work 8),ev e 19,ev e 20] ∧ t.mem = s16.mem ∧ Inputs a n t ∧ get t 26 = addr (buckets n) := by
  have bound : buckets n ≤ 2^32 := by unfold buckets;omega
  obtain ⟨s17,h17,p16,x16,r16,m16⟩ := register ha h16 (by decide)
    (op := .bitfield .W64 .UBFM (r 9) (r 26) 59 58) rfl rfl rfl 9 (by decide) (addr (32*(buckets n))) (by
      change (put s16 9 (get s16 26 <<< 5)).advancePC = _
      rw [bc];congr 2
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : buckets n < 2^64),
        Nat.shiftLeft_eq,BitVec.toNat_ofNat];omega) [] (Event.mk.injEq .. |>.mpr ⟨h16.pc,h16.sp,rfl,rfl⟩)
  obtain ⟨s18,h18,p17,x17,r17,m17⟩ := register ha h17 (by decide)
    (op := immOp .ADD 9 9 8) rfl rfl rfl 9 (by decide) (addr (32*(buckets n)+8)) (by
      rw [ForkDataRoot.addImm,x16]
      exact congrArg (fun v => (put s17 9 v).advancePC) (BitVec.ofNat_add (32*(buckets n)) 8).symm) [] (Event.mk.injEq .. |>.mpr ⟨h17.pc,h17.sp,rfl,rfl⟩)
  have fit : Fits a.work 8 := by
    have f := he.workFit
    have := he.workHeader
    unfold Fits at *;omega
  have rd (q) (hq : Within a.work 8 q) : Readable a q := .inr (.inr (.inl hq))
  have val : u64At s18.mem.read8 a.work = a.workBytes := by
    rw [m17,m16,mem.input ha fit rd,he.workSize]
  obtain ⟨s19,h19,p18,x18,r18,m18⟩ := readAt ha h18 (by decide) 10 21 0 (by decide) rfl
    (inRead ha h18 fit rd) (by rw [BitVec.add_zero,r17 21 (by decide) (by decide),r16 21 (by decide) (by decide),args.work]) _ val
  have req : get s19 9 = addr (8+32*(buckets n)) := by
    rw [r18 _ (by decide) (by decide),x17,Nat.add_comm]
  have maxSize := he.workSize ▸ (GetRandaoMix.u64At_lt m a.work)
  obtain ⟨t,ht,p,mt,rt⟩ := compareBranch ha h19 (by decide)
    (cmp 10 9) rfl rfl rfl (x := a.workBytes) (y := 8+32*(buckets n)) maxSize (by omega)
    (by rw [← x18,← req];exact cmpStep _ _ _ _)
    (Event.mk.injEq .. |>.mpr ⟨h19.pc,h19.sp,rfl,rfl⟩) .CC 344 106 rfl
    (by rw [atPC,atPC,BitVec.add_assoc];rfl)
    (j := if 8+32*(buckets n) ≤ a.workBytes then 21 else 106)
    (.inr (.inl ⟨rfl,fun lt => ite_eq_right (by omega),fun le => ite_eq_left le⟩))
  have keep (j : Nat) (lo : 19 ≤ j) (hi : j ≤ 26) : get t j = get s16 j := by
    rw [rt,r18 j (by omega) (by omega),r17 j (by omega) (by omega),r16 j (by omega) (by omega)]
  exact ⟨_,ht,((p16.join p17).join p18).join p,by rw [mt,m18,m17,m16],
    args.keep fun j l u => keep j l (by omega),(keep 26 (by decide) (by decide)).trans bc⟩

theorem checkOut {s21 : State} (he : Entry m a) (ha : admitted e m a)
    (h21 : Ready e 21 s21) (args : Inputs a n s21) (small : n ≤ 2^40)
    (mem : Original e m s21.mem.read8) (bc : get s21 26 = addr (buckets n)) :
    ∃ t, Ready e (if 24+8*(n) ≤ a.outBytes then 26 else 106) t ∧
      Segment e s21 t [ev e 21,ev e 22,ev e 23 (rd a.out 8),ev e 24,ev e 25] ∧ t.mem = s21.mem ∧ Inputs a n t ∧ get t 26 = addr (buckets n) := by
  have bound : buckets n ≤ 2^32 := by unfold buckets;omega
  obtain ⟨s22,h22,p21,x21,r21,m21⟩ := register ha h21 (by decide)
    (op := .bitfield .W64 .UBFM (r 9) (r 19) 61 60) rfl rfl rfl 9 (by decide) (addr (8*(n))) (by
      change (put s21 9 (get s21 19 <<< 3)).advancePC = _
      rw [args.count];congr 2
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : n < 2^64),
        Nat.shiftLeft_eq,BitVec.toNat_ofNat];omega) [] (Event.mk.injEq .. |>.mpr ⟨h21.pc,h21.sp,rfl,rfl⟩)
  obtain ⟨s23,h23,p22,x22,r22,m22⟩ := register ha h22 (by decide)
    (op := immOp .ADD 9 9 24) rfl rfl rfl 9 (by decide) (addr (8*(n)+24)) (by
      rw [ForkDataRoot.addImm,x21]
      exact congrArg (fun v => (put s22 9 v).advancePC) (BitVec.ofNat_add (8*(n)) 24).symm) [] (Event.mk.injEq .. |>.mpr ⟨h22.pc,h22.sp,rfl,rfl⟩)
  have fit : Fits a.out 8 := by
    have f := he.outFit
    have := he.outHeader
    unfold Fits at *;omega
  have rd (q) (hq : Within a.out 8 q) : Readable a q := .inr (.inr (.inr hq))
  have val : u64At s23.mem.read8 a.out = a.outBytes := by
    rw [m22,m21,mem.input ha fit rd,he.outSize]
  obtain ⟨s24,h24,p23,x23,r23,m23⟩ := readAt ha h23 (by decide) 10 22 0 (by decide) rfl
    (inRead ha h23 fit rd) (by rw [BitVec.add_zero,r22 22 (by decide) (by decide),r21 22 (by decide) (by decide),args.out]) _ val
  have req : get s24 9 = addr (24+8*(n)) := by
    rw [r23 _ (by decide) (by decide),x22,Nat.add_comm]
  have maxSize := he.outSize ▸ (GetRandaoMix.u64At_lt m a.out)
  obtain ⟨t,ht,p,mt,rt⟩ := compareBranch ha h24 (by decide)
    (cmp 10 9) rfl rfl rfl (x := a.outBytes) (y := 24+8*(n)) maxSize (by omega)
    (by rw [← x23,← req];exact cmpStep _ _ _ _)
    (Event.mk.injEq .. |>.mpr ⟨h24.pc,h24.sp,rfl,rfl⟩) .CC 324 106 rfl
    (by rw [atPC,atPC,BitVec.add_assoc];rfl)
    (j := if 24+8*(n) ≤ a.outBytes then 26 else 106)
    (.inr (.inl ⟨rfl,fun lt => ite_eq_right (by omega),fun le => ite_eq_left le⟩))
  have keep (j : Nat) (lo : 19 ≤ j) (hi : j ≤ 26) : get t j = get s21 j := by
    rw [rt,r23 j (by omega) (by omega),r22 j (by omega) (by omega),r21 j (by omega) (by omega)]
  exact ⟨_,ht,((p21.join p22).join p23).join p,by rw [mt,m23,m22,m21],
    args.keep fun j l u => keep j l (by omega),(keep 26 (by decide) (by decide)).trans bc⟩

end Lantern.ARM64.ShuffledPermutation
