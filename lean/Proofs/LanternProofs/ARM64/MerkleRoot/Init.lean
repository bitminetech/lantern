import LanternProofs.ARM64.MerkleRoot.Read
import LanternProofs.MerkleRootRound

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

private theorem storeCount (prog : Program) (s : State) (reg : Reg) (o : BitVec 64)
    (al : s.spAligned = true) (perm : s.mem.canWrite (s.sp+o) 8 = true) :
    prog.evalInst (countStore reg o) s = (s.setMem (s.mem.write64 (s.sp+o) (s.readReg64 reg))).advancePC := by
  have hc : checkAddrSPAligned s (.Offset .sp o) = true := al
  have hev : evalAddrMode s (.Offset .sp o) = (s.sp+o, none) := rfl
  simp only [Program.evalInst,countStore,execInstWithSvc,execStr,hc,Bool.not_true,Bool.false_eq_true,
    ↓reduceIte,hev,MemWidth.bytes,perm,Arm64.Memory.writeSized]

theorem saveCount (ha : admitted e m a) (h : Ready e i s) (hi : i < 70)
    (reg : Reg) (o : Nat) (code : ops[i]! = countStore reg (addr o)) (ho : o+8 ≤ 256)
    (v : Nat) (hv : v < 2^64) (val : s.readReg64 reg = addr v) :
    ∃ t, Ready e (i+1) t ∧ Segment e s t [ev e i (wr (low e+o) 8)] ∧
      (∀ j, get t j = get s j) ∧ Wrote s.mem.read8 t.mem.read8 (low e+o) 8 v := by
  let b := s.mem.write64 (addr (low e+o)) (addr v)
  let t := (s.setMem b).advancePC
  have loc : s.sp + addr o = addr (low e+o) := by rw [h.sp,← BitVec.ofNat_add]
  have cpu : e.prog.evalInst (countStore reg (addr o)) s = t := by
    rw [storeCount _ _ _ _ (h.alignedSP ha) (by rw [loc];exact canPut ha h.stable ho),loc,val]
  have obs : mkEvent (countStore reg (addr o)) s = ev e i (wr (low e+o) 8) := by
    change Event.mk s.pc s.sp [⟨true,s.sp+addr o,8⟩] none = _
    rw [loc,h.sp,h.pc];rfl
  have stable : Stable e b := stableWrite h.stable (localFit ha ho)
    (fun q hq => (ha.2.stackApart q (localByte ha ho hq)).1) _
  exact ⟨t,⟨forward (s := s.setMem b) h.pc,h.running,h.sp,h.fp,h.saved,stable⟩,
    one ha h hi code rfl rfl cpu _ obs,fun _ => rfl,
    (readLE_write64 s.mem _ (addr v) (localFit ha ho)).trans (Nat.mod_eq_of_lt hv),
    read8_write64_outside s.mem _ (localFit ha ho) _⟩

variable {x y : Nat} {b : Reference.Memory}

structure Loop (e : Env) (m : Reference.Memory) (a : Args) (s : State)
    (p idx n cur : Nat) (value : Reference.MerkleRoot.Root) : Prop where
  ready : Ready e 17 s
  saved : Saved e s.mem.read8
  original : Original e m s.mem.read8
  branch : get s 19 = addr p
  depth : get s 20 = addr n
  index : get s 21 = addr idx
  root : get s 22 = addr (a.z p)
  out : get s 23 = addr a.out
  node : get s 24 = addr cur
  range : a.branch ≤ p ∧ p + 32*n = a.branch + 32*a.count
  idxFit : idx < 2^64
  loc : cur = a.leaf ∨ cur = low e + 192
  length : rootAt s.mem.read8 (low e+224) = countBytes a.position
  val : rootAt s.mem.read8 cur = value

def prefixEvents (e : Env) (a : Args) :=
  front e ++ [ev e 7,ev e 8 (rd a.depth 8),ev e 9 (rd a.index 8),ev e 10,ev e 11,ev e 12,
    ev e 13 (wr (low e+224) 8),ev e 14 (wr (low e+232) 8),
    ev e 15 (wr (low e+240) 8),ev e 16 (wr (low e+248) 8)]

theorem before (he : Entry m a) (ha : admitted e m a) :
    ∃ s, Loop e m a s a.branch a.position a.count a.leaf (rootAt m a.leaf) ∧
      Segment e e.state s (prefixEvents e a) := by
  obtain ⟨s7,h7,path,saved,mem,eq⟩ := setup ha
  have de (q) (hq : Within a.depth 8 q) : Readable a q := .inr (.inr hq)
  have ix := he.indexRead
  have init : get s7 0 = addr a.tree := (eq 0 (by decide) (by decide)).trans
    (ha.2.argRegs 0 (by simp [argsList]))
  obtain ⟨s8,h8,p7,x7,r7,m7⟩ := register ha h7 (by decide)
    (op := immOp .ADD 19 0 8) rfl rfl rfl 19 (by decide) (addr a.branch)
    (by rw [ForkDataRoot.addImm,init];exact congrArg (fun x => (put s7 19 x).advancePC) (BitVec.ofNat_add a.tree 8).symm) [] (Event.mk.injEq .. |>.mpr ⟨h7.pc,h7.sp,rfl,rfl⟩)
  obtain ⟨s9,h9,p8,x8,r8,m8⟩ := readAt ha h8 (by decide) 20 2 0 (by decide) rfl
    (inRead ha h8 he.depthFit de) (by
      rw [BitVec.add_zero,r7 _ (by decide) (by decide),
        eq _ (by decide) (by decide)]
      exact ha.2.argRegs 2 (by simp [argsList])) a.count
    (by rw [m7];exact (mem.input ha he.depthFit de).trans he.depthValue)
  obtain ⟨s10,h10,p9,x9,r9,m9⟩ := readAt ha h9 (by decide) 21 0 0 (by decide) rfl
    (inRead ha h9 he.indexFit ix) (by
      rw [BitVec.add_zero,r8 _ (by decide) (by decide),r7 _ (by decide) (by decide),
        eq _ (by decide) (by decide)]
      exact ha.2.argRegs 0 (by simp [argsList])) a.position
    (by rw [m8,m7];exact (mem.input ha he.indexFit ix).trans he.indexValue)
  obtain ⟨s11,h11,p10,x10,r10,m10⟩ := register ha h10 (by decide) (op := mv 22 1) rfl rfl rfl 22 (by decide)
    _ (move _ _ _ _) [] (Event.mk.injEq .. |>.mpr ⟨h10.pc,h10.sp,rfl,rfl⟩)
  obtain ⟨s12,h12,p11,x11,r11,m11⟩ := register ha h11 (by decide) (op := mv 23 3) rfl rfl rfl 23 (by decide)
    _ (move _ _ _ _) [] (Event.mk.injEq .. |>.mpr ⟨h11.pc,h11.sp,rfl,rfl⟩)
  obtain ⟨s13,h13,p12,x12,r12,m12⟩ := register ha h12 (by decide) (op := mv 24 1) rfl rfl rfl 24 (by decide)
    _ (move _ _ _ _) [] (Event.mk.injEq .. |>.mpr ⟨h12.pc,h12.sp,rfl,rfl⟩)

  have mm := m12.trans (m11.trans (m10.trans (m9.trans (m8.trans m7))))
  have reg21 : get s13 21 = addr a.position := by
    rw [r12 _ (by decide) (by decide),r11 _ (by decide) (by decide),r10 _ (by decide) (by decide),x9]
  obtain ⟨s14,h14,p13,r13,w13⟩ := saveCount ha h13 (by decide) (r 21) 224 rfl (by decide)
    a.position he.idxLt reg21
  obtain ⟨s15,h15,p14,r14,w14⟩ := saveCount ha h14 (by decide) .xzr 232 rfl (by decide) 0 (by decide) rfl
  obtain ⟨s16,h16,p15,r15,w15⟩ := saveCount ha h15 (by decide) .xzr 240 rfl (by decide) 0 (by decide) rfl
  obtain ⟨s17,h17,p16,r16,w16⟩ := saveCount ha h16 (by decide) .xzr 248 rfl (by decide) 0 (by decide) rfl
  have w := four (localFit ha (by decide : 224+32 ≤ 256)) w13 w14 w15 w16
  have old : Original e m s17.mem.read8 := by
    intro q ns
    rw [w.frame q (fun hq => ns (localByte ha (by decide) hq)),mm]
    exact mem q ns
  have sv := saved.keep ha (c := s17.mem.read8) (fun q hq => by
    rw [w.frame q (by unfold Within at *; omega),mm])
  have same (j) : get s17 j = get s13 j := by rw [r16,r15,r14,r13]
  refine ⟨s17,⟨h17,sv,old,?_,?_,?_,?_,?_,?_,⟨le_rfl,rfl⟩,he.idxLt,.inl rfl,w.padded he.idxLt,
    old.root ha he.leafFit he.leafRead⟩,
    (((((((((path.join p7).join p8).join p9).join p10).join p11).join p12).join p13).join p14).join p15).join p16⟩
  · rw [same,
        r12 _ (by decide) (by decide),
        r11 _ (by decide) (by decide),
        r10 _ (by decide) (by decide),
        r9 _ (by decide) (by decide),
        r8 _ (by decide) (by decide),
        x7]
  · rw [same,
        r12 _ (by decide) (by decide),
        r11 _ (by decide) (by decide),
        r10 _ (by decide) (by decide),
        r9 _ (by decide) (by decide),
        x8]
  · rw [same,
        r12 _ (by decide) (by decide),
        r11 _ (by decide) (by decide),
        r10 _ (by decide) (by decide),
        x9]
  · rw [same,
        r12 _ (by decide) (by decide),
        r11 _ (by decide) (by decide),
        x10,
        r9 _ (by decide) (by decide),
        r8 _ (by decide) (by decide),
        r7 _ (by decide) (by decide),
        eq _ (by decide) (by decide)]
    rw [Args.z,Nat.sub_self,Nat.add_zero]
    exact ha.2.argRegs 1 (by simp [argsList])
  · rw [same,
        r12 _ (by decide) (by decide),
        x11,
        r10 _ (by decide) (by decide),
        r9 _ (by decide) (by decide),
        r8 _ (by decide) (by decide),
        r7 _ (by decide) (by decide),
        eq _ (by decide) (by decide)]
    exact ha.2.argRegs 3 (by simp [argsList])
  · rw [same,
        x12,
        r11 _ (by decide) (by decide),
        r10 _ (by decide) (by decide),
        r9 _ (by decide) (by decide),
        r8 _ (by decide) (by decide),
        r7 _ (by decide) (by decide),
        eq _ (by decide) (by decide)]
    exact ha.2.argRegs 1 (by simp [argsList])

end Lantern.ARM64.MerkleRoot
