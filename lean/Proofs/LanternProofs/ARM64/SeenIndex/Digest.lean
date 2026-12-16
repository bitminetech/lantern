import LanternProofs.SeenRows
import LanternProofs.ARM64.SeenIndex.Keys

namespace Lantern.ARM64.SeenIndex

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SeenIndex
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6144
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State} {k i j n v : Nat}
  {h t : Lantern.Reference.Address}


variable {l : Layout} {T : Index}
structure Cursor (e : Env) (a : Args) (l : Layout) (i : Nat) (h : Lantern.Reference.Address) (s : State) (k : Nat) : Prop where
  live : At e a s k
  mask : get s 1 = l.mask
  tab : get s 2 = addr l.table
  ptr : get s 3 = addr (l.row i)
  lim : get s 4 = addr l.count
  num : get s 5 = addr (i+1)
  mul : get s 9 = 0xffffffff9e3779b1#64
  ix : get s 6 = h

theorem pairStep (p : Program) (s : State) (x y : Nat) (off : BitVec 64)
    (ha : s.mem.canRead (get s 3 + off) 8 = true)
    (hb : s.mem.canRead (get s 3 + off + 8#64) 8 = true) :
    p.evalInst (.ldp .W64 false (r x) (r y) (.Offset (r 3) off)) s =
      (put (put s x (s.mem.read64 (get s 3 + off)))
        y (s.mem.read64 (get s 3 + off + 8#64))).advancePC := by
  change s.mem.canRead (s.readReg64 (.gpr 3#5) + off) 8 = true at ha
  change s.mem.canRead (s.readReg64 (.gpr 3#5) + off + 8#64) 8 = true at hb
  simp [Program.evalInst, execInstWithSvc, execLdp, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.readSized, State.writeReg, argReg, put, ha, hb] <;> rfl


def pairLog (e : Env) (p : Nat) : Event :=
  ⟨pcAt e 19,e.state.sp,[⟨false,addr p,8⟩,⟨false,addr (p+8),8⟩],none⟩

theorem pair (hv : Valid l a) (ha : admitted e m a) (hi : i < l.count)
    (H : At e a s 19) (ptr : get s 3 = addr (l.row i)) (c : Keep m l s.mem.read8) :
    let t := (put (put s 6 (addr (u64At m (l.row i)))) 7 (addr (u64At m (l.row i+8)))).advancePC
    At e a t 20 ∧ Fragment e s t (pairLog e (l.row i)) := by
  intro t
  have read (j) (hj : j+8 ≤ 32) : s.mem.canRead (addr (l.row i+j)) 8 = true :=
    canRead8_of_canRead1 _ _ (fun _ hk => H.read _ (hv.rowByte hi hj
      (by rw [← BitVec.ofNat_add];exact inRange (hv.fieldFit hi hj) hk)))
  have val (j) (hj : j+8 ≤ 32) : s.mem.read64 (addr (l.row i+j)) = addr (u64At m (l.row i+j)) := by
    apply BitVec.eq_of_toNat_eq
    rw [read64_toNat_eq_u64At _ _ (fun _ => rfl),c.word hv hi hj,SeenProbe.word]
  have lo : get s 3 + 0#64 = addr (l.row i) := by rw [BitVec.add_zero,ptr]
  have up : get s 3 + 0#64 + 8#64 = addr (l.row i+8) := by rw [lo];exact (BitVec.ofNat_add ..).symm
  constructor
  · refine ⟨advancePcAt (s := put (put s 6 _) 7 _) H.pc,H.code,H.run,H.sp,H.fp,?_,H.read,H.write⟩
    intro j hj h'
    simp only [t,getNext,getPutOther _ _ 7 _ (apartReg hj h' (by decide)),
      getPutOther _ _ 6 _ (apartReg hj h' (by decide)),H.saved j hj h']
  · apply one ha.1 (op _ ⟨19,by decide⟩) H.code H.run H.pc rfl rfl
    · have p := pairStep e.prog s 6 7 0#64 (by rw [lo];exact read 0 (by decide))
        (by rw [up];exact read 8 (by decide))
      rw [up,lo,val 8 (by decide),show s.mem.read64 (addr (l.row i)) = _ from val 0 (by decide)] at p
      exact p
    · change Event.mk s.pc s.sp [⟨false,get s 3+0#64,8⟩,⟨false,get s 3+0#64+8#64,8⟩] none = _
      rw [H.pc,H.sp,up,lo];rfl

def digestLog (e : Env) (l : Layout) (i : Nat) :=
  [quiet e 18,pairLog e (l.row i),readLog e 20 (l.row i+24),quiet e 21,
   readLog e 22 (l.row i+16),quiet e 23,quiet e 24,quiet e 25]

theorem digest (he : Entry m a) (ha : admitted e m a) (eq : l = layout m a)
    (hi : i < l.count) {s18 : State} (b : Row e a l i s18 18) (c : Installed m l s18.mem.read8 T) :
    ∃ t, Cursor e a l i (l.digest i) t 26 ∧ Installed m l t.mem.read8 T ∧
      Path e s18 t (digestLog e l i) := by
  have hv : Valid l a := eq.symm ▸ he.valid
  have H18 := b.live
  let s19 := (put s18 5 (addr (i+1))).advancePC
  have f18 : Fragment e s18 s19 (quiet e 18) := by
    apply one (op := immOp .ADD 5 5 1) ha.1 (op _ ⟨18,by decide⟩) H18.code H18.run H18.pc rfl rfl
    · rw [stepPtr,b.num];unfold s19 addr;rw [BitVec.ofNat_add];rfl
    · exact Event.mk.injEq .. |>.mpr ⟨H18.pc,H18.sp,rfl,rfl⟩
  have H19 : At e a s19 19 := H18.putNext _ _ (by decide)

  let s20 := (put (put s19 6 (addr (u64At m (l.row i)))) 7 (addr (u64At m (l.row i+8)))).advancePC
  obtain ⟨H20,f19⟩ := pair hv ha hi H19 (show get s19 3 = _ by simp (config := {decide := true}) only [s19,getNext,getPutOther,b.ptr]) c.keep
  change At e a s20 20 at H20
  let s21 := (put s20 8 (addr (u64At m (l.row i+24)))).advancePC
  have f20 : Fragment e s20 s21 (readLog e 20 (l.row i+24)) :=
    loadWord (d := 8) (b := 3) (off := 24) (v := u64At m (l.row i+24)) ha.1 H20.code H20.run H20.sp H20.pc (op _ ⟨20,by decide⟩)
      (by rw [show get s20 3 = addr (l.row i) by simp (config := {decide := true}) only [s20,s19,b.ptr,getNext,getPutOther,getPutSame,getPS,memGet,regPC] <;> rfl,← BitVec.ofNat_add])
      (canRead8_of_canRead1 _ _ (fun _ hj => H20.read _ (hv.rowByte hi (j := 24) (by decide) (by rw [← BitVec.ofNat_add];exact inRange (hv.fieldFit hi (j := 24) (by decide)) hj))))
      (c.keep.word hv hi (j := 24) (by decide))
  have H21 : At e a s21 21 := H20.putNext _ _ (by decide)
  let s22 := (put s21 6 (get s21 6 * get s21 9 + get s21 8)).advancePC
  have f21 : Fragment e s21 s22 (quiet e 21) := by
    apply one (op := .dataProc3 .W64 .MADD (r 6) (r 6) (r 9) (r 8)) ha.1 (op _ ⟨21,by decide⟩) H21.code H21.run H21.pc rfl rfl
    · exact madd8 _ _
    · exact Event.mk.injEq .. |>.mpr ⟨H21.pc,H21.sp,rfl,rfl⟩
  have H22 : At e a s22 22 := H21.putNext _ _ (by decide)
  let s23 := (put s22 8 (addr (u64At m (l.row i+16)))).advancePC
  have f22 : Fragment e s22 s23 (readLog e 22 (l.row i+16)) :=
    loadWord (d := 8) (b := 3) (off := 16) (v := u64At m (l.row i+16)) ha.1 H22.code H22.run H22.sp H22.pc (op _ ⟨22,by decide⟩)
      (by rw [show get s22 3 = addr (l.row i) by simp (config := {decide := true}) only [s22,s21,s20,s19,b.ptr,getNext,getPutOther,getPutSame,getPS,memGet,regPC] <;> rfl,← BitVec.ofNat_add])
      (canRead8_of_canRead1 _ _ (fun _ hj => H22.read _ (hv.rowByte hi (j := 16) (by decide) (by rw [← BitVec.ofNat_add];exact inRange (hv.fieldFit hi (j := 16) (by decide)) hj))))
      (c.keep.word hv hi (j := 16) (by decide))
  have H23 : At e a s23 23 := H22.putNext _ _ (by decide)
  let s24 := (put s23 6 (get s23 6 * get s23 9 + get s23 8)).advancePC
  have f23 : Fragment e s23 s24 (quiet e 23) := by
    apply one (op := .dataProc3 .W64 .MADD (r 6) (r 6) (r 9) (r 8)) ha.1 (op _ ⟨23,by decide⟩) H23.code H23.run H23.pc rfl rfl
    · exact madd8 _ _
    · exact Event.mk.injEq .. |>.mpr ⟨H23.pc,H23.sp,rfl,rfl⟩
  have H24 : At e a s24 24 := H23.putNext _ _ (by decide)
  let s25 := (put s24 6 (get s24 6 * get s24 9 + get s24 7)).advancePC
  have f24 : Fragment e s24 s25 (quiet e 24) := by
    apply one (op := .dataProc3 .W64 .MADD (r 6) (r 6) (r 9) (r 7)) ha.1 (op _ ⟨24,by decide⟩) H24.code H24.run H24.pc rfl rfl
    · exact madd7 _ _
    · exact Event.mk.injEq .. |>.mpr ⟨H24.pc,H24.sp,rfl,rfl⟩
  have H25 : At e a s25 25 := H24.putNext _ _ (by decide)
  let s26 := (put s25 6 (get s25 6 ^^^ (get s25 6 >>> 29))).advancePC
  have f25 : Fragment e s25 s26 (quiet e 25) := by
    apply one (op := .logicalShift .W64 .EOR (r 6) (r 6) (r 6) .LSR 29) ha.1 (op _ ⟨25,by decide⟩) H25.code H25.run H25.pc rfl rfl
    · exact xorStep _ _
    · exact Event.mk.injEq .. |>.mpr ⟨H25.pc,H25.sp,rfl,rfl⟩
  have H26 : At e a s26 26 := H25.putNext _ _ (by decide)
  refine ⟨s26,⟨H26,?_,?_,?_,?_,?_,?_,?_⟩,c,fun _ _ walk => f18 _ _ (f19 _ _ (f20 _ _ (f21 _ _ (f22 _ _ (f23 _ _ (f24 _ _ (f25 _ _ (walk))))))))⟩
  all_goals simp (config := {decide := true}) only [s26,s25,s24,s23,s22,s21,s20,s19,b.mask,b.ptr,b.tab,b.lim,b.mul,digestWord eq hi,mix,getNext,getPutOther,getPutSame,getPS,memGet,regPC] <;> rfl

end Lantern.ARM64.SeenIndex
