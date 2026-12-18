import LanternProofs.ComputeCommitteeBounds
import LanternProofs.ARM64.ComputeCommittee.Space

namespace Lantern.ARM64.ComputeCommittee

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ComputeCommittee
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



def Frame (e : Env) (a : Args) (m b : Reference.Memory) :=
  ∀ q, ¬Writable a q → ¬stack e q → b q = m q
private theorem storeStep (p : Program) (s : State) (src base : Nat) (off : BitVec 64)
    (hc : s.mem.canWrite (get s base + off) 8 = true) :
    p.evalInst (store src base off) s =
      (s.setMem (s.mem.write64 (get s base + off) (if src = 31 then 0 else get s src))).advancePC := by
  change s.mem.canWrite (s.readReg64 (.gpr (BitVec.ofNat 5 base)) + off) 8 = true at hc
  by_cases hz : src = 31 <;> simp [hz,Program.evalInst, store, execInstWithSvc, execStr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.writeSized, argReg, hc] <;> rfl



variable {x j : Nat} {b f : Reference.Memory}
theorem outWrite (ha : admitted e m a) (h : Ready e i s)
    (fit : Fits p 8) (out : ∀ q, Within p 8 q → Within a.out a.outBytes q) :
    s.mem.canWrite (addr p) 8 = true :=
  canWrite8_of_canWrite1 _ _ (fun _ hj => h.stable.write
    (ha.2.writePerm _ (out _ (ForkDataRoot.byteIn fit hj))).2)

theorem saveOutput (ha : admitted e m a) (h : Ready e i s) (hi : i < 68)
    (fit : Fits p 8) (out : ∀ q, Within p 8 q → Within a.out a.outBytes q)
    (valid : x < 2^64) (op : Instr) (code : (ops a.preset)[i]! = op)
    (nr : isReturn op = false) (nc : isCall op = false)
    (cpu : e.prog.evalInst op s = (s.setMem (s.mem.write64 (addr p) (addr x))).advancePC)
    (obs : mkEvent op s = ev e i (wr p 8)) (saved : Saved e s.mem.read8)
    (frame : Frame e a m s.mem.read8) :
    ∃ t, Ready e (i+1) t ∧ Segment e s t [ev e i (wr p 8)] ∧
      Wrote s.mem.read8 t.mem.read8 p 8 x ∧ Saved e t.mem.read8 ∧ Frame e a m t.mem.read8 ∧
      ∀ j, get t j = get s j := by
  let b := s.mem.write64 (addr p) (addr x)
  have stable : Stable e b := stableWrite h.stable fit (fun q hq => ha.2.dataApart q (out q hq)) _
  have w : Wrote s.mem.read8 b.read8 p 8 x :=
    ⟨(readLE_write64 s.mem _ (addr x) fit).trans (Nat.mod_eq_of_lt valid),
      read8_write64_outside s.mem _ fit (addr x)⟩
  refine ⟨(s.setMem b).advancePC,⟨forward (s := s.setMem b) h.pc,h.running,h.sp,h.fp,h.saved,stable⟩,
    one ha h hi code nr nc cpu _ obs,w,saved.keep ha ?_,?_,fun _ => rfl⟩
  · intro q hq
    exact w.frame q (fun z => (ha.2.stackApart q (localStack ha (by unfold Within at *;omega))).2.2 (out q z))
  · intro q nw ns
    exact (w.frame q (fun z => nw (out q z))).trans (frame q nw ns)


structure Loop (e : Env) (m : Reference.Memory) (a : Args) (s : State) (i j : Nat) : Prop
    extends Ready e i s where
  savedData : Saved e s.mem.read8
  frame : Frame e a m s.mem.read8
  count : u64At s.mem.read8 (low e+96) = len m a
  list : Filled m a s.mem.read8 j
  input : get s 19 = addr a.input
  seed : get s 20 = addr a.seed
  work : get s 23 = addr a.work
  cursor : get s 21 = addr (start m a+j)
  last : get s 22 = addr (stop m a)
  dest : get s 24 = addr (slot a j)

def metadata (e : Env) (a : Args) := [ev e 33,ev e 34 (wr (a.out+8) 8),ev e 35 (wr (a.out+16) 8),ev e 36]

theorem writeHeaders (l : Layout m a) (ha : admitted e m a) (h : Base e m a s 33)
    (first : get s 21 = addr (start m a)) (last : get s 22 = addr (stop m a)) (len : get s 12 = addr (width m a)) :
    ∃ t, Loop e m a t 37 0 ∧ Segment e s t (metadata e a) := by
  let s33 := s
  have h33 : Ready e 33 s33 := h.toReady
  have small := requiredFits l.entry l.valid
  obtain ⟨s34,h34,p33,x33,r33,m33⟩ := register ha h33 (by decide)
    (op := movZ 13 24) rfl rfl rfl 13 (by decide) (addr 24) (movZStep _ _ _ _) [] (Event.mk.injEq .. |>.mpr ⟨h33.pc,h33.sp,rfl,rfl⟩)

  have sv34 : Saved e s34.mem.read8 := by rw [m33];exact h.savedRegs
  have fr34 : Frame e a m s34.mem.read8 := by rw [m33];exact fun q _ ns => h.mem q ns
  have loc34 : get s34 5 + 8#64 = addr (a.out+8) := by
    rw [r33 _ (by decide) (by decide),show get s33 5 = _ from h.out];exact (BitVec.ofNat_add _ 8).symm
  have fit34 : Fits (a.out+8) 8 := l.outFit (by omega)
  have out34 (q) (hq : Within (a.out+8) 8 q) := l.outRange (by omega : 8+8 ≤ 24+8*width m a) hq
  obtain ⟨s35,h35,p34,w34,sv35,fr35,r34⟩ := saveOutput ha h34 (by decide)
    fit34 out34 (x := 24) (by omega) (store 13 5 8#64) rfl rfl rfl (by
      rw [storeStep _ _ _ _ _ (loc34.symm ▸ outWrite ha h34 fit34 out34),loc34,
        ite_eq_right (by decide : ¬(13 : Nat) = 31),x33])
    (Event.mk.injEq .. |>.mpr ⟨h34.pc,h34.sp,congrArg (fun q => [DataAccess.mk true q 8]) loc34,rfl⟩)
    sv34 fr34
  have loc35 : get s35 5 + 16#64 = addr (a.out+16) := by
    rw [r34,r33 _ (by decide) (by decide),show get s33 5 = _ from h.out];exact (BitVec.ofNat_add _ 16).symm
  have fit35 : Fits (a.out+16) 8 := l.outFit (by omega)
  have out35 (q) (hq : Within (a.out+16) 8 q) := l.outRange (by omega : 16+8 ≤ 24+8*width m a) hq
  obtain ⟨s36,h36,p35,w35,sv36,fr36,r35⟩ := saveOutput ha h35 (by decide)
    fit35 out35 (x := width m a) (by omega) (store 12 5 16#64) rfl rfl rfl (by
      rw [storeStep _ _ _ _ _ (loc35.symm ▸ outWrite ha h35 fit35 out35),loc35,
        ite_eq_right (by decide : ¬(12 : Nat) = 31),r34,r33 _ (by decide) (by decide),show get s33 12 = _ from len])
    (Event.mk.injEq .. |>.mpr ⟨h35.pc,h35.sp,congrArg (fun q => [DataAccess.mk true q 8]) loc35,rfl⟩)
    sv35 fr35
  obtain ⟨s37,h37,p36,x36,r36,m36⟩ := register ha h36 (by decide)
    (op := immOp .ADD 24 5 24) rfl rfl rfl 24 (by decide) (addr (slot a 0)) (by
      rw [ForkDataRoot.addImm,r35,r34,r33 _ (by decide) (by decide),show get s33 5 = _ from h.out]
      exact congrArg (fun v => (put s36 24 v).advancePC) (BitVec.ofNat_add a.out 24).symm) [] (Event.mk.injEq .. |>.mpr ⟨h36.pc,h36.sp,rfl,rfl⟩)
  have c : u64At s36.mem.read8 (low e+96) = Lantern.Reference.ComputeCommittee.len m a := by
    refine (wordEq (localFit ha (by decide)) ?_).trans h.count
    intro q hq
    have no := (ha.2.stackApart q (localByte ha (by decide) hq)).2.2
    rw [w35.frame q (fun u => no (out35 q u)),w34.frame q (fun u => no (out34 q u)),m33]
  have list := beginList l (b := s34.mem.read8) (by
    rw [m33];exact fun q rd => h.mem q (fun sk => (ha.2.stackApart q sk).2.1 rd)) w34 w35
  refine ⟨_,⟨h37,by rw [m36];exact sv36,by rw [m36];exact fr36,by rw [m36];exact c,
    by rw [m36];exact list,?_,?_,?_,?_,?_,x36⟩,(((p33.join p34).join p35).join p36)⟩
  · rw [r36 _ (by decide) (by decide),r35,r34,r33 _ (by decide) (by decide)];exact h.input
  · rw [r36 _ (by decide) (by decide),r35,r34,r33 _ (by decide) (by decide)];exact h.seed
  · rw [r36 _ (by decide) (by decide),r35,r34,r33 _ (by decide) (by decide)];exact h.work
  · rw [r36 _ (by decide) (by decide),r35,r34,r33 _ (by decide) (by decide)];exact first
  · rw [r36 _ (by decide) (by decide),r35,r34,r33 _ (by decide) (by decide)];exact last

end Lantern.ARM64.ComputeCommittee
