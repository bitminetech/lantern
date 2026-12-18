import LanternProofs.ComputeCommitteeBounds
import LanternProofs.RISCV64.ComputeCommittee.Space

noncomputable section
namespace Lantern.Proofs.RISCV64.ComputeCommittee

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ComputeCommittee
open Lantern.Reference.ShuffledIndex (rounds roundBound prefixIndex prefixBound seedAt Seed inside rootExt)
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.RISCV64.lantern_sha256_short (shaOffset CodeLoaded shaAddress)

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


def Frame (e : Env) (a : Args) (m b : Reference.Memory) :=
  ∀ q, ¬Writable a q → ¬stack e q → b q = m q
open Lantern.Reference.ForkDataRoot (Wrote)
variable {x : Nat}

theorem storeOutput (ha : admitted e m a)
    (h : Ready e pr i u s) (even : i%2 = 0) (lim : i+4 < 308 ∧ i+4 ≠ 280 ∧ i ≠ 280) (lt : 0 < i)
    (d base : Reg) (off : BitVec 12) (wide : isRVC (half pr i) = false) (dec : Dec32 pr u i (sd d base off))
    (fit : Fits p 8) (al : p%8 = 0) (ptr : s.reg base + off.signExtend 64 = addr p)
    (out : ∀ q, Within p 8 q → Within a.out a.outBytes q)
    (val : s.reg d = addr x) (bound : x < 2^64) (save : Saved e s.mem) (frame : Frame e a m s.mem) :
    ∃ v t, Ready e pr (i+4) v t ∧ Segment e u s v t [rwEvent e i true p 8] ∧
      (∀ d, t.reg d = s.reg d) ∧ Wrote s.mem t.mem p 8 x ∧ Saved e t.mem ∧ Frame e a m t.mem := by
  have can (q : Addr) (z : Within p 8 q) : ramWindowPred q 1 = true := by
    rw [← ha.1.read];exact (ha.2.writePerm q (out q z)).1
  obtain ⟨win,align,_⟩ := span fit can (by decide) al ptr
  have rt : Retired u s (sd d base off) :=
    lantern_validator_room.retire_store_8 _ _ h.agree h.board 4 d base off win align
  let c := store64Mem s.mem (addr p) (s.reg d)
  have eq : effect s (sd d base off) = {cpuAdvance s 4 with mem := c} := by
    change {cpuAdvance s 4 with mem := store64Mem s.mem (s.reg base + off.signExtend 64) (s.reg d)} = _
    rw [ptr]
  have wr : Wrote s.mem c p 8 x := by
    have value : (s.reg d).toNat = x := by rw [val,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound]
    exact ⟨(u64At_store64Mem _ _ _ fit).trans value,store64Mem_outside _ _ _ fit⟩
  obtain ⟨v,t,ht,path,regs,w⟩ := putWord ha h even lim lt _
    wide dec rt rfl eq (fun q hq => ha.2.dataApart q (out q hq)) wr
    (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun q => [DataAccess.mk true q 8]) ptr,rfl⟩)
  refine ⟨v,t,ht,path,regs,w,save.keep ha (by decide) ?_,?_⟩
  · intro q hq
    exact w.frame q fun ho =>
      (ha.2.stackApart _ (localByte ha (i := 32) (n := 88) (by decide) hq)).2.2 (out q ho)
  · intro q nw ns;exact (w.frame q fun ho => nw (out q ho)).trans (frame q nw ns)


structure Loop (e : Env) (m : Reference.Memory) (a : Args) (u : SailMachine) (s : CPU) (i j : Nat) : Prop
    extends Ready e a.preset i u s where
  savedData : Saved e s.mem
  frame : Frame e a m s.mem
  held : Held e s
  count : u64At s.mem (low e) = len m a
  list : Filled m a s.mem j
  input : s.reg 9 = addr a.input
  seed : s.reg 18 = addr a.seed
  work : s.reg 21 = addr a.work
  cursor : s.reg 19 = addr (Lantern.Reference.ComputeCommittee.start m a+j)
  last : s.reg 20 = addr (stop m a)
  dest : s.reg 22 = addr (Lantern.Reference.ComputeCommittee.slot a j)

def metadata (e : Env) (a : Args) :=
  [quiet e 140,rwEvent e 144 true (a.out+8) 8,rwEvent e 148 true (a.out+16) 8,quiet e 152]

theorem writeHeaders (l : Layout m a) (ha : admitted e m a) (h : Base e m a u s 140)
    (first : s.reg 19 = addr (Lantern.Reference.ComputeCommittee.start m a))
    (last : s.reg 20 = addr (stop m a)) (sz : s.reg 28 = addr (width m a)) :
    ∃ v t, Loop e m a v t 156 0 ∧ Segment e u s v t (metadata e a) := by
  let s140 := s
  have h140 : Ready e a.preset 140 u s140 := h.toReady
  have small := requiredFits l.entry l.valid
  obtain ⟨u144,s144,h144,w140,z140⟩ := writeReg h140 (by decide) (by decide) (addi 29 0 24) (by cases a.preset <;> decide) (decode140 a.preset _ h140.board)
    (lantern_store_size.retireAddi _ _ h140.agree h140.board 29 0 24) rfl 29 (by decide) ((24#64)) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h140.pc,h140.sp,rfl,rfl⟩)

  have sv144 : Saved e s144.mem := by rw [z140.mem];exact h.saved
  have fr144 : Frame e a m s144.mem := by rw [z140.mem];exact fun q _ ns => h.original q ns
  have out144 (q) (hq : Within (a.out+8) 8 q) := l.outRange (by omega : 8+8 ≤ 24+8*width m a) hq
  obtain ⟨u148,s148,h148,w144,r144,wr144,sv148,fr148⟩ := storeOutput ha h144 (by decide) (by decide) (by decide)
    29 15 8 (by cases a.preset <;> decide) (decode144 a.preset _ h144.board)
    (l.outFit (i := 8) (by omega)) (by have := l.entry.outAlign;omega)
    (by rw [z140.other _ (by decide),show s140.reg 15 = _ from h.out];exact (BitVec.ofNat_add _ 8).symm)
    out144 (x := 24) (by rw [z140.value]) (by omega) sv144 fr144
  have out148 (q) (hq : Within (a.out+16) 8 q) := l.outRange (by omega : 16+8 ≤ 24+8*width m a) hq
  obtain ⟨u152,s152,h152,w148,r148,wr148,sv152,fr152⟩ := storeOutput ha h148 (by decide) (by decide) (by decide)
    28 15 16 (by cases a.preset <;> decide) (decode148 a.preset _ h148.board)
    (l.outFit (i := 16) (by omega)) (by have := l.entry.outAlign;omega)
    (by rw [r144,z140.other _ (by decide),show s140.reg 15 = _ from h.out];exact (BitVec.ofNat_add _ 16).symm)
    out148 (x := width m a) (by rw [r144,z140.other _ (by decide)];exact sz) (by omega) sv148 fr148
  obtain ⟨u156,s156,h156,w152,z152⟩ := writeReg h152 (by decide) (by decide) (addi 22 15 24) (by cases a.preset <;> decide) (decode152 a.preset _ h152.board)
    (lantern_store_size.retireAddi _ _ h152.agree h152.board 22 15 24) rfl 22 (by decide) (s152.reg 15 + (24#64)) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h152.pc,h152.sp,rfl,rfl⟩)
  have c : u64At s152.mem (low e) = len m a := by
    refine (wordEq (localFit ha (i := 0) (by decide)) ?_).trans h.count
    intro q hq
    have no := (ha.2.stackApart q (localByte ha (i := 0) (n := 8) (by decide) hq)).2.2
    rw [wr148.frame q (fun z => no (out148 q z)),wr144.frame q (fun z => no (out144 q z)),z140.mem]
  have list := beginList l (b := s144.mem) (by
    rw [z140.mem];exact fun q rd => h.original q (fun sk => (ha.2.stackApart q sk).2.1 rd)) wr144 wr148
  have held : Held e s152 := fun k hk => (r148 k).trans ((r144 k).trans ((h.held.put z140 (by decide)) k hk))
  refine ⟨_,_,⟨h156,by rw [z152.mem];exact sv152,by rw [z152.mem];exact fr152,held.put z152 (by decide),
    by rw [z152.mem];exact c,by rw [z152.mem];exact list,?_,?_,?_,?_,?_,?_⟩,(((w140.join w144).join w148).join w152)⟩
  · rw [z152.other _ (by decide),r148 _,r144 _,z140.other _ (by decide)];exact h.input
  · rw [z152.other _ (by decide),r148 _,r144 _,z140.other _ (by decide)];exact h.seed
  · rw [z152.other _ (by decide),r148 _,r144 _,z140.other _ (by decide)];exact h.work
  · rw [z152.other _ (by decide),r148 _,r144 _,z140.other _ (by decide)];exact first
  · rw [z152.other _ (by decide),r148 _,r144 _,z140.other _ (by decide)];exact last
  · rw [z152.value,r148,r144,z140.other _ (by decide),show s140.reg 15 = _ from h.out]
    exact (BitVec.ofNat_add a.out 24).symm

end Lantern.Proofs.RISCV64.ComputeCommittee
