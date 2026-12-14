import LanternProofs.RISCV64.lantern_committee_cache_init.Body

namespace Lantern.RISCV64.lantern_committee_cache_init

open LeanRV64D LeanRV64D.Functions
open Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64 Lantern.Reference Lantern.Reference.CommitteeCacheInit
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

def headerMem (mem : Lantern.Reference.Memory) (a : Args) (n : Nat) : Lantern.Reference.Memory :=
  writeWord (writeWord mem (a.cache + 8) n) (a.cache + 16) 0

def headerEvents (e : Env) (a : Args) : List Event :=
  let d := overflowOffset a.preset
  let sp := frameSP e
  [⟨e.base + addr (d + 20), sp, [⟨true, addr (a.cache + 8), 8⟩], none⟩,
   ⟨e.base + addr (d + 24), sp, [⟨true, addr (a.cache + 16), 8⟩], none⟩,
   ⟨e.base + addr (d + 28), sp, [], none⟩,
   ⟨e.base + addr (d + 32), sp, [], none⟩,
   ⟨e.base + addr (d + 36), sp, [], none⟩,
   ⟨e.base + addr (d + 40), sp, [], none⟩]

structure Header (e : Env) (m : Lantern.Reference.Memory) (a : Args) (before : Prefix e m a)
    (cap : Capacity e m a before) where
  point : Point e a (overflowOffset a.preset + 42)
  sys : SystemRegistersAgree e.sail point.sail
  sp : point.s.reg 2#5 = frameSP e
  mem : point.s.mem = headerMem (frameMem e) a (count m a)
  cursor : point.s.reg 28#5 = addr (lantern_committee_cache_init.cursor a (count m a) 0)
  stride : point.s.reg 6#5 = addr (CommitteeCacheInit.stride (count m a))
  counter : point.s.reg 7#5 = 4#64
  kept : PreservesKept e point.s
  walk : ∀ {fm : SailMachine} {fs : CPU} {es : List Event},
    SailWalk point.sail point.s fm fs es → SailWalk cap.sail cap.s fm fs (headerEvents e a ++ es)

theorem replayHeader (e : Env) (m : Lantern.Reference.Memory) (a : Args) (ha : admitted e m a)
    (he : entry m a) (hc : required m a ≤ a.extent) (before : Prefix e m a) (cap : Capacity e m a before) :
    Nonempty (Header e m a before cap) := by
  let d := overflowOffset a.preset
  let n := count m a
  have placed := ha.2.2.2.1
  have align := ha.2.2.2.2.2.1
  have frLoad := frameLoaded ha.1 ha.2.2.2.2.2.2.1 placed ha.2.2.2.2.1
  let p0 : Point e a (d + 20) := ⟨cap.sail, cap.s, cap.board, cap.agree,
    cap.mem.symm ▸ frLoad, by simpa only [hc, ite_true] using cap.pc⟩
  have hw1 : (a.cache + 8, n) ∈ writes a n := by simp [writes]
  have hw2 : (a.cache + 16, 0) ∈ writes a n := by simp [writes]
  have putAt8 : p0.s.reg 11#5 + (8#12).signExtend 64 = addr (a.cache + 8) := by
    change cap.s.reg 11#5 + addr 8 = _
    rw [cap.output, ← BitVec.ofNat_add]
  obtain ⟨t1⟩ := storeStep ha he hc p0 14 0x0055b423#32 5#5 11#5 8#12
    (by cases hp : a.preset <;> simp [hp, d, overflowOffset] <;> decide) (by cases a.preset <;> rfl) (by cases hp : a.preset <;> simp [hp, d, overflowOffset] <;> decide)
    putAt8 cap.count hw1
  have w1 := (writableWord m a ha he hc _ _ hw1).2.2.2
  let p1 := t1.point ha w1
  have r1 (q : Reg) : p1.s.reg q = p0.s.reg q := by change t1.t.view.reg q = _; rw [t1.step]; rfl
  have putAt16 : p1.s.reg 11#5 + (16#12).signExtend 64 = addr (a.cache + 16) := by
    rw [r1]
    change cap.s.reg 11#5 + addr 16 = _
    rw [cap.output, ← BitVec.ofNat_add]
  obtain ⟨t2⟩ := storeStep ha he hc p1 15 0x0005b823#32 0#5 11#5 16#12
    (by cases hp : a.preset <;> simp [hp, d, overflowOffset] <;> decide) (by cases a.preset <;> rfl) (by cases hp : a.preset <;> simp [hp, d, overflowOffset] <;> decide)
    putAt16 (by simp [CPU.reg]) hw2
  have w2 := (writableWord m a ha he hc _ _ hw2).2.2.2
  let p2 := t2.point ha w2
  have r2 (q : Reg) : p2.s.reg q = p0.s.reg q := by
    change t2.t.view.reg q = _
    rw [t2.step]
    exact r1 q
  obtain ⟨t3⟩ := stepWord p2.board p2.agree placed align p2.code p2.pc 16 0x00329313#32 iScaleStride
    (by cases hp : a.preset <;> simp [hp, d, overflowOffset] <;> decide) (by cases a.preset <;> rfl) (by cases hp : a.preset <;> simp [hp, d, overflowOffset] <;> decide)
    (retireSll p2.agree p2.board 6#5 5#5 3#6)
  let z3 : RegStep p2 iScaleStride 4 6#5 (p2.s.reg 5#5 <<< (3 : Nat)) := ⟨t3, t3.viewEq⟩
  let p3 := z3.point
  obtain ⟨t4⟩ := stepWord p3.board p3.agree placed align p3.code p3.pc 17 0x09830313#32 iEntryStride
    (by cases hp : a.preset <;> simp [hp, d, overflowOffset] <;> decide) (by cases a.preset <;> rfl) (by cases hp : a.preset <;> simp [hp, d, overflowOffset] <;> decide)
    (retireAddi p3.agree p3.board 6#5 6#5 152#12)
  let z4 : RegStep p3 iEntryStride 4 6#5 (p3.s.reg 6#5 + 152#64) := ⟨t4, t4.viewEq⟩
  let p4 := z4.point
  obtain ⟨t5⟩ := stepWord p4.board p4.agree placed align p4.code p4.pc 18 0x01858e13#32 iEntryCursor
    (by cases hp : a.preset <;> simp [hp, d, overflowOffset] <;> decide) (by cases a.preset <;> rfl) (by cases hp : a.preset <;> simp [hp, d, overflowOffset] <;> decide)
    (retireAddi p4.agree p4.board 28#5 11#5 24#12)
  let z5 : RegStep p4 iEntryCursor 4 28#5 (p4.s.reg 11#5 + 24#64) := ⟨t5, t5.viewEq⟩
  let p5 := z5.point
  obtain ⟨t6⟩ := stepHalf p5.board p5.agree placed align p5.code p5.pc 19 0x4391#16 iEntryCount
    (by cases hp : a.preset <;> simp [hp, d, overflowOffset] <;> decide) (by cases a.preset <;> rfl) (by cases hp : a.preset <;> simp [hp, d, overflowOffset] <;> decide)
    (retireCLi p5.agree p5.board 7#5 4#6)
  let z6 : RegStep p5 iEntryCount 2 7#5 4#64 := ⟨t6, t6.viewEq⟩
  let p6 := z6.point
  have sp0 : p0.s.reg 2#5 = frameSP e := cap.sp
  have sp1 : p1.s.reg 2#5 = frameSP e := (r1 _).trans sp0
  have sp2 : p2.s.reg 2#5 = frameSP e := (r2 _).trans sp0
  have sp3 : p3.s.reg 2#5 = frameSP e := (z3.other _ (by decide)).trans sp2
  have sp4 : p4.s.reg 2#5 = frameSP e := (z4.other _ (by decide)).trans sp3
  have sp5 : p5.s.reg 2#5 = frameSP e := (z5.other _ (by decide)).trans sp4
  have sp6 : p6.s.reg 2#5 = frameSP e := (z6.other _ (by decide)).trans sp5
  have hmem : p6.s.mem = headerMem (frameMem e) a n := by
    rw [z6.mem, z5.mem, z4.mem, z3.mem]
    change t2.t.view.mem = _
    rw [t2.mem]
    change writeWord t1.t.view.mem _ _ = _
    rw [t1.mem]
    change writeWord (writeWord cap.s.mem _ _) _ _ = _
    rw [cap.mem]
    rfl
  have hcur : p6.s.reg 28#5 = addr (cursor a n 0) := by
    rw [z6.other _ (by decide), z5.reg (by decide), z4.other _ (by decide), z3.other _ (by decide), r2]
    change cap.s.reg 11#5 + addr 24 = _
    rw [cap.output, ← BitVec.ofNat_add]
    simp [cursor, validOffset, CommitteeCacheSize.cacheHeader]
  have hstride : p6.s.reg 6#5 = addr (stride n) := by
    rw [z6.other _ (by decide), z5.other _ (by decide), z4.reg (by decide), z3.reg (by decide), r2]
    change (cap.s.reg 5#5 <<< (3 : Nat)) + 152#64 = _
    rw [cap.count]
    exact shiftStride n (u64At_lt m a.validators)
  have acts : [event p0.s iStoreCount, event p1.s iStoreNext, event p2.s iScaleStride,
      event p3.s iEntryStride, event p4.s iEntryCursor, event p5.s iEntryCount] = headerEvents e a := by
    have h0 := p0.pc
    have h1 := p1.pc
    have h2 := p2.pc
    have h3 := p3.pc
    have h4 := p4.pc
    have h5 := p5.pc
    simp only [headerEvents, event, accesses, lantern_committee_cache_size.accesses, h0, h1, h2, h3, h4, h5,
      sp0, sp1, sp2, sp3, sp4, sp5, putAt8, putAt16]
    rfl
  refine ⟨⟨p6, ?_, sp6, hmem, hcur, hstride, z6.reg (by decide), ?_, ?_⟩⟩
  · exact (((((cap.system.trans t1.t.system).trans t2.t.system).trans t3.system).trans t4.system).trans t5.system).trans t6.system
  · intro r h2 h5 h6 h7 h10 h28
    rw [z6.other _ h7, z5.other _ h28, z4.other _ h6, z3.other _ h6, r2]
    exact cap.kept r h2 h5 h6 h7 h10 h28
  · intro fm fs es tail
    rw [← acts]
    exact t1.t.chain rfl (t2.t.chain rfl (t3.chain rfl (t4.chain rfl (t5.chain rfl (t6.chain rfl tail)))))

end Lantern.RISCV64.lantern_committee_cache_init
