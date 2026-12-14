import LanternProofs.RISCV64.lantern_committee_cache_init.Header

namespace Lantern.RISCV64.lantern_committee_cache_init

open LeanRV64D LeanRV64D.Functions
open Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64 Lantern.Reference Lantern.Reference.CommitteeCacheInit
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers Lantern.Proofs.RISCV64.SailData
open lantern_committee_cache_size (pcAdd)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

def markerEvents (e : Env) (a : Args) (n i : Nat) : List Event :=
  let d := overflowOffset a.preset
  let sp := frameSP e
  [⟨e.base + addr (d + 42), sp, [⟨true, addr (cursor a n i), 8⟩], none⟩,
   ⟨e.base + addr (d + 46), sp, [], none⟩,
   ⟨e.base + addr (d + 48), sp, [], none⟩,
   ⟨e.base + addr (d + 50), sp, [], none⟩]

def marksEvents (e : Env) (a : Args) (n i : Nat) : Nat → List Event
  | 0 => []
  | k+1 => markerEvents e a n i ++ marksEvents e a n (i+1) k

def marksMem (mem : Lantern.Reference.Memory) (a : Args) (n i : Nat) : Nat → Lantern.Reference.Memory
  | 0 => mem
  | k+1 => marksMem (writeWord mem (cursor a n i) 0) a n (i+1) k

structure MarkerState (e : Env) (m : Lantern.Reference.Memory) (a : Args) (off i counter : Nat) where
  p : Point e a off
  sys : SystemRegistersAgree e.sail p.sail
  sp : p.s.reg 2#5 = frameSP e
  cursor : p.s.reg 28#5 = addr (lantern_committee_cache_init.cursor a (count m a) i)
  stride : p.s.reg 6#5 = addr (CommitteeCacheInit.stride (count m a))
  remains : p.s.reg 7#5 = addr counter
  kept : PreservesKept e p.s

structure Marker (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i remaining : Nat)
    (start : MarkerState e m a (overflowOffset a.preset + 42) i (remaining + 1)) where
  out : MarkerState e m a (overflowOffset a.preset + if remaining = 0 then 54 else 42) (i+1) remaining
  mem : out.p.s.mem = writeWord start.p.s.mem (cursor a (count m a) i) 0
  walk : ∀ {fm : SailMachine} {fs : CPU} {es : List Event},
    SailWalk out.p.sail out.p.s fm fs es →
    SailWalk start.p.sail start.p.s fm fs (markerEvents e a (count m a) i ++ es)

private theorem subOne (k : Nat) : addr (k + 1) + (0x3f#6).signExtend 64 = addr k := by
  change addr (k + 1) + (-1#64) = addr k
  change BitVec.ofNat 64 (k + 1) + (-1#64) = BitVec.ofNat 64 k
  rw [BitVec.ofNat_add]
  change addr k + 1#64 + (-1#64) = addr k
  rw [BitVec.add_assoc]
  simp

theorem replayMarker (e : Env) (m : Lantern.Reference.Memory) (a : Args) (ha : admitted e m a)
    (he : entry m a) (hc : required m a ≤ a.extent) (i remaining : Nat) (hi : i + (remaining + 1) = 4)
    (start : MarkerState e m a (overflowOffset a.preset + 42) i (remaining + 1)) :
    Nonempty (Marker e m a i remaining start) := by
  let d := overflowOffset a.preset
  let n := count m a
  let p0 := start.p
  have placed := ha.2.2.2.1
  have align := ha.2.2.2.2.2.1
  have putAt : p0.s.reg 28#5 + (0#12).signExtend 64 = addr (cursor a n i) := by
    change p0.s.reg 28#5 + 0#64 = _
    rw [BitVec.add_zero]
    exact start.cursor
  have hw := markerMember a n i (by omega)
  obtain ⟨t1⟩ := storeStep ha he hc p0 20 0x000e3023#32 0#5 28#5 0#12
    (by cases hp : a.preset <;> simp [hp, d, overflowOffset] <;> decide) (by cases a.preset <;> rfl) (by cases hp : a.preset <;> simp [hp, d, overflowOffset] <;> decide)
    putAt (by simp [CPU.reg]) hw
  have w1 := (writableWord m a ha he hc _ _ hw).2.2.2
  let p1 := t1.point ha w1
  have r1 (q : Reg) : p1.s.reg q = p0.s.reg q := by change t1.t.view.reg q = _; rw [t1.step]; rfl
  obtain ⟨t2⟩ := stepHalf p1.board p1.agree placed align p1.code p1.pc 21 0x9e1a#16 iAdvance
    (by cases hp : a.preset <;> simp [hp, d, overflowOffset] <;> decide) (by cases a.preset <;> rfl) (by cases hp : a.preset <;> simp [hp, d, overflowOffset] <;> decide)
    (retireCAdd p1.agree p1.board 28#5 6#5)
  let z2 : RegStep p1 iAdvance 2 28#5 (p1.s.reg 28#5 + p1.s.reg 6#5) := ⟨t2, t2.viewEq⟩
  let p2 := z2.point
  obtain ⟨t3⟩ := stepHalf p2.board p2.agree placed align p2.code p2.pc 22 0x13fd#16 iDecrease
    (by cases hp : a.preset <;> simp [hp, d, overflowOffset] <;> decide) (by cases a.preset <;> rfl) (by cases hp : a.preset <;> simp [hp, d, overflowOffset] <;> decide)
    (retireCAddi p2.agree p2.board 7#5 0x3f#6)
  let z3 : RegStep p2 iDecrease 2 7#5 (p2.s.reg 7#5 + (0x3f#6).signExtend 64) := ⟨t3, t3.viewEq⟩
  let p3 := z3.point
  have hbit : p3.s.pc.toNat % 2 = 0 := by
    rw [p3.pc]
    exact pcEven placed align (by cases hp : a.preset <;> simp [hp, d, overflowOffset] <;> decide) (by cases hp : a.preset <;> simp [hp, d, overflowOffset] <;> decide)
  obtain ⟨t4⟩ := stepWord p3.board p3.agree placed align p3.code p3.pc 23 0xfe039ce3#32 iNext
    (by cases hp : a.preset <;> simp [hp, d, overflowOffset] <;> decide) (by cases a.preset <;> rfl) (by cases hp : a.preset <;> simp [hp, d, overflowOffset] <;> decide)
    (retireBne p3.agree p3.board 7#5 0#5 (-8#13) (by decide) hbit)
  have remains : p3.s.reg 7#5 = addr remaining := by
    rw [z3.reg (by decide), z2.other _ (by decide), r1, start.remains]
    exact subOne remaining
  have hcompare : p3.s.reg 7#5 ≠ p3.s.reg 0#5 ↔ remaining ≠ 0 := by
    rw [remains, show p3.s.reg 0#5 = 0#64 by simp [CPU.reg]]
    constructor
    · intro h hzero
      exact h (hzero ▸ rfl)
    · intro h hz
      have hn := congrArg BitVec.toNat hz
      have heven : remaining < 2^64 := by omega
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt heven, BitVec.toNat_zero] at hn
      exact h hn
  have changePCReg (s : CPU) (pc : Addr) (reg : Reg) : ({s with pc := pc} : CPU).reg reg = s.reg reg := rfl
  have advanceReg (s : CPU) (reg : Reg) : (cpuAdvance s 4).reg reg = s.reg reg := rfl
  have reg4 (q : Reg) : t4.view.reg q = p3.s.reg q := by
    rw [t4.viewEq]
    change (if p3.s.reg 7#5 ≠ p3.s.reg 0#5 then
      {p3.s with pc := p3.s.pc + (-8#64)} else cpuAdvance p3.s 4).reg q = _
    by_cases h : p3.s.reg 7#5 ≠ p3.s.reg 0#5
    · rw [ite_eq_left h]
      exact changePCReg p3.s (p3.s.pc + (-8#64)) q
    · rw [ite_eq_right h]
      exact advanceReg p3.s q
  have mem4 : t4.view.mem = p3.s.mem := by
    rw [t4.viewEq]
    change (if p3.s.reg 7#5 ≠ p3.s.reg 0#5 then
      {p3.s with pc := p3.s.pc + (-8#64)} else cpuAdvance p3.s 4).mem = _
    by_cases h : p3.s.reg 7#5 ≠ p3.s.reg 0#5
    · rw [ite_eq_left h] <;> rfl
    · rw [ite_eq_right h] <;> rfl
  have pc4 : t4.view.pc = e.base + addr (d + if remaining = 0 then 54 else 42) := by
    rw [t4.viewEq]
    change (if p3.s.reg 7#5 ≠ p3.s.reg 0#5 then
      {p3.s with pc := p3.s.pc + (-8#64)} else cpuAdvance p3.s 4).pc = _
    by_cases hz : remaining = 0
    · rw [ite_eq_left hz, ite_eq_right (fun h => hcompare.mp h hz)]
      exact pcAdd p3.pc (delta := 4)
    · rw [ite_eq_right hz, ite_eq_left (hcompare.mpr hz)]
      change p3.s.pc + (-8#64) = _
      rw [p3.pc, BitVec.add_assoc]
      have disp : addr (d + 50) + (-8#64) = addr (d + 42) := by
        cases hp : a.preset <;> simp [hp, d, overflowOffset] <;> decide
      rw [disp]
  let p4 : Point e a (d + if remaining = 0 then 54 else 42) :=
    ⟨t4.next, t4.view, t4.board, t4.agree, mem4.symm ▸ p3.code, pc4⟩
  have sp0 : p0.s.reg 2#5 = frameSP e := start.sp
  have sp1 : p1.s.reg 2#5 = frameSP e := (r1 _).trans sp0
  have sp2 : p2.s.reg 2#5 = frameSP e := (z2.other _ (by decide)).trans sp1
  have sp3 : p3.s.reg 2#5 = frameSP e := (z3.other _ (by decide)).trans sp2
  have hmem : p4.s.mem = writeWord start.p.s.mem (cursor a n i) 0 := by
    change t4.view.mem = _
    rw [mem4, z3.mem, z2.mem]
    exact t1.mem
  have hcur : p4.s.reg 28#5 = addr (cursor a n (i+1)) := by
    change t4.view.reg 28#5 = _
    rw [reg4, z3.other _ (by decide), z2.reg (by decide), r1, r1, start.cursor, start.stride]
    exact cursorAdd a n i
  have hd : p4.s.reg 6#5 = addr (stride n) := by
    change t4.view.reg 6#5 = _
    rw [reg4, z3.other _ (by decide), z2.other _ (by decide), r1]
    exact start.stride
  have acts : [event p0.s iMarker, event p1.s iAdvance, event p2.s iDecrease, event p3.s iNext] =
      markerEvents e a n i := by
    have h0 := p0.pc
    have h1 := p1.pc
    have h2 := p2.pc
    have h3 := p3.pc
    simp only [markerEvents, event, accesses, lantern_committee_cache_size.accesses, h0, h1, h2, h3,
      sp0, sp1, sp2, sp3, putAt]
  have keep : PreservesKept e p4.s := by
    intro r h2 h5 h6 h7 h10 h28
    change t4.view.reg r = _
    rw [reg4, z3.other _ h7, z2.other _ h28, r1]
    exact start.kept r h2 h5 h6 h7 h10 h28
  have sys := (((start.sys.trans t1.t.system).trans t2.system).trans t3.system).trans t4.system
  refine ⟨⟨⟨p4, sys, (reg4 _).trans sp3, hcur, hd, (reg4 _).trans remains, keep⟩, hmem, ?_⟩⟩
  intro fm fs es tail
  rw [← acts]
  exact t1.t.chain rfl (t2.chain rfl (t3.chain rfl (t4.chain rfl tail)))

structure Markers (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (start : MarkerState e m a (overflowOffset a.preset + 42) 0 4) where
  out : MarkerState e m a (overflowOffset a.preset + 54) 4 0
  mem : out.p.s.mem = marksMem start.p.s.mem a (count m a) 0 4
  walk : ∀ {fm : SailMachine} {fs : CPU} {es : List Event},
    SailWalk out.p.sail out.p.s fm fs es →
    SailWalk start.p.sail start.p.s fm fs (marksEvents e a (count m a) 0 4 ++ es)

theorem replayMarkers (e : Env) (m : Lantern.Reference.Memory) (a : Args) (ha : admitted e m a)
    (he : entry m a) (hc : required m a ≤ a.extent)
    (start : MarkerState e m a (overflowOffset a.preset + 42) 0 4) :
    Nonempty (Markers e m a start) := by
  obtain ⟨a0⟩ := replayMarker e m a ha he hc 0 3 (by decide) start
  obtain ⟨a1⟩ := replayMarker e m a ha he hc 1 2 (by decide) a0.out
  obtain ⟨a2⟩ := replayMarker e m a ha he hc 2 1 (by decide) a1.out
  obtain ⟨a3⟩ := replayMarker e m a ha he hc 3 0 (by decide) a2.out
  refine ⟨⟨a3.out, ?_, ?_⟩⟩
  · change a3.out.p.s.mem = marksMem start.p.s.mem a (count m a) 0 4
    rw [a3.mem, a2.mem, a1.mem, a0.mem]
    rfl
  · intro fm fs es tail
    simpa only [marksEvents, List.append_nil, List.append_assoc] using
      a0.walk (a1.walk (a2.walk (a3.walk tail)))

end Lantern.RISCV64.lantern_committee_cache_init
