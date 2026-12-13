import LanternProofs.RISCV64.lantern_committee_cache_init.Prefix

namespace Lantern.RISCV64.lantern_committee_cache_init

open LeanRV64D LeanRV64D.Functions
open Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64 Lantern.Reference Lantern.Reference.CommitteeCacheInit
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem
open lantern_committee_cache_size (pcAdd sizeWord)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

def capacityEvents (e : Env) (a : Args) : List Event :=
  let d := overflowOffset a.preset
  let sp := frameSP e
  [⟨e.base + addr (d + 4), sp, [], none⟩,
   ⟨e.base + addr (d + 8), sp, [], none⟩,
   ⟨e.base + addr (d + 10), sp, [⟨false, addr a.cache, 8⟩], none⟩,
   ⟨e.base + addr (d + 14), sp, [], none⟩,
   ⟨e.base + addr (d + 16), sp, [], none⟩]

abbrev PreservesKept (e : Env) (s : CPU) :=
  ∀ q : Reg, q ≠ 2#5 → q ≠ 5#5 → q ≠ 6#5 → q ≠ 7#5 → q ≠ 10#5 → q ≠ 28#5 →
    s.reg q = e.cpu.reg q

structure Capacity (e : Env) (m : Memory) (a : Args) (before : Prefix e m a) where
  sail : SailMachine
  s : CPU
  board : ScalarBoard sail
  agree : StateAgrees ramWindowPred sail s
  system : SystemRegistersAgree e.sail sail
  pc : s.pc = e.base + addr (overflowOffset a.preset + if required m a ≤ a.extent then 20 else 56)
  sp : s.reg 2#5 = frameSP e
  mem : s.mem = frameMem e
  count : s.reg 5#5 = addr (count m a)
  output : s.reg 11#5 = addr a.cache
  status : s.reg 10#5 = 1#64
  kept : PreservesKept e s
  walk : ∀ {fm : SailMachine} {fs : CPU} {es : List Event},
    SailWalk sail s fm fs es → SailWalk before.sail before.s fm fs (capacityEvents e a ++ es)

theorem cacheFits (m : Memory) (a : Args) (he : entry m a) : Fits a.cache 8 := by
  have h0 := he.2.2.2.1
  have h1 := he.2.2.2.2.1
  unfold Fits at *
  omega

theorem lengthFits (m : Memory) (a : Args) (he : entry m a) : a.extent < 2^64 := by
  exact he.2.2.2.2.2.2 ▸ u64At_lt m a.cache

theorem addressAligned {b : Nat} (hf : Fits b 8) (ha : b % 8 = 0) : (addr b).toNat % 8 = 0 := by
  unfold Fits at hf
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show b < 2^64 by omega)]
  exact ha

theorem headerValue (e : Env) (m : Memory) (a : Args) (ha : admitted e m a) (he : entry m a) :
    read64Mem (frameMem e) (addr a.cache) = addr a.extent := by
  have hf := cacheFits m a he
  rw [read64Mem_eq_ofNat_u64At _ _ hf, ← he.2.2.2.2.2.2]
  congr 1
  apply SaturatingSub.u64At_of_sameBytes
  intro i hi
  have hw : Within a.cache 8 (addr (a.cache + i)) := by
    change Within a.cache 8 (BitVec.ofNat 64 (a.cache + i))
    rw [BitVec.ofNat_add]
    exact fitWord hf hi
  exact (frameOutside ha.1 _ (fun hs => (ha.1.stackApart _ hs).2.1 (Or.inr hw))).trans (ha.1.memory _)

theorem replayCapacity (e : Env) (m : Memory) (a : Args) (ha : admitted e m a) (he : entry m a)
    (before : Prefix e m a) (hf : ok m a) : Nonempty (Capacity e m a before) := by
  have hm := ha
  obtain ⟨adm, _, _, placed, loaded, alignment, text, _, _, outputRam⟩ := hm
  have savedLoad := frameLoaded adm text placed loaded
  let d := overflowOffset a.preset
  let n := count m a
  let s0 := before.s
  have pc0 : s0.pc = e.base + addr (d + 4) := by simpa only [hf, ite_true] using before.pc
  obtain ⟨t1⟩ := stepWord before.board before.agrees placed alignment (before.mem.symm ▸ savedLoad) pc0
    9 0x00529393#32 iScale (by cases hp : a.preset <;> simp [hp, d, overflowOffset] <;> decide) (by cases a.preset <;> rfl)
    (by cases hp : a.preset <;> simp [hp, d, overflowOffset] <;> decide) (retireSll before.agrees before.board 7#5 5#5 5#6)
  let s1 := t1.view
  have view1 : s1 = cpuStep s0 iScale := t1.viewEq
  have pc1 : s1.pc = e.base + addr (d + 8) := by
    rw [view1]
    exact pcAdd pc0 (delta := 4)
  have mem1 : s1.mem = frameMem e := by rw [view1]; exact before.mem
  have reg1 (r : Reg) (hr : r ≠ 7#5) : s1.reg r = s0.reg r := by
    rw [view1]
    exact regPutOther (cpuAdvance s0 4) _ _ _ hr
  have scale1 : s1.reg 7#5 = addr n <<< (5 : Nat) := by
    rw [view1]
    exact (regPutSame (cpuAdvance s0 4) 7#5 _ (by decide)).trans
      (congrArg (fun v : Addr => v <<< (5 : Nat)) before.count)
  obtain ⟨t2⟩ := stepHalf t1.board t1.agree placed alignment (mem1.symm ▸ savedLoad) pc1
    10 0x939a#16 iAdd (by cases hp : a.preset <;> simp [hp, d, overflowOffset] <;> decide) (by cases a.preset <;> rfl)
    (by cases hp : a.preset <;> simp [hp, d, overflowOffset] <;> decide) (retireCAdd t1.agree t1.board 7#5 6#5)
  let s2 := t2.view
  have view2 : s2 = cpuStep s1 iAdd := t2.viewEq
  have pc2 : s2.pc = e.base + addr (d + 10) := by
    rw [view2]
    exact pcAdd pc1 (delta := 2)
  have mem2 : s2.mem = frameMem e := by rw [view2]; exact mem1
  have reg2 (r : Reg) (hr : r ≠ 7#5) : s2.reg r = s0.reg r := by
    rw [view2]
    exact (regPutOther (cpuAdvance s1 2) _ _ _ hr).trans (reg1 r hr)
  have required2 : s2.reg 7#5 = addr (required m a) := by
    rw [view2]
    calc (cpuStep s1 iAdd).reg 7#5 = s1.reg 7#5 + s1.reg 6#5 :=
      regPutSame (cpuAdvance s1 2) 7#5 _ (by decide)
    _ = addr (required m a) := by
      rw [scale1, reg1 _ (by decide), before.fixedSize]
      exact sizeWord a.preset n (u64At_lt m a.validators)
  have output2 : s2.reg 11#5 = addr a.cache := (reg2 11#5 (by decide)).trans before.outArg
  have cache8 : RAMWindow (addr a.cache) 8 := by
    have h := outputRam.offset (k := 0) (size := 8) he.2.2.2.1
    change RAMWindow (addr a.cache + 0#64) 8 at h
    rwa [show addr a.cache + 0#64 = addr a.cache by bv_omega] at h
  have ra2 : RAMWindow (s2.reg 11#5) 8 := output2.symm ▸ cache8
  have al : (s2.reg 11#5).toNat % 8 = 0 :=
    output2.symm ▸ addressAligned (cacheFits m a he) he.2.2.1
  obtain ⟨t3⟩ := stepWord t2.board t2.agree placed alignment (mem2.symm ▸ savedLoad) pc2
    11 0x0005be03#32 iLoadExtent (by cases hp : a.preset <;> simp [hp, d, overflowOffset] <;> decide) (by cases a.preset <;> rfl)
    (by cases hp : a.preset <;> simp [hp, d, overflowOffset] <;> decide) (retireLoad t2.board t2.agree 11#5 28#5 ra2 al)
  let s3 := t3.view
  have view3 : s3 = cpuStep s2 iLoadExtent := t3.viewEq
  have pc3 : s3.pc = e.base + addr (d + 14) := by
    rw [view3]
    exact pcAdd pc2 (delta := 4)
  have mem3 : s3.mem = frameMem e := by rw [view3]; exact mem2
  have reg3 (r : Reg) (hr : r ≠ 28#5) : s3.reg r = s2.reg r := by
    rw [view3]
    exact regPutOther (cpuAdvance s2 4) _ _ _ hr
  have extent3 : s3.reg 28#5 = addr a.extent := by
    rw [view3]
    calc (cpuStep s2 iLoadExtent).reg 28#5 = read64Mem s2.mem (s2.reg 11#5 + 0#64) :=
      regPutSame (cpuAdvance s2 4) 28#5 _ (by decide)
    _ = addr a.extent := by rw [BitVec.add_zero, output2, mem2, headerValue e m a ha he]
  obtain ⟨t4⟩ := stepHalf t3.board t3.agree placed alignment (mem3.symm ▸ savedLoad) pc3
    12 0x4505#16 iSmall (by cases hp : a.preset <;> simp [hp, d, overflowOffset] <;> decide) (by cases a.preset <;> rfl)
    (by cases hp : a.preset <;> simp [hp, d, overflowOffset] <;> decide) (retireCLi t3.agree t3.board 10#5 1#6)
  let s4 := t4.view
  have view4 : s4 = cpuStep s3 iSmall := t4.viewEq
  have pc4 : s4.pc = e.base + addr (d + 16) := by
    rw [view4]
    exact pcAdd pc3 (delta := 2)
  have mem4 : s4.mem = frameMem e := by rw [view4]; exact mem3
  have reg4 (r : Reg) (hr : r ≠ 10#5) : s4.reg r = s3.reg r := by
    rw [view4]
    exact regPutOther (cpuAdvance s3 2) _ _ _ hr
  have small4 : s4.reg 10#5 = 1#64 := by
    rw [view4]
    exact regPutSame (cpuAdvance s3 2) 10#5 1#64 (by decide)
  have targetEven : Sail.BitVec.access (s4.pc + (40#13).signExtend 64) 0 = 0#1 := by
    change Sail.BitVec.access (s4.pc + addr 40) 0 = 0#1
    rw [pcAdd pc4 (delta := 40)]
    exact pc_access_even _ 88 _ alignment placed.noWrap (by cases hp : a.preset <;> simp [hp, d, overflowOffset] <;> decide) (by cases hp : a.preset <;> simp [hp, d, overflowOffset] <;> decide)
  obtain ⟨t5⟩ := stepWord t4.board t4.agree placed alignment (mem4.symm ▸ savedLoad) pc4
    13 0x027e6463#32 iCapacityBranch (by cases hp : a.preset <;> simp [hp, d, overflowOffset] <;> decide) (by cases a.preset <;> rfl)
    (by cases hp : a.preset <;> simp [hp, d, overflowOffset] <;> decide) (retireBltu t4.agree t4.board 28#5 7#5 40#13 targetEven)
  let s5 := t5.view
  have view5 : s5 = cpuStep s4 iCapacityBranch := t5.viewEq
  have reg5 (r : Reg) : s5.reg r = s4.reg r := by
    rw [view5]
    change (if (s4.reg 28#5).toNat < (s4.reg 7#5).toNat then
      {s4 with pc := s4.pc + addr 40} else cpuAdvance s4 4).reg r = s4.reg r
    split <;> rfl
  have mem5 : s5.mem = frameMem e := by
    rw [view5]
    change (if (s4.reg 28#5).toNat < (s4.reg 7#5).toNat then
      {s4 with pc := s4.pc + addr 40} else cpuAdvance s4 4).mem = frameMem e
    split <;> exact mem4
  have requiredBound : required m a < 2^64 := (CommitteeCacheSize.fits_iff _ _).2 hf
  have test : ((s4.reg 28#5).toNat < (s4.reg 7#5).toNat) ↔ a.extent < required m a := by
    rw [reg4 _ (by decide), extent3, reg4 _ (by decide), reg3 _ (by decide), required2]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt requiredBound, Nat.mod_eq_of_lt (lengthFits m a he)]
  have pc5 : s5.pc = e.base + addr (d + if required m a ≤ a.extent then 20 else 56) := by
    rw [view5]
    change (if (s4.reg 28#5).toNat < (s4.reg 7#5).toNat then
      {s4 with pc := s4.pc + addr 40} else cpuAdvance s4 4).pc = _
    by_cases hc : required m a ≤ a.extent
    · rw [ite_eq_left hc, ite_eq_right (fun hn => (Nat.not_lt_of_ge hc) (test.mp hn))]
      exact pcAdd pc4 (delta := 4)
    · rw [ite_eq_right hc, ite_eq_left (test.mpr (Nat.lt_of_not_ge hc))]
      exact pcAdd pc4 (delta := 40)
  have sp1 : s1.reg 2#5 = frameSP e := (reg1 2#5 (by decide)).trans before.sp
  have sp2 : s2.reg 2#5 = frameSP e := (reg2 2#5 (by decide)).trans before.sp
  have sp3 : s3.reg 2#5 = frameSP e := (reg3 2#5 (by decide)).trans sp2
  have sp4 : s4.reg 2#5 = frameSP e := (reg4 2#5 (by decide)).trans sp3
  have hevents : [event s0 iScale, event s1 iAdd, event s2 iLoadExtent, event s3 iSmall,
      event s4 iCapacityBranch] = capacityEvents e a := by
    have sp0 : s0.reg 2#5 = frameSP e := before.sp
    have addr2 : s2.reg 11#5 + (0#12).signExtend 64 = addr a.cache := by
      change s2.reg 11#5 + 0#64 = _
      rw [BitVec.add_zero, output2]
    simp only [capacityEvents, event, accesses, lantern_committee_cache_size.accesses, pc0, pc1, pc2, pc3, pc4,
      sp0, sp1, sp2, sp3, sp4, addr2]
    rfl
  refine ⟨⟨t5.next, s5, t5.board, t5.agree, ?_, pc5, (reg5 _).trans sp4, mem5, ?_, ?_,
    (reg5 _).trans small4, ?_, ?_⟩⟩
  · exact ((((before.system.trans t1.system).trans t2.system).trans t3.system).trans t4.system).trans t5.system
  · rw [reg5, reg4 _ (by decide), reg3 _ (by decide), reg2 _ (by decide)]
    exact before.count
  · rw [reg5, reg4 _ (by decide), reg3 _ (by decide)]
    exact output2
  · intro q h2 h5 h6 h7 h10 h28
    rw [reg5, reg4 _ h10, reg3 _ h28, reg2 _ h7]
    let k := q.toNat
    have eq : (BitVec.ofNat 5 k) = q := by simp [k]
    have hp := before.preserved k
    rw [eq] at hp
    exact hp h2 h5 h6 h7 h10
  · intro fm fs es tail
    rw [← hevents]
    exact t1.chain rfl (t2.chain rfl (t3.chain rfl (t4.chain rfl (t5.chain rfl tail))))

end Lantern.RISCV64.lantern_committee_cache_init
