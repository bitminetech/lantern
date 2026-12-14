import LanternProofs.RISCV64.lantern_committee_cache_init.Frame

namespace Lantern.RISCV64.lantern_committee_cache_init

open LeanRV64D LeanRV64D.Functions
open Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.CommitteeCacheInit
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

open lantern_committee_cache_size (iBaseMain iBaseMinimal iBaseLow iNot iLimit iOverflow pcAdd limitWord)
open Lantern.Reference.CommitteeCacheSize (maxValidators baseBytes)

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

def guardEvents (e : Env) (a : Args) : List Event :=
  let d := overflowOffset a.preset
  let sp := frameSP e
  [⟨e.base + addr 8, sp, [], none⟩,
   ⟨e.base + addr (d - 14), sp, [], none⟩,
   ⟨e.base + addr (d - 10), sp, [], none⟩,
   ⟨e.base + addr (d - 6), sp, [], none⟩,
   ⟨e.base + addr (d - 2), sp, [], none⟩,
   ⟨e.base + addr d, sp, [], none⟩]

def prefixEvents (e : Env) (a : Args) : List Event := frameEvents e a ++ guardEvents e a

structure Prefix (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  sail : SailMachine
  s : CPU
  board : ScalarBoard sail
  agrees : StateAgrees ramWindowPred sail s
  system : SystemRegistersAgree e.sail sail
  pc : s.pc = e.base + addr
    (overflowOffset a.preset + if ok m a then 4 else 56)
  count : s.reg 5#5 = addr (u64At m a.validators)
  fixedSize : s.reg 6#5 = addr (baseBytes a.preset)
  outArg : s.reg 11#5 = addr a.cache
  failed : s.reg 10#5 = 4#64
  sp : s.reg 2#5 = frameSP e
  mem : s.mem = frameMem e
  preserved : ∀ r, (BitVec.ofNat 5 r : Reg) ≠ 2#5 →
    (BitVec.ofNat 5 r : Reg) ≠ 5#5 → (BitVec.ofNat 5 r : Reg) ≠ 6#5 →
    (BitVec.ofNat 5 r : Reg) ≠ 7#5 → (BitVec.ofNat 5 r : Reg) ≠ 10#5 →
    s.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)
  walk : ∀ {fm : SailMachine} {fs : CPU} {ev : List Event},
    SailWalk sail s fm fs ev → SailWalk e.sail e.cpu fm fs (prefixEvents e a ++ ev)

theorem replayPrefixMainnet (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : admitted e m a) (he : entry m a) (hp : a.preset = .mainnet) :
    Nonempty (Prefix e m a) := by
  obtain ⟨frame⟩ := replayFrame e m a ha he
  obtain ⟨adm, _, _, placed, loaded, alignment, textSize, _, _, _⟩ := ha
  have savedLoad := frameLoaded adm textSize placed loaded
  rw [hp] at placed savedLoad
  let n := u64At m a.validators
  have hval := u64At_lt m a.validators
  have hFitUp : (addr (maxValidators a.preset)).toNat = maxValidators a.preset := by rw [hp]; decide
  have hOutput : e.cpu.reg 11#5 = addr a.cache := adm.argRegs 1 (by simp [argsList])
  let s3 := frame.s
  have pc3 : s3.pc = e.base + addr 8 := frame.pc
  have n3 : s3.reg 5#5 = addr n := frame.count
  have sp3 : s3.reg 2#5 = frameSP e := frame.sp
  have frLoad : CodeLoaded e.base .mainnet s3.mem := frame.mem.symm ▸ savedLoad
  obtain ⟨t3⟩ := stepWord frame.board frame.agrees placed alignment frLoad pc3 3 0x00130337#32 iBaseMain
    (by decide) rfl (by decide) (retireMainnetBase frame.board frame.agrees)
  let s4 := t3.view
  have view4 : s4 = cpuStep s3 (iBaseMain) := t3.viewEq
  have mem4 : s4.mem = frameMem e := by
    rw [view4]
    exact frame.mem
  have pc4 : s4.pc = e.base + addr 12 := by
    rw [view4]
    change s3.pc + addr 4 = _
    exact pcAdd pc3
  obtain ⟨t4⟩ := stepWord t3.board t3.agree placed alignment (mem4.symm ▸ savedLoad) pc4 4 0x27830313#32 (iBaseLow 0x278#12)
    (by decide) rfl (by decide) (retireAddi t3.agree t3.board 6#5 6#5 0x278#12)
  let s5 := t4.view
  have view5 : s5 = cpuStep s4 (iBaseLow 0x278#12) := t4.viewEq
  have mem5 : s5.mem = frameMem e := by
    rw [view5]
    exact mem4
  have pc5 : s5.pc = e.base + addr 16 := by
    rw [view5]
    change s4.pc + addr 4 = _
    exact pcAdd pc4
  obtain ⟨t5⟩ := stepWord t4.board t4.agree placed alignment (mem5.symm ▸ savedLoad) pc5 5 0xfff34393#32 iNot
    (by decide) rfl (by decide) (retireInvert t4.board t4.agree)
  let s6 := t5.view
  have view6 : s6 = cpuStep s5 (iNot) := t5.viewEq
  have mem6 : s6.mem = frameMem e := by
    rw [view6]
    exact mem5
  have pc6 : s6.pc = e.base + addr 20 := by
    rw [view6]
    change s5.pc + addr 4 = _
    exact pcAdd pc5
  obtain ⟨t6⟩ := stepWord t5.board t5.agree placed alignment (mem6.symm ▸ savedLoad) pc6 6 0x0053d393#32 iLimit
    (by decide) rfl (by decide) (retireSrl t5.agree t5.board 7#5 7#5 5#6)
  let s7 := t6.view
  have view7 : s7 = cpuStep s6 (iLimit) := t6.viewEq
  have mem7 : s7.mem = frameMem e := by
    rw [view7]
    exact mem6
  have pc7 : s7.pc = e.base + addr 24 := by
    rw [view7]
    change s6.pc + addr 4 = _
    exact pcAdd pc6
  obtain ⟨t7⟩ := stepHalf t6.board t6.agree placed alignment (mem7.symm ▸ savedLoad) pc7 7 0x4511#16 iOverflow
    (by decide) rfl (by decide) (retireCLi t6.agree t6.board 10#5 4#6)
  let s8 := t7.view
  have view8 : s8 = cpuStep s7 (iOverflow) := t7.viewEq
  have mem8 : s8.mem = frameMem e := by
    rw [view8]
    exact mem7
  have pc8 : s8.pc = e.base + addr 26 := by
    rw [view8]
    change s7.pc + addr 2 = _
    exact pcAdd pc7
  have targetEven : Sail.BitVec.access (s8.pc + (56#13).signExtend 64) 0 = 0#1 := by
    change Sail.BitVec.access (s8.pc + addr 56) 0 = 0#1
    rw [pcAdd pc8 (delta := 56)]
    exact pc_access_even _ 88 82 alignment placed.noWrap (by decide) (by decide)
  obtain ⟨t8⟩ := stepWord t7.board t7.agree placed alignment (mem8.symm ▸ savedLoad) pc8 8 0x0253ec63#32 iOverflowBranch
    (by decide) rfl (by decide) (retireBltu t7.agree t7.board 7#5 5#5 56#13 targetEven)
  let s9 := t8.view
  have view9 : s9 = cpuStep s8 (iOverflowBranch) := t8.viewEq
  have reg4 (q : Reg) (hq : q ≠ 6#5) : s4.reg q = s3.reg q := by
    rw [view4]
    simp (disch := exact hq) only [iBaseMain, cpuStep, lantern_committee_cache_size.cpuStep, regPutOther, cpuAdvance_reg]
  have reg5 (q : Reg) (hq : q ≠ 6#5) : s5.reg q = s4.reg q := by
    rw [view5]
    exact regPutOther (cpuAdvance s4 4) 6#5 q (s4.reg 6#5 + (0x278#12).signExtend 64) hq
  have reg6 (q : Reg) (hq : q ≠ 7#5) : s6.reg q = s5.reg q := by
    rw [view6]
    exact regPutOther (cpuAdvance s5 4) 7#5 q (s5.reg 6#5 ^^^ (0xfff#12).signExtend 64) hq
  have reg7 (q : Reg) (hq : q ≠ 7#5) : s7.reg q = s6.reg q := by
    rw [view7]
    exact regPutOther (cpuAdvance s6 4) 7#5 q (s6.reg 7#5 >>> (5 : Nat)) hq
  have reg8 (q : Reg) (hq : q ≠ 10#5) : s8.reg q = s7.reg q := by
    rw [view8]
    exact regPutOther (cpuAdvance s7 2) 10#5 q 4#64 hq
  have n8 : s8.reg 5#5 = addr n := by
    rw [reg8 5#5 (by decide), reg7 5#5 (by decide), reg6 5#5 (by decide),
      reg5 5#5 (by decide), reg4 5#5 (by decide), n3]
  have base5 : s5.reg 6#5 = addr (baseBytes a.preset) := by
    have hhi : s4.reg 6#5 = 0x130000#64 := by
      rw [view4]
      exact regPutSame _ _ _ (by decide)
    have hword : 0x130000#64 + (0x278#12).signExtend 64 = addr (baseBytes .mainnet) := by decide
    rw [view5]
    calc (cpuStep s4 (iBaseLow 0x278#12)).reg 6#5 = s4.reg 6#5 + (0x278#12).signExtend 64 :=
           regPutSame (cpuAdvance s4 4) 6#5 (s4.reg 6#5 + (0x278#12).signExtend 64) (by decide)
      _ = addr (baseBytes .mainnet) := (congrArg (fun b => b + (0x278#12).signExtend 64) hhi).trans hword
      _ = _ := (congrArg (fun p => addr (baseBytes p)) hp).symm
  have base8 : s8.reg 6#5 = addr (baseBytes a.preset) := by
    rw [reg8 6#5 (by decide), reg7 6#5 (by decide), reg6 6#5 (by decide), base5]
  have not6 : s6.reg 7#5 = addr (baseBytes a.preset) ^^^ (0xfff#12).signExtend 64 := by
    rw [view6]
    calc (cpuStep s5 (iNot)).reg 7#5 = s5.reg 6#5 ^^^ (0xfff#12).signExtend 64 :=
           regPutSame (cpuAdvance s5 4) 7#5 (s5.reg 6#5 ^^^ (0xfff#12).signExtend 64) (by decide)
      _ = _ := congrArg (fun v => v ^^^ (0xfff#12).signExtend 64) base5
  have threshold8 : s8.reg 7#5 = addr (maxValidators a.preset) := by
    calc s8.reg 7#5 = s7.reg 7#5 := reg8 7#5 (by decide)
      _ = s6.reg 7#5 >>> (5 : Nat) := by rw [view7]; exact regPutSame (cpuAdvance s6 4) 7#5 (s6.reg 7#5 >>> (5 : Nat)) (by decide)
      _ = _ := (congrArg (fun v : Addr => v >>> (5 : Nat)) not6).trans (limitWord a.preset)
  have choice : (s8.reg 7#5).toNat < (s8.reg 5#5).toNat ↔ ¬ok m a := by
    rw [n8, threshold8, hFitUp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hval]
    exact ⟨Nat.not_le_of_gt, Nat.lt_of_not_ge⟩
  have hsp4 : s4.reg 2#5 = frameSP e := (reg4 2#5 (by decide)).trans sp3
  have hsp5 : s5.reg 2#5 = frameSP e := (reg5 2#5 (by decide)).trans hsp4
  have hsp6 : s6.reg 2#5 = frameSP e := (reg6 2#5 (by decide)).trans hsp5
  have hsp7 : s7.reg 2#5 = frameSP e := (reg7 2#5 (by decide)).trans hsp6
  have sp8 : s8.reg 2#5 = frameSP e := (reg8 2#5 (by decide)).trans hsp7
  have hchoice : (s8.reg 7#5).toNat < (s8.reg 5#5).toNat ↔ ¬ok m a := choice
  have sp9 : s9.reg 2#5 = frameSP e := by
    rw [view9]
    change (if (s8.reg 7#5).toNat < (s8.reg 5#5).toNat then
      { s8 with pc := s8.pc + addr 56 } else cpuAdvance s8 4).reg 2#5 = _
    split <;> exact sp8
  have reg9 (q : Reg) : s9.reg q = s8.reg q := by
    rw [view9]
    change (if (s8.reg 7#5).toNat < (s8.reg 5#5).toNat then
      { s8 with pc := s8.pc + addr 56 } else cpuAdvance s8 4).reg q = _
    split <;> rfl
  have mem9 : s9.mem = frameMem e := by
    rw [view9]
    change (if (s8.reg 7#5).toNat < (s8.reg 5#5).toNat then
      { s8 with pc := s8.pc + addr 56 } else cpuAdvance s8 4).mem = _
    split <;> exact mem8
  have pc9 : s9.pc = e.base + addr (overflowOffset a.preset + if ok m a then 4 else 56) := by
    rw [view9]
    change (if (s8.reg 7#5).toNat < (s8.reg 5#5).toNat then
      { s8 with pc := s8.pc + addr 56 } else cpuAdvance s8 4).pc = _
    by_cases hf : ok m a
    · have h : ¬((s8.reg 7#5).toNat < (s8.reg 5#5).toNat) := fun h => (hchoice.mp h) hf
      simp only [h, ite_false, hf, ite_true, hp, overflowOffset]
      exact pcAdd pc8
    · have h := hchoice.mpr hf
      simp only [h, ite_true, hf, ite_false, hp, overflowOffset]
      exact pcAdd pc8
  have keep (q : Reg) (h2 : q ≠ 2#5) (h5 : q ≠ 5#5) (h6 : q ≠ 6#5) (h7 : q ≠ 7#5) (h10 : q ≠ 10#5) :
      s9.reg q = e.cpu.reg q := by
    rw [reg9 q, reg8 q h10, reg7 q h7, reg6 q h7, reg5 q h6, reg4 q h6]
    exact frame.preserved q h2 h5
  have status9 : s9.reg 10#5 = 4#64 := by
    rw [reg9, view8]
    exact regPutSame (cpuAdvance s7 2) 10#5 4#64 (by decide)
  have hEvents :
      [event s3 iBaseMain,
       event s4 (iBaseLow 0x278#12), event s5 iNot, event s6 iLimit,
       event s7 iOverflow, event s8 iOverflowBranch]  = guardEvents e a := by
    simp only [guardEvents, hp, overflowOffset, event, accesses, lantern_committee_cache_size.accesses, iBaseMain,
      iBaseLow, iNot, iLimit, iOverflow, iOverflowBranch, pc3, pc4, pc5, pc6, pc7, pc8,
      sp3, hsp4, hsp5, hsp6, hsp7, sp8]
    all_goals rfl
  refine ⟨⟨t8.next, s9, t8.board, t8.agree, ?_, pc9, (reg9 _).trans n8, (reg9 _).trans base8,
    (keep 11#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hOutput,
    status9, sp9, mem9, fun q => keep (BitVec.ofNat 5 q), ?_⟩⟩
  · exact (((((frame.system.trans t3.system).trans t4.system).trans t5.system).trans t6.system).trans t7.system).trans t8.system
  · intro fm fs ev tail
    have walk8 := t8.chain rfl tail
    have walk7 := t7.chain rfl walk8
    have walk6 := t6.chain rfl walk7
    have walk5 := t5.chain rfl walk6
    have walk4 := t4.chain rfl walk5
    have walk3 := t3.chain rfl walk4
    have hw : SailWalk frame.sail frame.s fm fs (guardEvents e a ++ ev) := by
      rw [← hEvents]
      exact walk3
    simpa only [prefixEvents, List.append_assoc] using frame.walk hw

theorem replayPrefixMinimal (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : admitted e m a) (he : entry m a) (hp : a.preset = .minimal) :
    Nonempty (Prefix e m a) := by
  obtain ⟨frame⟩ := replayFrame e m a ha he
  obtain ⟨adm, _, _, placed, loaded, alignment, textSize, _, _, _⟩ := ha
  have savedLoad := frameLoaded adm textSize placed loaded
  rw [hp] at placed savedLoad
  let n := u64At m a.validators
  have hval := u64At_lt m a.validators
  have hFitUp : (addr (maxValidators a.preset)).toNat = maxValidators a.preset := by rw [hp]; decide
  have hOutput : e.cpu.reg 11#5 = addr a.cache := adm.argRegs 1 (by simp [argsList])
  let s3 := frame.s
  have pc3 : s3.pc = e.base + addr 8 := frame.pc
  have n3 : s3.reg 5#5 = addr n := frame.count
  have sp3 : s3.reg 2#5 = frameSP e := frame.sp
  have frLoad : CodeLoaded e.base .minimal s3.mem := frame.mem.symm ▸ savedLoad
  obtain ⟨t3⟩ := stepHalf frame.board frame.agrees placed alignment frLoad pc3 3 0x6315#16 iBaseMinimal
    (by decide) rfl (by decide) (retireMinimalBase frame.board frame.agrees)
  let s4 := t3.view
  have view4 : s4 = cpuStep s3 (iBaseMinimal) := t3.viewEq
  have mem4 : s4.mem = frameMem e := by
    rw [view4]
    exact frame.mem
  have pc4 : s4.pc = e.base + addr 10 := by
    rw [view4]
    change s3.pc + addr 2 = _
    exact pcAdd pc3
  obtain ⟨t4⟩ := stepWord t3.board t3.agree placed alignment (mem4.symm ▸ savedLoad) pc4 4 0xe7830313#32 (iBaseLow 0xe78#12)
    (by decide) rfl (by decide) (retireAddi t3.agree t3.board 6#5 6#5 0xe78#12)
  let s5 := t4.view
  have view5 : s5 = cpuStep s4 (iBaseLow 0xe78#12) := t4.viewEq
  have mem5 : s5.mem = frameMem e := by
    rw [view5]
    exact mem4
  have pc5 : s5.pc = e.base + addr 14 := by
    rw [view5]
    change s4.pc + addr 4 = _
    exact pcAdd pc4
  obtain ⟨t5⟩ := stepWord t4.board t4.agree placed alignment (mem5.symm ▸ savedLoad) pc5 5 0xfff34393#32 iNot
    (by decide) rfl (by decide) (retireInvert t4.board t4.agree)
  let s6 := t5.view
  have view6 : s6 = cpuStep s5 (iNot) := t5.viewEq
  have mem6 : s6.mem = frameMem e := by
    rw [view6]
    exact mem5
  have pc6 : s6.pc = e.base + addr 18 := by
    rw [view6]
    change s5.pc + addr 4 = _
    exact pcAdd pc5
  obtain ⟨t6⟩ := stepWord t5.board t5.agree placed alignment (mem6.symm ▸ savedLoad) pc6 6 0x0053d393#32 iLimit
    (by decide) rfl (by decide) (retireSrl t5.agree t5.board 7#5 7#5 5#6)
  let s7 := t6.view
  have view7 : s7 = cpuStep s6 (iLimit) := t6.viewEq
  have mem7 : s7.mem = frameMem e := by
    rw [view7]
    exact mem6
  have pc7 : s7.pc = e.base + addr 22 := by
    rw [view7]
    change s6.pc + addr 4 = _
    exact pcAdd pc6
  obtain ⟨t7⟩ := stepHalf t6.board t6.agree placed alignment (mem7.symm ▸ savedLoad) pc7 7 0x4511#16 iOverflow
    (by decide) rfl (by decide) (retireCLi t6.agree t6.board 10#5 4#6)
  let s8 := t7.view
  have view8 : s8 = cpuStep s7 (iOverflow) := t7.viewEq
  have mem8 : s8.mem = frameMem e := by
    rw [view8]
    exact mem7
  have pc8 : s8.pc = e.base + addr 24 := by
    rw [view8]
    change s7.pc + addr 2 = _
    exact pcAdd pc7
  have targetEven : Sail.BitVec.access (s8.pc + (56#13).signExtend 64) 0 = 0#1 := by
    change Sail.BitVec.access (s8.pc + addr 56) 0 = 0#1
    rw [pcAdd pc8 (delta := 56)]
    exact pc_access_even _ 88 80 alignment placed.noWrap (by decide) (by decide)
  obtain ⟨t8⟩ := stepWord t7.board t7.agree placed alignment (mem8.symm ▸ savedLoad) pc8 8 0x0253ec63#32 iOverflowBranch
    (by decide) rfl (by decide) (retireBltu t7.agree t7.board 7#5 5#5 56#13 targetEven)
  let s9 := t8.view
  have view9 : s9 = cpuStep s8 (iOverflowBranch) := t8.viewEq
  have reg4 (q : Reg) (hq : q ≠ 6#5) : s4.reg q = s3.reg q := by
    rw [view4]
    simp (disch := exact hq) only [iBaseMinimal, cpuStep, lantern_committee_cache_size.cpuStep, regPutOther, cpuAdvance_reg]
  have reg5 (q : Reg) (hq : q ≠ 6#5) : s5.reg q = s4.reg q := by
    rw [view5]
    exact regPutOther (cpuAdvance s4 4) 6#5 q (s4.reg 6#5 + (0xe78#12).signExtend 64) hq
  have reg6 (q : Reg) (hq : q ≠ 7#5) : s6.reg q = s5.reg q := by
    rw [view6]
    exact regPutOther (cpuAdvance s5 4) 7#5 q (s5.reg 6#5 ^^^ (0xfff#12).signExtend 64) hq
  have reg7 (q : Reg) (hq : q ≠ 7#5) : s7.reg q = s6.reg q := by
    rw [view7]
    exact regPutOther (cpuAdvance s6 4) 7#5 q (s6.reg 7#5 >>> (5 : Nat)) hq
  have reg8 (q : Reg) (hq : q ≠ 10#5) : s8.reg q = s7.reg q := by
    rw [view8]
    exact regPutOther (cpuAdvance s7 2) 10#5 q 4#64 hq
  have n8 : s8.reg 5#5 = addr n := by
    rw [reg8 5#5 (by decide), reg7 5#5 (by decide), reg6 5#5 (by decide),
      reg5 5#5 (by decide), reg4 5#5 (by decide), n3]
  have base5 : s5.reg 6#5 = addr (baseBytes a.preset) := by
    have hhi : s4.reg 6#5 = 0x5000#64 := by
      rw [view4]
      exact regPutSame _ _ _ (by decide)
    have hword : 0x5000#64 + (0xe78#12).signExtend 64 = addr (baseBytes .minimal) := by decide
    rw [view5]
    calc (cpuStep s4 (iBaseLow 0xe78#12)).reg 6#5 = s4.reg 6#5 + (0xe78#12).signExtend 64 :=
           regPutSame (cpuAdvance s4 4) 6#5 (s4.reg 6#5 + (0xe78#12).signExtend 64) (by decide)
      _ = addr (baseBytes .minimal) := (congrArg (fun b => b + (0xe78#12).signExtend 64) hhi).trans hword
      _ = _ := (congrArg (fun p => addr (baseBytes p)) hp).symm
  have base8 : s8.reg 6#5 = addr (baseBytes a.preset) := by
    rw [reg8 6#5 (by decide), reg7 6#5 (by decide), reg6 6#5 (by decide), base5]
  have not6 : s6.reg 7#5 = addr (baseBytes a.preset) ^^^ (0xfff#12).signExtend 64 := by
    rw [view6]
    calc (cpuStep s5 (iNot)).reg 7#5 = s5.reg 6#5 ^^^ (0xfff#12).signExtend 64 :=
           regPutSame (cpuAdvance s5 4) 7#5 (s5.reg 6#5 ^^^ (0xfff#12).signExtend 64) (by decide)
      _ = _ := congrArg (fun v => v ^^^ (0xfff#12).signExtend 64) base5
  have threshold8 : s8.reg 7#5 = addr (maxValidators a.preset) := by
    calc s8.reg 7#5 = s7.reg 7#5 := reg8 7#5 (by decide)
      _ = s6.reg 7#5 >>> (5 : Nat) := by rw [view7]; exact regPutSame (cpuAdvance s6 4) 7#5 (s6.reg 7#5 >>> (5 : Nat)) (by decide)
      _ = _ := (congrArg (fun v : Addr => v >>> (5 : Nat)) not6).trans (limitWord a.preset)
  have choice : (s8.reg 7#5).toNat < (s8.reg 5#5).toNat ↔ ¬ok m a := by
    rw [n8, threshold8, hFitUp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hval]
    exact ⟨Nat.not_le_of_gt, Nat.lt_of_not_ge⟩
  have hsp4 : s4.reg 2#5 = frameSP e := (reg4 2#5 (by decide)).trans sp3
  have hsp5 : s5.reg 2#5 = frameSP e := (reg5 2#5 (by decide)).trans hsp4
  have hsp6 : s6.reg 2#5 = frameSP e := (reg6 2#5 (by decide)).trans hsp5
  have hsp7 : s7.reg 2#5 = frameSP e := (reg7 2#5 (by decide)).trans hsp6
  have sp8 : s8.reg 2#5 = frameSP e := (reg8 2#5 (by decide)).trans hsp7
  have hchoice : (s8.reg 7#5).toNat < (s8.reg 5#5).toNat ↔ ¬ok m a := choice
  have sp9 : s9.reg 2#5 = frameSP e := by
    rw [view9]
    change (if (s8.reg 7#5).toNat < (s8.reg 5#5).toNat then
      { s8 with pc := s8.pc + addr 56 } else cpuAdvance s8 4).reg 2#5 = _
    split <;> exact sp8
  have reg9 (q : Reg) : s9.reg q = s8.reg q := by
    rw [view9]
    change (if (s8.reg 7#5).toNat < (s8.reg 5#5).toNat then
      { s8 with pc := s8.pc + addr 56 } else cpuAdvance s8 4).reg q = _
    split <;> rfl
  have mem9 : s9.mem = frameMem e := by
    rw [view9]
    change (if (s8.reg 7#5).toNat < (s8.reg 5#5).toNat then
      { s8 with pc := s8.pc + addr 56 } else cpuAdvance s8 4).mem = _
    split <;> exact mem8
  have pc9 : s9.pc = e.base + addr (overflowOffset a.preset + if ok m a then 4 else 56) := by
    rw [view9]
    change (if (s8.reg 7#5).toNat < (s8.reg 5#5).toNat then
      { s8 with pc := s8.pc + addr 56 } else cpuAdvance s8 4).pc = _
    by_cases hf : ok m a
    · have h : ¬((s8.reg 7#5).toNat < (s8.reg 5#5).toNat) := fun h => (hchoice.mp h) hf
      simp only [h, ite_false, hf, ite_true, hp, overflowOffset]
      exact pcAdd pc8
    · have h := hchoice.mpr hf
      simp only [h, ite_true, hf, ite_false, hp, overflowOffset]
      exact pcAdd pc8
  have keep (q : Reg) (h2 : q ≠ 2#5) (h5 : q ≠ 5#5) (h6 : q ≠ 6#5) (h7 : q ≠ 7#5) (h10 : q ≠ 10#5) :
      s9.reg q = e.cpu.reg q := by
    rw [reg9 q, reg8 q h10, reg7 q h7, reg6 q h7, reg5 q h6, reg4 q h6]
    exact frame.preserved q h2 h5
  have status9 : s9.reg 10#5 = 4#64 := by
    rw [reg9, view8]
    exact regPutSame (cpuAdvance s7 2) 10#5 4#64 (by decide)
  have hEvents :
      [event s3 iBaseMinimal,
       event s4 (iBaseLow 0xe78#12), event s5 iNot, event s6 iLimit,
       event s7 iOverflow, event s8 iOverflowBranch]  = guardEvents e a := by
    simp only [guardEvents, hp, overflowOffset, event, accesses, lantern_committee_cache_size.accesses, iBaseMinimal,
      iBaseLow, iNot, iLimit, iOverflow, iOverflowBranch, pc3, pc4, pc5, pc6, pc7, pc8,
      sp3, hsp4, hsp5, hsp6, hsp7, sp8]
    all_goals rfl
  refine ⟨⟨t8.next, s9, t8.board, t8.agree, ?_, pc9, (reg9 _).trans n8, (reg9 _).trans base8,
    (keep 11#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hOutput,
    status9, sp9, mem9, fun q => keep (BitVec.ofNat 5 q), ?_⟩⟩
  · exact (((((frame.system.trans t3.system).trans t4.system).trans t5.system).trans t6.system).trans t7.system).trans t8.system
  · intro fm fs ev tail
    have walk8 := t8.chain rfl tail
    have walk7 := t7.chain rfl walk8
    have walk6 := t6.chain rfl walk7
    have walk5 := t5.chain rfl walk6
    have walk4 := t4.chain rfl walk5
    have walk3 := t3.chain rfl walk4
    have hw : SailWalk frame.sail frame.s fm fs (guardEvents e a ++ ev) := by
      rw [← hEvents]
      exact walk3
    simpa only [prefixEvents, List.append_assoc] using frame.walk hw

theorem replayPrefix (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : admitted e m a) (he : entry m a) : Nonempty (Prefix e m a) := by
  cases hp : a.preset
  · exact replayPrefixMainnet e m a ha he hp
  · exact replayPrefixMinimal e m a ha he hp

end Lantern.RISCV64.lantern_committee_cache_init
