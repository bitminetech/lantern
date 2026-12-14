import LanternProofs.RISCV64.lantern_committee_cache_size.Start

namespace Lantern.RISCV64.lantern_committee_cache_size

open LeanRV64D LeanRV64D.Functions
open Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.CommitteeCacheSize
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 4096
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

structure Prefix (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  sail : SailMachine
  s : CPU
  board : ScalarBoard sail
  agrees : StateAgrees ramWindowPred sail s
  system : SystemRegistersAgree e.sail sail
  pc : s.pc = e.base + addr
    (branchOffset a.preset + if ok m a then 4 else 14)
  count : s.reg 5#5 = addr (u64At m a.validators)
  fixedSize : s.reg 6#5 = addr (baseBytes a.preset)
  outArg : s.reg 11#5 = addr a.size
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
  have hOutput : e.cpu.reg 11#5 = addr a.size := adm.argRegs 1 (by simp [argsList])
  let s3 := frame.s
  let m3 := frame.sail
  have pc3 : s3.pc = e.base + addr 8 := frame.pc
  have n3 : s3.reg 5#5 = addr n := frame.count
  have sp3 : s3.reg 2#5 = frameSP e := frame.sp
  have frLoad : CodeLoaded e.base .mainnet s3.mem := frame.mem.symm ▸ savedLoad
  obtain ⟨t3⟩ := abstractStep (i := (iBaseMain))
    (step_lui (p := .mainnet) frame.board frame.agrees placed alignment frLoad
      8 pc3 (by decide) (by decide) 0x00130337#32 rfl (by decide)
      (decodeBase m3 frame.board.bare).2.1)
  let s4 := t3.view
  have view4 : s4 = cpuStep s3 (iBaseMain) := t3.viewEq
  have mem4 : s4.mem = frameMem e := by
    rw [view4]
    exact frame.mem
  have pc4 : s4.pc = e.base + addr 12 := by
    rw [view4]
    change s3.pc + addr 4 = _
    exact pcAdd pc3
  obtain ⟨t4⟩ := abstractStep (i := (iBaseLow 0x278#12))
    (step_base_addi (p := .mainnet) t3.board t3.agrees placed alignment (mem4.symm ▸ savedLoad)
      12 pc4 (by decide) (by decide) 0x27830313#32 rfl (by decide) 0x278#12 6#5 6#5
      (decodeBase t3.next t3.board.bare).2.2.1)
  let s5 := t4.view
  have view5 : s5 = cpuStep s4 (iBaseLow 0x278#12) := t4.viewEq
  have mem5 : s5.mem = frameMem e := by
    rw [view5]
    exact mem4
  have pc5 : s5.pc = e.base + addr 16 := by
    rw [view5]
    change s4.pc + addr 4 = _
    exact pcAdd pc4
  obtain ⟨t5⟩ := abstractStep (i := (iNot))
    (step_xori (p := .mainnet) t4.board t4.agrees placed alignment (mem5.symm ▸ savedLoad)
      16 pc5 (by decide) (by decide) 0xfff34393#32 rfl (by decide)
      (decodeBase t4.next t4.board.bare).2.2.2.2.1)
  let s6 := t5.view
  have view6 : s6 = cpuStep s5 (iNot) := t5.viewEq
  have mem6 : s6.mem = frameMem e := by
    rw [view6]
    exact mem5
  have pc6 : s6.pc = e.base + addr 20 := by
    rw [view6]
    change s5.pc + addr 4 = _
    exact pcAdd pc5
  obtain ⟨t6⟩ := abstractStep (i := (iLimit))
    (step_base_srli (p := .mainnet) t5.board t5.agrees placed alignment (mem6.symm ▸ savedLoad)
      20 pc6 (by decide) (by decide) 0x0053d393#32 rfl (by decide) 5#6 7#5 7#5
      (decodeBase t5.next t5.board.bare).2.2.2.2.2.1)
  let s7 := t6.view
  have view7 : s7 = cpuStep s6 (iLimit) := t6.viewEq
  have mem7 : s7.mem = frameMem e := by
    rw [view7]
    exact mem6
  have pc7 : s7.pc = e.base + addr 24 := by
    rw [view7]
    change s6.pc + addr 4 = _
    exact pcAdd pc6
  obtain ⟨t7⟩ := abstractStep (i := (iOverflow))
    (step_rvc_li (p := .mainnet) t6.board t6.agrees placed alignment (mem7.symm ▸ savedLoad)
      24 pc7 (by decide) (by decide) 0x4511#16 rfl (by decide) 4#6 10#5
      (decodeCompressed t6.next t6.board.bare).2.2.2.1)
  let s8 := t7.view
  have view8 : s8 = cpuStep s7 (iOverflow) := t7.viewEq
  have mem8 : s8.mem = frameMem e := by
    rw [view8]
    exact mem7
  have pc8 : s8.pc = e.base + addr 26 := by
    rw [view8]
    change s7.pc + addr 2 = _
    exact pcAdd pc7
  have targetEven : (s8.pc + (14#13).signExtend 64).toNat % 2 = 0 := by
    change (s8.pc + addr 14).toNat % 2 = 0
    rw [pcAdd pc8 (delta := 14)]
    exact pcEven placed alignment (by decide) (by decide)
  obtain ⟨t8⟩ := abstractStep (i := (iBranch))
    (step_base_bltu (p := .mainnet) t7.board t7.agrees placed alignment (mem8.symm ▸ savedLoad)
      26 pc8 (by decide) (by decide) 0x0053e763#32 rfl (by decide) 14#13 5#5 7#5
      (decodeBase t7.next t7.board.bare).2.2.2.2.2.2.1 targetEven)
  let s9 := t8.view
  have view9 : s9 = cpuStep s8 (iBranch) := t8.viewEq
  have reg4 (q : Reg) (hq : q ≠ 6#5) : s4.reg q = s3.reg q := by
    rw [view4]
    simp (disch := exact hq) only [iBaseMain, cpuStep, regPutOther, cpuAdvance_reg]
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
      { s8 with pc := s8.pc + addr 14 } else cpuAdvance s8 4).reg 2#5 = _
    split <;> exact sp8
  have reg9 (q : Reg) : s9.reg q = s8.reg q := by
    rw [view9]
    change (if (s8.reg 7#5).toNat < (s8.reg 5#5).toNat then
      { s8 with pc := s8.pc + addr 14 } else cpuAdvance s8 4).reg q = _
    split <;> rfl
  have mem9 : s9.mem = frameMem e := by
    rw [view9]
    change (if (s8.reg 7#5).toNat < (s8.reg 5#5).toNat then
      { s8 with pc := s8.pc + addr 14 } else cpuAdvance s8 4).mem = _
    split <;> exact mem8
  have pc9 : s9.pc = e.base + addr (branchOffset a.preset + if ok m a then 4 else 14) := by
    rw [view9]
    change (if (s8.reg 7#5).toNat < (s8.reg 5#5).toNat then
      { s8 with pc := s8.pc + addr 14 } else cpuAdvance s8 4).pc = _
    by_cases hf : ok m a
    · have h : ¬((s8.reg 7#5).toNat < (s8.reg 5#5).toNat) := fun h => (hchoice.mp h) hf
      simp only [h, ite_false, hf, ite_true, hp, branchOffset]
      exact pcAdd pc8
    · have h := hchoice.mpr hf
      simp only [h, ite_true, hf, ite_false, hp, branchOffset]
      exact pcAdd pc8
  have keep (q : Reg) (h2 : q ≠ 2#5) (h5 : q ≠ 5#5) (h6 : q ≠ 6#5) (h7 : q ≠ 7#5) (h10 : q ≠ 10#5) :
      s9.reg q = e.cpu.reg q := by
    rw [reg9 q, reg8 q h10, reg7 q h7, reg6 q h7, reg5 q h6, reg4 q h6]
    exact frame.preserved q h2 h5
  have status9 : s9.reg 10#5 = 4#64 := by
    rw [reg9, view8]
    exact regPutSame (cpuAdvance s7 2) 10#5 4#64 (by decide)
  have hEvents :
      [mkEvent s3 iBaseMain,
       mkEvent s4 (iBaseLow 0x278#12), mkEvent s5 iNot, mkEvent s6 iLimit,
       mkEvent s7 iOverflow, mkEvent s8 iBranch]  = guardEvents e a := by
    simp only [guardEvents, hp, branchOffset, mkEvent, accesses, iBaseMain,
      iBaseLow, iNot, iLimit, iOverflow, iBranch, pc3, pc4, pc5, pc6, pc7, pc8,
      sp3, hsp4, hsp5, hsp6, hsp7, sp8]
    all_goals rfl
  refine ⟨⟨t8.next, s9, t8.board, t8.agrees, ?_, pc9, (reg9 _).trans n8, (reg9 _).trans base8,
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
  have hOutput : e.cpu.reg 11#5 = addr a.size := adm.argRegs 1 (by simp [argsList])
  let s3 := frame.s
  let m3 := frame.sail
  have pc3 : s3.pc = e.base + addr 8 := frame.pc
  have n3 : s3.reg 5#5 = addr n := frame.count
  have sp3 : s3.reg 2#5 = frameSP e := frame.sp
  have frLoad : CodeLoaded e.base .minimal s3.mem := frame.mem.symm ▸ savedLoad
  obtain ⟨t3⟩ := abstractStep (i := (iBaseMinimal))
    (step_clui (p := .minimal) frame.board frame.agrees placed alignment frLoad
      8 pc3 (by decide) (by decide) 0x6315#16 rfl (by decide)
      (decodeCompressed m3 frame.board.bare).2.2.1)
  let s4 := t3.view
  have view4 : s4 = cpuStep s3 (iBaseMinimal) := t3.viewEq
  have mem4 : s4.mem = frameMem e := by
    rw [view4]
    exact frame.mem
  have pc4 : s4.pc = e.base + addr 10 := by
    rw [view4]
    change s3.pc + addr 2 = _
    exact pcAdd pc3
  obtain ⟨t4⟩ := abstractStep (i := (iBaseLow 0xe78#12))
    (step_base_addi (p := .minimal) t3.board t3.agrees placed alignment (mem4.symm ▸ savedLoad)
      10 pc4 (by decide) (by decide) 0xe7830313#32 rfl (by decide) 0xe78#12 6#5 6#5
      (decodeBase t3.next t3.board.bare).2.2.2.1)
  let s5 := t4.view
  have view5 : s5 = cpuStep s4 (iBaseLow 0xe78#12) := t4.viewEq
  have mem5 : s5.mem = frameMem e := by
    rw [view5]
    exact mem4
  have pc5 : s5.pc = e.base + addr 14 := by
    rw [view5]
    change s4.pc + addr 4 = _
    exact pcAdd pc4
  obtain ⟨t5⟩ := abstractStep (i := (iNot))
    (step_xori (p := .minimal) t4.board t4.agrees placed alignment (mem5.symm ▸ savedLoad)
      14 pc5 (by decide) (by decide) 0xfff34393#32 rfl (by decide)
      (decodeBase t4.next t4.board.bare).2.2.2.2.1)
  let s6 := t5.view
  have view6 : s6 = cpuStep s5 (iNot) := t5.viewEq
  have mem6 : s6.mem = frameMem e := by
    rw [view6]
    exact mem5
  have pc6 : s6.pc = e.base + addr 18 := by
    rw [view6]
    change s5.pc + addr 4 = _
    exact pcAdd pc5
  obtain ⟨t6⟩ := abstractStep (i := (iLimit))
    (step_base_srli (p := .minimal) t5.board t5.agrees placed alignment (mem6.symm ▸ savedLoad)
      18 pc6 (by decide) (by decide) 0x0053d393#32 rfl (by decide) 5#6 7#5 7#5
      (decodeBase t5.next t5.board.bare).2.2.2.2.2.1)
  let s7 := t6.view
  have view7 : s7 = cpuStep s6 (iLimit) := t6.viewEq
  have mem7 : s7.mem = frameMem e := by
    rw [view7]
    exact mem6
  have pc7 : s7.pc = e.base + addr 22 := by
    rw [view7]
    change s6.pc + addr 4 = _
    exact pcAdd pc6
  obtain ⟨t7⟩ := abstractStep (i := (iOverflow))
    (step_rvc_li (p := .minimal) t6.board t6.agrees placed alignment (mem7.symm ▸ savedLoad)
      22 pc7 (by decide) (by decide) 0x4511#16 rfl (by decide) 4#6 10#5
      (decodeCompressed t6.next t6.board.bare).2.2.2.1)
  let s8 := t7.view
  have view8 : s8 = cpuStep s7 (iOverflow) := t7.viewEq
  have mem8 : s8.mem = frameMem e := by
    rw [view8]
    exact mem7
  have pc8 : s8.pc = e.base + addr 24 := by
    rw [view8]
    change s7.pc + addr 2 = _
    exact pcAdd pc7
  have targetEven : (s8.pc + (14#13).signExtend 64).toNat % 2 = 0 := by
    change (s8.pc + addr 14).toNat % 2 = 0
    rw [pcAdd pc8 (delta := 14)]
    exact pcEven placed alignment (by decide) (by decide)
  obtain ⟨t8⟩ := abstractStep (i := (iBranch))
    (step_base_bltu (p := .minimal) t7.board t7.agrees placed alignment (mem8.symm ▸ savedLoad)
      24 pc8 (by decide) (by decide) 0x0053e763#32 rfl (by decide) 14#13 5#5 7#5
      (decodeBase t7.next t7.board.bare).2.2.2.2.2.2.1 targetEven)
  let s9 := t8.view
  have view9 : s9 = cpuStep s8 (iBranch) := t8.viewEq
  have reg4 (q : Reg) (hq : q ≠ 6#5) : s4.reg q = s3.reg q := by
    rw [view4]
    simp (disch := exact hq) only [iBaseMinimal, cpuStep, regPutOther, cpuAdvance_reg]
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
      { s8 with pc := s8.pc + addr 14 } else cpuAdvance s8 4).reg 2#5 = _
    split <;> exact sp8
  have reg9 (q : Reg) : s9.reg q = s8.reg q := by
    rw [view9]
    change (if (s8.reg 7#5).toNat < (s8.reg 5#5).toNat then
      { s8 with pc := s8.pc + addr 14 } else cpuAdvance s8 4).reg q = _
    split <;> rfl
  have mem9 : s9.mem = frameMem e := by
    rw [view9]
    change (if (s8.reg 7#5).toNat < (s8.reg 5#5).toNat then
      { s8 with pc := s8.pc + addr 14 } else cpuAdvance s8 4).mem = _
    split <;> exact mem8
  have pc9 : s9.pc = e.base + addr (branchOffset a.preset + if ok m a then 4 else 14) := by
    rw [view9]
    change (if (s8.reg 7#5).toNat < (s8.reg 5#5).toNat then
      { s8 with pc := s8.pc + addr 14 } else cpuAdvance s8 4).pc = _
    by_cases hf : ok m a
    · have h : ¬((s8.reg 7#5).toNat < (s8.reg 5#5).toNat) := fun h => (hchoice.mp h) hf
      simp only [h, ite_false, hf, ite_true, hp, branchOffset]
      exact pcAdd pc8
    · have h := hchoice.mpr hf
      simp only [h, ite_true, hf, ite_false, hp, branchOffset]
      exact pcAdd pc8
  have keep (q : Reg) (h2 : q ≠ 2#5) (h5 : q ≠ 5#5) (h6 : q ≠ 6#5) (h7 : q ≠ 7#5) (h10 : q ≠ 10#5) :
      s9.reg q = e.cpu.reg q := by
    rw [reg9 q, reg8 q h10, reg7 q h7, reg6 q h7, reg5 q h6, reg4 q h6]
    exact frame.preserved q h2 h5
  have status9 : s9.reg 10#5 = 4#64 := by
    rw [reg9, view8]
    exact regPutSame (cpuAdvance s7 2) 10#5 4#64 (by decide)
  have hEvents :
      [mkEvent s3 iBaseMinimal,
       mkEvent s4 (iBaseLow 0xe78#12), mkEvent s5 iNot, mkEvent s6 iLimit,
       mkEvent s7 iOverflow, mkEvent s8 iBranch]  = guardEvents e a := by
    simp only [guardEvents, hp, branchOffset, mkEvent, accesses, iBaseMinimal,
      iBaseLow, iNot, iLimit, iOverflow, iBranch, pc3, pc4, pc5, pc6, pc7, pc8,
      sp3, hsp4, hsp5, hsp6, hsp7, sp8]
    all_goals rfl
  refine ⟨⟨t8.next, s9, t8.board, t8.agrees, ?_, pc9, (reg9 _).trans n8, (reg9 _).trans base8,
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

end Lantern.RISCV64.lantern_committee_cache_size
