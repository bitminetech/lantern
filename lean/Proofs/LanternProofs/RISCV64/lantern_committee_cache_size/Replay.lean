import LanternProofs.RISCV64.lantern_committee_cache_size.Prefix
import LanternReference.SaturatingSub

namespace Lantern.RISCV64.lantern_committee_cache_size

open LeanRV64D LeanRV64D.Functions
open Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.CommitteeCacheSize
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 4096
set_option maxHeartbeats 24000000
set_option linter.unusedSimpArgs false

private theorem replayMainnet (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : admitted e m a) (he : entry m a) (hp : a.preset = .mainnet) :
    Nonempty (Replay e m a) := by
  obtain ⟨pref⟩ := replayPrefixMainnet e m a ha he hp
  obtain ⟨adm, _, _, placed, loaded, alignment, textSize, _, _, outputRam⟩ := ha
  have savedLoad := frameLoaded adm textSize placed loaded
  rw [hp] at placed textSize savedLoad
  let m9 := pref.sail
  let s9 := pref.s
  have board9 : ScalarBoard m9 := pref.board
  have agrees9 : StateAgrees ramWindowPred m9 s9 := pref.agrees
  have s9Mem : s9.mem = frameMem e := pref.mem
  have frLoad9 : CodeLoaded e.base .mainnet s9.mem := s9Mem.symm ▸ savedLoad
  let n := u64At m a.validators
  have hval := u64At_lt m a.validators
  have hRA := adm.raEven
  have ⟨stackWord, stackAlignment, inStack⟩ := frameProps adm
  have hword := frameValue adm
  have outAlign : (addr a.size).toNat % 8 = 0 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show a.size < 2^64 by have h := he.2.2.2.1; unfold Fits at h; omega)]
    exact he.2.2.1
  by_cases good : ok m a
  · have pc9 : s9.pc = e.base + addr 30 := by
      simpa only [hp, branchOffset, good, ite_true] using pref.pc
    obtain ⟨m10, run9, board10, agrees10, sys10⟩ :=
      step_cslli (p := .mainnet) board9 agrees9 placed alignment frLoad9
        30 pc9 (by decide) (by decide) 0x0296#16 rfl (by decide)
        (decodeCompressed m9 board9.bare).2.2.2.2.1
    let s10 := cpuStep s9 iScale
    change StateAgrees ramWindowPred m10 s10 at agrees10
    have pc10 : s10.pc = e.base + addr 32 := by
      change s9.pc + addr 2 = _
      exact pcAdd pc9
    obtain ⟨m11, run10, board11, agrees11, sys11⟩ :=
      step_cadd (p := .mainnet) board10 agrees10 placed alignment frLoad9
        32 pc10 (by decide) (by decide) 0x929a#16 rfl (by decide)
        (decodeCompressed m10 board10.bare).2.2.2.2.2.1
    let s11 := cpuStep s10 iAdd
    change StateAgrees ramWindowPred m11 s11 at agrees11
    have pc11 : s11.pc = e.base + addr 34 := by
      change s10.pc + addr 2 = _
      exact pcAdd pc10
    have reg10 (q : Reg) (hq : q ≠ 5#5) : s10.reg q = s9.reg q :=
      regPutOther (cpuAdvance s9 2) 5#5 q (s9.reg 5#5 <<< (5 : Nat)) hq
    have reg11 (q : Reg) (hq : q ≠ 5#5) : s11.reg q = s10.reg q :=
      regPutOther (cpuAdvance s10 2) 5#5 q (s10.reg 5#5 + s10.reg 6#5) hq
    have outputAddr : s11.reg 11#5 + (0#12).signExtend 64 = addr a.size := by
      change s11.reg 11#5 + 0#64 = _
      rw [reg11 11#5 (by decide), reg10 11#5 (by decide), BitVec.add_zero]
      exact pref.outArg
    have storeRam := outputAddr.symm ▸ outputRam
    have storeAlign := outputAddr.symm ▸ outAlign
    obtain ⟨m12, run11, board12, agrees12, sys12⟩ :=
      step_base_store8 (p := .mainnet) board11 agrees11 placed alignment frLoad9
        34 pc11 (by decide) (by decide) 0x0055b023#32 rfl (by decide) 0#12 5#5 11#5
        (decodeBase m11 board11.bare).2.2.2.2.2.2.2 storeRam storeAlign
    let s12 := cpuStep s11 iStore
    change StateAgrees ramWindowPred m12 s12 at agrees12
    have pc12 : s12.pc = e.base + addr 38 := by
      change s11.pc + addr 4 = _
      exact pcAdd pc11
    have outWord : s11.reg 5#5 = addr (byteSize a.preset n) := by
      change (cpuPut (cpuAdvance s10 2) 5#5 (s10.reg 5#5 + s10.reg 6#5)).reg 5#5 = _
      rw [regPutSame _ _ _ (by decide)]
      have sc : s10.reg 5#5 = addr n <<< (5 : Nat) := by
        calc s10.reg 5#5 = s9.reg 5#5 <<< (5 : Nat) :=
               regPutSame (cpuAdvance s9 2) 5#5 (s9.reg 5#5 <<< (5 : Nat)) (by decide)
          _ = _ := congrArg (fun w : Addr => w <<< (5 : Nat)) pref.count
      have bc : s10.reg 6#5 = addr (baseBytes a.preset) := by
        exact (reg10 6#5 (by decide)).trans pref.fixedSize
      rw [sc, bc, sizeWord a.preset n hval]
    have storedMem : s12.mem = store64Mem (frameMem e) (addr a.size) (addr (byteSize a.preset n)) := by
      change store64Mem s9.mem (s11.reg 11#5 + (0#12).signExtend 64) (s11.reg 5#5) = _
      rw [s9Mem, outputAddr, outWord]
    have storedLoad : CodeLoaded e.base .mainnet s12.mem := by
      rw [storedMem]
      intro i hi
      let q := e.base + addr i
      have hi' : image e q := codeByte textSize placed hi
      rw [show store64Mem (frameMem e) (addr a.size) (addr (byteSize a.preset n)) q = frameMem e q from
        store64Mem_outside _ _ _ he.2.2.2.1 _ (fun hw => adm.dataApart _ hw hi')]
      exact savedLoad i hi
    obtain ⟨m13, run12, board13, agrees13, sys13⟩ :=
      step_rvc_li (p := .mainnet) board12 agrees12 placed alignment storedLoad
        38 pc12 (by decide) (by decide) 0x4501#16 rfl (by decide) 0#6 10#5
        (decodeCompressed m12 board12.bare).2.2.2.2.2.2.1
    let s13 := cpuStep s12 iSuccess
    change StateAgrees ramWindowPred m13 s13 at agrees13
    have pc13 : s13.pc = e.base + addr 40 := by
      change s12.pc + addr 2 = _
      exact pcAdd pc12
    have resultReg : s13.reg 10#5 = 0#64 := by
      change (cpuPut (cpuAdvance s12 2) 10#5 0#64).reg 10#5 = _
      exact regPutSame _ _ _ (by decide)
    have finishMem : s13.mem = resultMem e m a := by
      change s12.mem = _
      exact storedMem.trans (ite_eq_left good).symm
    have finishSp : s13.reg 2#5 = frameSP e := by
      calc s13.reg 2#5 = s12.reg 2#5 := regPutOther (cpuAdvance s12 2) 10#5 2#5 0#64 (by decide)
        _ = s11.reg 2#5 := rfl
        _ = s10.reg 2#5 := reg11 2#5 (by decide)
        _ = s9.reg 2#5 := reg10 2#5 (by decide)
        _ = _ := pref.sp
    have frameAddr : s13.reg 2#5 + (2#6 +++ 0#3).zeroExtend 64 = frameSlot e := by
      rw [finishSp]; rfl
    have saveRam := frameAddr.symm ▸ stackWord
    have saveAlign := frameAddr.symm ▸ stackAlignment
    obtain ⟨m14, run13, board14, agrees14, sys14⟩ :=
      step_rvc_ldsp (p := .mainnet) board13 agrees13 placed alignment storedLoad
        40 pc13 (by decide) (by decide) 0x60c2#16 rfl (by decide) 2#6 1#5
        (decodeCompressed m13 board13.bare).2.2.2.2.2.2.2.1 saveRam saveAlign
    let s14 := cpuStep s13 iRestore
    change StateAgrees ramWindowPred m14 s14 at agrees14
    have pc14 : s14.pc = e.base + addr 42 := by
      change s13.pc + addr 2 = _
      exact pcAdd pc13
    have restored : s14.reg 1#5 = e.cpu.reg 1#5 := by
      change (cpuPut (cpuAdvance s13 2) 1#5 (read64Mem s13.mem (s13.reg 2#5 + (2#6 +++ 0#3).zeroExtend 64))).reg 1#5 = _
      rw [regPutSame _ _ _ (by decide), frameAddr, finishMem]
      simp only [resultMem, good, ite_true]
      have hnot : ∀ j < 8, ¬Within a.size 8 (frameSlot e + addr j) := by
        intro j hj hq
        have hi := fitsWord stackWord.noWrap hj
        rw [show addr (frameSlot e).toNat = frameSlot e by change BitVec.ofNat 64 _ = _; simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]] at hi
        exact (adm.stackApart _ (inStack _ hi)).2.2 hq
      simp only [read64Mem]
      have eq0 := store64Mem_outside (frameMem e) a.size (addr (byteSize a.preset n))
        he.2.2.2.1 (frameSlot e + addr 0) (hnot 0 (by decide))
      have eq1 := store64Mem_outside (frameMem e) a.size (addr (byteSize a.preset n))
        he.2.2.2.1 (frameSlot e + addr 1) (hnot 1 (by decide))
      have eq2 := store64Mem_outside (frameMem e) a.size (addr (byteSize a.preset n))
        he.2.2.2.1 (frameSlot e + addr 2) (hnot 2 (by decide))
      have eq3 := store64Mem_outside (frameMem e) a.size (addr (byteSize a.preset n))
        he.2.2.2.1 (frameSlot e + addr 3) (hnot 3 (by decide))
      have eq4 := store64Mem_outside (frameMem e) a.size (addr (byteSize a.preset n))
        he.2.2.2.1 (frameSlot e + addr 4) (hnot 4 (by decide))
      have eq5 := store64Mem_outside (frameMem e) a.size (addr (byteSize a.preset n))
        he.2.2.2.1 (frameSlot e + addr 5) (hnot 5 (by decide))
      have eq6 := store64Mem_outside (frameMem e) a.size (addr (byteSize a.preset n))
        he.2.2.2.1 (frameSlot e + addr 6) (hnot 6 (by decide))
      have eq7 := store64Mem_outside (frameMem e) a.size (addr (byteSize a.preset n))
        he.2.2.2.1 (frameSlot e + addr 7) (hnot 7 (by decide))
      simp only [show addr 0 = 0#64 from rfl, BitVec.add_zero] at eq0
      rw [eq0, eq1, eq2, eq3, eq4, eq5, eq6, eq7]
      exact hword
    obtain ⟨m15, run14, board15, agrees15, sys15⟩ :=
      step_rvc_addi16sp (p := .mainnet) board14 agrees14 placed alignment storedLoad
        42 pc14 (by decide) (by decide) 0x6105#16 rfl (by decide) 2#6
        (decodeCompressed m14 board14.bare).2.2.2.2.2.2.2.2.1
    let s15 := cpuStep s14 iUnframe
    change StateAgrees ramWindowPred m15 s15 at agrees15
    have raEven : (s15.reg 1#5).toNat % 2 = 0 := by
      rw [show s15.reg 1#5 = s14.reg 1#5 by
        change (cpuPut (cpuAdvance s14 2) 2#5 (s14.reg 2#5 + (2#6 +++ 0#4).signExtend 64)).reg 1#5 = _
        rw [regPutOther _ _ _ _ (by decide), cpuAdvance_reg], restored]
      exact hRA
    have pc15 : s15.pc = e.base + addr 44 := by
      change s14.pc + addr 2 = _
      exact pcAdd pc14
    obtain ⟨m16, run15, board16, agrees16, sys16⟩ :=
      step_rvc_jr_ra (p := .mainnet) board15 agrees15 placed alignment storedLoad
        44 pc15 (by decide) (by decide) 0x8082#16 rfl (by decide)
        (decodeCompressed m15 board15.bare).2.2.2.2.2.2.2.2.2 raEven
    let s16 := cpuStep s15 iReturn
    change StateAgrees ramWindowPred m16 s16 at agrees16
    have walk15 : SailWalk m15 s15 m16 s16 [mkEvent s15 iReturn] :=
      .last run15 rfl agrees16
    have walk14 := SailWalk.step run14 rfl agrees15 walk15
    have walk13 := SailWalk.step run13 rfl agrees14 walk14
    have walk12 := SailWalk.step run12 rfl agrees13 walk13
    have walk11 := SailWalk.step run11 rfl agrees12 walk12
    have walk10 := SailWalk.step run10 rfl agrees11 walk11
    have walk9 := SailWalk.step run9 rfl agrees10 walk10
    let f : Final := ⟨m16, s16⟩
    have retRa : f.cpu.reg 1#5 = e.cpu.reg 1#5 := by
      change (cpuPut (cpuAdvance s14 2) 2#5 (s14.reg 2#5 + (2#6 +++ 0#4).signExtend 64)).reg 1#5 = _
      rw [regPutOther _ _ _ _ (by decide), cpuAdvance_reg, restored]
    have retSp : f.cpu.reg 2#5 = e.cpu.reg 2#5 := by
      change (cpuPut (cpuAdvance s14 2) 2#5 (s14.reg 2#5 + (2#6 +++ 0#4).signExtend 64)).reg 2#5 = _
      rw [regPutSame _ _ _ (by decide)]
      change s13.reg 2#5 + 32#64 = _
      rw [finishSp, frameSP, BitVec.sub_add_cancel]
    have hRet : Returned e f := by
      refine ⟨retRa, ?_⟩
      intro r hr
      have hr' := hr
      simp [lp64dPreservedRegs] at hr'
      rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first
        | exact retSp
        | (simp (disch := decide) only [f, s16, s15, s14, s13, s12, s11, s10, cpuStep, regPutOther, cpuAdvance_reg]
           exact pref.preserved _ (by decide) (by decide) (by decide) (by decide) (by decide))
    have hStat : f.cpu.reg 10#5 = (if ok m a then 0 else 4) := by
      have ht : f.cpu.reg 10#5 = 0#64 := by
        change (cpuPut (cpuAdvance s14 2) 2#5 (s14.reg 2#5 + (2#6 +++ 0#4).signExtend 64)).reg 10#5 = _
        rw [regPutOther _ _ _ _ (by decide), cpuAdvance_reg]
        change (cpuPut (cpuAdvance s13 2) 1#5 (read64Mem s13.mem (s13.reg 2#5 + (2#6 +++ 0#3).zeroExtend 64))).reg 10#5 = _
        rw [regPutOther _ _ _ _ (by decide), cpuAdvance_reg, resultReg]
      exact ht.trans (ite_eq_left good).symm
    have hsys : SystemRegistersAgree e.sail f.sail :=
      ((((((pref.system.trans sys10).trans sys11).trans sys12).trans sys13).trans sys14).trans sys15).trans sys16
    refine ⟨⟨f, ?_, hRet, retRa, hsys, finishMem, hStat⟩⟩
    have frame9 : s9.reg 2#5 = frameSP e := pref.sp
    have frame10 : s10.reg 2#5 = frameSP e :=
      (reg10 2#5 (by decide)).trans frame9
    have frame11 : s11.reg 2#5 = frameSP e :=
      (reg11 2#5 (by decide)).trans frame10
    have frame12 : s12.reg 2#5 = frameSP e := frame11
    have framePop : s14.reg 2#5 = frameSP e := (regPutOther (cpuAdvance s13 2) 1#5 2#5 (read64Mem s13.mem (s13.reg 2#5 + (2#6 +++ 0#3).zeroExtend 64)) (by decide)).trans finishSp
    have frameFinal : s15.reg 2#5 = e.cpu.reg 2#5 := retSp
    have hEvents :
        [mkEvent s9 iScale,
         mkEvent s10 iAdd,
         mkEvent s11 iStore,
         mkEvent s12 iSuccess,
         mkEvent s13 iRestore,
         mkEvent s14 iUnframe,
         mkEvent s15 iReturn] = successEvents e a ++ suffixEvents e a := by
      simp only [successEvents, suffixEvents, hp, branchOffset, mkEvent, accesses,
        iScale, iAdd, iStore, iSuccess, iRestore, iUnframe, iReturn,
        pc9, pc10, pc11, pc12, pc13, pc14, pc15,
        frame9, frame10, frame11, frame12, finishSp, framePop, frameFinal, frameAddr,
        outputAddr, List.cons_append, List.nil_append]
      all_goals rfl
    have actual := pref.walk (hEvents ▸ walk9)
    simpa only [events, good, ite_true, List.nil_append, List.append_assoc] using actual
  · have pc9 : s9.pc = e.base + addr 40 := by
      simpa only [hp, branchOffset, good, ite_false] using pref.pc
    have resultReg : s9.reg 10#5 = 4#64 := pref.failed
    have finishMem : s9.mem = resultMem e m a := s9Mem.trans (ite_eq_right good).symm
    have finishSp : s9.reg 2#5 = frameSP e := pref.sp
    have frameAddr : s9.reg 2#5 + (2#6 +++ 0#3).zeroExtend 64 = frameSlot e := by
      rw [finishSp]; rfl
    have saveRam := frameAddr.symm ▸ stackWord
    have saveAlign := frameAddr.symm ▸ stackAlignment
    obtain ⟨m10, run9, board10, agrees10, sys10⟩ :=
      step_rvc_ldsp (p := .mainnet) board9 agrees9 placed alignment frLoad9
        40 pc9 (by decide) (by decide) 0x60c2#16 rfl (by decide) 2#6 1#5
        (decodeCompressed m9 board9.bare).2.2.2.2.2.2.2.1 saveRam saveAlign
    let s10 := cpuStep s9 iRestore
    change StateAgrees ramWindowPred m10 s10 at agrees10
    have pc10 : s10.pc = e.base + addr 42 := by
      change s9.pc + addr 2 = _
      exact pcAdd pc9
    have restored : s10.reg 1#5 = e.cpu.reg 1#5 := by
      change (cpuPut (cpuAdvance s9 2) 1#5 (read64Mem s9.mem (s9.reg 2#5 + (2#6 +++ 0#3).zeroExtend 64))).reg 1#5 = _
      rw [regPutSame _ _ _ (by decide), frameAddr, finishMem]
      exact (congrArg (fun mem => read64Mem mem (frameSlot e)) (ite_eq_right good)).trans hword
    obtain ⟨m11, run10, board11, agrees11, sys11⟩ :=
      step_rvc_addi16sp (p := .mainnet) board10 agrees10 placed alignment frLoad9
        42 pc10 (by decide) (by decide) 0x6105#16 rfl (by decide) 2#6
        (decodeCompressed m10 board10.bare).2.2.2.2.2.2.2.2.1
    let s11 := cpuStep s10 iUnframe
    change StateAgrees ramWindowPred m11 s11 at agrees11
    have raEven : (s11.reg 1#5).toNat % 2 = 0 := by
      rw [show s11.reg 1#5 = s10.reg 1#5 by
        change (cpuPut (cpuAdvance s10 2) 2#5 (s10.reg 2#5 + (2#6 +++ 0#4).signExtend 64)).reg 1#5 = _
        rw [regPutOther _ _ _ _ (by decide), cpuAdvance_reg], restored]
      exact hRA
    have pc11 : s11.pc = e.base + addr 44 := by
      change s10.pc + addr 2 = _
      exact pcAdd pc10
    obtain ⟨m12, run11, board12, agrees12, sys12⟩ :=
      step_rvc_jr_ra (p := .mainnet) board11 agrees11 placed alignment frLoad9
        44 pc11 (by decide) (by decide) 0x8082#16 rfl (by decide)
        (decodeCompressed m11 board11.bare).2.2.2.2.2.2.2.2.2 raEven
    let s12 := cpuStep s11 iReturn
    change StateAgrees ramWindowPred m12 s12 at agrees12
    have walk11 : SailWalk m11 s11 m12 s12 [mkEvent s11 iReturn] :=
      .last run11 rfl agrees12
    have walk10 := SailWalk.step run10 rfl agrees11 walk11
    have walk9 := SailWalk.step run9 rfl agrees10 walk10
    let f : Final := ⟨m12, s12⟩
    have retRa : f.cpu.reg 1#5 = e.cpu.reg 1#5 := by
      change (cpuPut (cpuAdvance s10 2) 2#5 (s10.reg 2#5 + (2#6 +++ 0#4).signExtend 64)).reg 1#5 = _
      rw [regPutOther _ _ _ _ (by decide), cpuAdvance_reg, restored]
    have retSp : f.cpu.reg 2#5 = e.cpu.reg 2#5 := by
      change (cpuPut (cpuAdvance s10 2) 2#5 (s10.reg 2#5 + (2#6 +++ 0#4).signExtend 64)).reg 2#5 = _
      rw [regPutSame _ _ _ (by decide)]
      change s9.reg 2#5 + 32#64 = _
      rw [finishSp, frameSP, BitVec.sub_add_cancel]
    have hRet : Returned e f := by
      refine ⟨retRa, ?_⟩
      intro r hr
      have hr' := hr
      simp [lp64dPreservedRegs] at hr'
      rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first
        | exact retSp
        | (simp (disch := decide) only [f, s12, s11, s10, cpuStep, regPutOther, cpuAdvance_reg]
           exact pref.preserved _ (by decide) (by decide) (by decide) (by decide) (by decide))
    have hStat : f.cpu.reg 10#5 = (if ok m a then 0 else 4) := by
      have ht : f.cpu.reg 10#5 = 4#64 := by
        change (cpuPut (cpuAdvance s10 2) 2#5 (s10.reg 2#5 + (2#6 +++ 0#4).signExtend 64)).reg 10#5 = _
        rw [regPutOther _ _ _ _ (by decide), cpuAdvance_reg]
        change (cpuPut (cpuAdvance s9 2) 1#5 (read64Mem s9.mem (s9.reg 2#5 + (2#6 +++ 0#3).zeroExtend 64))).reg 10#5 = _
        rw [regPutOther _ _ _ _ (by decide), cpuAdvance_reg, resultReg]
      exact ht.trans (ite_eq_right good).symm
    have hsys : SystemRegistersAgree e.sail f.sail :=
      ((pref.system.trans sys10).trans sys11).trans sys12
    refine ⟨⟨f, ?_, hRet, retRa, hsys, finishMem, hStat⟩⟩
    have frame9 : s9.reg 2#5 = frameSP e := pref.sp
    have framePop : s10.reg 2#5 = frameSP e := (regPutOther (cpuAdvance s9 2) 1#5 2#5 (read64Mem s9.mem (s9.reg 2#5 + (2#6 +++ 0#3).zeroExtend 64)) (by decide)).trans finishSp
    have frameFinal : s11.reg 2#5 = e.cpu.reg 2#5 := retSp
    have hEvents :
        [mkEvent s9 iRestore,
         mkEvent s10 iUnframe,
         mkEvent s11 iReturn] = suffixEvents e a := by
      simp only [suffixEvents, hp, branchOffset, mkEvent, accesses, iRestore, iUnframe, iReturn,
        pc9, pc10, pc11, frame9, framePop, frameFinal, frameAddr]
      all_goals rfl
    have actual := pref.walk (hEvents ▸ walk9)
    simpa only [events, good, ite_false, List.nil_append, List.append_assoc] using actual


private theorem replayMinimal (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : admitted e m a) (he : entry m a) (hp : a.preset = .minimal) :
    Nonempty (Replay e m a) := by
  obtain ⟨pref⟩ := replayPrefixMinimal e m a ha he hp
  obtain ⟨adm, _, _, placed, loaded, alignment, textSize, _, _, outputRam⟩ := ha
  have savedLoad := frameLoaded adm textSize placed loaded
  rw [hp] at placed textSize savedLoad
  let m9 := pref.sail
  let s9 := pref.s
  have board9 : ScalarBoard m9 := pref.board
  have agrees9 : StateAgrees ramWindowPred m9 s9 := pref.agrees
  have s9Mem : s9.mem = frameMem e := pref.mem
  have frLoad9 : CodeLoaded e.base .minimal s9.mem := s9Mem.symm ▸ savedLoad
  let n := u64At m a.validators
  have hval := u64At_lt m a.validators
  have hRA := adm.raEven
  have ⟨stackWord, stackAlignment, inStack⟩ := frameProps adm
  have hword := frameValue adm
  have outAlign : (addr a.size).toNat % 8 = 0 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show a.size < 2^64 by have h := he.2.2.2.1; unfold Fits at h; omega)]
    exact he.2.2.1
  by_cases good : ok m a
  · have pc9 : s9.pc = e.base + addr 28 := by
      simpa only [hp, branchOffset, good, ite_true] using pref.pc
    obtain ⟨m10, run9, board10, agrees10, sys10⟩ :=
      step_cslli (p := .minimal) board9 agrees9 placed alignment frLoad9
        28 pc9 (by decide) (by decide) 0x0296#16 rfl (by decide)
        (decodeCompressed m9 board9.bare).2.2.2.2.1
    let s10 := cpuStep s9 iScale
    change StateAgrees ramWindowPred m10 s10 at agrees10
    have pc10 : s10.pc = e.base + addr 30 := by
      change s9.pc + addr 2 = _
      exact pcAdd pc9
    obtain ⟨m11, run10, board11, agrees11, sys11⟩ :=
      step_cadd (p := .minimal) board10 agrees10 placed alignment frLoad9
        30 pc10 (by decide) (by decide) 0x929a#16 rfl (by decide)
        (decodeCompressed m10 board10.bare).2.2.2.2.2.1
    let s11 := cpuStep s10 iAdd
    change StateAgrees ramWindowPred m11 s11 at agrees11
    have pc11 : s11.pc = e.base + addr 32 := by
      change s10.pc + addr 2 = _
      exact pcAdd pc10
    have reg10 (q : Reg) (hq : q ≠ 5#5) : s10.reg q = s9.reg q :=
      regPutOther (cpuAdvance s9 2) 5#5 q (s9.reg 5#5 <<< (5 : Nat)) hq
    have reg11 (q : Reg) (hq : q ≠ 5#5) : s11.reg q = s10.reg q :=
      regPutOther (cpuAdvance s10 2) 5#5 q (s10.reg 5#5 + s10.reg 6#5) hq
    have outputAddr : s11.reg 11#5 + (0#12).signExtend 64 = addr a.size := by
      change s11.reg 11#5 + 0#64 = _
      rw [reg11 11#5 (by decide), reg10 11#5 (by decide), BitVec.add_zero]
      exact pref.outArg
    have storeRam := outputAddr.symm ▸ outputRam
    have storeAlign := outputAddr.symm ▸ outAlign
    obtain ⟨m12, run11, board12, agrees12, sys12⟩ :=
      step_base_store8 (p := .minimal) board11 agrees11 placed alignment frLoad9
        32 pc11 (by decide) (by decide) 0x0055b023#32 rfl (by decide) 0#12 5#5 11#5
        (decodeBase m11 board11.bare).2.2.2.2.2.2.2 storeRam storeAlign
    let s12 := cpuStep s11 iStore
    change StateAgrees ramWindowPred m12 s12 at agrees12
    have pc12 : s12.pc = e.base + addr 36 := by
      change s11.pc + addr 4 = _
      exact pcAdd pc11
    have outWord : s11.reg 5#5 = addr (byteSize a.preset n) := by
      change (cpuPut (cpuAdvance s10 2) 5#5 (s10.reg 5#5 + s10.reg 6#5)).reg 5#5 = _
      rw [regPutSame _ _ _ (by decide)]
      have sc : s10.reg 5#5 = addr n <<< (5 : Nat) := by
        calc s10.reg 5#5 = s9.reg 5#5 <<< (5 : Nat) :=
               regPutSame (cpuAdvance s9 2) 5#5 (s9.reg 5#5 <<< (5 : Nat)) (by decide)
          _ = _ := congrArg (fun w : Addr => w <<< (5 : Nat)) pref.count
      have bc : s10.reg 6#5 = addr (baseBytes a.preset) := by
        exact (reg10 6#5 (by decide)).trans pref.fixedSize
      rw [sc, bc, sizeWord a.preset n hval]
    have storedMem : s12.mem = store64Mem (frameMem e) (addr a.size) (addr (byteSize a.preset n)) := by
      change store64Mem s9.mem (s11.reg 11#5 + (0#12).signExtend 64) (s11.reg 5#5) = _
      rw [s9Mem, outputAddr, outWord]
    have storedLoad : CodeLoaded e.base .minimal s12.mem := by
      rw [storedMem]
      intro i hi
      let q := e.base + addr i
      have hi' : image e q := codeByte textSize placed hi
      rw [show store64Mem (frameMem e) (addr a.size) (addr (byteSize a.preset n)) q = frameMem e q from
        store64Mem_outside _ _ _ he.2.2.2.1 _ (fun hw => adm.dataApart _ hw hi')]
      exact savedLoad i hi
    obtain ⟨m13, run12, board13, agrees13, sys13⟩ :=
      step_rvc_li (p := .minimal) board12 agrees12 placed alignment storedLoad
        36 pc12 (by decide) (by decide) 0x4501#16 rfl (by decide) 0#6 10#5
        (decodeCompressed m12 board12.bare).2.2.2.2.2.2.1
    let s13 := cpuStep s12 iSuccess
    change StateAgrees ramWindowPred m13 s13 at agrees13
    have pc13 : s13.pc = e.base + addr 38 := by
      change s12.pc + addr 2 = _
      exact pcAdd pc12
    have resultReg : s13.reg 10#5 = 0#64 := by
      change (cpuPut (cpuAdvance s12 2) 10#5 0#64).reg 10#5 = _
      exact regPutSame _ _ _ (by decide)
    have finishMem : s13.mem = resultMem e m a := by
      change s12.mem = _
      exact storedMem.trans (ite_eq_left good).symm
    have finishSp : s13.reg 2#5 = frameSP e := by
      calc s13.reg 2#5 = s12.reg 2#5 := regPutOther (cpuAdvance s12 2) 10#5 2#5 0#64 (by decide)
        _ = s11.reg 2#5 := rfl
        _ = s10.reg 2#5 := reg11 2#5 (by decide)
        _ = s9.reg 2#5 := reg10 2#5 (by decide)
        _ = _ := pref.sp
    have frameAddr : s13.reg 2#5 + (2#6 +++ 0#3).zeroExtend 64 = frameSlot e := by
      rw [finishSp]; rfl
    have saveRam := frameAddr.symm ▸ stackWord
    have saveAlign := frameAddr.symm ▸ stackAlignment
    obtain ⟨m14, run13, board14, agrees14, sys14⟩ :=
      step_rvc_ldsp (p := .minimal) board13 agrees13 placed alignment storedLoad
        38 pc13 (by decide) (by decide) 0x60c2#16 rfl (by decide) 2#6 1#5
        (decodeCompressed m13 board13.bare).2.2.2.2.2.2.2.1 saveRam saveAlign
    let s14 := cpuStep s13 iRestore
    change StateAgrees ramWindowPred m14 s14 at agrees14
    have pc14 : s14.pc = e.base + addr 40 := by
      change s13.pc + addr 2 = _
      exact pcAdd pc13
    have restored : s14.reg 1#5 = e.cpu.reg 1#5 := by
      change (cpuPut (cpuAdvance s13 2) 1#5 (read64Mem s13.mem (s13.reg 2#5 + (2#6 +++ 0#3).zeroExtend 64))).reg 1#5 = _
      rw [regPutSame _ _ _ (by decide), frameAddr, finishMem]
      simp only [resultMem, good, ite_true]
      have hnot : ∀ j < 8, ¬Within a.size 8 (frameSlot e + addr j) := by
        intro j hj hq
        have hi := fitsWord stackWord.noWrap hj
        rw [show addr (frameSlot e).toNat = frameSlot e by change BitVec.ofNat 64 _ = _; simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]] at hi
        exact (adm.stackApart _ (inStack _ hi)).2.2 hq
      simp only [read64Mem]
      have eq0 := store64Mem_outside (frameMem e) a.size (addr (byteSize a.preset n))
        he.2.2.2.1 (frameSlot e + addr 0) (hnot 0 (by decide))
      have eq1 := store64Mem_outside (frameMem e) a.size (addr (byteSize a.preset n))
        he.2.2.2.1 (frameSlot e + addr 1) (hnot 1 (by decide))
      have eq2 := store64Mem_outside (frameMem e) a.size (addr (byteSize a.preset n))
        he.2.2.2.1 (frameSlot e + addr 2) (hnot 2 (by decide))
      have eq3 := store64Mem_outside (frameMem e) a.size (addr (byteSize a.preset n))
        he.2.2.2.1 (frameSlot e + addr 3) (hnot 3 (by decide))
      have eq4 := store64Mem_outside (frameMem e) a.size (addr (byteSize a.preset n))
        he.2.2.2.1 (frameSlot e + addr 4) (hnot 4 (by decide))
      have eq5 := store64Mem_outside (frameMem e) a.size (addr (byteSize a.preset n))
        he.2.2.2.1 (frameSlot e + addr 5) (hnot 5 (by decide))
      have eq6 := store64Mem_outside (frameMem e) a.size (addr (byteSize a.preset n))
        he.2.2.2.1 (frameSlot e + addr 6) (hnot 6 (by decide))
      have eq7 := store64Mem_outside (frameMem e) a.size (addr (byteSize a.preset n))
        he.2.2.2.1 (frameSlot e + addr 7) (hnot 7 (by decide))
      simp only [show addr 0 = 0#64 from rfl, BitVec.add_zero] at eq0
      rw [eq0, eq1, eq2, eq3, eq4, eq5, eq6, eq7]
      exact hword
    obtain ⟨m15, run14, board15, agrees15, sys15⟩ :=
      step_rvc_addi16sp (p := .minimal) board14 agrees14 placed alignment storedLoad
        40 pc14 (by decide) (by decide) 0x6105#16 rfl (by decide) 2#6
        (decodeCompressed m14 board14.bare).2.2.2.2.2.2.2.2.1
    let s15 := cpuStep s14 iUnframe
    change StateAgrees ramWindowPred m15 s15 at agrees15
    have raEven : (s15.reg 1#5).toNat % 2 = 0 := by
      rw [show s15.reg 1#5 = s14.reg 1#5 by
        change (cpuPut (cpuAdvance s14 2) 2#5 (s14.reg 2#5 + (2#6 +++ 0#4).signExtend 64)).reg 1#5 = _
        rw [regPutOther _ _ _ _ (by decide), cpuAdvance_reg], restored]
      exact hRA
    have pc15 : s15.pc = e.base + addr 42 := by
      change s14.pc + addr 2 = _
      exact pcAdd pc14
    obtain ⟨m16, run15, board16, agrees16, sys16⟩ :=
      step_rvc_jr_ra (p := .minimal) board15 agrees15 placed alignment storedLoad
        42 pc15 (by decide) (by decide) 0x8082#16 rfl (by decide)
        (decodeCompressed m15 board15.bare).2.2.2.2.2.2.2.2.2 raEven
    let s16 := cpuStep s15 iReturn
    change StateAgrees ramWindowPred m16 s16 at agrees16
    have walk15 : SailWalk m15 s15 m16 s16 [mkEvent s15 iReturn] :=
      .last run15 rfl agrees16
    have walk14 := SailWalk.step run14 rfl agrees15 walk15
    have walk13 := SailWalk.step run13 rfl agrees14 walk14
    have walk12 := SailWalk.step run12 rfl agrees13 walk13
    have walk11 := SailWalk.step run11 rfl agrees12 walk12
    have walk10 := SailWalk.step run10 rfl agrees11 walk11
    have walk9 := SailWalk.step run9 rfl agrees10 walk10
    let f : Final := ⟨m16, s16⟩
    have retRa : f.cpu.reg 1#5 = e.cpu.reg 1#5 := by
      change (cpuPut (cpuAdvance s14 2) 2#5 (s14.reg 2#5 + (2#6 +++ 0#4).signExtend 64)).reg 1#5 = _
      rw [regPutOther _ _ _ _ (by decide), cpuAdvance_reg, restored]
    have retSp : f.cpu.reg 2#5 = e.cpu.reg 2#5 := by
      change (cpuPut (cpuAdvance s14 2) 2#5 (s14.reg 2#5 + (2#6 +++ 0#4).signExtend 64)).reg 2#5 = _
      rw [regPutSame _ _ _ (by decide)]
      change s13.reg 2#5 + 32#64 = _
      rw [finishSp, frameSP, BitVec.sub_add_cancel]
    have hRet : Returned e f := by
      refine ⟨retRa, ?_⟩
      intro r hr
      have hr' := hr
      simp [lp64dPreservedRegs] at hr'
      rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first
        | exact retSp
        | (simp (disch := decide) only [f, s16, s15, s14, s13, s12, s11, s10, cpuStep, regPutOther, cpuAdvance_reg]
           exact pref.preserved _ (by decide) (by decide) (by decide) (by decide) (by decide))
    have hStat : f.cpu.reg 10#5 = (if ok m a then 0 else 4) := by
      have ht : f.cpu.reg 10#5 = 0#64 := by
        change (cpuPut (cpuAdvance s14 2) 2#5 (s14.reg 2#5 + (2#6 +++ 0#4).signExtend 64)).reg 10#5 = _
        rw [regPutOther _ _ _ _ (by decide), cpuAdvance_reg]
        change (cpuPut (cpuAdvance s13 2) 1#5 (read64Mem s13.mem (s13.reg 2#5 + (2#6 +++ 0#3).zeroExtend 64))).reg 10#5 = _
        rw [regPutOther _ _ _ _ (by decide), cpuAdvance_reg, resultReg]
      exact ht.trans (ite_eq_left good).symm
    have hsys : SystemRegistersAgree e.sail f.sail :=
      ((((((pref.system.trans sys10).trans sys11).trans sys12).trans sys13).trans sys14).trans sys15).trans sys16
    refine ⟨⟨f, ?_, hRet, retRa, hsys, finishMem, hStat⟩⟩
    have frame9 : s9.reg 2#5 = frameSP e := pref.sp
    have frame10 : s10.reg 2#5 = frameSP e :=
      (reg10 2#5 (by decide)).trans frame9
    have frame11 : s11.reg 2#5 = frameSP e :=
      (reg11 2#5 (by decide)).trans frame10
    have frame12 : s12.reg 2#5 = frameSP e := frame11
    have framePop : s14.reg 2#5 = frameSP e := (regPutOther (cpuAdvance s13 2) 1#5 2#5 (read64Mem s13.mem (s13.reg 2#5 + (2#6 +++ 0#3).zeroExtend 64)) (by decide)).trans finishSp
    have frameFinal : s15.reg 2#5 = e.cpu.reg 2#5 := retSp
    have hEvents :
        [mkEvent s9 iScale,
         mkEvent s10 iAdd,
         mkEvent s11 iStore,
         mkEvent s12 iSuccess,
         mkEvent s13 iRestore,
         mkEvent s14 iUnframe,
         mkEvent s15 iReturn] = successEvents e a ++ suffixEvents e a := by
      simp only [successEvents, suffixEvents, hp, branchOffset, mkEvent, accesses,
        iScale, iAdd, iStore, iSuccess, iRestore, iUnframe, iReturn,
        pc9, pc10, pc11, pc12, pc13, pc14, pc15,
        frame9, frame10, frame11, frame12, finishSp, framePop, frameFinal, frameAddr,
        outputAddr, List.cons_append, List.nil_append]
      all_goals rfl
    have actual := pref.walk (hEvents ▸ walk9)
    simpa only [events, good, ite_true, List.nil_append, List.append_assoc] using actual
  · have pc9 : s9.pc = e.base + addr 38 := by
      simpa only [hp, branchOffset, good, ite_false] using pref.pc
    have resultReg : s9.reg 10#5 = 4#64 := pref.failed
    have finishMem : s9.mem = resultMem e m a := s9Mem.trans (ite_eq_right good).symm
    have finishSp : s9.reg 2#5 = frameSP e := pref.sp
    have frameAddr : s9.reg 2#5 + (2#6 +++ 0#3).zeroExtend 64 = frameSlot e := by
      rw [finishSp]; rfl
    have saveRam := frameAddr.symm ▸ stackWord
    have saveAlign := frameAddr.symm ▸ stackAlignment
    obtain ⟨m10, run9, board10, agrees10, sys10⟩ :=
      step_rvc_ldsp (p := .minimal) board9 agrees9 placed alignment frLoad9
        38 pc9 (by decide) (by decide) 0x60c2#16 rfl (by decide) 2#6 1#5
        (decodeCompressed m9 board9.bare).2.2.2.2.2.2.2.1 saveRam saveAlign
    let s10 := cpuStep s9 iRestore
    change StateAgrees ramWindowPred m10 s10 at agrees10
    have pc10 : s10.pc = e.base + addr 40 := by
      change s9.pc + addr 2 = _
      exact pcAdd pc9
    have restored : s10.reg 1#5 = e.cpu.reg 1#5 := by
      change (cpuPut (cpuAdvance s9 2) 1#5 (read64Mem s9.mem (s9.reg 2#5 + (2#6 +++ 0#3).zeroExtend 64))).reg 1#5 = _
      rw [regPutSame _ _ _ (by decide), frameAddr, finishMem]
      exact (congrArg (fun mem => read64Mem mem (frameSlot e)) (ite_eq_right good)).trans hword
    obtain ⟨m11, run10, board11, agrees11, sys11⟩ :=
      step_rvc_addi16sp (p := .minimal) board10 agrees10 placed alignment frLoad9
        40 pc10 (by decide) (by decide) 0x6105#16 rfl (by decide) 2#6
        (decodeCompressed m10 board10.bare).2.2.2.2.2.2.2.2.1
    let s11 := cpuStep s10 iUnframe
    change StateAgrees ramWindowPred m11 s11 at agrees11
    have raEven : (s11.reg 1#5).toNat % 2 = 0 := by
      rw [show s11.reg 1#5 = s10.reg 1#5 by
        change (cpuPut (cpuAdvance s10 2) 2#5 (s10.reg 2#5 + (2#6 +++ 0#4).signExtend 64)).reg 1#5 = _
        rw [regPutOther _ _ _ _ (by decide), cpuAdvance_reg], restored]
      exact hRA
    have pc11 : s11.pc = e.base + addr 42 := by
      change s10.pc + addr 2 = _
      exact pcAdd pc10
    obtain ⟨m12, run11, board12, agrees12, sys12⟩ :=
      step_rvc_jr_ra (p := .minimal) board11 agrees11 placed alignment frLoad9
        42 pc11 (by decide) (by decide) 0x8082#16 rfl (by decide)
        (decodeCompressed m11 board11.bare).2.2.2.2.2.2.2.2.2 raEven
    let s12 := cpuStep s11 iReturn
    change StateAgrees ramWindowPred m12 s12 at agrees12
    have walk11 : SailWalk m11 s11 m12 s12 [mkEvent s11 iReturn] :=
      .last run11 rfl agrees12
    have walk10 := SailWalk.step run10 rfl agrees11 walk11
    have walk9 := SailWalk.step run9 rfl agrees10 walk10
    let f : Final := ⟨m12, s12⟩
    have retRa : f.cpu.reg 1#5 = e.cpu.reg 1#5 := by
      change (cpuPut (cpuAdvance s10 2) 2#5 (s10.reg 2#5 + (2#6 +++ 0#4).signExtend 64)).reg 1#5 = _
      rw [regPutOther _ _ _ _ (by decide), cpuAdvance_reg, restored]
    have retSp : f.cpu.reg 2#5 = e.cpu.reg 2#5 := by
      change (cpuPut (cpuAdvance s10 2) 2#5 (s10.reg 2#5 + (2#6 +++ 0#4).signExtend 64)).reg 2#5 = _
      rw [regPutSame _ _ _ (by decide)]
      change s9.reg 2#5 + 32#64 = _
      rw [finishSp, frameSP, BitVec.sub_add_cancel]
    have hRet : Returned e f := by
      refine ⟨retRa, ?_⟩
      intro r hr
      have hr' := hr
      simp [lp64dPreservedRegs] at hr'
      rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first
        | exact retSp
        | (simp (disch := decide) only [f, s12, s11, s10, cpuStep, regPutOther, cpuAdvance_reg]
           exact pref.preserved _ (by decide) (by decide) (by decide) (by decide) (by decide))
    have hStat : f.cpu.reg 10#5 = (if ok m a then 0 else 4) := by
      have ht : f.cpu.reg 10#5 = 4#64 := by
        change (cpuPut (cpuAdvance s10 2) 2#5 (s10.reg 2#5 + (2#6 +++ 0#4).signExtend 64)).reg 10#5 = _
        rw [regPutOther _ _ _ _ (by decide), cpuAdvance_reg]
        change (cpuPut (cpuAdvance s9 2) 1#5 (read64Mem s9.mem (s9.reg 2#5 + (2#6 +++ 0#3).zeroExtend 64))).reg 10#5 = _
        rw [regPutOther _ _ _ _ (by decide), cpuAdvance_reg, resultReg]
      exact ht.trans (ite_eq_right good).symm
    have hsys : SystemRegistersAgree e.sail f.sail :=
      ((pref.system.trans sys10).trans sys11).trans sys12
    refine ⟨⟨f, ?_, hRet, retRa, hsys, finishMem, hStat⟩⟩
    have frame9 : s9.reg 2#5 = frameSP e := pref.sp
    have framePop : s10.reg 2#5 = frameSP e := (regPutOther (cpuAdvance s9 2) 1#5 2#5 (read64Mem s9.mem (s9.reg 2#5 + (2#6 +++ 0#3).zeroExtend 64)) (by decide)).trans finishSp
    have frameFinal : s11.reg 2#5 = e.cpu.reg 2#5 := retSp
    have hEvents :
        [mkEvent s9 iRestore,
         mkEvent s10 iUnframe,
         mkEvent s11 iReturn] = suffixEvents e a := by
      simp only [suffixEvents, hp, branchOffset, mkEvent, accesses, iRestore, iUnframe, iReturn,
        pc9, pc10, pc11, frame9, framePop, frameFinal, frameAddr]
      all_goals rfl
    have actual := pref.walk (hEvents ▸ walk9)
    simpa only [events, good, ite_false, List.nil_append, List.append_assoc] using actual


theorem replay (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : admitted e m a) (he : entry m a) : Nonempty (Replay e m a) := by
  cases hp : a.preset with
  | mainnet => exact replayMainnet e m a ha he hp
  | minimal => exact replayMinimal e m a ha he hp

end Lantern.RISCV64.lantern_committee_cache_size
