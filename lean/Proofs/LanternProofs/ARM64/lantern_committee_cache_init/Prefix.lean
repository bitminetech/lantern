import LanternProofs.ARM64.lantern_committee_cache_init.Program
import LanternProofs.ARM64.lantern_committee_cache_size.Prefix

namespace Lantern.Proofs.ARM64.lantern_committee_cache_init

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Reference Lantern.Reference.CommitteeCacheInit
open Lantern.Reference.CommitteeCacheSize (baseBytes maxValidators)
open lantern_committee_cache_size (r pushFrame setFrame loadCount loadLow loadHigh invertBase shiftLimit
  setFailure compareCount setSuccess popFrame returnInst mkEvent spFrame frameMem frameNeg frameRestore
  doPush doSetFrame doLoad doLow doHigh doInvert doShift limitWord doCompare compareAbove
  frameSlots frameWrite wordAddr wordInRange isSPAligned liftStep canRead_of_perm_mono BytesRelation)

set_option maxRecDepth 4096
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

theorem byteInImage {e : Env} {p : Preset} {f : Fork} (hm : Match e p f)
    (hfit : e.base.toNat + e.textBytes ≤ 2 ^ 64) {i : Nat} (hi : i < e.prog.code.length) :
    image e (e.prog.base + addr i) := by
  have hb : e.prog.base = e.base := by rw [hm.2.2.2.1]; rfl
  have hn : e.prog.code.length = e.textBytes := by
    rw [hm.2.2.2.1, ofWords_code_length, Array.length_toList, wordCount, hm.2.2.1]
  have hadd : (e.base + addr i).toNat = e.base.toNat + i := by
    rw [BitVec.toNat_add]
    change (e.base.toNat + i % 2 ^ 64) % 2 ^ 64 = e.base.toNat + i
    rw [Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show e.base.toNat + i < 2 ^ 64 by omega)]
  unfold image Within
  rw [hb, hadd]
  omega

theorem loadAfterWrite {e : Env} {p : Preset} {f : Fork} {m m' : Arm64.Memory}
    {a : Lantern.Reference.Address → Prop} (h : BytesRelation m m' a) (hm : Match e p f)
    (hfit : e.base.toNat + e.textBytes ≤ 2 ^ 64)
    (hd : ∀ q, a q → ¬image e q) (hl : e.prog.CodeLoaded m) : e.prog.CodeLoaded m' := by
  rw [Arm64.Program.CodeLoaded] at hl ⊢
  obtain ⟨hal, hfit', hbytes⟩ := hl
  refine ⟨hal, hfit', fun i hi => ?_⟩
  let q := e.prog.base + addr i
  obtain ⟨hr, hp, hz⟩ := hbytes i hi
  exact ⟨(h.outside q (fun hq => hd q hq (byteInImage hm hfit hi))).trans hr,
    (h.perm q).trans hp, h.lazy q hz⟩

def ok (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  u64At m a.validators ≤ maxValidators a.preset

instance (m : Lantern.Reference.Memory) (a : Args) : Decidable (ok m a) :=
  inferInstanceAs (Decidable (_ ≤ _))

def prefixEvents (e : Env) (a : Args) : List Event :=
  let sp := spFrame e.state
  [⟨e.base, e.state.sp, [⟨true, sp, 8⟩, ⟨true, sp + 8#64, 8⟩], none⟩,
   ⟨e.base + 4, sp, [], none⟩,
   ⟨e.base + 8, sp, [⟨false, addr a.validators, 8⟩], none⟩] ++
    ((List.range 7).map fun i => ⟨e.base + addr (12 + i * 4), sp, [], none⟩)

structure Prefix (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  s : State
  baseWord : s.readReg64 (r 10) = addr (baseBytes a.preset)
  countWord : s.readReg64 (r 9) = addr (u64At m a.validators)
  countFits : u64At m a.validators < 2^64
  writeArg : s.readReg64 (r 1) = addr a.cache
  failed : s.readReg64 (r 0) = 4
  mem : s.mem = frameMem e.state
  pc : s.pc = e.base + 36
  sp : s.sp = spFrame e.state
  running : s.status = .Running
  vectors : s.vregs = e.state.vregs
  fpStatus : s.fpsr = e.state.fpsr
  preserved : ∀ k, ((19 ≤ k ∧ k ≤ 28) ∨ k = 18) →
    s.readReg64 (r k) = e.state.readReg64 (r k)
  branch : e.prog.evalInst overflowBranch s = if ok m a then s.advancePC else s.setPC (s.pc + 68)
  walk : ∀ {mid final : State} {evs : List Event},
    e.prog.evalInst overflowBranch s = mid →
    DWalk e.prog e.mkEvent 0 mid final evs →
    DWalk e.prog e.mkEvent 0 e.state final (prefixEvents e a ++ evs)

private theorem readAfterAdvance (s : State) (q : Reg) :
    s.advancePC.readReg64 q = s.readReg64 q := by cases q <;> rfl

private theorem readAfterFlags (s : State) (ps : PState) (q : Reg) :
    (s.setPState ps).readReg64 q = s.readReg64 q := by cases q <;> rfl

theorem replayPrefix (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : admitted e m a) (he : entry m a) : Nonempty (Prefix e m a) := by
  obtain ⟨hmatch, adm⟩ := ha
  let b := spFrame e.state
  let F := frameMem e.state
  let n := u64At m a.validators
  obtain ⟨hf0, hf1, hstk0, hstk1⟩ := frameSlots adm.stackBytes adm.stackRoom
  have rel := frameWrite adm.stackBytes adm.stackRoom
  have hloaded := loadAfterWrite rel hmatch adm.placed (fun q hq => (adm.stackApart q hq).1) adm.loaded
  have hi : e.state.readReg64 (r 0) = addr a.validators := adm.argRegs 0 (by simp [argsList])
  have hsp := isSPAligned e.state adm.spAligned
  have hwr0 := canWrite8_of_canWrite1 e.state.mem b
    (fun i hi' => (adm.stackPerm _ (hstk0 _ (wordInRange hf0 hi'))).2)
  have hwr1 := canWrite8_of_canWrite1 e.state.mem (b + 8#64)
    (fun i hi' => (adm.stackPerm _ (hstk1 _ (wordInRange hf1 hi'))).2)
  have hrd := canRead_of_perm_mono rel.perm rel.lazy _ _
    (canRead8_of_canRead1 e.state.mem (addr a.validators) (fun j hj => adm.readPerm _ (Or.inl (wordAddr he.2.1 hj))))
  have hn : (F.read64 (addr a.validators)).toNat = n := by
    have hb : (addr a.validators).toNat = a.validators := by
      have h := he.2.1; unfold Fits at h
      exact Nat.mod_eq_of_lt (by omega)
    rw [rel.read64 (by rw [hb]; exact he.2.1) (fun q hq hs => (adm.stackApart q hs).2.1 (Or.inl (by rwa [hb] at hq)))]
    exact read64_toNat_eq_u64At _ _ adm.memory _
  have countWord : F.read64 (addr a.validators) = addr n := by
    rw [← hn]
    simp
  have hnlt : n < 2^64 := hn ▸ (F.read64 (addr a.validators)).isLt
  have hlim : (addr (maxValidators a.preset)).toNat = maxValidators a.preset := by
    cases a.preset <;> decide
  let s0 := e.state
  let s1 := ((s0.setMem F).writeReg64 .sp b).advancePC
  let s2 := (s1.writeReg64 (r 29) b).advancePC
  let s3 := (s2.writeReg64 (r 9) (addr n)).advancePC
  let s4 := (s3.writeReg64 (r 10) (addr (baseBytes a.preset % 65536))).advancePC
  let s5 := (s4.writeReg64 (r 10) (addr (baseBytes a.preset))).advancePC
  let s6 := (s5.writeReg64 (r 11) (~~~(addr (baseBytes a.preset)))).advancePC
  let s7 := (s6.writeReg64 (r 11) (addr (maxValidators a.preset))).advancePC
  let s8 := (s7.writeReg64 (r 0) 4).advancePC
  let s9 := (s8.setPState (AddWithCarry64 (addr n) (~~~(addr (maxValidators a.preset))) true).2).advancePC
  have hstep0 : e.prog.evalInst pushFrame s0 = s1 := doPush _ _ hsp hwr0 hwr1
  have hstep1 : e.prog.evalInst setFrame s1 = s2 := doSetFrame _ _
  have hstep2 : e.prog.evalInst loadCount s2 = s3 := by
    rw [doLoad _ _ (show F.canRead (s0.readReg64 (r 0)) 8 = true by rwa [hi])]
    change (s2.writeReg64 (r 9) (F.read64 (s0.readReg64 (r 0)))).advancePC = _
    rw [hi, countWord]
  have hstep3 : e.prog.evalInst (loadLow a.preset) s3 = s4 := doLow _ _ _
  have hstep4 : e.prog.evalInst (loadHigh a.preset) s4 = s5 := doHigh _ _ _ rfl
  have hstep5 : e.prog.evalInst invertBase s5 = s6 := doInvert _ _
  have hstep6 : e.prog.evalInst shiftLimit s6 = s7 := by
    rw [doShift]
    change (s6.writeReg64 (r 11) ((~~~(addr (baseBytes a.preset))) >>> (5 : Nat))).advancePC = _
    rw [limitWord]
  have hstep7 : e.prog.evalInst setFailure s7 = s8 := rfl
  have hstep8 : e.prog.evalInst compareCount s8 = s9 := doCompare _ _
  have hb : e.prog.evalInst overflowBranch s9 =
      if ok m a then s9.advancePC else s9.setPC (s9.pc + 68) := by
    change (if ConditionHolds .HI s9.pstate then s9.setPC (s9.pc + 68) else s9.advancePC) = _
    change (if ConditionHolds .HI (AddWithCarry64 (addr n) (~~~(addr (maxValidators a.preset))) true).2 then _ else _) = _
    rw [compareAbove, hlim, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnlt]
    by_cases h : ok m a
    · have h' : ¬maxValidators a.preset < n := Nat.not_lt_of_ge h
      simp only [h, h', decide_false, Bool.false_eq_true, ite_false, ite_true]
    · have h' : maxValidators a.preset < n := Nat.lt_of_not_ge h
      simp only [h, h', decide_true, ite_false, ite_true]
  have pc0 : s0.pc = e.base + addr (4 * 0) := by rw [adm.pc, hmatch.2.1]
  have pc1 : s1.pc = e.base + addr (4 * 1) := by
    change s0.pc + 4#64 = _
    rw [pc0, BitVec.add_assoc]
    rfl
  have pc2 : s2.pc = e.base + addr (4 * 2) := by
    change s1.pc + 4#64 = _
    rw [pc1, BitVec.add_assoc]
    rfl
  have pc3 : s3.pc = e.base + addr (4 * 3) := by
    change s2.pc + 4#64 = _
    rw [pc2, BitVec.add_assoc]
    rfl
  have pc4 : s4.pc = e.base + addr (4 * 4) := by
    change s3.pc + 4#64 = _
    rw [pc3, BitVec.add_assoc]
    rfl
  have pc5 : s5.pc = e.base + addr (4 * 5) := by
    change s4.pc + 4#64 = _
    rw [pc4, BitVec.add_assoc]
    rfl
  have pc6 : s6.pc = e.base + addr (4 * 6) := by
    change s5.pc + 4#64 = _
    rw [pc5, BitVec.add_assoc]
    rfl
  have pc7 : s7.pc = e.base + addr (4 * 7) := by
    change s6.pc + 4#64 = _
    rw [pc6, BitVec.add_assoc]
    rfl
  have pc8 : s8.pc = e.base + addr (4 * 8) := by
    change s7.pc + 4#64 = _
    rw [pc7, BitVec.add_assoc]
    rfl
  have pc9 : s9.pc = e.base + addr (4 * 9) := by
    change s8.pc + 4#64 = _
    rw [pc8, BitVec.add_assoc]
    rfl
  have hf0 : e.prog.fetchMem s0.mem s0.pc = some pushFrame := fetch hmatch adm.loaded ⟨0, by decide⟩ pc0 rfl
  have hf1 : e.prog.fetchMem s1.mem s1.pc = some setFrame := fetch hmatch hloaded ⟨1, by decide⟩ pc1 rfl
  have hf2 : e.prog.fetchMem s2.mem s2.pc = some loadCount := fetch hmatch hloaded ⟨2, by decide⟩ pc2 rfl
  have hf3 : e.prog.fetchMem s3.mem s3.pc = some (loadLow a.preset) := fetch hmatch hloaded ⟨3, by decide⟩ pc3 rfl
  have hf4 : e.prog.fetchMem s4.mem s4.pc = some (loadHigh a.preset) := fetch hmatch hloaded ⟨4, by decide⟩ pc4 rfl
  have hf5 : e.prog.fetchMem s5.mem s5.pc = some invertBase := fetch hmatch hloaded ⟨5, by decide⟩ pc5 rfl
  have hf6 : e.prog.fetchMem s6.mem s6.pc = some shiftLimit := fetch hmatch hloaded ⟨6, by decide⟩ pc6 rfl
  have hf7 : e.prog.fetchMem s7.mem s7.pc = some setFailure := fetch hmatch hloaded ⟨7, by decide⟩ pc7 rfl
  have hf8 : e.prog.fetchMem s8.mem s8.pc = some compareCount := fetch hmatch hloaded ⟨8, by decide⟩ pc8 rfl
  have hf9 : e.prog.fetchMem s9.mem s9.pc = some overflowBranch := fetch hmatch hloaded ⟨9, by decide⟩ pc9 rfl
  have walkPrefix {mid final : State} {evs : List Event}
      (hs9 : e.prog.evalInst overflowBranch s9 = mid)
      (hw : DWalk e.prog e.mkEvent 0 mid final evs) :
      DWalk e.prog e.mkEvent 0 e.state final (prefixEvents e a ++ evs) := by
    have hw9 := liftStep hs9 adm.running hf9 rfl rfl hw
    have hw8 := liftStep hstep8 adm.running hf8 rfl rfl hw9
    have hw7 := liftStep hstep7 adm.running hf7 rfl rfl hw8
    have hw6 := liftStep hstep6 adm.running hf6 rfl rfl hw7
    have hw5 := liftStep hstep5 adm.running hf5 rfl rfl hw6
    have hw4 := liftStep hstep4 adm.running hf4 rfl rfl hw5
    have hw3 := liftStep hstep3 adm.running hf3 rfl rfl hw4
    have hw2 := liftStep hstep2 adm.running hf2 rfl rfl hw3
    have hw1 := liftStep hstep1 adm.running hf1 rfl rfl hw2
    have hw0 := liftStep hstep0 adm.running hf0 rfl rfl hw1
    have hevs : [e.mkEvent pushFrame s0, e.mkEvent setFrame s1, e.mkEvent loadCount s2, e.mkEvent (loadLow a.preset) s3, e.mkEvent (loadHigh a.preset) s4, e.mkEvent invertBase s5, e.mkEvent shiftLimit s6, e.mkEvent setFailure s7, e.mkEvent compareCount s8, e.mkEvent overflowBranch s9] = prefixEvents e a := by
      rw [hmatch.2.2.2.2]
      have hsp1 : s1.sp = b := rfl
      have hsp2 : s2.sp = b := rfl
      have hsp3 : s3.sp = b := rfl
      have hsp4 : s4.sp = b := rfl
      have hsp5 : s5.sp = b := rfl
      have hsp6 : s6.sp = b := rfl
      have hsp7 : s7.sp = b := rfl
      have hsp8 : s8.sp = b := rfl
      have hsp9 : s9.sp = b := rfl
      have hx0 : s2.readReg64 (r 0) = addr a.validators := hi
      simp only [mkEvent, prefixEvents, pc0, pc1, pc2, pc3, pc4, pc5, pc6, pc7, pc8, pc9,
        hsp1, hsp2, hsp3, hsp4, hsp5, hsp6, hsp7, hsp8, hsp9,
        dataAccesses, pushFrame, setFrame, loadCount, loadLow, loadHigh, invertBase, shiftLimit,
        setFailure, compareCount, overflowBranch, evalAddrMode, State.readReg64, b, s0]
      have hx0' : s2.regs.read 0#5 = addr a.validators := hx0
      have hneg : e.state.sp + 18446744073709551584#64 = spFrame e.state := frameNeg _
      simp [hneg, hx0', List.range_succ]
    simpa only [List.cons_append, List.nil_append, ← hevs] using hw0
  have read9 (q : Reg) : s9.readReg64 q = s8.readReg64 q := by
    simp only [s9, readAfterAdvance, readAfterFlags]
  have read8 (q : BitVec 5) (hq : q ≠ 0#5) :
      s8.readReg64 (.gpr q) = s7.readReg64 (.gpr q) := by
    simpa only [s8, readAfterAdvance, r] using writeReg64_readReg64_diff s7 0#5 q 4 hq
  have read7 (q : BitVec 5) (hq : q ≠ 11#5) :
      s7.readReg64 (.gpr q) = s6.readReg64 (.gpr q) := by
    simpa only [s7, readAfterAdvance, r] using
      writeReg64_readReg64_diff s6 11#5 q (addr (maxValidators a.preset)) hq
  have read6 (q : BitVec 5) (hq : q ≠ 11#5) :
      s6.readReg64 (.gpr q) = s5.readReg64 (.gpr q) := by
    simpa only [s6, readAfterAdvance, r] using
      writeReg64_readReg64_diff s5 11#5 q (~~~(addr (baseBytes a.preset))) hq
  have read5 (q : BitVec 5) (hq : q ≠ 10#5) :
      s5.readReg64 (.gpr q) = s4.readReg64 (.gpr q) := by
    simpa only [s5, readAfterAdvance, r] using
      writeReg64_readReg64_diff s4 10#5 q (addr (baseBytes a.preset)) hq
  have read4 (q : BitVec 5) (hq : q ≠ 10#5) :
      s4.readReg64 (.gpr q) = s3.readReg64 (.gpr q) := by
    simpa only [s4, readAfterAdvance, r] using
      writeReg64_readReg64_diff s3 10#5 q (addr (baseBytes a.preset % 65536)) hq
  have read3 (q : BitVec 5) (hq : q ≠ 9#5) :
      s3.readReg64 (.gpr q) = s2.readReg64 (.gpr q) := by
    simpa only [s3, readAfterAdvance, r] using writeReg64_readReg64_diff s2 9#5 q (addr n) hq
  have read2 (q : BitVec 5) (hq : q ≠ 29#5) :
      s2.readReg64 (.gpr q) = s1.readReg64 (.gpr q) := by
    simpa only [s2, readAfterAdvance, r] using writeReg64_readReg64_diff s1 29#5 q b hq
  have read1 (q : BitVec 5) : s1.readReg64 (.gpr q) = s0.readReg64 (.gpr q) := rfl
  have keep (q : BitVec 5) (h0 : q ≠ 0#5) (h11 : q ≠ 11#5) (h10 : q ≠ 10#5)
      (h9 : q ≠ 9#5) (h29 : q ≠ 29#5) : s9.readReg64 (.gpr q) = s0.readReg64 (.gpr q) :=
    (read9 _).trans ((read8 q h0).trans ((read7 q h11).trans ((read6 q h11).trans
      ((read5 q h10).trans ((read4 q h10).trans ((read3 q h9).trans
        ((read2 q h29).trans (read1 q))))))))
  have preserved9 : ∀ k, ((19 ≤ k ∧ k ≤ 28) ∨ k = 18) →
      s9.readReg64 (r k) = e.state.readReg64 (r k) := by
    intro k hk
    have hne (i : Nat) (hi : i = 29 ∨ i ≤ 11) : BitVec.ofNat 5 k ≠ BitVec.ofNat 5 i := by
      intro h
      have hn := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at hn
      omega
    exact keep (BitVec.ofNat 5 k) (hne 0 (by decide)) (hne 11 (by decide))
      (hne 10 (by decide)) (hne 9 (by decide)) (hne 29 (by decide))
  have base5 : s5.readReg64 (.gpr 10#5) = addr (baseBytes a.preset) := by
    simpa only [s5, readAfterAdvance, r] using
      writeReg64_readReg64_same s4 10#5 (by decide) (addr (baseBytes a.preset))
  have count3 : s3.readReg64 (.gpr 9#5) = addr n := by
    simpa only [s3, readAfterAdvance, r] using writeReg64_readReg64_same s2 9#5 (by decide) (addr n)
  have status8 : s8.readReg64 (.gpr 0#5) = 4 := by
    simpa only [s8, readAfterAdvance, r] using writeReg64_readReg64_same s7 0#5 (by decide) 4
  have baseHere : s9.readReg64 (r 10) = addr (baseBytes a.preset) :=
    (read9 _).trans ((read8 10#5 (by decide)).trans ((read7 10#5 (by decide)).trans
      ((read6 10#5 (by decide)).trans base5)))
  have countHere : s9.readReg64 (r 9) = addr n :=
    (read9 _).trans ((read8 9#5 (by decide)).trans ((read7 9#5 (by decide)).trans
      ((read6 9#5 (by decide)).trans ((read5 9#5 (by decide)).trans
        ((read4 9#5 (by decide)).trans count3)))))
  have writeArg : s9.readReg64 (r 1) = addr a.cache :=
    (keep 1#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (adm.argRegs 1 (by simp [argsList]))
  have failed : s9.readReg64 (r 0) = 4 := (read9 _).trans status8
  exact ⟨⟨s9, baseHere, countHere, hnlt, writeArg, failed, rfl, pc9, rfl, adm.running, rfl, rfl,
    preserved9, hb, walkPrefix⟩⟩


end Lantern.Proofs.ARM64.lantern_committee_cache_init
