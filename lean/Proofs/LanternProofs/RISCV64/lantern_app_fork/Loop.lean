import LanternProofs.RISCV64.lantern_app_fork.Steps

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_app_fork

open LeanRV64D Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.AppFork Lantern.Contract
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.RISCV64.lantern_node_pending (addi)
open lantern_app_store_slot (aluCpu branchCpu retireBeq retireAdd retireAddi retireSrl bytePermissions shift alu branch)

set_option maxRecDepth 12000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

def slotEpoch (m : Memory) (a : Args) : Nat := epoch a.preset (u64At m a.slot)

theorem slotEpoch_lt (m : Memory) (a : Args) : slotEpoch m a < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.div_le_self ..) (u64At_lt m _)

def loopTrace (e : Env) (m : Memory) (a : Args) : Nat → List Event
  | 0 => [quietEvent e 3]
  | k+1 =>
    [quietEvent e 3, quietEvent e 4, readEvent e 5 (a.schedule + 16 * (k+1)), quietEvent e 6] ++
      if u64At m (a.schedule + 16 * (k+1)) ≤ slotEpoch m a then []
      else [quietEvent e 7, quietEvent e 8] ++ loopTrace e m a k

theorem loopTrace_bound (e : Env) (m : Memory) (a : Args) :
    ∀ k, (loopTrace e m a k).length ≤ 6 * k + 1
  | 0 => by simp [loopTrace]
  | k+1 => by
    simp only [loopTrace]
    split
    · simp; omega
    · have h := loopTrace_bound e m a k
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega

theorem alignedWord (base off : Nat) (hfit : Fits (base+off) 8)
    (hal : base % 8 = 0) (hoff : off % 8 = 0) : (addr (base+off)).toNat % 8 = 0 := by
  unfold Fits at hfit
  have hlt : base + off < 2^64 := by omega
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  omega

theorem withinWord {base off n j : Nat} (hfit : Fits base n) (sub : off + j < n) :
    Within base n (addr (base + off) + addr j) := by
  unfold Fits at hfit
  rw [← BitVec.ofNat_add]
  unfold Within
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

theorem baseline {e : Env} {ref : Memory} {a : Args} (ha : admitted e ref a) :
    At e a.preset e.sail e.cpu 0 := by
  obtain ⟨match_, adm, _, _, _⟩ := ha
  refine ⟨⟨match_.board ▸ adm.board, match_.view ▸ adm.view,
    fun _ _ => rfl, match_.placed ▸ adm.placed, fun _ _ => rfl⟩, ?_⟩
  rw [adm.pc, match_.entryOffset]
  rfl

theorem executePrefix (e : Env) (m : Memory) (a : Args) (hent : Entry m a) (ha : admitted e m a) :
    ∃ n t, At e a.preset n t 3 ∧ t.mem = m ∧ get t 5 = addr (slotEpoch m a) ∧
      get t 6 = addr (16 * 7) ∧
      Fragment e e.sail e.cpu n t [readEvent e 0 a.slot, quietEvent e 1, quietEvent e 2] := by
  have pos := baseline ha
  have source : e.cpu.reg 10 = addr a.slot := ha.2.1.argRegs 0 (by simp [argsList])
  have mem0 : e.cpu.mem = m := funext ha.2.1.memory
  have ha0 : (addr a.slot).toNat % 8 = 0 := by
    simpa only [Nat.add_zero] using alignedWord a.slot 0 (by simpa using hent.slotFits) hent.slotAligned (by decide)
  have hr : canReadSpan e.canRead (addr a.slot) 8 = true :=
    bytePermissions (fun j hj => ha.2.1.readPerm _ (Or.inl (by
      simpa only [Nat.add_zero] using withinWord (off := 0) hent.slotFits (by omega : 0+j < 8))))
  obtain ⟨m1, p1, w0⟩ := loadWord (i := ⟨0, by decide⟩) pos 10 5 a.slot
    (by cases a.preset <;> rfl) source hent.slotFits ha0 ha.2.2.1 hr (by decide)
  rw [mem0] at p1 w0
  let s1 := aluCpu e.cpu 5 (addr (u64At m a.slot))
  have shiftEq : get s1 5 >>> epochShift a.preset = addr (slotEpoch m a) := by
    rw [getAluSame _ _ _ (by decide)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u64At_lt m _),
      Nat.mod_eq_of_lt (slotEpoch_lt m a)]
    rfl
  let s2 := aluCpu s1 5 (addr (slotEpoch m a))
  have hs : atIns a.preset 1 = shift 5 5 (BitVec.ofNat 6 (epochShift a.preset)) .SRLI := by cases a.preset <;> rfl
  have ht : (BitVec.ofNat 6 (epochShift a.preset)).toNat = epochShift a.preset := by cases a.preset <;> decide
  have retired : Retired e.canRead m1 s1 (atIns a.preset 1) := by
    rw [hs]
    exact retireSrl _ _ p1.core.agrees p1.core.board 5 5 _
  obtain ⟨m2, p2, w1⟩ := liftALU (i := ⟨1, by decide⟩) p1 retired (by rw [hs]; rfl)
    (by rw [hs]; rfl) 5 (addr (slotEpoch m a)) (by decide) (by
      rw [hs]; change aluCpu s1 5 (get s1 5 >>> (BitVec.ofNat 6 (epochShift a.preset)).toNat) = s2
      rw [ht, shiftEq])
  let s3 := aluCpu s2 6 (addr (16 * 7))
  have h2 : atIns a.preset 2 = addi 6 0 112 := by cases a.preset <;> rfl
  have retired2 : Retired e.canRead m2 s2 (atIns a.preset 2) := by
    rw [h2]; exact retireAddi _ _ p2.core.agrees p2.core.board 6 0 112
  obtain ⟨m3, p3, w2⟩ := liftALU (i := ⟨2, by decide⟩) p2 retired2 (by rw [h2]; rfl)
    (by rw [h2]; rfl) 6 (addr (16 * 7)) (by decide) (by rw [h2]; rfl)
  refine ⟨m3, s3, p3, ?_, ?_, getAluSame _ _ _ (by decide), ?_⟩
  · simpa only [s3, s2, s1, aluCpu, cpuPut_mem, cpuAdvance_mem] using mem0
  · simp (discharger := decide) only [s3, s2, getAluOther, getAluSame]
  · exact fragmentAppend w0 (fragmentAppend w1 w2)

theorem executeLoop (e : Env) (m : Memory) (a : Args) (hent : Entry m a) (ha : admitted e m a) :
    ∀ (k : Nat), k ≤ 7 → ∀ (machine : SailMachine) (s : CPU),
      At e a.preset machine s 3 → s.mem = m →
      get s 5 = addr (slotEpoch m a) → get s 6 = addr (16 * k) →
      ∃ n t, At e a.preset n t 9 ∧ t.mem = m ∧
        get t 6 = addr (16 * select m a.schedule (slotEpoch m a) k) ∧
        Fragment e machine s n t (loopTrace e m a k)
  | 0, _, mach, s, pos, mem, _, index => by
    have h3 : atIns a.preset 3 = branch 6 0 24 .BEQ := by cases a.preset <;> rfl
    have retired : Retired e.canRead mach s (atIns a.preset 3) := by
      rw [h3]; exact retireBeq _ _ pos.core.agrees pos.core.board 6 0 24
        (by decide) (Even (i := ⟨3, by decide⟩) pos)
    let t := {s with pc := pcAt e 9}
    have sem : cpuStep s (atIns a.preset 3) = t := by
      rw [h3]; change branchCpu s (p := get s 6 = get s 0) 24 = t
      have hz : get s 6 = get s 0 := index
      unfold branchCpu; rw [ite_eq_left hz]
      exact congrArg (fun pc => {s with pc := pc}) (displace (i := 3) (j := 9) pos.pc 24 (by decide))
    obtain ⟨n, pt, w3⟩ := liftJump (i := ⟨3, by decide⟩) pos retired (by rw [h3]; rfl)
      (by rw [h3]; rfl) sem
    exact ⟨n, t, pt, mem, index, w3⟩
  | k+1, hk, mach, s, pos, mem, eqEpoch, index => by
    have h3 : atIns a.preset 3 = branch 6 0 24 .BEQ := by cases a.preset <;> rfl
    have retired : Retired e.canRead mach s (atIns a.preset 3) := by
      rw [h3]; exact retireBeq _ _ pos.core.agrees pos.core.board 6 0 24
        (by decide) (Even (i := ⟨3, by decide⟩) pos)
    let s4 := {s with pc := pcAt e 4}
    have sem : cpuStep s (atIns a.preset 3) = s4 := by
      rw [h3]; change branchCpu s (p := get s 6 = get s 0) 24 = s4
      have hz : get s 6 ≠ get s 0 := by
        rw [index]
        intro h
        have hv := congrArg BitVec.toNat h
        change 16 * (k+1) % 2^64 = 0 at hv
        rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
      unfold branchCpu; rw [ite_eq_right hz, increment pos.pc]
    obtain ⟨m4, p4, w3⟩ := liftJump (i := ⟨3, by decide⟩) pos retired (by rw [h3]; rfl)
      (by rw [h3]; rfl) sem
    let off := 16 * (k+1)
    let loc := a.schedule + off
    have source : get s4 11 = addr a.schedule :=
      (p4.core.keptReg 11 (by decide)).trans (ha.2.1.argRegs 1 (by simp [argsList]))
    have pointer : get s4 11 + get s4 6 = addr loc := by
      rw [source, getBranch, index]; exact (BitVec.ofNat_add ..).symm
    let s5 := aluCpu s4 7 (addr loc)
    have h4 : atIns a.preset 4 = alu 7 11 6 .ADD := by cases a.preset <;> rfl
    have r4 : Retired e.canRead m4 s4 (atIns a.preset 4) := by
      rw [h4]; exact retireAdd _ _ p4.core.agrees p4.core.board 7 11 6
    obtain ⟨m5, p5, w4⟩ := liftALU (i := ⟨4, by decide⟩) p4 r4 (by rw [h4]; rfl)
      (by rw [h4]; rfl) 7 (addr loc) (by decide) (by
        rw [h4]; change aluCpu s4 7 (get s4 11 + get s4 6) = s5; rw [pointer])
    have hsub : off + 8 ≤ scheduleBytes := by unfold off scheduleBytes; omega
    have hfit : Fits loc 8 := by
      have hh := hent.scheduleFits; unfold Fits at hh ⊢; dsimp [loc]; omega
    have win : RAMWindow (addr loc) 8 := by
      rw [show addr loc = addr a.schedule + addr off from BitVec.ofNat_add ..]
      exact ha.2.2.2.1.offset hsub
    have hal := alignedWord a.schedule off hfit hent.scheduleAligned (by unfold off; omega)
    have perm : canReadSpan e.canRead (addr loc) 8 = true := bytePermissions (fun j hj =>
      ha.2.1.readPerm _ (Or.inr (withinWord hent.scheduleFits (by omega : off + j < scheduleBytes))))
    have mem5 : s5.mem = m := by simpa only [s5, s4, aluCpu, cpuPut_mem, cpuAdvance_mem] using mem
    obtain ⟨m6, p6, w5⟩ := loadWord (i := ⟨5, by decide⟩) p5 7 7 loc
      (by cases a.preset <;> rfl) (getAluSame _ _ _ (by decide)) hfit hal win perm (by decide)
    rw [mem5] at p6 w5
    let s6 := aluCpu s5 7 (addr (u64At m loc))
    have h6 : atIns a.preset 6 = branch 5 7 12 .BGEU := by cases a.preset <;> rfl
    have r6 : Retired e.canRead m6 s6 (atIns a.preset 6) := by
      rw [h6]; exact retireBgeu _ _ p6.core.agrees p6.core.board 5 7 12 (by decide)
        (Even (i := ⟨6, by decide⟩) p6)
    have ec : get s6 5 = addr (slotEpoch m a) := by
      simp (discharger := decide) only [s6, s5, s4, getAluOther, getBranch, eqEpoch]
    have gc : get s6 6 = addr (16 * (k+1)) := by
      simp (discharger := decide) only [s6, s5, s4, getAluOther, getBranch, index]
    have flag : (get s6 7).toNat ≤ (get s6 5).toNat ↔ u64At m loc ≤ slotEpoch m a := by
      rw [getAluSame _ _ _ (by decide), ec]
      simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u64At_lt m _),
        Nat.mod_eq_of_lt (slotEpoch_lt m a)]
    by_cases hit : u64At m loc ≤ slotEpoch m a
    · let t := {s6 with pc := pcAt e 9}
      have sem6 : cpuStep s6 (atIns a.preset 6) = t := by
        rw [h6]; change branchCpu s6 (p := (get s6 7).toNat ≤ (get s6 5).toNat) 12 = t
        unfold branchCpu; rw [ite_eq_left (flag.mpr hit)]
        exact congrArg (fun pc => {s6 with pc := pc}) (displace (i := 6) (j := 9) p6.pc 12 (by decide))
      obtain ⟨n, pt, w6⟩ := liftJump (i := ⟨6, by decide⟩) p6 r6 (by rw [h6]; rfl)
        (by rw [h6]; rfl) sem6
      refine ⟨n, t, pt, mem5, ?_, ?_⟩
      · simpa only [select, show u64At m (a.schedule + 16 * (k+1)) ≤ slotEpoch m a from hit,
          ↓reduceIte] using (show get t 6 = _ from gc)
      · simpa only [loopTrace, show u64At m (a.schedule + 16 * (k+1)) ≤ slotEpoch m a from hit,
          ↓reduceIte, List.append_nil, List.cons_append, List.nil_append] using
            fragmentAppend w3 (fragmentAppend w4 (fragmentAppend w5 w6))
    · let s7 := {s6 with pc := pcAt e 7}
      have sem6 : cpuStep s6 (atIns a.preset 6) = s7 := by
        rw [h6]; change branchCpu s6 (p := (get s6 7).toNat ≤ (get s6 5).toNat) 12 = s7
        unfold branchCpu; rw [ite_eq_right (fun h => hit (flag.mp h)), increment p6.pc]
      obtain ⟨m7, p7, w6⟩ := liftJump (i := ⟨6, by decide⟩) p6 r6 (by rw [h6]; rfl)
        (by rw [h6]; rfl) sem6
      let s8 := aluCpu s7 6 (addr (16 * k))
      have h7 : atIns a.preset 7 = addi 6 6 (-16) := by cases a.preset <;> rfl
      have r7 : Retired e.canRead m7 s7 (atIns a.preset 7) := by
        rw [h7]; exact retireAddi _ _ p7.core.agrees p7.core.board 6 6 (-16)
      obtain ⟨m8, p8, w7⟩ := liftALU (i := ⟨7, by decide⟩) p7 r7 (by rw [h7]; rfl)
        (by rw [h7]; rfl) 6 (addr (16*k)) (by decide) (by
          rw [h7]; change aluCpu s7 6 (get s7 6 + (-16#64)) = s8
          rw [getBranch, gc]
          have hidx : addr (16 * (k+1)) + (-16#64) = addr (16*k) := by
            change BitVec.ofNat 64 (16 * (k+1)) + _ = _
            rw [Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]
            simp
          rw [hidx])
      let again := {s8 with pc := pcAt e 3}
      have h8 : atIns a.preset 8 = jump := by cases a.preset <;> rfl
      have r8 : Retired e.canRead m8 s8 (atIns a.preset 8) := by
        rw [h8]; exact retireJump _ _ p8.core.agrees p8.core.board (Even (i := ⟨8, by decide⟩) p8)
      have sem8 : cpuStep s8 (atIns a.preset 8) = again := by
        rw [h8]; change {s8 with pc := s8.pc + (-20#64)} = again
        exact congrArg (fun pc => {s8 with pc := pc}) (displace (i := 8) (j := 3) p8.pc (-20) (by decide))
      obtain ⟨ma, pa, w8⟩ := liftJump (i := ⟨8, by decide⟩) p8 r8 (by rw [h8]; rfl)
        (by rw [h8]; rfl) sem8
      have mema : again.mem = m := by simpa only [again, s8, s7, s6, aluCpu, cpuPut_mem, cpuAdvance_mem] using mem5
      have era : get again 5 = addr (slotEpoch m a) := by
        simp (discharger := decide) only [again, s8, s7, getBranch, getAluOther, ec]
      have gia : get again 6 = addr (16*k) := by
        simp (discharger := decide) only [again, s8, getBranch, getAluSame]
      obtain ⟨n, t, pt, mt, rt, tail⟩ := executeLoop e m a hent ha k (by omega) ma again pa mema era gia
      refine ⟨n, t, pt, mt, ?_, ?_⟩
      · simpa only [select, show ¬ (u64At m (a.schedule + 16 * (k+1)) ≤ slotEpoch m a) from hit,
          ↓reduceIte] using rt
      · simpa only [loopTrace, show ¬ (u64At m (a.schedule + 16 * (k+1)) ≤ slotEpoch m a) from hit,
          ↓reduceIte, List.cons_append, List.nil_append] using
            fragmentAppend w3 (fragmentAppend w4 (fragmentAppend w5
              (fragmentAppend w6 (fragmentAppend w7 (fragmentAppend w8 tail)))))

end Lantern.Proofs.RISCV64.lantern_app_fork
