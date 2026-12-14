import LanternProofs.RISCV64.lantern_merkle_add.ScalarSteps

/-! 32-byte copies from the physically loaded caller. -/
noncomputable section
namespace Lantern.Proofs.RISCV64.lantern_merkle_add

open LeanRV64D LeanRV64D.Functions
open Sail.ConcurrencyInterfaceV1
open Lantern.Models.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Reference
open Lantern.Reference.MerkleAdd

private theorem bv_ofNat_add (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod]

theorem addr_toNat_eq_of_lt {x : Nat} (hx : x < 2 ^ 64) : (addr x).toNat = x := by
  unfold addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]

theorem addr_add_eq_nat {x y : Nat} (_hxy : x + y < 2 ^ 64) :
    addr x + BitVec.ofNat 64 y = addr (x + y) :=
  (BitVec.ofNat_add x y).symm

private theorem read64Mem_extractLsb_eq (mem : Lantern.Reference.Memory) (srcNat : Nat)
    (hfit : Fits srcNat 8) (j : Nat) (hj : j < 8) :
    (read64Mem mem (addr srcNat)).extractLsb' (8 * j) 8 = mem (addr (srcNat + j)) := by
  rw [read64Mem_eq_ofNat_u64At mem srcNat hfit]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (u64At_lt mem srcNat)]
  have hb : ∀ k, (mem (addr (srcNat + k))).toNat < 256 := fun k => (mem _).isLt
  have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3
  have b4 := hb 4; have b5 := hb 5; have b6 := hb 6; have b7 := hb 7
  have hu : u64At mem srcNat =
      (mem (addr (srcNat + 0))).toNat + 256 * ((mem (addr (srcNat + 1))).toNat + 256 * ((mem (addr (srcNat + 2))).toNat + 256 *
      ((mem (addr (srcNat + 3))).toNat + 256 * ((mem (addr (srcNat + 4))).toNat + 256 * ((mem (addr (srcNat + 5))).toNat + 256 *
      ((mem (addr (srcNat + 6))).toNat + 256 * (mem (addr (srcNat + 7))).toNat)))))) := by
    simp only [u64At, readLE, byteAt, UInt8.toNat, Nat.mul_zero, Nat.add_zero]
  rw [hu]
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at * <;> omega

private theorem codeLoaded_write_outside {base shaBase : Addr} {mem : Lantern.Reference.Memory}
    (hplaced : RAMWindow base 274) (hload : CallerLoaded base shaBase mem)
    {dstNat len : Nat} (_hfit : Fits dstNat len)
    (hapart : ∀ p, Within dstNat len p → ¬Within base.toNat 272 p)
    {mem' : Lantern.Reference.Memory}
    (hpres : ∀ p, ¬Within dstNat len p → mem' p = mem p) :
    CallerLoaded base shaBase mem' := by
  intro j hj
  have hno := hplaced.noWrap
  have hin : Within base.toNat 272 (base + BitVec.ofNat 64 j) := by
    unfold Within
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [hpres _ (fun hw => hapart _ hw hin), hload j hj]

private theorem holdsRoot_copy32_mem {mem : Lantern.Reference.Memory}
    {srcNat dstNat : Nat} (hfitSrc : Fits srcNat 32) (hfitDst : Fits dstNat 32)
    (r : Root) (hr : HoldsRoot mem srcNat r) :
    let dst := addr dstNat
    let src := addr srcNat
    let m1 := store64Mem mem dst (read64Mem mem src)
    let m2 := store64Mem m1 (dst + 8#64) (read64Mem mem (src + 8#64))
    let m3 := store64Mem m2 (dst + 16#64) (read64Mem mem (src + 16#64))
    let m4 := store64Mem m3 (dst + 24#64) (read64Mem mem (src + 24#64))
    HoldsRoot m4 dstNat r ∧
    (∀ p, ¬Within dstNat 32 p → m4 p = mem p) := by
  intro dst src m1 m2 m3 m4
  unfold Fits at hfitSrc hfitDst
  have hd_fit (k : Nat) (hk : k + 8 ≤ 32) : Fits (dstNat + k) 8 := by unfold Fits; omega
  have hd_eq (k : Nat) (hk : k + 8 ≤ 32) : addr (dstNat + k) = dst + BitVec.ofNat 64 k :=
    (addr_add_eq_nat (by omega)).symm
  have hs_eq (k : Nat) (hk : k + 8 ≤ 32) : addr (srcNat + k) = src + BitVec.ofNat 64 k :=
    (addr_add_eq_nat (by omega)).symm
  have nw (k : Nat) (hk : k + 8 ≤ 32) (p : Addr) (hp : ¬Within dstNat 32 p) :
      ¬Within (dstNat + k) 8 p := by
    intro h; apply hp; unfold Within at h ⊢; omega
  have hpres : ∀ p, ¬Within dstNat 32 p → m4 p = mem p := by
    intro p hp
    dsimp only [m4, m3, m2, m1]
    rw [← hd_eq 24 (by omega), store64Mem_outside _ (dstNat + 24) _ (hd_fit 24 (by omega)) p (nw 24 (by omega) p hp)]
    rw [← hd_eq 16 (by omega), store64Mem_outside _ (dstNat + 16) _ (hd_fit 16 (by omega)) p (nw 16 (by omega) p hp)]
    rw [← hd_eq 8 (by omega), store64Mem_outside _ (dstNat + 8) _ (hd_fit 8 (by omega)) p (nw 8 (by omega) p hp)]
    exact store64Mem_outside _ dstNat _ (hd_fit 0 (by omega)) p (nw 0 (by omega) p hp)
  refine ⟨?_, hpres⟩
  have hbyte (i : Nat) (hi : i < 32) : m4 (addr (dstNat + i)) = mem (addr (srcNat + i)) := by
    have hdisj (b : Nat) (hb : b + 8 ≤ 32) (hdis : b + 8 ≤ i ∨ i < b) :
        ¬Within (dstNat + b) 8 (addr (dstNat + i)) := by
      intro hw; unfold Within at hw; rw [addr_toNat_eq_of_lt (by omega)] at hw; omega
    have hstep (baseOff : Nat) (hbo : baseOff + 8 ≤ 32) (hj : baseOff ≤ i ∧ i < baseOff + 8)
        (mem0 : Lantern.Reference.Memory) :
        store64Mem mem0 (dst + BitVec.ofNat 64 baseOff) (read64Mem mem (src + BitVec.ofNat 64 baseOff))
          (addr (dstNat + i)) = mem (addr (srcNat + i)) := by
      have hsub : i - baseOff < 8 := by omega
      have hdst_i : addr (dstNat + i) = addr ((dstNat + baseOff) + (i - baseOff)) := by
        rw [show (dstNat + baseOff) + (i - baseOff) = dstNat + i by omega]
      have hsrc_i : addr (srcNat + i) = addr ((srcNat + baseOff) + (i - baseOff)) := by
        rw [show (srcNat + baseOff) + (i - baseOff) = srcNat + i by omega]
      rw [← hd_eq baseOff hbo, ← hs_eq baseOff hbo, hdst_i,
        store64Mem_byte mem0 (dstNat + baseOff) _ (hd_fit baseOff hbo) (i - baseOff) hsub,
        read64Mem_extractLsb_eq mem (srcNat + baseOff) (by unfold Fits; omega) (i - baseOff) hsub, hsrc_i]
    by_cases h24 : 24 ≤ i
    · dsimp only [m4]
      exact hstep 24 (by omega) (by omega) m3
    · by_cases h16 : 16 ≤ i
      · dsimp only [m4, m3]
        rw [← hd_eq 24 (by omega), store64Mem_outside _ (dstNat + 24) _ (hd_fit 24 (by omega)) (addr (dstNat + i)) (hdisj 24 (by omega) (by omega))]
        exact hstep 16 (by omega) (by omega) m2
      · by_cases h8 : 8 ≤ i
        · dsimp only [m4, m3, m2]
          rw [← hd_eq 24 (by omega), store64Mem_outside _ (dstNat + 24) _ (hd_fit 24 (by omega)) (addr (dstNat + i)) (hdisj 24 (by omega) (by omega)),
              ← hd_eq 16 (by omega), store64Mem_outside _ (dstNat + 16) _ (hd_fit 16 (by omega)) (addr (dstNat + i)) (hdisj 16 (by omega) (by omega))]
          exact hstep 8 (by omega) (by omega) m1
        · dsimp only [m4, m3, m2, m1]
          rw [← hd_eq 24 (by omega), store64Mem_outside _ (dstNat + 24) _ (hd_fit 24 (by omega)) (addr (dstNat + i)) (hdisj 24 (by omega) (by omega)),
              ← hd_eq 16 (by omega), store64Mem_outside _ (dstNat + 16) _ (hd_fit 16 (by omega)) (addr (dstNat + i)) (hdisj 16 (by omega) (by omega)),
              ← hd_eq 8 (by omega), store64Mem_outside _ (dstNat + 8) _ (hd_fit 8 (by omega)) (addr (dstNat + i)) (hdisj 8 (by omega) (by omega))]
          simpa using hstep 0 (by omega) (by omega) mem
  intro idx
  have hi : idx.val < 32 := by simpa [ByteArray.size] using idx.isLt
  have hbi := hr idx
  have hb_eq : byteAt m4 (dstNat + idx.val) = byteAt mem (srcNat + idx.val) := by
    unfold byteAt; exact congrArg UInt8.ofBitVec (hbyte idx.val hi)
  rwa [hb_eq]

def copy32Events (base sp srcAddr dstAddr : Addr) (off : Nat) : List Event :=
  [ { pc := base + BitVec.ofNat 64 off, sp := sp, accesses := [⟨false, srcAddr, 8⟩], target := none },
    { pc := base + BitVec.ofNat 64 (off + 4), sp := sp, accesses := [⟨false, srcAddr + 8#64, 8⟩], target := none },
    { pc := base + BitVec.ofNat 64 (off + 8), sp := sp, accesses := [⟨true, dstAddr, 8⟩], target := none },
    { pc := base + BitVec.ofNat 64 (off + 12), sp := sp, accesses := [⟨true, dstAddr + 8#64, 8⟩], target := none },
    { pc := base + BitVec.ofNat 64 (off + 16), sp := sp, accesses := [⟨false, srcAddr + 16#64, 8⟩], target := none },
    { pc := base + BitVec.ofNat 64 (off + 20), sp := sp, accesses := [⟨false, srcAddr + 24#64, 8⟩], target := none },
    { pc := base + BitVec.ofNat 64 (off + 24), sp := sp, accesses := [⟨true, dstAddr + 16#64, 8⟩], target := none },
    { pc := base + BitVec.ofNat 64 (off + 28), sp := sp, accesses := [⟨true, dstAddr + 24#64, 8⟩], target := none } ]

private theorem put_eq {s : CPU} {d : Reg} (hd : d ≠ 0#5) (v : Addr) :
    (cpuPut s d v).reg d = v := by
  rw [cpuPut_reg]; simp [hd]

private theorem put_ne {s : CPU} {d r : Reg} (hne : r ≠ d) (v : Addr) :
    (cpuPut s d v).reg r = s.reg r := by
  rw [cpuPut_reg]
  by_cases h0 : r = 0#5
  · subst h0; simp [CPU.reg]
  · simp [h0, hne]

theorem congrArg_read64Mem {m1 m2 : Lantern.Reference.Memory} {a : Addr}
    (h : ∀ j < 8, m1 (a + BitVec.ofNat 64 j) = m2 (a + BitVec.ofNat 64 j)) :
    read64Mem m1 a = read64Mem m2 a := by
  have b0 := h 0 (by omega); simp only [BitVec.add_zero] at b0
  have b1 := h 1 (by omega); have b2 := h 2 (by omega); have b3 := h 3 (by omega)
  have b4 := h 4 (by omega); have b5 := h 5 (by omega); have b6 := h 6 (by omega); have b7 := h 7 (by omega)
  simp only [read64Mem, b0, b1, b2, b3, b4, b5, b6, b7]

set_option maxHeartbeats 650000 in
theorem step_copy32 {span : Nat} {eBase shaBase cryptoBase : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow eBase 274) (hbase8 : eBase.toNat % 2 = 0)
    (hload : CallerLoaded eBase shaBase s.mem)
    (off : Nat) (hpc : s.pc = eBase + BitVec.ofNat 64 off)
    (hfit_off : off + 32 ≤ 272) (hoff2 : off % 2 = 0)
    (hfixed : off + 31 < 0x88 ∨ 0x90 ≤ off)
    (hne_sha : ∀ k, off + 4 * k < 272 → eBase + BitVec.ofNat 64 (off + 4 * k) ≠ shaBase)
    (srcReg dstReg : Reg) (srcNat dstNat : Nat)
    (hsrc : s.reg srcReg = addr srcNat) (hdst : s.reg dstReg = addr dstNat)
    (_hsrc_ne0 : srcReg ≠ 0#5) (_hdst_ne0 : dstReg ≠ 0#5)
    (_hsrc_ne2 : srcReg ≠ 2#5) (_hdst_ne2 : dstReg ≠ 2#5)
    (hsrc_ne16 : srcReg ≠ 16#5) (hsrc_ne17 : srcReg ≠ 17#5)
    (hdst_ne16 : dstReg ≠ 16#5) (hdst_ne17 : dstReg ≠ 17#5)
    (hfitSrc : Fits srcNat 32) (hsrc8 : srcNat % 8 = 0) (hramSrc : RAMWindow (addr srcNat) 32)
    (hfitDst : Fits dstNat 32) (hdst8 : dstNat % 8 = 0) (hramDst : RAMWindow (addr dstNat) 32)
    (hapart : Apart srcNat 32 dstNat 32)
    (haway : ∀ p, Within dstNat 32 p → ¬Within eBase.toNat 272 p)
    (r : Root) (hr : HoldsRoot s.mem srcNat r)
    (hrvc0 : isRVC (fixedHalfAt off) = false)
    (hrvc1 : isRVC (fixedHalfAt (off + 4)) = false)
    (hrvc2 : isRVC (fixedHalfAt (off + 8)) = false)
    (hrvc3 : isRVC (fixedHalfAt (off + 12)) = false)
    (hrvc4 : isRVC (fixedHalfAt (off + 16)) = false)
    (hrvc5 : isRVC (fixedHalfAt (off + 20)) = false)
    (hrvc6 : isRVC (fixedHalfAt (off + 24)) = false)
    (hrvc7 : isRVC (fixedHalfAt (off + 28)) = false)
    (hdec0 : ∀ m', m'.regs.get? .cur_privilege = some .Machine → m'.regs.get? .mseccfg = some 0 → (ext_decode (fixedWordAt off)).run m' = .ok (.Make_instruction_L (.LOAD (0x000#12, .Regidx srcReg, .Regidx 16#5, false, 8))) m')
    (hdec1 : ∀ m', m'.regs.get? .cur_privilege = some .Machine → m'.regs.get? .mseccfg = some 0 → (ext_decode (fixedWordAt (off + 4))).run m' = .ok (.Make_instruction_L (.LOAD (0x008#12, .Regidx srcReg, .Regidx 17#5, false, 8))) m')
    (hdec2 : ∀ m', m'.regs.get? .cur_privilege = some .Machine → m'.regs.get? .mseccfg = some 0 → (ext_decode (fixedWordAt (off + 8))).run m' = .ok (.Make_instruction_S (.STORE (0x000#12, .Regidx 16#5, .Regidx dstReg, 8))) m')
    (hdec3 : ∀ m', m'.regs.get? .cur_privilege = some .Machine → m'.regs.get? .mseccfg = some 0 → (ext_decode (fixedWordAt (off + 12))).run m' = .ok (.Make_instruction_S (.STORE (0x008#12, .Regidx 17#5, .Regidx dstReg, 8))) m')
    (hdec4 : ∀ m', m'.regs.get? .cur_privilege = some .Machine → m'.regs.get? .mseccfg = some 0 → (ext_decode (fixedWordAt (off + 16))).run m' = .ok (.Make_instruction_L (.LOAD (0x010#12, .Regidx srcReg, .Regidx 16#5, false, 8))) m')
    (hdec5 : ∀ m', m'.regs.get? .cur_privilege = some .Machine → m'.regs.get? .mseccfg = some 0 → (ext_decode (fixedWordAt (off + 20))).run m' = .ok (.Make_instruction_L (.LOAD (0x018#12, .Regidx srcReg, .Regidx 17#5, false, 8))) m')
    (hdec6 : ∀ m', m'.regs.get? .cur_privilege = some .Machine → m'.regs.get? .mseccfg = some 0 → (ext_decode (fixedWordAt (off + 24))).run m' = .ok (.Make_instruction_S (.STORE (0x010#12, .Regidx 16#5, .Regidx dstReg, 8))) m')
    (hdec7 : ∀ m', m'.regs.get? .cur_privilege = some .Machine → m'.regs.get? .mseccfg = some 0 → (ext_decode (fixedWordAt (off + 28))).run m' = .ok (.Make_instruction_S (.STORE (0x018#12, .Regidx 17#5, .Regidx dstReg, 8))) m') :
    ∃ m' s',
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' s' ∧
      (∀ mf sf evsTail, SailWalk span cryptoBase shaBase m' s' mf sf evsTail →
        SailWalk span cryptoBase shaBase m s mf sf (copy32Events eBase (s.reg 2#5) (addr srcNat) (addr dstNat) off ++ evsTail)) ∧
      s'.pc = eBase + BitVec.ofNat 64 (off + 32) ∧
      (∀ reg, reg ≠ 16#5 → reg ≠ 17#5 → s'.reg reg = s.reg reg) ∧
      CallerLoaded eBase shaBase s'.mem ∧
      HoldsRoot s'.mem dstNat r ∧
      (∀ p, ¬Within dstNat 32 p → s'.mem p = s.mem p) := by
  have hfitS' : srcNat + 32 ≤ 2 ^ 64 := hfitSrc
  have hfitD' : dstNat + 32 ≤ 2 ^ 64 := hfitDst
  have hs_win (k : Nat) (hk : k + 8 ≤ 32) : RAMWindow (addr srcNat + BitVec.ofNat 64 k) 8 :=
    hramSrc.offset (k := k) (size := 8) (by omega)
  have hd_win (k : Nat) (hk : k + 8 ≤ 32) : RAMWindow (addr dstNat + BitVec.ofNat 64 k) 8 :=
    hramDst.offset (k := k) (size := 8) (by omega)
  have hs_al (k : Nat) (hk : k + 8 ≤ 32) (hk8 : k % 8 = 0) : (addr srcNat + BitVec.ofNat 64 k).toNat % 8 = 0 := by
    rw [addr_add_eq_nat (by omega), addr_toNat_eq_of_lt (by omega)]; omega
  have hd_al (k : Nat) (hk : k + 8 ≤ 32) (hk8 : k % 8 = 0) : (addr dstNat + BitVec.ofNat 64 k).toNat % 8 = 0 := by
    rw [addr_add_eq_nat (by omega), addr_toNat_eq_of_lt (by omega)]; omega
  have hm0 : (0x000#12 : BitVec 12).signExtend 64 = 0#64 := rfl
  have hm8 : (0x008#12 : BitVec 12).signExtend 64 = 8#64 := rfl
  have hm10 : (0x010#12 : BitVec 12).signExtend 64 = 16#64 := rfl
  have hm18 : (0x018#12 : BitVec 12).signExtend 64 = 24#64 := rfl
  have hadd4 (k : Nat) : (eBase + BitVec.ofNat 64 k) + 4#64 = eBase + BitVec.ofNat 64 (k + 4) := by
    rw [BitVec.add_assoc, show (4#64 : Addr) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add]
  have hsp16 : (2#5 : Reg) ≠ 16#5 := by decide
  have hsp17 : (2#5 : Reg) ≠ 17#5 := by decide
  have h16_17 : (16#5 : Reg) ≠ 17#5 := by decide
  have h16_0 : (16#5 : Reg) ≠ 0#5 := by decide
  have h17_0 : (17#5 : Reg) ≠ 0#5 := by decide
  let j0 : instruction := .Make_instruction_L (.LOAD (0x000#12, .Regidx srcReg, .Regidx 16#5, false, 8))
  let j1 : instruction := .Make_instruction_L (.LOAD (0x008#12, .Regidx srcReg, .Regidx 17#5, false, 8))
  let j2 : instruction := .Make_instruction_S (.STORE (0x000#12, .Regidx 16#5, .Regidx dstReg, 8))
  let j3 : instruction := .Make_instruction_S (.STORE (0x008#12, .Regidx 17#5, .Regidx dstReg, 8))
  let j4 : instruction := .Make_instruction_L (.LOAD (0x010#12, .Regidx srcReg, .Regidx 16#5, false, 8))
  let j5 : instruction := .Make_instruction_L (.LOAD (0x018#12, .Regidx srcReg, .Regidx 17#5, false, 8))
  let j6 : instruction := .Make_instruction_S (.STORE (0x010#12, .Regidx 16#5, .Regidx dstReg, 8))
  let j7 : instruction := .Make_instruction_S (.STORE (0x018#12, .Regidx 17#5, .Regidx dstReg, 8))
  -- Step 0: ld a6, 0(src)
  obtain ⟨m1, hs0, hb1, hag1⟩ := step_ld_8 board agree hplaced hbase8 hload off hpc
    (by omega) hoff2 (by omega) (fixedWordAt off) rfl hrvc0 0x000#12 srcReg 16#5 (hdec0 m board.privilege board.security)
    (by rw [hsrc, hm0, BitVec.add_zero]; simpa using hs_win 0 (by omega))
    (by rw [hsrc, hm0, BitVec.add_zero]; simpa using hs_al 0 (by omega) (by omega))
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = cpuStep s j0 := ⟨_, rfl⟩
  rw [← hs1_def] at hag1
  have hs1_pc : s1.pc = eBase + BitVec.ofNat 64 (off + 4) := by
    rw [hs1_def]; dsimp only [j0]; simp only [cpuStep]; rw [cpuPut_pc]; dsimp only [cpuAdvance]; rw [hpc, hadd4]
  have hs1_16 : s1.reg 16#5 = read64Mem s.mem (addr srcNat) := by
    rw [hs1_def]; dsimp only [j0]; simp only [cpuStep]; rw [put_eq h16_0 _, hsrc, hm0, BitVec.add_zero]
  have hs1_reg : ∀ reg, reg ≠ 16#5 → s1.reg reg = s.reg reg := fun reg hne => by
    rw [hs1_def]; dsimp only [j0]; simp only [cpuStep]; rw [put_ne hne _, cpuAdvance_reg]
  have hs1_mem : s1.mem = s.mem := by
    rw [hs1_def]; dsimp only [j0]; simp only [cpuStep]; rw [cpuPut_mem, cpuAdvance_mem]
  have hev0 : mkEvent s j0 = { pc := eBase + BitVec.ofNat 64 off, sp := s.reg 2#5,
                                   accesses := [⟨false, addr srcNat, 8⟩], target := none } := by
    simp only [mkEvent, instrAccesses, j0, hpc, hsrc, hm0, BitVec.add_zero]; rfl
  -- Step 1: ld a7, 8(src)
  obtain ⟨m2, hs1, hb2, hag2⟩ := step_ld_8 hb1 hag1 hplaced hbase8 (hs1_mem ▸ hload) (off + 4) hs1_pc
    (by omega) (by omega) (by omega) (fixedWordAt (off + 4)) rfl hrvc1 0x008#12 srcReg 17#5 (hdec1 m1 hb1.privilege hb1.security)
    (by rw [hs1_reg _ hsrc_ne16, hsrc, hm8]; exact hs_win 8 (by omega))
    (by rw [hs1_reg _ hsrc_ne16, hsrc, hm8]; exact hs_al 8 (by omega) (by omega))
  obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = cpuStep s1 j1 := ⟨_, rfl⟩
  rw [← hs2_def] at hag2
  have hs2_pc : s2.pc = eBase + BitVec.ofNat 64 (off + 8) := by
    rw [hs2_def]; dsimp only [j1]; simp only [cpuStep]; rw [cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs1_pc, hadd4]
  have hs2_17 : s2.reg 17#5 = read64Mem s.mem (addr srcNat + 8#64) := by
    rw [hs2_def]; dsimp only [j1]; simp only [cpuStep]; rw [put_eq h17_0 _, hs1_mem, hs1_reg _ hsrc_ne16, hsrc, hm8]
  have hs2_reg : ∀ reg, reg ≠ 17#5 → s2.reg reg = s1.reg reg := fun reg hne => by
    rw [hs2_def]; dsimp only [j1]; simp only [cpuStep]; rw [put_ne hne _, cpuAdvance_reg]
  have hs2_mem : s2.mem = s.mem := by
    rw [hs2_def]; dsimp only [j1]; simp only [cpuStep]; rw [cpuPut_mem, cpuAdvance_mem, hs1_mem]
  have hev1 : mkEvent s1 j1 = { pc := eBase + BitVec.ofNat 64 (off + 4), sp := s.reg 2#5,
                                   accesses := [⟨false, addr srcNat + 8#64, 8⟩], target := none } := by
    simp only [mkEvent, instrAccesses, j1, hs1_pc, hs1_reg _ hsp16, hs1_reg _ hsrc_ne16, hsrc, hm8]; rfl
  -- Step 2: sd a6, 0(dst)
  obtain ⟨m3, hs2, hb3, hag3⟩ := step_sd_8 hb2 hag2 hplaced hbase8 (hs2_mem ▸ hload) (off + 8) hs2_pc
    (by omega) (by omega) (by omega) (fixedWordAt (off + 8)) rfl hrvc2 0x000#12 16#5 dstReg (hdec2 m2 hb2.privilege hb2.security)
    (by rw [hs2_reg _ hdst_ne17, hs1_reg _ hdst_ne16, hdst, hm0, BitVec.add_zero]; simpa using hd_win 0 (by omega))
    (by rw [hs2_reg _ hdst_ne17, hs1_reg _ hdst_ne16, hdst, hm0, BitVec.add_zero]; simpa using hd_al 0 (by omega) (by omega))
  obtain ⟨s3, hs3_def⟩ : ∃ s3, s3 = cpuStep s2 j2 := ⟨_, rfl⟩
  rw [← hs3_def] at hag3
  have hs3_pc : s3.pc = eBase + BitVec.ofNat 64 (off + 12) := by
    rw [hs3_def]; dsimp only [j2]; simp only [cpuStep]; simp [cpuAdvance, hs2_pc, hadd4]
  have hs3_reg (reg : Reg) : s3.reg reg = s2.reg reg := by rw [hs3_def]; simp only [j2, cpuStep]; rfl
  have hs3_mem : s3.mem = store64Mem s.mem (addr dstNat) (read64Mem s.mem (addr srcNat)) := by
    rw [hs3_def]; dsimp only [j2]; simp only [cpuStep]
    rw [hs2_mem, hs2_reg _ hdst_ne17, hs1_reg _ hdst_ne16, hdst, hm0, BitVec.add_zero,
      hs2_reg _ h16_17, hs1_16]
  have hs3_load : CallerLoaded eBase shaBase s3.mem := by
    rw [hs3_mem]
    exact codeLoaded_write_outside hplaced hload (show Fits dstNat 8 by unfold Fits; omega)
      (fun p hp => haway p (by unfold Within at hp ⊢; omega))
      (fun p hp => store64Mem_outside _ dstNat _ (show Fits dstNat 8 by unfold Fits; omega) p hp)
  have hev2 : mkEvent s2 j2 = { pc := eBase + BitVec.ofNat 64 (off + 8), sp := s.reg 2#5,
                                   accesses := [⟨true, addr dstNat, 8⟩], target := none } := by
    simp only [mkEvent, instrAccesses, j2, hs2_pc, hs2_reg _ hsp17, hs1_reg _ hsp16,
      hs2_reg _ hdst_ne17, hs1_reg _ hdst_ne16, hdst, hm0, BitVec.add_zero]; rfl
  -- Step 3: sd a7, 8(dst)
  obtain ⟨m4, hs3, hb4, hag4⟩ := step_sd_8 hb3 hag3 hplaced hbase8 hs3_load (off + 12) hs3_pc
    (by omega) (by omega) (by omega) (fixedWordAt (off + 12)) rfl hrvc3 0x008#12 17#5 dstReg (hdec3 m3 hb3.privilege hb3.security)
    (by rw [hs3_reg, hs2_reg _ hdst_ne17, hs1_reg _ hdst_ne16, hdst, hm8]; exact hd_win 8 (by omega))
    (by rw [hs3_reg, hs2_reg _ hdst_ne17, hs1_reg _ hdst_ne16, hdst, hm8]; exact hd_al 8 (by omega) (by omega))
  obtain ⟨s4, hs4_def⟩ : ∃ s4, s4 = cpuStep s3 j3 := ⟨_, rfl⟩
  rw [← hs4_def] at hag4
  have hs4_pc : s4.pc = eBase + BitVec.ofNat 64 (off + 16) := by
    rw [hs4_def]; dsimp only [j3]; simp only [cpuStep]; simp [cpuAdvance, hs3_pc, hadd4]
  have hs4_reg (reg : Reg) : s4.reg reg = s2.reg reg := by
    have h : s4.reg reg = s3.reg reg := by rw [hs4_def]; simp only [j3, cpuStep]; rfl
    rw [h, hs3_reg]
  have hs4_mem : s4.mem = store64Mem s3.mem (addr dstNat + 8#64) (read64Mem s.mem (addr srcNat + 8#64)) := by
    rw [hs4_def]; dsimp only [j3]; simp only [cpuStep]
    rw [hs3_reg, hs2_reg _ hdst_ne17, hs1_reg _ hdst_ne16, hdst, hm8, hs3_reg, hs2_17]
  have hs4_load : CallerLoaded eBase shaBase s4.mem := by
    rw [hs4_mem, show (8#64 : Addr) = BitVec.ofNat 64 8 from rfl, addr_add_eq_nat (x := dstNat) (y := 8) (by omega)]
    exact codeLoaded_write_outside hplaced hs3_load (show Fits (dstNat + 8) 8 by unfold Fits; omega)
      (fun p hp => haway p (by unfold Within at hp ⊢; omega))
      (fun p hp => store64Mem_outside _ (dstNat + 8) _ (show Fits (dstNat + 8) 8 by unfold Fits; omega) p hp)
  have hsrc_pres4 : ∀ k, k < 32 → s4.mem (addr (srcNat + k)) = s.mem (addr (srcNat + k)) := by
    intro k hk
    have hdisj (b : Nat) (hb : b + 8 ≤ 32) : ¬Within (dstNat + b) 8 (addr (srcNat + k)) := by
      intro hw; unfold Apart at hapart; unfold Within at hw
      rw [addr_toNat_eq_of_lt (by omega)] at hw; omega
    rw [hs4_mem, show (8#64 : Addr) = BitVec.ofNat 64 8 from rfl, addr_add_eq_nat (x := dstNat) (y := 8) (by omega),
      store64Mem_outside _ (dstNat + 8) _ (show Fits (dstNat + 8) 8 by unfold Fits; omega) _ (hdisj 8 (by omega)),
      hs3_mem, store64Mem_outside _ dstNat _ (show Fits dstNat 8 by unfold Fits; omega) _ (hdisj 0 (by omega))]
  have hr4_16 : read64Mem s4.mem (addr srcNat + 16#64) = read64Mem s.mem (addr srcNat + 16#64) := by
    apply congrArg_read64Mem; intro j hj
    rw [BitVec.add_assoc, show (16#64 : Addr) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add,
      addr_add_eq_nat (by omega)]
    exact hsrc_pres4 (16 + j) (by omega)
  have hr4_24 : read64Mem s4.mem (addr srcNat + 24#64) = read64Mem s.mem (addr srcNat + 24#64) := by
    apply congrArg_read64Mem; intro j hj
    rw [BitVec.add_assoc, show (24#64 : Addr) = BitVec.ofNat 64 24 from rfl, bv_ofNat_add,
      addr_add_eq_nat (by omega)]
    exact hsrc_pres4 (24 + j) (by omega)
  have hev3 : mkEvent s3 j3 = { pc := eBase + BitVec.ofNat 64 (off + 12), sp := s.reg 2#5,
                                   accesses := [⟨true, addr dstNat + 8#64, 8⟩], target := none } := by
    simp only [mkEvent, instrAccesses, j3, hs3_pc, hs3_reg, hs2_reg _ hsp17, hs1_reg _ hsp16,
      hs2_reg _ hdst_ne17, hs1_reg _ hdst_ne16, hdst, hm8]; rfl
  -- Step 4: ld a6, 16(src)
  obtain ⟨m5, hs4, hb5, hag5⟩ := step_ld_8 hb4 hag4 hplaced hbase8 hs4_load (off + 16) hs4_pc
    (by omega) (by omega) (by omega) (fixedWordAt (off + 16)) rfl hrvc4 0x010#12 srcReg 16#5 (hdec4 m4 hb4.privilege hb4.security)
    (by rw [hs4_reg, hs2_reg _ hsrc_ne17, hs1_reg _ hsrc_ne16, hsrc, hm10]; exact hs_win 16 (by omega))
    (by rw [hs4_reg, hs2_reg _ hsrc_ne17, hs1_reg _ hsrc_ne16, hsrc, hm10]; exact hs_al 16 (by omega) (by omega))
  obtain ⟨s5, hs5_def⟩ : ∃ s5, s5 = cpuStep s4 j4 := ⟨_, rfl⟩
  rw [← hs5_def] at hag5
  have hs5_pc : s5.pc = eBase + BitVec.ofNat 64 (off + 20) := by
    rw [hs5_def]; dsimp only [j4]; simp only [cpuStep]; rw [cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs4_pc, hadd4]
  have hs5_16 : s5.reg 16#5 = read64Mem s.mem (addr srcNat + 16#64) := by
    rw [hs5_def]; dsimp only [j4]; simp only [cpuStep]; rw [put_eq h16_0 _, hs4_reg, hs2_reg _ hsrc_ne17, hs1_reg _ hsrc_ne16, hsrc, hm10, hr4_16]
  have hs5_reg : ∀ reg, reg ≠ 16#5 → s5.reg reg = s4.reg reg := fun reg hne => by
    rw [hs5_def]; dsimp only [j4]; simp only [cpuStep]; rw [put_ne hne _, cpuAdvance_reg]
  have hs5_mem : s5.mem = s4.mem := by
    rw [hs5_def]; dsimp only [j4]; simp only [cpuStep]; rw [cpuPut_mem, cpuAdvance_mem]
  have hev4 : mkEvent s4 j4 = { pc := eBase + BitVec.ofNat 64 (off + 16), sp := s.reg 2#5,
                                   accesses := [⟨false, addr srcNat + 16#64, 8⟩], target := none } := by
    simp only [mkEvent, instrAccesses, j4, hs4_pc, hs4_reg, hs2_reg _ hsp17, hs1_reg _ hsp16,
      hs2_reg _ hsrc_ne17, hs1_reg _ hsrc_ne16, hsrc, hm10]; rfl
  -- Step 5: ld a7, 24(src)
  obtain ⟨m6, hs5, hb6, hag6⟩ := step_ld_8 hb5 hag5 hplaced hbase8 (hs5_mem ▸ hs4_load) (off + 20) hs5_pc
    (by omega) (by omega) (by omega) (fixedWordAt (off + 20)) rfl hrvc5 0x018#12 srcReg 17#5 (hdec5 m5 hb5.privilege hb5.security)
    (by rw [hs5_reg _ hsrc_ne16, hs4_reg, hs2_reg _ hsrc_ne17, hs1_reg _ hsrc_ne16, hsrc, hm18]; exact hs_win 24 (by omega))
    (by rw [hs5_reg _ hsrc_ne16, hs4_reg, hs2_reg _ hsrc_ne17, hs1_reg _ hsrc_ne16, hsrc, hm18]; exact hs_al 24 (by omega) (by omega))
  obtain ⟨s6, hs6_def⟩ : ∃ s6, s6 = cpuStep s5 j5 := ⟨_, rfl⟩
  rw [← hs6_def] at hag6
  have hs6_pc : s6.pc = eBase + BitVec.ofNat 64 (off + 24) := by
    rw [hs6_def]; dsimp only [j5]; simp only [cpuStep]; rw [cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs5_pc, hadd4]
  have hs6_17 : s6.reg 17#5 = read64Mem s.mem (addr srcNat + 24#64) := by
    rw [hs6_def]; dsimp only [j5]; simp only [cpuStep]; rw [put_eq h17_0 _, hs5_mem, hs5_reg _ hsrc_ne16, hs4_reg, hs2_reg _ hsrc_ne17, hs1_reg _ hsrc_ne16, hsrc, hm18, hr4_24]
  have hs6_reg : ∀ reg, reg ≠ 17#5 → s6.reg reg = s5.reg reg := fun reg hne => by
    rw [hs6_def]; dsimp only [j5]; simp only [cpuStep]; rw [put_ne hne _, cpuAdvance_reg]
  have hs6_mem : s6.mem = s4.mem := by
    rw [hs6_def]; dsimp only [j5]; simp only [cpuStep]; rw [cpuPut_mem, cpuAdvance_mem, hs5_mem]
  have hev5 : mkEvent s5 j5 = { pc := eBase + BitVec.ofNat 64 (off + 20), sp := s.reg 2#5,
                                   accesses := [⟨false, addr srcNat + 24#64, 8⟩], target := none } := by
    simp only [mkEvent, instrAccesses, j5, hs5_pc, hs5_reg _ hsp16, hs4_reg, hs2_reg _ hsp17, hs1_reg _ hsp16,
      hs5_reg _ hsrc_ne16, hs2_reg _ hsrc_ne17, hs1_reg _ hsrc_ne16, hsrc, hm18]; rfl
  -- Step 6: sd a6, 16(dst)
  obtain ⟨m7, hs6, hb7, hag7⟩ := step_sd_8 hb6 hag6 hplaced hbase8 (hs6_mem ▸ hs4_load) (off + 24) hs6_pc
    (by omega) (by omega) (by omega) (fixedWordAt (off + 24)) rfl hrvc6 0x010#12 16#5 dstReg (hdec6 m6 hb6.privilege hb6.security)
    (by rw [hs6_reg _ hdst_ne17, hs5_reg _ hdst_ne16, hs4_reg, hs2_reg _ hdst_ne17, hs1_reg _ hdst_ne16, hdst, hm10]; exact hd_win 16 (by omega))
    (by rw [hs6_reg _ hdst_ne17, hs5_reg _ hdst_ne16, hs4_reg, hs2_reg _ hdst_ne17, hs1_reg _ hdst_ne16, hdst, hm10]; exact hd_al 16 (by omega) (by omega))
  obtain ⟨s7, hs7_def⟩ : ∃ s7, s7 = cpuStep s6 j6 := ⟨_, rfl⟩
  rw [← hs7_def] at hag7
  have hs7_pc : s7.pc = eBase + BitVec.ofNat 64 (off + 28) := by
    rw [hs7_def]; dsimp only [j6]; simp only [cpuStep]; simp [cpuAdvance, hs6_pc, hadd4]
  have hs7_reg (reg : Reg) : s7.reg reg = s6.reg reg := by rw [hs7_def]; simp only [j6, cpuStep]; rfl
  have hs7_mem : s7.mem = store64Mem s4.mem (addr dstNat + 16#64) (read64Mem s.mem (addr srcNat + 16#64)) := by
    rw [hs7_def]; dsimp only [j6]; simp only [cpuStep]
    rw [hs6_mem, hs6_reg _ hdst_ne17, hs5_reg _ hdst_ne16, hs4_reg, hs2_reg _ hdst_ne17, hs1_reg _ hdst_ne16, hdst, hm10,
      hs6_reg _ h16_17, hs5_16]
  have hs7_load : CallerLoaded eBase shaBase s7.mem := by
    rw [hs7_mem, show (16#64 : Addr) = BitVec.ofNat 64 16 from rfl, addr_add_eq_nat (x := dstNat) (y := 16) (by omega)]
    exact codeLoaded_write_outside hplaced hs4_load (show Fits (dstNat + 16) 8 by unfold Fits; omega)
      (fun p hp => haway p (by unfold Within at hp ⊢; omega))
      (fun p hp => store64Mem_outside _ (dstNat + 16) _ (show Fits (dstNat + 16) 8 by unfold Fits; omega) p hp)
  have hev6 : mkEvent s6 j6 = { pc := eBase + BitVec.ofNat 64 (off + 24), sp := s.reg 2#5,
                                   accesses := [⟨true, addr dstNat + 16#64, 8⟩], target := none } := by
    simp only [mkEvent, instrAccesses, j6, hs6_pc, hs6_reg _ hsp17, hs5_reg _ hsp16, hs4_reg, hs2_reg _ hsp17, hs1_reg _ hsp16,
      hs6_reg _ hdst_ne17, hs5_reg _ hdst_ne16, hs2_reg _ hdst_ne17, hs1_reg _ hdst_ne16, hdst, hm10]; rfl
  -- Step 7: sd a7, 24(dst)
  obtain ⟨m8, hs7, hb8, hag8⟩ := step_sd_8 hb7 hag7 hplaced hbase8 hs7_load (off + 28) hs7_pc
    (by omega) (by omega) (by omega) (fixedWordAt (off + 28)) rfl hrvc7 0x018#12 17#5 dstReg (hdec7 m7 hb7.privilege hb7.security)
    (by rw [hs7_reg, hs6_reg _ hdst_ne17, hs5_reg _ hdst_ne16, hs4_reg, hs2_reg _ hdst_ne17, hs1_reg _ hdst_ne16, hdst, hm18]; exact hd_win 24 (by omega))
    (by rw [hs7_reg, hs6_reg _ hdst_ne17, hs5_reg _ hdst_ne16, hs4_reg, hs2_reg _ hdst_ne17, hs1_reg _ hdst_ne16, hdst, hm18]; exact hd_al 24 (by omega) (by omega))
  obtain ⟨s8, hs8_def⟩ : ∃ s8, s8 = cpuStep s7 j7 := ⟨_, rfl⟩
  rw [← hs8_def] at hag8
  have hs8_pc : s8.pc = eBase + BitVec.ofNat 64 (off + 32) := by
    rw [hs8_def]; dsimp only [j7]; simp only [cpuStep]; simp [cpuAdvance, hs7_pc, hadd4]
  have hs8_reg : ∀ reg, reg ≠ 16#5 → reg ≠ 17#5 → s8.reg reg = s.reg reg := fun reg h16 h17 => by
    have h7 : s8.reg reg = s7.reg reg := by rw [hs8_def]; simp only [j7, cpuStep]; rfl
    rw [h7, hs7_reg, hs6_reg _ h17, hs5_reg _ h16, hs4_reg, hs2_reg _ h17, hs1_reg _ h16]
  have hs8_mem : s8.mem =
      store64Mem (store64Mem (store64Mem (store64Mem s.mem (addr dstNat) (read64Mem s.mem (addr srcNat)))
        (addr dstNat + 8#64) (read64Mem s.mem (addr srcNat + 8#64)))
        (addr dstNat + 16#64) (read64Mem s.mem (addr srcNat + 16#64)))
        (addr dstNat + 24#64) (read64Mem s.mem (addr srcNat + 24#64)) := by
    rw [hs8_def]; dsimp only [j7]; simp only [cpuStep]
    rw [hs7_reg, hs6_reg _ hdst_ne17, hs5_reg _ hdst_ne16, hs4_reg, hs2_reg _ hdst_ne17, hs1_reg _ hdst_ne16, hdst, hm18,
      hs7_reg, hs6_17, hs7_mem, hs4_mem, hs3_mem]
  have hs8_load : CallerLoaded eBase shaBase s8.mem := by
    rw [hs8_mem]
    have hm' : ∀ p, ¬Within dstNat 32 p → s8.mem p = s.mem p := by
      rw [hs8_mem]; exact (holdsRoot_copy32_mem hfitSrc hfitDst r hr).2
    exact codeLoaded_write_outside hplaced hload hfitDst haway (by rw [← hs8_mem]; exact hm')
  obtain ⟨hr_dst, hpres_dst⟩ := holdsRoot_copy32_mem hfitSrc hfitDst r hr
  have hev7 : mkEvent s7 j7 = { pc := eBase + BitVec.ofNat 64 (off + 28), sp := s.reg 2#5,
                                   accesses := [⟨true, addr dstNat + 24#64, 8⟩], target := none } := by
    simp only [mkEvent, instrAccesses, j7, hs7_pc, hs7_reg, hs6_reg _ hsp17, hs5_reg _ hsp16, hs4_reg, hs2_reg _ hsp17, hs1_reg _ hsp16,
      hs6_reg _ hdst_ne17, hs5_reg _ hdst_ne16, hs2_reg _ hdst_ne17, hs1_reg _ hdst_ne16, hdst, hm18]; rfl
  refine ⟨m8, s8, hb8, hag8, fun mf sf evsTail htail => ?_, hs8_pc, hs8_reg, hs8_load,
    by rw [hs8_mem]; exact hr_dst, by rw [hs8_mem]; exact hpres_dst⟩
  have hwalk :=
    SailWalk.step' (by rw [hpc]; exact hne_sha 0 (by omega)) hs0 rfl hs1_def hag1
      (SailWalk.step' (by rw [hs1_pc]; exact hne_sha 1 (by omega)) hs1 rfl hs2_def hag2
        (SailWalk.step' (by rw [hs2_pc]; exact hne_sha 2 (by omega)) hs2 rfl hs3_def hag3
          (SailWalk.step' (by rw [hs3_pc]; exact hne_sha 3 (by omega)) hs3 rfl hs4_def hag4
            (SailWalk.step' (by rw [hs4_pc]; exact hne_sha 4 (by omega)) hs4 rfl hs5_def hag5
              (SailWalk.step' (by rw [hs5_pc]; exact hne_sha 5 (by omega)) hs5 rfl hs6_def hag6
                (SailWalk.step' (by rw [hs6_pc]; exact hne_sha 6 (by omega)) hs6 rfl hs7_def hag7
                  (SailWalk.step' (by rw [hs7_pc]; exact hne_sha 7 (by omega)) hs7 rfl hs8_def hag8 htail)))))))
  simpa only [copy32Events, j0, j1, j2, j3, j4, j5, j6, j7, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7,
    List.cons_append, List.nil_append] using hwalk

end Lantern.Proofs.RISCV64.lantern_merkle_add
