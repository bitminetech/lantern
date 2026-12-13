import LanternProofs.X86_64.lantern_merkle_add.Epilogue

/-!
Frame reservation, leaf snapshot, aligned SHA length word, and wrapped count
increment for the linked Phase0 Merkle-add image.
-/
namespace Lantern.Proofs.X86_64.lantern_merkle_add

open X86
open Lantern.Models.X86_64
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Reference
open Lantern.Reference.MerkleAdd


private abbrev i00 : Instr := ⟨.push .q (.reg .rbx), 1⟩
private abbrev i01 : Instr := ⟨.push .q (.reg .rbp), 1⟩
private abbrev i02 : Instr := ⟨.push .q (.reg .r12), 2⟩
private abbrev i04 : Instr := ⟨.push .q (.reg .r13), 2⟩
private abbrev i06 : Instr := ⟨.push .q (.reg .r14), 2⟩
private abbrev i08 : Instr := ⟨.push .q (.reg .r15), 2⟩
private abbrev i0a : Instr := ⟨.bin .sub .q (.reg .rsp) (.imm 0x98#64), 7⟩
private abbrev i0e : Instr := ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩
private abbrev i11 : Instr := ⟨.lea .q .rax { base := some .rsp, disp := 0x40#64 }, 5⟩
private abbrev i28 : Instr := ⟨.mov .q (.reg .rbp) (.mem { base := some .rbx }), 3⟩
private abbrev i2b : Instr := ⟨.un .inc .q (.reg .rbp), 3⟩
private abbrev i2e : Instr := ⟨.mov .q (.mem { base := some .rbx }) (.reg .rbp), 3⟩
private abbrev i31 : Instr := ⟨.bin .xor .d (.reg .r12) (.reg .r12), 3⟩
private abbrev iLength : Instr :=
  ⟨.mov .q (.mem { base := some .rsp, disp := 0x80#64 }) (.imm 64#64), 12⟩

private theorem shaImage_size : Crypto.X86_64.image.size = 1200 := by decide +kernel

theorem addr_sub_eq (a : Val) (k : Nat) (hk : k ≤ a.toNat) :
    (a - BitVec.ofNat 64 k).toNat = a.toNat - k := by
  have ha := a.isLt
  have hk64 : k < 2 ^ 64 := by omega
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64]
  have h1 : 2 ^ 64 - k + a.toNat = 2 ^ 64 + (a.toNat - k) := by omega
  rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

theorem addr_add_eq (a : Val) (k : Nat) (hk : a.toNat + k < 2 ^ 64) :
    (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem xmm_lo64 (a b : BitVec 64) :
    ((a.setWidth 128 <<< 64 ||| b.setWidth 128).setWidth 64) = b := by
  ext i hi; simp

private theorem xmm_hi64 (a b : BitVec 64) :
    (((a.setWidth 128 <<< 64 ||| b.setWidth 128) >>> 64).setWidth 64) = a := by
  ext i hi
  simp [show 64 + i < 128 by omega, show ¬(64 + i < 64) by omega, hi]

theorem bytesLoaded_preserved {bytes : ByteArray} {base : Val} {m1 m2 : Mem}
    (h : ∀ p, Within base.toNat bytes.size p → m2.read p = m1.read p)
    (hl : bytesLoaded bytes base m1) : bytesLoaded bytes base m2 := by
  refine ⟨hl.1, fun i => ?_⟩
  have hi := hl.2 i
  have hw : Within base.toNat bytes.size (base + BitVec.ofNat 64 i.val) := by
    unfold Within
    have hno := hl.1
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  exact ⟨hi.1, (h _ hw).trans hi.2⟩

theorem shaLoaded_preserved {base : Val} {m1 m2 : Mem}
    (h : ∀ p, Within base.toNat 1200 p → m2.read p = m1.read p)
    (hcb : base.toNat + 1200 ≤ 2 ^ 64)
    (hl : Crypto.X86_64.ImageLoaded base m1) : Crypto.X86_64.ImageLoaded base m2 := by
  intro i hi
  have h1 := hl i hi
  have hsz : Crypto.X86_64.image.size = 1200 := shaImage_size
  have hw : Within base.toNat 1200 (base + BitVec.ofNat 64 i) := by
    unfold Within
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  exact (h _ hw).trans h1

theorem readSize_q_writeSize_q (mem : Mem) (a v : Val) (hfit : Fits a.toNat 8) :
    (mem.writeSize .q a v).readSize .q a = v := by
  apply BitVec.eq_of_toNat_eq
  have ha : addr a.toNat = a := by apply BitVec.eq_of_toNat_eq; simp [addr]
  have h1 := readSize_q_u64At (mem.writeN (addr a.toNat) v 8)
    (mem.writeN (addr a.toNat) v 8).read a.toNat (fun _ => rfl) hfit
  have h2 : u64At (mem.writeN (addr a.toNat) v 8).read a.toNat = v.toNat :=
    readLE_write8 mem a.toNat v hfit
  have h3 : (mem.writeSize .q a v).readSize .q a = (mem.writeN (addr a.toNat) v 8).readSize .q (addr a.toNat) := by
    change (mem.writeN a v 8).readSize .q a = (mem.writeN (addr a.toNat) v 8).readSize .q (addr a.toNat)
    rw [ha]
  rw [h3]
  exact h1.trans h2

theorem readSize_q_congr {m1 m2 : Mem} {a : Val} (hfit : Fits a.toNat 8)
    (h : ∀ j < 8, m1.read (a + BitVec.ofNat 64 j) = m2.read (a + BitVec.ofNat 64 j)) :
    m1.readSize .q a = m2.readSize .q a := by
  apply BitVec.eq_of_toNat_eq
  have ha : addr a.toNat = a := by apply BitVec.eq_of_toNat_eq; simp [addr]
  rw [← ha, readSize_q_u64At m1 m1.read a.toNat (fun _ => rfl) hfit,
    readSize_q_u64At m2 m2.read a.toNat (fun _ => rfl) hfit]
  have hread (off k : Nat) (hk : off + k ≤ 8)
      (hs : ∀ j < k, m1.read (addr (a.toNat + off + j)) = m2.read (addr (a.toNat + off + j))) :
      readLE m1.read (a.toNat + off) k = readLE m2.read (a.toNat + off) k := by
    induction k generalizing off with
    | zero => rfl
    | succ k ih =>
      unfold readLE
      have hb : byteAt m1.read (a.toNat + off) = byteAt m2.read (a.toNat + off) := by
        unfold byteAt; exact congrArg UInt8.ofBitVec (by simpa using hs 0 (by omega))
      have ht := ih (off + 1) (by omega) (fun j hj => by
        rw [Nat.add_assoc, Nat.add_assoc, Nat.add_comm 1 j, ← Nat.add_assoc]; exact hs (j + 1) (by omega))
      rw [hb]
      change (byteAt m2.read (a.toNat + off)).toNat + 256 * readLE m1.read (a.toNat + (off + 1)) k =
        (byteAt m2.read (a.toNat + off)).toNat + 256 * readLE m2.read (a.toNat + (off + 1)) k
      rw [ht]
  apply hread 0 8 (by omega)
  intro j hj
  rw [Nat.add_zero]
  have hja : addr (a.toNat + j) = a + BitVec.ofNat 64 j := by
    apply BitVec.eq_of_toNat_eq
    unfold Fits at hfit
    rw [addr, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hja]
  exact h j hj

theorem writeMem_q_unchanged (mem : Mem) (a : Nat) (v : Val)
    (hfit : Fits a 8) (p : Val) (hnw : ¬Within a 8 p) :
    (mem.writeSize .q (addr a) v).read p = mem.read p :=
  writeSize_q_unchanged mem a v hfit p hnw

private theorem writeMem_q_inside (mem : Mem) (a : Nat) (v : Val)
    (hfit : Fits a 8) (i : Nat) (hi : i < 8) :
    (mem.writeSize .q (addr a) v).read (addr (a + i)) = ((v >>> (8 * i)).setWidth 8) := by
  change (mem.writeN (addr a) v 8).read (addr (a + i)) = _
  exact writeN_read_inside mem v 8 a hfit i hi

private theorem readN_getLsbD (mem : Mem) :
    ∀ (n : Nat) (_hn : n ≤ 8) (a : Val) (k : Nat) (_hk : k < 8 * n),
      (mem.readN a n).getLsbD k = (mem.read (a + BitVec.ofNat 64 (k / 8))).getLsbD (k % 8)
  | 0, _, _, _, hk => by omega
  | n + 1, hn, a, k, hk => by
    have ih := readN_getLsbD mem n (by omega) (a + 1)
    by_cases hk8 : k < 8
    · have hk64 : k < 64 := by omega
      have hk0 : k / 8 = 0 := Nat.div_eq_of_lt hk8
      have hkm : k % 8 = k := Nat.mod_eq_of_lt hk8
      simp [Mem.readN, hk64, hk8, hk0, hkm]
    · have hk64 : k < 64 := by omega
      have hge8 : 8 ≤ k := by omega
      have hdiv : k / 8 = 1 + (k - 8) / 8 := by omega
      have hmod : k % 8 = (k - 8) % 8 := by omega
      have hsub : k - 8 < 8 * n := by omega
      have hih := ih (k - 8) hsub
      have hadd : a + 1 + BitVec.ofNat 64 ((k - 8) / 8) = a + BitVec.ofNat 64 (k / 8) := by
        rw [hdiv, BitVec.ofNat_add, BitVec.add_assoc]; rfl
      rw [hadd, ← hmod] at hih
      have hhi : (mem.read a).getLsbD k = false := BitVec.getLsbD_of_ge (mem.read a) k (by omega)
      simp only [Mem.readN, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
        hk64, decide_true, Bool.true_and, hk8, decide_false, Bool.not_false, hhi, Bool.or_false]
      exact hih

private theorem readN_getByte (mem : Mem) (a : Nat) (hfit : Fits a 8) (i : Nat) (hi : i < 8) :
    ((mem.readN (addr a) 8) >>> (8 * i)).setWidth 8 = mem.read (addr (a + i)) := by
  ext k hk
  have hlt64 : 8 * i + k < 64 := by omega
  have h1 := readN_getLsbD mem 8 (Nat.le_refl 8) (addr a) (8 * i + k) hlt64
  have hdiv : (8 * i + k) / 8 = i := by omega
  have hmod : (8 * i + k) % 8 = k := by omega
  have hadd : addr a + BitVec.ofNat 64 i = addr (a + i) :=
    addr_add_nat a i (by unfold Fits at hfit; omega)
  rw [hdiv, hmod, hadd] at h1
  simp [hk, h1]

private theorem step_push_q {s : Cpu} {len : Nat} (r : GPR) (h : s.ms = none) :
    let s1 := X86.step ⟨.push .q (.reg r), len⟩ s
    s1.ms = none ∧ s1.rip = s.rip + BitVec.ofNat 64 len ∧
    s1.regs.get .rsp = s.regs.get .rsp - 8#64 ∧
    (∀ g, g ≠ .rsp → s1.regs.get g = s.regs.get g) ∧
    s1.mem = s.mem.writeSize .q (s.regs.get .rsp - 8#64) (s.regs.get r) ∧
    s1.flags = s.flags ∧ s1.xmm = s.xmm := by
  have heq := X86.step_push_reg (s := s) .q r (len := len) (by simpa [Live] using h)
  dsimp only
  rw [heq]
  refine ⟨h, rfl, ?_, ?_, ?_, rfl, rfl⟩
  · rw [Regs.get_set_same]; rfl
  · intro g hg; exact Regs.get_set_ne _ _ _ _ hg.symm
  · simp [getReg_q, Size.bytes]

private theorem step_sub_rsp_q {s : Cpu} {len : Nat} (v : Val) (h : s.ms = none) :
    let s1 := X86.step ⟨.bin .sub .q (.reg .rsp) (.imm v), len⟩ s
    s1.ms = none ∧ s1.rip = s.rip + BitVec.ofNat 64 len ∧
    s1.regs.get .rsp = s.regs.get .rsp - v ∧
    (∀ g, g ≠ .rsp → s1.regs.get g = s.regs.get g) ∧
    s1.mem = s.mem ∧ s1.flags.df = s.flags.df ∧ s1.xmm = s.xmm := by
  have heq := X86.step_sub_reg_imm (s := s) .q .rsp v (len := len) (by simpa [Live] using h)
  dsimp only
  rw [heq]
  refine ⟨h, rfl, ?_, ?_, rfl, ?_, rfl⟩
  · rw [Regs.get_set_same, Flags.subResult, getReg_q, Value.writeView]; simp
  · intro g hg; exact Regs.get_set_ne _ _ _ _ hg.symm
  · simp [Flags.sub, Flags.fromResult]

theorem step_mov_rr_q {s : Cpu} {len : Nat} (dst src : GPR) (h : s.ms = none) :
    let s1 := X86.step ⟨.mov .q (.reg dst) (.reg src), len⟩ s
    s1.ms = none ∧ s1.rip = s.rip + BitVec.ofNat 64 len ∧
    s1.regs.get dst = s.regs.get src ∧
    (∀ g, g ≠ dst → s1.regs.get g = s.regs.get g) ∧
    s1.mem = s.mem ∧ s1.flags = s.flags ∧ s1.xmm = s.xmm := by
  have heq := X86.step_mov_reg_reg (s := s) .q dst src (len := len) (by simpa [Live] using h)
  dsimp only
  rw [heq]
  refine ⟨h, rfl, ?_, ?_, rfl, rfl, rfl⟩
  · rw [Regs.get_set_same, getReg_q, Value.writeView]
  · intro g hg; exact Regs.get_set_ne _ _ _ _ hg.symm

private theorem step_mov_rm_q {s : Cpu} {len : Nat} (dst : GPR) (ea : Ea) (h : s.ms = none) (hl : ea.lock = false) :
    let s1 := X86.step ⟨.mov .q (.reg dst) (.mem ea), len⟩ s
    s1.ms = none ∧ s1.rip = s.rip + BitVec.ofNat 64 len ∧
    s1.regs.get dst = s.mem.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len)) ∧
    (∀ g, g ≠ dst → s1.regs.get g = s.regs.get g) ∧
    s1.mem = s.mem ∧ s1.flags = s.flags ∧ s1.xmm = s.xmm := by
  have heq := X86.step_mov_reg_mem (s := s) .q dst ea (len := len) (by simpa [Live] using h) (by simp [hl])
  dsimp only
  rw [heq]
  refine ⟨h, rfl, ?_, ?_, rfl, rfl, rfl⟩
  · rw [Regs.get_set_same]; rfl
  · intro g hg; exact Regs.get_set_ne _ _ _ _ hg.symm

private theorem step_mov_mr_q {s : Cpu} {len : Nat} (ea : Ea) (src : GPR) (h : s.ms = none) (hl : ea.lock = false) :
    let s1 := X86.step ⟨.mov .q (.mem ea) (.reg src), len⟩ s
    s1.ms = none ∧ s1.rip = s.rip + BitVec.ofNat 64 len ∧
    s1.regs = s.regs ∧
    s1.mem = s.mem.writeSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len)) (s.regs.get src) ∧
    s1.flags = s.flags ∧ s1.xmm = s.xmm := by
  have heq := X86.step_mov_mem_reg (s := s) .q ea src (len := len) (by simpa [Live] using h) (by simp [hl])
  dsimp only
  rw [heq]
  refine ⟨h, rfl, rfl, ?_, rfl, rfl⟩
  simp [getReg_q]

theorem step_lea_q {s : Cpu} {len : Nat} (dst : GPR) (ea : Ea) (h : s.ms = none)
    (hl : ea.lock = false) (hseg : ea.seg = none := by rfl) :
    let s1 := X86.step ⟨.lea .q dst ea, len⟩ s
    s1.ms = none ∧ s1.rip = s.rip + BitVec.ofNat 64 len ∧
    s1.regs.get dst = ea.addr s (s.rip + BitVec.ofNat 64 len) ∧
    (∀ g, g ≠ dst → s1.regs.get g = s.regs.get g) ∧
    s1.mem = s.mem ∧ s1.flags = s.flags ∧ s1.xmm = s.xmm := by
  have heq := X86.step_lea (s := s) .q dst ea (len := len) (by simpa [Live] using h) (by simp [hl])
  dsimp only
  rw [heq]
  refine ⟨h, rfl, ?_, ?_, rfl, rfl, rfl⟩
  · rw [Regs.get_set_same, Value.writeView]; simp [Ea.addr, hseg]
  · intro g hg; exact Regs.get_set_ne _ _ _ _ hg.symm

theorem step_inc_q {s : Cpu} {len : Nat} (r : GPR) (h : s.ms = none) :
    let s1 := X86.step ⟨.un .inc .q (.reg r), len⟩ s
    s1.ms = none ∧ s1.rip = s.rip + BitVec.ofNat 64 len ∧
    s1.regs.get r = s.regs.get r + 1#64 ∧
    (∀ g, g ≠ r → s1.regs.get g = s.regs.get g) ∧
    s1.mem = s.mem ∧ s1.flags.df = s.flags.df ∧ s1.xmm = s.xmm := by
  have heq := X86.step_inc_reg (s := s) .q r (len := len) (by simpa [Live] using h)
  dsimp only
  rw [heq]
  refine ⟨h, rfl, ?_, ?_, rfl, ?_, rfl⟩
  · rw [Regs.get_set_same, Flags.addResult, getReg_q, Value.writeView]; simp
  · intro g hg; exact Regs.get_set_ne _ _ _ _ hg.symm
  · simp [Flags.inc, Flags.fromResult]

private theorem step_xor_zero_d {s : Cpu} {len : Nat} (r : GPR) (h : s.ms = none) :
    let s1 := X86.step ⟨.bin .xor .d (.reg r) (.reg r), len⟩ s
    s1.ms = none ∧ s1.rip = s.rip + BitVec.ofNat 64 len ∧
    s1.regs.get r = 0#64 ∧
    (∀ g, g ≠ r → s1.regs.get g = s.regs.get g) ∧
    s1.mem = s.mem ∧ s1.flags.df = s.flags.df ∧ s1.xmm = s.xmm := by
  have heq := X86.step_xor_reg_reg (s := s) .d r r (len := len) (by simpa [Live] using h)
  dsimp only
  rw [heq]
  refine ⟨h, rfl, ?_, ?_, rfl, ?_, rfl⟩
  · rw [Regs.get_set_same]; simp [Value.writeView, Value.trunc]
  · intro g hg; exact Regs.get_set_ne _ _ _ _ hg.symm
  · simp [Flags.logic, Flags.fromResult]

private theorem step_vload_dqu {s : Cpu} {len : Nat} (d : XmmReg) (ea : Ea)
    (h : s.ms = none) (hl : ea.lock = false) :
    X86.step ⟨.vload .dqu d ea, len⟩ s =
      { s with xmm := s.xmm.set d (s.readMem128 (ea.addr s (s.rip + BitVec.ofNat 64 len))),
               rip := s.rip + BitVec.ofNat 64 len } := by
  simp [X86.step, Cpu.stopped, h, hl, Cpu.setXmm, Cpu.setRip, Op.lockIllegal, Op.anyLocked,
    Op.lockable, VMovKind.aligned]

private theorem step_vstore_dqu {s : Cpu} {len : Nat} (ea : Ea) (r : XmmReg)
    (h : s.ms = none) (hl : ea.lock = false) :
    X86.step ⟨.vstore .dqu ea r, len⟩ s =
      { (s.writeMem128 (ea.addr s (s.rip + BitVec.ofNat 64 len)) (s.getXmm r)) with
        rip := s.rip + BitVec.ofNat 64 len } := by
  simp [X86.step, Cpu.stopped, h, hl, Cpu.setRip, Op.lockIllegal, Op.anyLocked, Op.lockable,
    VMovKind.aligned]

private theorem writeMem_32_byte (mem : Mem) (dstAddr srcAddr : Nat)
    (hfitDst : Fits dstAddr 32) (hfitSrc : Fits srcAddr 32) :
    let lq0 := mem.readN (addr srcAddr) 8
    let lq1 := mem.readN (addr (srcAddr + 8)) 8
    let lq2 := mem.readN (addr (srcAddr + 16)) 8
    let lq3 := mem.readN (addr (srcAddr + 24)) 8
    let m1 := (((mem.writeSize .q (addr dstAddr) lq0).writeSize .q (addr (dstAddr + 8)) lq1).writeSize
      .q (addr (dstAddr + 16)) lq2).writeSize .q (addr (dstAddr + 24)) lq3
    (∀ i < 32, m1.read (addr (dstAddr + i)) = mem.read (addr (srcAddr + i))) ∧
    (∀ p, ¬Within dstAddr 32 p → m1.read p = mem.read p) := by
  intro lq0 lq1 lq2 lq3 m1
  have hf0 : Fits dstAddr 8 := by unfold Fits at hfitDst ⊢; omega
  have hf8 : Fits (dstAddr + 8) 8 := by unfold Fits at hfitDst ⊢; omega
  have hf16 : Fits (dstAddr + 16) 8 := by unfold Fits at hfitDst ⊢; omega
  have hf24 : Fits (dstAddr + 24) 8 := by unfold Fits at hfitDst ⊢; omega
  have hs0 : Fits srcAddr 8 := by unfold Fits at hfitSrc ⊢; omega
  have hs8 : Fits (srcAddr + 8) 8 := by unfold Fits at hfitSrc ⊢; omega
  have hs16 : Fits (srcAddr + 16) 8 := by unfold Fits at hfitSrc ⊢; omega
  have hs24 : Fits (srcAddr + 24) 8 := by unfold Fits at hfitSrc ⊢; omega
  have haddr_within (k : Nat) (hk : k < 32) :
      ∀ {lo}, lo + 8 ≤ 32 → (k < lo ∨ lo + 8 ≤ k) → ¬Within (dstAddr + lo) 8 (addr (dstAddr + k)) := by
    intro lo hlo hnot hw
    unfold Fits at hfitDst
    unfold Within at hw
    simp only [addr, BitVec.toNat_ofNat] at hw
    rw [Nat.mod_eq_of_lt (by omega)] at hw
    omega
  constructor
  · intro i hi
    rcases (by omega : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32)) with
      h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [writeMem_q_unchanged _ (dstAddr + 24) lq3 hf24 _ (haddr_within i hi (by omega) (by omega))]
      rw [writeMem_q_unchanged _ (dstAddr + 16) lq2 hf16 _ (haddr_within i hi (by omega) (by omega))]
      rw [writeMem_q_unchanged _ (dstAddr + 8) lq1 hf8 _ (haddr_within i hi (by omega) (by omega))]
      rw [writeMem_q_inside mem dstAddr lq0 hf0 i h1]
      exact readN_getByte mem srcAddr hs0 i h1
    · rw [writeMem_q_unchanged _ (dstAddr + 24) lq3 hf24 _ (haddr_within i hi (by omega) (by omega))]
      rw [writeMem_q_unchanged _ (dstAddr + 16) lq2 hf16 _ (haddr_within i hi (by omega) (by omega))]
      rw [show dstAddr + i = (dstAddr + 8) + (i - 8) by omega]
      rw [writeMem_q_inside _ (dstAddr + 8) lq1 hf8 (i - 8) (by omega)]
      rw [show srcAddr + i = (srcAddr + 8) + (i - 8) by omega]
      exact readN_getByte mem (srcAddr + 8) hs8 (i - 8) (by omega)
    · rw [writeMem_q_unchanged _ (dstAddr + 24) lq3 hf24 _ (haddr_within i hi (by omega) (by omega))]
      rw [show dstAddr + i = (dstAddr + 16) + (i - 16) by omega]
      rw [writeMem_q_inside _ (dstAddr + 16) lq2 hf16 (i - 16) (by omega)]
      rw [show srcAddr + i = (srcAddr + 16) + (i - 16) by omega]
      exact readN_getByte mem (srcAddr + 16) hs16 (i - 16) (by omega)
    · rw [show dstAddr + i = (dstAddr + 24) + (i - 24) by omega]
      rw [writeMem_q_inside _ (dstAddr + 24) lq3 hf24 (i - 24) (by omega)]
      rw [show srcAddr + i = (srcAddr + 24) + (i - 24) by omega]
      exact readN_getByte mem (srcAddr + 24) hs24 (i - 24) (by omega)
  · intro p hp
    unfold Within at hp
    rw [writeMem_q_unchanged _ (dstAddr + 24) lq3 hf24 p (by unfold Within; omega)]
    rw [writeMem_q_unchanged _ (dstAddr + 16) lq2 hf16 p (by unfold Within; omega)]
    rw [writeMem_q_unchanged _ (dstAddr + 8) lq1 hf8 p (by unfold Within; omega)]
    exact writeMem_q_unchanged mem dstAddr lq0 hf0 p (by unfold Within; omega)

private theorem rsp_sub_sub (x : Val) (a b c : Nat) (h : a + b = c) :
    (x - BitVec.ofNat 64 a) - BitVec.ofNat 64 b = x - BitVec.ofNat 64 c := by
  subst h; bv_omega

private theorem rsp_sub_add (x : Val) (a b c : Nat) (h : b + c = a) :
    (x - BitVec.ofNat 64 a) + BitVec.ofNat 64 b = x - BitVec.ofNat 64 c := by
  subst h; bv_omega

theorem rsp_sub_add_eq (x : Val) (a : Nat) :
    (x - BitVec.ofNat 64 a) + BitVec.ofNat 64 a = x := by
  bv_omega

theorem stack_sub_range {rsp0 : Val} (hbound : 864 ≤ rsp0.toNat + 8 ∧ rsp0.toNat + 8 ≤ 2 ^ 64)
    {e : Env} (he_rsp : e.cpu.regs.get .rsp = rsp0) (he_bd : e.bound = 864) :
    ∀ p, rsp0.toNat - 856 ≤ p.toNat ∧ p.toNat < rsp0.toNat + 8 →
      Lantern.Proofs.X86_64.Contract.stack e p := by
  intro p ⟨h1, h2⟩
  change (p - (e.cpu.regs.get .rsp + 8#64 - BitVec.ofNat 64 e.bound)).toNat < e.bound
  rw [he_rsp, he_bd]
  have hlo : (rsp0 + 8#64 - BitVec.ofNat 64 864).toNat = rsp0.toNat - 856 := by
    have hrsp_ge : 856 ≤ rsp0.toNat := by omega
    have h8 : rsp0 + 8#64 - BitVec.ofNat 64 864 = rsp0 - 856#64 := by bv_omega
    rw [h8, addr_sub_eq rsp0 856 hrsp_ge]
  rw [BitVec.toNat_sub, hlo]
  have hp_lt : p.toNat < 2 ^ 64 := p.isLt
  have hsub : (2 ^ 64 - (rsp0.toNat - 856) + p.toNat) % 2 ^ 64 = p.toNat - (rsp0.toNat - 856) := by
    have : 2 ^ 64 - (rsp0.toNat - 856) + p.toNat = 2 ^ 64 + (p.toNat - (rsp0.toNat - 856)) := by omega
    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  rw [hsub]
  omega

theorem dataAccess_addresses_within {w : Bool} {a : Val} {n : Nat} {p : Val}
    (hfit : Fits a.toNat n) (hp : p ∈ (DataAccess.mk w a n).addresses) :
    Within a.toNat n p := by
  unfold DataAccess.addresses at hp
  simp only [List.mem_map, List.mem_range] at hp
  rcases hp with ⟨j, hj, rfl⟩
  have ha : addr a.toNat = a := by apply BitVec.eq_of_toNat_eq; simp [addr]
  rw [← ha, addr_add_nat a.toNat j (by unfold Fits at hfit; omega)]
  unfold Fits at hfit
  unfold Within
  simp only [addr, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega


theorem codeRanges (e : Env) (h : HasLinkedCode e) :
    (∀ p, Within (caller e).toNat 231 p → Lantern.Proofs.X86_64.Contract.code e p) ∧
    (∀ p, Within e.base.toNat 69 p → Lantern.Proofs.X86_64.Contract.code e p) ∧
    (∀ p, Within (crypto e).toNat 1200 p → Lantern.Proofs.X86_64.Contract.code e p) := by
  have placed := h.placed
  have order := h.cryptoAfterCaller
  have before := h.callerAfterShort
  have callerNat := addr_add_eq e.base e.entryOffset (by omega)
  have cryptoNat := addr_add_eq e.base (e.textSize - 1200) (by omega)
  have code_of_within (p : Val) (hp : Within e.base.toNat e.textSize p) :
      Lantern.Proofs.X86_64.Contract.code e p := by
    unfold Within at hp
    unfold Lantern.Proofs.X86_64.Contract.code
    have hAddr := p.isLt
    have modEq : 2 ^ 64 - e.base.toNat + p.toNat = 2 ^ 64 + (p.toNat - e.base.toNat) := by omega
    rw [BitVec.toNat_sub, modEq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    apply code_of_within
    unfold Within at hp ⊢
    change (e.base + BitVec.ofNat 64 e.entryOffset).toNat ≤ p.toNat ∧ _ at hp
    change _ ∧ p.toNat < (e.base + BitVec.ofNat 64 e.entryOffset).toNat + 231 at hp
    rw [callerNat] at hp
    omega
  · intro p hp
    apply code_of_within
    unfold Within at hp ⊢
    omega
  · intro p hp
    apply code_of_within
    unfold Within crypto at hp
    unfold Within
    rw [cryptoNat] at hp
    omega


theorem runCopy32
    (e : Env) (hfix : HasLinkedCode e) (s : Cpu) (off : Nat)
    (srcReg dstReg : GPR) (srcAddr dstAddr : Nat)
    (hsrcReg : s.regs.get srcReg = addr srcAddr)
    (hdstReg : s.regs.get dstReg = addr dstAddr)
    (hfitSrc : Fits srcAddr 32) (hfitDst : Fits dstAddr 32)
    (hlive : s.ms = none)
    (hrip : s.rip = (caller e) + BitVec.ofNat 64 off)
    (hload : bytesLoaded (linkedBytes (shortDisp e)) (caller e) s.mem)
    (hoff_fit : off + 18 ≤ 231)
    (hi0 : instrAt (shortDisp e) off = some ⟨.vload .dqu .x0 { base := some srcReg }, 4⟩)
    (hi1 : instrAt (shortDisp e) (off + 4) = some ⟨.vload .dqu .x1 { base := some srcReg, disp := 0x10#64 }, 5⟩)
    (hi2 : instrAt (shortDisp e) (off + 9) = some ⟨.vstore .dqu { base := some dstReg } .x0, 4⟩)
    (hi3 : instrAt (shortDisp e) (off + 13) = some ⟨.vstore .dqu { base := some dstReg, disp := 0x10#64 } .x1, 5⟩)
    (hdst_away : Apart dstAddr 32 (caller e).toNat 231) :
    ∃ s' tr,
      Run e.fetch s tr s' ∧
      s'.ms = none ∧
      s'.rip = (caller e) + BitVec.ofNat 64 (off + 18) ∧
      s'.regs = s.regs ∧
      s'.flags = s.flags ∧
      (∀ i < 32, s'.mem.read (addr (dstAddr + i)) = s.mem.read (addr (srcAddr + i))) ∧
      (∀ p, ¬Within dstAddr 32 p → s'.mem.read p = s.mem.read p) ∧
      bytesLoaded (linkedBytes (shortDisp e)) (caller e) s'.mem ∧
      tr.length = 4 ∧
      (∀ p ∈ tr, isCall p.2 = false ∧ isReturn p.2 = false) ∧
      (∀ x ∈ observe s (tr.map Prod.snd), x.1.regs.get .rsp = s.regs.get .rsp) ∧
      fnDataBytes e false (observe s (tr.map Prod.snd)) =
        ([⟨false, addr srcAddr, 16⟩, ⟨false, addr (srcAddr + 16), 16⟩].flatMap DataAccess.addresses).filter
          (fun p => !(decide (Lantern.Proofs.X86_64.Contract.stack e p)) &&
            !(decide (Lantern.Proofs.X86_64.Contract.code e p))) ∧
      fnDataBytes e true (observe s (tr.map Prod.snd)) =
        ([⟨true, addr dstAddr, 16⟩, ⟨true, addr (dstAddr + 16), 16⟩].flatMap DataAccess.addresses).filter
          (fun p => !(decide (Lantern.Proofs.X86_64.Contract.stack e p)) &&
            !(decide (Lantern.Proofs.X86_64.Contract.code e p))) := by
  let j0 : Instr := ⟨.vload .dqu .x0 { base := some srcReg }, 4⟩
  let j1 : Instr := ⟨.vload .dqu .x1 { base := some srcReg, disp := 0x10#64 }, 5⟩
  let j2 : Instr := ⟨.vstore .dqu { base := some dstReg } .x0, 4⟩
  let j3 : Instr := ⟨.vstore .dqu { base := some dstReg, disp := 0x10#64 } .x1, 5⟩
  have hf0 : e.fetch s = some j0 := by
    exact callerFetch hfix s off j0 hload hrip hi0 (by dsimp [j0]; omega) (by omega)
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = X86.step j0 s := ⟨_, rfl⟩
  let lq0 := s.mem.readN (addr srcAddr) 8
  let lq1 := s.mem.readN (addr (srcAddr + 8)) 8
  let lq2 := s.mem.readN (addr (srcAddr + 16)) 8
  let lq3 := s.mem.readN (addr (srcAddr + 24)) 8
  let lv0 : BitVec 128 := lq1.setWidth 128 <<< 64 ||| lq0.setWidth 128
  let lv1 : BitVec 128 := lq3.setWidth 128 <<< 64 ||| lq2.setWidth 128
  have hsrc_ea0 : Ea.addr { base := some srcReg } s (s.rip + 4#64) = addr srcAddr := by
    simp [Ea.addr, Ea.offset, hsrcReg]
  have hs1 : s1 = { s with xmm := s.xmm.set .x0 lv0, rip := (caller e) + BitVec.ofNat 64 (off + 4) } := by
    rw [hs1_eq]; dsimp only [j0]
    rw [step_vload_dqu .x0 { base := some srcReg } hlive rfl, hsrc_ea0, hrip, BitVec.add_assoc,
      ← BitVec.ofNat_add]
    have hadd8 : addr srcAddr + 8 = addr (srcAddr + 8) :=
      addr_add_nat srcAddr 8 (by unfold Fits at hfitSrc; omega)
    simp only [Cpu.readMem128, Cpu.readMem, hadd8]; rfl
  have hf1 : e.fetch s1 = some j1 := by
    apply callerFetch hfix s1 (off + 4) j1
    · rw [hs1]; exact hload
    · rw [hs1]
    · exact hi1
    · dsimp [j1]; omega
    · omega
  obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = X86.step j1 s1 := ⟨_, rfl⟩
  have h1_ea : Ea.addr { base := some srcReg, disp := 0x10#64 } s1 (s1.rip + 5#64) = addr (srcAddr + 16) := by
    have h1_src : s1.regs.get srcReg = addr srcAddr := by rw [hs1]; exact hsrcReg
    simp [Ea.addr, Ea.offset, h1_src]
    exact addr_add_nat srcAddr 16 (by unfold Fits at hfitSrc; omega)
  have hs2 : s2 = { s1 with xmm := s1.xmm.set .x1 lv1, rip := (caller e) + BitVec.ofNat 64 (off + 9) } := by
    rw [hs2_eq]; dsimp only [j1]
    rw [step_vload_dqu .x1 { base := some srcReg, disp := 0x10#64 } (by rw [hs1]; exact hlive) rfl, h1_ea]
    have h1_mem : s1.mem = s.mem := by rw [hs1]
    have h1_rip : s1.rip + BitVec.ofNat 64 5 = (caller e) + BitVec.ofNat 64 (off + 9) := by
      rw [hs1, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [h1_rip]
    have hadd24 : addr (srcAddr + 16) + 8 = addr (srcAddr + 24) :=
      addr_add_nat (srcAddr + 16) 8 (by unfold Fits at hfitSrc; omega)
    simp only [Cpu.readMem128, Cpu.readMem, h1_mem, hadd24]; rfl
  have hf2 : e.fetch s2 = some j2 := by
    apply callerFetch hfix s2 (off + 9) j2
    · rw [hs2, hs1]; exact hload
    · rw [hs2]
    · exact hi2
    · dsimp [j2]; omega
    · omega
  obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = X86.step j2 s2 := ⟨_, rfl⟩
  let mem1 := (s.mem.writeSize .q (addr dstAddr) lq0).writeSize .q (addr (dstAddr + 8)) lq1
  have hdst_ea2 : Ea.addr { base := some dstReg } s2 (s2.rip + 4#64) = addr dstAddr := by
    have h2_dst : s2.regs.get dstReg = addr dstAddr := by rw [hs2, hs1]; exact hdstReg
    simp [Ea.addr, Ea.offset, h2_dst]
  have hs3 : s3 = { s2 with mem := mem1, rip := (caller e) + BitVec.ofNat 64 (off + 13) } := by
    rw [hs3_eq]; dsimp only [j2]
    rw [step_vstore_dqu { base := some dstReg } .x0 (by rw [hs2, hs1]; exact hlive) rfl]
    have h2_xmm : s2.getXmm .x0 = lv0 := by
      change s2.xmm.get .x0 = lv0
      rw [hs2]; dsimp only
      rw [Xmms.get_set_ne _ .x1 .x0 lv1 (by decide), hs1]; dsimp only
      exact Xmms.get_set_same s.xmm .x0 lv0
    have h2_mem : s2.mem = s.mem := by rw [hs2, hs1]
    have h2_rip : s2.rip + BitVec.ofNat 64 4 = (caller e) + BitVec.ofNat 64 (off + 13) := by
      rw [hs2, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hadd8 : addr dstAddr + 8 = addr (dstAddr + 8) :=
      addr_add_nat dstAddr 8 (by unfold Fits at hfitDst; omega)
    rw [hdst_ea2, h2_xmm, h2_rip]
    unfold Cpu.writeMem128 Cpu.writeMem
    rw [h2_mem, hadd8, xmm_lo64, xmm_hi64]
  have hload3 : bytesLoaded (linkedBytes (shortDisp e)) (caller e) s3.mem := by
    rw [hs3]
    apply bytesLoaded_preserved (fun p hp => ?_) hload
    have hnw : ¬Within dstAddr 16 p := by
      unfold Within at hp ⊢; unfold Apart at hdst_away; rw [linkedBytes_size] at hp; omega
    have hnw8a : ¬Within dstAddr 8 p := by unfold Within at hnw ⊢; omega
    have hnw8b : ¬Within (dstAddr + 8) 8 p := by unfold Within at hnw ⊢; omega
    dsimp only [mem1]
    rw [writeMem_q_unchanged _ (dstAddr + 8) lq1 (by unfold Fits at hfitDst ⊢; omega) p hnw8b]
    exact writeMem_q_unchanged s.mem dstAddr lq0 (by unfold Fits at hfitDst ⊢; omega) p hnw8a
  have hf3 : e.fetch s3 = some j3 := by
    exact callerFetch hfix s3 (off + 13) j3 hload3 (by rw [hs3]) hi3 (by dsimp [j3]; omega) (by omega)
  obtain ⟨s4, hs4_eq⟩ : ∃ s4, s4 = X86.step j3 s3 := ⟨_, rfl⟩
  let mem2 := (mem1.writeSize .q (addr (dstAddr + 16)) lq2).writeSize .q (addr (dstAddr + 24)) lq3
  have hdst_ea3 : Ea.addr { base := some dstReg, disp := 0x10#64 } s3 (s3.rip + 5#64) = addr (dstAddr + 16) := by
    have h3_dst : s3.regs.get dstReg = addr dstAddr := by rw [hs3, hs2, hs1]; exact hdstReg
    simp [Ea.addr, Ea.offset, h3_dst]
    exact addr_add_nat dstAddr 16 (by unfold Fits at hfitDst; omega)
  have hs4 : s4 = { s3 with mem := mem2, rip := (caller e) + BitVec.ofNat 64 (off + 18) } := by
    rw [hs4_eq]; dsimp only [j3]
    rw [step_vstore_dqu { base := some dstReg, disp := 0x10#64 } .x1 (by rw [hs3, hs2, hs1]; exact hlive) rfl]
    have h3_xmm : s3.getXmm .x1 = lv1 := by
      change s3.xmm.get .x1 = lv1
      rw [hs3, hs2]; dsimp only
      exact Xmms.get_set_same _ .x1 lv1
    have h3_mem : s3.mem = mem1 := by rw [hs3]
    have h3_rip : s3.rip + BitVec.ofNat 64 5 = (caller e) + BitVec.ofNat 64 (off + 18) := by
      rw [hs3, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hadd24 : addr (dstAddr + 16) + 8 = addr (dstAddr + 24) :=
      addr_add_nat (dstAddr + 16) 8 (by unfold Fits at hfitDst; omega)
    rw [hdst_ea3, h3_xmm, h3_rip]
    unfold Cpu.writeMem128 Cpu.writeMem
    rw [h3_mem, hadd24, xmm_lo64, xmm_hi64]
  have hwm := writeMem_32_byte s.mem dstAddr srcAddr hfitDst hfitSrc
  have hs4_mem : s4.mem = mem2 := by rw [hs4]
  have hload4 : bytesLoaded (linkedBytes (shortDisp e)) (caller e) s4.mem := by
    rw [hs4_mem]
    apply bytesLoaded_preserved (fun p hp => hwm.2 p (by
      unfold Within at hp ⊢; unfold Apart at hdst_away; rw [linkedBytes_size] at hp; omega)) hload
  have hrun : Run e.fetch s [(s.rip, j0), (s1.rip, j1), (s2.rip, j2), (s3.rip, j3)] s4 :=
    .step hlive hf0 (hs1_eq ▸ .step (by rw [hs1]; exact hlive) hf1
      (hs2_eq ▸ .step (by rw [hs2, hs1]; exact hlive) hf2
        (hs3_eq ▸ .step (by rw [hs3, hs2, hs1]; exact hlive) hf3 (hs4_eq ▸ .nil s4))))
  have hobs : observe s [j0, j1, j2, j3] = [(s, j0), (s1, j1), (s2, j2), (s3, j3)] := by
    simp [observe, hs1_eq, hs2_eq, hs3_eq]
  refine ⟨s4, [(s.rip, j0), (s1.rip, j1), (s2.rip, j2), (s3.rip, j3)], hrun,
    by rw [hs4, hs3, hs2, hs1]; exact hlive,
    by rw [hs4],
    by rw [hs4, hs3, hs2, hs1],
    by rw [hs4, hs3, hs2, hs1],
    fun i hi => by rw [hs4_mem]; exact hwm.1 i hi,
    fun p hp => by rw [hs4_mem]; exact hwm.2 p hp,
    hload4, rfl, ?_, ?_, ?_, ?_⟩
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  · intro x hx
    simp only [List.map_cons, List.map_nil, hobs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · rfl
    · rw [hs1]
    · rw [hs2, hs1]
    · rw [hs3, hs2, hs1]
  · change fnDataBytes e false (observe s [j0, j1, j2, j3]) = _
    rw [hobs]
    simp only [fnDataBytes, fnAccessList, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      fnAccessOf, fnDataAccesses, j0, j1, j2, j3]
    rw [hsrc_ea0, h1_ea]
    simp
  · change fnDataBytes e true (observe s [j0, j1, j2, j3]) = _
    rw [hobs]
    simp only [fnDataBytes, fnAccessList, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      fnAccessOf, fnDataAccesses, j0, j1, j2, j3]
    rw [hdst_ea2, hdst_ea3]
    simp



private theorem run_push_step
    (e : Env) (_hfix : HasLinkedCode e) (s : Cpu) (_off len : Nat) (r : GPR)
    (hlive : s.ms = none)
    (hrip : s.rip = (caller e) + BitVec.ofNat 64 _off)
    (hload : bytesLoaded (linkedBytes (shortDisp e)) (caller e) s.mem)
    (hrsp_fit : 8 ≤ (s.regs.get .rsp).toNat ∧ (s.regs.get .rsp).toNat ≤ 2 ^ 64)
    (haway : ∀ p, Within ((s.regs.get .rsp).toNat - 8) 8 p →
      ¬Lantern.Proofs.X86_64.Contract.code e p ∧ Lantern.Proofs.X86_64.Contract.stack e p)
    (hc_caller : ∀ p, Within (caller e).toNat 231 p → Lantern.Proofs.X86_64.Contract.code e p) :
    ∃ s1,
      s1 = X86.step ⟨.push .q (.reg r), len⟩ s ∧
      s1.ms = none ∧
      s1.rip = (caller e) + BitVec.ofNat 64 (_off + len) ∧
      s1.regs.get .rsp = s.regs.get .rsp - 8#64 ∧
      (∀ g, g ≠ .rsp → s1.regs.get g = s.regs.get g) ∧
      s1.flags = s.flags ∧
      s1.mem.readSize .q (s.regs.get .rsp - 8#64) = s.regs.get r ∧
      (∀ p, ¬Within ((s.regs.get .rsp).toNat - 8) 8 p → s1.mem.read p = s.mem.read p) ∧
      bytesLoaded (linkedBytes (shortDisp e)) (caller e) s1.mem ∧
      fnDataBytes e false [(s, ⟨.push .q (.reg r), len⟩)] = [] ∧
      fnDataBytes e true [(s, ⟨.push .q (.reg r), len⟩)] = [] := by
  have hsp8_eq : s.regs.get .rsp - 8#64 = addr ((s.regs.get .rsp).toNat - 8) := by
    apply BitVec.eq_of_toNat_eq
    rw [addr_sub_eq _ 8 hrsp_fit.1]
    simp only [addr, BitVec.toNat_ofNat]
    exact (Nat.mod_eq_of_lt (by omega)).symm
  have hsp8_fit : Fits ((s.regs.get .rsp - 8#64).toNat) 8 := by
    rw [addr_sub_eq _ 8 hrsp_fit.1]; unfold Fits; omega
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = X86.step ⟨.push .q (.reg r), len⟩ s := ⟨_, rfl⟩
  have ⟨hlive1, hrip1, hrsp1, hrg1, hmem1, hfl1, _⟩ := hs1_eq ▸ step_push_q r hlive
  refine ⟨s1, hs1_eq, hlive1, ?_, hrsp1, hrg1, hfl1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hrip1, hrip, BitVec.add_assoc, ← BitVec.ofNat_add]
  · rw [hmem1]; exact readSize_q_writeSize_q s.mem _ _ hsp8_fit
  · intro p hnw
    rw [hmem1, hsp8_eq]
    exact writeMem_q_unchanged s.mem ((s.regs.get .rsp).toNat - 8) _ (by unfold Fits; omega) p hnw
  · apply bytesLoaded_preserved (fun p hp => ?_) hload
    rw [linkedBytes_size] at hp
    rw [hmem1, hsp8_eq]
    exact writeMem_q_unchanged s.mem ((s.regs.get .rsp).toNat - 8) _ (by unfold Fits; omega) p
      (fun hw => (haway p hw).1 (hc_caller p hp))
  · apply fnDataBytes_eq_nil_of_filtered
    intro x hx da hda hwb
    simp only [List.mem_singleton] at hx; subst hx
    simp only [fnAccessOf, fnDataAccesses, dataAccesses, Option.getD_some] at hda
    simp only [List.mem_singleton] at hda
    subst hda; cases hwb
  · apply fnDataBytes_eq_nil_of_filtered
    intro x hx da hda hwb p hp
    simp only [List.mem_singleton] at hx; subst hx
    simp only [fnAccessOf, fnDataAccesses, dataAccesses, Option.getD_some] at hda
    simp only [List.mem_singleton] at hda
    subst hda
    have hw := dataAccess_addresses_within hsp8_fit hp
    rw [addr_sub_eq _ 8 hrsp_fit.1] at hw
    exact Or.inl (haway p hw).2



set_option maxHeartbeats 2500000 in
theorem runPrologue
    (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : HasLinkedCode e)
    (hadm : Lantern.Proofs.X86_64.Contract.Admissible (argsList a)
      (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = 864) :
    let rsp0 := e.cpu.regs.get .rsp
    let rspFrame := rsp0 - 200#64
    ∃ s tr,
      Run e.fetch e.cpu tr s ∧
      s.ms = none ∧
      s.rip = (caller e) + 0x43#64 ∧
      s.regs.get .rsp = rspFrame ∧
      s.regs.get .rbx = addr a.tree ∧
      s.regs.get .rbp = BitVec.ofNat 64 (expectedSize m a.tree) ∧
      s.regs.get .r12 = 0#64 ∧
      s.flags.df = false ∧
      s.mem.readSize .q (rspFrame + 200#64) = e.cpu.mem.readSize .q rsp0 ∧
      s.mem.readSize .q (rspFrame + 192#64) = e.cpu.regs.get .rbx ∧
      s.mem.readSize .q (rspFrame + 184#64) = e.cpu.regs.get .rbp ∧
      s.mem.readSize .q (rspFrame + 176#64) = e.cpu.regs.get .r12 ∧
      s.mem.readSize .q (rspFrame + 168#64) = e.cpu.regs.get .r13 ∧
      s.mem.readSize .q (rspFrame + 160#64) = e.cpu.regs.get .r14 ∧
      s.mem.readSize .q (rspFrame + 152#64) = e.cpu.regs.get .r15 ∧
      bytesLoaded (linkedBytes (shortDisp e)) (caller e) s.mem ∧
      bytesLoaded (lantern_sha256_short.linkedBytes (cryptoDisp e)) e.base s.mem ∧
      Crypto.X86_64.ImageLoaded (crypto e) s.mem ∧
      HoldsU64 s.mem.read a.tree (expectedSize m a.tree) ∧
      u64At s.mem.read (rspFrame.toNat + 128) = 64 ∧
      HoldsRoot s.mem.read (rspFrame.toNat + 64) (rootAt m a.leaf) ∧
      (∀ i : Fin MERKLE_DEPTH, HoldsRoot s.mem.read (a.tree + 8 + 32 * i.val) (readBranch m a.tree)[i]) ∧
      (∀ p, ¬Within a.tree 8 p → ¬Within (rspFrame.toNat + 64) 32 p →
        ¬Within (rspFrame.toNat + 152) 48 p →
        ¬Within (rspFrame.toNat + 128) 8 p → s.mem.read p = e.cpu.mem.read p) ∧
      tr.length = 18 ∧
      (∀ p ∈ tr, isCall p.2 = false ∧ isReturn p.2 = false) ∧
      (∀ x ∈ observe e.cpu (tr.map Prod.snd),
        rspFrame.toNat ≤ (x.1.regs.get .rsp).toNat ∧ (x.1.regs.get .rsp).toNat ≤ rsp0.toNat) ∧
      fnDataBytes e false (observe e.cpu (tr.map Prod.snd)) =
        ([⟨false, addr a.leaf, 16⟩, ⟨false, addr (a.leaf + 16), 16⟩].flatMap DataAccess.addresses ++
         (DataAccess.mk false (addr a.tree) 8).addresses).filter
          (fun p => !(decide (Lantern.Proofs.X86_64.Contract.stack e p)) &&
            !(decide (Lantern.Proofs.X86_64.Contract.code e p))) ∧
      fnDataBytes e true (observe e.cpu (tr.map Prod.snd)) =
        ((DataAccess.mk true (addr a.tree) 8).addresses).filter
          (fun p => !(decide (Lantern.Proofs.X86_64.Contract.stack e p)) &&
            !(decide (Lantern.Proofs.X86_64.Contract.code e p))) := by
  intro rsp0 rspFrame
  have hrsp0_def : rsp0 = e.cpu.regs.get .rsp := rfl
  have hload0 := hadm.loaded
  rw [hfix.loaded] at hload0
  rcases hload0 with ⟨hloadSha0, hloadCaller0, hloadCrypto0⟩
  have placed := hfix.placed
  have order := hfix.cryptoAfterCaller
  have cryptoNat : (crypto e).toNat = e.base.toNat + (e.textSize - 1200) :=
    addr_add_eq e.base (e.textSize - 1200) (by omega)
  have hstkFits := hadm.stackFits
  rw [hbound, ← hrsp0_def] at hstkFits
  have hstkSub := stack_sub_range hstkFits hrsp0_def.symm hbound
  have hrsp_ge : 856 ≤ rsp0.toNat := by omega
  have hrsp_le : rsp0.toNat ≤ 2 ^ 64 - 8 := by omega
  have hrspF_nat : rspFrame.toNat = rsp0.toNat - 200 := addr_sub_eq rsp0 200 (by omega)
  have ⟨hc_caller, hc_sha, hc_crypto⟩ := codeRanges e hfix
  have haway_stk : ∀ {lo n : Nat}, rsp0.toNat - 856 ≤ lo → lo + n ≤ rsp0.toNat + 8 →
      ∀ p, Within lo n p → ¬Lantern.Proofs.X86_64.Contract.code e p ∧ Lantern.Proofs.X86_64.Contract.stack e p := by
    intro lo n h1 h2 p hp
    have hs : Lantern.Proofs.X86_64.Contract.stack e p := hstkSub p (by unfold Within at hp; omega)
    exact ⟨(hadm.stackApart p hs).1, hs⟩
  have hpc0 : e.cpu.rip = (caller e) + 0x00#64 := by simpa [caller] using hadm.pc
  have hf0 : e.fetch e.cpu = some i00 := by
    exact callerFetch hfix e.cpu 0 i00 hloadCaller0 hpc0 rfl (by decide) (by decide)
  obtain ⟨s1, hs1_eq, hlive1, hs1_rip, hs1_rsp, hrg1, hfl1, hslot1, hpres1, hld1, hrd1, hwr1⟩ :=
    run_push_step e hfix e.cpu 0 1 .rbx hadm.live hpc0 hloadCaller0
      ⟨by rw [← hrsp0_def]; omega, by rw [← hrsp0_def]; omega⟩
      (by rw [← hrsp0_def]; exact haway_stk (by omega) (by omega)) hc_caller
  have hs1_rsp' : s1.regs.get .rsp = rsp0 - 8#64 := hs1_rsp
  have hf1 : e.fetch s1 = some i01 := by
    exact callerFetch hfix s1 1 i01 hld1 hs1_rip rfl (by decide) (by decide)
  obtain ⟨s2, hs2_eq, hlive2, hs2_rip, hs2_rsp', hrg2, hfl2, hslot2, hpres2, hld2, hrd2, hwr2⟩ :=
    run_push_step e hfix s1 1 1 .rbp hlive1 hs1_rip hld1
      (by rw [hs1_rsp', addr_sub_eq rsp0 8 (by omega)]; omega)
      (by rw [hs1_rsp', addr_sub_eq rsp0 8 (by omega)]; exact haway_stk (by omega) (by omega)) hc_caller
  have hs2_rsp : s2.regs.get .rsp = rsp0 - 16#64 := by rw [hs2_rsp', hs1_rsp']; exact rsp_sub_sub rsp0 8 8 16 rfl
  have hf2 : e.fetch s2 = some i02 := by
    exact callerFetch hfix s2 2 i02 hld2 hs2_rip rfl (by decide) (by decide)
  obtain ⟨s3, hs3_eq, hlive3, hs3_rip, hs3_rsp', hrg3, hfl3, hslot3, hpres3, hld3, hrd3, hwr3⟩ :=
    run_push_step e hfix s2 2 2 .r12 hlive2 hs2_rip hld2
      (by rw [hs2_rsp, addr_sub_eq rsp0 16 (by omega)]; omega)
      (by rw [hs2_rsp, addr_sub_eq rsp0 16 (by omega)]; exact haway_stk (by omega) (by omega)) hc_caller
  have hs3_rsp : s3.regs.get .rsp = rsp0 - 24#64 := by rw [hs3_rsp', hs2_rsp]; exact rsp_sub_sub rsp0 16 8 24 rfl
  have hf3 : e.fetch s3 = some i04 := by
    exact callerFetch hfix s3 4 i04 hld3 hs3_rip rfl (by decide) (by decide)
  obtain ⟨s4, hs4_eq, hlive4, hs4_rip, hs4_rsp', hrg4, hfl4, hslot4, hpres4, hld4, hrd4, hwr4⟩ :=
    run_push_step e hfix s3 4 2 .r13 hlive3 hs3_rip hld3
      (by rw [hs3_rsp, addr_sub_eq rsp0 24 (by omega)]; omega)
      (by rw [hs3_rsp, addr_sub_eq rsp0 24 (by omega)]; exact haway_stk (by omega) (by omega)) hc_caller
  have hs4_rsp : s4.regs.get .rsp = rsp0 - 32#64 := by rw [hs4_rsp', hs3_rsp]; exact rsp_sub_sub rsp0 24 8 32 rfl
  have hf4 : e.fetch s4 = some i06 := by
    exact callerFetch hfix s4 6 i06 hld4 hs4_rip rfl (by decide) (by decide)
  obtain ⟨s5, hs5_eq, hlive5, hs5_rip, hs5_rsp', hrg5, hfl5, hslot5, hpres5, hld5, hrd5, hwr5⟩ :=
    run_push_step e hfix s4 6 2 .r14 hlive4 hs4_rip hld4
      (by rw [hs4_rsp, addr_sub_eq rsp0 32 (by omega)]; omega)
      (by rw [hs4_rsp, addr_sub_eq rsp0 32 (by omega)]; exact haway_stk (by omega) (by omega)) hc_caller
  have hs5_rsp : s5.regs.get .rsp = rsp0 - 40#64 := by rw [hs5_rsp', hs4_rsp]; exact rsp_sub_sub rsp0 32 8 40 rfl
  have hf5 : e.fetch s5 = some i08 := by
    exact callerFetch hfix s5 8 i08 hld5 hs5_rip rfl (by decide) (by decide)
  obtain ⟨s6, hs6_eq, hlive6, hs6_rip, hs6_rsp', hrg6, hfl6, hslot6, hpres6, hld6, hrd6, hwr6⟩ :=
    run_push_step e hfix s5 8 2 .r15 hlive5 hs5_rip hld5
      (by rw [hs5_rsp, addr_sub_eq rsp0 40 (by omega)]; omega)
      (by rw [hs5_rsp, addr_sub_eq rsp0 40 (by omega)]; exact haway_stk (by omega) (by omega)) hc_caller
  have hs6_rsp : s6.regs.get .rsp = rsp0 - 48#64 := by rw [hs6_rsp', hs5_rsp]; exact rsp_sub_sub rsp0 40 8 48 rfl
  have hs6_outside : ∀ p, ¬Within (rsp0.toNat - 48) 48 p → s6.mem.read p = e.cpu.mem.read p := by
    intro p hp
    have h6 := hpres6 p (by rw [hs5_rsp, addr_sub_eq rsp0 40 (by omega)]; unfold Within at hp ⊢; omega)
    have h5 := hpres5 p (by rw [hs4_rsp, addr_sub_eq rsp0 32 (by omega)]; unfold Within at hp ⊢; omega)
    have h4 := hpres4 p (by rw [hs3_rsp, addr_sub_eq rsp0 24 (by omega)]; unfold Within at hp ⊢; omega)
    have h3 := hpres3 p (by rw [hs2_rsp, addr_sub_eq rsp0 16 (by omega)]; unfold Within at hp ⊢; omega)
    have h2 := hpres2 p (by rw [hs1_rsp', addr_sub_eq rsp0 8 (by omega)]; unfold Within at hp ⊢; omega)
    have h1 := hpres1 p (by rw [← hrsp0_def]; unfold Within at hp ⊢; omega)
    exact h6.trans (h5.trans (h4.trans (h3.trans (h2.trans h1))))
  -- Step 7: sub $0x98, %rsp (0x0a)
  have hf6 : e.fetch s6 = some i0a := by
    exact callerFetch hfix s6 10 i0a hld6 hs6_rip rfl (by decide) (by decide)
  obtain ⟨s7, hs7_eq⟩ : ∃ s7, s7 = X86.step i0a s6 := ⟨_, rfl⟩
  have ⟨hlive7, hrip7, hrsp7, hrg7, hmem7, hfl7, _⟩ := hs7_eq ▸ step_sub_rsp_q 0x98#64 hlive6
  have hs7_rip : s7.rip = (caller e) + 0x11#64 := by rw [hrip7, hs6_rip, BitVec.add_assoc]; rfl
  have hs7_rsp : s7.regs.get .rsp = rspFrame := by
    rw [hrsp7, hs6_rsp]; exact rsp_sub_sub rsp0 48 0x98 200 rfl
  have hs7_df : s7.flags.df = false := by rw [hfl7, hfl6, hfl5, hfl4, hfl3, hfl2, hfl1, hadm.direction]
  have hs7_rdi : s7.regs.get .rdi = addr a.tree := by
    rw [hrg7 .rdi (by decide), hrg6 .rdi (by decide), hrg5 .rdi (by decide),
      hrg4 .rdi (by decide), hrg3 .rdi (by decide), hrg2 .rdi (by decide), hrg1 .rdi (by decide)]
    simpa [argsList, sysvArgRegs] using hadm.argValues 0 (by dsimp [argsList]; omega)
  have hs7_rsi : s7.regs.get .rsi = addr a.leaf := by
    rw [hrg7 .rsi (by decide), hrg6 .rsi (by decide), hrg5 .rsi (by decide),
      hrg4 .rsi (by decide), hrg3 .rsi (by decide), hrg2 .rsi (by decide), hrg1 .rsi (by decide)]
    simpa [argsList, sysvArgRegs] using hadm.argValues 1 (by dsimp [argsList]; omega)
  -- Step 8: mov %rdi, %rbx (0x11)
  have hf7 : e.fetch s7 = some i0e := by
    exact callerFetch hfix s7 17 i0e (hmem7 ▸ hld6) hs7_rip rfl (by decide) (by decide)
  obtain ⟨s8, hs8_eq⟩ : ∃ s8, s8 = X86.step i0e s7 := ⟨_, rfl⟩
  have ⟨hlive8, hrip8, hrbx8, hrg8, hmem8, hfl8, _⟩ := hs8_eq ▸ step_mov_rr_q .rbx .rdi hlive7
  have hs8_rip : s8.rip = (caller e) + 0x14#64 := by rw [hrip8, hs7_rip, BitVec.add_assoc]; rfl
  have hs8_rbx : s8.regs.get .rbx = addr a.tree := by rw [hrbx8, hs7_rdi]
  have hs8_rsi : s8.regs.get .rsi = addr a.leaf := by rw [hrg8 .rsi (by decide), hs7_rsi]
  have hs8_rsp : s8.regs.get .rsp = rspFrame := by rw [hrg8 .rsp (by decide), hs7_rsp]
  -- Step 9: lea 0x40(%rsp), %rax (0x14)
  have hf8 : e.fetch s8 = some i11 := by
    exact callerFetch hfix s8 20 i11 (hmem8 ▸ hmem7 ▸ hld6) hs8_rip rfl (by decide) (by decide)
  obtain ⟨s9, hs9_eq⟩ : ∃ s9, s9 = X86.step i11 s8 := ⟨_, rfl⟩
  have ⟨hlive9, hrip9, hrax9, hrg9, hmem9, hfl9, _⟩ := hs9_eq ▸ step_lea_q .rax { base := some .rsp, disp := 0x40#64 } hlive8 rfl
  have hs9_rip : s9.rip = (caller e) + 0x19#64 := by rw [hrip9, hs8_rip, BitVec.add_assoc]; rfl
  have hs9_rax : s9.regs.get .rax = addr (rspFrame.toNat + 64) := by
    rw [hrax9]; simp [Ea.addr, Ea.offset, hs8_rsp]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hs9_rsi : s9.regs.get .rsi = addr a.leaf := by rw [hrg9 .rsi (by decide), hs8_rsi]
  have hs9_rbx : s9.regs.get .rbx = addr a.tree := by rw [hrg9 .rbx (by decide), hs8_rbx]
  have hs9_rsp : s9.regs.get .rsp = rspFrame := by rw [hrg9 .rsp (by decide), hs8_rsp]
  have hs9_mem : s9.mem = s6.mem := by rw [hmem9, hmem8, hmem7]
  -- Steps 10-13: COPY32 %rax, %rsi (0x19..0x37)
  have hdst_away_L32 : Apart (rspFrame.toNat + 64) 32 (caller e).toNat 231 := by
    by_cases hle : (caller e).toNat + 231 ≤ rspFrame.toNat + 64
    · exact Or.inr hle
    · apply Or.inl; by_contra hlt
      exact (haway_stk (lo := rspFrame.toNat + 64) (n := 32) (by omega) (by omega) (addr (max (rspFrame.toNat + 64) (caller e).toNat)) (by
        unfold Within; simp only [addr, BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; omega)).1
        (hc_caller _ (by unfold Within; simp only [addr, BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; omega))
  obtain ⟨leaf, trCopy, hrunCopy, liveLeaf, pcLeaf, regsLeaf, flagsLeaf, copyLeaf, preserveLeaf,
      loadedLeaf, hlenCopy, hncCopy, hrspCopy, hrdCopy, hwrCopy⟩ :=
    runCopy32 e hfix s9 0x19 .rsi .rax a.leaf (rspFrame.toNat + 64)
      hs9_rsi hs9_rax hent.2.2.2.1 (by unfold Fits; omega) hlive9 hs9_rip
      (hs9_mem ▸ hld6) (by decide) rfl rfl rfl rfl hdst_away_L32
  let lengthInst : Instr :=
    ⟨.mov .q (.mem { base := some .rsp, disp := 0x80#64 }) (.imm 64#64), 12⟩
  have fetchLength : e.fetch leaf = some lengthInst :=
    callerFetch hfix leaf 0x2b lengthInst loadedLeaf pcLeaf rfl (by decide) (by decide)
  have frameLeaf : leaf.regs.get .rsp = rspFrame := by rw [regsLeaf]; exact hs9_rsp
  have addrLength : rspFrame + 128#64 = addr (rspFrame.toNat + 128) := by
    apply BitVec.eq_of_toNat_eq
    rw [addr_add_eq rspFrame 128 (by omega), addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
  obtain ⟨s13, lengthStep⟩ : ∃ s13, s13 = X86.step lengthInst leaf := ⟨_, rfl⟩
  obtain ⟨hlive13, pcLength, hs13_regs, hs13_fl, memLength⟩ :=
    lengthStep ▸ stepLength leaf liveLeaf
  have hs13_rip : s13.rip = (caller e) + 0x37#64 := by
    rw [pcLength, pcLeaf, BitVec.add_assoc]; rfl
  have mem13 : s13.mem = leaf.mem.writeSize .q (addr (rspFrame.toNat + 128)) 64#64 := by
    rw [memLength, frameLeaf, addrLength]
  have preserveLength (p : Val) (hp : ¬Within (rspFrame.toNat + 128) 8 p) :
      s13.mem.read p = leaf.mem.read p := by
    rw [mem13]; exact writeMem_q_unchanged _ _ _ (by unfold Fits; omega) p hp
  have hs13_pres (p : Val) (leafApart : ¬Within (rspFrame.toNat + 64) 32 p)
      (lenApart : ¬Within (rspFrame.toNat + 128) 8 p) :
      s13.mem.read p = s9.mem.read p :=
    (preserveLength p lenApart).trans (preserveLeaf p leafApart)
  have hs13_copy (i : Nat) (hi : i < 32) :
      s13.mem.read (addr (rspFrame.toNat + 64 + i)) = s9.mem.read (addr (a.leaf + i)) := by
    rw [preserveLength _ (by unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)]
    exact copyLeaf i hi
  have hloadCaller13 : bytesLoaded (linkedBytes (shortDisp e)) (caller e) s13.mem := by
    apply bytesLoaded_preserved (fun p hp => ?_) loadedLeaf
    rw [linkedBytes_size] at hp
    exact preserveLength p (fun hlen => (haway_stk (by omega) (by omega) p hlen).1 (hc_caller p hp))
  have hlens : u64At s13.mem.read (rspFrame.toNat + 128) = 64 := by
    rw [mem13]
    dsimp only [u64At, Mem.writeSize, Size.bytes]
    rw [readLE_write8 leaf.mem _ _ (by unfold Fits; omega)]
    rfl
  have hs13_rbx : s13.regs.get .rbx = addr a.tree := by rw [hs13_regs, regsLeaf]; exact hs9_rbx
  have hs13_rsp : s13.regs.get .rsp = rspFrame := by rw [hs13_regs, regsLeaf]; exact hs9_rsp
  -- Step 14: mov (%rbx), %rbp (0x37)
  have hf13 : e.fetch s13 = some i28 := by
    exact callerFetch hfix s13 0x37 i28 hloadCaller13 hs13_rip rfl (by decide) (by decide)
  obtain ⟨s14, hs14_eq⟩ : ∃ s14, s14 = X86.step i28 s13 := ⟨_, rfl⟩
  have ⟨hlive14, hrip14, hrbp14, hrg14, hmem14, hfl14, _⟩ :=
    hs14_eq ▸ step_mov_rm_q .rbp { base := some .rbx } hlive13 rfl
  have hs14_rip : s14.rip = (caller e) + 0x3a#64 := by rw [hrip14, hs13_rip, BitVec.add_assoc]; rfl
  have htree_ea : Ea.addr { base := some .rbx } s13 (s13.rip + 3#64) = addr a.tree := by
    simp [Ea.addr, Ea.offset, hs13_rbx]
  have hs13_outside : ∀ p, ¬Within (rsp0.toNat - 856) 864 p → s13.mem.read p = e.cpu.mem.read p := by
    intro p hns
    rw [hs13_pres p (by unfold Within at hns ⊢; omega) (by unfold Within at hns ⊢; omega), hs9_mem]
    exact hs6_outside p (by unfold Within at hns ⊢; omega)
  have htree_fit_tb : a.tree + 1288 ≤ 2 ^ 64 := hent.2.1
  have htree_fit8 : Fits a.tree 8 := by unfold Fits; omega
  have hrbp14_eq : s14.regs.get .rbp = BitVec.ofNat 64 (u64At m a.tree) := by
    rw [hrbp14, htree_ea]
    have hmem_eq : s13.mem.readSize .q (addr a.tree) = e.cpu.mem.readSize .q (addr a.tree) := by
      apply readSize_q_congr (by unfold Fits addr; simp only [BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; omega)
      intro j hj
      have hwt : Within a.tree TREE_BYTES (addr a.tree + BitVec.ofNat 64 j) := by
        rw [addr_add_nat a.tree j (by omega)]
        unfold Within TREE_BYTES addr; simp only [BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      have hns : ¬Within (rsp0.toNat - 856) 864 (addr a.tree + BitVec.ofNat 64 j) := fun hs =>
        (hadm.stackApart _ (hstkSub _ (by unfold Within at hs; omega))).2.2 hwt
      exact hs13_outside _ hns
    rw [hmem_eq]
    exact readSize_q_eq_ofNat_u64At e.cpu.mem m a.tree hadm.memory htree_fit8
  -- Step 15: inc %rbp (0x3a)
  have hf14 : e.fetch s14 = some i2b := by
    exact callerFetch hfix s14 0x3a i2b (hmem14 ▸ hloadCaller13) hs14_rip rfl (by decide) (by decide)
  obtain ⟨s15, hs15_eq⟩ : ∃ s15, s15 = X86.step i2b s14 := ⟨_, rfl⟩
  have ⟨hlive15, hrip15, hrbp15, hrg15, hmem15, hfl15, _⟩ := hs15_eq ▸ step_inc_q .rbp hlive14
  have hs15_rip : s15.rip = (caller e) + 0x3d#64 := by rw [hrip15, hs14_rip, BitVec.add_assoc]; rfl
  have hs15_rbp : s15.regs.get .rbp = BitVec.ofNat 64 (expectedSize m a.tree) := by
    rw [hrbp15, hrbp14_eq]
    apply BitVec.eq_of_toNat_eq
    simp only [expectedSize, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u64At_lt m a.tree)]
    simp
  have hs15_rbx : s15.regs.get .rbx = addr a.tree := by
    rw [hrg15 .rbx (by decide), hrg14 .rbx (by decide), hs13_rbx]
  have hs15_rsp : s15.regs.get .rsp = rspFrame := by
    rw [hrg15 .rsp (by decide), hrg14 .rsp (by decide), hs13_rsp]
  -- Step 16: mov %rbp, (%rbx) (0x3d)
  have hf15 : e.fetch s15 = some i2e := by
    exact callerFetch hfix s15 0x3d i2e (hmem15 ▸ hmem14 ▸ hloadCaller13) hs15_rip rfl (by decide) (by decide)
  obtain ⟨s16, hs16_eq⟩ : ∃ s16, s16 = X86.step i2e s15 := ⟨_, rfl⟩
  have ⟨hlive16, hrip16, hrg16, hmem16, hfl16, _⟩ :=
    hs16_eq ▸ step_mov_mr_q { base := some .rbx } .rbp hlive15 rfl
  have hs16_rip : s16.rip = (caller e) + 0x40#64 := by rw [hrip16, hs15_rip, BitVec.add_assoc]; rfl
  have htree_ea15 : Ea.addr { base := some .rbx } s15 (s15.rip + 3#64) = addr a.tree := by
    simp [Ea.addr, Ea.offset, hs15_rbx]
  have hs16_mem_eq : s16.mem = s13.mem.writeSize .q (addr a.tree) (BitVec.ofNat 64 (expectedSize m a.tree)) := by
    rw [hmem16, htree_ea15, hs15_rbp, hmem15, hmem14]
  have hs16_outside_tree : ∀ p, ¬Within a.tree 8 p → s16.mem.read p = s13.mem.read p := by
    intro p hp; rw [hs16_mem_eq]; exact writeMem_q_unchanged _ _ _ htree_fit8 p hp
  have hs16_loadCaller : bytesLoaded (linkedBytes (shortDisp e)) (caller e) s16.mem := by
    apply bytesLoaded_preserved (fun p hp => ?_) hloadCaller13
    rw [linkedBytes_size] at hp
    exact hs16_outside_tree p (fun hw => hadm.dataApart p (show spec.writable m a p by change Within a.tree TREE_BYTES p; unfold Within at hw ⊢; unfold TREE_BYTES; omega) (hc_caller p hp))
  -- Step 17: xor %r12d, %r12d (0x40)
  have hf16 : e.fetch s16 = some i31 := by
    exact callerFetch hfix s16 0x40 i31 hs16_loadCaller hs16_rip rfl (by decide) (by decide)
  obtain ⟨s17, hs17_eq⟩ : ∃ s17, s17 = X86.step i31 s16 := ⟨_, rfl⟩
  have ⟨hlive17, hrip17, hr12_17, hrg17, hmem17, hfl17, _⟩ := hs17_eq ▸ step_xor_zero_d .r12 hlive16
  have hs17_rip : s17.rip = (caller e) + 0x43#64 := by rw [hrip17, hs16_rip, BitVec.add_assoc]; rfl
  have hs17_df : s17.flags.df = false := by rw [hfl17, hfl16, hfl15, hfl14, hs13_fl, flagsLeaf, hfl9, hfl8, hs7_df]
  have hs17_outside_all : ∀ p, ¬Within a.tree 8 p → ¬Within (rspFrame.toNat + 64) 32 p →
      ¬Within (rspFrame.toNat + 152) 48 p →
      ¬Within (rspFrame.toNat + 128) 8 p → s17.mem.read p = e.cpu.mem.read p := by
    intro p hnt hnL hnS hnLen
    rw [hmem17, hs16_outside_tree p hnt, hs13_pres p hnL hnLen, hs9_mem, hs6_outside p (by unfold Within at hnS ⊢; omega)]
  have hs17_disj_code : ∀ {b0 : Val} {sz : Nat},
      (∀ p, Within b0.toNat sz p → Lantern.Proofs.X86_64.Contract.code e p) →
      ∀ p, Within b0.toNat sz p → s17.mem.read p = e.cpu.mem.read p := by
    intro b0 sz hc p hp
    have hns : ¬Within (rsp0.toNat - 856) 864 p := fun hs =>
      (hadm.stackApart p (hstkSub p (by unfold Within at hs; omega))).1 (hc p hp)
    have hnt : ¬Within a.tree 8 p := fun hw =>
      hadm.dataApart p (show spec.writable m a p by
        change Within a.tree TREE_BYTES p; unfold Within at hw ⊢; unfold TREE_BYTES; omega) (hc p hp)
    exact hs17_outside_all p hnt (by unfold Within at hns ⊢; omega)
      (by unfold Within at hns ⊢; omega) (by unfold Within at hns ⊢; omega)
  have hs17_slot_eq : ∀ (offK : Nat), 152 ≤ offK → offK + 8 ≤ 208 → offK < 200 →
      s17.mem.readSize .q (rspFrame + BitVec.ofNat 64 offK) =
        s6.mem.readSize .q (rspFrame + BitVec.ofNat 64 offK) := by
    intro offK h1 h2 _
    apply readSize_q_congr (by unfold Fits; rw [addr_add_eq _ offK (by omega), hrspF_nat]; omega)
    intro j hj
    have hnat : ((rspFrame + BitVec.ofNat 64 offK) + BitVec.ofNat 64 j).toNat =
        rspFrame.toNat + offK + j := by
      rw [addr_add_eq _ j (by rw [addr_add_eq _ offK (by omega), hrspF_nat]; omega),
        addr_add_eq _ offK (by omega)]
    have hstk := hstkSub _ (by rw [hnat]; omega)
    have hnt : ¬Within a.tree 8 ((rspFrame + BitVec.ofNat 64 offK) + BitVec.ofNat 64 j) := fun hw =>
      (hadm.stackApart _ hstk).2.2 (show spec.writable m a _ by
        change Within a.tree TREE_BYTES _; unfold Within at hw ⊢; unfold TREE_BYTES; omega)
    have hnL : ¬Within (rspFrame.toNat + 64) 32 ((rspFrame + BitVec.ofNat 64 offK) + BitVec.ofNat 64 j) := by
      unfold Within; rw [hnat]; omega
    rw [hmem17, hs16_outside_tree _ hnt, hs13_pres _ hnL (by unfold Within; rw [hnat]; omega), hs9_mem]
  have hs6_slot_eq : ∀ (k : Nat) {sMid : Cpu}, 8 ≤ k → k ≤ 48 →
      (∀ p, ¬Within (rsp0.toNat - 48) (48 - k) p → s6.mem.read p = sMid.mem.read p) →
      s6.mem.readSize .q (rsp0 - BitVec.ofNat 64 k) = sMid.mem.readSize .q (rsp0 - BitVec.ofNat 64 k) := by
    intro k sMid hk1 hk2 hpres
    apply readSize_q_congr (by rw [addr_sub_eq rsp0 k (by omega)]; unfold Fits; omega)
    intro j hj
    apply hpres
    have hnat : ((rsp0 - BitVec.ofNat 64 k) + BitVec.ofNat 64 j).toNat = rsp0.toNat - k + j := by
      rw [addr_add_eq _ j (by rw [addr_sub_eq rsp0 k (by omega)]; omega), addr_sub_eq rsp0 k (by omega)]
    unfold Within; rw [hnat]; omega
  let trPre : List (Val × Instr) :=
    [(e.cpu.rip, i00), (s1.rip, i01), (s2.rip, i02), (s3.rip, i04), (s4.rip, i06), (s5.rip, i08),
     (s6.rip, i0a), (s7.rip, i0e), (s8.rip, i11)]
  let trPost : List (Val × Instr) :=
    [(leaf.rip, lengthInst), (s13.rip, i28), (s14.rip, i2b), (s15.rip, i2e), (s16.rip, i31)]
  let tr := trPre ++ trCopy ++ trPost
  have hrunPre : Run e.fetch e.cpu trPre s9 :=
    .step hadm.live hf0 (hs1_eq ▸ .step hlive1 hf1 (hs2_eq ▸ .step hlive2 hf2
      (hs3_eq ▸ .step hlive3 hf3 (hs4_eq ▸ .step hlive4 hf4
        (hs5_eq ▸ .step hlive5 hf5 (hs6_eq ▸ .step hlive6 hf6
          (hs7_eq ▸ .step hlive7 hf7 (hs8_eq ▸ .step hlive8 hf8 (hs9_eq ▸ .nil s9)))))))))
  have hrunPost : Run e.fetch leaf trPost s17 :=
    .step liveLeaf fetchLength (lengthStep ▸ .step hlive13 hf13 (hs14_eq ▸ .step hlive14 hf14
      (hs15_eq ▸ .step hlive15 hf15 (hs16_eq ▸ .step hlive16 hf16 (hs17_eq ▸ .nil s17)))))
  have hrun := Run.append hrunPre (Run.append hrunCopy hrunPost)
  rw [← List.append_assoc] at hrun
  have hobs_pre : observe e.cpu (trPre.map Prod.snd) =
      [(e.cpu, i00), (s1, i01), (s2, i02), (s3, i04), (s4, i06), (s5, i08), (s6, i0a), (s7, i0e), (s8, i11)] := by
    simp only [trPre, List.map_cons, List.map_nil, observe, ← hs1_eq, ← hs2_eq, ← hs3_eq,
      ← hs4_eq, ← hs5_eq, ← hs6_eq, ← hs7_eq, ← hs8_eq]
  have hobs_post : observe leaf (trPost.map Prod.snd) =
      [(leaf, lengthInst), (s13, i28), (s14, i2b), (s15, i2e), (s16, i31)] := by
    simp only [trPost, List.map_cons, List.map_nil, observe, ← lengthStep, ← hs14_eq, ← hs15_eq, ← hs16_eq]
  have hobs_full : observe e.cpu (tr.map Prod.snd) =
      observe e.cpu (trPre.map Prod.snd) ++ observe s9 (trCopy.map Prod.snd) ++ observe leaf (trPost.map Prod.snd) := by
    dsimp only [tr]
    rw [List.append_assoc, List.map_append, List.map_append, observe_append, run_foldl_eq hrunPre,
      observe_append, run_foldl_eq hrunCopy, ← List.append_assoc]
  have hpre_rd0 : fnDataBytes e false (observe e.cpu (trPre.map Prod.snd)) = [] := by
    rw [hobs_pre]
    rw [show [(e.cpu, i00), (s1, i01), (s2, i02), (s3, i04), (s4, i06), (s5, i08), (s6, i0a), (s7, i0e), (s8, i11)] =
      [(e.cpu, i00)] ++ [(s1, i01)] ++ [(s2, i02)] ++ [(s3, i04)] ++ [(s4, i06)] ++ [(s5, i08)] ++
      [(s6, i0a), (s7, i0e), (s8, i11)] from rfl]
    simp only [fnDataBytes_append, hrd1, hrd2, hrd3, hrd4, hrd5, hrd6, List.nil_append]
    simp [fnDataBytes, fnAccessList, fnAccessOf, fnDataAccesses, dataAccesses, i0a, i0e, i11, operandAccess]
  have hpre_wr0 : fnDataBytes e true (observe e.cpu (trPre.map Prod.snd)) = [] := by
    rw [hobs_pre]
    rw [show [(e.cpu, i00), (s1, i01), (s2, i02), (s3, i04), (s4, i06), (s5, i08), (s6, i0a), (s7, i0e), (s8, i11)] =
      [(e.cpu, i00)] ++ [(s1, i01)] ++ [(s2, i02)] ++ [(s3, i04)] ++ [(s4, i06)] ++ [(s5, i08)] ++
      [(s6, i0a), (s7, i0e), (s8, i11)] from rfl]
    simp only [fnDataBytes_append, hwr1, hwr2, hwr3, hwr4, hwr5, hwr6,
      List.nil_append]
    simp [fnDataBytes, fnAccessList, fnAccessOf, fnDataAccesses, dataAccesses, i0a, i0e, i11, operandAccess]
  have hcopy_wr0 : fnDataBytes e true (observe s9 (trCopy.map Prod.snd)) = [] := by
    rw [hwrCopy, List.filter_eq_nil_iff]
    intro p hp
    simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with ⟨da, rfl | rfl, hpa⟩
    · have hw := dataAccess_addresses_within (by unfold Fits; simp only [addr, BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; omega) hpa
      have hstk := hstkSub p (by unfold Within at hw; simp only [addr, BitVec.toNat_ofNat] at hw; rw [Nat.mod_eq_of_lt (by omega)] at hw; omega)
      simp [hstk]
    · have hw := dataAccess_addresses_within (by unfold Fits; simp only [addr, BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; omega) hpa
      have hstk := hstkSub p (by unfold Within at hw; simp only [addr, BitVec.toNat_ofNat] at hw; rw [Nat.mod_eq_of_lt (by omega)] at hw; omega)
      simp [hstk]
  have lengthFiltered (write : Bool) : fnDataBytes e write [(leaf, lengthInst)] = [] := by
    apply fnDataBytes_eq_nil_of_filtered
    intro x hx access ha _ p hp
    rw [List.mem_singleton] at hx
    subst x
    simp only [fnAccessOf, fnDataAccesses, lengthInst, dataAccesses, operandAccess,
      Ea.addr, Ea.offset, frameLeaf, Bool.false_eq_true, ↓reduceIte,
      Option.getD_some, List.nil_append, List.mem_singleton, Size.bytes] at ha
    subst access
    have accessed : p ∈ (DataAccess.mk true (addr (rspFrame.toNat + 128)) 8).addresses := by
      rw [← addrLength]
      have simplify : rspFrame + (0 : Val) + 128#64 = rspFrame + 128#64 := by bv_omega
      rwa [simplify] at hp
    have fitAddr : Fits (addr (rspFrame.toNat + 128)).toNat 8 := by
      unfold Fits addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    have withinAddr := dataAccess_addresses_within fitAddr accessed
    have inLength : Within (rspFrame.toNat + 128) 8 p := by
      unfold addr at withinAddr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at withinAddr
      exact withinAddr
    exact Or.inl (haway_stk (by omega) (by omega) p inLength).2
  have hpost_rd : fnDataBytes e false (observe leaf (trPost.map Prod.snd)) =
      (DataAccess.mk false (addr a.tree) 8).addresses.filter
        (fun p => !(decide (Lantern.Proofs.X86_64.Contract.stack e p)) &&
          !(decide (Lantern.Proofs.X86_64.Contract.code e p))) := by
    rw [hobs_post]
    change fnDataBytes e _ ([(leaf, lengthInst)] ++ _) = _
    rw [fnDataBytes_append, lengthFiltered, List.nil_append]
    simp only [fnDataBytes, fnAccessList, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      fnAccessOf, fnDataAccesses, dataAccesses, i28, i2b, i2e, i31, operandAccess, Ea.addr, Ea.offset,
      hs13_rbx, hs15_rbx]
    simp
  have hpost_wr : fnDataBytes e true (observe leaf (trPost.map Prod.snd)) =
      (DataAccess.mk true (addr a.tree) 8).addresses.filter
        (fun p => !(decide (Lantern.Proofs.X86_64.Contract.stack e p)) &&
          !(decide (Lantern.Proofs.X86_64.Contract.code e p))) := by
    rw [hobs_post]
    change fnDataBytes e _ ([(leaf, lengthInst)] ++ _) = _
    rw [fnDataBytes_append, lengthFiltered, List.nil_append]
    simp only [fnDataBytes, fnAccessList, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      fnAccessOf, fnDataAccesses, dataAccesses, i28, i2b, i2e, i31, operandAccess, Ea.addr, Ea.offset,
      hs13_rbx, hs15_rbx]
    simp
  refine ⟨s17, tr, hrun, hlive17, hs17_rip,
    by rw [hrg17 .rsp (by decide), hrg16, hs15_rsp],
    by rw [hrg17 .rbx (by decide), hrg16, hs15_rbx],
    by rw [hrg17 .rbp (by decide), hrg16, hs15_rbp],
    hr12_17, hs17_df, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    by rw [hmem17]; exact hs16_loadCaller,
    bytesLoaded_preserved (fun p hp => hs17_disj_code hc_sha p (by
      have size : (lantern_sha256_short.linkedBytes (cryptoDisp e)).size = 69 := Array.size_ofFn
      rwa [size] at hp)) hloadSha0,
    shaLoaded_preserved (hs17_disj_code hc_crypto) (by rw [cryptoNat]; omega) hloadCrypto0,
    ?_, ?_, ?_, ?_, hs17_outside_all, by simp [tr, trPre, trPost, hlenCopy], ?_, ?_, ?_, ?_⟩
  · rw [show rspFrame + 200#64 = rsp0 from rsp_sub_add_eq rsp0 200]
    apply readSize_q_congr (by unfold Fits; omega)
    intro j hj
    have hnat : (rsp0 + BitVec.ofNat 64 j).toNat = rsp0.toNat + j := addr_add_eq rsp0 j (by omega)
    have hstk := hstkSub (rsp0 + BitVec.ofNat 64 j) (by rw [hnat]; omega)
    exact hs17_outside_all _ (fun hw => (hadm.stackApart _ hstk).2.2 (show spec.writable m a _ by
      change Within a.tree TREE_BYTES _; unfold Within at hw ⊢; unfold TREE_BYTES; omega))
      (by unfold Within; rw [hnat, hrspF_nat]; omega) (by unfold Within; rw [hnat, hrspF_nat]; omega)
      (by unfold Within; rw [hnat, hrspF_nat]; omega)
  · rw [hs17_slot_eq 192 (by omega) (by omega) (by omega)]
    rw [show rspFrame + 192#64 = rsp0 - 8#64 from rsp_sub_add rsp0 200 192 8 rfl]
    rw [hs6_slot_eq 8 (by omega) (by omega) (fun p hp => by
      have h6 := hpres6 p (by rw [hs5_rsp, addr_sub_eq rsp0 40 (by omega)]; unfold Within at hp ⊢; omega)
      have h5 := hpres5 p (by rw [hs4_rsp, addr_sub_eq rsp0 32 (by omega)]; unfold Within at hp ⊢; omega)
      have h4 := hpres4 p (by rw [hs3_rsp, addr_sub_eq rsp0 24 (by omega)]; unfold Within at hp ⊢; omega)
      have h3 := hpres3 p (by rw [hs2_rsp, addr_sub_eq rsp0 16 (by omega)]; unfold Within at hp ⊢; omega)
      have h2 := hpres2 p (by rw [hs1_rsp', addr_sub_eq rsp0 8 (by omega)]; unfold Within at hp ⊢; omega)
      exact h6.trans (h5.trans (h4.trans (h3.trans h2))))]
    rw [hrsp0_def]; exact hslot1
  · rw [hs17_slot_eq 184 (by omega) (by omega) (by omega)]
    rw [show rspFrame + 184#64 = rsp0 - 16#64 from rsp_sub_add rsp0 200 184 16 rfl]
    rw [hs6_slot_eq 16 (by omega) (by omega) (fun p hp => by
      have h6 := hpres6 p (by rw [hs5_rsp, addr_sub_eq rsp0 40 (by omega)]; unfold Within at hp ⊢; omega)
      have h5 := hpres5 p (by rw [hs4_rsp, addr_sub_eq rsp0 32 (by omega)]; unfold Within at hp ⊢; omega)
      have h4 := hpres4 p (by rw [hs3_rsp, addr_sub_eq rsp0 24 (by omega)]; unfold Within at hp ⊢; omega)
      have h3 := hpres3 p (by rw [hs2_rsp, addr_sub_eq rsp0 16 (by omega)]; unfold Within at hp ⊢; omega)
      exact h6.trans (h5.trans (h4.trans h3)))]
    rw [show rsp0 - 16#64 = s1.regs.get .rsp - 8#64 from by rw [hs1_rsp']; exact (rsp_sub_sub rsp0 8 8 16 rfl).symm]
    rw [hslot2, hrg1 .rbp (by decide)]
  · rw [hs17_slot_eq 176 (by omega) (by omega) (by omega)]
    rw [show rspFrame + 176#64 = rsp0 - 24#64 from rsp_sub_add rsp0 200 176 24 rfl]
    rw [hs6_slot_eq 24 (by omega) (by omega) (fun p hp => by
      have h6 := hpres6 p (by rw [hs5_rsp, addr_sub_eq rsp0 40 (by omega)]; unfold Within at hp ⊢; omega)
      have h5 := hpres5 p (by rw [hs4_rsp, addr_sub_eq rsp0 32 (by omega)]; unfold Within at hp ⊢; omega)
      have h4 := hpres4 p (by rw [hs3_rsp, addr_sub_eq rsp0 24 (by omega)]; unfold Within at hp ⊢; omega)
      exact h6.trans (h5.trans h4))]
    rw [show rsp0 - 24#64 = s2.regs.get .rsp - 8#64 from by rw [hs2_rsp]; exact (rsp_sub_sub rsp0 16 8 24 rfl).symm]
    rw [hslot3, hrg2 .r12 (by decide), hrg1 .r12 (by decide)]
  · rw [hs17_slot_eq 168 (by omega) (by omega) (by omega)]
    rw [show rspFrame + 168#64 = rsp0 - 32#64 from rsp_sub_add rsp0 200 168 32 rfl]
    rw [hs6_slot_eq 32 (by omega) (by omega) (fun p hp => by
      have h6 := hpres6 p (by rw [hs5_rsp, addr_sub_eq rsp0 40 (by omega)]; unfold Within at hp ⊢; omega)
      have h5 := hpres5 p (by rw [hs4_rsp, addr_sub_eq rsp0 32 (by omega)]; unfold Within at hp ⊢; omega)
      exact h6.trans h5)]
    rw [show rsp0 - 32#64 = s3.regs.get .rsp - 8#64 from by rw [hs3_rsp]; exact (rsp_sub_sub rsp0 24 8 32 rfl).symm]
    rw [hslot4, hrg3 .r13 (by decide), hrg2 .r13 (by decide), hrg1 .r13 (by decide)]
  · rw [hs17_slot_eq 160 (by omega) (by omega) (by omega)]
    rw [show rspFrame + 160#64 = rsp0 - 40#64 from rsp_sub_add rsp0 200 160 40 rfl]
    rw [hs6_slot_eq 40 (by omega) (by omega) (fun p hp =>
      hpres6 p (by rw [hs5_rsp, addr_sub_eq rsp0 40 (by omega)]; unfold Within at hp ⊢; omega))]
    rw [show rsp0 - 40#64 = s4.regs.get .rsp - 8#64 from by rw [hs4_rsp]; exact (rsp_sub_sub rsp0 32 8 40 rfl).symm]
    rw [hslot5, hrg4 .r14 (by decide), hrg3 .r14 (by decide), hrg2 .r14 (by decide), hrg1 .r14 (by decide)]
  · rw [hs17_slot_eq 152 (by omega) (by omega) (by omega)]
    rw [show rspFrame + 152#64 = rsp0 - 48#64 from rsp_sub_add rsp0 200 152 48 rfl]
    rw [show rsp0 - 48#64 = s5.regs.get .rsp - 8#64 from by rw [hs5_rsp]; exact (rsp_sub_sub rsp0 40 8 48 rfl).symm]
    rw [hslot6, hrg5 .r15 (by decide), hrg4 .r15 (by decide), hrg3 .r15 (by decide),
      hrg2 .r15 (by decide), hrg1 .r15 (by decide)]
  · refine ⟨Nat.mod_lt _ (by decide), ?_⟩
    rw [hmem17, hs16_mem_eq]
    dsimp only [u64At, Mem.writeSize, Size.bytes]
    rw [readLE_write8 s13.mem a.tree _ htree_fit8, BitVec.toNat_ofNat]
    unfold expectedSize
    exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
  · have same : s17.mem.readSize .q (addr (rspFrame.toNat + 128)) =
        s13.mem.readSize .q (addr (rspFrame.toNat + 128)) := by
      apply readSize_q_congr (by unfold Fits addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
      intro j hj
      rw [hmem17]
      apply hs16_outside_tree
      rw [addr_add_nat _ _ (by omega)]
      have inLength : Within (rspFrame.toNat + 128) 8 (addr (rspFrame.toNat + 128 + j)) := by
        unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
      have stk := (haway_stk (by omega) (by omega) _ inLength).2
      intro ht
      apply (hadm.stackApart _ stk).2.2
      change Within a.tree TREE_BYTES _
      unfold Within at ht ⊢
      unfold TREE_BYTES
      omega
    have fit : Fits (rspFrame.toNat + 128) 8 := by unfold Fits; omega
    have newVal := readSize_q_eq_ofNat_u64At s17.mem s17.mem.read _ (fun _ => rfl) fit
    have oldVal := readSize_q_eq_ofNat_u64At s13.mem s13.mem.read _ (fun _ => rfl) fit
    rw [newVal, oldVal, hlens] at same
    have width := u64At_lt s17.mem.read (rspFrame.toNat + 128)
    have eqNat := congrArg BitVec.toNat same
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt width] at eqNat
    exact eqNat
  · apply holdsRoot_congr (m₁ := s13.mem.read)
    · intro i hi
      rw [hmem17, hs16_outside_tree _ (fun hw => ?_)]
      have hstk := hstkSub (addr (rspFrame.toNat + 64 + i)) (by
        unfold addr; simp only [BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; omega)
      exact (hadm.stackApart _ hstk).2.2 (show spec.writable m a _ by
        change Within a.tree TREE_BYTES _; unfold Within at hw ⊢; unfold TREE_BYTES; omega)
    · intro k
      have hk : k.val < 32 := by have := k.isLt; simpa [ByteArray.size] using this
      have hleaf_fit : a.leaf + 32 ≤ 2 ^ 64 := hent.2.2.2.1
      have haddr_leaf : (addr (a.leaf + k.val)).toNat = a.leaf + k.val := by
        simp only [addr, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      have hns : ¬Within (rsp0.toNat - 856) 864 (addr (a.leaf + k.val)) := fun hs =>
        (hadm.stackApart (addr (a.leaf + k.val)) (hstkSub (addr (a.leaf + k.val)) (by unfold Within at hs; omega))).2.1 (by
          change Within a.tree TREE_BYTES _ ∨ Within a.leaf 32 _
          apply Or.inr; unfold Within; rw [haddr_leaf]; omega)
      have hsrc : s9.mem.read (addr (a.leaf + k.val)) = m (addr (a.leaf + k.val)) := by
        rw [hs9_mem, hs6_outside _ (by unfold Within at hns ⊢; omega), hadm.memory]
      have hbyte : byteAt s13.mem.read (rspFrame.toNat + 64 + k.val) = byteAt m (a.leaf + k.val) :=
        congrArg UInt8.ofBitVec ((hs13_copy k.val hk).trans hsrc)
      exact hbyte.trans (rootAt_holdsRoot m a.leaf k)
  · intro i
    rw [readBranch_get]
    apply holdsRoot_congr (m₁ := m) _ (rootAt_holdsRoot m _)
    intro j hj
    have hp_nat : (addr (a.tree + 8 + 32 * i.val + j)).toNat = a.tree + 8 + 32 * i.val + j := by
      have hi40 : i.val < 40 := i.isLt
      simp only [addr, BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]
    have hw_tree : Within a.tree TREE_BYTES (addr (a.tree + 8 + 32 * i.val + j)) := by
      unfold Within TREE_BYTES; have hi40 : i.val < 40 := i.isLt; rw [hp_nat]; omega
    have hns : ¬Within (rsp0.toNat - 856) 864 (addr (a.tree + 8 + 32 * i.val + j)) := fun hs =>
      (hadm.stackApart _ (hstkSub _ (by unfold Within at hs; omega))).2.2 hw_tree
    have hnt : ¬Within a.tree 8 (addr (a.tree + 8 + 32 * i.val + j)) := by
      unfold Within; rw [hp_nat]; omega
    have hnL : ¬Within (rspFrame.toNat + 64) 32 (addr (a.tree + 8 + 32 * i.val + j)) := by
      unfold Within at hns ⊢; omega
    have hnS : ¬Within (rspFrame.toNat + 152) 48 (addr (a.tree + 8 + 32 * i.val + j)) := by
      unfold Within at hns ⊢; omega
    rw [hs17_outside_all _ hnt hnL hnS (by unfold Within at hns ⊢; omega), hadm.memory]
  · intro p hp
    dsimp only [tr] at hp
    simp only [List.mem_append] at hp
    rcases hp with (hp | hp) | hp
    · simp only [trPre, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
    · exact hncCopy p hp
    · simp only [trPost, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  · intro x hx
    rw [hobs_full] at hx
    simp only [List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · rw [hobs_pre] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [← hrsp0_def, hrspF_nat]; omega
      · rw [hs1_rsp', addr_sub_eq rsp0 8 (by omega), hrspF_nat]; omega
      · rw [hs2_rsp, addr_sub_eq rsp0 16 (by omega), hrspF_nat]; omega
      · rw [hs3_rsp, addr_sub_eq rsp0 24 (by omega), hrspF_nat]; omega
      · rw [hs4_rsp, addr_sub_eq rsp0 32 (by omega), hrspF_nat]; omega
      · rw [hs5_rsp, addr_sub_eq rsp0 40 (by omega), hrspF_nat]; omega
      · rw [hs6_rsp, addr_sub_eq rsp0 48 (by omega), hrspF_nat]; omega
      · rw [hs7_rsp, hrspF_nat]; omega
      · rw [hs8_rsp, hrspF_nat]; omega
    · rw [hrspCopy x hx, hs9_rsp, hrspF_nat]; omega
    · rw [hobs_post] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · rw [frameLeaf, hrspF_nat]; omega
      · rw [hs13_rsp, hrspF_nat]; omega
      · rw [hrg14 .rsp (by decide), hs13_rsp, hrspF_nat]; omega
      · rw [hs15_rsp, hrspF_nat]; omega
      · rw [hrg16, hs15_rsp, hrspF_nat]; omega
  · rw [hobs_full, fnDataBytes_append, fnDataBytes_append, hpre_rd0, List.nil_append, hrdCopy, hpost_rd, ← List.filter_append]
  · rw [hobs_full, fnDataBytes_append, fnDataBytes_append, hpre_wr0, hcopy_wr0, List.nil_append, List.nil_append, hpost_wr]



end Lantern.Proofs.X86_64.lantern_merkle_add
