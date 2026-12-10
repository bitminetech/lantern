import LanternProofs.ARM64.lantern_base64url.Steps

/-!
Symbolic execution, loop invariant, and tail execution for `lantern_base64url` on ARM64 (`AArch64`).
-/
namespace Lantern.Proofs.ARM64.lantern_base64url

open Arm64
open Lantern.Models.ARM64
open Lantern.Proofs.ARM64.Contract
open Lantern.Reference
open Lantern.Reference.Base64Url

def stepCount (n : Nat) : Nat :=
  2 + 22 * (n / 3) + (if n % 3 = 0 then 4 else if n % 3 = 1 then 16 else 21)

/-! ## Compact state-projection lemmas (prevent `State` unfolding in proofs) -/

private theorem adv_pc (s : Arm64.State) : s.advancePC.pc = s.pc + 4#64 := rfl
private theorem setPC_pc (s : Arm64.State) (p : BitVec 64) : (s.setPC p).pc = p := rfl
private theorem wr64_pc (s : Arm64.State) (r : Reg) (v : BitVec 64) : (s.writeReg64 r v).pc = s.pc := rfl
private theorem setPS_pc (s : Arm64.State) (ps : PState) : (s.setPState ps).pc = s.pc := rfl
private theorem setMem_pc (s : Arm64.State) (m : Arm64.Memory) : (s.setMem m).pc = s.pc := rfl

private theorem adv_sp (s : Arm64.State) : s.advancePC.sp = s.sp := rfl
private theorem setPC_sp (s : Arm64.State) (p : BitVec 64) : (s.setPC p).sp = s.sp := rfl
private theorem wr64_gpr_sp (s : Arm64.State) (idx : BitVec 5) (v : BitVec 64) :
    (s.writeReg64 (.gpr idx) v).sp = s.sp := rfl
private theorem setPS_sp (s : Arm64.State) (ps : PState) : (s.setPState ps).sp = s.sp := rfl
private theorem setMem_sp (s : Arm64.State) (m : Arm64.Memory) : (s.setMem m).sp = s.sp := rfl

private theorem adv_mem (s : Arm64.State) : s.advancePC.mem = s.mem := rfl
private theorem setPC_mem (s : Arm64.State) (p : BitVec 64) : (s.setPC p).mem = s.mem := rfl
private theorem wr64_mem (s : Arm64.State) (r : Reg) (v : BitVec 64) : (s.writeReg64 r v).mem = s.mem := rfl
private theorem setPS_mem (s : Arm64.State) (ps : PState) : (s.setPState ps).mem = s.mem := rfl
private theorem setMem_mem (s : Arm64.State) (m : Arm64.Memory) : (s.setMem m).mem = m := rfl

private theorem adv_gpr (s : Arm64.State) (k : BitVec 5) :
    s.advancePC.readReg64 (.gpr k) = s.readReg64 (.gpr k) := rfl
private theorem setPC_gpr (s : Arm64.State) (p : BitVec 64) (k : BitVec 5) :
    (s.setPC p).readReg64 (.gpr k) = s.readReg64 (.gpr k) := rfl
private theorem setPS_gpr (s : Arm64.State) (ps : PState) (k : BitVec 5) :
    (s.setPState ps).readReg64 (.gpr k) = s.readReg64 (.gpr k) := rfl
private theorem setMem_gpr (s : Arm64.State) (m : Arm64.Memory) (k : BitVec 5) :
    (s.setMem m).readReg64 (.gpr k) = s.readReg64 (.gpr k) := rfl

private theorem adv_status (s : Arm64.State) : s.advancePC.status = s.status := rfl
private theorem setPC_status (s : Arm64.State) (p : BitVec 64) : (s.setPC p).status = s.status := rfl
private theorem wr64_status (s : Arm64.State) (r : Reg) (v : BitVec 64) : (s.writeReg64 r v).status = s.status := rfl
private theorem setPS_status (s : Arm64.State) (ps : PState) : (s.setPState ps).status = s.status := rfl
private theorem setMem_status (s : Arm64.State) (m : Arm64.Memory) : (s.setMem m).status = s.status := rfl

/-! ## `writeBytes` permission & CodeLoaded preservation -/

theorem writeBytes_canWrite (m : Arm64.Memory) (dst : BitVec 64) (bs : List (BitVec 8))
    (p : BitVec 64) :
    (m.writeBytes dst bs).canWrite p 1 = m.canWrite p 1 := by
  induction bs generalizing m dst with
  | nil => rfl
  | cons b rest ih =>
    simp only [Arm64.Memory.writeBytes]
    rw [ih, write8_canWrite]

theorem writeBytes_canRead (m : Arm64.Memory) (dst : BitVec 64) (bs : List (BitVec 8))
    (p : BitVec 64) (h : m.canRead p 1 = true) :
    (m.writeBytes dst bs).canRead p 1 = true := by
  induction bs generalizing m dst with
  | nil => exact h
  | cons b rest ih =>
    simp only [Arm64.Memory.writeBytes]
    exact ih (m.write8 dst b) (dst + 1#64) (write8_canRead m dst p b 1 h)

theorem codeLoaded_writeBytes_outside {prog : Arm64.Program} {m : Arm64.Memory}
    (dst : BitVec 64) (bs : List (BitVec 8))
    (hload : prog.CodeLoaded m)
    (hout : ∀ j < bs.length, ∀ i < prog.code.length,
      prog.base + BitVec.ofNat 64 i ≠ dst + BitVec.ofNat 64 j) :
    prog.CodeLoaded (m.writeBytes dst bs) := by
  induction bs generalizing m dst with
  | nil => exact hload
  | cons b rest ih =>
    simp only [Arm64.Memory.writeBytes]
    have h0 : ∀ i < prog.code.length, prog.base + BitVec.ofNat 64 i ≠ dst := by
      intro i hi
      have := hout 0 (by simp) i hi
      simpa using this
    refine ih (dst + 1#64) (codeLoaded_write8_outside hload h0) ?_
    intro j hj i hi
    have := hout (j + 1) (by simp only [List.length_cons]; omega) i hi
    rwa [show dst + 1#64 + BitVec.ofNat 64 j = dst + BitVec.ofNat 64 (j + 1) by bv_omega]

/-! ## Register preservation & sextet arithmetic helpers -/

def PreservesRegs (s₀ s : Arm64.State) : Prop :=
  s.sp = s₀.sp ∧
  ∀ k : BitVec 5, k ≠ 0#5 → k ≠ 1#5 → k ≠ 2#5 → k ≠ 9#5 → k ≠ 10#5 → k ≠ 11#5 → k ≠ 13#5 →
    s.readReg64 (.gpr k) = s₀.readReg64 (.gpr k)

theorem preservesRegs_refl (s : Arm64.State) : PreservesRegs s s :=
  ⟨rfl, fun _ _ _ _ _ _ _ _ => rfl⟩

theorem preservesRegs_trans {s₀ s₁ s₂ : Arm64.State}
    (h1 : PreservesRegs s₀ s₁) (h2 : PreservesRegs s₁ s₂) : PreservesRegs s₀ s₂ :=
  ⟨h2.1.trans h1.1, fun k h0 h1k h2k h9 h10 h11 h13 =>
    (h2.2 k h0 h1k h2k h9 h10 h11 h13).trans (h1.2 k h0 h1k h2k h9 h10 h11 h13)⟩

theorem preservesRegs_adv (s : Arm64.State) : PreservesRegs s s.advancePC :=
  ⟨rfl, fun _ _ _ _ _ _ _ _ => rfl⟩

theorem preservesRegs_adv_writeReg64 {s : Arm64.State} (idx : BitVec 5) (v : BitVec 64)
    (hallow : idx = 0#5 ∨ idx = 1#5 ∨ idx = 2#5 ∨ idx = 9#5 ∨ idx = 10#5 ∨ idx = 11#5 ∨ idx = 13#5) :
    PreservesRegs s (s.writeReg64 (.gpr idx) v).advancePC := by
  refine ⟨?_, fun k h0 h1 h2 h9 h10 h11 h13 => ?_⟩
  · rcases hallow with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · have hne : idx ≠ k := by
      rcases hallow with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact h0.symm | exact h1.symm | exact h2.symm | exact h9.symm |
                exact h10.symm | exact h11.symm | exact h13.symm
    exact writeReg64_readReg64_gpr_ne s idx k hne v

theorem preservesRegs_adv_setMem_writeReg64 {s : Arm64.State} (m : Arm64.Memory)
    (idx : BitVec 5) (v : BitVec 64)
    (hallow : idx = 0#5 ∨ idx = 1#5 ∨ idx = 2#5 ∨ idx = 9#5 ∨ idx = 10#5 ∨ idx = 11#5 ∨ idx = 13#5) :
    PreservesRegs s (((s.setMem m).writeReg64 (.gpr idx) v).advancePC) := by
  refine ⟨?_, fun k h0 h1 h2 h9 h10 h11 h13 => ?_⟩
  · rcases hallow with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · have hne : idx ≠ k := by
      rcases hallow with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact h0.symm | exact h1.symm | exact h2.symm | exact h9.symm |
                exact h10.symm | exact h11.symm | exact h13.symm
    exact writeReg64_readReg64_gpr_ne (s.setMem m) idx k hne v

theorem preservesRegs_setPC (s : Arm64.State) (pc : BitVec 64) :
    PreservesRegs s (s.setPC pc) :=
  ⟨rfl, fun _ _ _ _ _ _ _ _ => rfl⟩

theorem preservesRegs_adv_setPState (s : Arm64.State) (ps : PState) :
    PreservesRegs s (s.setPState ps).advancePC :=
  ⟨rfl, fun _ _ _ _ _ _ _ _ => rfl⟩

private theorem bv_zeroExtend8_32_truncate (b : BitVec 8) :
    (b.zeroExtend 64).truncate 32 = b.zeroExtend 32 := by
  apply BitVec.eq_of_toNat_eq
  have hb := b.isLt
  simp only [BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem bv_zeroExtend32_64_truncate (w : BitVec 32) :
    (w.zeroExtend 64).truncate 32 = w := by
  apply BitVec.eq_of_toNat_eq
  have hw := w.isLt
  simp only [BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem bv_zeroExtend64_truncate8 (b : BitVec 8) :
    (b.zeroExtend 64).truncate 8 = b := by
  apply BitVec.eq_of_toNat_eq
  have hb := b.isLt
  simp only [BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem toNat_zeroExtend64_lt64 {w : BitVec 32} (_hw : w.toNat < 64) :
    w.zeroExtend 64 = BitVec.ofNat 64 w.toNat := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]

private theorem pc_step4 (base : BitVec 64) (k : Nat) :
    (base + BitVec.ofNat 64 (4 * k)) + 4#64 = base + BitVec.ofNat 64 (4 * (k + 1)) := by
  bv_omega

private theorem bv_addr_add (a k j : Nat) :
    BitVec.ofNat 64 (a + k) + BitVec.ofNat 64 j = BitVec.ofNat 64 (a + (k + j)) := by
  bv_omega

private theorem bv_addr_add0 (a j : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 j = BitVec.ofNat 64 (a + j) := by
  bv_omega

private theorem bv_sub3_eq (rem : Nat) (h1 : 3 ≤ rem) (h2 : rem < 2 ^ 64) :
    BitVec.ofNat 64 rem - (3#12 : BitVec 12).zeroExtend 64 = BitVec.ofNat 64 (rem - 3) := by
  bv_omega

private theorem list_len_add1 (xs : List (BitVec 8)) (b : BitVec 8) :
    (xs ++ [b]).length = xs.length + 1 := by simp

private theorem bv_172_add (k : Nat) :
    (172#64 : BitVec 64) + BitVec.ofNat 64 k = BitVec.ofNat 64 (172 + k) := by bv_omega

private theorem encodedLen_add3 (k : Nat) :
    encodedLen (k + 3) = 4 + encodedLen k := by
  simp only [encodedLen]; omega

private theorem pack24_rearrange (b0 b1 b2 : BitVec 8) :
    (b2.zeroExtend 32 ||| (b0.zeroExtend 32 <<< 16)) ||| (b1.zeroExtend 32 <<< 8) =
      ((b0.setWidth 32 <<< 16) ||| (b1.setWidth 32 <<< 8)) ||| b2.setWidth 32 := by
  rw [BitVec.or_comm (b2.setWidth 32) (b0.setWidth 32 <<< 16), BitVec.or_assoc,
    BitVec.or_comm (b2.setWidth 32) (b1.setWidth 32 <<< 8), ← BitVec.or_assoc]

private theorem pack2_rearrange (b0 b1 : BitVec 8) :
    (b0.zeroExtend 32 <<< 16) ||| (b1.zeroExtend 32 <<< 8) =
      ((b0.setWidth 32 <<< 16) ||| (b1.setWidth 32 <<< 8)) ||| (0#8).setWidth 32 := by
  simp

private theorem pack1_rearrange (b0 : BitVec 8) :
    b0.zeroExtend 32 <<< 16 =
      ((b0.setWidth 32 <<< 16) ||| ((0#8).setWidth 32 <<< 8)) ||| (0#8).setWidth 32 := by
  simp

private theorem sextet0_bv (b0 b1 b2 : BitVec 8) :
    let w : BitVec 32 := ((b0.setWidth 32 <<< 16) ||| (b1.setWidth 32 <<< 8)) ||| b2.setWidth 32
    let n3 := b0.toNat * 2 ^ 16 + b1.toNat * 2 ^ 8 + b2.toNat
    (w >>> 18).zeroExtend 64 = BitVec.ofNat 64 (n3 / 2 ^ 18) ∧ n3 / 2 ^ 18 < 64 := by
  intro w n3
  have hlt : w.toNat < 2 ^ 24 := pack24_lt b0 b1 b2
  have ⟨hdiv, h64⟩ := sextet0_toNat w hlt
  have hn3 : w.toNat = n3 := pack24_toNat b0 b1 b2
  rw [← hn3, ← hdiv]
  exact ⟨toNat_zeroExtend64_lt64 h64, h64⟩

private theorem sextet1_bv (b0 b1 b2 : BitVec 8) :
    let w : BitVec 32 := ((b0.setWidth 32 <<< 16) ||| (b1.setWidth 32 <<< 8)) ||| b2.setWidth 32
    let n3 := b0.toNat * 2 ^ 16 + b1.toNat * 2 ^ 8 + b2.toNat
    ((w >>> 12) &&& 0x3f#32).zeroExtend 64 = BitVec.ofNat 64 (n3 / 2 ^ 12 % 64) ∧
      n3 / 2 ^ 12 % 64 < 64 := by
  intro w n3
  have ⟨hmod, h64⟩ := sextet1_toNat w
  have hn3 : w.toNat = n3 := pack24_toNat b0 b1 b2
  have hsh : ((w >>> 12) &&& 0x3f#32).toNat = n3 / 2 ^ 12 % 64 := by
    rw [← hn3]; exact hmod
  refine ⟨?_, by rw [← hsh]; exact h64⟩
  rw [toNat_zeroExtend64_lt64 h64, hsh]

private theorem sextet2_bv (b0 b1 b2 : BitVec 8) :
    let w : BitVec 32 := ((b0.setWidth 32 <<< 16) ||| (b1.setWidth 32 <<< 8)) ||| b2.setWidth 32
    let n3 := b0.toNat * 2 ^ 16 + b1.toNat * 2 ^ 8 + b2.toNat
    ((w >>> 6) &&& 0x3f#32).zeroExtend 64 = BitVec.ofNat 64 (n3 / 2 ^ 6 % 64) ∧
      n3 / 2 ^ 6 % 64 < 64 := by
  intro w n3
  have ⟨hmod, h64⟩ := sextet2_toNat w
  have hn3 : w.toNat = n3 := pack24_toNat b0 b1 b2
  have hsh : ((w >>> 6) &&& 0x3f#32).toNat = n3 / 2 ^ 6 % 64 := by
    rw [← hn3]; exact hmod
  refine ⟨?_, by rw [← hsh]; exact h64⟩
  rw [toNat_zeroExtend64_lt64 h64, hsh]

private theorem sextet3_bv (b0 b1 b2 : BitVec 8) :
    let w : BitVec 32 := ((b0.setWidth 32 <<< 16) ||| (b1.setWidth 32 <<< 8)) ||| b2.setWidth 32
    let n3 := b0.toNat * 2 ^ 16 + b1.toNat * 2 ^ 8 + b2.toNat
    (w &&& 0x3f#32).zeroExtend 64 = BitVec.ofNat 64 (n3 % 64) ∧ n3 % 64 < 64 := by
  intro w n3
  have ⟨hmod, h64⟩ := sextet3_toNat w
  have hn3 : w.toNat = n3 := pack24_toNat b0 b1 b2
  have hsh : (w &&& 0x3f#32).toNat = n3 % 64 := by
    rw [← hn3]; exact hmod
  refine ⟨?_, by rw [← hsh]; exact h64⟩
  rw [toNat_zeroExtend64_lt64 h64, hsh]

/-! ## Canonical event trace matching `mkEvent` -/

def evNoAccess (pc sp : BitVec 64) : Contract.Event := ⟨pc, sp, [], none⟩

def evLoad (pc sp ea : BitVec 64) : Contract.Event := ⟨pc, sp, [⟨false, ea, 1⟩], none⟩

def evStore (pc sp ea : BitVec 64) : Contract.Event := ⟨pc, sp, [⟨true, ea, 1⟩], none⟩

def bodyEvents (base sp : BitVec 64) (m : Lantern.Reference.Memory)
    (bytes off out wOff : Nat) : List Contract.Event :=
  let b0 := (m (BitVec.ofNat 64 (bytes + off))).toNat
  let b1 := (m (BitVec.ofNat 64 (bytes + off + 1))).toNat
  let b2 := (m (BitVec.ofNat 64 (bytes + off + 2))).toNat
  let n3 := b0 * 2 ^ 16 + b1 * 2 ^ 8 + b2
  let x0 := BitVec.ofNat 64 (bytes + off)
  let x2 := BitVec.ofNat 64 (out + wOff)
  let x13 := base + 172#64
  [ evNoAccess (base + 8#64) sp,
    evNoAccess (base + 12#64) sp,
    evLoad (base + 16#64) sp (x0 + 0#64),
    evLoad (base + 20#64) sp (x0 + 1#64),
    evLoad (base + 24#64) sp (x0 + 2#64),
    evNoAccess (base + 28#64) sp,
    evNoAccess (base + 32#64) sp,
    evNoAccess (base + 36#64) sp,
    evNoAccess (base + 40#64) sp,
    evNoAccess (base + 44#64) sp,
    evLoad (base + 48#64) sp (x13 + BitVec.ofNat 64 (n3 / 2 ^ 18)),
    evStore (base + 52#64) sp x2,
    evNoAccess (base + 56#64) sp,
    evLoad (base + 60#64) sp (x13 + BitVec.ofNat 64 (n3 / 2 ^ 12 % 64)),
    evStore (base + 64#64) sp (x2 + 1#64),
    evNoAccess (base + 68#64) sp,
    evLoad (base + 72#64) sp (x13 + BitVec.ofNat 64 (n3 / 2 ^ 6 % 64)),
    evStore (base + 76#64) sp (x2 + 2#64),
    evNoAccess (base + 80#64) sp,
    evLoad (base + 84#64) sp (x13 + BitVec.ofNat 64 (n3 % 64)),
    evStore (base + 88#64) sp (x2 + 3#64),
    evNoAccess (base + 92#64) sp ]

def tailEvents (base sp : BitVec 64) (m : Lantern.Reference.Memory)
    (bytes off rem out wOff : Nat) : List Contract.Event :=
  let x0 := BitVec.ofNat 64 (bytes + off)
  let x2 := BitVec.ofNat 64 (out + wOff)
  let x13 := base + 172#64
  if rem = 0 then
    [ evNoAccess (base + 8#64) sp,
      evNoAccess (base + 12#64) sp,
      evNoAccess (base + 96#64) sp,
      evNoAccess (base + 168#64) sp ]
  else if rem = 1 then
    let b0 := (m (BitVec.ofNat 64 (bytes + off))).toNat
    let n3 := b0 * 2 ^ 16
    [ evNoAccess (base + 8#64) sp,
      evNoAccess (base + 12#64) sp,
      evNoAccess (base + 96#64) sp,
      evLoad (base + 100#64) sp (x0 + 0#64),
      evNoAccess (base + 104#64) sp,
      evNoAccess (base + 108#64) sp,
      evNoAccess (base + 112#64) sp,
      evNoAccess (base + 124#64) sp,
      evLoad (base + 128#64) sp (x13 + BitVec.ofNat 64 (n3 / 2 ^ 18)),
      evStore (base + 132#64) sp x2,
      evNoAccess (base + 136#64) sp,
      evLoad (base + 140#64) sp (x13 + BitVec.ofNat 64 (n3 / 2 ^ 12 % 64)),
      evStore (base + 144#64) sp (x2 + 1#64),
      evNoAccess (base + 148#64) sp,
      evNoAccess (base + 152#64) sp,
      evNoAccess (base + 168#64) sp ]
  else
    let b0 := (m (BitVec.ofNat 64 (bytes + off))).toNat
    let b1 := (m (BitVec.ofNat 64 (bytes + off + 1))).toNat
    let n3 := b0 * 2 ^ 16 + b1 * 2 ^ 8
    [ evNoAccess (base + 8#64) sp,
      evNoAccess (base + 12#64) sp,
      evNoAccess (base + 96#64) sp,
      evLoad (base + 100#64) sp (x0 + 0#64),
      evNoAccess (base + 104#64) sp,
      evNoAccess (base + 108#64) sp,
      evNoAccess (base + 112#64) sp,
      evLoad (base + 116#64) sp (x0 + 1#64),
      evNoAccess (base + 120#64) sp,
      evNoAccess (base + 124#64) sp,
      evLoad (base + 128#64) sp (x13 + BitVec.ofNat 64 (n3 / 2 ^ 18)),
      evStore (base + 132#64) sp x2,
      evNoAccess (base + 136#64) sp,
      evLoad (base + 140#64) sp (x13 + BitVec.ofNat 64 (n3 / 2 ^ 12 % 64)),
      evStore (base + 144#64) sp (x2 + 1#64),
      evNoAccess (base + 148#64) sp,
      evNoAccess (base + 152#64) sp,
      evNoAccess (base + 156#64) sp,
      evLoad (base + 160#64) sp (x13 + BitVec.ofNat 64 (n3 / 2 ^ 6 % 64)),
      evStore (base + 164#64) sp (x2 + 2#64),
      evNoAccess (base + 168#64) sp ]

def loopEvents (base sp : BitVec 64) (m : Lantern.Reference.Memory)
    (bytes n out : Nat) : Nat → Nat → Nat → List Contract.Event
  | q, off, wOff =>
    match q with
    | 0 => tailEvents base sp m bytes off (n - off) out wOff
    | q' + 1 =>
      bodyEvents base sp m bytes off out wOff ++
        loopEvents base sp m bytes n out q' (off + 3) (wOff + 4)

def fullEvents (base sp : BitVec 64) (m : Lantern.Reference.Memory) (a : Args) : List Contract.Event :=
  [evNoAccess base sp, evNoAccess (base + 4#64) sp] ++
    loopEvents base sp m a.bytes a.n a.out (a.n / 3) 0 0

/-! ## `bvEncodeRange` bridging to `encodeRange` -/

def bvEncodeRange (m : Lantern.Reference.Memory) (src len : Nat) : List (BitVec 8) :=
  (encodeRange m src len).map UInt8.toBitVec

theorem bvEncodeRange_length (m : Lantern.Reference.Memory) (src len : Nat) :
    (bvEncodeRange m src len).length = encodedLen len := by
  simp [bvEncodeRange, encodeRange_length]

theorem bvEncodeRange_eq_at (m : Lantern.Reference.Memory) (src len : Nat)
    (j : Nat) (hj : j < encodedLen len) :
    (bvEncodeRange m src len)[j]'(by rw [bvEncodeRange_length]; exact hj) =
      ((encodeRange m src len)[j]'(by rw [encodeRange_length]; exact hj)).toBitVec := by
  simp [bvEncodeRange]

private theorem byteAt_toNat_eq (m : Lantern.Reference.Memory) (p : Nat) :
    (byteAt m p).toNat = (m (BitVec.ofNat 64 p)).toNat := rfl

private theorem bvEncodeRange_add3 (m : Lantern.Reference.Memory) (src n : Nat) :
    let b0 := (m (BitVec.ofNat 64 src)).toNat
    let b1 := (m (BitVec.ofNat 64 (src + 1))).toNat
    let b2 := (m (BitVec.ofNat 64 (src + 2))).toNat
    let w := b0 * 2 ^ 16 + b1 * 2 ^ 8 + b2
    bvEncodeRange m src (n + 3) =
      [(sextetByte (w / 2 ^ 18)).toBitVec,
       (sextetByte (w / 2 ^ 12 % 64)).toBitVec,
       (sextetByte (w / 2 ^ 6 % 64)).toBitVec,
       (sextetByte (w % 64)).toBitVec] ++ bvEncodeRange m (src + 3) n := by
  intro b0 b1 b2 w
  unfold bvEncodeRange
  rw [encodeRange_add3]
  simp only [byteAt_toNat_eq, List.map_append, List.map_cons, List.map_nil]
  rfl

private theorem bvEncodeRange_one (m : Lantern.Reference.Memory) (src : Nat) :
    let w := (m (BitVec.ofNat 64 src)).toNat * 2 ^ 16
    bvEncodeRange m src 1 =
      [(sextetByte (w / 2 ^ 18)).toBitVec, (sextetByte (w / 2 ^ 12 % 64)).toBitVec] := by
  unfold bvEncodeRange
  rw [encodeRange_one]
  simp [byteAt_toNat_eq]

private theorem bvEncodeRange_two (m : Lantern.Reference.Memory) (src : Nat) :
    let w := (m (BitVec.ofNat 64 src)).toNat * 2 ^ 16 + (m (BitVec.ofNat 64 (src + 1))).toNat * 2 ^ 8
    bvEncodeRange m src 2 =
      [(sextetByte (w / 2 ^ 18)).toBitVec,
       (sextetByte (w / 2 ^ 12 % 64)).toBitVec,
       (sextetByte (w / 2 ^ 6 % 64)).toBitVec] := by
  unfold bvEncodeRange
  rw [encodeRange_two]
  simp [byteAt_toNat_eq]

private theorem bvEncodeRange_zero (m : Lantern.Reference.Memory) (src : Nat) :
    bvEncodeRange m src 0 = [] := by
  unfold bvEncodeRange
  rw [encodeRange_zero]
  rfl

/-! ## Common execution precondition bundle -/

structure RunEnv (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args) : Prop where
  hfix : fixEnv e
  hadm : Contract.Admissible (argsList a) 0 (Base64Url.spec.readable m a)
           (Base64Url.spec.writable m a) e m
  hentry : Base64Url.spec.entry m a

private theorem runEnv_n_lt {e m a} (h : RunEnv e m a) : a.n < 2 ^ 64 :=
  h.hentry.2.1

private theorem runEnv_fits_bytes {e m a} (h : RunEnv e m a) : a.bytes + a.n ≤ 2 ^ 64 :=
  h.hentry.2.2.2.1

private theorem runEnv_fits_out {e m a} (h : RunEnv e m a) : a.out + encodedLen a.n ≤ 2 ^ 64 :=
  h.hentry.2.2.2.2.1

private theorem runEnv_read8_src {e m a} (h : RunEnv e m a) (bs : List (BitVec 8))
    (hbs : bs.length ≤ encodedLen a.n) (idx : Nat) (hidx : idx < a.n) :
    (e.state.mem.writeBytes (BitVec.ofNat 64 a.out) bs).read8 (BitVec.ofNat 64 (a.bytes + idx)) =
      m (BitVec.ofNat 64 (a.bytes + idx)) ∧
    (e.state.mem.writeBytes (BitVec.ofNat 64 a.out) bs).canRead
        (BitVec.ofNat 64 (a.bytes + idx)) 1 = true := by
  have hfit_b := runEnv_fits_bytes h
  have hfit_o := runEnv_fits_out h
  have hapart := h.hentry.2.2.2.2.2
  unfold Apart at hapart
  have hout : ∀ j < bs.length,
      BitVec.ofNat 64 a.out + BitVec.ofNat 64 j ≠ BitVec.ofNat 64 (a.bytes + idx) := by
    intro j hj heq
    have hn := congrArg BitVec.toNat heq
    rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hn
    have hlo : ¬Within a.out (encodedLen a.n) (BitVec.ofNat 64 (a.bytes + idx)) := by
      intro hw
      have hwb : Within a.bytes a.n (BitVec.ofNat 64 (a.bytes + idx)) := by
        rw [Within, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
      unfold Within at hw hwb
      omega
    apply hlo
    rw [Within, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨?_, ?_⟩
  · rw [mem_writeBytes_read8_ne _ _ _ _ hout, h.hadm.memory]
  · apply writeBytes_canRead
    apply h.hadm.readPerm
    dsimp only [Base64Url.spec, Within]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega

private theorem runEnv_canWrite_out {e m a} (h : RunEnv e m a) (bs : List (BitVec 8))
    (j : Nat) (hj : j < encodedLen a.n) :
    (e.state.mem.writeBytes (BitVec.ofNat 64 a.out) bs).canWrite (BitVec.ofNat 64 (a.out + j)) 1 = true := by
  have hfit_o := runEnv_fits_out h
  rw [writeBytes_canWrite]
  refine (h.hadm.writePerm (BitVec.ofNat 64 (a.out + j)) ?_).2
  dsimp only [Base64Url.spec, Within]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem runEnv_codeLoaded {e m a} (h : RunEnv e m a) (bs : List (BitVec 8))
    (hbs : bs.length ≤ encodedLen a.n) :
    e.prog.CodeLoaded (e.state.mem.writeBytes (BitVec.ofNat 64 a.out) bs) := by
  have hfit_o := runEnv_fits_out h
  apply codeLoaded_writeBytes_outside _ _ h.hadm.loaded
  intro j hj i hi heq
  have hprog_base : e.prog.base = e.base := h.hfix.2.2.2.1
  have hprog_code : e.prog.code = imageCodeBytes := h.hfix.2.2.2.2.1
  have htext : e.textBytes = textSize := h.hfix.2.1
  have htext236 : textSize = 236 := rfl
  have hlen : e.prog.code.length = 236 := by rw [hprog_code, imageCodeBytes_length, htext236]
  have hplaced := h.hadm.placed
  have hplaced2 : e.base.toNat + 236 ≤ 2 ^ 64 := by rw [htext, htext236] at hplaced; exact hplaced
  rw [hprog_base] at heq
  have hapart := h.hadm.dataApart (BitVec.ofNat 64 (a.out + j)) (by
    dsimp only [Base64Url.spec, Within]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega)
  apply hapart
  dsimp only [Contract.image, Within]
  have hi_mod : i % 2 ^ 64 = i := Nat.mod_eq_of_lt (by omega)
  rw [show BitVec.ofNat 64 (a.out + j) = BitVec.ofNat 64 a.out + BitVec.ofNat 64 j by bv_omega,
    ← heq, BitVec.toNat_add, BitVec.toNat_ofNat, hi_mod, Nat.mod_eq_of_lt (by omega)]
  rw [htext, htext236]
  omega

private theorem sextetByte_eq_alphabet_nat (k : Nat) (hk : k < 64) :
    (Lantern.Reference.Base64Url.alphabet[k]'(by
      rw [Lantern.Reference.Base64Url.alphabet_size]; exact hk)).toBitVec =
      (sextetByte k).toBitVec := by
  rw [← sextetByte_eq_alphabet ⟨k, hk⟩]

/-! ## Step & multi-step execution helpers -/

private theorem fetch_step {e : Contract.Env} {s : Arm64.State}
    (hfix : fixEnv e) (hload : e.prog.CodeLoaded s.mem)
    (idx : Nat) (hidx : idx < 43)
    (hpc : s.pc = e.base + BitVec.ofNat 64 (4 * idx)) :
    e.prog.fetchMem s.mem s.pc =
      some (instrTable[idx]'(by rw [show instrTable.length = 43 by decide]; exact hidx)) := by
  rw [hpc, ← hfix.2.2.2.1]
  exact fetchMem_at hload hfix.2.2.2.2.1 hfix.2.2.2.2.2.1 hfix.2.2.2.2.2.2.1 hidx

private theorem step_at {e : Contract.Env} {s s' t : Arm64.State}
    {ev : Contract.Event} {evs : List Contract.Event}
    (hfix : fixEnv e) (hload : e.prog.CodeLoaded s.mem)
    (hrun : s.status = .Running)
    (idx : Nat) (hidx : idx < 43) (hpc : s.pc = e.base + BitVec.ofNat 64 (4 * idx))
    (hret : isReturn (instrTable[idx]'(by rw [show instrTable.length = 43 by decide]; exact hidx)) = false)
    (hnc : isCall (instrTable[idx]'(by rw [show instrTable.length = 43 by decide]; exact hidx)) = false)
    (heval : e.prog.evalInst (instrTable[idx]'(by rw [show instrTable.length = 43 by decide]; exact hidx)) s = s')
    (hev : mkEvent (instrTable[idx]'(by rw [show instrTable.length = 43 by decide]; exact hidx)) s = ev)
    (hrest : DWalk e.prog mkEvent 0 s' t evs) :
    DWalk e.prog mkEvent 0 s t (ev :: evs) := by
  rw [← hev]
  exact dwalk_step hrun (fetch_step hfix hload idx hidx hpc) hret hnc (by rw [heval]; exact hrest)

private theorem mask_hi_bit : ∀ i : Fin 64,
    (0xfffffffffffff000#64 : BitVec 64)[i.val] = decide (12 ≤ i.val) := by
  decide

private theorem mask_lo_bit : ∀ i : Fin 64,
    (0xfff#64 : BitVec 64)[i.val] = decide (i.val < 12) := by
  decide

private theorem adrp_page_eq (base : BitVec 64) (h : base.toNat % 4096 = 0) :
    (base &&& 0xfffffffffffff000#64) + 0#64 = base := by
  rw [BitVec.add_zero]
  have h0 : (base &&& 0xfff#64) = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (0xfff#64 : BitVec 64).toNat = 2 ^ 12 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    simpa using h
  ext i hi
  rw [BitVec.getElem_and, mask_hi_bit ⟨i, hi⟩]
  by_cases h12 : 12 ≤ i
  · simp [h12]
  · have hlt : i < 12 := by omega
    have hbi := congrArg (·[i]'hi) h0
    rw [BitVec.getElem_and, mask_lo_bit ⟨i, hi⟩] at hbi
    simp only [hlt, decide_true, Bool.and_true, BitVec.getElem_zero] at hbi
    simp [h12, hbi]

private theorem exec_entry {e m a} (h : RunEnv e m a) :
    ∃ s : Arm64.State,
      s.status = .Running ∧
      s.pc = e.base + 8#64 ∧
      s.mem = e.state.mem ∧
      s.sp = e.state.sp ∧
      s.readReg64 (.gpr 0) = BitVec.ofNat 64 a.bytes ∧
      s.readReg64 (.gpr 1) = BitVec.ofNat 64 a.n ∧
      s.readReg64 (.gpr 2) = BitVec.ofNat 64 a.out ∧
      s.readReg64 (.gpr 13) = e.base + 172#64 ∧
      PreservesRegs e.state s ∧
      ∀ t evs, DWalk e.prog mkEvent 0 s t evs →
        DWalk e.prog mkEvent 0 e.state t
          (evNoAccess e.base e.state.sp :: evNoAccess (e.base + 4#64) e.state.sp :: evs) := by
  have hx0 : e.state.readReg64 (.gpr 0) = BitVec.ofNat 64 a.bytes :=
    h.hadm.argRegs 0 (by simp [argsList])
  have hx1 : e.state.readReg64 (.gpr 1) = BitVec.ofNat 64 a.n :=
    h.hadm.argRegs 1 (by simp [argsList])
  have hx2 : e.state.readReg64 (.gpr 2) = BitVec.ofNat 64 a.out :=
    h.hadm.argRegs 2 (by simp [argsList])
  have hpc0 : e.state.pc = e.base + BitVec.ofNat 64 (4 * 0) := by
    rw [h.hadm.pc, h.hfix.1]
  let s1 := (e.state.writeReg64 (.gpr 13) e.base).advancePC
  have hev0 : mkEvent i00 e.state = evNoAccess e.base e.state.sp := by
    simp [mkEvent, i00, dataAccesses, evNoAccess, hpc0]
  have heval0 : e.prog.evalInst i00 e.state = s1 := by
    simp only [i00, evalInst_adr_page, s1, hpc0, show BitVec.ofNat 64 (4 * 0) = 0#64 from rfl,
      BitVec.add_zero, adrp_page_eq e.base h.hfix.2.2.1]
  have hs1_load : e.prog.CodeLoaded s1.mem := h.hadm.loaded
  have hs1_run : s1.status = .Running := h.hadm.running
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * 1) := by
    dsimp only [s1]; rw [adv_pc, wr64_pc, hpc0]; exact pc_step4 e.base 0
  have hs1_sp : s1.sp = e.state.sp := rfl
  have hs1_x13 : s1.readReg64 (.gpr 13) = e.base :=
    writeReg64_readReg64_gpr_same e.state 13#5 (by decide) e.base
  have hs1_x0 : s1.readReg64 (.gpr 0) = BitVec.ofNat 64 a.bytes :=
    (writeReg64_readReg64_gpr_ne e.state 13#5 0#5 (by decide) _).trans hx0
  have hs1_x1 : s1.readReg64 (.gpr 1) = BitVec.ofNat 64 a.n :=
    (writeReg64_readReg64_gpr_ne e.state 13#5 1#5 (by decide) _).trans hx1
  have hs1_x2 : s1.readReg64 (.gpr 2) = BitVec.ofNat 64 a.out :=
    (writeReg64_readReg64_gpr_ne e.state 13#5 2#5 (by decide) _).trans hx2
  let s2 := (s1.writeReg64 (.gpr 13) (e.base + 172#64)).advancePC
  have hev1 : mkEvent i04 s1 = evNoAccess (e.base + 4#64) e.state.sp := by
    simp [mkEvent, i04, dataAccesses, evNoAccess, hs1_pc, hs1_sp]
  have heval1 : e.prog.evalInst i04 s1 = s2 := by
    simp only [i04, evalInst_add64_imm, hs1_x13, s2]; rfl
  have hs1_pres : PreservesRegs e.state s1 := preservesRegs_adv_writeReg64 13#5 e.base (by decide)
  have hs2_pres : PreservesRegs e.state s2 :=
    preservesRegs_trans hs1_pres (preservesRegs_adv_writeReg64 13#5 (e.base + 172#64) (by decide))
  refine ⟨s2, hs1_run, by dsimp only [s2]; rw [adv_pc, wr64_pc, hs1_pc]; exact pc_step4 e.base 1,
    rfl, rfl,
    (writeReg64_readReg64_gpr_ne s1 13#5 0#5 (by decide) _).trans hs1_x0,
    (writeReg64_readReg64_gpr_ne s1 13#5 1#5 (by decide) _).trans hs1_x1,
    (writeReg64_readReg64_gpr_ne s1 13#5 2#5 (by decide) _).trans hs1_x2,
    writeReg64_readReg64_gpr_same s1 13#5 (by decide) (e.base + 172#64),
    hs2_pres, ?_⟩
  intro t evs hrest
  refine step_at h.hfix h.hadm.loaded h.hadm.running 0 (by omega) hpc0 rfl rfl heval0 hev0 ?_
  exact step_at h.hfix hs1_load hs1_run 1 (by omega) hs1_pc rfl rfl heval1 hev1 hrest

/-! ## Generic 3-step sextet emitter -/

private theorem emit_sextet_ubfm {e m a} (h : RunEnv e m a)
    {s : Arm64.State} {written : List (BitVec 8)}
    {immr imms idx0 sextetIdx : Nat} {w : BitVec 32}
    (hidx_bound : idx0 + 2 < 43)
    (hi0 : instrTable[idx0]'(by rw [show instrTable.length = 43 by decide]; omega) =
      .bitfield .W32 .UBFM (.gpr 10) (.gpr 9) immr imms)
    (hi1 : instrTable[idx0 + 1]'(by rw [show instrTable.length = 43 by decide]; omega) =
      .ldr .W32 .B8 false (.gpr 10) (.RegOffset (.gpr 13) (.gpr 10) .UXTX 0))
    (hi2 : instrTable[idx0 + 2]'(by rw [show instrTable.length = 43 by decide]; omega) =
      .str .B8 (.gpr 10) (.PostIndex (.gpr 2) 1#64))
    (hrun : s.status = .Running)
    (hpc : s.pc = e.base + BitVec.ofNat 64 (4 * idx0))
    (hmem : s.mem = e.state.mem.writeBytes (BitVec.ofNat 64 a.out) written)
    (hwlen : written.length < encodedLen a.n)
    (hx13 : s.readReg64 (.gpr 13) = e.base + 172#64)
    (hx2 : s.readReg64 (.gpr 2) = BitVec.ofNat 64 (a.out + written.length))
    (hw9 : s.readReg32 (.gpr 9) = w)
    (hsextet : Arm64.evalBitfield .W32 .UBFM ((s.readReg32 (.gpr 10)).zeroExtend 64)
        (w.zeroExtend 64) immr imms = BitVec.ofNat 64 sextetIdx)
    (hsex_lt : sextetIdx < 64) :
    ∃ s3 : Arm64.State,
      s3.status = .Running ∧
      s3.pc = e.base + BitVec.ofNat 64 (4 * (idx0 + 3)) ∧
      s3.mem = e.state.mem.writeBytes (BitVec.ofNat 64 a.out)
        (written ++ [(sextetByte sextetIdx).toBitVec]) ∧
      s3.sp = s.sp ∧
      s3.readReg64 (.gpr 0) = s.readReg64 (.gpr 0) ∧
      s3.readReg64 (.gpr 1) = s.readReg64 (.gpr 1) ∧
      s3.readReg64 (.gpr 2) = BitVec.ofNat 64 (a.out + (written.length + 1)) ∧
      s3.readReg64 (.gpr 9) = s.readReg64 (.gpr 9) ∧
      s3.readReg64 (.gpr 13) = e.base + 172#64 ∧
      PreservesRegs s s3 ∧
      ∀ t evs, DWalk e.prog mkEvent 0 s3 t evs →
        DWalk e.prog mkEvent 0 s t
          (evNoAccess (e.base + BitVec.ofNat 64 (4 * idx0)) s.sp ::
           evLoad (e.base + BitVec.ofNat 64 (4 * (idx0 + 1))) s.sp
             (e.base + 172#64 + BitVec.ofNat 64 sextetIdx) ::
           evStore (e.base + BitVec.ofNat 64 (4 * (idx0 + 2))) s.sp
             (BitVec.ofNat 64 (a.out + written.length)) :: evs) := by
  have hload : e.prog.CodeLoaded s.mem := by
    rw [hmem]; exact runEnv_codeLoaded h written (by omega)
  have hfetch0 : e.prog.fetchMem s.mem s.pc =
      some (.bitfield .W32 .UBFM (.gpr 10) (.gpr 9) immr imms) := by
    rw [← hi0]; exact fetch_step h.hfix hload idx0 (by omega) hpc
  let s1 := (s.writeReg64 (.gpr 10) (BitVec.ofNat 64 sextetIdx)).advancePC
  have heval0 : e.prog.evalInst (.bitfield .W32 .UBFM (.gpr 10) (.gpr 9) immr imms) s = s1 := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execBitfield,
      Arm64.State.readReg, hw9, hsextet, Arm64.State.writeReg, s1]
    congr 2
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * (idx0 + 1)) := by
    dsimp only [s1]; rw [adv_pc, wr64_pc, hpc]; exact pc_step4 e.base idx0
  have hs1_mem : e.prog.CodeLoaded s1.mem := by
    dsimp only [s1]; rw [adv_mem, wr64_mem]; exact hload
  have hs1_sp : s1.sp = s.sp := rfl
  have hs1_x13 : s1.readReg64 (.gpr 13) = e.base + 172#64 :=
    (writeReg64_readReg64_gpr_ne s 10#5 13#5 (by decide) _).trans hx13
  have hs1_x10 : s1.readReg64 (.gpr 10) = BitVec.ofNat 64 sextetIdx :=
    writeReg64_readReg64_gpr_same s 10#5 (by decide) _
  have hs1_x2 : s1.readReg64 (.gpr 2) = BitVec.ofNat 64 (a.out + written.length) :=
    (writeReg64_readReg64_gpr_ne s 10#5 2#5 (by decide) _).trans hx2
  have hs1_x0 : s1.readReg64 (.gpr 0) = s.readReg64 (.gpr 0) :=
    writeReg64_readReg64_gpr_ne s 10#5 0#5 (by decide) _
  have hs1_x1 : s1.readReg64 (.gpr 1) = s.readReg64 (.gpr 1) :=
    writeReg64_readReg64_gpr_ne s 10#5 1#5 (by decide) _
  have hs1_x9 : s1.readReg64 (.gpr 9) = s.readReg64 (.gpr 9) :=
    writeReg64_readReg64_gpr_ne s 10#5 9#5 (by decide) _
  have hs1_pres : PreservesRegs s s1 := preservesRegs_adv_writeReg64 10#5 _ (by decide)
  have halpha := read_alpha_at hload h.hfix.2.2.2.2.1 hsex_lt
  rw [h.hfix.2.2.2.1] at halpha
  have hadd13 : s1.readReg64 (.gpr 13) + s1.readReg64 (.gpr 10) =
      e.base + BitVec.ofNat 64 (172 + sextetIdx) := by
    rw [hs1_x13, hs1_x10, BitVec.add_assoc, bv_172_add]
  have hread_alpha : s1.mem.canRead (s1.readReg64 (.gpr 13) + s1.readReg64 (.gpr 10)) 1 = true := by
    rw [adv_mem, wr64_mem, hadd13]; exact halpha.2
  have hbyte_alpha : s1.mem.read8 (s1.readReg64 (.gpr 13) + s1.readReg64 (.gpr 10)) =
      (sextetByte sextetIdx).toBitVec := by
    rw [adv_mem, wr64_mem, hadd13, halpha.1, sextetByte_eq_alphabet_nat sextetIdx hsex_lt]
  let outByte := (sextetByte sextetIdx).toBitVec
  have hfetch1 : e.prog.fetchMem s1.mem s1.pc =
      some (.ldr .W32 .B8 false (.gpr 10) (.RegOffset (.gpr 13) (.gpr 10) .UXTX 0)) := by
    rw [← hi1]; exact fetch_step h.hfix hs1_mem (idx0 + 1) (by omega) hs1_pc
  let s2 := (s1.writeReg64 (.gpr 10) (outByte.zeroExtend 64)).advancePC
  have heval1 : e.prog.evalInst
      (.ldr .W32 .B8 false (.gpr 10) (.RegOffset (.gpr 13) (.gpr 10) .UXTX 0)) s1 = s2 := by
    rw [evalInst_ldr_b8_regoff _ _ _ _ _ hread_alpha, hbyte_alpha]
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * (idx0 + 2)) := by
    dsimp only [s2]; rw [adv_pc, wr64_pc, hs1_pc]; exact pc_step4 e.base (idx0 + 1)
  have hs2_mem : e.prog.CodeLoaded s2.mem := by
    dsimp only [s2]; rw [adv_mem, wr64_mem]; exact hs1_mem
  have hs2_sp : s2.sp = s.sp := rfl
  have hs2_x10 : s2.readReg64 (.gpr 10) = outByte.zeroExtend 64 :=
    writeReg64_readReg64_gpr_same s1 10#5 (by decide) _
  have hs2_x2 : s2.readReg64 (.gpr 2) = BitVec.ofNat 64 (a.out + written.length) :=
    (writeReg64_readReg64_gpr_ne s1 10#5 2#5 (by decide) _).trans hs1_x2
  have hs2_x13 : s2.readReg64 (.gpr 13) = e.base + 172#64 :=
    (writeReg64_readReg64_gpr_ne s1 10#5 13#5 (by decide) _).trans hs1_x13
  have hs2_x0 : s2.readReg64 (.gpr 0) = s.readReg64 (.gpr 0) :=
    (writeReg64_readReg64_gpr_ne s1 10#5 0#5 (by decide) _).trans hs1_x0
  have hs2_x1 : s2.readReg64 (.gpr 1) = s.readReg64 (.gpr 1) :=
    (writeReg64_readReg64_gpr_ne s1 10#5 1#5 (by decide) _).trans hs1_x1
  have hs2_x9 : s2.readReg64 (.gpr 9) = s.readReg64 (.gpr 9) :=
    (writeReg64_readReg64_gpr_ne s1 10#5 9#5 (by decide) _).trans hs1_x9
  have hs2_pres : PreservesRegs s s2 :=
    preservesRegs_trans hs1_pres (preservesRegs_adv_writeReg64 10#5 _ (by decide))
  have hwrite2 : s2.mem.canWrite (s2.readReg64 (.gpr 2)) 1 = true := by
    rw [adv_mem, wr64_mem, adv_mem, wr64_mem, hmem, hs2_x2]
    exact runEnv_canWrite_out h written written.length hwlen
  have hfetch2 : e.prog.fetchMem s2.mem s2.pc =
      some (.str .B8 (.gpr 10) (.PostIndex (.gpr 2) 1#64)) := by
    rw [← hi2]; exact fetch_step h.hfix hs2_mem (idx0 + 2) (by omega) hs2_pc
  let s3 := ((s2.setMem (s2.mem.write8 (BitVec.ofNat 64 (a.out + written.length)) outByte)).writeReg64
    (.gpr 2) (BitVec.ofNat 64 (a.out + (written.length + 1)))).advancePC
  have heval2 : e.prog.evalInst (.str .B8 (.gpr 10) (.PostIndex (.gpr 2) 1#64)) s2 = s3 := by
    rw [evalInst_str_b8_post _ _ _ _ hwrite2, hs2_x2, hs2_x10, bv_zeroExtend64_truncate8]
    simp only [s3]; congr 3; exact bv_addr_add a.out written.length 1
  have hs3_pres : PreservesRegs s s3 :=
    preservesRegs_trans hs2_pres (preservesRegs_adv_setMem_writeReg64 _ 2#5 _ (by decide))
  have hev0 : mkEvent (.bitfield .W32 .UBFM (.gpr 10) (.gpr 9) immr imms) s =
      evNoAccess (e.base + BitVec.ofNat 64 (4 * idx0)) s.sp := by
    simp only [mkEvent, dataAccesses, evNoAccess, hpc]
  have hev1 : mkEvent (.ldr .W32 .B8 false (.gpr 10) (.RegOffset (.gpr 13) (.gpr 10) .UXTX 0)) s1 =
      evLoad (e.base + BitVec.ofNat 64 (4 * (idx0 + 1))) s.sp
        (e.base + 172#64 + BitVec.ofNat 64 sextetIdx) := by
    simp only [mkEvent, dataAccesses, Arm64.evalAddrMode, Arm64.extendVal, BitVec.shiftLeft_zero,
      Arm64.MemWidth.bytes, evLoad, hs1_pc, hs1_sp, hs1_x13, hs1_x10]
  have hev2 : mkEvent (.str .B8 (.gpr 10) (.PostIndex (.gpr 2) 1#64)) s2 =
      evStore (e.base + BitVec.ofNat 64 (4 * (idx0 + 2))) s.sp
        (BitVec.ofNat 64 (a.out + written.length)) := by
    simp only [mkEvent, dataAccesses, Arm64.evalAddrMode, Arm64.MemWidth.bytes, evStore,
      hs2_pc, hs2_sp, hs2_x2]
  refine ⟨s3, hrun, ?_, ?_, rfl,
    (writeReg64_readReg64_gpr_ne _ 2#5 0#5 (by decide) _).trans hs2_x0,
    (writeReg64_readReg64_gpr_ne _ 2#5 1#5 (by decide) _).trans hs2_x1,
    writeReg64_readReg64_gpr_same _ 2#5 (by decide) _,
    (writeReg64_readReg64_gpr_ne _ 2#5 9#5 (by decide) _).trans hs2_x9,
    (writeReg64_readReg64_gpr_ne _ 2#5 13#5 (by decide) _).trans hs2_x13,
    hs3_pres, ?_⟩
  · dsimp only [s3]; rw [adv_pc, wr64_pc, setMem_pc, hs2_pc]; exact pc_step4 e.base (idx0 + 2)
  · dsimp only [s3]; rw [adv_mem, wr64_mem, setMem_mem, adv_mem, wr64_mem, adv_mem, wr64_mem, hmem]
    rw [mem_writeBytes_append, show Arm64.Memory.writeBytes _ _ [outByte] =
      Arm64.Memory.write8 _ _ outByte from rfl, bv_addr_add0 a.out written.length]
  · intro t evs hrest
    rw [← hev0, ← hev1, ← hev2]
    refine dwalk_step hrun hfetch0 rfl rfl ?_
    rw [heval0]
    refine dwalk_step hrun hfetch1 rfl rfl ?_
    rw [heval1]
    refine dwalk_step hrun hfetch2 rfl rfl ?_
    rw [heval2]
    exact hrest

private theorem emit_sextet3 {e m a} (h : RunEnv e m a)
    {s : Arm64.State} {written : List (BitVec 8)}
    {b0 b1 b2 : BitVec 8}
    (hrun : s.status = .Running)
    (hpc : s.pc = e.base + 80#64)
    (hmem : s.mem = e.state.mem.writeBytes (BitVec.ofNat 64 a.out) written)
    (hwlen : written.length < encodedLen a.n)
    (hx13 : s.readReg64 (.gpr 13) = e.base + 172#64)
    (hx2 : s.readReg64 (.gpr 2) = BitVec.ofNat 64 (a.out + written.length))
    (hw9 : s.readReg32 (.gpr 9) =
      ((b0.setWidth 32 <<< 16) ||| (b1.setWidth 32 <<< 8)) ||| b2.setWidth 32) :
    let n3 := b0.toNat * 2 ^ 16 + b1.toNat * 2 ^ 8 + b2.toNat
    ∃ s3 : Arm64.State,
      s3.status = .Running ∧
      s3.pc = e.base + 92#64 ∧
      s3.mem = e.state.mem.writeBytes (BitVec.ofNat 64 a.out)
        (written ++ [(sextetByte (n3 % 64)).toBitVec]) ∧
      s3.sp = s.sp ∧
      s3.readReg64 (.gpr 0) = s.readReg64 (.gpr 0) ∧
      s3.readReg64 (.gpr 1) = s.readReg64 (.gpr 1) ∧
      s3.readReg64 (.gpr 2) = BitVec.ofNat 64 (a.out + (written.length + 1)) ∧
      s3.readReg64 (.gpr 13) = e.base + 172#64 ∧
      PreservesRegs s s3 ∧
      ∀ t evs, DWalk e.prog mkEvent 0 s3 t evs →
        DWalk e.prog mkEvent 0 s t
          (evNoAccess (e.base + 80#64) s.sp ::
           evLoad (e.base + 84#64) s.sp (e.base + 172#64 + BitVec.ofNat 64 (n3 % 64)) ::
           evStore (e.base + 88#64) s.sp (BitVec.ofNat 64 (a.out + written.length)) :: evs) := by
  intro n3
  let sex3 := n3 % 64
  have hload : e.prog.CodeLoaded s.mem := by
    rw [hmem]; exact runEnv_codeLoaded h written (by omega)
  have ⟨hsx_eq, hsx_lt⟩ := sextet3_bv b0 b1 b2
  let s1 := (s.writeReg64 (.gpr 10) (BitVec.ofNat 64 sex3)).advancePC
  have heval20 : e.prog.evalInst i50 s = s1 := by
    simp only [i50, evalInst_and32_63, hw9, hsx_eq, s1]; dsimp only [sex3]
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * 21) := by
    dsimp only [s1]; rw [adv_pc, wr64_pc, hpc]; exact pc_step4 e.base 20
  have hs1_mem : e.prog.CodeLoaded s1.mem := by
    dsimp only [s1]; rw [adv_mem, wr64_mem]; exact hload
  have hs1_sp : s1.sp = s.sp := rfl
  have hs1_x13 : s1.readReg64 (.gpr 13) = e.base + 172#64 :=
    (writeReg64_readReg64_gpr_ne s 10#5 13#5 (by decide) _).trans hx13
  have hs1_x10 : s1.readReg64 (.gpr 10) = BitVec.ofNat 64 sex3 :=
    writeReg64_readReg64_gpr_same s 10#5 (by decide) _
  have hs1_x2 : s1.readReg64 (.gpr 2) = BitVec.ofNat 64 (a.out + written.length) :=
    (writeReg64_readReg64_gpr_ne s 10#5 2#5 (by decide) _).trans hx2
  have hs1_pres : PreservesRegs s s1 := preservesRegs_adv_writeReg64 10#5 _ (by decide)
  have halpha := read_alpha_at hload h.hfix.2.2.2.2.1 hsx_lt
  rw [h.hfix.2.2.2.1] at halpha
  have hadd13 : s1.readReg64 (.gpr 13) + s1.readReg64 (.gpr 10) =
      e.base + BitVec.ofNat 64 (172 + sex3) := by
    rw [hs1_x13, hs1_x10, BitVec.add_assoc, bv_172_add]
  have hread_alpha : s1.mem.canRead (s1.readReg64 (.gpr 13) + s1.readReg64 (.gpr 10)) 1 = true := by
    rw [adv_mem, wr64_mem, hadd13]; exact halpha.2
  have hbyte_alpha : s1.mem.read8 (s1.readReg64 (.gpr 13) + s1.readReg64 (.gpr 10)) =
      (sextetByte sex3).toBitVec := by
    rw [adv_mem, wr64_mem, hadd13, halpha.1, sextetByte_eq_alphabet_nat sex3 hsx_lt]
  let outByte := (sextetByte sex3).toBitVec
  let s2 := (s1.writeReg64 (.gpr 10) (outByte.zeroExtend 64)).advancePC
  have heval21 : e.prog.evalInst i54 s1 = s2 := by
    simp only [i54]; rw [evalInst_ldr_b8_regoff _ _ _ _ _ hread_alpha, hbyte_alpha]
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * 22) := by
    dsimp only [s2]; rw [adv_pc, wr64_pc, hs1_pc]; exact pc_step4 e.base 21
  have hs2_mem : e.prog.CodeLoaded s2.mem := by
    dsimp only [s2]; rw [adv_mem, wr64_mem]; exact hs1_mem
  have hs2_sp : s2.sp = s.sp := rfl
  have hs2_x10 : s2.readReg64 (.gpr 10) = outByte.zeroExtend 64 :=
    writeReg64_readReg64_gpr_same s1 10#5 (by decide) _
  have hs2_x2 : s2.readReg64 (.gpr 2) = BitVec.ofNat 64 (a.out + written.length) :=
    (writeReg64_readReg64_gpr_ne s1 10#5 2#5 (by decide) _).trans hs1_x2
  have hs2_pres : PreservesRegs s s2 :=
    preservesRegs_trans hs1_pres (preservesRegs_adv_writeReg64 10#5 _ (by decide))
  have hwrite2 : s2.mem.canWrite (s2.readReg64 (.gpr 2)) 1 = true := by
    rw [adv_mem, wr64_mem, adv_mem, wr64_mem, hmem, hs2_x2]
    exact runEnv_canWrite_out h written written.length hwlen
  let s3 := ((s2.setMem (s2.mem.write8 (BitVec.ofNat 64 (a.out + written.length)) outByte)).writeReg64
    (.gpr 2) (BitVec.ofNat 64 (a.out + (written.length + 1)))).advancePC
  have heval22 : e.prog.evalInst i58 s2 = s3 := by
    simp only [i58]
    rw [evalInst_str_b8_post _ _ _ _ hwrite2, hs2_x2, hs2_x10, bv_zeroExtend64_truncate8]
    simp only [s3]; congr 3; exact bv_addr_add a.out written.length 1
  have hs3_pres : PreservesRegs s s3 :=
    preservesRegs_trans hs2_pres (preservesRegs_adv_setMem_writeReg64 _ 2#5 _ (by decide))
  have hev20 : mkEvent i50 s = evNoAccess (e.base + 80#64) s.sp := by
    simp only [mkEvent, i50, dataAccesses, evNoAccess, hpc]
  have hev21 : mkEvent i54 s1 =
      evLoad (e.base + 84#64) s.sp (e.base + 172#64 + BitVec.ofNat 64 sex3) := by
    simp only [mkEvent, i54, dataAccesses, Arm64.evalAddrMode, Arm64.extendVal, BitVec.shiftLeft_zero,
      Arm64.MemWidth.bytes, evLoad, hs1_pc, hs1_sp, hs1_x13, hs1_x10]
  have hev22 : mkEvent i58 s2 =
      evStore (e.base + 88#64) s.sp (BitVec.ofNat 64 (a.out + written.length)) := by
    simp only [mkEvent, i58, dataAccesses, Arm64.evalAddrMode, Arm64.MemWidth.bytes, evStore,
      hs2_pc, hs2_sp, hs2_x2]
  refine ⟨s3, hrun, ?_, ?_, rfl,
    (writeReg64_readReg64_gpr_ne _ 2#5 0#5 (by decide) _).trans
      ((writeReg64_readReg64_gpr_ne s1 10#5 0#5 (by decide) _).trans
        (writeReg64_readReg64_gpr_ne s 10#5 0#5 (by decide) _)),
    (writeReg64_readReg64_gpr_ne _ 2#5 1#5 (by decide) _).trans
      ((writeReg64_readReg64_gpr_ne s1 10#5 1#5 (by decide) _).trans
        (writeReg64_readReg64_gpr_ne s 10#5 1#5 (by decide) _)),
    writeReg64_readReg64_gpr_same _ 2#5 (by decide) _,
    (writeReg64_readReg64_gpr_ne _ 2#5 13#5 (by decide) _).trans
      ((writeReg64_readReg64_gpr_ne s1 10#5 13#5 (by decide) _).trans hs1_x13),
    hs3_pres, ?_⟩
  · dsimp only [s3]; rw [adv_pc, wr64_pc, setMem_pc, hs2_pc]; exact pc_step4 e.base 22
  · dsimp only [s3]; rw [adv_mem, wr64_mem, setMem_mem, adv_mem, wr64_mem, adv_mem, wr64_mem, hmem]
    rw [mem_writeBytes_append, show Arm64.Memory.writeBytes _ _ [outByte] =
      Arm64.Memory.write8 _ _ outByte from rfl, bv_addr_add0 a.out written.length]
  · intro t evs hrest
    refine step_at h.hfix hload hrun 20 (by omega) hpc rfl rfl heval20 hev20 ?_
    refine step_at h.hfix hs1_mem hrun 21 (by omega) hs1_pc rfl rfl heval21 hev21 ?_
    exact step_at h.hfix hs2_mem hrun 22 (by omega) hs2_pc rfl rfl heval22 hev22 hrest

/-! ## Header check & Loop body -/

private theorem exec_header_continue {e m a} (h : RunEnv e m a)
    {s : Arm64.State} {rem : Nat} {written : List (BitVec 8)}
    (hrun : s.status = .Running)
    (hpc : s.pc = e.base + 8#64)
    (hmem : s.mem = e.state.mem.writeBytes (BitVec.ofNat 64 a.out) written)
    (hwlen : written.length ≤ encodedLen a.n)
    (hrem : 3 ≤ rem) (hrem_lt : rem < 2 ^ 64)
    (hx1 : s.readReg64 (.gpr 1) = BitVec.ofNat 64 rem) :
    ∃ s4 : Arm64.State,
      s4.status = .Running ∧
      s4.pc = e.base + 16#64 ∧
      s4.mem = s.mem ∧
      s4.sp = s.sp ∧
      s4.readReg64 (.gpr 0) = s.readReg64 (.gpr 0) ∧
      s4.readReg64 (.gpr 1) = BitVec.ofNat 64 rem ∧
      s4.readReg64 (.gpr 2) = s.readReg64 (.gpr 2) ∧
      s4.readReg64 (.gpr 13) = s.readReg64 (.gpr 13) ∧
      PreservesRegs s s4 ∧
      ∀ t evs, DWalk e.prog mkEvent 0 s4 t evs →
        DWalk e.prog mkEvent 0 s t
          (evNoAccess (e.base + 8#64) s.sp :: evNoAccess (e.base + 12#64) s.sp :: evs) := by
  have hload : e.prog.CodeLoaded s.mem := by
    rw [hmem]; exact runEnv_codeLoaded h written hwlen
  let ps2 := (AddWithCarry64 (BitVec.ofNat 64 rem) (~~~3#64) true).2
  have hps2_c : ps2.c = true := by
    simp only [ps2, addWithCarry64_sub_c, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hrem_lt, show (3#64 : BitVec 64).toNat = 3 from rfl]
    exact decide_eq_true hrem
  let s3 := (s.setPState ps2).advancePC
  have heval2 : e.prog.evalInst i08 s = s3 := by
    simp only [i08, evalInst_subs64_xzr_imm, hx1]; rfl
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * 3) := by
    dsimp only [s3]; rw [adv_pc, setPS_pc, hpc]; exact pc_step4 e.base 2
  have hs3_mem : e.prog.CodeLoaded s3.mem := by
    dsimp only [s3]; rw [adv_mem, setPS_mem]; exact hload
  have hs3_sp : s3.sp = s.sp := rfl
  have hs3_pres : PreservesRegs s s3 := preservesRegs_adv_setPState s ps2
  let s4 := s3.advancePC
  have heval3 : e.prog.evalInst i0c s3 = s4 := by
    simp only [i0c, evalInst_bCond_cc]
    have hc : s3.pstate.c = true := hps2_c
    simp [hc, s4]
  have hs4_pres : PreservesRegs s s4 := preservesRegs_trans hs3_pres (preservesRegs_adv s3)
  have hev2 : mkEvent i08 s = evNoAccess (e.base + 8#64) s.sp := by
    simp only [mkEvent, i08, dataAccesses, evNoAccess, hpc]
  have hev3 : mkEvent i0c s3 = evNoAccess (e.base + 12#64) s.sp := by
    simp only [mkEvent, i0c, dataAccesses, evNoAccess, hs3_pc, hs3_sp]
  refine ⟨s4, hrun, by dsimp only [s4]; rw [adv_pc, hs3_pc]; exact pc_step4 e.base 3,
    rfl, rfl, rfl, hx1, rfl, rfl, hs4_pres, ?_⟩
  intro t evs hrest
  refine step_at h.hfix hload hrun 2 (by omega) hpc rfl rfl heval2 hev2 ?_
  exact step_at h.hfix hs3_mem hrun 3 (by omega) hs3_pc rfl rfl heval3 hev3 hrest

private theorem exec_header_exit {e m a} (h : RunEnv e m a)
    {s : Arm64.State} {rem : Nat} {written : List (BitVec 8)}
    (hrun : s.status = .Running)
    (hpc : s.pc = e.base + 8#64)
    (hmem : s.mem = e.state.mem.writeBytes (BitVec.ofNat 64 a.out) written)
    (hwlen : written.length ≤ encodedLen a.n)
    (hrem : rem < 3)
    (hx1 : s.readReg64 (.gpr 1) = BitVec.ofNat 64 rem) :
    ∃ s4 : Arm64.State,
      s4.status = .Running ∧
      s4.pc = e.base + 96#64 ∧
      s4.mem = s.mem ∧
      s4.sp = s.sp ∧
      s4.readReg64 (.gpr 0) = s.readReg64 (.gpr 0) ∧
      s4.readReg64 (.gpr 1) = BitVec.ofNat 64 rem ∧
      s4.readReg64 (.gpr 2) = s.readReg64 (.gpr 2) ∧
      s4.readReg64 (.gpr 13) = s.readReg64 (.gpr 13) ∧
      PreservesRegs s s4 ∧
      ∀ t evs, DWalk e.prog mkEvent 0 s4 t evs →
        DWalk e.prog mkEvent 0 s t
          (evNoAccess (e.base + 8#64) s.sp :: evNoAccess (e.base + 12#64) s.sp :: evs) := by
  have hload : e.prog.CodeLoaded s.mem := by
    rw [hmem]; exact runEnv_codeLoaded h written hwlen
  let ps2 := (AddWithCarry64 (BitVec.ofNat 64 rem) (~~~3#64) true).2
  have hps2_c : ps2.c = false := by
    simp only [ps2, addWithCarry64_sub_c, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : rem < 2 ^ 64),
      show (3#64 : BitVec 64).toNat = 3 from rfl]
    exact decide_eq_false (by omega)
  let s3 := (s.setPState ps2).advancePC
  have heval2 : e.prog.evalInst i08 s = s3 := by
    simp only [i08, evalInst_subs64_xzr_imm, hx1]; rfl
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * 3) := by
    dsimp only [s3]; rw [adv_pc, setPS_pc, hpc]; exact pc_step4 e.base 2
  have hs3_mem : e.prog.CodeLoaded s3.mem := by
    dsimp only [s3]; rw [adv_mem, setPS_mem]; exact hload
  have hs3_sp : s3.sp = s.sp := rfl
  have hs3_pres : PreservesRegs s s3 := preservesRegs_adv_setPState s ps2
  let s4 := s3.setPC (e.base + 96#64)
  have heval3 : e.prog.evalInst i0c s3 = s4 := by
    simp only [i0c, evalInst_bCond_cc]
    have hc : s3.pstate.c = false := hps2_c
    simp only [hc, Bool.not_false, ↓reduceIte, hs3_pc, s4]
    rw [BitVec.add_assoc]; rfl
  have hs4_pres : PreservesRegs s s4 := preservesRegs_trans hs3_pres (preservesRegs_setPC s3 _)
  have hev2 : mkEvent i08 s = evNoAccess (e.base + 8#64) s.sp := by
    simp only [mkEvent, i08, dataAccesses, evNoAccess, hpc]
  have hev3 : mkEvent i0c s3 = evNoAccess (e.base + 12#64) s.sp := by
    simp only [mkEvent, i0c, dataAccesses, evNoAccess, hs3_pc, hs3_sp]
  refine ⟨s4, hrun, rfl, rfl, rfl, rfl, hx1, rfl, rfl, hs4_pres, ?_⟩
  intro t evs hrest
  refine step_at h.hfix hload hrun 2 (by omega) hpc rfl rfl heval2 hev2 ?_
  exact step_at h.hfix hs3_mem hrun 3 (by omega) hs3_pc rfl rfl heval3 hev3 hrest

private theorem exec_load_b01 {e m a} (h : RunEnv e m a)
    {s : Arm64.State} {off rem : Nat} {written : List (BitVec 8)}
    (hrun : s.status = .Running)
    (hpc : s.pc = e.base + 16#64)
    (hmem : s.mem = e.state.mem.writeBytes (BitVec.ofNat 64 a.out) written)
    (hwlen : written.length ≤ encodedLen a.n)
    (hrem : 3 ≤ rem) (hoff_n : off + rem = a.n)
    (hx0 : s.readReg64 (.gpr 0) = BitVec.ofNat 64 (a.bytes + off))
    (hx1 : s.readReg64 (.gpr 1) = BitVec.ofNat 64 rem)
    (hx2 : s.readReg64 (.gpr 2) = BitVec.ofNat 64 (a.out + written.length))
    (hx13 : s.readReg64 (.gpr 13) = e.base + 172#64) :
    let x0 := BitVec.ofNat 64 (a.bytes + off)
    let b0 := m (BitVec.ofNat 64 (a.bytes + off))
    let b1 := m (BitVec.ofNat 64 (a.bytes + off + 1))
    ∃ s6 : Arm64.State,
      s6.status = .Running ∧
      s6.pc = e.base + BitVec.ofNat 64 (4 * 6) ∧
      s6.mem = s.mem ∧
      s6.sp = s.sp ∧
      s6.readReg64 (.gpr 0) = x0 ∧
      s6.readReg64 (.gpr 1) = BitVec.ofNat 64 rem ∧
      s6.readReg64 (.gpr 2) = BitVec.ofNat 64 (a.out + written.length) ∧
      s6.readReg64 (.gpr 9) = b0.zeroExtend 64 ∧
      s6.readReg64 (.gpr 10) = b1.zeroExtend 64 ∧
      s6.readReg64 (.gpr 13) = e.base + 172#64 ∧
      PreservesRegs s s6 ∧
      ∀ t evs, DWalk e.prog mkEvent 0 s6 t evs →
        DWalk e.prog mkEvent 0 s t
          (evLoad (e.base + 16#64) s.sp (x0 + 0#64) ::
           evLoad (e.base + 20#64) s.sp (x0 + 1#64) :: evs) := by
  intro x0 b0 b1
  have hload : e.prog.CodeLoaded s.mem := by
    rw [hmem]; exact runEnv_codeLoaded h written hwlen
  have hr0 := runEnv_read8_src h written hwlen off (by omega)
  have hr1 := runEnv_read8_src h written hwlen (off + 1) (by omega)
  -- Step 4: ldrb w9, [x0]
  have hread_b0 : s.mem.canRead (s.readReg64 (.gpr 0) + 0#64) 1 = true := by
    rw [hx0, BitVec.add_zero, hmem]; exact hr0.2
  have hval_b0 : s.mem.read8 (s.readReg64 (.gpr 0) + 0#64) = b0 := by
    rw [hx0, BitVec.add_zero, hmem]; exact hr0.1
  let s5 := (s.writeReg64 (.gpr 9) (b0.zeroExtend 64)).advancePC
  have heval4 : e.prog.evalInst i10 s = s5 := by
    simp only [i10]; rw [evalInst_ldr_b8_offset _ _ _ _ _ hread_b0, hval_b0]
  have hs5_run : s5.status = .Running := by dsimp only [s5]; rw [adv_status, wr64_status]; exact hrun
  have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * 5) := by
    dsimp only [s5]; rw [adv_pc, wr64_pc, hpc]; exact pc_step4 e.base 4
  have hs5_mem_eq : s5.mem = s.mem := by dsimp only [s5]; rw [adv_mem, wr64_mem]
  have hs5_mem : e.prog.CodeLoaded s5.mem := by rw [hs5_mem_eq]; exact hload
  have hs5_sp : s5.sp = s.sp := by dsimp only [s5]; rw [adv_sp, wr64_gpr_sp]
  have hs5_x0 : s5.readReg64 (.gpr 0) = x0 :=
    (writeReg64_readReg64_gpr_ne s 9#5 0#5 (by decide) _).trans hx0
  have hs5_x1 : s5.readReg64 (.gpr 1) = BitVec.ofNat 64 rem :=
    (writeReg64_readReg64_gpr_ne s 9#5 1#5 (by decide) _).trans hx1
  have hs5_x2 : s5.readReg64 (.gpr 2) = BitVec.ofNat 64 (a.out + written.length) :=
    (writeReg64_readReg64_gpr_ne s 9#5 2#5 (by decide) _).trans hx2
  have hs5_x13 : s5.readReg64 (.gpr 13) = e.base + 172#64 :=
    (writeReg64_readReg64_gpr_ne s 9#5 13#5 (by decide) _).trans hx13
  have hs5_x9 : s5.readReg64 (.gpr 9) = b0.zeroExtend 64 :=
    writeReg64_readReg64_gpr_same s 9#5 (by decide) _
  have hs5_pres : PreservesRegs s s5 := preservesRegs_adv_writeReg64 9#5 _ (by decide)
  -- Step 5: ldrb w10, [x0, #1]
  have hadd1 : s5.readReg64 (.gpr 0) + 1#64 = BitVec.ofNat 64 (a.bytes + (off + 1)) := by
    rw [hs5_x0]; exact bv_addr_add a.bytes off 1
  have hread_b1 : s5.mem.canRead (s5.readReg64 (.gpr 0) + 1#64) 1 = true := by
    rw [hs5_mem_eq, hadd1, hmem]; exact hr1.2
  have hval_b1 : s5.mem.read8 (s5.readReg64 (.gpr 0) + 1#64) = b1 := by
    rw [hs5_mem_eq, hadd1, hmem]; exact hr1.1
  let s6 := (s5.writeReg64 (.gpr 10) (b1.zeroExtend 64)).advancePC
  have heval5 : e.prog.evalInst i14 s5 = s6 := by
    simp only [i14]; rw [evalInst_ldr_b8_offset _ _ _ _ _ hread_b1, hval_b1]
  have hs6_run : s6.status = .Running := by dsimp only [s6]; rw [adv_status, wr64_status]; exact hs5_run
  have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * 6) := by
    dsimp only [s6]; rw [adv_pc, wr64_pc, hs5_pc]; exact pc_step4 e.base 5
  have hs6_mem_eq : s6.mem = s.mem := by dsimp only [s6]; rw [adv_mem, wr64_mem, hs5_mem_eq]
  have hs6_sp : s6.sp = s.sp := by dsimp only [s6]; rw [adv_sp, wr64_gpr_sp]; exact hs5_sp
  have hs6_pres : PreservesRegs s s6 :=
    preservesRegs_trans hs5_pres (preservesRegs_adv_writeReg64 10#5 _ (by decide))
  have hev4 : mkEvent i10 s = evLoad (e.base + 16#64) s.sp (x0 + 0#64) := by
    simp only [mkEvent, i10, dataAccesses, Arm64.evalAddrMode, Arm64.MemWidth.bytes, evLoad, hpc, hx0]
    dsimp only [x0]
  have hev5 : mkEvent i14 s5 = evLoad (e.base + 20#64) s.sp (x0 + 1#64) := by
    simp only [mkEvent, i14, dataAccesses, Arm64.evalAddrMode, Arm64.MemWidth.bytes, evLoad,
      hs5_pc, hs5_sp, hs5_x0]
  refine ⟨s6, hs6_run, hs6_pc, hs6_mem_eq, hs6_sp,
    (writeReg64_readReg64_gpr_ne s5 10#5 0#5 (by decide) _).trans hs5_x0,
    (writeReg64_readReg64_gpr_ne s5 10#5 1#5 (by decide) _).trans hs5_x1,
    (writeReg64_readReg64_gpr_ne s5 10#5 2#5 (by decide) _).trans hs5_x2,
    (writeReg64_readReg64_gpr_ne s5 10#5 9#5 (by decide) _).trans hs5_x9,
    writeReg64_readReg64_gpr_same s5 10#5 (by decide) _,
    (writeReg64_readReg64_gpr_ne s5 10#5 13#5 (by decide) _).trans hs5_x13,
    hs6_pres, ?_⟩
  intro t evs hrest
  refine step_at h.hfix hload hrun 4 (by omega) hpc rfl rfl heval4 hev4 ?_
  exact step_at h.hfix hs5_mem hs5_run 5 (by omega) hs5_pc rfl rfl heval5 hev5 hrest

private theorem exec_load_b2_adv {e m a} (h : RunEnv e m a)
    {s : Arm64.State} {off rem : Nat} {written : List (BitVec 8)}
    {b0 b1 : BitVec 8}
    (hrun : s.status = .Running)
    (hpc : s.pc = e.base + BitVec.ofNat 64 (4 * 6))
    (hmem : s.mem = e.state.mem.writeBytes (BitVec.ofNat 64 a.out) written)
    (hwlen : written.length ≤ encodedLen a.n)
    (hrem : 3 ≤ rem) (hoff_n : off + rem = a.n)
    (hx0 : s.readReg64 (.gpr 0) = BitVec.ofNat 64 (a.bytes + off))
    (hx1 : s.readReg64 (.gpr 1) = BitVec.ofNat 64 rem)
    (hx2 : s.readReg64 (.gpr 2) = BitVec.ofNat 64 (a.out + written.length))
    (hx9 : s.readReg64 (.gpr 9) = b0.zeroExtend 64)
    (hx10 : s.readReg64 (.gpr 10) = b1.zeroExtend 64)
    (hx13 : s.readReg64 (.gpr 13) = e.base + 172#64) :
    let x0 := BitVec.ofNat 64 (a.bytes + off)
    let b2 := m (BitVec.ofNat 64 (a.bytes + off + 2))
    ∃ s8 : Arm64.State,
      s8.status = .Running ∧
      s8.pc = e.base + BitVec.ofNat 64 (4 * 8) ∧
      s8.mem = s.mem ∧
      s8.sp = s.sp ∧
      s8.readReg64 (.gpr 0) = BitVec.ofNat 64 (a.bytes + (off + 3)) ∧
      s8.readReg64 (.gpr 1) = BitVec.ofNat 64 rem ∧
      s8.readReg64 (.gpr 2) = BitVec.ofNat 64 (a.out + written.length) ∧
      s8.readReg64 (.gpr 9) = b0.zeroExtend 64 ∧
      s8.readReg64 (.gpr 10) = b1.zeroExtend 64 ∧
      s8.readReg64 (.gpr 11) = b2.zeroExtend 64 ∧
      s8.readReg64 (.gpr 13) = e.base + 172#64 ∧
      PreservesRegs s s8 ∧
      ∀ t evs, DWalk e.prog mkEvent 0 s8 t evs →
        DWalk e.prog mkEvent 0 s t
          (evLoad (e.base + 24#64) s.sp (x0 + 2#64) ::
           evNoAccess (e.base + 28#64) s.sp :: evs) := by
  intro x0 b2
  have hload : e.prog.CodeLoaded s.mem := by
    rw [hmem]; exact runEnv_codeLoaded h written hwlen
  have hr2 := runEnv_read8_src h written hwlen (off + 2) (by omega)
  -- Step 6: ldrb w11, [x0, #2]
  have hadd2 : s.readReg64 (.gpr 0) + 2#64 = BitVec.ofNat 64 (a.bytes + (off + 2)) := by
    rw [hx0]; exact bv_addr_add a.bytes off 2
  have hread_b2 : s.mem.canRead (s.readReg64 (.gpr 0) + 2#64) 1 = true := by
    rw [hadd2, hmem]; exact hr2.2
  have hval_b2 : s.mem.read8 (s.readReg64 (.gpr 0) + 2#64) = b2 := by
    rw [hadd2, hmem]; exact hr2.1
  let s7 := (s.writeReg64 (.gpr 11) (b2.zeroExtend 64)).advancePC
  have heval6 : e.prog.evalInst i18 s = s7 := by
    simp only [i18]; rw [evalInst_ldr_b8_offset _ _ _ _ _ hread_b2, hval_b2]
  have hs7_run : s7.status = .Running := by dsimp only [s7]; rw [adv_status, wr64_status]; exact hrun
  have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (4 * 7) := by
    dsimp only [s7]; rw [adv_pc, wr64_pc, hpc]; exact pc_step4 e.base 6
  have hs7_mem_eq : s7.mem = s.mem := by dsimp only [s7]; rw [adv_mem, wr64_mem]
  have hs7_mem : e.prog.CodeLoaded s7.mem := by rw [hs7_mem_eq]; exact hload
  have hs7_sp : s7.sp = s.sp := by dsimp only [s7]; rw [adv_sp, wr64_gpr_sp]
  have hs7_x0 : s7.readReg64 (.gpr 0) = x0 :=
    (writeReg64_readReg64_gpr_ne s 11#5 0#5 (by decide) _).trans hx0
  have hs7_x1 : s7.readReg64 (.gpr 1) = BitVec.ofNat 64 rem :=
    (writeReg64_readReg64_gpr_ne s 11#5 1#5 (by decide) _).trans hx1
  have hs7_x2 : s7.readReg64 (.gpr 2) = BitVec.ofNat 64 (a.out + written.length) :=
    (writeReg64_readReg64_gpr_ne s 11#5 2#5 (by decide) _).trans hx2
  have hs7_x13 : s7.readReg64 (.gpr 13) = e.base + 172#64 :=
    (writeReg64_readReg64_gpr_ne s 11#5 13#5 (by decide) _).trans hx13
  have hs7_x9 : s7.readReg64 (.gpr 9) = b0.zeroExtend 64 :=
    (writeReg64_readReg64_gpr_ne s 11#5 9#5 (by decide) _).trans hx9
  have hs7_x10 : s7.readReg64 (.gpr 10) = b1.zeroExtend 64 :=
    (writeReg64_readReg64_gpr_ne s 11#5 10#5 (by decide) _).trans hx10
  have hs7_x11 : s7.readReg64 (.gpr 11) = b2.zeroExtend 64 :=
    writeReg64_readReg64_gpr_same s 11#5 (by decide) _
  have hs7_pres : PreservesRegs s s7 := preservesRegs_adv_writeReg64 11#5 _ (by decide)
  -- Step 7: add x0, x0, #3
  let s8 := (s7.writeReg64 (.gpr 0) (BitVec.ofNat 64 (a.bytes + (off + 3)))).advancePC
  have heval7 : e.prog.evalInst i1c s7 = s8 := by
    simp only [i1c, evalInst_add64_imm, hs7_x0, s8]
    dsimp only [x0]; rw [show (3#12 : BitVec 12).zeroExtend 64 = 3#64 from rfl, bv_addr_add a.bytes off 3]
  have hs8_run : s8.status = .Running := by dsimp only [s8]; rw [adv_status, wr64_status]; exact hs7_run
  have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 (4 * 8) := by
    dsimp only [s8]; rw [adv_pc, wr64_pc, hs7_pc]; exact pc_step4 e.base 7
  have hs8_mem_eq : s8.mem = s.mem := by dsimp only [s8]; rw [adv_mem, wr64_mem, hs7_mem_eq]
  have hs8_sp : s8.sp = s.sp := by dsimp only [s8]; rw [adv_sp, wr64_gpr_sp]; exact hs7_sp
  have hs8_pres : PreservesRegs s s8 :=
    preservesRegs_trans hs7_pres (preservesRegs_adv_writeReg64 0#5 _ (by decide))
  have hev6 : mkEvent i18 s = evLoad (e.base + 24#64) s.sp (x0 + 2#64) := by
    simp only [mkEvent, i18, dataAccesses, Arm64.evalAddrMode, Arm64.MemWidth.bytes, evLoad, hpc, hx0]
    dsimp only [x0]
  have hev7 : mkEvent i1c s7 = evNoAccess (e.base + 28#64) s.sp := by
    simp only [mkEvent, i1c, dataAccesses, evNoAccess, hs7_pc, hs7_sp]
  refine ⟨s8, hs8_run, hs8_pc, hs8_mem_eq, hs8_sp,
    writeReg64_readReg64_gpr_same s7 0#5 (by decide) _,
    (writeReg64_readReg64_gpr_ne s7 0#5 1#5 (by decide) _).trans hs7_x1,
    (writeReg64_readReg64_gpr_ne s7 0#5 2#5 (by decide) _).trans hs7_x2,
    (writeReg64_readReg64_gpr_ne s7 0#5 9#5 (by decide) _).trans hs7_x9,
    (writeReg64_readReg64_gpr_ne s7 0#5 10#5 (by decide) _).trans hs7_x10,
    (writeReg64_readReg64_gpr_ne s7 0#5 11#5 (by decide) _).trans hs7_x11,
    (writeReg64_readReg64_gpr_ne s7 0#5 13#5 (by decide) _).trans hs7_x13,
    hs8_pres, ?_⟩
  intro t evs hrest
  refine step_at h.hfix hload hrun 6 (by omega) hpc rfl rfl heval6 hev6 ?_
  exact step_at h.hfix hs7_mem hs7_run 7 (by omega) hs7_pc rfl rfl heval7 hev7 hrest

private theorem exec_load3 {e m a} (h : RunEnv e m a)
    {s : Arm64.State} {off rem : Nat} {written : List (BitVec 8)}
    (hrun : s.status = .Running)
    (hpc : s.pc = e.base + 16#64)
    (hmem : s.mem = e.state.mem.writeBytes (BitVec.ofNat 64 a.out) written)
    (hwlen : written.length ≤ encodedLen a.n)
    (hrem : 3 ≤ rem) (hoff_n : off + rem = a.n)
    (hx0 : s.readReg64 (.gpr 0) = BitVec.ofNat 64 (a.bytes + off))
    (hx1 : s.readReg64 (.gpr 1) = BitVec.ofNat 64 rem)
    (hx2 : s.readReg64 (.gpr 2) = BitVec.ofNat 64 (a.out + written.length))
    (hx13 : s.readReg64 (.gpr 13) = e.base + 172#64) :
    let x0 := BitVec.ofNat 64 (a.bytes + off)
    let b0 := m (BitVec.ofNat 64 (a.bytes + off))
    let b1 := m (BitVec.ofNat 64 (a.bytes + off + 1))
    let b2 := m (BitVec.ofNat 64 (a.bytes + off + 2))
    ∃ s8 : Arm64.State,
      s8.status = .Running ∧
      s8.pc = e.base + BitVec.ofNat 64 (4 * 8) ∧
      s8.mem = s.mem ∧
      s8.sp = s.sp ∧
      s8.readReg64 (.gpr 0) = BitVec.ofNat 64 (a.bytes + (off + 3)) ∧
      s8.readReg64 (.gpr 1) = BitVec.ofNat 64 rem ∧
      s8.readReg64 (.gpr 2) = BitVec.ofNat 64 (a.out + written.length) ∧
      s8.readReg64 (.gpr 9) = b0.zeroExtend 64 ∧
      s8.readReg64 (.gpr 10) = b1.zeroExtend 64 ∧
      s8.readReg64 (.gpr 11) = b2.zeroExtend 64 ∧
      s8.readReg64 (.gpr 13) = e.base + 172#64 ∧
      PreservesRegs s s8 ∧
      ∀ t evs, DWalk e.prog mkEvent 0 s8 t evs →
        DWalk e.prog mkEvent 0 s t
          (evLoad (e.base + 16#64) s.sp (x0 + 0#64) ::
           evLoad (e.base + 20#64) s.sp (x0 + 1#64) ::
           evLoad (e.base + 24#64) s.sp (x0 + 2#64) ::
           evNoAccess (e.base + 28#64) s.sp :: evs) := by
  intro x0 b0 b1 b2
  obtain ⟨s6, hs6_run, hs6_pc, hs6_mem, hs6_sp, hs6_x0, hs6_x1, hs6_x2, hs6_x9, hs6_x10,
      hs6_x13, hpr6, hwrap6⟩ :=
    exec_load_b01 h hrun hpc hmem hwlen hrem hoff_n hx0 hx1 hx2 hx13
  obtain ⟨s8, hs8_run, hs8_pc, hs8_mem, hs8_sp, hs8_x0, hs8_x1, hs8_x2, hs8_x9, hs8_x10, hs8_x11,
      hs8_x13, hpr8, hwrap8⟩ :=
    exec_load_b2_adv h hs6_run hs6_pc (hs6_mem.trans hmem) hwlen hrem hoff_n hs6_x0 hs6_x1 hs6_x2
      hs6_x9 hs6_x10 hs6_x13
  refine ⟨s8, hs8_run, hs8_pc, hs8_mem.trans hs6_mem, hs8_sp.trans hs6_sp,
    hs8_x0, hs8_x1, hs8_x2, hs8_x9, hs8_x10, hs8_x11, hs8_x13, preservesRegs_trans hpr6 hpr8, ?_⟩
  intro t evs hrest
  exact hwrap6 t _ (by rw [← hs6_sp]; exact hwrap8 t _ hrest)

private theorem exec_pack24 {e m a} (h : RunEnv e m a)
    {s : Arm64.State} {off rem : Nat} {written : List (BitVec 8)}
    {b0 b1 b2 : BitVec 8}
    (hrun : s.status = .Running)
    (hpc : s.pc = e.base + BitVec.ofNat 64 (4 * 8))
    (hmem : s.mem = e.state.mem.writeBytes (BitVec.ofNat 64 a.out) written)
    (hwlen : written.length ≤ encodedLen a.n)
    (hrem : 3 ≤ rem) (hrem_lt : rem < 2 ^ 64)
    (hx0 : s.readReg64 (.gpr 0) = BitVec.ofNat 64 (a.bytes + (off + 3)))
    (hx1 : s.readReg64 (.gpr 1) = BitVec.ofNat 64 rem)
    (hx2 : s.readReg64 (.gpr 2) = BitVec.ofNat 64 (a.out + written.length))
    (hx9 : s.readReg64 (.gpr 9) = b0.zeroExtend 64)
    (hx10 : s.readReg64 (.gpr 10) = b1.zeroExtend 64)
    (hx11 : s.readReg64 (.gpr 11) = b2.zeroExtend 64)
    (hx13 : s.readReg64 (.gpr 13) = e.base + 172#64) :
    ∃ s11 : Arm64.State,
      s11.status = .Running ∧
      s11.pc = e.base + 44#64 ∧
      s11.mem = s.mem ∧
      s11.sp = s.sp ∧
      s11.readReg64 (.gpr 0) = BitVec.ofNat 64 (a.bytes + (off + 3)) ∧
      s11.readReg64 (.gpr 1) = BitVec.ofNat 64 (rem - 3) ∧
      s11.readReg64 (.gpr 2) = BitVec.ofNat 64 (a.out + written.length) ∧
      s11.readReg64 (.gpr 13) = e.base + 172#64 ∧
      s11.readReg32 (.gpr 9) =
        ((b0.setWidth 32 <<< 16) ||| (b1.setWidth 32 <<< 8)) ||| b2.setWidth 32 ∧
      PreservesRegs s s11 ∧
      ∀ t evs, DWalk e.prog mkEvent 0 s11 t evs →
        DWalk e.prog mkEvent 0 s t
          (evNoAccess (e.base + 32#64) s.sp ::
           evNoAccess (e.base + 36#64) s.sp ::
           evNoAccess (e.base + 40#64) s.sp :: evs) := by
  have hload : e.prog.CodeLoaded s.mem := by
    rw [hmem]; exact runEnv_codeLoaded h written hwlen
  -- Step 8: sub x1, x1, #3
  let s9 := (s.writeReg64 (.gpr 1) (BitVec.ofNat 64 (rem - 3))).advancePC
  have heval8 : e.prog.evalInst i20 s = s9 := by
    simp only [i20, evalInst_sub64_imm, hx1, bv_sub3_eq rem hrem hrem_lt, s9]
  have hs9_run : s9.status = .Running := by dsimp only [s9]; rw [adv_status, wr64_status]; exact hrun
  have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 (4 * 9) := by
    dsimp only [s9]; rw [adv_pc, wr64_pc, hpc]; exact pc_step4 e.base 8
  have hs9_mem_eq : s9.mem = s.mem := by dsimp only [s9]; rw [adv_mem, wr64_mem]
  have hs9_mem : e.prog.CodeLoaded s9.mem := by rw [hs9_mem_eq]; exact hload
  have hs9_sp : s9.sp = s.sp := by dsimp only [s9]; rw [adv_sp, wr64_gpr_sp]
  have hs9_x0 : s9.readReg64 (.gpr 0) = BitVec.ofNat 64 (a.bytes + (off + 3)) :=
    (writeReg64_readReg64_gpr_ne s 1#5 0#5 (by decide) _).trans hx0
  have hs9_x1 : s9.readReg64 (.gpr 1) = BitVec.ofNat 64 (rem - 3) :=
    writeReg64_readReg64_gpr_same s 1#5 (by decide) _
  have hs9_x2 : s9.readReg64 (.gpr 2) = BitVec.ofNat 64 (a.out + written.length) :=
    (writeReg64_readReg64_gpr_ne s 1#5 2#5 (by decide) _).trans hx2
  have hs9_x13 : s9.readReg64 (.gpr 13) = e.base + 172#64 :=
    (writeReg64_readReg64_gpr_ne s 1#5 13#5 (by decide) _).trans hx13
  have hs9_w9 : s9.readReg32 (.gpr 9) = b0.zeroExtend 32 := by
    have h9 : s9.readReg64 (.gpr 9) = b0.zeroExtend 64 :=
      (writeReg64_readReg64_gpr_ne s 1#5 9#5 (by decide) _).trans hx9
    simp only [Arm64.State.readReg32, h9, bv_zeroExtend8_32_truncate]
  have hs9_w10 : s9.readReg32 (.gpr 10) = b1.zeroExtend 32 := by
    have h10 : s9.readReg64 (.gpr 10) = b1.zeroExtend 64 :=
      (writeReg64_readReg64_gpr_ne s 1#5 10#5 (by decide) _).trans hx10
    simp only [Arm64.State.readReg32, h10, bv_zeroExtend8_32_truncate]
  have hs9_w11 : s9.readReg32 (.gpr 11) = b2.zeroExtend 32 := by
    have h11 : s9.readReg64 (.gpr 11) = b2.zeroExtend 64 :=
      (writeReg64_readReg64_gpr_ne s 1#5 11#5 (by decide) _).trans hx11
    simp only [Arm64.State.readReg32, h11, bv_zeroExtend8_32_truncate]
  have hs9_pres : PreservesRegs s s9 := preservesRegs_adv_writeReg64 1#5 _ (by decide)
  -- Step 9: orr w9, w11, w9, lsl #16
  let w9a : BitVec 32 := b2.zeroExtend 32 ||| (b0.zeroExtend 32 <<< 16)
  let s10 := (s9.writeReg64 (.gpr 9) (w9a.zeroExtend 64)).advancePC
  have heval9 : e.prog.evalInst i24 s9 = s10 := by
    simp only [i24, evalInst_orr32_lsl, hs9_w11, hs9_w9, show 16 % 32 = 16 from rfl, s10, w9a]
  have hs10_run : s10.status = .Running := by dsimp only [s10]; rw [adv_status, wr64_status]; exact hs9_run
  have hs10_pc : s10.pc = e.base + BitVec.ofNat 64 (4 * 10) := by
    dsimp only [s10]; rw [adv_pc, wr64_pc, hs9_pc]; exact pc_step4 e.base 9
  have hs10_mem_eq : s10.mem = s9.mem := by dsimp only [s10]; rw [adv_mem, wr64_mem]
  have hs10_mem : e.prog.CodeLoaded s10.mem := by rw [hs10_mem_eq]; exact hs9_mem
  have hs10_sp : s10.sp = s.sp := by dsimp only [s10]; rw [adv_sp, wr64_gpr_sp]; exact hs9_sp
  have hs10_x0 : s10.readReg64 (.gpr 0) = BitVec.ofNat 64 (a.bytes + (off + 3)) :=
    (writeReg64_readReg64_gpr_ne s9 9#5 0#5 (by decide) _).trans hs9_x0
  have hs10_x1 : s10.readReg64 (.gpr 1) = BitVec.ofNat 64 (rem - 3) :=
    (writeReg64_readReg64_gpr_ne s9 9#5 1#5 (by decide) _).trans hs9_x1
  have hs10_x2 : s10.readReg64 (.gpr 2) = BitVec.ofNat 64 (a.out + written.length) :=
    (writeReg64_readReg64_gpr_ne s9 9#5 2#5 (by decide) _).trans hs9_x2
  have hs10_x13 : s10.readReg64 (.gpr 13) = e.base + 172#64 :=
    (writeReg64_readReg64_gpr_ne s9 9#5 13#5 (by decide) _).trans hs9_x13
  have hs10_w9 : s10.readReg32 (.gpr 9) = w9a := by
    change (s10.readReg64 (.gpr 9)).truncate 32 = w9a
    rw [show s10.readReg64 (.gpr 9) = w9a.zeroExtend 64 from
      writeReg64_readReg64_gpr_same s9 9#5 (by decide) _, bv_zeroExtend32_64_truncate]
  have hs10_w10 : s10.readReg32 (.gpr 10) = b1.zeroExtend 32 := by
    change (s10.readReg64 (.gpr 10)).truncate 32 = b1.zeroExtend 32
    rw [show s10.readReg64 (.gpr 10) = s9.readReg64 (.gpr 10) from
      writeReg64_readReg64_gpr_ne s9 9#5 10#5 (by decide) _]
    exact hs9_w10
  have hs10_pres : PreservesRegs s s10 :=
    preservesRegs_trans hs9_pres (preservesRegs_adv_writeReg64 9#5 _ (by decide))
  -- Step 10: orr w9, w9, w10, lsl #8
  let w24 : BitVec 32 := ((b0.setWidth 32 <<< 16) ||| (b1.setWidth 32 <<< 8)) ||| b2.setWidth 32
  let s11 := (s10.writeReg64 (.gpr 9) (w24.zeroExtend 64)).advancePC
  have heval10 : e.prog.evalInst i28 s10 = s11 := by
    simp only [i28, evalInst_orr32_lsl, hs10_w9, hs10_w10, show 8 % 32 = 8 from rfl]
    rw [show w9a ||| (b1.zeroExtend 32 <<< 8) = w24 from pack24_rearrange b0 b1 b2]
  have hs11_run : s11.status = .Running := by dsimp only [s11]; rw [adv_status, wr64_status]; exact hs10_run
  have hs11_pc : s11.pc = e.base + 44#64 := by
    dsimp only [s11]; rw [adv_pc, wr64_pc, hs10_pc]; exact pc_step4 e.base 10
  have hs11_mem_eq : s11.mem = s.mem := by
    dsimp only [s11]; rw [adv_mem, wr64_mem, hs10_mem_eq, hs9_mem_eq]
  have hs11_sp : s11.sp = s.sp := by dsimp only [s11]; rw [adv_sp, wr64_gpr_sp]; exact hs10_sp
  have hs11_w9 : s11.readReg32 (.gpr 9) = w24 := by
    change (s11.readReg64 (.gpr 9)).truncate 32 = w24
    rw [show s11.readReg64 (.gpr 9) = w24.zeroExtend 64 from
      writeReg64_readReg64_gpr_same s10 9#5 (by decide) _, bv_zeroExtend32_64_truncate]
  have hs11_pres : PreservesRegs s s11 :=
    preservesRegs_trans hs10_pres (preservesRegs_adv_writeReg64 9#5 _ (by decide))
  have hev8 : mkEvent i20 s = evNoAccess (e.base + 32#64) s.sp := by
    simp only [mkEvent, i20, dataAccesses, evNoAccess, hpc]
  have hev9 : mkEvent i24 s9 = evNoAccess (e.base + 36#64) s.sp := by
    simp only [mkEvent, i24, dataAccesses, evNoAccess, hs9_pc, hs9_sp]
  have hev10 : mkEvent i28 s10 = evNoAccess (e.base + 40#64) s.sp := by
    simp only [mkEvent, i28, dataAccesses, evNoAccess, hs10_pc, hs10_sp]
  refine ⟨s11, hs11_run, hs11_pc, hs11_mem_eq, hs11_sp,
    (writeReg64_readReg64_gpr_ne s10 9#5 0#5 (by decide) _).trans hs10_x0,
    (writeReg64_readReg64_gpr_ne s10 9#5 1#5 (by decide) _).trans hs10_x1,
    (writeReg64_readReg64_gpr_ne s10 9#5 2#5 (by decide) _).trans hs10_x2,
    (writeReg64_readReg64_gpr_ne s10 9#5 13#5 (by decide) _).trans hs10_x13,
    hs11_w9, hs11_pres, ?_⟩
  intro t evs hrest
  refine step_at h.hfix hload hrun 8 (by omega) hpc rfl rfl heval8 hev8 ?_
  refine step_at h.hfix hs9_mem hs9_run 9 (by omega) hs9_pc rfl rfl heval9 hev9 ?_
  exact step_at h.hfix hs10_mem hs10_run 10 (by omega) hs10_pc rfl rfl heval10 hev10 hrest

private theorem exec_load_pack24 {e m a} (h : RunEnv e m a)
    {s : Arm64.State} {off rem : Nat} {written : List (BitVec 8)}
    (hrun : s.status = .Running)
    (hpc : s.pc = e.base + 16#64)
    (hmem : s.mem = e.state.mem.writeBytes (BitVec.ofNat 64 a.out) written)
    (hwlen : written.length ≤ encodedLen a.n)
    (hrem : 3 ≤ rem) (hoff_n : off + rem = a.n)
    (hx0 : s.readReg64 (.gpr 0) = BitVec.ofNat 64 (a.bytes + off))
    (hx1 : s.readReg64 (.gpr 1) = BitVec.ofNat 64 rem)
    (hx2 : s.readReg64 (.gpr 2) = BitVec.ofNat 64 (a.out + written.length))
    (hx13 : s.readReg64 (.gpr 13) = e.base + 172#64) :
    let x0 := BitVec.ofNat 64 (a.bytes + off)
    let b0 := m (BitVec.ofNat 64 (a.bytes + off))
    let b1 := m (BitVec.ofNat 64 (a.bytes + off + 1))
    let b2 := m (BitVec.ofNat 64 (a.bytes + off + 2))
    ∃ s11 : Arm64.State,
      s11.status = .Running ∧
      s11.pc = e.base + 44#64 ∧
      s11.mem = s.mem ∧
      s11.sp = s.sp ∧
      s11.readReg64 (.gpr 0) = BitVec.ofNat 64 (a.bytes + (off + 3)) ∧
      s11.readReg64 (.gpr 1) = BitVec.ofNat 64 (rem - 3) ∧
      s11.readReg64 (.gpr 2) = BitVec.ofNat 64 (a.out + written.length) ∧
      s11.readReg64 (.gpr 13) = e.base + 172#64 ∧
      s11.readReg32 (.gpr 9) =
        ((b0.setWidth 32 <<< 16) ||| (b1.setWidth 32 <<< 8)) ||| b2.setWidth 32 ∧
      PreservesRegs s s11 ∧
      ∀ t evs, DWalk e.prog mkEvent 0 s11 t evs →
        DWalk e.prog mkEvent 0 s t
          (evLoad (e.base + 16#64) s.sp (x0 + 0#64) ::
           evLoad (e.base + 20#64) s.sp (x0 + 1#64) ::
           evLoad (e.base + 24#64) s.sp (x0 + 2#64) ::
           evNoAccess (e.base + 28#64) s.sp ::
           evNoAccess (e.base + 32#64) s.sp ::
           evNoAccess (e.base + 36#64) s.sp ::
           evNoAccess (e.base + 40#64) s.sp :: evs) := by
  intro x0 b0 b1 b2
  have hrem_lt : rem < 2 ^ 64 := by have := runEnv_n_lt h; omega
  obtain ⟨s8, hs8_run, hs8_pc, hs8_mem, hs8_sp, hs8_x0, hs8_x1, hs8_x2, hs8_x9, hs8_x10, hs8_x11,
      hs8_x13, hpr8, hwrap8⟩ :=
    exec_load3 h hrun hpc hmem hwlen hrem hoff_n hx0 hx1 hx2 hx13
  obtain ⟨s11, hs11_run, hs11_pc, hs11_mem, hs11_sp, hs11_x0, hs11_x1, hs11_x2, hs11_x13,
      hs11_w9, hpr11, hwrap11⟩ :=
    exec_pack24 h hs8_run hs8_pc (hs8_mem.trans hmem) hwlen hrem hrem_lt hs8_x0 hs8_x1 hs8_x2
      hs8_x9 hs8_x10 hs8_x11 hs8_x13
  refine ⟨s11, hs11_run, hs11_pc, hs11_mem.trans hs8_mem, hs11_sp.trans hs8_sp,
    hs11_x0, hs11_x1, hs11_x2, hs11_x13, hs11_w9, preservesRegs_trans hpr8 hpr11, ?_⟩
  intro t evs hrest
  have h1 := hwrap8 t _ (hwrap11 t _ hrest)
  rw [hs8_sp] at h1
  simpa only [List.cons_append, List.nil_append, x0] using h1

private theorem exec_body {e m a} (h : RunEnv e m a)
    {s : Arm64.State} {off rem : Nat} {written : List (BitVec 8)}
    (hrun : s.status = .Running)
    (hpc : s.pc = e.base + 8#64)
    (hmem : s.mem = e.state.mem.writeBytes (BitVec.ofNat 64 a.out) written)
    (hrem : 3 ≤ rem) (hoff_n : off + rem = a.n)
    (hwlen : written.length + 4 ≤ encodedLen a.n)
    (hx0 : s.readReg64 (.gpr 0) = BitVec.ofNat 64 (a.bytes + off))
    (hx1 : s.readReg64 (.gpr 1) = BitVec.ofNat 64 rem)
    (hx2 : s.readReg64 (.gpr 2) = BitVec.ofNat 64 (a.out + written.length))
    (hx13 : s.readReg64 (.gpr 13) = e.base + 172#64) :
    let b0 := (m (BitVec.ofNat 64 (a.bytes + off))).toNat
    let b1 := (m (BitVec.ofNat 64 (a.bytes + off + 1))).toNat
    let b2 := (m (BitVec.ofNat 64 (a.bytes + off + 2))).toNat
    let n3 := b0 * 2 ^ 16 + b1 * 2 ^ 8 + b2
    let seg := [(sextetByte (n3 / 2 ^ 18)).toBitVec,
                (sextetByte (n3 / 2 ^ 12 % 64)).toBitVec,
                (sextetByte (n3 / 2 ^ 6 % 64)).toBitVec,
                (sextetByte (n3 % 64)).toBitVec]
    ∃ s' : Arm64.State,
      s'.status = .Running ∧
      s'.pc = e.base + 8#64 ∧
      s'.mem = e.state.mem.writeBytes (BitVec.ofNat 64 a.out) (written ++ seg) ∧
      s'.sp = s.sp ∧
      s'.readReg64 (.gpr 0) = BitVec.ofNat 64 (a.bytes + (off + 3)) ∧
      s'.readReg64 (.gpr 1) = BitVec.ofNat 64 (rem - 3) ∧
      s'.readReg64 (.gpr 2) = BitVec.ofNat 64 (a.out + (written ++ seg).length) ∧
      s'.readReg64 (.gpr 13) = e.base + 172#64 ∧
      PreservesRegs s s' ∧
      ∀ t evs, DWalk e.prog mkEvent 0 s' t evs →
        DWalk e.prog mkEvent 0 s t (bodyEvents e.base s.sp m a.bytes off a.out written.length ++ evs) := by
  intro b0_nat b1_nat b2_nat n3 seg
  have hn_lt := runEnv_n_lt h
  let b0 := m (BitVec.ofNat 64 (a.bytes + off))
  let b1 := m (BitVec.ofNat 64 (a.bytes + off + 1))
  let b2 := m (BitVec.ofNat 64 (a.bytes + off + 2))
  let w24 : BitVec 32 := ((b0.setWidth 32 <<< 16) ||| (b1.setWidth 32 <<< 8)) ||| b2.setWidth 32
  have ⟨hsx0_eq, hsx0_lt⟩ := sextet0_bv b0 b1 b2
  have ⟨hsx1_eq, hsx1_lt⟩ := sextet1_bv b0 b1 b2
  have ⟨hsx2_eq, hsx2_lt⟩ := sextet2_bv b0 b1 b2
  obtain ⟨s4, hs4_run, hs4_pc, hs4_mem, hs4_sp, hs4_x0, hs4_x1, hs4_x2, hs4_x13, hpr4, hwrap4⟩ :=
    exec_header_continue h hrun hpc hmem (by omega) hrem (by omega) hx1
  obtain ⟨s11, hs11_run, hs11_pc, hs11_mem, hs11_sp, hs11_x0, hs11_x1, hs11_x2, hs11_x13,
      hs11_w9, hpr11, hwrap11⟩ :=
    exec_load_pack24 h hs4_run hs4_pc (hs4_mem.trans hmem) (by omega) hrem hoff_n
      (hs4_x0.trans hx0) hs4_x1 (hs4_x2.trans hx2) (hs4_x13.trans hx13)
  let sx0 := (sextetByte (n3 / 2 ^ 18)).toBitVec
  let sx1 := (sextetByte (n3 / 2 ^ 12 % 64)).toBitVec
  let sx2 := (sextetByte (n3 / 2 ^ 6 % 64)).toBitVec
  obtain ⟨s14, hs14_run, hs14_pc, hs14_mem, hs14_sp, hs14_x0, hs14_x1, hs14_x2, hs14_x9, hs14_x13,
      hpr14, hwrap14⟩ :=
    emit_sextet_ubfm h (idx0 := 11) (sextetIdx := n3 / 2 ^ 18) (by omega) rfl rfl rfl
      hs11_run hs11_pc (hs11_mem.trans (hs4_mem.trans hmem)) (by omega) hs11_x13 hs11_x2 hs11_w9
      (by rw [evalBitfield_ubfm32_18_31, hsx0_eq]) hsx0_lt
  have hs14_w9 : s14.readReg32 (.gpr 9) = w24 := by
    simp only [Arm64.State.readReg32, hs14_x9]; exact hs11_w9
  have hs14_x2' : s14.readReg64 (.gpr 2) = BitVec.ofNat 64 (a.out + (written ++ [sx0]).length) := by
    rw [hs14_x2, list_len_add1]
  obtain ⟨s17, hs17_run, hs17_pc, hs17_mem, hs17_sp, hs17_x0, hs17_x1, hs17_x2, hs17_x9, hs17_x13,
      hpr17, hwrap17⟩ :=
    emit_sextet_ubfm h (idx0 := 14) (sextetIdx := n3 / 2 ^ 12 % 64) (by omega) rfl rfl rfl
      hs14_run hs14_pc hs14_mem (by rw [list_len_add1]; omega) hs14_x13 hs14_x2' hs14_w9
      (by rw [evalBitfield_ubfm32_12_17, hsx1_eq]) hsx1_lt
  have hs17_w9 : s17.readReg32 (.gpr 9) = w24 := by
    simp only [Arm64.State.readReg32, hs17_x9]; exact hs14_w9
  have hs17_x2' : s17.readReg64 (.gpr 2) = BitVec.ofNat 64 (a.out + (written ++ [sx0] ++ [sx1]).length) := by
    rw [hs17_x2]; simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_assoc]
  obtain ⟨s20, hs20_run, hs20_pc, hs20_mem, hs20_sp, hs20_x0, hs20_x1, hs20_x2, hs20_x9, hs20_x13,
      hpr20, hwrap20⟩ :=
    emit_sextet_ubfm h (idx0 := 17) (sextetIdx := n3 / 2 ^ 6 % 64) (by omega) rfl rfl rfl
      hs17_run hs17_pc hs17_mem (by rw [list_len_add1, list_len_add1]; omega) hs17_x13 hs17_x2' hs17_w9
      (by rw [evalBitfield_ubfm32_6_11, hsx2_eq]) hsx2_lt
  have hs20_w9 : s20.readReg32 (.gpr 9) = w24 := by
    simp only [Arm64.State.readReg32, hs20_x9]; exact hs17_w9
  have hs20_x2' : s20.readReg64 (.gpr 2) = BitVec.ofNat 64 (a.out + (written ++ [sx0] ++ [sx1] ++ [sx2]).length) := by
    rw [hs20_x2]; simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_assoc]
  obtain ⟨s23, hs23_run, hs23_pc, hs23_mem, hs23_sp, hs23_x0, hs23_x1, hs23_x2, hs23_x13,
      hpr23, hwrap23⟩ :=
    emit_sextet3 h hs20_run hs20_pc hs20_mem
      (by rw [list_len_add1, list_len_add1, list_len_add1]; omega) hs20_x13 hs20_x2' hs20_w9
  have hload23 : e.prog.CodeLoaded s23.mem := by
    rw [hs23_mem]; exact runEnv_codeLoaded h _
      (by rw [list_len_add1, list_len_add1, list_len_add1, list_len_add1]; omega)
  have hsp23 : s23.sp = s.sp := hs23_sp.trans (hs20_sp.trans (hs17_sp.trans (hs14_sp.trans (hs11_sp.trans hs4_sp))))
  let s24 := s23.setPC (e.base + 8#64)
  have heval23 : e.prog.evalInst i5c s23 = s24 := by
    rw [show i5c = .b 0xffffffffffffffac#64 from rfl, evalInst_b, hs23_pc,
      show (e.base + 92#64) + 0xffffffffffffffac#64 = e.base + 8#64 by rw [BitVec.add_assoc]; rfl]
  have hev23 : mkEvent i5c s23 = evNoAccess (e.base + 92#64) s.sp := by
    simp only [mkEvent, i5c, dataAccesses, evNoAccess, hs23_pc, hsp23]
  have hpr_all : PreservesRegs s s24 :=
    preservesRegs_trans hpr4
      (preservesRegs_trans hpr11
        (preservesRegs_trans hpr14
          (preservesRegs_trans hpr17
            (preservesRegs_trans hpr20
              (preservesRegs_trans hpr23 (preservesRegs_setPC s23 _))))))
  refine ⟨s24, hs23_run, rfl, ?_, hsp23,
    hs23_x0.trans (hs20_x0.trans (hs17_x0.trans (hs14_x0.trans hs11_x0))),
    hs23_x1.trans (hs20_x1.trans (hs17_x1.trans (hs14_x1.trans hs11_x1))),
    ?_, hs23_x13, hpr_all, ?_⟩
  · change s23.mem = _
    have hn3_eq : b0.toNat * 2 ^ 16 + b1.toNat * 2 ^ 8 + b2.toNat = n3 := rfl
    rw [hs23_mem, hn3_eq]
    simp only [seg, List.append_assoc, List.cons_append, List.nil_append]
  · change s23.readReg64 (.gpr 2) = _
    rw [hs23_x2, list_len_add1, list_len_add1, list_len_add1]
    simp only [List.length_append, List.length_cons, List.length_nil, seg, Nat.add_assoc]
  · intro t evs hrest
    have hwalk23 := step_at h.hfix hload23 hs23_run 23 (by omega) hs23_pc rfl rfl heval23 hev23 hrest
    have hwalk := hwrap4 t _ (hwrap11 t _ (hwrap14 t _ (hwrap17 t _ (hwrap20 t _ (hwrap23 t _ hwalk23)))))
    rw [hs20_sp, hs17_sp, hs14_sp, hs11_sp, hs4_sp] at hwalk
    simp only [List.length_append, List.length_cons, List.length_nil] at hwalk
    rw [show written.length + 1 + 1 = written.length + 2 from by omega,
        show written.length + 2 + 1 = written.length + 3 from by omega] at hwalk
    rw [← bv_addr_add a.out written.length 1,
        ← bv_addr_add a.out written.length 2,
        ← bv_addr_add a.out written.length 3] at hwalk
    rw [show BitVec.ofNat 64 (4 * 11) = 44#64 from rfl,
        show BitVec.ofNat 64 (4 * (11 + 1)) = 48#64 from rfl,
        show BitVec.ofNat 64 (4 * (11 + 2)) = 52#64 from rfl,
        show BitVec.ofNat 64 (4 * 14) = 56#64 from rfl,
        show BitVec.ofNat 64 (4 * (14 + 1)) = 60#64 from rfl,
        show BitVec.ofNat 64 (4 * (14 + 2)) = 64#64 from rfl,
        show BitVec.ofNat 64 (4 * 17) = 68#64 from rfl,
        show BitVec.ofNat 64 (4 * (17 + 1)) = 72#64 from rfl,
        show BitVec.ofNat 64 (4 * (17 + 2)) = 76#64 from rfl] at hwalk
    dsimp only [b0, b1, b2, b0_nat, b1_nat, b2_nat, n3] at hwalk
    dsimp only [bodyEvents]
    simp only [List.cons_append, List.nil_append]
    exact hwalk

/-! ## Return and tails -/

private theorem exec_ret {e m a} (h : RunEnv e m a)
    {s : Arm64.State} {written : List (BitVec 8)}
    (hrun : s.status = .Running)
    (hpc : s.pc = e.base + 168#64)
    (hmem : s.mem = e.state.mem.writeBytes (BitVec.ofNat 64 a.out) written)
    (hwlen : written.length ≤ encodedLen a.n)
    (hpres : PreservesRegs e.state s) :
    ∃ f : Arm64.State,
      DWalk e.prog mkEvent 0 s f [evNoAccess (e.base + 168#64) s.sp] ∧
      f.status = .Running ∧ f.pc = ret e ∧
      f.mem = s.mem ∧
      f.readReg64 (.gpr 2) = s.readReg64 (.gpr 2) ∧
      PreservesRegs e.state f := by
  refine ⟨s.setPC (e.state.readReg64 (.gpr 30)), ?_⟩
  have hload : e.prog.CodeLoaded s.mem := by
    rw [hmem]; exact runEnv_codeLoaded h written hwlen
  have hx30 : s.readReg64 (.gpr 30) = e.state.readReg64 (.gpr 30) :=
    hpres.2 30#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hfetch : e.prog.fetchMem s.mem s.pc = some ia8 :=
    fetch_step h.hfix hload 42 (by omega) hpc
  have heval : e.prog.evalInst ia8 s = s.setPC (e.state.readReg64 (.gpr 30)) := by
    simp only [ia8, evalInst_ret, hx30]
  have hev : mkEvent ia8 s = evNoAccess (e.base + 168#64) s.sp := by
    simp only [mkEvent, ia8, dataAccesses, evNoAccess, hpc]
  refine ⟨?_, hrun, rfl, rfl, rfl, preservesRegs_trans hpres (preservesRegs_setPC s _)⟩
  rw [← hev, ← heval]
  exact dwalk_last hrun hfetch rfl (by rw [heval]; exact hrun)

private theorem exec_tail0 {e m a} (h : RunEnv e m a)
    {s : Arm64.State} {off : Nat} {written : List (BitVec 8)}
    (hrun : s.status = .Running)
    (hpc : s.pc = e.base + 8#64)
    (hmem : s.mem = e.state.mem.writeBytes (BitVec.ofNat 64 a.out) written)
    (hwlen : written.length ≤ encodedLen a.n)
    (hx1 : s.readReg64 (.gpr 1) = 0#64)
    (hx2 : s.readReg64 (.gpr 2) = BitVec.ofNat 64 (a.out + written.length))
    (hpres : PreservesRegs e.state s) :
    ∃ f : Arm64.State,
      DWalk e.prog mkEvent 0 s f (tailEvents e.base s.sp m a.bytes off 0 a.out written.length) ∧
      f.status = .Running ∧ f.pc = ret e ∧
      f.mem = e.state.mem.writeBytes (BitVec.ofNat 64 a.out) written ∧
      f.readReg64 (.gpr 2) = BitVec.ofNat 64 (a.out + written.length) ∧
      PreservesRegs e.state f := by
  obtain ⟨s4, hs4_run, hs4_pc, hs4_mem, hs4_sp, _, hs4_x1, hs4_x2, _, hpr4, hwrap⟩ :=
    exec_header_exit h hrun hpc hmem hwlen (rem := 0) (by omega) hx1
  have hload4 : e.prog.CodeLoaded s4.mem := by
    rw [hs4_mem, hmem]; exact runEnv_codeLoaded h written hwlen
  let s5 := s4.setPC (e.base + 168#64)
  have heval24 : e.prog.evalInst i60 s4 = s5 := by
    simp only [i60, evalInst_cbz64, hs4_x1, beq_self_eq_true, ↓reduceIte, hs4_pc, s5]
    rw [BitVec.add_assoc]; rfl
  have hev24 : mkEvent i60 s4 = evNoAccess (e.base + 96#64) s.sp := by
    simp only [mkEvent, i60, dataAccesses, evNoAccess, hs4_pc, hs4_sp]
  have hs5_mem : s5.mem = e.state.mem.writeBytes (BitVec.ofNat 64 a.out) written :=
    hs4_mem.trans hmem
  have hs5_sp : s5.sp = s.sp := hs4_sp
  have hs5_x2 : s5.readReg64 (.gpr 2) = BitVec.ofNat 64 (a.out + written.length) :=
    hs4_x2.trans hx2
  have hs5_pres : PreservesRegs e.state s5 :=
    preservesRegs_trans hpres (preservesRegs_trans hpr4 (preservesRegs_setPC s4 _))
  obtain ⟨f, hf_walk, hf_run, hf_pc, hf_mem, hf_x2, hf_pres⟩ :=
    exec_ret h (s := s5) hs4_run rfl hs5_mem hwlen hs5_pres
  refine ⟨f, ?_, hf_run, hf_pc, hf_mem.trans hs5_mem, hf_x2.trans hs5_x2, hf_pres⟩
  dsimp only [tailEvents]
  simp only [↓reduceIte]
  apply hwrap
  refine step_at h.hfix hload4 hs4_run 24 (by omega) hs4_pc rfl rfl heval24 hev24 ?_
  rwa [hs5_sp] at hf_walk

private theorem exec_tail12_prefix {e m a} (h : RunEnv e m a)
    {s : Arm64.State} {off rem : Nat} {written : List (BitVec 8)}
    (hrun : s.status = .Running)
    (hpc : s.pc = e.base + 96#64)
    (hmem : s.mem = e.state.mem.writeBytes (BitVec.ofNat 64 a.out) written)
    (hwlen : written.length ≤ encodedLen a.n)
    (hrem12 : rem = 1 ∨ rem = 2) (hoff_n : off + rem = a.n)
    (hx0 : s.readReg64 (.gpr 0) = BitVec.ofNat 64 (a.bytes + off))
    (hx1 : s.readReg64 (.gpr 1) = BitVec.ofNat 64 rem)
    (_hx2 : s.readReg64 (.gpr 2) = BitVec.ofNat 64 (a.out + written.length))
    (hx13 : s.readReg64 (.gpr 13) = e.base + 172#64) :
    ∃ s4 : Arm64.State,
      s4.status = .Running ∧
      s4.pc = e.base + 112#64 ∧
      s4.mem = s.mem ∧
      s4.sp = s.sp ∧
      s4.pstate.c = decide (rem = 2) ∧
      s4.readReg64 (.gpr 0) = s.readReg64 (.gpr 0) ∧
      s4.readReg64 (.gpr 1) = BitVec.ofNat 64 rem ∧
      s4.readReg64 (.gpr 2) = s.readReg64 (.gpr 2) ∧
      s4.readReg64 (.gpr 13) = e.base + 172#64 ∧
      s4.readReg32 (.gpr 9) = (m (BitVec.ofNat 64 (a.bytes + off))).zeroExtend 32 <<< 16 ∧
      PreservesRegs s s4 ∧
      ∀ t evs, DWalk e.prog mkEvent 0 s4 t evs →
        DWalk e.prog mkEvent 0 s t
          (evNoAccess (e.base + 96#64) s.sp ::
           evLoad (e.base + 100#64) s.sp (BitVec.ofNat 64 (a.bytes + off) + 0#64) ::
           evNoAccess (e.base + 104#64) s.sp ::
           evNoAccess (e.base + 108#64) s.sp :: evs) := by
  have hload : e.prog.CodeLoaded s.mem := by
    rw [hmem]; exact runEnv_codeLoaded h written hwlen
  have hr0 := runEnv_read8_src h written hwlen off (by omega)
  let b0 := m (BitVec.ofNat 64 (a.bytes + off))
  -- idx 24 (`i60`)
  have hnz : (BitVec.ofNat 64 rem == 0#64) = false := by
    rcases hrem12 with rfl | rfl <;> decide
  let s1 := s.advancePC
  have heval24 : e.prog.evalInst i60 s = s1 := by
    simp only [i60, evalInst_cbz64, hx1, hnz, Bool.false_eq_true, ↓reduceIte, s1]
  have hs1_run : s1.status = .Running := by dsimp only [s1]; rw [adv_status]; exact hrun
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * 25) := by
    dsimp only [s1]; rw [adv_pc, hpc]; exact pc_step4 e.base 24
  have hs1_mem_eq : s1.mem = s.mem := by dsimp only [s1]; rw [adv_mem]
  have hs1_mem : e.prog.CodeLoaded s1.mem := by rw [hs1_mem_eq]; exact hload
  have hs1_sp : s1.sp = s.sp := by dsimp only [s1]; rw [adv_sp]
  have hs1_pres : PreservesRegs s s1 := preservesRegs_adv s
  -- idx 25 (`i64`)
  have hread_b0 : s1.mem.canRead (s1.readReg64 (.gpr 0) + 0#64) 1 = true := by
    rw [hs1_mem_eq, adv_gpr, hx0, BitVec.add_zero, hmem]; exact hr0.2
  have hval_b0 : s1.mem.read8 (s1.readReg64 (.gpr 0) + 0#64) = b0 := by
    rw [hs1_mem_eq, adv_gpr, hx0, BitVec.add_zero, hmem]; exact hr0.1
  let s2 := (s1.writeReg64 (.gpr 9) (b0.zeroExtend 64)).advancePC
  have heval25 : e.prog.evalInst i64 s1 = s2 := by
    simp only [i64]; rw [evalInst_ldr_b8_offset _ _ _ _ _ hread_b0, hval_b0]
  have hs2_run : s2.status = .Running := by dsimp only [s2]; rw [adv_status, wr64_status]; exact hs1_run
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * 26) := by
    dsimp only [s2]; rw [adv_pc, wr64_pc, hs1_pc]; exact pc_step4 e.base 25
  have hs2_mem_eq : s2.mem = s1.mem := by dsimp only [s2]; rw [adv_mem, wr64_mem]
  have hs2_mem : e.prog.CodeLoaded s2.mem := by rw [hs2_mem_eq]; exact hs1_mem
  have hs2_sp : s2.sp = s.sp := by dsimp only [s2]; rw [adv_sp, wr64_gpr_sp]; exact hs1_sp
  have hs2_x0 : s2.readReg64 (.gpr 0) = s.readReg64 (.gpr 0) :=
    writeReg64_readReg64_gpr_ne s1 9#5 0#5 (by decide) _
  have hs2_x1 : s2.readReg64 (.gpr 1) = BitVec.ofNat 64 rem :=
    (writeReg64_readReg64_gpr_ne s1 9#5 1#5 (by decide) _).trans hx1
  have hs2_x2 : s2.readReg64 (.gpr 2) = s.readReg64 (.gpr 2) :=
    writeReg64_readReg64_gpr_ne s1 9#5 2#5 (by decide) _
  have hs2_x13 : s2.readReg64 (.gpr 13) = e.base + 172#64 :=
    (writeReg64_readReg64_gpr_ne s1 9#5 13#5 (by decide) _).trans hx13
  have hs2_w9 : s2.readReg32 (.gpr 9) = b0.zeroExtend 32 := by
    have h9 : s2.readReg64 (.gpr 9) = b0.zeroExtend 64 :=
      writeReg64_readReg64_gpr_same s1 9#5 (by decide) _
    simp only [Arm64.State.readReg32, h9, bv_zeroExtend8_32_truncate]
  have hs2_pres : PreservesRegs s s2 :=
    preservesRegs_trans hs1_pres (preservesRegs_adv_writeReg64 9#5 _ (by decide))
  -- idx 26 (`i68`)
  let s3 := (s2.writeReg64 (.gpr 9) ((b0.zeroExtend 32 <<< 16).zeroExtend 64)).advancePC
  have heval26 : e.prog.evalInst i68 s2 = s3 := by
    simp only [i68, evalInst_ubfm32_16_15, hs2_w9, s3]
  have hs3_run : s3.status = .Running := by dsimp only [s3]; rw [adv_status, wr64_status]; exact hs2_run
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * 27) := by
    dsimp only [s3]; rw [adv_pc, wr64_pc, hs2_pc]; exact pc_step4 e.base 26
  have hs3_mem_eq : s3.mem = s2.mem := by dsimp only [s3]; rw [adv_mem, wr64_mem]
  have hs3_mem : e.prog.CodeLoaded s3.mem := by rw [hs3_mem_eq]; exact hs2_mem
  have hs3_sp : s3.sp = s.sp := by dsimp only [s3]; rw [adv_sp, wr64_gpr_sp]; exact hs2_sp
  have hs3_x0 : s3.readReg64 (.gpr 0) = s.readReg64 (.gpr 0) :=
    (writeReg64_readReg64_gpr_ne s2 9#5 0#5 (by decide) _).trans hs2_x0
  have hs3_x1 : s3.readReg64 (.gpr 1) = BitVec.ofNat 64 rem :=
    (writeReg64_readReg64_gpr_ne s2 9#5 1#5 (by decide) _).trans hs2_x1
  have hs3_x2 : s3.readReg64 (.gpr 2) = s.readReg64 (.gpr 2) :=
    (writeReg64_readReg64_gpr_ne s2 9#5 2#5 (by decide) _).trans hs2_x2
  have hs3_x13 : s3.readReg64 (.gpr 13) = e.base + 172#64 :=
    (writeReg64_readReg64_gpr_ne s2 9#5 13#5 (by decide) _).trans hs2_x13
  have hs3_w9 : s3.readReg32 (.gpr 9) = b0.zeroExtend 32 <<< 16 := by
    change (s3.readReg64 (.gpr 9)).truncate 32 = _
    rw [show s3.readReg64 (.gpr 9) = (b0.zeroExtend 32 <<< 16).zeroExtend 64 from
      writeReg64_readReg64_gpr_same s2 9#5 (by decide) _, bv_zeroExtend32_64_truncate]
  have hs3_pres : PreservesRegs s s3 :=
    preservesRegs_trans hs2_pres (preservesRegs_adv_writeReg64 9#5 _ (by decide))
  -- idx 27 (`i6c`)
  let ps3 := (AddWithCarry64 (BitVec.ofNat 64 rem) (~~~2#64) true).2
  have hps3_c : ps3.c = decide (rem = 2) := by
    simp only [ps3, addWithCarry64_sub_c, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : rem < 2 ^ 64),
      show (2#64 : BitVec 64).toNat = 2 from rfl]
    rcases hrem12 with rfl | rfl <;> decide
  let s4 := (s3.setPState ps3).advancePC
  have heval27 : e.prog.evalInst i6c s3 = s4 := by
    simp only [i6c, evalInst_subs64_xzr_imm, hs3_x1, s4]; rfl
  have hs4_run : s4.status = .Running := by dsimp only [s4]; rw [adv_status, setPS_status]; exact hs3_run
  have hs4_pc : s4.pc = e.base + 112#64 := by
    dsimp only [s4]; rw [adv_pc, setPS_pc, hs3_pc]; exact pc_step4 e.base 27
  have hs4_mem_eq : s4.mem = s.mem := by
    dsimp only [s4]; rw [adv_mem, setPS_mem, hs3_mem_eq, hs2_mem_eq, hs1_mem_eq]
  have hs4_sp : s4.sp = s.sp := by dsimp only [s4]; rw [adv_sp, setPS_sp]; exact hs3_sp
  have hs4_c : s4.pstate.c = decide (rem = 2) := hps3_c
  have hs4_x0 : s4.readReg64 (.gpr 0) = s.readReg64 (.gpr 0) := by
    dsimp only [s4]; rw [adv_gpr, setPS_gpr]; exact hs3_x0
  have hs4_x1 : s4.readReg64 (.gpr 1) = BitVec.ofNat 64 rem := by
    dsimp only [s4]; rw [adv_gpr, setPS_gpr]; exact hs3_x1
  have hs4_x2 : s4.readReg64 (.gpr 2) = s.readReg64 (.gpr 2) := by
    dsimp only [s4]; rw [adv_gpr, setPS_gpr]; exact hs3_x2
  have hs4_x13 : s4.readReg64 (.gpr 13) = e.base + 172#64 := by
    dsimp only [s4]; rw [adv_gpr, setPS_gpr]; exact hs3_x13
  have hs4_w9 : s4.readReg32 (.gpr 9) = b0.zeroExtend 32 <<< 16 := by
    simp only [Arm64.State.readReg32, s4, adv_gpr, setPS_gpr]; exact hs3_w9
  have hev24 : mkEvent i60 s = evNoAccess (e.base + 96#64) s.sp := by
    simp only [mkEvent, i60, dataAccesses, evNoAccess, hpc]
  have hev25 : mkEvent i64 s1 = evLoad (e.base + 100#64) s.sp (BitVec.ofNat 64 (a.bytes + off) + 0#64) := by
    have h1_x0 : s1.readReg64 (.gpr 0) = BitVec.ofNat 64 (a.bytes + off) := hx0
    simp only [mkEvent, i64, dataAccesses, Arm64.evalAddrMode, Arm64.MemWidth.bytes, evLoad,
      hs1_pc, hs1_sp, h1_x0]
  have hev26 : mkEvent i68 s2 = evNoAccess (e.base + 104#64) s.sp := by
    simp only [mkEvent, i68, dataAccesses, evNoAccess, hs2_pc, hs2_sp]
  have hev27 : mkEvent i6c s3 = evNoAccess (e.base + 108#64) s.sp := by
    simp only [mkEvent, i6c, dataAccesses, evNoAccess, hs3_pc, hs3_sp]
  have hs4_pres : PreservesRegs s s4 :=
    preservesRegs_trans hs3_pres (preservesRegs_adv_setPState s3 ps3)
  refine ⟨s4, hs4_run, hs4_pc, hs4_mem_eq, hs4_sp, hs4_c, hs4_x0, hs4_x1, hs4_x2, hs4_x13, hs4_w9, hs4_pres, ?_⟩
  intro t evs hrest
  refine step_at h.hfix hload hrun 24 (by omega) hpc rfl rfl heval24 hev24 ?_
  refine step_at h.hfix hs1_mem hs1_run 25 (by omega) hs1_pc rfl rfl heval25 hev25 ?_
  refine step_at h.hfix hs2_mem hs2_run 26 (by omega) hs2_pc rfl rfl heval26 hev26 ?_
  exact step_at h.hfix hs3_mem hs3_run 27 (by omega) hs3_pc rfl rfl heval27 hev27 hrest

private theorem exec_tail12_mid {e m a} (h : RunEnv e m a)
    {s : Arm64.State} {rem : Nat} {written : List (BitVec 8)}
    {b0 b1 : BitVec 8}
    (hrun : s.status = .Running)
    (hpc : s.pc = e.base + 124#64)
    (hmem : s.mem = e.state.mem.writeBytes (BitVec.ofNat 64 a.out) written)
    (hwlen : written.length + 2 ≤ encodedLen a.n)
    (hrem12 : rem = 1 ∨ rem = 2)
    (hx1 : s.readReg64 (.gpr 1) = BitVec.ofNat 64 rem)
    (hx2 : s.readReg64 (.gpr 2) = BitVec.ofNat 64 (a.out + written.length))
    (hx13 : s.readReg64 (.gpr 13) = e.base + 172#64)
    (hw9 : s.readReg32 (.gpr 9) =
      ((b0.setWidth 32 <<< 16) ||| (b1.setWidth 32 <<< 8)) ||| (0#8).setWidth 32) :
    let n3 := b0.toNat * 2 ^ 16 + b1.toNat * 2 ^ 8
    let seg := [(sextetByte (n3 / 2 ^ 18)).toBitVec, (sextetByte (n3 / 2 ^ 12 % 64)).toBitVec]
    ∃ s4 : Arm64.State,
      s4.status = .Running ∧
      s4.pc = (if rem = 1 then e.base + 168#64 else e.base + 156#64) ∧
      s4.mem = e.state.mem.writeBytes (BitVec.ofNat 64 a.out) (written ++ seg) ∧
      s4.sp = s.sp ∧
      s4.readReg64 (.gpr 0) = s.readReg64 (.gpr 0) ∧
      s4.readReg64 (.gpr 1) = BitVec.ofNat 64 rem ∧
      s4.readReg64 (.gpr 2) = BitVec.ofNat 64 (a.out + (written ++ seg).length) ∧
      s4.readReg64 (.gpr 13) = e.base + 172#64 ∧
      s4.readReg32 (.gpr 9) = s.readReg32 (.gpr 9) ∧
      PreservesRegs s s4 ∧
      ∀ t evs, DWalk e.prog mkEvent 0 s4 t evs →
        DWalk e.prog mkEvent 0 s t
          (evNoAccess (e.base + 124#64) s.sp ::
           evLoad (e.base + 128#64) s.sp (e.base + 172#64 + BitVec.ofNat 64 (n3 / 2 ^ 18)) ::
           evStore (e.base + 132#64) s.sp (BitVec.ofNat 64 (a.out + written.length)) ::
           evNoAccess (e.base + 136#64) s.sp ::
           evLoad (e.base + 140#64) s.sp (e.base + 172#64 + BitVec.ofNat 64 (n3 / 2 ^ 12 % 64)) ::
           evStore (e.base + 144#64) s.sp (BitVec.ofNat 64 (a.out + written.length) + 1#64) ::
           evNoAccess (e.base + 148#64) s.sp ::
           evNoAccess (e.base + 152#64) s.sp :: evs) := by
  intro n3 seg
  let w24 : BitVec 32 := ((b0.setWidth 32 <<< 16) ||| (b1.setWidth 32 <<< 8)) ||| (0#8).setWidth 32
  have hn3 : b0.toNat * 2 ^ 16 + b1.toNat * 2 ^ 8 + (0#8 : BitVec 8).toNat = n3 := by simp [n3]
  have ⟨hsx0_eq, hsx0_lt⟩ := sextet0_bv b0 b1 0#8
  have ⟨hsx1_eq, hsx1_lt⟩ := sextet1_bv b0 b1 0#8
  rw [hn3] at hsx0_eq hsx0_lt hsx1_eq hsx1_lt
  -- sextet 0 (idx 31..33)
  obtain ⟨s1, hs1_run, hs1_pc, hs1_mem, hs1_sp, hs1_x0, hs1_x1, hs1_x2, hs1_x9, hs1_x13,
      hpr1, hwrap1⟩ :=
    emit_sextet_ubfm h (idx0 := 31) (sextetIdx := n3 / 2 ^ 18) (by omega) rfl rfl rfl
      hrun hpc hmem (by omega) hx13 hx2 hw9
      (by rw [evalBitfield_ubfm32_18_31, hsx0_eq]) hsx0_lt
  have hs1_w9 : s1.readReg32 (.gpr 9) = w24 := by
    simp only [Arm64.State.readReg32, hs1_x9]; exact hw9
  let sx0 := (sextetByte (n3 / 2 ^ 18)).toBitVec
  have hs1_x2' : s1.readReg64 (.gpr 2) = BitVec.ofNat 64 (a.out + (written ++ [sx0]).length) := by
    rw [hs1_x2, list_len_add1]
  -- sextet 1 (idx 34..36)
  obtain ⟨s2, hs2_run, hs2_pc, hs2_mem, hs2_sp, hs2_x0, hs2_x1, hs2_x2, hs2_x9, hs2_x13,
      hpr2, hwrap2⟩ :=
    emit_sextet_ubfm h (idx0 := 34) (sextetIdx := n3 / 2 ^ 12 % 64) (by omega) rfl rfl rfl
      hs1_run hs1_pc hs1_mem (by rw [list_len_add1]; omega) hs1_x13 hs1_x2' hs1_w9
      (by rw [evalBitfield_ubfm32_12_17, hsx1_eq]) hsx1_lt
  have hload2 : e.prog.CodeLoaded s2.mem := by
    rw [hs2_mem]; exact runEnv_codeLoaded h _ (by rw [list_len_add1, list_len_add1]; omega)
  have hs2_x1' : s2.readReg64 (.gpr 1) = BitVec.ofNat 64 rem := hs2_x1.trans (hs1_x1.trans hx1)
  -- idx 37 (`i94`): subs xzr, x1, #2
  let ps3 := (AddWithCarry64 (BitVec.ofNat 64 rem) (~~~2#64) true).2
  have hps3_c : ps3.c = decide (rem = 2) := by
    simp only [ps3, addWithCarry64_sub_c, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : rem < 2 ^ 64),
      show (2#64 : BitVec 64).toNat = 2 from rfl]
    rcases hrem12 with rfl | rfl <;> decide
  let s3 := (s2.setPState ps3).advancePC
  have heval37 : e.prog.evalInst i94 s2 = s3 := by
    simp only [i94, evalInst_subs64_xzr_imm, hs2_x1']; rfl
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * 38) := by
    dsimp only [s3]; rw [adv_pc, setPS_pc, hs2_pc]; exact pc_step4 e.base 37
  have hs3_mem : e.prog.CodeLoaded s3.mem := by
    dsimp only [s3]; rw [adv_mem, setPS_mem]; exact hload2
  have hs3_sp : s3.sp = s.sp := hs2_sp.trans hs1_sp
  -- idx 38 (`i98`): b.cc +0x10
  let s4 := if rem = 1 then s3.setPC (e.base + 168#64) else s3.advancePC
  have heval38 : e.prog.evalInst i98 s3 = s4 := by
    simp only [i98, evalInst_bCond_cc]
    have hc : s3.pstate.c = decide (rem = 2) := hps3_c
    rcases hrem12 with rfl | rfl
    · have hc' : (!s3.pstate.c) = true := by rw [hc]; decide
      simp only [hc', ↓reduceIte, hs3_pc, s4]; rw [BitVec.add_assoc]; rfl
    · simp only [hc, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        show (2 : Nat) = 1 ↔ False by decide, s4]
  have hev37 : mkEvent i94 s2 = evNoAccess (e.base + 148#64) s.sp := by
    simp only [mkEvent, i94, dataAccesses, evNoAccess, hs2_pc, hs2_sp, hs1_sp]
  have hev38 : mkEvent i98 s3 = evNoAccess (e.base + 152#64) s.sp := by
    simp only [mkEvent, i98, dataAccesses, evNoAccess, hs3_pc, hs3_sp]
  have hpr3 : PreservesRegs s2 s3 := preservesRegs_adv_setPState s2 ps3
  have hpr4 : PreservesRegs s3 s4 := by
    dsimp only [s4]; split
    · exact preservesRegs_setPC s3 _
    · exact preservesRegs_adv s3
  have hpr_all : PreservesRegs s s4 :=
    preservesRegs_trans hpr1 (preservesRegs_trans hpr2 (preservesRegs_trans hpr3 hpr4))
  have hs4_run : s4.status = .Running := by dsimp only [s4]; split <;> exact hs2_run
  have hs4_pc : s4.pc = (if rem = 1 then e.base + 168#64 else e.base + 156#64) := by
    rcases hrem12 with rfl | rfl
    · dsimp only [s4]; simp only [ite_true, setPC_pc]
    · dsimp only [s4]; simp only [show ¬((2 : Nat) = 1) by decide, ite_false, adv_pc, hs3_pc]
      exact pc_step4 e.base 38
  refine ⟨s4, hs4_run, hs4_pc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hpr_all, ?_⟩
  · have hm4 : s4.mem = s2.mem := by dsimp only [s4]; split <;> rfl
    rw [hm4, hs2_mem]; simp only [seg, List.append_assoc, List.cons_append, List.nil_append]
  · have hsp4 : s4.sp = s3.sp := by dsimp only [s4]; split <;> rfl
    exact hsp4.trans hs3_sp
  · have hx0' : s4.readReg64 (.gpr 0) = s2.readReg64 (.gpr 0) := by dsimp only [s4]; split <;> rfl
    exact hx0'.trans (hs2_x0.trans hs1_x0)
  · have hx1'' : s4.readReg64 (.gpr 1) = s2.readReg64 (.gpr 1) := by dsimp only [s4]; split <;> rfl
    exact hx1''.trans hs2_x1'
  · have hx2' : s4.readReg64 (.gpr 2) = s2.readReg64 (.gpr 2) := by dsimp only [s4]; split <;> rfl
    rw [hx2', hs2_x2, list_len_add1]
    simp only [seg, List.length_append, List.length_cons, List.length_nil, Nat.add_assoc]
  · have hx13' : s4.readReg64 (.gpr 13) = s2.readReg64 (.gpr 13) := by dsimp only [s4]; split <;> rfl
    exact hx13'.trans hs2_x13
  · have hx9' : s4.readReg64 (.gpr 9) = s2.readReg64 (.gpr 9) := by dsimp only [s4]; split <;> rfl
    simp only [Arm64.State.readReg32, hx9', hs2_x9, hs1_x9]
  · intro t evs hrest
    have hwalk37 := step_at h.hfix hload2 hs2_run 37 (by omega) hs2_pc rfl rfl heval37 hev37
      (step_at h.hfix hs3_mem hs2_run 38 (by omega) hs3_pc rfl rfl heval38 hev38 hrest)
    have hwalk := hwrap1 t _ (hwrap2 t _ hwalk37)
    rw [hs1_sp] at hwalk
    simp only [list_len_add1, ← bv_addr_add a.out written.length 1,
      show BitVec.ofNat 64 (4 * 31) = 124#64 from rfl,
      show BitVec.ofNat 64 (4 * (31 + 1)) = 128#64 from rfl,
      show BitVec.ofNat 64 (4 * (31 + 2)) = 132#64 from rfl,
      show BitVec.ofNat 64 (4 * 34) = 136#64 from rfl,
      show BitVec.ofNat 64 (4 * (34 + 1)) = 140#64 from rfl,
      show BitVec.ofNat 64 (4 * (34 + 2)) = 144#64 from rfl] at hwalk
    simpa only [List.cons_append] using hwalk

private theorem exec_tail1 {e m a} (h : RunEnv e m a)
    {s : Arm64.State} {off : Nat} {written : List (BitVec 8)}
    (hrun : s.status = .Running)
    (hpc : s.pc = e.base + 8#64)
    (hmem : s.mem = e.state.mem.writeBytes (BitVec.ofNat 64 a.out) written)
    (hwlen : written.length + 2 ≤ encodedLen a.n)
    (hoff_n : off + 1 = a.n)
    (hx0 : s.readReg64 (.gpr 0) = BitVec.ofNat 64 (a.bytes + off))
    (hx1 : s.readReg64 (.gpr 1) = 1#64)
    (hx2 : s.readReg64 (.gpr 2) = BitVec.ofNat 64 (a.out + written.length))
    (hx13 : s.readReg64 (.gpr 13) = e.base + 172#64)
    (hpres : PreservesRegs e.state s) :
    let b0 := (m (BitVec.ofNat 64 (a.bytes + off))).toNat
    let n3 := b0 * 2 ^ 16
    let seg := [(sextetByte (n3 / 2 ^ 18)).toBitVec, (sextetByte (n3 / 2 ^ 12 % 64)).toBitVec]
    ∃ f : Arm64.State,
      DWalk e.prog mkEvent 0 s f (tailEvents e.base s.sp m a.bytes off 1 a.out written.length) ∧
      f.status = .Running ∧ f.pc = ret e ∧
      f.mem = e.state.mem.writeBytes (BitVec.ofNat 64 a.out) (written ++ seg) ∧
      f.readReg64 (.gpr 2) = BitVec.ofNat 64 (a.out + (written ++ seg).length) ∧
      PreservesRegs e.state f := by
  intro b0_nat n3 seg
  let b0 := m (BitVec.ofNat 64 (a.bytes + off))
  obtain ⟨s4, hs4_run, hs4_pc, hs4_mem, hs4_sp, hs4_x0, hs4_x1, hs4_x2, hs4_x13, hpr4, hwrap4⟩ :=
    exec_header_exit h hrun hpc hmem (by omega) (rem := 1) (by omega) hx1
  obtain ⟨s8, hs8_run, hs8_pc, hs8_mem, hs8_sp, hs8_c, hs8_x0, hs8_x1, hs8_x2, hs8_x13, hs8_w9,
      hpr8, hwrap8⟩ :=
    exec_tail12_prefix h hs4_run hs4_pc (hs4_mem.trans hmem) (by omega) (Or.inl rfl) hoff_n
      (hs4_x0.trans hx0) hs4_x1 (hs4_x2.trans hx2) (hs4_x13.trans hx13)
  have hload8 : e.prog.CodeLoaded s8.mem := by
    rw [hs8_mem, hs4_mem, hmem]; exact runEnv_codeLoaded h written (by omega)
  let s9 := s8.setPC (e.base + 124#64)
  have heval28 : e.prog.evalInst i70 s8 = s9 := by
    have hc : (!s8.pstate.c) = true := by rw [hs8_c]; rfl
    simp only [i70, evalInst_bCond_cc, hc, ↓reduceIte, hs8_pc, s9]
    rw [BitVec.add_assoc]; rfl
  have hev28 : mkEvent i70 s8 = evNoAccess (e.base + 112#64) s.sp := by
    simp only [mkEvent, i70, dataAccesses, evNoAccess, hs8_pc, hs8_sp, hs4_sp]
  have hs9_mem : s9.mem = e.state.mem.writeBytes (BitVec.ofNat 64 a.out) written :=
    hs8_mem.trans (hs4_mem.trans hmem)
  have hs9_sp : s9.sp = s.sp := hs8_sp.trans hs4_sp
  have hs9_x2 : s9.readReg64 (.gpr 2) = BitVec.ofNat 64 (a.out + written.length) :=
    hs8_x2.trans (hs4_x2.trans hx2)
  have hs9_w9 : s9.readReg32 (.gpr 9) =
      ((b0.setWidth 32 <<< 16) ||| ((0#8).setWidth 32 <<< 8)) ||| (0#8).setWidth 32 := by
    change s8.readReg32 (.gpr 9) = _
    rw [hs8_w9]; exact pack1_rearrange b0
  have hs9_run : s9.status = .Running := by dsimp only [s9]; rw [setPC_status]; exact hs8_run
  have hs9_pc : s9.pc = e.base + 124#64 := rfl
  have hs9_x1 : s9.readReg64 (.gpr 1) = 1#64 := hs8_x1
  have hs9_x13 : s9.readReg64 (.gpr 13) = e.base + 172#64 := hs8_x13
  have hs9_pres : PreservesRegs e.state s9 :=
    preservesRegs_trans hpres (preservesRegs_trans hpr4
      (preservesRegs_trans hpr8 (preservesRegs_setPC s8 _)))
  obtain ⟨sMid, hmid_run, hmid_pc, hmid_mem, hmid_sp, _, _, hmid_x2, _, _, hprMid, hwrapMid⟩ :=
    exec_tail12_mid h hs9_run hs9_pc hs9_mem hwlen (Or.inl rfl) hs9_x1 hs9_x2 hs9_x13 hs9_w9
  have hmid_pc' : sMid.pc = e.base + 168#64 := by simpa only [↓reduceIte] using hmid_pc
  have h08 : (0#8 : BitVec 8).toNat = 0 := rfl
  have hmid_mem' : sMid.mem = e.state.mem.writeBytes (BitVec.ofNat 64 a.out) (written ++ seg) := by
    rw [hmid_mem, h08, Nat.zero_mul, Nat.add_zero]
  have hmid_x2' : sMid.readReg64 (.gpr 2) = BitVec.ofNat 64 (a.out + (written ++ seg).length) := by
    rw [hmid_x2, h08, Nat.zero_mul, Nat.add_zero]
  have hmid_pres : PreservesRegs e.state sMid := preservesRegs_trans hs9_pres hprMid
  obtain ⟨f, hf_walk, hf_run, hf_pc, hf_mem, hf_x2, hf_pres⟩ :=
    exec_ret h (s := sMid) hmid_run hmid_pc' hmid_mem'
      (by simp only [List.length_append, List.length_cons, List.length_nil, seg] at hwlen ⊢; exact hwlen)
      hmid_pres
  refine ⟨f, ?_, hf_run, hf_pc, hf_mem.trans hmid_mem', hf_x2.trans hmid_x2', hf_pres⟩
  have hf_walk' : DWalk e.prog mkEvent 0 sMid f [evNoAccess (e.base + 168#64) s9.sp] := by
    rw [hmid_sp] at hf_walk; exact hf_walk
  have hwalkMid := hwrapMid f _ hf_walk'
  have hwalk28 := step_at h.hfix hload8 hs8_run 28 (by omega) hs8_pc rfl rfl heval28 hev28 hwalkMid
  have hwalk := hwrap4 f _ (hwrap8 f _ hwalk28)
  dsimp only [tailEvents]
  rw [hs9_sp, hs4_sp, h08, Nat.zero_mul, Nat.add_zero] at hwalk
  dsimp only [b0] at hwalk
  simp only [show ¬((1 : Nat) = 0) by decide, ↓reduceIte]
  exact hwalk

private theorem exec_tail2 {e m a} (h : RunEnv e m a)
    {s : Arm64.State} {off : Nat} {written : List (BitVec 8)}
    (hrun : s.status = .Running)
    (hpc : s.pc = e.base + 8#64)
    (hmem : s.mem = e.state.mem.writeBytes (BitVec.ofNat 64 a.out) written)
    (hwlen : written.length + 3 ≤ encodedLen a.n)
    (hoff_n : off + 2 = a.n)
    (hx0 : s.readReg64 (.gpr 0) = BitVec.ofNat 64 (a.bytes + off))
    (hx1 : s.readReg64 (.gpr 1) = 2#64)
    (hx2 : s.readReg64 (.gpr 2) = BitVec.ofNat 64 (a.out + written.length))
    (hx13 : s.readReg64 (.gpr 13) = e.base + 172#64)
    (hpres : PreservesRegs e.state s) :
    let b0 := (m (BitVec.ofNat 64 (a.bytes + off))).toNat
    let b1 := (m (BitVec.ofNat 64 (a.bytes + off + 1))).toNat
    let n3 := b0 * 2 ^ 16 + b1 * 2 ^ 8
    let seg := [(sextetByte (n3 / 2 ^ 18)).toBitVec,
                (sextetByte (n3 / 2 ^ 12 % 64)).toBitVec,
                (sextetByte (n3 / 2 ^ 6 % 64)).toBitVec]
    ∃ f : Arm64.State,
      DWalk e.prog mkEvent 0 s f (tailEvents e.base s.sp m a.bytes off 2 a.out written.length) ∧
      f.status = .Running ∧ f.pc = ret e ∧
      f.mem = e.state.mem.writeBytes (BitVec.ofNat 64 a.out) (written ++ seg) ∧
      f.readReg64 (.gpr 2) = BitVec.ofNat 64 (a.out + (written ++ seg).length) ∧
      PreservesRegs e.state f := by
  intro b0_nat b1_nat n3 seg
  let b0 := m (BitVec.ofNat 64 (a.bytes + off))
  let b1 := m (BitVec.ofNat 64 (a.bytes + off + 1))
  obtain ⟨s4, hs4_run, hs4_pc, hs4_mem, hs4_sp, hs4_x0, hs4_x1, hs4_x2, hs4_x13, hpr4, hwrap4⟩ :=
    exec_header_exit h hrun hpc hmem (by omega) (rem := 2) (by omega) hx1
  obtain ⟨s8, hs8_run, hs8_pc, hs8_mem, hs8_sp, hs8_c, hs8_x0, hs8_x1, hs8_x2, hs8_x13, hs8_w9,
      hpr8, hwrap8⟩ :=
    exec_tail12_prefix h hs4_run hs4_pc (hs4_mem.trans hmem) (by omega) (Or.inr rfl) hoff_n
      (hs4_x0.trans hx0) hs4_x1 (hs4_x2.trans hx2) (hs4_x13.trans hx13)
  have hload8 : e.prog.CodeLoaded s8.mem := by
    rw [hs8_mem, hs4_mem, hmem]; exact runEnv_codeLoaded h written (by omega)
  have hs8_mem' : s8.mem = e.state.mem.writeBytes (BitVec.ofNat 64 a.out) written :=
    hs8_mem.trans (hs4_mem.trans hmem)
  have hs8_sp' : s8.sp = s.sp := hs8_sp.trans hs4_sp
  have hs8_x0' : s8.readReg64 (.gpr 0) = BitVec.ofNat 64 (a.bytes + off) :=
    hs8_x0.trans (hs4_x0.trans hx0)
  have hs8_x2' : s8.readReg64 (.gpr 2) = BitVec.ofNat 64 (a.out + written.length) :=
    hs8_x2.trans (hs4_x2.trans hx2)
  -- idx 28 (`i70`): b.cc not taken since C = 1
  let s9 := s8.advancePC
  have heval28 : e.prog.evalInst i70 s8 = s9 := by
    have hc : (!s8.pstate.c) = false := by rw [hs8_c]; rfl
    simp only [i70, evalInst_bCond_cc, hc, Bool.false_eq_true, ↓reduceIte, s9]
  have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 (4 * 29) := by
    dsimp only [s9]; rw [adv_pc, hs8_pc]; exact pc_step4 e.base 28
  have hs9_mem : e.prog.CodeLoaded s9.mem := hload8
  have hs9_sp : s9.sp = s.sp := hs8_sp'
  -- idx 29 (`i74`): ldrb w10, [x0, #1]
  have hr1 := runEnv_read8_src h written (by omega) (off + 1) (by omega)
  have hadd1 : s9.readReg64 (.gpr 0) + 1#64 = BitVec.ofNat 64 (a.bytes + (off + 1)) := by
    change s8.readReg64 (.gpr 0) + 1#64 = _
    rw [hs8_x0']; exact bv_addr_add a.bytes off 1
  have hread_b1 : s9.mem.canRead (s9.readReg64 (.gpr 0) + 1#64) 1 = true := by
    rw [show s9.mem = s8.mem from rfl, hadd1, hs8_mem']; exact hr1.2
  have hval_b1 : s9.mem.read8 (s9.readReg64 (.gpr 0) + 1#64) = b1 := by
    rw [show s9.mem = s8.mem from rfl, hadd1, hs8_mem']; exact hr1.1
  let s10 := (s9.writeReg64 (.gpr 10) (b1.zeroExtend 64)).advancePC
  have heval29 : e.prog.evalInst i74 s9 = s10 := by
    simp only [i74]; rw [evalInst_ldr_b8_offset _ _ _ _ _ hread_b1, hval_b1]
  have hs10_pc : s10.pc = e.base + BitVec.ofNat 64 (4 * 30) := by
    dsimp only [s10]; rw [adv_pc, wr64_pc, hs9_pc]; exact pc_step4 e.base 29
  have hs10_mem : e.prog.CodeLoaded s10.mem := hs9_mem
  have hs10_sp : s10.sp = s.sp := hs9_sp
  have hs10_x1 : s10.readReg64 (.gpr 1) = 2#64 :=
    (writeReg64_readReg64_gpr_ne s9 10#5 1#5 (by decide) _).trans hs8_x1
  have hs10_x2 : s10.readReg64 (.gpr 2) = BitVec.ofNat 64 (a.out + written.length) :=
    (writeReg64_readReg64_gpr_ne s9 10#5 2#5 (by decide) _).trans hs8_x2'
  have hs10_x13 : s10.readReg64 (.gpr 13) = e.base + 172#64 :=
    (writeReg64_readReg64_gpr_ne s9 10#5 13#5 (by decide) _).trans hs8_x13
  have hs10_w9 : s10.readReg32 (.gpr 9) = b0.zeroExtend 32 <<< 16 := by
    change (s10.readReg64 (.gpr 9)).truncate 32 = _
    have h9 : s10.readReg64 (.gpr 9) = s9.readReg64 (.gpr 9) :=
      writeReg64_readReg64_gpr_ne s9 10#5 9#5 (by decide) _
    rw [h9]; exact hs8_w9
  have hs10_w10 : s10.readReg32 (.gpr 10) = b1.zeroExtend 32 := by
    have h10 : s10.readReg64 (.gpr 10) = b1.zeroExtend 64 :=
      writeReg64_readReg64_gpr_same s9 10#5 (by decide) _
    simp only [Arm64.State.readReg32, h10, bv_zeroExtend8_32_truncate]
  -- idx 30 (`i78`): orr w9, w9, w10, lsl #8
  let w24 : BitVec 32 := ((b0.setWidth 32 <<< 16) ||| (b1.setWidth 32 <<< 8)) ||| (0#8).setWidth 32
  let s11 := (s10.writeReg64 (.gpr 9) (w24.zeroExtend 64)).advancePC
  have heval30 : e.prog.evalInst i78 s10 = s11 := by
    simp only [i78, evalInst_orr32_lsl, hs10_w9, hs10_w10, show 8 % 32 = 8 from rfl]
    rw [show (b0.zeroExtend 32 <<< 16) ||| (b1.zeroExtend 32 <<< 8) = w24 from pack2_rearrange b0 b1]
  have hs11_run : s11.status = .Running := by
    dsimp only [s11, s10, s9]; rw [adv_status, wr64_status, adv_status, wr64_status, adv_status]; exact hs8_run
  have hs11_pc : s11.pc = e.base + 124#64 := by
    dsimp only [s11]; rw [adv_pc, wr64_pc, hs10_pc]; exact pc_step4 e.base 30
  have hs11_mem : s11.mem = e.state.mem.writeBytes (BitVec.ofNat 64 a.out) written := hs8_mem'
  have hs11_sp : s11.sp = s.sp := hs10_sp
  have hs11_x1 : s11.readReg64 (.gpr 1) = 2#64 :=
    (writeReg64_readReg64_gpr_ne s10 9#5 1#5 (by decide) _).trans hs10_x1
  have hs11_x2 : s11.readReg64 (.gpr 2) = BitVec.ofNat 64 (a.out + written.length) :=
    (writeReg64_readReg64_gpr_ne s10 9#5 2#5 (by decide) _).trans hs10_x2
  have hs11_x13 : s11.readReg64 (.gpr 13) = e.base + 172#64 :=
    (writeReg64_readReg64_gpr_ne s10 9#5 13#5 (by decide) _).trans hs10_x13
  have hs11_w9 : s11.readReg32 (.gpr 9) = w24 := by
    change ((s11.readReg64 (.gpr 9)).truncate 32) = w24
    rw [show s11.readReg64 (.gpr 9) = w24.zeroExtend 64 from writeReg64_readReg64_gpr_same s10 9#5 (by decide) _,
      bv_zeroExtend32_64_truncate]
  have hs9_pres : PreservesRegs s8 s9 := preservesRegs_adv s8
  have hs10_pres : PreservesRegs s8 s10 :=
    preservesRegs_trans hs9_pres (preservesRegs_adv_writeReg64 10#5 _ (by decide))
  have hs11_pres : PreservesRegs s8 s11 :=
    preservesRegs_trans hs10_pres (preservesRegs_adv_writeReg64 9#5 _ (by decide))
  have hs11_pres_all : PreservesRegs e.state s11 :=
    preservesRegs_trans hpres (preservesRegs_trans hpr4 (preservesRegs_trans hpr8 hs11_pres))
  -- mid (idx 31..38)
  let seg1 := [(sextetByte (n3 / 2 ^ 18)).toBitVec, (sextetByte (n3 / 2 ^ 12 % 64)).toBitVec]
  obtain ⟨sMid, hmid_run, hmid_pc, hmid_mem, hmid_sp, _, _, hmid_x2, hmid_x13, hmid_w9,
      hprMid, hwrapMid⟩ :=
    exec_tail12_mid h hs11_run hs11_pc hs11_mem (by omega) (Or.inr rfl) hs11_x1 hs11_x2 hs11_x13 hs11_w9
  have hmid_pc' : sMid.pc = e.base + BitVec.ofNat 64 (4 * 39) := by
    simp only [show ¬((2 : Nat) = 1) by decide, ite_false] at hmid_pc
    exact hmid_pc
  have hmid_mem' : sMid.mem = e.state.mem.writeBytes (BitVec.ofNat 64 a.out) (written ++ seg1) := by
    simpa only [b0_nat, b1_nat, n3, seg1] using hmid_mem
  have hmid_x2' : sMid.readReg64 (.gpr 2) = BitVec.ofNat 64 (a.out + (written ++ seg1).length) := by
    simpa only [b0_nat, b1_nat, n3, seg1] using hmid_x2
  have hmid_w9' : sMid.readReg32 (.gpr 9) = w24 := hmid_w9.trans hs11_w9
  -- sextet 2 (idx 39..41)
  have hn3_0 : b0.toNat * 2 ^ 16 + b1.toNat * 2 ^ 8 + (0#8 : BitVec 8).toNat = n3 := by simp [n3]; rfl
  have ⟨hsx2_eq, hsx2_lt⟩ := sextet2_bv b0 b1 0#8
  rw [hn3_0] at hsx2_eq hsx2_lt
  obtain ⟨sEnd, hend_run, hend_pc, hend_mem, hend_sp, _, _, hend_x2, _, _, hprEnd, hwrapEnd⟩ :=
    emit_sextet_ubfm h (idx0 := 39) (sextetIdx := n3 / 2 ^ 6 % 64) (by omega) rfl rfl rfl
      hmid_run hmid_pc' hmid_mem'
      (by simp only [List.length_append, List.length_cons, List.length_nil, seg1]; omega)
      hmid_x13 hmid_x2' hmid_w9' (by rw [evalBitfield_ubfm32_6_11, hsx2_eq]) hsx2_lt
  have hend_pc' : sEnd.pc = e.base + 168#64 := hend_pc
  have hend_mem' : sEnd.mem = e.state.mem.writeBytes (BitVec.ofNat 64 a.out) (written ++ seg) := by
    rw [hend_mem]; simp only [seg, seg1, List.append_assoc, List.cons_append, List.nil_append]
  have hend_x2' : sEnd.readReg64 (.gpr 2) = BitVec.ofNat 64 (a.out + (written ++ seg).length) := by
    rw [hend_x2]; simp only [seg, seg1, List.length_append, List.length_cons, List.length_nil, Nat.add_assoc]
  have hend_pres : PreservesRegs e.state sEnd :=
    preservesRegs_trans hs11_pres_all (preservesRegs_trans hprMid hprEnd)
  obtain ⟨f, hf_walk, hf_run, hf_pc, hf_mem, hf_x2, hf_pres⟩ :=
    exec_ret h (s := sEnd) hend_run hend_pc' hend_mem'
      (by simp only [List.length_append, List.length_cons, List.length_nil, seg] at hwlen ⊢; exact hwlen)
      hend_pres
  refine ⟨f, ?_, hf_run, hf_pc, hf_mem.trans hend_mem', hf_x2.trans hend_x2', hf_pres⟩
  have hev28 : mkEvent i70 s8 = evNoAccess (e.base + 112#64) s.sp := by
    simp only [mkEvent, i70, dataAccesses, evNoAccess, hs8_pc, hs8_sp']
  have hev29 : mkEvent i74 s9 = evLoad (e.base + 116#64) s.sp (BitVec.ofNat 64 (a.bytes + off) + 1#64) := by
    have h9_x0 : s9.readReg64 (.gpr 0) = BitVec.ofNat 64 (a.bytes + off) := hs8_x0'
    simp only [mkEvent, i74, dataAccesses, Arm64.evalAddrMode, Arm64.MemWidth.bytes, evLoad,
      hs9_pc, hs9_sp, h9_x0]
  have hev30 : mkEvent i78 s10 = evNoAccess (e.base + 120#64) s.sp := by
    simp only [mkEvent, i78, dataAccesses, evNoAccess, hs10_pc, hs10_sp]
  have hf_walk' : DWalk e.prog mkEvent 0 sEnd f [evNoAccess (e.base + 168#64) sMid.sp] := by
    rw [hend_sp] at hf_walk; exact hf_walk
  have hwalkEnd := hwrapEnd f _ hf_walk'
  have hwalkMid := hwrapMid f _ (by rw [hmid_sp] at hwalkEnd; exact hwalkEnd)
  rw [hs11_sp] at hwalkMid
  have hwalk28 :=
    step_at h.hfix hload8 hs8_run 28 (by omega) hs8_pc rfl rfl heval28 hev28
      (step_at h.hfix hs9_mem hs8_run 29 (by omega) hs9_pc rfl rfl heval29 hev29
        (step_at h.hfix hs10_mem hs8_run 30 (by omega) hs10_pc rfl rfl heval30 hev30 hwalkMid))
  have hwalk := hwrap4 f _ (hwrap8 f _ hwalk28)
  simp only [List.length_append, List.length_cons, List.length_nil, seg1,
    ← bv_addr_add a.out written.length 2,
    show BitVec.ofNat 64 (4 * 39) = 156#64 from rfl,
    show BitVec.ofNat 64 (4 * (39 + 1)) = 160#64 from rfl,
    show BitVec.ofNat 64 (4 * (39 + 2)) = 164#64 from rfl] at hwalk
  dsimp only [tailEvents]
  rw [hs4_sp] at hwalk
  dsimp only [b0, b1, b0_nat, b1_nat, n3] at hwalk
  simp only [show ¬((2 : Nat) = 0) by decide, show ¬((2 : Nat) = 1) by decide, ↓reduceIte]
  exact hwalk

/-! ## Loop induction & Full execution -/

private theorem exec_loop {e m a} (h : RunEnv e m a) :
    ∀ (q : Nat) {s : Arm64.State} {off : Nat} {written : List (BitVec 8)},
      s.status = .Running →
      s.pc = e.base + 8#64 →
      s.mem = e.state.mem.writeBytes (BitVec.ofNat 64 a.out) written →
      off + (a.n - off) = a.n →
      (a.n - off) / 3 = q →
      written.length + encodedLen (a.n - off) = encodedLen a.n →
      s.readReg64 (.gpr 0) = BitVec.ofNat 64 (a.bytes + off) →
      s.readReg64 (.gpr 1) = BitVec.ofNat 64 (a.n - off) →
      s.readReg64 (.gpr 2) = BitVec.ofNat 64 (a.out + written.length) →
      s.readReg64 (.gpr 13) = e.base + 172#64 →
      PreservesRegs e.state s →
      ∃ f : Arm64.State,
        DWalk e.prog mkEvent 0 s f (loopEvents e.base s.sp m a.bytes a.n a.out q off written.length) ∧
        f.status = .Running ∧ f.pc = ret e ∧
        f.mem = e.state.mem.writeBytes (BitVec.ofNat 64 a.out) (written ++ bvEncodeRange m (a.bytes + off) (a.n - off)) ∧
        f.readReg64 (.gpr 2) = BitVec.ofNat 64 (a.out + encodedLen a.n) ∧
        PreservesRegs e.state f := by
  intro q
  induction q with
  | zero =>
    intro s off written hrun hpc hmem hoff_n hq hwlen hx0 hx1 hx2 hx13 hpres
    have hrem_lt : a.n - off < 3 := by omega
    rw [loopEvents.eq_1]
    rcases (show a.n - off = 0 ∨ a.n - off = 1 ∨ a.n - off = 2 by omega) with h0 | h1 | h2
    · rw [h0] at hx1 hwlen ⊢
      have hlen_le : written.length ≤ encodedLen a.n := by omega
      obtain ⟨f, hwalk, hfrun, hfpc, hfmem, hfx2, hfpres⟩ :=
        exec_tail0 h hrun hpc hmem hlen_le hx1 hx2 hpres
      refine ⟨f, hwalk, hfrun, hfpc, ?_, ?_, hfpres⟩
      · rw [hfmem, bvEncodeRange_zero, List.append_nil]
      · rw [hfx2]; rw [show encodedLen 0 = 0 from rfl] at hwlen; rw [← hwlen, Nat.add_zero]
    · rw [h1] at hx1 hwlen ⊢
      have hoff_1 : off + 1 = a.n := by omega
      have hlen_2 : written.length + 2 ≤ encodedLen a.n := by
        rw [show encodedLen 1 = 2 from rfl] at hwlen; omega
      obtain ⟨f, hwalk, hfrun, hfpc, hfmem, hfx2, hfpres⟩ :=
        exec_tail1 h hrun hpc hmem hlen_2 hoff_1 hx0 hx1 hx2 hx13 hpres
      refine ⟨f, hwalk, hfrun, hfpc, ?_, ?_, hfpres⟩
      · rw [hfmem, bvEncodeRange_one]
      · rw [hfx2, List.length_append, List.length_cons, List.length_cons, List.length_nil]
        rw [show encodedLen 1 = 2 from rfl] at hwlen; rw [hwlen]
    · rw [h2] at hx1 hwlen ⊢
      have hoff_2 : off + 2 = a.n := by omega
      have hlen_3 : written.length + 3 ≤ encodedLen a.n := by
        rw [show encodedLen 2 = 3 from rfl] at hwlen; omega
      obtain ⟨f, hwalk, hfrun, hfpc, hfmem, hfx2, hfpres⟩ :=
        exec_tail2 h hrun hpc hmem hlen_3 hoff_2 hx0 hx1 hx2 hx13 hpres
      refine ⟨f, hwalk, hfrun, hfpc, ?_, ?_, hfpres⟩
      · rw [hfmem, bvEncodeRange_two]
      · rw [hfx2, show (written ++ _).length = encodedLen a.n by
          simp only [List.length_append, List.length_cons, List.length_nil]
          rw [show encodedLen 2 = 3 from rfl] at hwlen; exact hwlen]
  | succ q' ih =>
    intro s off written hrun hpc hmem hoff_n hq hwlen hx0 hx1 hx2 hx13 hpres
    have hrem3 : 3 ≤ a.n - off := by omega
    have hrem_split : a.n - off = (a.n - (off + 3)) + 3 := by omega
    have henc_split : encodedLen (a.n - off) = 4 + encodedLen (a.n - (off + 3)) := by
      rw [hrem_split, encodedLen_add3]
    have hlen_4 : written.length + 4 ≤ encodedLen a.n := by omega
    obtain ⟨s', hs'_run, hs'_pc, hs'_mem, hs'_sp, hs'_x0, hs'_x1, hs'_x2, hs'_x13, hpr', hwrap'⟩ :=
      exec_body h hrun hpc hmem hrem3 hoff_n hlen_4 hx0 hx1 hx2 hx13
    have hs'_x1' : s'.readReg64 (.gpr 1) = BitVec.ofNat 64 (a.n - (off + 3)) := by
      rw [hs'_x1, show a.n - off - 3 = a.n - (off + 3) by omega]
    have hlen_next :
        (written ++ [(sextetByte (((m (BitVec.ofNat 64 (a.bytes + off))).toNat * 2 ^ 16 +
            (m (BitVec.ofNat 64 (a.bytes + off + 1))).toNat * 2 ^ 8 +
            (m (BitVec.ofNat 64 (a.bytes + off + 2))).toNat) / 2 ^ 18)).toBitVec,
          (sextetByte (((m (BitVec.ofNat 64 (a.bytes + off))).toNat * 2 ^ 16 +
            (m (BitVec.ofNat 64 (a.bytes + off + 1))).toNat * 2 ^ 8 +
            (m (BitVec.ofNat 64 (a.bytes + off + 2))).toNat) / 2 ^ 12 % 64)).toBitVec,
          (sextetByte (((m (BitVec.ofNat 64 (a.bytes + off))).toNat * 2 ^ 16 +
            (m (BitVec.ofNat 64 (a.bytes + off + 1))).toNat * 2 ^ 8 +
            (m (BitVec.ofNat 64 (a.bytes + off + 2))).toNat) / 2 ^ 6 % 64)).toBitVec,
          (sextetByte (((m (BitVec.ofNat 64 (a.bytes + off))).toNat * 2 ^ 16 +
            (m (BitVec.ofNat 64 (a.bytes + off + 1))).toNat * 2 ^ 8 +
            (m (BitVec.ofNat 64 (a.bytes + off + 2))).toNat) % 64)).toBitVec]).length +
          encodedLen (a.n - (off + 3)) = encodedLen a.n := by
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    obtain ⟨f, hwalk_next, hfrun, hfpc, hfmem, hfx2, hfpres⟩ :=
      ih hs'_run hs'_pc hs'_mem (by omega) (by omega) hlen_next hs'_x0 hs'_x1' hs'_x2 hs'_x13
        (preservesRegs_trans hpres hpr')
    refine ⟨f, ?_, hfrun, hfpc, ?_, hfx2, hfpres⟩
    · rw [loopEvents.eq_2]
      have hwalk := hwrap' f _ hwalk_next
      have hlen_w : (written ++ [(sextetByte (((m (BitVec.ofNat 64 (a.bytes + off))).toNat * 2 ^ 16 +
            (m (BitVec.ofNat 64 (a.bytes + off + 1))).toNat * 2 ^ 8 +
            (m (BitVec.ofNat 64 (a.bytes + off + 2))).toNat) / 2 ^ 18)).toBitVec,
          (sextetByte (((m (BitVec.ofNat 64 (a.bytes + off))).toNat * 2 ^ 16 +
            (m (BitVec.ofNat 64 (a.bytes + off + 1))).toNat * 2 ^ 8 +
            (m (BitVec.ofNat 64 (a.bytes + off + 2))).toNat) / 2 ^ 12 % 64)).toBitVec,
          (sextetByte (((m (BitVec.ofNat 64 (a.bytes + off))).toNat * 2 ^ 16 +
            (m (BitVec.ofNat 64 (a.bytes + off + 1))).toNat * 2 ^ 8 +
            (m (BitVec.ofNat 64 (a.bytes + off + 2))).toNat) / 2 ^ 6 % 64)).toBitVec,
          (sextetByte (((m (BitVec.ofNat 64 (a.bytes + off))).toNat * 2 ^ 16 +
            (m (BitVec.ofNat 64 (a.bytes + off + 1))).toNat * 2 ^ 8 +
            (m (BitVec.ofNat 64 (a.bytes + off + 2))).toNat) % 64)).toBitVec]).length = written.length + 4 := by
        simp only [List.length_append, List.length_cons, List.length_nil]
      rw [hs'_sp, hlen_w] at hwalk
      exact hwalk
    · rw [hfmem, List.append_assoc]
      congr 2
      have henc := bvEncodeRange_add3 m (a.bytes + off) (a.n - (off + 3))
      rw [← hrem_split, show a.bytes + off + 3 = a.bytes + (off + 3) by omega,
        show a.bytes + off + 1 = a.bytes + (off + 1) by omega,
        show a.bytes + off + 2 = a.bytes + (off + 2) by omega] at henc
      exact henc.symm

theorem exec_full {e m a} (h : RunEnv e m a) :
    ∃ f : Arm64.State,
      DWalk e.prog mkEvent 0 e.state f (fullEvents e.base e.state.sp m a) ∧
      f.status = .Running ∧
      f.pc = ret e ∧
      f.mem = e.state.mem.writeBytes (BitVec.ofNat 64 a.out) (bvEncodeRange m a.bytes a.n) ∧
      f.readReg64 (.gpr 2) = BitVec.ofNat 64 (a.out + encodedLen a.n) ∧
      PreservesRegs e.state f := by
  obtain ⟨s2, hs2_run, hs2_pc, hs2_mem, hs2_sp, hs2_x0, hs2_x1, hs2_x2, hs2_x13, hpr2, hwrap2⟩ :=
    exec_entry h
  have hx0' : s2.readReg64 (.gpr 0) = BitVec.ofNat 64 (a.bytes + 0) := by simpa using hs2_x0
  have hx1' : s2.readReg64 (.gpr 1) = BitVec.ofNat 64 (a.n - 0) := by simpa using hs2_x1
  have hx2' : s2.readReg64 (.gpr 2) = BitVec.ofNat 64 (a.out + ([] : List (BitVec 8)).length) := by
    simpa using hs2_x2
  have hs2_mem' : s2.mem = e.state.mem.writeBytes (BitVec.ofNat 64 a.out) [] := hs2_mem
  obtain ⟨f, hwalk, hfrun, hfpc, hfmem, hfx2, hfpres⟩ :=
    exec_loop h (a.n / 3) (s := s2) (off := 0) (written := [])
      hs2_run hs2_pc hs2_mem' (by omega) (by simp) (by simp)
      hx0' hx1' hx2' hs2_x13 hpr2
  refine ⟨f, ?_, hfrun, hfpc, by simpa using hfmem, hfx2, hfpres⟩
  dsimp only [fullEvents]
  have hfull := hwrap2 f _ hwalk
  rwa [hs2_sp] at hfull

end Lantern.Proofs.ARM64.lantern_base64url
