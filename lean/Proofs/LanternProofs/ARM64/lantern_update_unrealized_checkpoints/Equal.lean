import LanternReference.UpdateUnrealizedCheckpoints
import LanternModels.ARM64.lantern_update_unrealized_checkpointsImage
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers

/-!
ARM64 (`Armv8.0-A`, AAPCS64) formal verification (`equal`, `publicTrace`, `nonVacuity`) for
`lantern_update_unrealized_checkpoints` (`fork` object, 23 words / 92 bytes,
presets `mainnet` and `minimal`, all 8 forks `phase0`..`gloas`, all 3 OSes `linux`/`windows`/`macos`).
-/
namespace Lantern.ARM64.lantern_update_unrealized_checkpoints

open Arm64
open Lantern.Models
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_update_unrealized_checkpoints
open Lantern.Reference
open Lantern.Reference.UpdateUnrealizedCheckpoints
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem

abbrev spec := Lantern.Reference.UpdateUnrealizedCheckpoints.spec
abbrev argsList := Lantern.Reference.UpdateUnrealizedCheckpoints.argsList

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 23

private theorem words0_size : words0.size = 23 := by decide

private abbrev iAddJ : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 3#5) (.gpr 0#5) 0x68#12 false
private abbrev iAddF : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 3#5) (.gpr 0#5) 0x90#12 false
private abbrev iLdrSrc0 (r : BitVec 5) : Arm64.Instr := .ldr .W64 .X64 false (.gpr 16#5) (.Offset (.gpr r) 0#64)
private abbrev iLdrDst0 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 17#5) (.Offset (.gpr 3#5) 0#64)
private abbrev iCmp : Arm64.Instr := .addSubShift .W64 .SUBS .xzr (.gpr 16#5) (.gpr 17#5) .LSL 0
private abbrev iBls : Arm64.Instr := .bCond .LS 0x1c#64
private abbrev iLdp0 (r : BitVec 5) : Arm64.Instr := .ldp .W64 false (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr r) 0#64)
private abbrev iStp0 : Arm64.Instr := .stp .W64 (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr 3#5) 0#64)
private abbrev iLdp1 (r : BitVec 5) : Arm64.Instr := .ldp .W64 false (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr r) 0x10#64)
private abbrev iStp1 : Arm64.Instr := .stp .W64 (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr 3#5) 0x10#64)
private abbrev iLdr4 (r : BitVec 5) : Arm64.Instr := .ldr .W64 .X64 false (.gpr 16#5) (.Offset (.gpr r) 0x20#64)
private abbrev iStr4 : Arm64.Instr := .str .X64 (.gpr 16#5) (.Offset (.gpr 3#5) 0x20#64)
private abbrev iRet : Arm64.Instr := .ret (.gpr 30#5)

private theorem dec_00 : Arm64.decode words0[0] = some iAddJ := by decide
private theorem dec_01 : Arm64.decode words0[1] = some (iLdrSrc0 1#5) := by decide
private theorem dec_02 : Arm64.decode words0[2] = some iLdrDst0 := by decide
private theorem dec_03 : Arm64.decode words0[3] = some iCmp := by decide
private theorem dec_04 : Arm64.decode words0[4] = some iBls := by decide
private theorem dec_05 : Arm64.decode words0[5] = some (iLdp0 1#5) := by decide
private theorem dec_06 : Arm64.decode words0[6] = some iStp0 := by decide
private theorem dec_07 : Arm64.decode words0[7] = some (iLdp1 1#5) := by decide
private theorem dec_08 : Arm64.decode words0[8] = some iStp1 := by decide
private theorem dec_09 : Arm64.decode words0[9] = some (iLdr4 1#5) := by decide
private theorem dec_10 : Arm64.decode words0[10] = some iStr4 := by decide
private theorem dec_11 : Arm64.decode words0[11] = some iAddF := by decide
private theorem dec_12 : Arm64.decode words0[12] = some (iLdrSrc0 2#5) := by decide
private theorem dec_13 : Arm64.decode words0[13] = some iLdrDst0 := by decide
private theorem dec_14 : Arm64.decode words0[14] = some iCmp := by decide
private theorem dec_15 : Arm64.decode words0[15] = some iBls := by decide
private theorem dec_16 : Arm64.decode words0[16] = some (iLdp0 2#5) := by decide
private theorem dec_17 : Arm64.decode words0[17] = some iStp0 := by decide
private theorem dec_18 : Arm64.decode words0[18] = some (iLdp1 2#5) := by decide
private theorem dec_19 : Arm64.decode words0[19] = some iStp1 := by decide
private theorem dec_20 : Arm64.decode words0[20] = some (iLdr4 2#5) := by decide
private theorem dec_21 : Arm64.decode words0[21] = some iStr4 := by decide
private theorem dec_22 : Arm64.decode words0[22] = some iRet := by decide

def mkEv (inst : Arm64.Instr) (s : Arm64.State) : Event :=
  { pc := s.pc
    low := s.sp
    accesses := dataAccesses inst s
    target := match inst with
      | .bl offset => some (s.pc + offset)
      | .blr rn => some (s.readReg64 rn)
      | _ => none }

def HasImage (e : Env) : Prop :=
  e.prog = Arm64.Program.ofWords e.base words0.toList ∧
  e.textBytes = 4 * words0.size ∧
  e.mkEvent = mkEv ∧
  e.entryOffset = 0

def fixEnv (e : Env) : Prop := HasImage e

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.ARM64.Contract.machine spec argsList fixEnv

private def pubFilter (e : Env) (p : Lantern.Reference.Address) : Bool :=
  !(decide (Lantern.Proofs.ARM64.Contract.stack e p)) &&
    !(decide (Lantern.Proofs.ARM64.Contract.image e p))

private theorem pubFilter_eq {e₁ e₂ : Env} (hpub : SamePublic e₁ e₂) :
    pubFilter e₁ = pubFilter e₂ := by
  rcases hpub with ⟨hbase, htb, _, hsb, _, hsp, _⟩
  funext p
  simp [pubFilter, Lantern.Proofs.ARM64.Contract.stack, Lantern.Proofs.ARM64.Contract.image,
    Within, hbase, htb, hsb, hsp]

private theorem dataBytes_append (e : Env) (w : Bool) (xs ys : List Event) :
    dataBytes e w (xs ++ ys) = dataBytes e w xs ++ dataBytes e w ys := by
  simp [dataBytes, List.flatMap_append, List.filter_append]

private theorem calls_append (e : Env) (xs ys : List Event) :
    calls e (xs ++ ys) = calls e xs ++ calls e ys := by
  simp [calls, List.filterMap_append]

private theorem dataBytes_single (e : Env) (ev : Event) (w : Bool) (base len : Nat)
    (hfit : Fits base len) (hacc : ev.accesses = [⟨w, addr base, len⟩]) :
    dataBytes e w [ev] =
      ((List.range len).map (fun j => addr (base + j))).filter (pubFilter e) := by
  have hmap : (List.range len).map (fun j => addr base + BitVec.ofNat 64 j) =
      (List.range len).map (fun j => addr (base + j)) := by
    apply List.map_congr_left
    intro j hj
    rw [List.mem_range] at hj
    exact addr_add_nat base j (by unfold Fits at hfit; omega)
  cases w <;>
    simp [dataBytes, hacc, DataAccess.addresses, hmap] <;> rfl

private theorem dataBytes_pair (e : Env) (ev : Event) (w : Bool) (b1 b2 : Nat)
    (hfit1 : Fits b1 8) (hfit2 : Fits b2 8)
    (hacc : ev.accesses = [⟨w, addr b1, 8⟩, ⟨w, addr b2, 8⟩]) :
    dataBytes e w [ev] =
      ((List.range 8).map (fun j => addr (b1 + j)) ++
       (List.range 8).map (fun j => addr (b2 + j))).filter (pubFilter e) := by
  have hmap1 : (List.range 8).map (fun j => addr b1 + BitVec.ofNat 64 j) =
      (List.range 8).map (fun j => addr (b1 + j)) := by
    apply List.map_congr_left; intro j hj; rw [List.mem_range] at hj
    exact addr_add_nat b1 j (by unfold Fits at hfit1; omega)
  have hmap2 : (List.range 8).map (fun j => addr b2 + BitVec.ofNat 64 j) =
      (List.range 8).map (fun j => addr (b2 + j)) := by
    apply List.map_congr_left; intro j hj; rw [List.mem_range] at hj
    exact addr_add_nat b2 j (by unfold Fits at hfit2; omega)
  cases w <;>
    simp [dataBytes, hacc, DataAccess.addresses, hmap1, hmap2, List.filter_append] <;> rfl

/-! ## Arithmetic, Memory & Checkpoint Helpers -/

private theorem sub_carry64_sum (x y : BitVec 64) :
    (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).toNat = 2 ^ 64 + x.toNat - y.toNat := by
  have hx := x.isLt; have hy := y.isLt
  have hx65 : (x.setWidth 65).toNat = x.toNat := by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  have hy65 : ((~~~y).setWidth 65).toNat = 2 ^ 64 - 1 - y.toNat := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_not]; exact Nat.mod_eq_of_lt (by omega)
  have hsum1 : ((~~~y).setWidth 65 + x.setWidth 65).toNat = 2 ^ 64 - 1 - y.toNat + x.toNat := by
    rw [BitVec.toNat_add, hy65, hx65]; exact Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_add, show (1#65 : BitVec 65).toNat = 1 from rfl, hsum1,
    Nat.mod_eq_of_lt (by omega)]
  omega

private theorem addWithCarry64_sub_c (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).2.c = decide (y.toNat ≤ x.toNat) := by
  unfold AddWithCarry64; dsimp only
  change (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).msb = decide (y.toNat ≤ x.toNat)
  have hx := x.isLt; have hy := y.isLt
  rw [BitVec.msb_eq_decide, sub_carry64_sum]
  by_cases h : y.toNat ≤ x.toNat <;> simp [h] <;> omega

private theorem addWithCarry64_sub_z (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).2.z = decide (x = y) := by
  unfold AddWithCarry64; dsimp only
  change ((1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).truncate 64 == 0#64) = decide (x = y)
  have hres : (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).truncate 64 = x - y := by
    apply BitVec.eq_of_toNat_eq
    dsimp only [BitVec.truncate]
    have hx := x.isLt; have hy := y.isLt
    rw [BitVec.toNat_setWidth, sub_carry64_sum, BitVec.toNat_sub,
      show 2 ^ 64 + x.toNat - y.toNat = 2 ^ 64 - y.toNat + x.toNat by omega]
  rw [hres]
  by_cases h : x = y
  · subst h; simp
  · have hne : x - y ≠ 0#64 := fun heq => h (by bv_omega)
    simp [h, beq_false_of_ne hne]

private theorem cond_ls_cmp (x y : BitVec 64) :
    ConditionHolds .LS (AddWithCarry64 x (~~~y) true).2 = decide (x.toNat ≤ y.toNat) := by
  simp only [ConditionHolds, addWithCarry64_sub_c, addWithCarry64_sub_z]
  by_cases hle : x.toNat ≤ y.toNat
  · by_cases heq : x = y
    · subst heq; simp
    · have hnot : ¬(y.toNat ≤ x.toNat) := fun h =>
        heq (BitVec.eq_of_toNat_eq (Nat.le_antisymm hle h))
      simp [hle, hnot]
  · have hge : y.toNat ≤ x.toNat := by omega
    have hne : x ≠ y := fun h => hle (by subst h; omega)
    simp [hle, hge, hne]

private theorem regFile_read_write_ne (rf : RegFile) {i j : BitVec 5} (v : BitVec 64) (h : i ≠ j) :
    (rf.write j v).read i = rf.read i := by
  simp [RegFile.read, RegFile.write, h]

private theorem regFile_read_write_same (rf : RegFile) (i : BitVec 5) (v : BitVec 64) :
    (rf.write i v).read i = v := by
  simp [RegFile.read, RegFile.write]

private theorem canWrite_write64 (m : Arm64.Memory) (a v p : BitVec 64) :
    (m.write64 a v).canWrite p 1 = m.canWrite p 1 := by
  simp [Arm64.Memory.canWrite, Arm64.Memory.allPerm, perm_write64]

private theorem canRead_mono_write64 (m : Arm64.Memory) (a v p : BitVec 64)
    (h : m.canRead p 1 = true) : (m.write64 a v).canRead p 1 = true := by
  simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Bool.and_true, Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
  exact ⟨by rw [perm_write64]; exact h.1, isLazyFree_write64_false m a p v h.2⟩

private theorem codeLoaded_write64 (base : BitVec 64) (words : Array (BitVec 32))
    (m : Arm64.Memory) (wBase : Nat) (hWFit : Fits wBase 8) (v : BitVec 64)
    (hnot : ∀ i < 4 * words.size, ¬Within wBase 8 (base + BitVec.ofNat 64 i))
    (hload : (Arm64.Program.ofWords base words.toList).CodeLoaded m) :
    (Arm64.Program.ofWords base words.toList).CodeLoaded (m.write64 (addr wBase) v) := by
  rw [Arm64.Program.CodeLoaded] at hload ⊢
  rcases hload with ⟨halign, hfit, hbytes⟩
  have hlen : (Arm64.Program.ofWords base words.toList).code.length = 4 * words.size := by
    simpa [Array.length_toList] using ofWords_code_length base words.toList
  refine ⟨halign, hfit, fun i hi => ?_⟩
  have hi' : i < 4 * words.size := by omega
  have hbi : (Arm64.Program.ofWords base words.toList).base + BitVec.ofNat 64 i =
      base + BitVec.ofNat 64 i := rfl
  rw [hbi, read8_write64_outside m wBase hWFit v _ (hnot i hi'), perm_write64]
  exact ⟨(hbytes i hi).1, (hbytes i hi).2.1, isLazyFree_write64_false m (addr wBase) _ v (hbytes i hi).2.2⟩

private theorem read64_toNat_of_bytes (mem : Arm64.Memory) (m : Lantern.Reference.Memory) (a : Nat)
    (h : ∀ j < 8, mem.read8 (addr (a + j)) = m (addr (a + j))) :
    (mem.read64 (addr a)).toNat = u64At m a := by
  have h1 := read64_toNat_eq_u64At mem (fun p => mem.read8 p) (fun _ => rfl) a
  rw [h1]
  have go : ∀ (n off : Nat), (∀ j < n, mem.read8 (addr (off + j)) = m (addr (off + j))) →
      readLE (fun p => mem.read8 p) off n = readLE m off n := by
    intro n
    induction n with
    | zero => intro _ _; rfl
    | succ n ih =>
      intro off hb
      have h0 : byteAt (fun p => mem.read8 p) off = byteAt m off := by
        simp only [byteAt]; exact congrArg UInt8.ofBitVec (by simpa using hb 0 (by omega))
      have hrest := ih (off + 1) (fun j hj => by
        rw [show off + 1 + j = off + (j + 1) by omega]; exact hb (j + 1) (by omega))
      simp only [readLE, h0, hrest]
  exact go 8 a h

private theorem extractLsb_append_0 {n : Nat} (hi : BitVec n) (lo : BitVec 8) :
    (hi ++ lo).extractLsb' 0 8 = lo := by
  ext i hi'
  simp [BitVec.getElem_extractLsb', BitVec.getLsbD_append, hi']

private theorem extractLsb_append_succ {n : Nat} (hi : BitVec n) (lo : BitVec 8) (k : Nat) :
    (hi ++ lo).extractLsb' (8 * (k + 1)) 8 = hi.extractLsb' (8 * k) 8 := by
  ext i hi'
  have hnlt : ¬(8 * (k + 1) + i < 8) := by omega
  have hsub : 8 * (k + 1) + i - 8 = 8 * k + i := by omega
  simp [BitVec.getElem_extractLsb', BitVec.getLsbD_append, hnlt, hsub]

private theorem extractLsb_self8 (x : BitVec 8) : x.extractLsb' 0 8 = x := by
  ext i hi'; simp

private theorem read64_eq_append (mSrc : Arm64.Memory) (src : Nat) (hSrc : Fits src 8) :
    mSrc.read64 (addr src) =
      mSrc.read8 (addr (src + 7)) ++ mSrc.read8 (addr (src + 6)) ++ mSrc.read8 (addr (src + 5)) ++
      mSrc.read8 (addr (src + 4)) ++ mSrc.read8 (addr (src + 3)) ++ mSrc.read8 (addr (src + 2)) ++
      mSrc.read8 (addr (src + 1)) ++ mSrc.read8 (addr src) := by
  have ha : ∀ k < 8, addr src + BitVec.ofNat 64 k = addr (src + k) := fun k hk =>
    addr_add_nat src k (by unfold Fits at hSrc; omega)
  have h0 : addr src + 0#64 = addr src := by simp
  simp only [Arm64.Memory.read64, h0, ha 1 (by omega), ha 2 (by omega), ha 3 (by omega),
    ha 4 (by omega), ha 5 (by omega), ha 6 (by omega), ha 7 (by omega)]

private theorem write64_read64_eq_read8 (mDst mSrc : Arm64.Memory) (dst src : Nat)
    (hDst : Fits dst 8) (hSrc : Fits src 8) (j : Nat) (hj : j < 8) :
    (mDst.write64 (addr dst) (mSrc.read64 (addr src))).read8 (addr (dst + j)) =
      mSrc.read8 (addr (src + j)) := by
  rw [read8_write64_byte mDst dst hDst _ j hj, read64_eq_append mSrc src hSrc]
  have hc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact extractLsb_append_0 _ _
  · exact (extractLsb_append_succ _ _ 0).trans (extractLsb_append_0 _ _)
  · exact (extractLsb_append_succ _ _ 1).trans ((extractLsb_append_succ _ _ 0).trans (extractLsb_append_0 _ _))
  · exact (extractLsb_append_succ _ _ 2).trans ((extractLsb_append_succ _ _ 1).trans ((extractLsb_append_succ _ _ 0).trans (extractLsb_append_0 _ _)))
  · exact (extractLsb_append_succ _ _ 3).trans ((extractLsb_append_succ _ _ 2).trans ((extractLsb_append_succ _ _ 1).trans ((extractLsb_append_succ _ _ 0).trans (extractLsb_append_0 _ _))))
  · exact (extractLsb_append_succ _ _ 4).trans ((extractLsb_append_succ _ _ 3).trans ((extractLsb_append_succ _ _ 2).trans ((extractLsb_append_succ _ _ 1).trans ((extractLsb_append_succ _ _ 0).trans (extractLsb_append_0 _ _)))))
  · exact (extractLsb_append_succ _ _ 5).trans ((extractLsb_append_succ _ _ 4).trans ((extractLsb_append_succ _ _ 3).trans ((extractLsb_append_succ _ _ 2).trans ((extractLsb_append_succ _ _ 1).trans ((extractLsb_append_succ _ _ 0).trans (extractLsb_append_0 _ _))))))
  · exact (extractLsb_append_succ _ _ 6).trans ((extractLsb_append_succ _ _ 5).trans ((extractLsb_append_succ _ _ 4).trans ((extractLsb_append_succ _ _ 3).trans ((extractLsb_append_succ _ _ 2).trans ((extractLsb_append_succ _ _ 1).trans ((extractLsb_append_succ _ _ 0).trans (extractLsb_self8 _)))))))

private theorem write5_mem_read8 (mSrc m0 m1 m2 m3 m4 m5 : Arm64.Memory) (dst src : Nat)
    (hDst : Fits dst 40) (hSrc : Fits src 40)
    (hm1 : m1 = m0.write64 (addr dst) (mSrc.read64 (addr src)))
    (hm2 : m2 = m1.write64 (addr (dst + 8)) (mSrc.read64 (addr (src + 8))))
    (hm3 : m3 = m2.write64 (addr (dst + 16)) (mSrc.read64 (addr (src + 16))))
    (hm4 : m4 = m3.write64 (addr (dst + 24)) (mSrc.read64 (addr (src + 24))))
    (hm5 : m5 = m4.write64 (addr (dst + 32)) (mSrc.read64 (addr (src + 32)))) :
    ∀ i < 40, m5.read8 (addr (dst + i)) = mSrc.read8 (addr (src + i)) := by
  have hDF0 : Fits dst 8 := by unfold Fits at hDst ⊢; omega
  have hDF1 : Fits (dst + 8) 8 := by unfold Fits at hDst ⊢; omega
  have hDF2 : Fits (dst + 16) 8 := by unfold Fits at hDst ⊢; omega
  have hDF3 : Fits (dst + 24) 8 := by unfold Fits at hDst ⊢; omega
  have hDF4 : Fits (dst + 32) 8 := by unfold Fits at hDst ⊢; omega
  have hSF0 : Fits src 8 := by unfold Fits at hSrc ⊢; omega
  have hSF1 : Fits (src + 8) 8 := by unfold Fits at hSrc ⊢; omega
  have hSF2 : Fits (src + 16) 8 := by unfold Fits at hSrc ⊢; omega
  have hSF3 : Fits (src + 24) 8 := by unfold Fits at hSrc ⊢; omega
  have hSF4 : Fits (src + 32) 8 := by unfold Fits at hSrc ⊢; omega
  intro i hi
  by_cases h32 : 32 ≤ i
  · rw [hm5, show dst + i = (dst + 32) + (i - 32) by omega,
        show src + i = (src + 32) + (i - 32) by omega]
    exact write64_read64_eq_read8 m4 mSrc (dst + 32) (src + 32) hDF4 hSF4 (i - 32) (by omega)
  · have hnot4 : ¬Within (dst + 32) 8 (addr (dst + i)) := by
      unfold Within
      have hlt : dst + i < 2 ^ 64 := by unfold Fits at hDst; omega
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; exact fun ⟨_, _⟩ => by omega
    rw [hm5, read8_write64_outside m4 (dst + 32) hDF4 _ _ hnot4]
    by_cases h24 : 24 ≤ i
    · rw [hm4, show dst + i = (dst + 24) + (i - 24) by omega,
          show src + i = (src + 24) + (i - 24) by omega]
      exact write64_read64_eq_read8 m3 mSrc (dst + 24) (src + 24) hDF3 hSF3 (i - 24) (by omega)
    · have hnot3 : ¬Within (dst + 24) 8 (addr (dst + i)) := by
        unfold Within
        have hlt : dst + i < 2 ^ 64 := by unfold Fits at hDst; omega
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; exact fun ⟨_, _⟩ => by omega
      rw [hm4, read8_write64_outside m3 (dst + 24) hDF3 _ _ hnot3]
      by_cases h16 : 16 ≤ i
      · rw [hm3, show dst + i = (dst + 16) + (i - 16) by omega,
            show src + i = (src + 16) + (i - 16) by omega]
        exact write64_read64_eq_read8 m2 mSrc (dst + 16) (src + 16) hDF2 hSF2 (i - 16) (by omega)
      · have hnot2 : ¬Within (dst + 16) 8 (addr (dst + i)) := by
          unfold Within
          have hlt : dst + i < 2 ^ 64 := by unfold Fits at hDst; omega
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; exact fun ⟨_, _⟩ => by omega
        rw [hm3, read8_write64_outside m2 (dst + 16) hDF2 _ _ hnot2]
        by_cases h8 : 8 ≤ i
        · rw [hm2, show dst + i = (dst + 8) + (i - 8) by omega,
              show src + i = (src + 8) + (i - 8) by omega]
          exact write64_read64_eq_read8 m1 mSrc (dst + 8) (src + 8) hDF1 hSF1 (i - 8) (by omega)
        · have hnot1 : ¬Within (dst + 8) 8 (addr (dst + i)) := by
            unfold Within
            have hlt : dst + i < 2 ^ 64 := by unfold Fits at hDst; omega
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; exact fun ⟨_, _⟩ => by omega
          rw [hm2, read8_write64_outside m1 (dst + 8) hDF1 _ _ hnot1, hm1]
          exact write64_read64_eq_read8 m0 mSrc dst src hDF0 hSF0 i (by omega)

private theorem u64At_eq_of_bytes (m₁ m₂ : Lantern.Reference.Memory) (b₁ b₂ : Nat)
    (h : ∀ j < 8, m₁ (addr (b₁ + j)) = m₂ (addr (b₂ + j))) :
    u64At m₁ b₁ = u64At m₂ b₂ := by
  have go : ∀ (n o₁ o₂ : Nat), (∀ j < n, m₁ (addr (o₁ + j)) = m₂ (addr (o₂ + j))) →
      readLE m₁ o₁ n = readLE m₂ o₂ n := by
    intro n
    induction n with
    | zero => intro _ _ _; rfl
    | succ n ih =>
      intro o₁ o₂ hb
      have h0 : byteAt m₁ o₁ = byteAt m₂ o₂ := by
        simp only [byteAt]; exact congrArg UInt8.ofBitVec (by simpa using hb 0 (by omega))
      have hrest := ih (o₁ + 1) (o₂ + 1) (fun j hj => by
        rw [show o₁ + 1 + j = o₁ + (j + 1) by omega, show o₂ + 1 + j = o₂ + (j + 1) by omega]
        exact hb (j + 1) (by omega))
      simp only [readLE, h0, hrest]
  exact go 8 b₁ b₂ h

private theorem holdsCheckpoint_of_mem_eq {m₁ m₂ : Lantern.Reference.Memory} {dst : Nat}
    {cp : EthLib.Consensus.Checkpoint} (h : HoldsCheckpoint m₁ dst cp)
    (heq : ∀ i < 40, m₂ (addr (dst + i)) = m₁ (addr (dst + i))) :
    HoldsCheckpoint m₂ dst cp := by
  refine ⟨?_, fun i => ?_⟩
  · have hu := u64At_eq_of_bytes m₂ m₁ dst dst (fun j hj => heq j (by omega))
    simpa [CHECKPOINT_EPOCH] using hu.trans h.1
  · have hb := h.2 i
    simp only [CHECKPOINT_ROOT, byteAt] at hb ⊢
    have hi8 : m₂ (addr (dst + 8 + i.val)) = m₁ (addr (dst + 8 + i.val)) := by
      rw [Nat.add_assoc]; exact heq (8 + i.val) (by omega)
    rw [hi8]; exact hb

private theorem holdsCheckpoint_of_copy (m₁ m₂ : Lantern.Reference.Memory) (dst src : Nat)
    (h : ∀ i < 40, m₁ (addr (dst + i)) = m₂ (addr (src + i))) :
    HoldsCheckpoint m₁ dst (checkpointAt m₂ src) := by
  refine ⟨?_, fun i => ?_⟩
  · simp only [checkpointAt, CHECKPOINT_EPOCH, Nat.add_zero]
    rw [UInt64.toNat_ofNat_of_lt' (Lantern.Reference.UpdateUnrealizedCheckpoints.u64At_lt m₂ src)]
    exact u64At_eq_of_bytes m₁ m₂ dst src (fun j hj => h j (by omega))
  · have hc := (holdsCheckpoint_checkpointAt m₂ src).2 i
    dsimp only [CHECKPOINT_ROOT, byteAt] at hc ⊢
    rw [← hc]
    have hbi : m₁ (addr (dst + 8 + i.val)) = m₂ (addr (src + 8 + i.val)) := by
      rw [Nat.add_assoc, Nat.add_assoc]; exact h (8 + i.val) (by omega)
    exact congrArg UInt8.ofBitVec hbi

/-! ## DSeg Infrastructure & Step Lemmas -/

private inductive DSeg (prog : Arm64.Program) (mkEv : Arm64.Instr → Arm64.State → Event) :
    Arm64.State → Arm64.State → List Event → Prop
  | nil (s : Arm64.State) : DSeg prog mkEv s s []
  | step {s t u : Arm64.State} {i : Arm64.Instr} {evs : List Event}
      (running : s.status = .Running)
      (fetched : prog.fetchMem s.mem s.pc = some i)
      (nr : isReturn i = false)
      (nc : isCall i = false)
      (hs1 : t = prog.evalInst i s)
      (rest : DSeg prog mkEv t u evs) :
      DSeg prog mkEv s u (mkEv i s :: evs)

private theorem dseg_append {prog : Arm64.Program} {mkEv : Arm64.Instr → Arm64.State → Event}
    {s t u : Arm64.State} {evs1 evs2 : List Event}
    (a : DSeg prog mkEv s t evs1) (b : DSeg prog mkEv t u evs2) :
    DSeg prog mkEv s u (evs1 ++ evs2) := by
  induction a with
  | nil _ => exact b
  | step r f nr nc hs1 _ ih => exact .step r f nr nc hs1 (ih b)

private theorem dseg_to_dwalk {prog : Arm64.Program} {mkEv : Arm64.Instr → Arm64.State → Event}
    {s t f : Arm64.State} {evs1 evs2 : List Event}
    (a : DSeg prog mkEv s t evs1) (b : DWalk prog mkEv 0 t f evs2) :
    DWalk prog mkEv 0 s f (evs1 ++ evs2) := by
  induction a with
  | nil _ => exact b
  | step r f' nr nc hs1 _ ih =>
    subst hs1
    exact dwalk_flat_step r f' nr nc (ih b)

private theorem step_add_imm (prog : Arm64.Program) (s : Arm64.State) (imm : BitVec 12) :
    let s' := prog.evalInst (.addSubImm .W64 .ADD (.gpr 3#5) (.gpr 0#5) imm false) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 3#5) = s.readReg64 (.gpr 0#5) + imm.zeroExtend 64 ∧
    (∀ k : BitVec 5, k ≠ 3#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst (.addSubImm .W64 .ADD (.gpr 3#5) (.gpr 0#5) imm false) s =
      (s.writeReg64 (.gpr 3#5) (s.readReg64 (.gpr 0#5) + imm.zeroExtend 64)).advancePC := by
    unfold Arm64.Program.evalInst Arm64.execInstWithSvc execAddSubImm evalAddSub
      Arm64.State.readReg Arm64.State.writeReg
    simp only [Bool.false_eq_true, ↓reduceIte, addWithCarry64_false_res]
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => ?_⟩
  · change (s.writeReg64 (.gpr 3#5) _).readReg64 (.gpr 3#5) = _
    exact writeReg64_readReg64_same _ 3#5 (by decide) _
  · change (s.writeReg64 (.gpr 3#5) _).readReg64 (.gpr k) = _
    exact writeReg64_readReg64_diff _ _ _ _ hk

private theorem step_ldr_off (prog : Arm64.Program) (s : Arm64.State)
    (rt rn : BitVec 5) (off : BitVec 64)
    (hrt : rt ≠ 31#5)
    (hcan : s.mem.canRead (s.readReg64 (.gpr rn) + off) 8 = true) :
    let s' := prog.evalInst (.ldr .W64 .X64 false (.gpr rt) (.Offset (.gpr rn) off)) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr rt) = s.mem.read64 (s.readReg64 (.gpr rn) + off) ∧
    (∀ k : BitVec 5, k ≠ rt → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst (.ldr .W64 .X64 false (.gpr rt) (.Offset (.gpr rn) off)) s =
      (s.writeReg64 (.gpr rt) (s.mem.read64 (s.readReg64 (.gpr rn) + off))).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execLdr, checkAddrSPAligned,
      checkRegSPAligned, evalAddrMode, AddrMode.baseReg, Arm64.State.writeReg,
      Arm64.MemWidth.bytes, Arm64.Memory.readSized, hcan,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => ?_⟩
  · change (s.writeReg64 (.gpr rt) _).readReg64 (.gpr rt) = _
    exact writeReg64_readReg64_same _ _ hrt _
  · change (s.writeReg64 (.gpr rt) _).readReg64 (.gpr k) = _
    exact writeReg64_readReg64_diff _ _ _ _ hk

private theorem step_cmp (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst iCmp s
    s'.pc = s.pc + 4#64 ∧
    s'.pstate = (AddWithCarry64 (s.readReg64 (.gpr 16#5)) (~~~(s.readReg64 (.gpr 17#5))) true).2 ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) ∧
    s'.mem = s.mem ∧ s'.sp = s.sp ∧ s'.status = s.status := by
  have heval : prog.evalInst iCmp s =
      ((s.writeReg64 .xzr (AddWithCarry64 (s.readReg64 (.gpr 16#5)) (~~~(s.readReg64 (.gpr 17#5))) true).1).setPState
        (AddWithCarry64 (s.readReg64 (.gpr 16#5)) (~~~(s.readReg64 (.gpr 17#5))) true).2).advancePC := by
    unfold Arm64.Program.evalInst iCmp Arm64.execInstWithSvc Arm64.execAddSubShift
    simp [shiftVal, shift64, evalAddSub, Arm64.State.writeReg, Arm64.State.readReg]
  rw [heval]
  refine ⟨rfl, rfl, ?_, rfl, rfl, rfl⟩
  intro k; simp [Arm64.State.setPState, Arm64.State.advancePC, Arm64.State.writeReg64, Arm64.State.readReg64]

private theorem step_bCond (prog : Arm64.Program) (c : CondCode) (off : BitVec 64) (s : Arm64.State) :
    let s' := prog.evalInst (.bCond c off) s
    s'.pc = (if ConditionHolds c s.pstate then s.pc + off else s.pc + 4#64) ∧
    s'.mem = s.mem ∧ s'.sp = s.sp ∧ s'.status = s.status ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  unfold Arm64.Program.evalInst Arm64.execInstWithSvc
  by_cases hc : ConditionHolds c s.pstate = true
  · simp [hc, Arm64.State.setPC, Arm64.State.readReg64]
  · have hcf : ConditionHolds c s.pstate = false := Bool.eq_false_iff.mpr hc
    simp [hcf, Arm64.State.advancePC, Arm64.State.readReg64]

private theorem step_ldp_off (prog : Arm64.Program) (s : Arm64.State) (rn : BitVec 5) (off : BitVec 64)
    (hcan1 : s.mem.canRead (s.readReg64 (.gpr rn) + off) 8 = true)
    (hcan2 : s.mem.canRead ((s.readReg64 (.gpr rn) + off) + 8#64) 8 = true) :
    let ea := s.readReg64 (.gpr rn) + off
    let s' := prog.evalInst (.ldp .W64 false (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr rn) off)) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.sp = s.sp ∧ s'.status = s.status ∧
    s'.readReg64 (.gpr 16#5) = s.mem.read64 ea ∧
    s'.readReg64 (.gpr 17#5) = s.mem.read64 (ea + 8#64) ∧
    (∀ k : BitVec 5, k ≠ 16#5 → k ≠ 17#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst (.ldp .W64 false (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr rn) off)) s =
      ((s.writeReg64 (.gpr 16#5) (s.mem.read64 (s.readReg64 (.gpr rn) + off))).writeReg64 (.gpr 17#5)
        (s.mem.read64 ((s.readReg64 (.gpr rn) + off) + 8#64))).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execLdp, checkAddrSPAligned,
      checkRegSPAligned, evalAddrMode, AddrMode.baseReg, MemWidth.bytes,
      hcan1, hcan2, Bool.and_self, Bool.not_true, Bool.false_eq_true, ite_false,
      Arm64.Memory.readSized, Arm64.State.writeReg]
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, fun k hk16 hk17 => ?_⟩
  · change ((s.writeReg64 (.gpr 16#5) _).writeReg64 (.gpr 17#5) _).readReg64 (.gpr 16#5) = _
    rw [writeReg64_readReg64_diff _ _ _ _ (by decide), writeReg64_readReg64_same _ _ (by decide)]
  · change ((s.writeReg64 (.gpr 16#5) _).writeReg64 (.gpr 17#5) _).readReg64 (.gpr 17#5) = _
    exact writeReg64_readReg64_same _ _ (by decide) _
  · change ((s.writeReg64 (.gpr 16#5) _).writeReg64 (.gpr 17#5) _).readReg64 (.gpr k) = _
    rw [writeReg64_readReg64_diff _ _ _ _ hk17, writeReg64_readReg64_diff _ _ _ _ hk16]

private theorem step_stp_off (prog : Arm64.Program) (s : Arm64.State) (rn : BitVec 5) (off : BitVec 64)
    (hcw1 : s.mem.canWrite (s.readReg64 (.gpr rn) + off) 8 = true)
    (hcw2 : s.mem.canWrite ((s.readReg64 (.gpr rn) + off) + 8#64) 8 = true) :
    let ea := s.readReg64 (.gpr rn) + off
    let s' := prog.evalInst (.stp .W64 (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr rn) off)) s
    s'.pc = s.pc + 4#64 ∧ s'.sp = s.sp ∧ s'.status = s.status ∧
    s'.mem = (s.mem.write64 ea (s.readReg64 (.gpr 16#5))).write64 (ea + 8#64) (s.readReg64 (.gpr 17#5)) ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst (.stp .W64 (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr rn) off)) s =
      (s.setMem ((s.mem.write64 (s.readReg64 (.gpr rn) + off) (s.readReg64 (.gpr 16#5))).write64
        ((s.readReg64 (.gpr rn) + off) + 8#64) (s.readReg64 (.gpr 17#5)))).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execStp, checkAddrSPAligned,
      checkRegSPAligned, evalAddrMode, AddrMode.baseReg, MemWidth.bytes,
      hcw1, hcw2, Bool.and_self, Bool.not_true, Bool.false_eq_true, ite_false,
      Arm64.Memory.writeSized]
  rw [heq]
  exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_str_off (prog : Arm64.Program) (s : Arm64.State)
    (rt rn : BitVec 5) (off : BitVec 64)
    (hcw : s.mem.canWrite (s.readReg64 (.gpr rn) + off) 8 = true) :
    let ea := s.readReg64 (.gpr rn) + off
    let s' := prog.evalInst (.str .X64 (.gpr rt) (.Offset (.gpr rn) off)) s
    s'.pc = s.pc + 4#64 ∧ s'.sp = s.sp ∧ s'.status = s.status ∧
    s'.mem = s.mem.write64 ea (s.readReg64 (.gpr rt)) ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst (.str .X64 (.gpr rt) (.Offset (.gpr rn) off)) s =
      (s.setMem (s.mem.write64 (s.readReg64 (.gpr rn) + off) (s.readReg64 (.gpr rt)))).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execStr, checkAddrSPAligned,
      checkRegSPAligned, evalAddrMode, AddrMode.baseReg, MemWidth.bytes,
      hcw, Bool.not_true, Bool.false_eq_true, ite_false, Arm64.Memory.writeSized]
  rw [heq]
  exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_ret (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst iRet s
    s'.pc = s.readReg64 (.gpr 30#5) ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.State.setPC]
  exact ⟨trivial, trivial, trivial, trivial, fun _ => rfl⟩

/-! ## Reusable `raise_checkpoint` Execution Lemma -/

private def raiseReads (srcAddr dstAddr : Nat) (take : Bool) :
    List Lantern.Reference.Address :=
  (if take then
    (List.range 8).map (fun j => addr (srcAddr + j)) ++
    (List.range 8).map (fun j => addr (dstAddr + j)) ++
    (List.range 8).map (fun j => addr (srcAddr + j)) ++
    (List.range 8).map (fun j => addr (srcAddr + 8 + j)) ++
    (List.range 8).map (fun j => addr (srcAddr + 16 + j)) ++
    (List.range 8).map (fun j => addr (srcAddr + 24 + j)) ++
    (List.range 8).map (fun j => addr (srcAddr + 32 + j))
  else
    (List.range 8).map (fun j => addr (srcAddr + j)) ++
    (List.range 8).map (fun j => addr (dstAddr + j)))

private def raiseWrites (dstAddr : Nat) (take : Bool) :
    List Lantern.Reference.Address :=
  (if take then
    (List.range 8).map (fun j => addr (dstAddr + j)) ++
    (List.range 8).map (fun j => addr (dstAddr + 8 + j)) ++
    (List.range 8).map (fun j => addr (dstAddr + 16 + j)) ++
    (List.range 8).map (fun j => addr (dstAddr + 24 + j)) ++
    (List.range 8).map (fun j => addr (dstAddr + 32 + j))
  else [])

private theorem raiseWrites_mem {dstAddr : Nat} {take : Bool} {p : Lantern.Reference.Address}
    (hp : p ∈ raiseWrites dstAddr take) (hDst : Fits dstAddr 40) :
    Within dstAddr 40 p := by
  unfold raiseWrites at hp
  by_cases ht : take = true
  · simp only [ht, ↓reduceIte, List.mem_append, List.mem_map, List.mem_range] at hp
    rcases hp with ((((⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) <;>
      (unfold Within; unfold Fits at hDst
       first
       | (have hlt : dstAddr + j < 2 ^ 64 := by omega
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega)
       | (have hlt : dstAddr + 8 + j < 2 ^ 64 := by omega
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega)
       | (have hlt : dstAddr + 16 + j < 2 ^ 64 := by omega
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega)
       | (have hlt : dstAddr + 24 + j < 2 ^ 64 := by omega
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega)
       | (have hlt : dstAddr + 32 + j < 2 ^ 64 := by omega
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega))
  · simp [ht] at hp

private theorem raiseReads_mem {srcAddr dstAddr : Nat} {take : Bool} {p : Lantern.Reference.Address}
    (hp : p ∈ raiseReads srcAddr dstAddr take) (hSrc : Fits srcAddr 40) (hDst : Fits dstAddr 40) :
    Within srcAddr 40 p ∨ Within dstAddr 40 p := by
  unfold raiseReads at hp
  by_cases ht : take = true
  · simp only [ht, ↓reduceIte, List.mem_append, List.mem_map, List.mem_range] at hp
    rcases hp with ((((((⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩)
    · left; unfold Within; have hlt : srcAddr + j < 2 ^ 64 := by unfold Fits at hSrc; omega
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega
    · right; unfold Within; have hlt : dstAddr + j < 2 ^ 64 := by unfold Fits at hDst; omega
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega
    · left; unfold Within; have hlt : srcAddr + j < 2 ^ 64 := by unfold Fits at hSrc; omega
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega
    · left; unfold Within; have hlt : srcAddr + 8 + j < 2 ^ 64 := by unfold Fits at hSrc; omega
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega
    · left; unfold Within; have hlt : srcAddr + 16 + j < 2 ^ 64 := by unfold Fits at hSrc; omega
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega
    · left; unfold Within; have hlt : srcAddr + 24 + j < 2 ^ 64 := by unfold Fits at hSrc; omega
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega
    · left; unfold Within; have hlt : srcAddr + 32 + j < 2 ^ 64 := by unfold Fits at hSrc; omega
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega
  · simp only [ht, Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
    · left; unfold Within; have hlt : srcAddr + j < 2 ^ 64 := by unfold Fits at hSrc; omega
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega
    · right; unfold Within; have hlt : dstAddr + j < 2 ^ 64 := by unfold Fits at hDst; omega
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega

private theorem raise_exec (e : Env) (s : Arm64.State) (w0 : Nat)
    (srcReg : BitVec 5) (srcAddr dstAddr : Nat) (mInit : Lantern.Reference.Memory)
    (hProg : e.prog = Arm64.Program.ofWords e.base words0.toList)
    (hMkEv : e.mkEvent = mkEv)
    (hLoaded : (Arm64.Program.ofWords e.base words0.toList).CodeLoaded s.mem)
    (hRun : s.status = .Running)
    (hPc : s.pc = e.base + BitVec.ofNat 64 (4 * w0))
    (hX3 : s.readReg64 (.gpr 3#5) = addr dstAddr)
    (hSrcReg : s.readReg64 (.gpr srcReg) = addr srcAddr)
    (hSrcNe : srcReg ≠ 3#5 ∧ srcReg ≠ 16#5 ∧ srcReg ≠ 17#5 ∧ srcReg ≠ 31#5)
    (hSrcFit : Fits srcAddr 40) (hDstFit : Fits dstAddr 40)
    (hApart : Apart dstAddr 40 srcAddr 40)
    (hMemSrc : ∀ i < 40, s.mem.read8 (addr (srcAddr + i)) = mInit (addr (srcAddr + i)))
    (hMemDst : ∀ i < 8, s.mem.read8 (addr (dstAddr + i)) = mInit (addr (dstAddr + i)))
    (hCanReadSrc : ∀ p, Within srcAddr 40 p → s.mem.canRead p 1 = true)
    (hCanWriteDst : ∀ p, Within dstAddr 40 p → s.mem.canRead p 1 = true ∧ s.mem.canWrite p 1 = true)
    (hNoWrapCode : ∀ i < 4 * words0.size, ¬Within dstAddr 40 (e.base + BitVec.ofNat 64 i))
    (hw9 : w0 + 9 < words0.size)
    (hdec0 : Arm64.decode words0[w0] = some (iLdrSrc0 srcReg))
    (hdec1 : Arm64.decode words0[w0 + 1] = some iLdrDst0)
    (hdec2 : Arm64.decode words0[w0 + 2] = some iCmp)
    (hdec3 : Arm64.decode words0[w0 + 3] = some iBls)
    (hdec4 : Arm64.decode words0[w0 + 4] = some (iLdp0 srcReg))
    (hdec5 : Arm64.decode words0[w0 + 5] = some iStp0)
    (hdec6 : Arm64.decode words0[w0 + 6] = some (iLdp1 srcReg))
    (hdec7 : Arm64.decode words0[w0 + 7] = some iStp1)
    (hdec8 : Arm64.decode words0[w0 + 8] = some (iLdr4 srcReg))
    (hdec9 : Arm64.decode words0[w0 + 9] = some iStr4) :
    ∃ f evs,
      DSeg e.prog e.mkEvent s f evs ∧
      evs.length = (if u64At mInit dstAddr < u64At mInit srcAddr then 10 else 4) ∧
      f.status = .Running ∧
      f.pc = e.base + BitVec.ofNat 64 (4 * (w0 + 10)) ∧
      f.sp = s.sp ∧
      (∀ k : BitVec 5, k ≠ 3#5 → k ≠ 16#5 → k ≠ 17#5 → f.readReg64 (.gpr k) = s.readReg64 (.gpr k)) ∧
      (Arm64.Program.ofWords e.base words0.toList).CodeLoaded f.mem ∧
      (∀ p, ¬Within dstAddr 40 p → f.mem.read8 p = s.mem.read8 p) ∧
      (∀ p, ¬Within dstAddr 40 p → (s.mem.canRead p 1 = true → f.mem.canRead p 1 = true) ∧
        (s.mem.canWrite p 1 = true → f.mem.canWrite p 1 = true)) ∧
      (if u64At mInit dstAddr < u64At mInit srcAddr then
        HoldsCheckpoint (fun p => f.mem.read8 p) dstAddr (checkpointAt mInit srcAddr)
       else f.mem = s.mem) ∧
      dataBytes e false evs =
        ((raiseReads srcAddr dstAddr (decide (u64At mInit dstAddr < u64At mInit srcAddr))).filter (pubFilter e)) ∧
      dataBytes e true evs =
        ((raiseWrites dstAddr (decide (u64At mInit dstAddr < u64At mInit srcAddr))).filter (pubFilter e)) ∧
      calls e evs = [] ∧
      (∀ ev ∈ evs, ev.low = s.sp) := by
  have fetchK : ∀ (k : Nat) (hk : k ≤ 9) (mem : Arm64.Memory)
      (hL : (Arm64.Program.ofWords e.base words0.toList).CodeLoaded mem)
      (inst : Arm64.Instr),
      Arm64.decode words0[w0 + k] = some inst →
      e.prog.fetchMem mem (e.base + BitVec.ofNat 64 (4 * (w0 + k))) = some inst := by
    intro k hk mem hL inst hd
    rw [hProg, fetch_word_at e.base words0 mem hL ⟨w0 + k, by omega⟩, hd]
  have hSrcF8 : Fits srcAddr 8 := by unfold Fits at hSrcFit ⊢; omega
  have hDstF8 : Fits dstAddr 8 := by unfold Fits at hDstFit ⊢; omega
  have hCanR_src0 : s.mem.canRead (s.readReg64 (.gpr srcReg) + 0#64) 8 = true := by
    rw [hSrcReg, BitVec.add_zero]
    exact canRead8_of_canRead1 s.mem (addr srcAddr) fun j hj => by
      rw [addr_add_nat srcAddr j (by unfold Fits at hSrcFit; omega)]
      exact hCanReadSrc _ (by
        unfold Within
        have hlt : srcAddr + j < 2 ^ 64 := by unfold Fits at hSrcFit; omega
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega)
  have hCanR_dst0 : s.mem.canRead (s.readReg64 (.gpr 3#5) + 0#64) 8 = true := by
    rw [hX3, BitVec.add_zero]
    exact canRead8_of_canRead1 s.mem (addr dstAddr) fun j hj => by
      rw [addr_add_nat dstAddr j (by unfold Fits at hDstFit; omega)]
      exact (hCanWriteDst _ (by
        unfold Within
        have hlt : dstAddr + j < 2 ^ 64 := by unfold Fits at hDstFit; omega
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega)).1

  -- Step 0: ldr x16, [srcReg]
  have hf0 : e.prog.fetchMem s.mem s.pc = some (iLdrSrc0 srcReg) := by
    rw [hPc]; exact fetchK 0 (by omega) s.mem hLoaded (iLdrSrc0 srcReg) hdec0
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst (iLdrSrc0 srcReg) s := ⟨_, rfl⟩
  have hst0 := step_ldr_off e.prog s 16#5 srcReg 0#64 (by decide) hCanR_src0
  rw [← hs1] at hst0
  obtain ⟨hpc1, hmem1, hrun1, hsp1, hx16_1, hreg1⟩ := hst0
  have hpc1' : s1.pc = e.base + BitVec.ofNat 64 (4 * (w0 + 1)) := by
    rw [hpc1, hPc, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 1 <;> exact congrArg (BitVec.ofNat 64) (by omega)
  have hx16_1' : s1.readReg64 (.gpr 16#5) = s.mem.read64 (addr srcAddr) := by
    rw [hx16_1, hSrcReg, BitVec.add_zero]
  have hx3_1 : s1.readReg64 (.gpr 3#5) = addr dstAddr := by
    rw [hreg1 3#5 (by decide), hX3]
  have hsrc1 : s1.readReg64 (.gpr srcReg) = addr srcAddr := by
    rw [hreg1 srcReg hSrcNe.2.1, hSrcReg]

  -- Step 1: ldr x17, [x3]
  have hf1 : e.prog.fetchMem s1.mem s1.pc = some iLdrDst0 := by
    rw [hmem1, hpc1']; exact fetchK 1 (by omega) s.mem hLoaded iLdrDst0 hdec1
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = e.prog.evalInst iLdrDst0 s1 := ⟨_, rfl⟩
  have hCanR_dst1 : s1.mem.canRead (s1.readReg64 (.gpr 3#5) + 0#64) 8 = true := by
    rw [hmem1, hx3_1]; rw [hX3] at hCanR_dst0; exact hCanR_dst0
  have hst1 := step_ldr_off e.prog s1 17#5 3#5 0#64 (by decide) hCanR_dst1
  rw [← hs2] at hst1
  obtain ⟨hpc2, hmem2, hrun2, hsp2, hx17_2, hreg2⟩ := hst1
  have hpc2' : s2.pc = e.base + BitVec.ofNat 64 (4 * (w0 + 2)) := by
    rw [hpc2, hpc1', BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 1 <;> exact congrArg (BitVec.ofNat 64) (by omega)
  have hx16_2 : s2.readReg64 (.gpr 16#5) = s.mem.read64 (addr srcAddr) := by
    rw [hreg2 16#5 (by decide), hx16_1']
  have hx17_2' : s2.readReg64 (.gpr 17#5) = s.mem.read64 (addr dstAddr) := by
    rw [hx17_2, hmem1, hx3_1, BitVec.add_zero]
  have hx3_2 : s2.readReg64 (.gpr 3#5) = addr dstAddr := by
    rw [hreg2 3#5 (by decide), hx3_1]
  have hsrc2 : s2.readReg64 (.gpr srcReg) = addr srcAddr := by
    rw [hreg2 srcReg hSrcNe.2.2.1, hsrc1]

  -- Step 2: cmp x16, x17
  have hf2 : e.prog.fetchMem s2.mem s2.pc = some iCmp := by
    rw [hmem2, hmem1, hpc2']; exact fetchK 2 (by omega) s.mem hLoaded iCmp hdec2
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = e.prog.evalInst iCmp s2 := ⟨_, rfl⟩
  have hst2 := step_cmp e.prog s2
  rw [← hs3] at hst2
  obtain ⟨hpc3, hps3, hreg3, hmem3, hsp3, hrun3⟩ := hst2
  have hpc3' : s3.pc = e.base + BitVec.ofNat 64 (4 * (w0 + 3)) := by
    rw [hpc3, hpc2', BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 1 <;> exact congrArg (BitVec.ofNat 64) (by omega)
  have hCond3 : ConditionHolds .LS s3.pstate = decide (u64At mInit srcAddr ≤ u64At mInit dstAddr) := by
    rw [hps3, hx16_2, hx17_2', cond_ls_cmp]
    rw [read64_toNat_of_bytes s.mem mInit srcAddr (fun j hj => hMemSrc j (by omega)),
        read64_toNat_of_bytes s.mem mInit dstAddr hMemDst]

  -- Step 3: b.ls +0x1c
  have hf3 : e.prog.fetchMem s3.mem s3.pc = some iBls := by
    rw [hmem3, hmem2, hmem1, hpc3']; exact fetchK 3 (by omega) s.mem hLoaded iBls hdec3
  have hx3_3 : s3.readReg64 (.gpr 3#5) = addr dstAddr := by rw [hreg3 3#5, hx3_2]
  have hsrc3 : s3.readReg64 (.gpr srcReg) = addr srcAddr := by rw [hreg3 srcReg, hsrc2]

  -- Events 0..3
  have hev0 : e.mkEvent (iLdrSrc0 srcReg) s =
      ⟨s.pc, s.sp, [⟨false, addr srcAddr, 8⟩], none⟩ := by
    simp [hMkEv, mkEv, dataAccesses, iLdrSrc0, evalAddrMode, hSrcReg]
  have hev1 : e.mkEvent iLdrDst0 s1 =
      ⟨s1.pc, s.sp, [⟨false, addr dstAddr, 8⟩], none⟩ := by
    simp [hMkEv, mkEv, dataAccesses, iLdrDst0, evalAddrMode, hx3_1, hsp1]
  have hev2 : e.mkEvent iCmp s2 = ⟨s2.pc, s.sp, [], none⟩ := by
    simp [hMkEv, mkEv, dataAccesses, iCmp, hsp2, hsp1]
  have hev3 : e.mkEvent iBls s3 = ⟨s3.pc, s.sp, [], none⟩ := by
    simp [hMkEv, mkEv, dataAccesses, iBls, hsp3, hsp2, hsp1]
  have hDB0_r : dataBytes e false [e.mkEvent (iLdrSrc0 srcReg) s] =
      ((List.range 8).map (fun j => addr (srcAddr + j))).filter (pubFilter e) :=
    dataBytes_single e _ false srcAddr 8 hSrcF8 (by rw [hev0])
  have hDB0_w : dataBytes e true [e.mkEvent (iLdrSrc0 srcReg) s] = [] := by
    simp [dataBytes, hev0]
  have hDB1_r : dataBytes e false [e.mkEvent iLdrDst0 s1] =
      ((List.range 8).map (fun j => addr (dstAddr + j))).filter (pubFilter e) :=
    dataBytes_single e _ false dstAddr 8 hDstF8 (by rw [hev1])
  have hDB1_w : dataBytes e true [e.mkEvent iLdrDst0 s1] = [] := by
    simp [dataBytes, hev1]
  have hDB2_r : dataBytes e false [e.mkEvent iCmp s2] = [] := by simp [dataBytes, hev2]
  have hDB2_w : dataBytes e true [e.mkEvent iCmp s2] = [] := by simp [dataBytes, hev2]
  have hDB3_r : dataBytes e false [e.mkEvent iBls s3] = [] := by simp [dataBytes, hev3]
  have hDB3_w : dataBytes e true [e.mkEvent iBls s3] = [] := by simp [dataBytes, hev3]

  by_cases hlt : u64At mInit dstAddr < u64At mInit srcAddr
  · -- Branch NOT taken: copy 40 bytes (steps 4..9)
    have hCondF : ConditionHolds .LS s3.pstate = false := by
      rw [hCond3]; exact decide_eq_false (by omega)
    obtain ⟨s4, hs4⟩ : ∃ s4, s4 = e.prog.evalInst iBls s3 := ⟨_, rfl⟩
    have hst3 := step_bCond e.prog .LS 0x1c#64 s3
    rw [← hs4] at hst3
    obtain ⟨hpc4, hmem4, hsp4, hrun4, hreg4⟩ := hst3
    have hpc4' : s4.pc = e.base + BitVec.ofNat 64 (4 * (w0 + 4)) := by
      simp only [hpc4, hCondF, Bool.false_eq_true, ↓reduceIte, hpc3', BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 1 <;> exact congrArg (BitVec.ofNat 64) (by omega)
    have hs4_mem : s4.mem = s.mem := by rw [hmem4, hmem3, hmem2, hmem1]
    have hx3_4 : s4.readReg64 (.gpr 3#5) = addr dstAddr := by rw [hreg4 3#5, hx3_3]
    have hsrc4 : s4.readReg64 (.gpr srcReg) = addr srcAddr := by rw [hreg4 srcReg, hsrc3]

    -- Step 4: ldp x16, x17, [srcReg]
    have hf4 : e.prog.fetchMem s4.mem s4.pc = some (iLdp0 srcReg) := by
      rw [hs4_mem, hpc4']; exact fetchK 4 (by omega) s.mem hLoaded (iLdp0 srcReg) hdec4
    have hCanR_s4_0 : s4.mem.canRead (s4.readReg64 (.gpr srcReg) + 0#64) 8 = true := by
      rw [hs4_mem, hsrc4]; rw [hSrcReg] at hCanR_src0; exact hCanR_src0
    have hAddSrc8 : addr srcAddr + 8#64 = addr (srcAddr + 8) :=
      addr_add_nat srcAddr 8 (by unfold Fits at hSrcFit; omega)
    have hCanR_s4_8 : s4.mem.canRead ((s4.readReg64 (.gpr srcReg) + 0#64) + 8#64) 8 = true := by
      rw [hs4_mem, hsrc4, BitVec.add_zero, hAddSrc8]
      exact canRead8_of_canRead1 s.mem (addr (srcAddr + 8)) fun j hj => by
        rw [addr_add_nat (srcAddr + 8) j (by unfold Fits at hSrcFit; omega),
            show srcAddr + 8 + j = srcAddr + (8 + j) by omega]
        exact hCanReadSrc _ (by
          unfold Within; have hlt64 : srcAddr + (8 + j) < 2 ^ 64 := by unfold Fits at hSrcFit; omega
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; omega)
    obtain ⟨s5, hs5⟩ : ∃ s5, s5 = e.prog.evalInst (iLdp0 srcReg) s4 := ⟨_, rfl⟩
    have hst4 := step_ldp_off e.prog s4 srcReg 0#64 hCanR_s4_0 hCanR_s4_8
    rw [← hs5] at hst4
    obtain ⟨hpc5, hmem5, hsp5, hrun5, hx16_5, hx17_5, hreg5⟩ := hst4
    have hpc5' : s5.pc = e.base + BitVec.ofNat 64 (4 * (w0 + 5)) := by
      rw [hpc5, hpc4', BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 1 <;> exact congrArg (BitVec.ofNat 64) (by omega)
    have hs5_mem : s5.mem = s.mem := by rw [hmem5, hs4_mem]
    have hx3_5 : s5.readReg64 (.gpr 3#5) = addr dstAddr := by
      rw [hreg5 3#5 (by decide) (by decide), hx3_4]
    have hsrc5 : s5.readReg64 (.gpr srcReg) = addr srcAddr := by
      rw [hreg5 srcReg hSrcNe.2.1 hSrcNe.2.2.1, hsrc4]
    have hx16_5' : s5.readReg64 (.gpr 16#5) = s.mem.read64 (addr srcAddr) := by
      rw [hx16_5, hs4_mem, hsrc4, BitVec.add_zero]
    have hx17_5' : s5.readReg64 (.gpr 17#5) = s.mem.read64 (addr (srcAddr + 8)) := by
      rw [hx17_5, hs4_mem, hsrc4, BitVec.add_zero, hAddSrc8]

    -- Step 5: stp x16, x17, [x3]
    have hf5 : e.prog.fetchMem s5.mem s5.pc = some iStp0 := by
      rw [hs5_mem, hpc5']; exact fetchK 5 (by omega) s.mem hLoaded iStp0 hdec5
    have hAddDst8 : addr dstAddr + 8#64 = addr (dstAddr + 8) :=
      addr_add_nat dstAddr 8 (by unfold Fits at hDstFit; omega)
    have hCanW_dst0 : s5.mem.canWrite (s5.readReg64 (.gpr 3#5) + 0#64) 8 = true := by
      rw [hs5_mem, hx3_5, BitVec.add_zero]
      exact canWrite8_of_canWrite1 s.mem (addr dstAddr) fun j hj => by
        rw [addr_add_nat dstAddr j (by unfold Fits at hDstFit; omega)]
        exact (hCanWriteDst _ (by
          unfold Within; have hlt64 : dstAddr + j < 2 ^ 64 := by unfold Fits at hDstFit; omega
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; omega)).2
    have hCanW_dst8 : s5.mem.canWrite ((s5.readReg64 (.gpr 3#5) + 0#64) + 8#64) 8 = true := by
      rw [hs5_mem, hx3_5, BitVec.add_zero, hAddDst8]
      exact canWrite8_of_canWrite1 s.mem (addr (dstAddr + 8)) fun j hj => by
        rw [addr_add_nat (dstAddr + 8) j (by unfold Fits at hDstFit; omega),
            show dstAddr + 8 + j = dstAddr + (8 + j) by omega]
        exact (hCanWriteDst _ (by
          unfold Within; have hlt64 : dstAddr + (8 + j) < 2 ^ 64 := by unfold Fits at hDstFit; omega
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; omega)).2
    obtain ⟨s6, hs6⟩ : ∃ s6, s6 = e.prog.evalInst iStp0 s5 := ⟨_, rfl⟩
    have hst5 := step_stp_off e.prog s5 3#5 0#64 hCanW_dst0 hCanW_dst8
    rw [← hs6] at hst5
    obtain ⟨hpc6, hsp6, hrun6, hmem6, hreg6⟩ := hst5
    let m1 := s.mem.write64 (addr dstAddr) (s.mem.read64 (addr srcAddr))
    let m2 := m1.write64 (addr (dstAddr + 8)) (s.mem.read64 (addr (srcAddr + 8)))
    have hs6_mem : s6.mem = m2 := by
      rw [hmem6, hs5_mem, hx3_5, BitVec.add_zero, hAddDst8, hx16_5', hx17_5']
    have hpc6' : s6.pc = e.base + BitVec.ofNat 64 (4 * (w0 + 6)) := by
      rw [hpc6, hpc5', BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 1 <;> exact congrArg (BitVec.ofNat 64) (by omega)
    have hx3_6 : s6.readReg64 (.gpr 3#5) = addr dstAddr := by rw [hreg6 3#5, hx3_5]
    have hsrc6 : s6.readReg64 (.gpr srcReg) = addr srcAddr := by rw [hreg6 srcReg, hsrc5]
    have hDF0 : Fits dstAddr 8 := hDstF8
    have hDF1 : Fits (dstAddr + 8) 8 := by unfold Fits at hDstFit ⊢; omega
    have hDF2 : Fits (dstAddr + 16) 8 := by unfold Fits at hDstFit ⊢; omega
    have hDF3 : Fits (dstAddr + 24) 8 := by unfold Fits at hDstFit ⊢; omega
    have hDF4 : Fits (dstAddr + 32) 8 := by unfold Fits at hDstFit ⊢; omega
    have hL2 : (Arm64.Program.ofWords e.base words0.toList).CodeLoaded m2 := by
      refine codeLoaded_write64 e.base words0 m1 (dstAddr + 8) hDF1 _
        (fun i hi hw => hNoWrapCode i hi (by dsimp only [Within] at hw ⊢; omega)) ?_
      exact codeLoaded_write64 e.base words0 s.mem dstAddr hDF0 _
        (fun i hi hw => hNoWrapCode i hi (by dsimp only [Within] at hw ⊢; omega)) hLoaded

    -- Step 6: ldp x16, x17, [srcReg, #0x10]
    have hf6 : e.prog.fetchMem s6.mem s6.pc = some (iLdp1 srcReg) := by
      rw [hs6_mem, hpc6']; exact fetchK 6 (by omega) m2 hL2 (iLdp1 srcReg) hdec6
    have hAddSrc16 : addr srcAddr + 0x10#64 = addr (srcAddr + 16) :=
      addr_add_nat srcAddr 16 (by unfold Fits at hSrcFit; omega)
    have hAddSrc24 : addr (srcAddr + 16) + 8#64 = addr (srcAddr + 24) :=
      addr_add_nat (srcAddr + 16) 8 (by unfold Fits at hSrcFit; omega)
    have hCanR_s6_16 : s6.mem.canRead (s6.readReg64 (.gpr srcReg) + 0x10#64) 8 = true := by
      rw [hs6_mem, hsrc6, hAddSrc16]
      refine canRead8_of_canRead1 m2 (addr (srcAddr + 16)) fun j hj => ?_
      rw [addr_add_nat (srcAddr + 16) j (by unfold Fits at hSrcFit; omega),
          show srcAddr + 16 + j = srcAddr + (16 + j) by omega]
      dsimp only [m2, m1]
      refine canRead_mono_write64 _ _ _ _ (canRead_mono_write64 _ _ _ _ (hCanReadSrc _ (by
        unfold Within; have hlt64 : srcAddr + (16 + j) < 2 ^ 64 := by unfold Fits at hSrcFit; omega
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; omega)))
    have hCanR_s6_24 : s6.mem.canRead ((s6.readReg64 (.gpr srcReg) + 0x10#64) + 8#64) 8 = true := by
      rw [hs6_mem, hsrc6, hAddSrc16, hAddSrc24]
      refine canRead8_of_canRead1 m2 (addr (srcAddr + 24)) fun j hj => ?_
      rw [addr_add_nat (srcAddr + 24) j (by unfold Fits at hSrcFit; omega),
          show srcAddr + 24 + j = srcAddr + (24 + j) by omega]
      dsimp only [m2, m1]
      refine canRead_mono_write64 _ _ _ _ (canRead_mono_write64 _ _ _ _ (hCanReadSrc _ (by
        unfold Within; have hlt64 : srcAddr + (24 + j) < 2 ^ 64 := by unfold Fits at hSrcFit; omega
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; omega)))
    obtain ⟨s7, hs7⟩ : ∃ s7, s7 = e.prog.evalInst (iLdp1 srcReg) s6 := ⟨_, rfl⟩
    have hst6 := step_ldp_off e.prog s6 srcReg 0x10#64 hCanR_s6_16 hCanR_s6_24
    rw [← hs7] at hst6
    obtain ⟨hpc7, hmem7, hsp7, hrun7, hx16_7, hx17_7, hreg7⟩ := hst6
    have hpc7' : s7.pc = e.base + BitVec.ofNat 64 (4 * (w0 + 7)) := by
      rw [hpc7, hpc6', BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 1 <;> exact congrArg (BitVec.ofNat 64) (by omega)
    have hs7_mem : s7.mem = m2 := by rw [hmem7, hs6_mem]
    have hx3_7 : s7.readReg64 (.gpr 3#5) = addr dstAddr := by
      rw [hreg7 3#5 (by decide) (by decide), hx3_6]
    have hsrc7 : s7.readReg64 (.gpr srcReg) = addr srcAddr := by
      rw [hreg7 srcReg hSrcNe.2.1 hSrcNe.2.2.1, hsrc6]
    have hm2_src_out : ∀ k, 16 ≤ k → k < 40 → m2.read8 (addr (srcAddr + k)) = s.mem.read8 (addr (srcAddr + k)) := by
      intro k hk1 hk2
      have hnot : ¬Within dstAddr 40 (addr (srcAddr + k)) := by
        unfold Within; have hlt64 : srcAddr + k < 2 ^ 64 := by unfold Fits at hSrcFit; omega
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; rcases hApart with ha | ha <;> omega
      dsimp only [m2, m1]
      rw [read8_write64_outside _ (dstAddr + 8) hDF1 _ _ (fun h => hnot ⟨by dsimp only [Within] at h ⊢; omega, by dsimp only [Within] at h ⊢; omega⟩),
          read8_write64_outside _ dstAddr hDF0 _ _ (fun h => hnot ⟨by dsimp only [Within] at h ⊢; omega, by dsimp only [Within] at h ⊢; omega⟩)]
    have hm2_read64 : ∀ off, (16 ≤ off ∧ off + 8 ≤ 40) → m2.read64 (addr (srcAddr + off)) = s.mem.read64 (addr (srcAddr + off)) := by
      intro off ⟨ho1, ho2⟩
      have ha : ∀ j < 8, addr (srcAddr + off) + BitVec.ofNat 64 j = addr (srcAddr + (off + j)) := fun j hj => by
        rw [addr_add_nat (srcAddr + off) j (by unfold Fits at hSrcFit; omega), show srcAddr + off + j = srcAddr + (off + j) by omega]
      simp only [Arm64.Memory.read64,
        ha 0 (by omega), hm2_src_out (off + 0) (by omega) (by omega),
        ha 1 (by omega), hm2_src_out (off + 1) (by omega) (by omega),
        ha 2 (by omega), hm2_src_out (off + 2) (by omega) (by omega),
        ha 3 (by omega), hm2_src_out (off + 3) (by omega) (by omega),
        ha 4 (by omega), hm2_src_out (off + 4) (by omega) (by omega),
        ha 5 (by omega), hm2_src_out (off + 5) (by omega) (by omega),
        ha 6 (by omega), hm2_src_out (off + 6) (by omega) (by omega),
        ha 7 (by omega), hm2_src_out (off + 7) (by omega) (by omega)]
    have hx16_7' : s7.readReg64 (.gpr 16#5) = s.mem.read64 (addr (srcAddr + 16)) := by
      rw [hx16_7, hs6_mem, hsrc6, hAddSrc16]; exact hm2_read64 16 (by omega)
    have hx17_7' : s7.readReg64 (.gpr 17#5) = s.mem.read64 (addr (srcAddr + 24)) := by
      rw [hx17_7, hs6_mem, hsrc6, hAddSrc16, hAddSrc24]; exact hm2_read64 24 (by omega)

    -- Step 7: stp x16, x17, [x3, #0x10]
    have hf7 : e.prog.fetchMem s7.mem s7.pc = some iStp1 := by
      rw [hs7_mem, hpc7']; exact fetchK 7 (by omega) m2 hL2 iStp1 hdec7
    have hAddDst16 : addr dstAddr + 0x10#64 = addr (dstAddr + 16) :=
      addr_add_nat dstAddr 16 (by unfold Fits at hDstFit; omega)
    have hAddDst24 : addr (dstAddr + 16) + 8#64 = addr (dstAddr + 24) :=
      addr_add_nat (dstAddr + 16) 8 (by unfold Fits at hDstFit; omega)
    have hCanW_dst16 : s7.mem.canWrite (s7.readReg64 (.gpr 3#5) + 0x10#64) 8 = true := by
      rw [hs7_mem, hx3_7, hAddDst16]
      refine canWrite8_of_canWrite1 m2 (addr (dstAddr + 16)) fun j hj => ?_
      rw [addr_add_nat (dstAddr + 16) j (by unfold Fits at hDstFit; omega),
          show dstAddr + 16 + j = dstAddr + (16 + j) by omega]
      dsimp only [m2, m1]; rw [canWrite_write64, canWrite_write64]
      exact (hCanWriteDst _ (by
        unfold Within; have hlt64 : dstAddr + (16 + j) < 2 ^ 64 := by unfold Fits at hDstFit; omega
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; omega)).2
    have hCanW_dst24 : s7.mem.canWrite ((s7.readReg64 (.gpr 3#5) + 0x10#64) + 8#64) 8 = true := by
      rw [hs7_mem, hx3_7, hAddDst16, hAddDst24]
      refine canWrite8_of_canWrite1 m2 (addr (dstAddr + 24)) fun j hj => ?_
      rw [addr_add_nat (dstAddr + 24) j (by unfold Fits at hDstFit; omega),
          show dstAddr + 24 + j = dstAddr + (24 + j) by omega]
      dsimp only [m2, m1]; rw [canWrite_write64, canWrite_write64]
      exact (hCanWriteDst _ (by
        unfold Within; have hlt64 : dstAddr + (24 + j) < 2 ^ 64 := by unfold Fits at hDstFit; omega
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; omega)).2
    obtain ⟨s8, hs8⟩ : ∃ s8, s8 = e.prog.evalInst iStp1 s7 := ⟨_, rfl⟩
    have hst7 := step_stp_off e.prog s7 3#5 0x10#64 hCanW_dst16 hCanW_dst24
    rw [← hs8] at hst7
    obtain ⟨hpc8, hsp8, hrun8, hmem8, hreg8⟩ := hst7
    let m3 := m2.write64 (addr (dstAddr + 16)) (s.mem.read64 (addr (srcAddr + 16)))
    let m4 := m3.write64 (addr (dstAddr + 24)) (s.mem.read64 (addr (srcAddr + 24)))
    have hs8_mem : s8.mem = m4 := by
      rw [hmem8, hs7_mem, hx3_7, hAddDst16, hAddDst24, hx16_7', hx17_7']
    have hpc8' : s8.pc = e.base + BitVec.ofNat 64 (4 * (w0 + 8)) := by
      rw [hpc8, hpc7', BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 1 <;> exact congrArg (BitVec.ofNat 64) (by omega)
    have hx3_8 : s8.readReg64 (.gpr 3#5) = addr dstAddr := by rw [hreg8 3#5, hx3_7]
    have hsrc8 : s8.readReg64 (.gpr srcReg) = addr srcAddr := by rw [hreg8 srcReg, hsrc7]
    have hL4 : (Arm64.Program.ofWords e.base words0.toList).CodeLoaded m4 := by
      refine codeLoaded_write64 e.base words0 m3 (dstAddr + 24) hDF3 _
        (fun i hi hw => hNoWrapCode i hi (by dsimp only [Within] at hw ⊢; omega)) ?_
      exact codeLoaded_write64 e.base words0 m2 (dstAddr + 16) hDF2 _
        (fun i hi hw => hNoWrapCode i hi (by dsimp only [Within] at hw ⊢; omega)) hL2

    -- Step 8: ldr x16, [srcReg, #0x20]
    have hf8 : e.prog.fetchMem s8.mem s8.pc = some (iLdr4 srcReg) := by
      rw [hs8_mem, hpc8']; exact fetchK 8 (by omega) m4 hL4 (iLdr4 srcReg) hdec8
    have hAddSrc32 : addr srcAddr + 0x20#64 = addr (srcAddr + 32) :=
      addr_add_nat srcAddr 32 (by unfold Fits at hSrcFit; omega)
    have hCanR_s8_32 : s8.mem.canRead (s8.readReg64 (.gpr srcReg) + 0x20#64) 8 = true := by
      rw [hs8_mem, hsrc8, hAddSrc32]
      refine canRead8_of_canRead1 m4 (addr (srcAddr + 32)) fun j hj => ?_
      rw [addr_add_nat (srcAddr + 32) j (by unfold Fits at hSrcFit; omega),
          show srcAddr + 32 + j = srcAddr + (32 + j) by omega]
      dsimp only [m4, m3, m2, m1]
      refine canRead_mono_write64 _ _ _ _ (canRead_mono_write64 _ _ _ _ (canRead_mono_write64 _ _ _ _ (canRead_mono_write64 _ _ _ _ (hCanReadSrc _ (by
        unfold Within; have hlt64 : srcAddr + (32 + j) < 2 ^ 64 := by unfold Fits at hSrcFit; omega
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; omega)))))
    obtain ⟨s9, hs9⟩ : ∃ s9, s9 = e.prog.evalInst (iLdr4 srcReg) s8 := ⟨_, rfl⟩
    have hst8 := step_ldr_off e.prog s8 16#5 srcReg 0x20#64 (by decide) hCanR_s8_32
    rw [← hs9] at hst8
    obtain ⟨hpc9, hmem9, hrun9, hsp9, hx16_9, hreg9⟩ := hst8
    have hpc9' : s9.pc = e.base + BitVec.ofNat 64 (4 * (w0 + 9)) := by
      rw [hpc9, hpc8', BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 1 <;> exact congrArg (BitVec.ofNat 64) (by omega)
    have hs9_mem : s9.mem = m4 := by rw [hmem9, hs8_mem]
    have hx3_9 : s9.readReg64 (.gpr 3#5) = addr dstAddr := by rw [hreg9 3#5 (by decide), hx3_8]
    have hm4_src32_out : ∀ k, 32 ≤ k → k < 40 → m4.read8 (addr (srcAddr + k)) = s.mem.read8 (addr (srcAddr + k)) := by
      intro k hk1 hk2
      have hnot : ¬Within dstAddr 40 (addr (srcAddr + k)) := by
        unfold Within; have hlt64 : srcAddr + k < 2 ^ 64 := by unfold Fits at hSrcFit; omega
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; rcases hApart with ha | ha <;> omega
      dsimp only [m4, m3]
      rw [read8_write64_outside _ (dstAddr + 24) hDF3 _ _ (fun h => hnot ⟨by dsimp only [Within] at h ⊢; omega, by dsimp only [Within] at h ⊢; omega⟩),
          read8_write64_outside _ (dstAddr + 16) hDF2 _ _ (fun h => hnot ⟨by dsimp only [Within] at h ⊢; omega, by dsimp only [Within] at h ⊢; omega⟩),
          hm2_src_out k (by omega) hk2]
    have hx16_9' : s9.readReg64 (.gpr 16#5) = s.mem.read64 (addr (srcAddr + 32)) := by
      rw [hx16_9, hs8_mem, hsrc8, hAddSrc32]
      have ha : ∀ j < 8, addr (srcAddr + 32) + BitVec.ofNat 64 j = addr (srcAddr + (32 + j)) := fun j hj => by
        rw [addr_add_nat (srcAddr + 32) j (by unfold Fits at hSrcFit; omega), show srcAddr + 32 + j = srcAddr + (32 + j) by omega]
      simp only [Arm64.Memory.read64,
        ha 0 (by omega), hm4_src32_out 32 (by omega) (by omega),
        ha 1 (by omega), hm4_src32_out 33 (by omega) (by omega),
        ha 2 (by omega), hm4_src32_out 34 (by omega) (by omega),
        ha 3 (by omega), hm4_src32_out 35 (by omega) (by omega),
        ha 4 (by omega), hm4_src32_out 36 (by omega) (by omega),
        ha 5 (by omega), hm4_src32_out 37 (by omega) (by omega),
        ha 6 (by omega), hm4_src32_out 38 (by omega) (by omega),
        ha 7 (by omega), hm4_src32_out 39 (by omega) (by omega)]

    -- Step 9: str x16, [x3, #0x20]
    have hf9 : e.prog.fetchMem s9.mem s9.pc = some iStr4 := by
      rw [hs9_mem, hpc9']; exact fetchK 9 (by omega) m4 hL4 iStr4 hdec9
    have hAddDst32 : addr dstAddr + 0x20#64 = addr (dstAddr + 32) :=
      addr_add_nat dstAddr 32 (by unfold Fits at hDstFit; omega)
    have hCanW_dst32 : s9.mem.canWrite (s9.readReg64 (.gpr 3#5) + 0x20#64) 8 = true := by
      rw [hs9_mem, hx3_9, hAddDst32]
      refine canWrite8_of_canWrite1 m4 (addr (dstAddr + 32)) fun j hj => ?_
      rw [addr_add_nat (dstAddr + 32) j (by unfold Fits at hDstFit; omega),
          show dstAddr + 32 + j = dstAddr + (32 + j) by omega]
      dsimp only [m4, m3, m2, m1]; rw [canWrite_write64, canWrite_write64, canWrite_write64, canWrite_write64]
      exact (hCanWriteDst _ (by
        unfold Within; have hlt64 : dstAddr + (32 + j) < 2 ^ 64 := by unfold Fits at hDstFit; omega
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; omega)).2
    obtain ⟨s10, hs10⟩ : ∃ s10, s10 = e.prog.evalInst iStr4 s9 := ⟨_, rfl⟩
    have hst9 := step_str_off e.prog s9 16#5 3#5 0x20#64 hCanW_dst32
    rw [← hs10] at hst9
    obtain ⟨hpc10, hsp10, hrun10, hmem10, hreg10⟩ := hst9
    let m5 := m4.write64 (addr (dstAddr + 32)) (s.mem.read64 (addr (srcAddr + 32)))
    have hs10_mem : s10.mem = m5 := by
      rw [hmem10, hs9_mem, hx3_9, hAddDst32, hx16_9']
    have hpc10' : s10.pc = e.base + BitVec.ofNat 64 (4 * (w0 + 10)) := by
      rw [hpc10, hpc9', BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 1 <;> exact congrArg (BitVec.ofNat 64) (by omega)
    have hL5 : (Arm64.Program.ofWords e.base words0.toList).CodeLoaded m5 :=
      codeLoaded_write64 e.base words0 m4 (dstAddr + 32) hDF4 _
        (fun i hi hw => hNoWrapCode i hi (by dsimp only [Within] at hw ⊢; omega)) hL4

    let evs : List Event :=
      [e.mkEvent (iLdrSrc0 srcReg) s, e.mkEvent iLdrDst0 s1, e.mkEvent iCmp s2,
       e.mkEvent iBls s3, e.mkEvent (iLdp0 srcReg) s4, e.mkEvent iStp0 s5,
       e.mkEvent (iLdp1 srcReg) s6, e.mkEvent iStp1 s7, e.mkEvent (iLdr4 srcReg) s8,
       e.mkEvent iStr4 s9]
    have hseg : DSeg e.prog e.mkEvent s s10 evs :=
      .step hRun hf0 rfl rfl hs1
      (.step (by rw [hrun1, hRun]) hf1 rfl rfl hs2
      (.step (by rw [hrun2, hrun1, hRun]) hf2 rfl rfl hs3
      (.step (by rw [hrun3, hrun2, hrun1, hRun]) hf3 rfl rfl hs4
      (.step (by rw [hrun4, hrun3, hrun2, hrun1, hRun]) hf4 rfl rfl hs5
      (.step (by rw [hrun5, hrun4, hrun3, hrun2, hrun1, hRun]) hf5 rfl rfl hs6
      (.step (by rw [hrun6, hrun5, hrun4, hrun3, hrun2, hrun1, hRun]) hf6 rfl rfl hs7
      (.step (by rw [hrun7, hrun6, hrun5, hrun4, hrun3, hrun2, hrun1, hRun]) hf7 rfl rfl hs8
      (.step (by rw [hrun8, hrun7, hrun6, hrun5, hrun4, hrun3, hrun2, hrun1, hRun]) hf8 rfl rfl hs9
      (.step (by rw [hrun9, hrun8, hrun7, hrun6, hrun5, hrun4, hrun3, hrun2, hrun1, hRun]) hf9 rfl rfl hs10
      (.nil s10))))))))))

    have hregs10 : ∀ k : BitVec 5, k ≠ 3#5 → k ≠ 16#5 → k ≠ 17#5 → s10.readReg64 (.gpr k) = s.readReg64 (.gpr k) := by
      intro k hk3 hk16 hk17
      rw [hreg10 k, hreg9 k hk16, hreg8 k, hreg7 k hk16 hk17, hreg6 k,
          hreg5 k hk16 hk17, hreg4 k, hreg3 k, hreg2 k hk17, hreg1 k hk16]
    have hmem10_out : ∀ p, ¬Within dstAddr 40 p → s10.mem.read8 p = s.mem.read8 p := by
      intro p hp
      rw [hs10_mem]
      dsimp only [m5, m4, m3, m2, m1]
      rw [read8_write64_outside _ (dstAddr + 32) hDF4 _ _ (fun h => hp ⟨by dsimp only [Within] at h ⊢; omega, by dsimp only [Within] at h ⊢; omega⟩),
          read8_write64_outside _ (dstAddr + 24) hDF3 _ _ (fun h => hp ⟨by dsimp only [Within] at h ⊢; omega, by dsimp only [Within] at h ⊢; omega⟩),
          read8_write64_outside _ (dstAddr + 16) hDF2 _ _ (fun h => hp ⟨by dsimp only [Within] at h ⊢; omega, by dsimp only [Within] at h ⊢; omega⟩),
          read8_write64_outside _ (dstAddr + 8) hDF1 _ _ (fun h => hp ⟨by dsimp only [Within] at h ⊢; omega, by dsimp only [Within] at h ⊢; omega⟩),
          read8_write64_outside _ dstAddr hDF0 _ _ (fun h => hp ⟨by dsimp only [Within] at h ⊢; omega, by dsimp only [Within] at h ⊢; omega⟩)]
    have hperm10_out : ∀ p, ¬Within dstAddr 40 p →
        (s.mem.canRead p 1 = true → s10.mem.canRead p 1 = true) ∧
        (s.mem.canWrite p 1 = true → s10.mem.canWrite p 1 = true) := by
      intro p _
      rw [hs10_mem]; dsimp only [m5, m4, m3, m2, m1]
      refine ⟨fun h => canRead_mono_write64 _ _ _ _ (canRead_mono_write64 _ _ _ _ (canRead_mono_write64 _ _ _ _ (canRead_mono_write64 _ _ _ _ (canRead_mono_write64 _ _ _ _ h)))),
              fun h => by simp [canWrite_write64, h]⟩
    have hholds : HoldsCheckpoint (fun p => s10.mem.read8 p) dstAddr (checkpointAt mInit srcAddr) := by
      apply holdsCheckpoint_of_copy
      intro i hi
      rw [hs10_mem, write5_mem_read8 s.mem s.mem m1 m2 m3 m4 m5 dstAddr srcAddr hDstFit hSrcFit
        rfl rfl rfl rfl rfl i hi, hMemSrc i hi]

    have hev4 : e.mkEvent (iLdp0 srcReg) s4 =
        ⟨s4.pc, s.sp, [⟨false, addr srcAddr, 8⟩, ⟨false, addr (srcAddr + 8), 8⟩], none⟩ := by
      simp [hMkEv, mkEv, dataAccesses, iLdp0, evalAddrMode, hsrc4, hAddSrc8, hsp4, hsp3, hsp2, hsp1]
    have hev5 : e.mkEvent iStp0 s5 =
        ⟨s5.pc, s.sp, [⟨true, addr dstAddr, 8⟩, ⟨true, addr (dstAddr + 8), 8⟩], none⟩ := by
      simp [hMkEv, mkEv, dataAccesses, iStp0, evalAddrMode, hx3_5, hAddDst8, hsp5, hsp4, hsp3, hsp2, hsp1]
    have hev6 : e.mkEvent (iLdp1 srcReg) s6 =
        ⟨s6.pc, s.sp, [⟨false, addr (srcAddr + 16), 8⟩, ⟨false, addr (srcAddr + 24), 8⟩], none⟩ := by
      simp [hMkEv, mkEv, dataAccesses, iLdp1, evalAddrMode, hsrc6, hAddSrc16, hAddSrc24,
        hsp6, hsp5, hsp4, hsp3, hsp2, hsp1]
    have hev7 : e.mkEvent iStp1 s7 =
        ⟨s7.pc, s.sp, [⟨true, addr (dstAddr + 16), 8⟩, ⟨true, addr (dstAddr + 24), 8⟩], none⟩ := by
      simp [hMkEv, mkEv, dataAccesses, iStp1, evalAddrMode, hx3_7, hAddDst16, hAddDst24,
        hsp7, hsp6, hsp5, hsp4, hsp3, hsp2, hsp1]
    have hev8 : e.mkEvent (iLdr4 srcReg) s8 =
        ⟨s8.pc, s.sp, [⟨false, addr (srcAddr + 32), 8⟩], none⟩ := by
      simp [hMkEv, mkEv, dataAccesses, iLdr4, evalAddrMode, hsrc8, hAddSrc32,
        hsp8, hsp7, hsp6, hsp5, hsp4, hsp3, hsp2, hsp1]
    have hev9 : e.mkEvent iStr4 s9 =
        ⟨s9.pc, s.sp, [⟨true, addr (dstAddr + 32), 8⟩], none⟩ := by
      simp [hMkEv, mkEv, dataAccesses, iStr4, evalAddrMode, hx3_9, hAddDst32,
        hsp9, hsp8, hsp7, hsp6, hsp5, hsp4, hsp3, hsp2, hsp1]
    have hSF16 : Fits (srcAddr + 16) 8 := by unfold Fits at hSrcFit ⊢; omega
    have hSF24 : Fits (srcAddr + 24) 8 := by unfold Fits at hSrcFit ⊢; omega
    have hSF32 : Fits (srcAddr + 32) 8 := by unfold Fits at hSrcFit ⊢; omega
    have hSF8 : Fits (srcAddr + 8) 8 := by unfold Fits at hSrcFit ⊢; omega
    have hDB4_r : dataBytes e false [e.mkEvent (iLdp0 srcReg) s4] =
        ((List.range 8).map (fun j => addr (srcAddr + j)) ++
         (List.range 8).map (fun j => addr (srcAddr + 8 + j))).filter (pubFilter e) :=
      dataBytes_pair e _ false srcAddr (srcAddr + 8) hSrcF8 hSF8 (by rw [hev4])
    have hDB4_w : dataBytes e true [e.mkEvent (iLdp0 srcReg) s4] = [] := by simp [dataBytes, hev4]
    have hDB5_r : dataBytes e false [e.mkEvent iStp0 s5] = [] := by simp [dataBytes, hev5]
    have hDB5_w : dataBytes e true [e.mkEvent iStp0 s5] =
        ((List.range 8).map (fun j => addr (dstAddr + j)) ++
         (List.range 8).map (fun j => addr (dstAddr + 8 + j))).filter (pubFilter e) :=
      dataBytes_pair e _ true dstAddr (dstAddr + 8) hDstF8 hDF1 (by rw [hev5])
    have hDB6_r : dataBytes e false [e.mkEvent (iLdp1 srcReg) s6] =
        ((List.range 8).map (fun j => addr (srcAddr + 16 + j)) ++
         (List.range 8).map (fun j => addr (srcAddr + 24 + j))).filter (pubFilter e) :=
      dataBytes_pair e _ false (srcAddr + 16) (srcAddr + 24) hSF16 hSF24 (by rw [hev6])
    have hDB6_w : dataBytes e true [e.mkEvent (iLdp1 srcReg) s6] = [] := by simp [dataBytes, hev6]
    have hDB7_r : dataBytes e false [e.mkEvent iStp1 s7] = [] := by simp [dataBytes, hev7]
    have hDB7_w : dataBytes e true [e.mkEvent iStp1 s7] =
        ((List.range 8).map (fun j => addr (dstAddr + 16 + j)) ++
         (List.range 8).map (fun j => addr (dstAddr + 24 + j))).filter (pubFilter e) :=
      dataBytes_pair e _ true (dstAddr + 16) (dstAddr + 24) hDF2 hDF3 (by rw [hev7])
    have hDB8_r : dataBytes e false [e.mkEvent (iLdr4 srcReg) s8] =
        ((List.range 8).map (fun j => addr (srcAddr + 32 + j))).filter (pubFilter e) :=
      dataBytes_single e _ false (srcAddr + 32) 8 hSF32 (by rw [hev8])
    have hDB8_w : dataBytes e true [e.mkEvent (iLdr4 srcReg) s8] = [] := by simp [dataBytes, hev8]
    have hDB9_r : dataBytes e false [e.mkEvent iStr4 s9] = [] := by simp [dataBytes, hev9]
    have hDB9_w : dataBytes e true [e.mkEvent iStr4 s9] =
        ((List.range 8).map (fun j => addr (dstAddr + 32 + j))).filter (pubFilter e) :=
      dataBytes_single e _ true (dstAddr + 32) 8 hDF4 (by rw [hev9])

    have hSplit10 : ∀ w (e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 : Event),
        dataBytes e w [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9] =
          dataBytes e w [e0] ++ dataBytes e w [e1] ++ dataBytes e w [e2] ++
          dataBytes e w [e3] ++ dataBytes e w [e4] ++ dataBytes e w [e5] ++
          dataBytes e w [e6] ++ dataBytes e w [e7] ++ dataBytes e w [e8] ++
          dataBytes e w [e9] := by
      intro w e0 e1 e2 e3 e4 e5 e6 e7 e8 e9
      simp only [dataBytes, List.flatMap_cons, List.flatMap_nil, List.flatMap_append,
        List.append_nil, List.filter_append, List.append_assoc]
    have hReads : dataBytes e false evs =
        (raiseReads srcAddr dstAddr (decide (u64At mInit dstAddr < u64At mInit srcAddr))).filter (pubFilter e) := by
      dsimp only [evs]
      rw [hSplit10, hDB0_r, hDB1_r, hDB2_r, hDB3_r, hDB4_r, hDB5_r, hDB6_r, hDB7_r, hDB8_r, hDB9_r]
      simp only [hlt, decide_true, raiseReads, ite_true, List.append_nil, List.filter_append, List.append_assoc]
    have hWrites : dataBytes e true evs =
        (raiseWrites dstAddr (decide (u64At mInit dstAddr < u64At mInit srcAddr))).filter (pubFilter e) := by
      dsimp only [evs]
      rw [hSplit10, hDB0_w, hDB1_w, hDB2_w, hDB3_w, hDB4_w, hDB5_w, hDB6_w, hDB7_w, hDB8_w, hDB9_w]
      simp only [hlt, decide_true, raiseWrites, ite_true, List.nil_append, List.filter_append, List.append_assoc]
    have hCalls : calls e evs = [] := by
      simp [evs, calls, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8, hev9]
    have hLow : ∀ ev ∈ evs, ev.low = s.sp := by
      intro ev hev
      simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8, hev9]
    refine ⟨s10, evs, hseg, by simp [evs, hlt], by rw [hrun10, hrun9, hrun8, hrun7, hrun6, hrun5, hrun4, hrun3, hrun2, hrun1, hRun],
      hpc10', by rw [hsp10, hsp9, hsp8, hsp7, hsp6, hsp5, hsp4, hsp3, hsp2, hsp1],
      hregs10, ?_, hmem10_out, hperm10_out, ?_, hReads, hWrites, hCalls, hLow⟩
    · rw [hs10_mem]; exact hL5
    · simp only [hlt, ↓reduceIte]; exact hholds

  · -- Branch TAKEN: skip copy (steps 0..3)
    have hCondT : ConditionHolds .LS s3.pstate = true := by
      rw [hCond3]; exact decide_eq_true (by omega)
    obtain ⟨s4, hs4⟩ : ∃ s4, s4 = e.prog.evalInst iBls s3 := ⟨_, rfl⟩
    have hst3 := step_bCond e.prog .LS 0x1c#64 s3
    rw [← hs4] at hst3
    obtain ⟨hpc4, hmem4, hsp4, hrun4, hreg4⟩ := hst3
    have hpc4' : s4.pc = e.base + BitVec.ofNat 64 (4 * (w0 + 10)) := by
      simp only [hpc4, hCondT, ↓reduceIte, hpc3', BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 1 <;> exact congrArg (BitVec.ofNat 64) (by omega)
    have hs4_mem : s4.mem = s.mem := by rw [hmem4, hmem3, hmem2, hmem1]
    let evs : List Event :=
      [e.mkEvent (iLdrSrc0 srcReg) s, e.mkEvent iLdrDst0 s1, e.mkEvent iCmp s2, e.mkEvent iBls s3]
    have hseg : DSeg e.prog e.mkEvent s s4 evs :=
      .step hRun hf0 rfl rfl hs1
      (.step (by rw [hrun1, hRun]) hf1 rfl rfl hs2
      (.step (by rw [hrun2, hrun1, hRun]) hf2 rfl rfl hs3
      (.step (by rw [hrun3, hrun2, hrun1, hRun]) hf3 rfl rfl hs4
      (.nil s4))))
    have hregs4 : ∀ k : BitVec 5, k ≠ 3#5 → k ≠ 16#5 → k ≠ 17#5 → s4.readReg64 (.gpr k) = s.readReg64 (.gpr k) := by
      intro k _ hk16 hk17
      rw [hreg4 k, hreg3 k, hreg2 k hk17, hreg1 k hk16]
    have hSplit4 : ∀ w (e0 e1 e2 e3 : Event),
        dataBytes e w [e0, e1, e2, e3] =
          dataBytes e w [e0] ++ dataBytes e w [e1] ++ dataBytes e w [e2] ++ dataBytes e w [e3] := by
      intro w e0 e1 e2 e3
      simp only [dataBytes, List.flatMap_cons, List.flatMap_nil, List.flatMap_append,
        List.append_nil, List.filter_append, List.append_assoc]
    have hReads : dataBytes e false evs =
        (raiseReads srcAddr dstAddr (decide (u64At mInit dstAddr < u64At mInit srcAddr))).filter (pubFilter e) := by
      dsimp only [evs]
      rw [hSplit4, hDB0_r, hDB1_r, hDB2_r, hDB3_r]
      simp only [hlt, decide_false, raiseReads, Bool.false_eq_true, ite_false,
        List.append_nil, List.filter_append, List.append_assoc]
    have hWrites : dataBytes e true evs =
        (raiseWrites dstAddr (decide (u64At mInit dstAddr < u64At mInit srcAddr))).filter (pubFilter e) := by
      dsimp only [evs]
      rw [hSplit4, hDB0_w, hDB1_w, hDB2_w, hDB3_w]
      simp [hlt, raiseWrites]
    have hCalls : calls e evs = [] := by
      simp [evs, calls, hev0, hev1, hev2, hev3]
    have hLow : ∀ ev ∈ evs, ev.low = s.sp := by
      intro ev hev
      simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl <;> simp [hev0, hev1, hev2, hev3]
    refine ⟨s4, evs, hseg, by simp [evs, hlt], by rw [hrun4, hrun3, hrun2, hrun1, hRun],
      hpc4', by rw [hsp4, hsp3, hsp2, hsp1], hregs4, by rw [hs4_mem]; exact hLoaded,
      fun p _ => by rw [hs4_mem], fun p _ => by rw [hs4_mem]; exact ⟨fun h => h, fun h => h⟩,
      by simp only [hlt, ↓reduceIte]; exact hs4_mem, hReads, hWrites, hCalls, hLow⟩

/-! ## Full Function Evaluation -/

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a) (spec.readable m a) (spec.writable m a) e m)
    (_hbound : e.stackBytes = spec.stackBound .arm64 m a) :
    ∃ f evs, DWalk e.prog e.mkEvent 0 e.state f evs ∧
      spec.Guarantees .arm64 stepBound (stack e) m a (project e f evs) ∧
      Returned e f ∧
      (project e f evs).reads =
        ((raiseReads a.justified (a.store + 104) (decide (u64At m (a.store + 104) < u64At m a.justified)) ++
          raiseReads a.finalized (a.store + 144) (decide (u64At m (a.store + 144) < u64At m a.finalized))).filter (pubFilter e)) ∧
      (project e f evs).writes =
        ((raiseWrites (a.store + 104) (decide (u64At m (a.store + 104) < u64At m a.justified)) ++
          raiseWrites (a.store + 144) (decide (u64At m (a.store + 144) < u64At m a.finalized))).filter (pubFilter e)) ∧
      (project e f evs).calls = [] ∧
      (project e f evs).steps =
        1 + (if u64At m (a.store + 104) < u64At m a.justified then 10 else 4) +
        1 + (if u64At m (a.store + 144) < u64At m a.finalized then 10 else 4) + 1 := by
  rcases hfix with ⟨hProg, hText, hMkEv, hOff⟩
  rcases hent with ⟨_, hStoreFit, _, hJusFit, _, hFinFit, hApartSJ, hApartSF⟩
  have hLoaded : (Arm64.Program.ofWords e.base words0.toList).CodeLoaded e.state.mem := by
    rw [← hProg]; exact hadm.loaded
  have hPc0 : e.state.pc = e.base + BitVec.ofNat 64 (4 * 0) := by
    rw [hadm.pc, hOff]
  have hRun0 : e.state.status = .Running := hadm.running
  have hX0 : e.state.readReg64 (.gpr 0#5) = addr a.store := by
    simpa [argsList, UpdateUnrealizedCheckpoints.argsList, argReg, addr] using
      hadm.argRegs 0 (by simp [argsList, UpdateUnrealizedCheckpoints.argsList])
  have hX1 : e.state.readReg64 (.gpr 1#5) = addr a.justified := by
    simpa [argsList, UpdateUnrealizedCheckpoints.argsList, argReg, addr] using
      hadm.argRegs 1 (by simp [argsList, UpdateUnrealizedCheckpoints.argsList])
  have hX2 : e.state.readReg64 (.gpr 2#5) = addr a.finalized := by
    simpa [argsList, UpdateUnrealizedCheckpoints.argsList, argReg, addr] using
      hadm.argRegs 2 (by simp [argsList, UpdateUnrealizedCheckpoints.argsList])

  have hDst1Fit : Fits (a.store + 104) 40 := by
    unfold Fits at hStoreFit ⊢; unfold STORE_FIXED STORE_CONFIG CONFIG_SIZE at hStoreFit; omega
  have hDst2Fit : Fits (a.store + 144) 40 := by
    unfold Fits at hStoreFit ⊢; unfold STORE_FIXED STORE_CONFIG CONFIG_SIZE at hStoreFit; omega
  have hApart1 : Apart (a.store + 104) 40 a.justified 40 := by
    unfold Apart at hApartSJ ⊢; unfold STORE_FIXED STORE_CONFIG CONFIG_SIZE CHECKPOINT_BYTES at hApartSJ; omega
  have hApart2 : Apart (a.store + 144) 40 a.finalized 40 := by
    unfold Apart at hApartSF ⊢; unfold STORE_FIXED STORE_CONFIG CONFIG_SIZE CHECKPOINT_BYTES at hApartSF; omega
  have hApart1Fin : Apart (a.store + 104) 40 a.finalized 40 := by
    unfold Apart at hApartSF ⊢; unfold STORE_FIXED STORE_CONFIG CONFIG_SIZE CHECKPOINT_BYTES at hApartSF; omega

  have hNoWrapCode1 : ∀ i < 4 * words0.size, ¬Within (a.store + 104) 40 (e.base + BitVec.ofNat 64 i) := by
    intro i hi hw
    have hlt64 : i < 2 ^ 64 := Nat.lt_trans hi (by rw [words0_size]; decide)
    have hpl : e.base.toNat + (4 * words0.size) ≤ 2 ^ 64 := by rw [← hText]; exact hadm.placed
    have hsum : (e.base + BitVec.ofNat 64 i).toNat = e.base.toNat + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64, Nat.mod_eq_of_lt (by omega)]
    apply hadm.dataApart (e.base + BitVec.ofNat 64 i) (by
      dsimp only [Within] at hw
      unfold spec UpdateUnrealizedCheckpoints.spec UpdateUnrealizedCheckpoints.writable
        STORE_UNREALIZED_JUSTIFIED_CHECKPOINT CHECKPOINT_BYTES Within
      omega)
    change Within e.base.toNat e.textBytes _
    rw [hText]; unfold Within; rw [hsum]; omega

  have hNoWrapCode2 : ∀ i < 4 * words0.size, ¬Within (a.store + 144) 40 (e.base + BitVec.ofNat 64 i) := by
    intro i hi hw
    have hlt64 : i < 2 ^ 64 := Nat.lt_trans hi (by rw [words0_size]; decide)
    have hpl : e.base.toNat + (4 * words0.size) ≤ 2 ^ 64 := by rw [← hText]; exact hadm.placed
    have hsum : (e.base + BitVec.ofNat 64 i).toNat = e.base.toNat + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64, Nat.mod_eq_of_lt (by omega)]
    apply hadm.dataApart (e.base + BitVec.ofNat 64 i) (by
      dsimp only [Within] at hw
      unfold spec UpdateUnrealizedCheckpoints.spec UpdateUnrealizedCheckpoints.writable
        STORE_UNREALIZED_JUSTIFIED_CHECKPOINT CHECKPOINT_BYTES Within
      omega)
    change Within e.base.toNat e.textBytes _
    rw [hText]; unfold Within; rw [hsum]; omega

  -- Step 0: add x3, x0, #0x68
  have hf0 : e.prog.fetchMem e.state.mem e.state.pc = some iAddJ := by
    rw [hPc0, hProg, fetch_word_at e.base words0 e.state.mem hLoaded ⟨0, by rw [words0_size]; decide⟩]
    exact dec_00
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst iAddJ e.state := ⟨_, rfl⟩
  have hst0 := step_add_imm e.prog e.state 0x68#12
  rw [← hs1] at hst0
  obtain ⟨hpc1, hmem1, hrun1, hsp1, hx3_1, hreg1⟩ := hst0
  have hpc1' : s1.pc = e.base + BitVec.ofNat 64 (4 * 1) := by
    rw [hpc1, hPc0, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hx3_1' : s1.readReg64 (.gpr 3#5) = addr (a.store + 104) := by
    rw [hx3_1, hX0]
    exact addr_add_nat a.store 104 (by unfold Fits at hDst1Fit; omega)
  have hev0 : e.mkEvent iAddJ e.state = ⟨e.state.pc, e.state.sp, [], none⟩ := by
    simp [hMkEv, mkEv, dataAccesses, iAddJ]

  -- First RAISE block (words 1..10)
  obtain ⟨sA, evsA, hsegA, hlenA, hrunA, hpcA, hspA, hregA, hLoadedA, hmemOutA, hpermOutA,
      hchkA, hreadsA, hwritesA, hcallsA, hlowA⟩ :=
    raise_exec e s1 1 1#5 a.justified (a.store + 104) m
      hProg hMkEv (by rw [hmem1]; exact hLoaded) (by rw [hrun1, hRun0]) hpc1' hx3_1'
      (by rw [hreg1 1#5 (by decide), hX1])
      ⟨by decide, by decide, by decide, by decide⟩
      hJusFit hDst1Fit hApart1
      (fun i _ => by rw [hmem1]; exact hadm.memory _)
      (fun i _ => by rw [hmem1]; exact hadm.memory _)
      (fun p hp => by
        rw [hmem1]
        exact hadm.readPerm p (Or.inr (Or.inl (by exact hp))))
      (fun p hp => by
        rw [hmem1]
        exact hadm.writePerm p (by
          dsimp only [spec, UpdateUnrealizedCheckpoints.spec, UpdateUnrealizedCheckpoints.writable,
            STORE_UNREALIZED_JUSTIFIED_CHECKPOINT, CHECKPOINT_BYTES, Within] at hp ⊢
          omega))
      hNoWrapCode1 (by rw [words0_size]; decide)
      dec_01 dec_02 dec_03 dec_04 dec_05 dec_06 dec_07 dec_08 dec_09 dec_10

  -- Step at word 11: add x3, x0, #0x90
  have hf11 : e.prog.fetchMem sA.mem sA.pc = some iAddF := by
    rw [hpcA, hProg, fetch_word_at e.base words0 sA.mem hLoadedA ⟨11, by rw [words0_size]; decide⟩]
    exact dec_11
  obtain ⟨sB, hsB⟩ : ∃ sB, sB = e.prog.evalInst iAddF sA := ⟨_, rfl⟩
  have hst11 := step_add_imm e.prog sA 0x90#12
  rw [← hsB] at hst11
  obtain ⟨hpcB, hmemB, hrunB, hspB, hx3_B, hregB⟩ := hst11
  have hpcB' : sB.pc = e.base + BitVec.ofNat 64 (4 * 12) := by
    rw [hpcB, hpcA, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hx0_A : sA.readReg64 (.gpr 0#5) = addr a.store := by
    rw [hregA 0#5 (by decide) (by decide) (by decide), hreg1 0#5 (by decide), hX0]
  have hx2_A : sA.readReg64 (.gpr 2#5) = addr a.finalized := by
    rw [hregA 2#5 (by decide) (by decide) (by decide), hreg1 2#5 (by decide), hX2]
  have hx3_B' : sB.readReg64 (.gpr 3#5) = addr (a.store + 144) := by
    rw [hx3_B, hx0_A]
    exact addr_add_nat a.store 144 (by unfold Fits at hDst2Fit; omega)
  have hev11 : e.mkEvent iAddF sA = ⟨sA.pc, e.state.sp, [], none⟩ := by
    simp [hMkEv, mkEv, dataAccesses, iAddF, hspA, hsp1]

  -- Second RAISE block (words 12..21)
  obtain ⟨sC, evsC, hsegC, hlenC, hrunC, hpcC, hspC, hregC, hLoadedC, hmemOutC, hpermOutC,
      hchkC, hreadsC, hwritesC, hcallsC, hlowC⟩ :=
    raise_exec e sB 12 2#5 a.finalized (a.store + 144) m
      hProg hMkEv (by rw [hmemB]; exact hLoadedA) (by rw [hrunB, hrunA]) hpcB' hx3_B'
      (by rw [hregB 2#5 (by decide), hx2_A])
      ⟨by decide, by decide, by decide, by decide⟩
      hFinFit hDst2Fit hApart2
      (fun i _ => by
        rw [hmemB, hmemOutA _ (by
          unfold Within; have hlt : a.finalized + i < 2 ^ 64 := by unfold Fits CHECKPOINT_BYTES at hFinFit; omega
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; rcases hApart1Fin with ha | ha <;> omega),
          hmem1]
        exact hadm.memory _)
      (fun i _ => by
        rw [hmemB, hmemOutA _ (by
          unfold Within; have hlt : a.store + 144 + i < 2 ^ 64 := by unfold Fits at hDst2Fit; omega
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega),
          hmem1]
        exact hadm.memory _)
      (fun p hp => by
        have hnot1 : ¬Within (a.store + 104) 40 p := by
          intro hw; unfold Within at hw hp; rcases hApart1Fin with ha | ha <;> omega
        rw [hmemB]
        exact (hpermOutA p hnot1).1 (by rw [hmem1]; exact hadm.readPerm p (Or.inr (Or.inr hp))))
      (fun p hp => by
        have hnot1 : ¬Within (a.store + 104) 40 p := by
          intro hw; unfold Within at hw hp; omega
        have hw0 := hadm.writePerm p (by
          dsimp only [spec, UpdateUnrealizedCheckpoints.spec, UpdateUnrealizedCheckpoints.writable,
            STORE_UNREALIZED_JUSTIFIED_CHECKPOINT, CHECKPOINT_BYTES, Within] at hp ⊢
          omega)
        rw [hmemB]
        exact ⟨(hpermOutA p hnot1).1 (by rw [hmem1]; exact hw0.1),
               (hpermOutA p hnot1).2 (by rw [hmem1]; exact hw0.2)⟩)
      hNoWrapCode2 (by rw [words0_size]; decide)
      dec_12 dec_13 dec_14 dec_15 dec_16 dec_17 dec_18 dec_19 dec_20 dec_21

  -- Final ret at word 22
  have hf22 : e.prog.fetchMem sC.mem sC.pc = some iRet := by
    rw [hpcC, hProg, fetch_word_at e.base words0 sC.mem hLoadedC ⟨22, by rw [words0_size]; decide⟩]
    exact dec_22
  obtain ⟨f, hsf⟩ : ∃ f, f = e.prog.evalInst iRet sC := ⟨_, rfl⟩
  have hst22 := step_ret e.prog sC
  rw [← hsf] at hst22
  obtain ⟨hpcF, hmemF, hrunF, hspF, hregF⟩ := hst22
  have hev22 : e.mkEvent iRet sC = ⟨sC.pc, e.state.sp, [], none⟩ := by
    simp [hMkEv, mkEv, dataAccesses, iRet, hspC, hspB, hspA, hsp1]

  let preEvs : List Event := [e.mkEvent iAddJ e.state] ++ evsA ++ [e.mkEvent iAddF sA] ++ evsC
  let evs : List Event := preEvs ++ [e.mkEvent iRet sC]
  have hpreSeg : DSeg e.prog e.mkEvent e.state sC preEvs :=
    dseg_append (dseg_append (dseg_append
      (.step hRun0 hf0 rfl rfl hs1 (.nil s1)) hsegA)
      (.step hrunA hf11 rfl rfl hsB (.nil sB))) hsegC
  have hwalk : DWalk e.prog e.mkEvent 0 e.state f evs :=
    dseg_to_dwalk hpreSeg (by
      rw [hsf]; exact .last hrunC hf22 rfl (by rw [← hsf, hrunF]; exact hrunC))

  have hMemC_out : ∀ p, ¬Within (a.store + 104) 80 p → sC.mem.read8 p = e.state.mem.read8 p := by
    intro p hp
    have hp2 : ¬Within (a.store + 144) 40 p := fun h => hp ⟨by dsimp only [Within] at h ⊢; omega, by dsimp only [Within] at h ⊢; omega⟩
    have hp1 : ¬Within (a.store + 104) 40 p := fun h => hp ⟨by dsimp only [Within] at h ⊢; omega, by dsimp only [Within] at h ⊢; omega⟩
    rw [hmemOutC p hp2, hmemB, hmemOutA p hp1, hmem1]

  have hRet : Returned e f := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hpcF, hregC 30#5 (by decide) (by decide) (by decide), hregB 30#5 (by decide),
          hregA 30#5 (by decide) (by decide) (by decide), hreg1 30#5 (by decide)]
      rfl
    · rw [hspF, hspC, hspB, hspA, hsp1]
    · intro k hk1 hk2
      let r : BitVec 5 := BitVec.ofNat 5 k
      have hne3 : r ≠ 3#5 := by
        intro h; have := congrArg BitVec.toNat h
        change k % 32 = 3 at this; omega
      have hne16 : r ≠ 16#5 := by
        intro h; have := congrArg BitVec.toNat h
        change k % 32 = 16 at this; omega
      have hne17 : r ≠ 17#5 := by
        intro h; have := congrArg BitVec.toNat h
        change k % 32 = 17 at this; omega
      change f.readReg64 (.gpr r) = e.state.readReg64 (.gpr r)
      rw [hregF r, hregC r hne3 hne16 hne17, hregB r hne3,
          hregA r hne3 hne16 hne17, hreg1 r hne3]
    · change f.readReg64 (.gpr 18#5) = e.state.readReg64 (.gpr 18#5)
      rw [hregF 18#5, hregC 18#5 (by decide) (by decide) (by decide), hregB 18#5 (by decide),
          hregA 18#5 (by decide) (by decide) (by decide), hreg1 18#5 (by decide)]

  have hDB0_r : dataBytes e false [e.mkEvent iAddJ e.state] = [] := by simp [dataBytes, hev0]
  have hDB0_w : dataBytes e true [e.mkEvent iAddJ e.state] = [] := by simp [dataBytes, hev0]
  have hDB11_r : dataBytes e false [e.mkEvent iAddF sA] = [] := by simp [dataBytes, hev11]
  have hDB11_w : dataBytes e true [e.mkEvent iAddF sA] = [] := by simp [dataBytes, hev11]
  have hDB22_r : dataBytes e false [e.mkEvent iRet sC] = [] := by simp [dataBytes, hev22]
  have hDB22_w : dataBytes e true [e.mkEvent iRet sC] = [] := by simp [dataBytes, hev22]

  have hReads : (project e f evs).reads =
      ((raiseReads a.justified (a.store + 104) (decide (u64At m (a.store + 104) < u64At m a.justified)) ++
        raiseReads a.finalized (a.store + 144) (decide (u64At m (a.store + 144) < u64At m a.finalized))).filter (pubFilter e)) := by
    dsimp only [project, evs, preEvs]
    rw [dataBytes_append, dataBytes_append, dataBytes_append, dataBytes_append,
        hDB0_r, hDB11_r, hDB22_r, hreadsA, hreadsC]
    simp [List.filter_append]

  have hWrites : (project e f evs).writes =
      ((raiseWrites (a.store + 104) (decide (u64At m (a.store + 104) < u64At m a.justified)) ++
        raiseWrites (a.store + 144) (decide (u64At m (a.store + 144) < u64At m a.finalized))).filter (pubFilter e)) := by
    dsimp only [project, evs, preEvs]
    rw [dataBytes_append, dataBytes_append, dataBytes_append, dataBytes_append,
        hDB0_w, hDB11_w, hDB22_w, hwritesA, hwritesC]
    simp [List.filter_append]

  have hCalls : (project e f evs).calls = [] := by
    dsimp only [project, evs, preEvs]
    rw [calls_append, calls_append, calls_append, calls_append, hcallsA, hcallsC]
    simp [calls, hev0, hev11, hev22]

  have hStack : (project e f evs).stack ≤ spec.stackBound .arm64 m a := by
    dsimp only [project, spec, UpdateUnrealizedCheckpoints.spec]
    rw [stackUse_eq_zero_of_sp]
    · exact Nat.le_refl 0
    · intro ev hev
      simp only [evs, preEvs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with (((rfl | hevA) | rfl) | hevC) | rfl
      · simp [hev0]
      · rw [hlowA ev hevA, hsp1]
      · simp [hev11]
      · rw [hlowC ev hevC, hspB, hspA, hsp1]
      · simp [hev22]

  have hSteps : (project e f evs).steps =
      1 + (if u64At m (a.store + 104) < u64At m a.justified then 10 else 4) +
      1 + (if u64At m (a.store + 144) < u64At m a.finalized then 10 else 4) + 1 := by
    dsimp only [project, evs, preEvs]
    simp only [List.length_append, List.length_cons, List.length_nil, hlenA, hlenC]

  have hStepsLe : (project e f evs).steps ≤ stepBound m a := by
    rw [hSteps]; unfold stepBound
    by_cases h1 : u64At m (a.store + 104) < u64At m a.justified <;>
      by_cases h2 : u64At m (a.store + 144) < u64At m a.finalized <;>
      simp [h1, h2]

  have hResult : spec.result m a (project e f evs).status (project e f evs).after := by
    dsimp only [spec, UpdateUnrealizedCheckpoints.spec, UpdateUnrealizedCheckpoints.result,
      STORE_UNREALIZED_JUSTIFIED_CHECKPOINT, STORE_UNREALIZED_FINALIZED_CHECKPOINT, project]
    rw [show (fun p => f.mem.read8 p) = (fun p => sC.mem.read8 p) from by rw [hmemF]]
    refine ⟨?_, ?_⟩
    · rw [expectedStore_unrealizedJustifiedCheckpoint]
      dsimp only [STORE_UNREALIZED_JUSTIFIED_CHECKPOINT]
      have hnot2 : ∀ i < 40, ¬Within (a.store + 144) 40 (addr (a.store + 104 + i)) := by
        intro i hi hw
        unfold Within at hw
        have hlt64 : a.store + 104 + i < 2 ^ 64 := by unfold Fits at hDst1Fit; omega
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64] at hw; omega
      by_cases h1 : u64At m (a.store + 104) < u64At m a.justified
      · simp only [h1, ↓reduceIte] at hchkA ⊢
        exact holdsCheckpoint_of_mem_eq hchkA (fun i hi => by
          rw [hmemOutC _ (hnot2 i hi), hmemB])
      · simp only [h1, ↓reduceIte] at hchkA ⊢
        exact holdsCheckpoint_of_mem_eq (holdsCheckpoint_checkpointAt m (a.store + 104)) (fun i hi => by
          rw [hmemOutC _ (hnot2 i hi), hmemB, hchkA, hmem1]
          exact hadm.memory _)
    · rw [expectedStore_unrealizedFinalizedCheckpoint]
      dsimp only [STORE_UNREALIZED_FINALIZED_CHECKPOINT]
      by_cases h2 : u64At m (a.store + 144) < u64At m a.finalized
      · simp only [h2, ↓reduceIte] at hchkC ⊢
        exact hchkC
      · simp only [h2, ↓reduceIte] at hchkC ⊢
        exact holdsCheckpoint_of_mem_eq (holdsCheckpoint_checkpointAt m (a.store + 144)) (fun i hi => by
          have hnot1 : ¬Within (a.store + 104) 40 (addr (a.store + 144 + i)) := by
            unfold Within
            have hlt64 : a.store + 144 + i < 2 ^ 64 := by unfold Fits at hDst2Fit; omega
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; exact fun ⟨_, _⟩ => by omega
          rw [hchkC, hmemB, hmemOutA _ hnot1, hmem1]
          exact hadm.memory _)

  have hWritesPerm : ∀ p ∈ (project e f evs).writes,
      spec.writable m a p ∨ spec.resourceFootprint m a p := by
    intro p hp
    rw [hWrites, List.mem_filter, List.mem_append] at hp
    left
    dsimp only [spec, UpdateUnrealizedCheckpoints.spec, UpdateUnrealizedCheckpoints.writable,
      STORE_UNREALIZED_JUSTIFIED_CHECKPOINT, CHECKPOINT_BYTES, Within]
    rcases hp.1 with hp1 | hp2
    · have hw := raiseWrites_mem hp1 hDst1Fit
      dsimp only [Within] at hw; omega
    · have hw := raiseWrites_mem hp2 hDst2Fit
      dsimp only [Within] at hw; omega

  have hReadsPerm : ∀ p ∈ (project e f evs).reads,
      spec.readable m a p ∨ spec.writable m a p ∨ spec.resourceFootprint m a p := by
    intro p hp
    rw [hReads, List.mem_filter, List.mem_append] at hp
    left
    dsimp only [spec, UpdateUnrealizedCheckpoints.spec, UpdateUnrealizedCheckpoints.readable,
      STORE_UNREALIZED_JUSTIFIED_CHECKPOINT, CHECKPOINT_BYTES, Within]
    rcases hp.1 with hp1 | hp2
    · rcases raiseReads_mem hp1 hJusFit hDst1Fit with hr | hr
      · right; left; exact hr
      · left; dsimp only [Within] at hr; omega
    · rcases raiseReads_mem hp2 hFinFit hDst2Fit with hr | hr
      · right; right; exact hr
      · left; dsimp only [Within] at hr; omega

  have hUnchanged : ∀ p, ¬spec.writable m a p → ¬spec.resourceFootprint m a p →
      ¬stack e p → (project e f evs).after p = m p := by
    intro p hnw _ _
    dsimp only [project]
    rw [hmemF, hMemC_out p hnw]
    exact hadm.memory p

  refine ⟨f, evs, hwalk, ?_, hRet, hReads, hWrites, hCalls, hSteps⟩
  exact
    { result := hResult
      writes := hWritesPerm
      reads := hReadsPerm
      unchanged := hUnchanged
      rollback := fun _ _ hp => False.elim hp
      noFailedEffects := fun _ => rfl
      calls := fun c hc => by rw [hCalls] at hc; simp at hc
      stack := hStack
      steps := hStepsLe
      effects := rfl }

/-! ## Contract Theorems (`equal`, `publicTrace`, `nonVacuity`) -/

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a hent ⟨hfix, hadm⟩
  obtain ⟨f, evs, hwalk, hguar, hret, _, _, _, _⟩ := eval_fn e m a hent hfix hadm hadm.stackBytes
  refine ⟨⟨f, project e f evs, evs, hwalk, rfl⟩, ?_⟩
  intro f' run' ⟨evs', hw', hproj⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk hw'
  rw [hproj]
  exact ⟨hguar, hret⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent _ ⟨hfix₁, hadm₁⟩ ⟨hfix₂, hadm₂⟩
    hpub hnonsec hex₁ hex₂
  obtain ⟨f₁', evs₁', hwalk₁', _, _, hreads₁, hwrites₁, hcalls₁, hsteps₁⟩ :=
    eval_fn e₁ m₁ a hent hfix₁ hadm₁ hadm₁.stackBytes
  obtain ⟨f₂', evs₂', hwalk₂', _, _, hreads₂, hwrites₂, hcalls₂, hsteps₂⟩ :=
    eval_fn e₂ m₂ a hent hfix₂ hadm₂ hadm₂.stackBytes
  rcases hex₁ with ⟨evs₁, hwalk₁, hproj₁⟩
  rcases hex₂ with ⟨evs₂, hwalk₂, hproj₂⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk₁' hwalk₁
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk₂' hwalk₂
  rcases hent with ⟨_, hStoreFit, _, hJusFit, _, hFinFit, _, _⟩
  have heq_mem : ∀ (base len : Nat), (∀ j < len, spec.readable m₁ a (addr (base + j))) →
      Fits base len →
      ∀ j < len, m₁ (addr (base + j)) = m₂ (addr (base + j)) := by
    intro base len hr _ j hj
    exact hnonsec _ (hr j hj) (fun hs => by simp [spec, UpdateUnrealizedCheckpoints.spec] at hs)
  have hDst1Fit : Fits (a.store + 104) 40 := by
    unfold Fits at hStoreFit ⊢; unfold STORE_FIXED STORE_CONFIG CONFIG_SIZE at hStoreFit; omega
  have hDst2Fit : Fits (a.store + 144) 40 := by
    unfold Fits at hStoreFit ⊢; unfold STORE_FIXED STORE_CONFIG CONFIG_SIZE at hStoreFit; omega
  have huJ : u64At m₁ (a.store + 104) = u64At m₂ (a.store + 104) :=
    u64At_eq_of_bytes m₁ m₂ _ _ (heq_mem (a.store + 104) 8 (fun j hj => by
      left; unfold Within; have hlt : a.store + 104 + j < 2 ^ 64 := by unfold Fits at hDst1Fit; omega
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; unfold STORE_UNREALIZED_JUSTIFIED_CHECKPOINT CHECKPOINT_BYTES; omega)
      (by unfold Fits at hDst1Fit ⊢; omega))
  have huF : u64At m₁ (a.store + 144) = u64At m₂ (a.store + 144) :=
    u64At_eq_of_bytes m₁ m₂ _ _ (heq_mem (a.store + 144) 8 (fun j hj => by
      left; unfold Within; have hlt : a.store + 144 + j < 2 ^ 64 := by unfold Fits at hDst2Fit; omega
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; unfold STORE_UNREALIZED_JUSTIFIED_CHECKPOINT CHECKPOINT_BYTES; omega)
      (by unfold Fits at hDst2Fit ⊢; omega))
  have huJus : u64At m₁ a.justified = u64At m₂ a.justified :=
    u64At_eq_of_bytes m₁ m₂ _ _ (heq_mem a.justified 8 (fun j hj => by
      right; left; unfold Within; have hlt : a.justified + j < 2 ^ 64 := by unfold Fits CHECKPOINT_BYTES at hJusFit; omega
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; unfold CHECKPOINT_BYTES; omega)
      (by unfold Fits CHECKPOINT_BYTES at hJusFit; unfold Fits; omega))
  have huFin : u64At m₁ a.finalized = u64At m₂ a.finalized :=
    u64At_eq_of_bytes m₁ m₂ _ _ (heq_mem a.finalized 8 (fun j hj => by
      right; right; unfold Within; have hlt : a.finalized + j < 2 ^ 64 := by unfold Fits CHECKPOINT_BYTES at hFinFit; omega
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; unfold CHECKPOINT_BYTES; omega)
      (by unfold Fits CHECKPOINT_BYTES at hFinFit; unfold Fits; omega))
  have hPF : pubFilter e₁ = pubFilter e₂ := pubFilter_eq hpub
  rw [hproj₁, hproj₂]
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · rw [hreads₁, hreads₂, hPF, huJ, huJus, huF, huFin]
  · rw [hwrites₁, hwrites₂, hPF, huJ, huJus, huF, huFin]
  · rw [hcalls₁, hcalls₂]
  · rw [hsteps₁, hsteps₂, huJ, huJus, huF, huFin]

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a : Args := { store := 0x100000, justified := 0x200000, finalized := 0x300000 }
  let base : BitVec 64 := 0x1000#64
  let prog := Arm64.Program.ofWords base words0.toList
  have hlen : prog.code.length = 4 * words0.size := by
    simpa [prog, Array.length_toList] using ofWords_code_length base words0.toList
  have h92 : prog.code.length = 92 := by rw [hlen, words0_size]
  let mem : Arm64.Memory :=
    { cells := fun p =>
        if h : base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + prog.code.length then
          some (some Perm.rx, prog.code[p.toNat - base.toNat])
        else if 0x100000 ≤ p.toNat ∧ p.toNat < 0x100000 + STORE_FIXED then
          some (some Perm.rw, 0#8)
        else if 0x200000 ≤ p.toNat ∧ p.toNat < 0x200000 + 40 then
          some (some Perm.ro, 0#8)
        else if 0x300000 ≤ p.toNat ∧ p.toNat < 0x300000 + 40 then
          some (some Perm.ro, 0#8)
        else none }
  have hloaded : prog.CodeLoaded mem := by
    rw [Arm64.Program.CodeLoaded]
    refine ⟨by decide, by rw [hlen, words0_size]; decide, ?_⟩
    intro i hi
    have hlt : base.toNat + i < 2 ^ 64 := by rw [hlen, words0_size] at hi; change 0x1000 + i < 2 ^ 64; omega
    have hi64 : i < 2 ^ 64 := by rw [hlen, words0_size] at hi; omega
    have hnat : (prog.base + BitVec.ofNat 64 i).toNat = base.toNat + i := by
      change (base + BitVec.ofNat 64 i).toNat = base.toNat + i
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64, show base.toNat = 4096 from rfl]
      omega
    have hcond : base.toNat ≤ (prog.base + BitVec.ofNat 64 i).toNat ∧
        (prog.base + BitVec.ofNat 64 i).toNat < base.toNat + prog.code.length := by
      rw [hnat]; exact ⟨Nat.le_add_right _ _, by omega⟩
    have hidx : (prog.base + BitVec.ofNat 64 i).toNat - base.toNat = i := by rw [hnat]; omega
    have hcell : mem.cells (prog.base + BitVec.ofNat 64 i) =
        some (some Perm.rx, prog.code[i]) := by
      dsimp only [mem]; simp only [hcond, hidx]; rfl
    simp only [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hcell]
    exact ⟨trivial, rfl, rfl⟩
  let regs0 : Arm64.RegFile :=
    ((((Arm64.RegFile.empty.write 0#5 (addr a.store)).write 1#5 (addr a.justified)).write
      2#5 (addr a.finalized)).write 30#5 0x400000#64)
  let s : Arm64.State :=
    { regs := regs0, sp := 0x10000#64, pc := base,
      mem := mem, status := .Running }
  let e : Env :=
    { state := s, prog := prog, base := base, textBytes := 4 * words0.size,
      calleeName := fun _ => "", mkEvent := mkEv, stackBytes := 0, entryOffset := 0 }
  have himg : HasImage e := ⟨rfl, rfl, rfl, rfl⟩
  refine ⟨e, fun p => mem.read8 p, a,
    ⟨by decide, by unfold Fits a STORE_FIXED; decide,
     by decide, by unfold Fits a CHECKPOINT_BYTES; decide,
     by decide, by unfold Fits a CHECKPOINT_BYTES; decide,
     Or.inl (by unfold a STORE_FIXED; decide),
     Or.inl (by unfold a STORE_FIXED; decide)⟩,
    ⟨himg, ?_⟩⟩
  refine
    { loaded := hloaded
      placed := by rw [show e.textBytes = 92 from by dsimp only [e]; rw [words0_size]]; dsimp only [e]; decide
      running := rfl
      pc := rfl
      memory := fun _ => rfl
      argCount := by decide
      argRegs := fun i hi => by
        have hi3 : i < 3 := by simpa [argsList, UpdateUnrealizedCheckpoints.argsList] using hi
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
          simp [e, s, regs0, argReg, argsList, UpdateUnrealizedCheckpoints.argsList, a,
            Arm64.State.readReg64, Arm64.RegFile.write, Arm64.RegFile.read] <;> decide
      argFit := fun x hx => by
        simp only [argsList, UpdateUnrealizedCheckpoints.argsList, a,
          List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> decide
      spAligned := by dsimp only [e, s]; decide
      stackBytes := rfl
      stackRoom := by dsimp only [spec, UpdateUnrealizedCheckpoints.spec, e, s]; decide
      stackApart := fun p hp => by
        have hnil : ¬Lantern.Proofs.ARM64.Contract.stack e p := by
          intro hs; unfold Lantern.Proofs.ARM64.Contract.stack at hs
          change 0x10000 - 0 ≤ p.toNat ∧ p.toNat < 0x10000 at hs; omega
        exact absurd hp hnil
      dataApart := fun p hp hw => by
        change Within (a.store + 104) 80 p at hp
        change Within 0x1000 92 p at hw
        dsimp only [a] at hp; unfold Within at hp hw; omega
      stackPerm := fun p hp => by
        have hnil : ¬Lantern.Proofs.ARM64.Contract.stack e p := by
          intro hs; unfold Lantern.Proofs.ARM64.Contract.stack at hs
          change 0x10000 - 0 ≤ p.toNat ∧ p.toNat < 0x10000 at hs; omega
        exact absurd hp hnil
      readPerm := fun p hr => by
        dsimp only [spec, UpdateUnrealizedCheckpoints.spec, UpdateUnrealizedCheckpoints.readable,
          STORE_UNREALIZED_JUSTIFIED_CHECKPOINT, CHECKPOINT_BYTES, Within, a] at hr
        have h1 : ¬(base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + prog.code.length) := by
          rw [h92]; change ¬(4096 ≤ p.toNat ∧ p.toNat < 4096 + 92); omega
        have hsf : STORE_FIXED = 2224 := rfl
        have hcell : (mem.cells p = some (some Perm.rw, 0#8)) ∨ (mem.cells p = some (some Perm.ro, 0#8)) := by
          rcases hr with hr | hr | hr
          · left
            have h2 : 0x100000 ≤ p.toNat ∧ p.toNat < 0x100000 + STORE_FIXED := by rw [hsf]; omega
            dsimp only [mem]; simp only [h1, h2, and_self, ↓reduceDIte, ↓reduceIte]
          · right
            have h2 : ¬(0x100000 ≤ p.toNat ∧ p.toNat < 0x100000 + STORE_FIXED) := by rw [hsf]; omega
            dsimp only [mem]; simp only [h1, h2, hr, and_self, ↓reduceDIte, ↓reduceIte]
          · right
            have h2 : ¬(0x100000 ≤ p.toNat ∧ p.toNat < 0x100000 + STORE_FIXED) := by rw [hsf]; omega
            have h3 : ¬(0x200000 ≤ p.toNat ∧ p.toNat < 0x200000 + 40) := by omega
            dsimp only [mem]; simp only [h1, h2, h3, hr, and_self, ↓reduceDIte, ↓reduceIte]
        rcases hcell with hc | hc <;>
          (dsimp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
            Arm64.Memory.perm, Arm64.Memory.isLazyFree, e, s]; rw [hc]; decide)
      writePerm := fun p hw => by
        dsimp only [spec, UpdateUnrealizedCheckpoints.spec, UpdateUnrealizedCheckpoints.writable,
          STORE_UNREALIZED_JUSTIFIED_CHECKPOINT, CHECKPOINT_BYTES, Within, a] at hw
        have h1 : ¬(base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + prog.code.length) := by
          rw [h92]; change ¬(4096 ≤ p.toNat ∧ p.toNat < 4096 + 92); omega
        have hsf : STORE_FIXED = 2224 := rfl
        have hcell : mem.cells p = some (some Perm.rw, 0#8) := by
          have h2 : 0x100000 ≤ p.toNat ∧ p.toNat < 0x100000 + STORE_FIXED := by rw [hsf]; omega
          dsimp only [mem]; simp only [h1, h2, and_self, ↓reduceDIte, ↓reduceIte]
        dsimp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm,
          Arm64.Memory.allNoLazyFree, Arm64.Memory.perm, Arm64.Memory.isLazyFree, e, s]
        rw [hcell]; decide }

end Lantern.ARM64.lantern_update_unrealized_checkpoints
