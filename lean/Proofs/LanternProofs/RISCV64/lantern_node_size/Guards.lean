import LanternProofs.RISCV64.lantern_node_size.Write

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_node_size

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodeSize Lantern.Proofs.NodeSize Lantern.Proofs.DbSize
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 12000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

private theorem productBound (x stride : Nat) (hx : x < 2 ^ 64) (hs : stride < 2 ^ 64) :
    x * stride < 2 ^ 128 := by
  have h := Nat.mul_le_mul_left x (show stride ≤ 2 ^ 64 from Nat.le_of_lt hs)
  have h2 := Nat.mul_lt_mul_of_pos_right hx (show 0 < 2 ^ 64 from by decide)
  exact Nat.lt_of_le_of_lt h h2

theorem mulhuValue (x : Nat) {stride : Nat} (hs : stride < 2^64)
    (hx : x < 2 ^ 64) :
    mult_to_bits_half (l := 64) .Unsigned .Unsigned (addr x) (addr stride) .High =
      addr (x * stride / 2 ^ 64) := by
  have hprod := productBound x stride hx hs
  apply BitVec.eq_of_toNat_eq
  unfold mult_to_bits_half
  simp only [Sail.BitVec.toNatInt, addr_exact hx, addr_exact hs,
    to_bits_truncate, Sail.get_slice_int, Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.extractLsb',
    BitVec.toNat_ofNat, Nat.shiftRight_zero, BitVec.toNat_ofInt]
  have hmul : Int.ofNat x * Int.ofNat stride = Int.ofNat (x * stride) := rfl
  have hmod : Int.ofNat (x * stride) % ((2 ^ 129 : Nat) : Int) = Int.ofNat (x * stride) :=
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr (Nat.lt_trans hprod (by decide)))
  have h129 : (0 + (2 * ((64 : Nat) : Int)).toNat + 1 : Nat) = 129 := by decide
  have h128 : (2 * ((64 : Nat) : Int)).toNat = 128 := by decide
  have h64 : (2 * ((64 : Nat) : Int) - 1).toNat - 64 + 1 = 64 := by decide
  rw [hmul, h129, h128, h64, hmod, show (Int.ofNat (x * stride)).toNat = x * stride from rfl,
    Nat.mod_eq_of_lt hprod, Nat.shiftRight_eq_div_pow, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  exact Nat.mod_mod _ _

private theorem signedMod (v : BitVec 64) :
    v.toInt % (2 ^ 64 : Int) = v.toNat := by
  rw [BitVec.toInt_eq_toNat_cond]
  have h := v.isLt
  split <;> rename_i hi
  · exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr h)
  · have he : (v.toNat : Int) - 2 ^ 64 = (v.toNat : Int) + (-1) * 2 ^ 64 := by omega
    change ((v.toNat : Int) - (2 ^ 64 : Int)) % (2 ^ 64 : Int) = _
    rw [he, Int.add_mul_emod_self_right]
    exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr h)

theorem mulValue (x : Nat) {stride : Nat} (hs : stride < 2^64)
    (hx : x < 2 ^ 64) :
    mult_to_bits_half (l := 64) .Signed .Signed (addr x) (addr stride) .Low = addr (x * stride) := by
  let a := addr x
  let b := addr stride
  let t := a.toInt * b.toInt
  have hn : 0 ≤ t % (2 ^ 129 : Int) := Int.emod_nonneg _ (by decide)
  have iz : t % (2 ^ 64 : Int) = ((x * stride) % 2 ^ 64 : Nat) := by
    change (a.toInt * b.toInt) % (2 ^ 64 : Int) = _
    rw [Int.mul_emod, signedMod, signedMod,
      show a.toNat = x from addr_exact hx, show b.toNat = stride from addr_exact hs,
      ← Int.natCast_mul, Int.natCast_emod]
    rfl
  have d128 : (2 ^ 64 : Int) ∣ 2 ^ 128 := ⟨2 ^ 64, by decide⟩
  have d129 : (2 ^ 64 : Int) ∣ 2 ^ 129 := ⟨2 ^ 65, by decide⟩
  have im : t % (2 ^ 129 : Int) % (2 ^ 128 : Int) % (2 ^ 64 : Int) =
      ((x * stride) % 2 ^ 64 : Nat) := by
    rw [Int.emod_emod_of_dvd _ d128, Int.emod_emod_of_dvd _ d129, iz]
  have nm : (t % (2 ^ 129 : Int)).toNat % 2 ^ 128 % 2 ^ 64 = (x * stride) % 2 ^ 64 := by
    have hi := congrArg Int.toNat im
    simpa only [Int.toNat_emod hn (by decide : 0 ≤ (2 ^ 128 : Int)),
      Int.toNat_emod (Int.emod_nonneg _ (by decide : (2 ^ 128 : Int) ≠ 0)) (by decide : 0 ≤ (2 ^ 64 : Int)),
      Int.toNat_natCast, show (2 ^ 128 : Int).toNat = 2 ^ 128 by decide,
      show (2 ^ 64 : Int).toNat = 2 ^ 64 by decide] using hi
  apply BitVec.eq_of_toNat_eq
  change (mult_to_bits_half (l := 64) .Signed .Signed a b .Low).toNat = _
  unfold mult_to_bits_half
  simp only [to_bits_truncate, Sail.get_slice_int, Sail.BitVec.extractLsb, BitVec.extractLsb,
    BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_zero, BitVec.toNat_ofInt, BitVec.toNat_setWidth]
  have h129 : (0 + (2 * ((64 : Nat) : Int)).toNat + 1 : Nat) = 129 := by decide
  have h128 : (2 * ((64 : Nat) : Int)).toNat = 128 := by decide
  have h64 : (((64 : Nat) : Int) - 1).toNat - 0 + 1 = 64 := by decide
  rw [h129, h128, h64]
  change (t % (2 ^ 129 : Int)).toNat % 2 ^ 128 % 2 ^ 64 % 2 ^ 64 = _
  rw [Nat.mod_mod, nm]

theorem highWordZero (x : Nat) {stride : Nat} (hs : stride < 2^64)
    (hx : x < 2 ^ 64) : addr (x * stride / 2 ^ 64) = 0#64 ↔ x * stride < 2 ^ 64 := by
  have hb := productBound x stride hx hs
  rw [BitVec.toNat_eq, addr_exact (by omega : x * stride / 2 ^ 64 < 2 ^ 64)]
  change x * stride / 2 ^ 64 = 0 ↔ _
  omega

def comparison (s : CPU) (x y : Reg) (op : bop) : Bool :=
  match op with
  | .BEQ => decide (s.reg x = s.reg y)
  | .BNE => decide (s.reg x ≠ s.reg y)
  | .BLTU => decide ((s.reg x).toNat < (s.reg y).toNat)
  | _ => false

theorem placeBranch {e : Env} {a : Args} {off dest : Nat} {path : List Event}
    (p : Point e off path) (x y : Reg) (delta : BitVec 13) (op : bop)
    (hoff : off + 4 ≤ 542) (he : off % 2 = 0) (hw : isRVC (half off) = false)
    (hd : Dec32 p.cursor.m off (br x y delta op))
    (ha : (atOffset e a off).accesses = [])
    (step : cpuStep p.cursor.s (br x y delta op) = { p.cursor.s with pc := e.base + addr dest })
    (hr : Retired e.canRead p.cursor.m p.cursor.s 4 (br x y delta op)) :
    ∃ q : Point e dest (path ++ [atOffset e a off]), ∀ r : Reg, q.cursor.s.reg r = p.cursor.s.reg r := by
  obtain ⟨t⟩ := transition32 p.cursor _ (o' := dest) he hoff hw hd hr
    (by rw [step]) (by rw [step]; exact p.cursor.placed)
  refine ⟨p.advance t rfl ha.symm ?_ ?_, fun r => ?_⟩
  · rw [step]
    exact p.walked.regs
  · rw [step]
  · change t.next.s.reg r = _
    rw [t.cpu, step]
    rfl

theorem placeCheck {e : Env} {a : Args} {off : Nat} {path : List Event} (p : Point e off path)
    (x y : Reg) (d : Nat) (op : bop) (failed : Bool)
    (hoff : off + 4 ≤ 542) (he : off % 2 = 0) (hw : isRVC (half off) = false)
    (hd : Dec32 p.cursor.m off (br x y (BitVec.ofNat 13 d) op))
    (ha : (atOffset e a off).accesses = []) (dest : off + d = 538)
    (himm : (BitVec.ofNat 13 d).signExtend 64 = addr d)
    (hr : Retired e.canRead p.cursor.m p.cursor.s 4 (br x y (BitVec.ofNat 13 d) op))
    (flag : comparison p.cursor.s x y op = failed) :
    ∃ q : Point e (if failed then 538 else off + 4) (path ++ [atOffset e a off]),
      ∀ r : Reg, q.cursor.s.reg r = p.cursor.s.reg r := by
  cases failed
  · change comparison p.cursor.s x y op = false at flag
    have step := branchPass p.cursor.s x y (BitVec.ofNat 13 d) op flag
    apply placeBranch p x y _ op hoff he hw hd ha _ hr
    rw [step]
    change { p.cursor.s with pc := (cpuAdvance p.cursor.s 4).pc } = _
    rw [advanceAt p.cursor.pc 4]
    rfl
  · change comparison p.cursor.s x y op = true at flag
    have step := branchTaken p.cursor.s x y (BitVec.ofNat 13 d) op flag
    apply placeBranch p x y _ op hoff he hw hd ha _ hr
    rw [step, himm, pcOffset, dest]
    rfl

theorem lowCarry {s : CPU} {left total : Reg} {x y : Nat}
    (hx : x < 2 ^ 64) (hy : y < 2 ^ 64)
    (hl : s.reg left = addr x) (ht : s.reg total = addr (x + y)) :
    comparison s total left .BLTU = decide (2 ^ 64 ≤ x + y) := by
  unfold comparison
  rw [hl, ht]
  exact decide_eq_decide.mpr (addCarry hx hy)

theorem nonzeroFlag {s : CPU} {r : Reg} (good : Prop) [Decidable good]
    (h : s.reg r = 0#64 ↔ good) :
    comparison s r 0 .BNE = decide (¬good) := by
  unfold comparison
  have hz : s.reg 0 = 0#64 := rfl
  rw [hz]
  exact decide_eq_decide.mpr (not_congr h)

theorem carryBranch {e : Env} {a : Args} {off : Nat} {path : List Event}
    (p : Point e off path) (total left : Reg) (d : Nat) (failed : Bool)
    (hoff : off + 4 ≤ 542) (he : off % 2 = 0) (hw : isRVC (half off) = false)
    (hd : Dec32 p.cursor.m off (br total left (BitVec.ofNat 13 d) .BLTU))
    (ha : (atOffset e a off).accesses = []) (dest : off + d = 538)
    (himm : (BitVec.ofNat 13 d).signExtend 64 = addr d)
    (flag : comparison p.cursor.s total left .BLTU = failed) :
    ∃ q : Point e (if failed then 538 else off + 4) (path ++ [atOffset e a off]),
      ∀ r : Reg, q.cursor.s.reg r = p.cursor.s.reg r := by
  apply placeCheck p total left d .BLTU failed hoff he hw hd ha dest himm _ flag
  apply retireBltu _ _ p.cursor.agree p.cursor.board
  rw [himm, pcOffset, dest]
  apply access0_of_mod2
  have h := p.cursor.placed.aligned
  rw [pcNat p.cursor.placed (by decide : 538 < 544)]
  omega

theorem highBranch {e : Env} {a : Args} {off : Nat} {path : List Event} (p : Point e off path)
    (r : Reg) (d : Nat) (failed : Bool)
    (hoff : off + 4 ≤ 542) (he : off % 2 = 0) (hw : isRVC (half off) = false)
    (hd : Dec32 p.cursor.m off (br r 0 (BitVec.ofNat 13 d) .BNE))
    (ha : (atOffset e a off).accesses = []) (dest : off + d = 538)
    (himm : (BitVec.ofNat 13 d).signExtend 64 = addr d)
    (flag : comparison p.cursor.s r 0 .BNE = failed) :
    ∃ q : Point e (if failed then 538 else off + 4) (path ++ [atOffset e a off]),
      ∀ g : Reg, q.cursor.s.reg g = p.cursor.s.reg g := by
  apply placeCheck p r 0 d .BNE failed hoff he hw hd ha dest himm _ flag
  apply retireBne _ _ p.cursor.agree p.cursor.board
  · rw [himm]
    have dh : d < 2 ^ 64 := by omega
    rw [addr_exact dh]
    omega
  · exact pcEven p.cursor (by omega) he

theorem zeroBranch {e : Env} {a : Args} {off : Nat} {path : List Event} (p : Point e off path)
    (r : Reg) (d : Nat) (failed : Bool)
    (hoff : off + 4 ≤ 542) (he : off % 2 = 0) (hw : isRVC (half off) = false)
    (hd : Dec32 p.cursor.m off (br r 0 (BitVec.ofNat 13 d) .BEQ))
    (ha : (atOffset e a off).accesses = []) (dest : off + d = 538)
    (himm : (BitVec.ofNat 13 d).signExtend 64 = addr d)
    (flag : comparison p.cursor.s r 0 .BEQ = failed) :
    ∃ q : Point e (if failed then 538 else off + 4) (path ++ [atOffset e a off]),
      ∀ g : Reg, q.cursor.s.reg g = p.cursor.s.reg g := by
  apply placeCheck p r 0 d .BEQ failed hoff he hw hd ha dest himm _ flag
  apply retireBeq _ _ p.cursor.agree p.cursor.board
  · rw [himm]
    have dh : d < 2 ^ 64 := by omega
    rw [addr_exact dh]
    omega
  · exact pcEven p.cursor (by omega) he

end Lantern.Proofs.RISCV64.lantern_node_size
