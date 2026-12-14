import LanternProofs.RISCV64.lantern_metrics_observe.Path

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_metrics_observe

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.MetricsObserve
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

theorem halfWord (r : Relocated) (i : Nat) :
    half r i = (word r i).extractLsb' 0 16 := by
  unfold half word halfAt wordAt
  have regroup (b0 b1 b2 b3 : BitVec 8) :
      (((b3.append b2).append b1).append b0) = ((b3.append b2).append (b1.append b0)) :=
    BitVec.append_assoc (x₁ := b3.append b2) (x₂ := b1) (x₃ := b0)
  rw [regroup]
  exact BitVec.extractLsb'_append_eq_right.symm

private theorem wordWide (x : BitVec 32) (hx : x.extractLsb' 0 2 = 3#2) :
    isRVC (x.extractLsb' 0 16) = false := by
  change (!(((x.extractLsb' 0 16).extractLsb' 0 2) == 3#2)) = false
  have hl : (x.extractLsb' 0 16).extractLsb' 0 2 = x.extractLsb' 0 2 :=
    BitVec.extractLsb'_extractLsb'_of_le (by decide : 0 + 2 ≤ 16)
  rw [hl, hx]
  rfl

variable {r : Relocated} {canRead : Addr → Nat → Bool} {base : Addr} {out : Nat}


theorem at0 (cur : Cursor (r := r) canRead base 0)
    (rt : Retired canRead cur.m cur.s 2 (cLd 3 3))
    (hpc : (cpuStep cur.s (cLd 3 3)).pc = base + addr out)
    (hm : Placed r canRead base (cpuStep cur.s (cLd 3 3)).mem) :
    Nonempty (Transition (off' := out) cur (cLd 3 3)) := by
  apply transition16 cur _ (by decide) (by decide) (by decide) ?_ ?_ rt hpc hm
  · rw [half0]; decide
  · rw [half0]
    exact decode0 cur.m cur.board

theorem at2 (cur : Cursor (r := r) canRead base 2)
    (rt : Retired canRead cur.m cur.s 2 (cLd 4 4))
    (hpc : (cpuStep cur.s (cLd 4 4)).pc = base + addr out)
    (hm : Placed r canRead base (cpuStep cur.s (cLd 4 4)).mem) :
    Nonempty (Transition (off' := out) cur (cLd 4 4)) := by
  apply transition16 cur _ (by decide) (by decide) (by decide) ?_ ?_ rt hpc hm
  · rw [half2]; decide
  · rw [half2]
    exact decode2 cur.m cur.board

theorem at4 (cur : Cursor (r := r) canRead base 4)
    (rt : Retired canRead cur.m cur.s 4 (ld 5 10 0))
    (hpc : (cpuStep cur.s (ld 5 10 0)).pc = base + addr out)
    (hm : Placed r canRead base (cpuStep cur.s (ld 5 10 0)).mem) :
    Nonempty (Transition (off' := out) cur (ld 5 10 0)) := by
  apply transition32 cur _ (by decide) (by decide) ?_ ?_ rt hpc hm
  · rw [halfWord, word4]; exact wordWide _ (by decide)
  · rw [word4]
    exact decode4 cur.m cur.board

theorem at8 (cur : Cursor (r := r) canRead base 8)
    (rt : Retired canRead cur.m cur.s 2 (cAddi 5 1))
    (hpc : (cpuStep cur.s (cAddi 5 1)).pc = base + addr out)
    (hm : Placed r canRead base (cpuStep cur.s (cAddi 5 1)).mem) :
    Nonempty (Transition (off' := out) cur (cAddi 5 1)) := by
  apply transition16 cur _ (by decide) (by decide) (by decide) ?_ ?_ rt hpc hm
  · rw [half8]; decide
  · rw [half8]
    exact decode8 cur.m cur.board

theorem at10 (cur : Cursor (r := r) canRead base 10)
    (rt : Retired canRead cur.m cur.s 4 (sd 5 10 0))
    (hpc : (cpuStep cur.s (sd 5 10 0)).pc = base + addr out)
    (hm : Placed r canRead base (cpuStep cur.s (sd 5 10 0)).mem) :
    Nonempty (Transition (off' := out) cur (sd 5 10 0)) := by
  apply transition32 cur _ (by decide) (by decide) ?_ ?_ rt hpc hm
  · rw [halfWord, word10]; exact wordWide _ (by decide)
  · rw [word10]
    exact decode10 cur.m cur.board

theorem at14 (cur : Cursor (r := r) canRead base 14)
    (rt : Retired canRead cur.m cur.s 4 (ld 5 10 8))
    (hpc : (cpuStep cur.s (ld 5 10 8)).pc = base + addr out)
    (hm : Placed r canRead base (cpuStep cur.s (ld 5 10 8)).mem) :
    Nonempty (Transition (off' := out) cur (ld 5 10 8)) := by
  apply transition32 cur _ (by decide) (by decide) ?_ ?_ rt hpc hm
  · rw [halfWord, word14]; exact wordWide _ (by decide)
  · rw [word14]
    exact decode14 cur.m cur.board

theorem at18 (cur : Cursor (r := r) canRead base 18)
    (rt : Retired canRead cur.m cur.s 2 (cAdd 5 12))
    (hpc : (cpuStep cur.s (cAdd 5 12)).pc = base + addr out)
    (hm : Placed r canRead base (cpuStep cur.s (cAdd 5 12)).mem) :
    Nonempty (Transition (off' := out) cur (cAdd 5 12)) := by
  apply transition16 cur _ (by decide) (by decide) (by decide) ?_ ?_ rt hpc hm
  · rw [half18]; decide
  · rw [half18]
    exact decode18 cur.m cur.board

theorem at20 (cur : Cursor (r := r) canRead base 20)
    (rt : Retired canRead cur.m cur.s 4 (sd 5 10 8))
    (hpc : (cpuStep cur.s (sd 5 10 8)).pc = base + addr out)
    (hm : Placed r canRead base (cpuStep cur.s (sd 5 10 8)).mem) :
    Nonempty (Transition (off' := out) cur (sd 5 10 8)) := by
  apply transition32 cur _ (by decide) (by decide) ?_ ?_ rt hpc hm
  · rw [halfWord, word20]; exact wordWide _ (by decide)
  · rw [word20]
    exact decode20 cur.m cur.board

theorem at24 (cur : Cursor (r := r) canRead base 24)
    (rt : Retired canRead cur.m cur.s 4 (auipc 5 r.descriptorUpper))
    (hpc : (cpuStep cur.s (auipc 5 r.descriptorUpper)).pc = base + addr out)
    (hm : Placed r canRead base (cpuStep cur.s (auipc 5 r.descriptorUpper)).mem) :
    Nonempty (Transition (off' := out) cur (auipc 5 r.descriptorUpper)) := by
  apply transition32 cur _ (by decide) (by decide) ?_ ?_ rt hpc hm
  · rw [halfWord, word24]; exact wordWide _ (by
      unfold descriptorHi
      exact BitVec.extractLsb'_append_eq_of_add_le (by decide : 0 + 2 ≤ 12))
  · rw [word24]
    exact decode24 r cur.m cur.board

theorem at28 (cur : Cursor (r := r) canRead base 28)
    (rt : Retired canRead cur.m cur.s 4 (addi 5 5 r.descriptorLower))
    (hpc : (cpuStep cur.s (addi 5 5 r.descriptorLower)).pc = base + addr out)
    (hm : Placed r canRead base (cpuStep cur.s (addi 5 5 r.descriptorLower)).mem) :
    Nonempty (Transition (off' := out) cur (addi 5 5 r.descriptorLower)) := by
  apply transition32 cur _ (by decide) (by decide) ?_ ?_ rt hpc hm
  · rw [halfWord, word28]; exact wordWide _ (by
      unfold descriptorLo
      exact BitVec.extractLsb'_append_eq_of_add_le (by decide : 0 + 2 ≤ 20))
  · rw [word28]
    exact decode28 r cur.m cur.board

theorem at32 (cur : Cursor (r := r) canRead base 32)
    (rt : Retired canRead cur.m cur.s 4 (shift 6 11 4))
    (hpc : (cpuStep cur.s (shift 6 11 4)).pc = base + addr out)
    (hm : Placed r canRead base (cpuStep cur.s (shift 6 11 4)).mem) :
    Nonempty (Transition (off' := out) cur (shift 6 11 4)) := by
  apply transition32 cur _ (by decide) (by decide) ?_ ?_ rt hpc hm
  · rw [halfWord, word32]; exact wordWide _ (by decide)
  · rw [word32]
    exact decode32 cur.m cur.board

theorem at36 (cur : Cursor (r := r) canRead base 36)
    (rt : Retired canRead cur.m cur.s 2 (cAdd 5 6))
    (hpc : (cpuStep cur.s (cAdd 5 6)).pc = base + addr out)
    (hm : Placed r canRead base (cpuStep cur.s (cAdd 5 6)).mem) :
    Nonempty (Transition (off' := out) cur (cAdd 5 6)) := by
  apply transition16 cur _ (by decide) (by decide) (by decide) ?_ ?_ rt hpc hm
  · rw [half36]; decide
  · rw [half36]
    exact decode36 cur.m cur.board

theorem at38 (cur : Cursor (r := r) canRead base 38)
    (rt : Retired canRead cur.m cur.s 4 (lwu 6 5 0))
    (hpc : (cpuStep cur.s (lwu 6 5 0)).pc = base + addr out)
    (hm : Placed r canRead base (cpuStep cur.s (lwu 6 5 0)).mem) :
    Nonempty (Transition (off' := out) cur (lwu 6 5 0)) := by
  apply transition32 cur _ (by decide) (by decide) ?_ ?_ rt hpc hm
  · rw [halfWord, word38]; exact wordWide _ (by decide)
  · rw [word38]
    exact decode38 cur.m cur.board

theorem at42 (cur : Cursor (r := r) canRead base 42)
    (rt : Retired canRead cur.m cur.s 4 (lwu 7 5 8))
    (hpc : (cpuStep cur.s (lwu 7 5 8)).pc = base + addr out)
    (hm : Placed r canRead base (cpuStep cur.s (lwu 7 5 8)).mem) :
    Nonempty (Transition (off' := out) cur (lwu 7 5 8)) := by
  apply transition32 cur _ (by decide) (by decide) ?_ ?_ rt hpc hm
  · rw [halfWord, word42]; exact wordWide _ (by decide)
  · rw [word42]
    exact decode42 cur.m cur.board

theorem at46 (cur : Cursor (r := r) canRead base 46)
    (rt : Retired canRead cur.m cur.s 4 (auipc 28 r.limitsUpper))
    (hpc : (cpuStep cur.s (auipc 28 r.limitsUpper)).pc = base + addr out)
    (hm : Placed r canRead base (cpuStep cur.s (auipc 28 r.limitsUpper)).mem) :
    Nonempty (Transition (off' := out) cur (auipc 28 r.limitsUpper)) := by
  apply transition32 cur _ (by decide) (by decide) ?_ ?_ rt hpc hm
  · rw [halfWord, word46]; exact wordWide _ (by
      unfold limitsHi
      exact BitVec.extractLsb'_append_eq_of_add_le (by decide : 0 + 2 ≤ 12))
  · rw [word46]
    exact decode46 r cur.m cur.board

theorem at50 (cur : Cursor (r := r) canRead base 50)
    (rt : Retired canRead cur.m cur.s 4 (addi 28 28 r.limitsLower))
    (hpc : (cpuStep cur.s (addi 28 28 r.limitsLower)).pc = base + addr out)
    (hm : Placed r canRead base (cpuStep cur.s (addi 28 28 r.limitsLower)).mem) :
    Nonempty (Transition (off' := out) cur (addi 28 28 r.limitsLower)) := by
  apply transition32 cur _ (by decide) (by decide) ?_ ?_ rt hpc hm
  · rw [halfWord, word50]; exact wordWide _ (by
      unfold limitsLo
      exact BitVec.extractLsb'_append_eq_of_add_le (by decide : 0 + 2 ≤ 20))
  · rw [word50]
    exact decode50 r cur.m cur.board

theorem at54 (cur : Cursor (r := r) canRead base 54)
    (rt : Retired canRead cur.m cur.s 2 (cShift 7 4))
    (hpc : (cpuStep cur.s (cShift 7 4)).pc = base + addr out)
    (hm : Placed r canRead base (cpuStep cur.s (cShift 7 4)).mem) :
    Nonempty (Transition (off' := out) cur (cShift 7 4)) := by
  apply transition16 cur _ (by decide) (by decide) (by decide) ?_ ?_ rt hpc hm
  · rw [half54]; decide
  · rw [half54]
    exact decode54 cur.m cur.board

theorem at56 (cur : Cursor (r := r) canRead base 56)
    (rt : Retired canRead cur.m cur.s 2 (cAdd 28 7))
    (hpc : (cpuStep cur.s (cAdd 28 7)).pc = base + addr out)
    (hm : Placed r canRead base (cpuStep cur.s (cAdd 28 7)).mem) :
    Nonempty (Transition (off' := out) cur (cAdd 28 7)) := by
  apply transition16 cur _ (by decide) (by decide) (by decide) ?_ ?_ rt hpc hm
  · rw [half56]; decide
  · rw [half56]
    exact decode56 cur.m cur.board

theorem at58 (cur : Cursor (r := r) canRead base 58)
    (rt : Retired canRead cur.m cur.s 2 (cClear 29))
    (hpc : (cpuStep cur.s (cClear 29)).pc = base + addr out)
    (hm : Placed r canRead base (cpuStep cur.s (cClear 29)).mem) :
    Nonempty (Transition (off' := out) cur (cClear 29)) := by
  apply transition16 cur _ (by decide) (by decide) (by decide) ?_ ?_ rt hpc hm
  · rw [half58]; decide
  · rw [half58]
    exact decode58 cur.m cur.board

theorem at60 (cur : Cursor (r := r) canRead base 60)
    (rt : Retired canRead cur.m cur.s 4 (bgeu 29 6 18))
    (hpc : (cpuStep cur.s (bgeu 29 6 18)).pc = base + addr out)
    (hm : Placed r canRead base (cpuStep cur.s (bgeu 29 6 18)).mem) :
    Nonempty (Transition (off' := out) cur (bgeu 29 6 18)) := by
  apply transition32 cur _ (by decide) (by decide) ?_ ?_ rt hpc hm
  · rw [halfWord, word60]; exact wordWide _ (by decide)
  · rw [word60]
    exact decode60 cur.m cur.board

theorem at64 (cur : Cursor (r := r) canRead base 64)
    (rt : Retired canRead cur.m cur.s 4 (ld 30 28 0))
    (hpc : (cpuStep cur.s (ld 30 28 0)).pc = base + addr out)
    (hm : Placed r canRead base (cpuStep cur.s (ld 30 28 0)).mem) :
    Nonempty (Transition (off' := out) cur (ld 30 28 0)) := by
  apply transition32 cur _ (by decide) (by decide) ?_ ?_ rt hpc hm
  · rw [halfWord, word64]; exact wordWide _ (by decide)
  · rw [word64]
    exact decode64 cur.m cur.board

theorem at68 (cur : Cursor (r := r) canRead base 68)
    (rt : Retired canRead cur.m cur.s 4 (bgeu 30 12 10))
    (hpc : (cpuStep cur.s (bgeu 30 12 10)).pc = base + addr out)
    (hm : Placed r canRead base (cpuStep cur.s (bgeu 30 12 10)).mem) :
    Nonempty (Transition (off' := out) cur (bgeu 30 12 10)) := by
  apply transition32 cur _ (by decide) (by decide) ?_ ?_ rt hpc hm
  · rw [halfWord, word68]; exact wordWide _ (by decide)
  · rw [word68]
    exact decode68 cur.m cur.board

theorem at72 (cur : Cursor (r := r) canRead base 72)
    (rt : Retired canRead cur.m cur.s 2 (cAddi 28 16))
    (hpc : (cpuStep cur.s (cAddi 28 16)).pc = base + addr out)
    (hm : Placed r canRead base (cpuStep cur.s (cAddi 28 16)).mem) :
    Nonempty (Transition (off' := out) cur (cAddi 28 16)) := by
  apply transition16 cur _ (by decide) (by decide) (by decide) ?_ ?_ rt hpc hm
  · rw [half72]; decide
  · rw [half72]
    exact decode72 cur.m cur.board

theorem at74 (cur : Cursor (r := r) canRead base 74)
    (rt : Retired canRead cur.m cur.s 2 (cAddi 29 1))
    (hpc : (cpuStep cur.s (cAddi 29 1)).pc = base + addr out)
    (hm : Placed r canRead base (cpuStep cur.s (cAddi 29 1)).mem) :
    Nonempty (Transition (off' := out) cur (cAddi 29 1)) := by
  apply transition16 cur _ (by decide) (by decide) (by decide) ?_ ?_ rt hpc hm
  · rw [half74]; decide
  · rw [half74]
    exact decode74 cur.m cur.board

theorem at76 (cur : Cursor (r := r) canRead base 76)
    (rt : Retired canRead cur.m cur.s 2 (cJump (-8)))
    (hpc : (cpuStep cur.s (cJump (-8))).pc = base + addr out)
    (hm : Placed r canRead base (cpuStep cur.s (cJump (-8))).mem) :
    Nonempty (Transition (off' := out) cur (cJump (-8))) := by
  apply transition16 cur _ (by decide) (by decide) (by decide) ?_ ?_ rt hpc hm
  · rw [half76]; decide
  · rw [half76]
    exact decode76 cur.m cur.board

theorem at78 (cur : Cursor (r := r) canRead base 78)
    (rt : Retired canRead cur.m cur.s 2 (cShift 29 3))
    (hpc : (cpuStep cur.s (cShift 29 3)).pc = base + addr out)
    (hm : Placed r canRead base (cpuStep cur.s (cShift 29 3)).mem) :
    Nonempty (Transition (off' := out) cur (cShift 29 3)) := by
  apply transition16 cur _ (by decide) (by decide) (by decide) ?_ ?_ rt hpc hm
  · rw [half78]; decide
  · rw [half78]
    exact decode78 cur.m cur.board

theorem at80 (cur : Cursor (r := r) canRead base 80)
    (rt : Retired canRead cur.m cur.s 2 (cAdd 29 10))
    (hpc : (cpuStep cur.s (cAdd 29 10)).pc = base + addr out)
    (hm : Placed r canRead base (cpuStep cur.s (cAdd 29 10)).mem) :
    Nonempty (Transition (off' := out) cur (cAdd 29 10)) := by
  apply transition16 cur _ (by decide) (by decide) (by decide) ?_ ?_ rt hpc hm
  · rw [half80]; decide
  · rw [half80]
    exact decode80 cur.m cur.board

theorem at82 (cur : Cursor (r := r) canRead base 82)
    (rt : Retired canRead cur.m cur.s 4 (ld 30 29 16))
    (hpc : (cpuStep cur.s (ld 30 29 16)).pc = base + addr out)
    (hm : Placed r canRead base (cpuStep cur.s (ld 30 29 16)).mem) :
    Nonempty (Transition (off' := out) cur (ld 30 29 16)) := by
  apply transition32 cur _ (by decide) (by decide) ?_ ?_ rt hpc hm
  · rw [halfWord, word82]; exact wordWide _ (by decide)
  · rw [word82]
    exact decode82 cur.m cur.board

theorem at86 (cur : Cursor (r := r) canRead base 86)
    (rt : Retired canRead cur.m cur.s 2 (cAddi 30 1))
    (hpc : (cpuStep cur.s (cAddi 30 1)).pc = base + addr out)
    (hm : Placed r canRead base (cpuStep cur.s (cAddi 30 1)).mem) :
    Nonempty (Transition (off' := out) cur (cAddi 30 1)) := by
  apply transition16 cur _ (by decide) (by decide) (by decide) ?_ ?_ rt hpc hm
  · rw [half86]; decide
  · rw [half86]
    exact decode86 cur.m cur.board

theorem at88 (cur : Cursor (r := r) canRead base 88)
    (rt : Retired canRead cur.m cur.s 4 (sd 30 29 16))
    (hpc : (cpuStep cur.s (sd 30 29 16)).pc = base + addr out)
    (hm : Placed r canRead base (cpuStep cur.s (sd 30 29 16)).mem) :
    Nonempty (Transition (off' := out) cur (sd 30 29 16)) := by
  apply transition32 cur _ (by decide) (by decide) ?_ ?_ rt hpc hm
  · rw [halfWord, word88]; exact wordWide _ (by decide)
  · rw [word88]
    exact decode88 cur.m cur.board

theorem at92 (cur : Cursor (r := r) canRead base 92)
    (rt : Retired canRead cur.m cur.s 2 (cClear 10))
    (hpc : (cpuStep cur.s (cClear 10)).pc = base + addr out)
    (hm : Placed r canRead base (cpuStep cur.s (cClear 10)).mem) :
    Nonempty (Transition (off' := out) cur (cClear 10)) := by
  apply transition16 cur _ (by decide) (by decide) (by decide) ?_ ?_ rt hpc hm
  · rw [half92]; decide
  · rw [half92]
    exact decode92 cur.m cur.board

theorem atReturn (cur : Cursor (r := r) canRead base 94) (even : (cur.s.reg 1).toNat % 2 = 0) :
    ∃ m', SailWalk canRead cur.m cur.s m' (cpuStep cur.s retInst)
      [⟨cur.s.pc, cur.s.reg 2, [], none⟩] ∧ SystemRegistersAgree cur.m m' := by
  obtain ⟨m', rr, _, hr, hs⟩ := retireReturn cur.m cur.s cur.agree cur.board even
  have hw : isRVC (half r 94) = true := by rw [half94]; decide
  have hd : (ext_decode_compressed (half r 94)).run cur.m = .ok retInst cur.m := by
    rw [half94]
    exact decode94 cur.m cur.board
  have actual := step16 cur.agree cur.board cur.placed 94 (by decide) (by decide) cur.pc
    (Or.inr (by decide)) retInst hw hd rr
  exact ⟨m', .last rfl actual rfl hr, hs⟩

end Lantern.Proofs.RISCV64.lantern_metrics_observe
