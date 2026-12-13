import LanternProofs.X86_64.lantern_node_size.Start

namespace Lantern.Proofs.X86_64.lantern_node_size

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NodeSize Lantern.Proofs.NodeSize Lantern.Proofs.DbSize
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers

set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

def productPlan (e : Env) (a : Args) (room : Room) (field : Field)
    (stride start readLen mj sj total : Nat) (tail : RunPlan) : RunPlan :=
  nextPlan (n room field * stride < 2^64)
    ⟨productTrace e field stride start readLen mj, [readField a field]⟩
    (sumPlan e (start + readLen + 5 + 3 + mj) sj total (n room field * stride) tail)

def listPlan (e : Env) (a : Args) (room : Room) (field : Field)
    (off total : Nat) (tail : RunPlan) : RunPlan :=
  nextPlan (n room field + listFixed + 7 < 2^64) ⟨listTrace e field off, [readField a field]⟩
    (nextPlan (total + listBytes (n room field) < 2^64) ⟨listTail e off, []⟩ tail)

theorem listConforms {e : Env} {m : Memory} {a : Args} (ha : admitted e m a) (he : entry m a)
    {field : Field} {off : Nat} {tr acs} (p : Point e off tr acs) (place : ListPhase field off)
    (total : Nat) (ht : total < 2^64) (h8 : p.state.regs.get .r8 = addr total) (tail : RunPlan)
    (run : ∀ (q : Point e (off + 19) ((tr ++ listTrace e field off) ++ listTail e off)
      (acs ++ [readField a field])), total + listBytes (n (decodeRoom m a.room) field) < 2^64 →
      q.state.regs.get .r8 = addr (total + listBytes (n (decodeRoom m a.room) field)) →
      Conforms e a ((tr ++ listTrace e field off) ++ listTail e off) (acs ++ [readField a field]) tail) :
    Conforms e a tr acs (listPlan e a (decodeRoom m a.room) field off total tail) := by
  have replay := checkedList ha he place p total ht h8
  dsimp only at replay
  apply conformsIf ha
  · intro fit
    have remainder := replay.pass fit
    apply conformsIf ha
    · intro sum
      rw [ite_eq_left sum] at remainder
      obtain ⟨q, eq⟩ := remainder
      simpa only [List.append_nil] using run q sum eq
    · intro wide
      rw [ite_eq_right wide] at remainder
      simpa only [List.append_nil] using remainder
  · intro bad
    exact replay.fail bad

def rootPlan (e : Env) (a : Args) (count total : Nat) (tail : RunPlan) : RunPlan :=
  nextPlan (count ≠ 0) ⟨rootsRead e, [readField a .dbRoots]⟩
    (nextPlan count.isPowerOfTwo ⟨rootsPower e, []⟩
      (nextPlan (count * 8 < 2^64) ⟨rootsWidth e, []⟩
        (nextPlan (total + count * 8 < 2^64) ⟨rootsTail e, []⟩ tail)))

theorem rootTailChecked {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {tr acs} (p : Point e 450 tr acs) (total count : Nat) (ht : total < 2^64)
    (hw : count * 8 < 2^64) (hreg : p.state.regs.get .rax = addr count)
    (hs : p.state.regs.get .r8 = addr total) :
    CheckOutcome (total + count * 8 < 2^64)
      (∃ q : Point e 459 (tr ++ rootsTail e) acs, q.state.regs.get .r8 = addr (total + count * 8))
      (Nonempty (Point e failureOffset (tr ++ rootsTail e) acs)) := by
  constructor
  let j := rootShiftAt ha p rfl (by decide)
  have amount : j.state.regs.get .rax = addr (count * 8) := by
    change (p.state.regs.set .rax (p.state.regs.get .rax <<< (3 : Nat))).get .rax = _
    rw [Regs.get_set_same, hreg, rootBytesLow]
  have running : j.state.regs.get .r8 = addr total := by
    change (p.state.regs.set .rax (p.state.regs.get .rax <<< (3 : Nat))).get .r8 = _
    exact (Regs.get_set_ne _ _ _ _ (by decide)).trans hs
  have acc := checkedAccumulate ha (off := 454) (len := 2) j rfl rfl
    (by decide) total (count * 8) ht hw running amount
  have htrace : (tr ++ [(e.base + addr 450, shift .shl .rax 3)]) ++ accumulationTrace e 454 2 =
      tr ++ rootsTail e := List.append_assoc _ _ _
  rw [htrace] at acc
  exact acc

theorem rootConforms {e : Env} {m : Memory} {a : Args} (ha : admitted e m a) (he : entry m a)
    {tr acs} (p : Point e 423 tr acs) (total : Nat) (ht : total < 2^64)
    (htotal : p.state.regs.get .r8 = addr total) (tail : RunPlan)
    (run : ∀ (q : Point e 459 ((((tr ++ rootsRead e) ++ rootsPower e) ++ rootsWidth e) ++ rootsTail e)
      (acs ++ [readField a .dbRoots])), total + n (decodeRoom m a.room) .dbRoots * 8 < 2^64 →
      q.state.regs.get .r8 = addr (total + n (decodeRoom m a.room) .dbRoots * 8) →
      Conforms e a ((((tr ++ rootsRead e) ++ rootsPower e) ++ rootsWidth e) ++ rootsTail e)
        (acs ++ [readField a .dbRoots]) tail) :
    Conforms e a tr acs (rootPlan e a (n (decodeRoom m a.room) .dbRoots) total tail) := by
  let count := n (decodeRoom m a.room) .dbRoots
  have hc : count < 2^64 := (decodeRoom m a.room .dbRoots).toNat_lt
  have read := rootsNonzero ha he p
  dsimp only at read
  apply conformsIf ha
  · intro nonzero
    obtain ⟨q, hq, tq⟩ := read.pass nonzero
    have power := rootsIsPower ha q count hc nonzero hq
    apply conformsIf ha
    · intro isPower
      obtain ⟨v, hv, tv⟩ := power.pass isPower
      have width := rootsProductFits ha v count hc hv
      apply conformsIf ha
      · intro fits
        obtain ⟨j, hj, tj⟩ := width.pass fits
        have acc := rootTailChecked ha j total count ht fits hj (tj.trans (tv.trans (tq.trans htotal)))
        apply conformsIf ha
        · intro fitSum
          obtain ⟨out, h⟩ := acc.pass fitSum
          simpa only [List.append_nil] using run out fitSum h
        · intro badSum
          simpa only [List.append_nil] using acc.fail badSum
      · intro badWidth
        simpa only [List.append_nil] using width.fail badWidth
    · intro badPower
      simpa only [List.append_nil] using power.fail badPower
  · intro badRead
    exact read.fail badRead

def fixedPlan (e : Env) (total : Nat) : RunPlan :=
  nextPlan (total + 64 < 2^64) ⟨databaseHeaderTrace e, []⟩
    (nextPlan (total + 64 + 6272 < 2^64) ⟨nodeHeaderTrace e, []⟩
      ⟨⟨[], []⟩, some (total + 64 + 6272)⟩)

theorem fixedConforms {e : Env} {m : Memory} {a : Args} (ha : admitted e m a) (he : entry m a)
    {tr acs} (p : Point e 478 tr acs) (total : Nat) (ht : total < 2^64)
    (hr : p.state.regs.get .r8 = addr total) :
    Conforms e a tr acs (fixedPlan e total) := by
  have db := fixedDb ha p total ht hr
  apply conformsIf ha
  · intro fit
    rw [ite_eq_left fit] at db
    obtain ⟨v, r⟩ := db
    have node := fixedNode ha v (total + 64) fit r
    apply conformsIf ha
    · intro safe
      rw [ite_eq_left safe] at node
      obtain ⟨q, r⟩ := node
      have done := succeedAt e m a ha he q (addr (total + 64 + 6272)) r
      simpa only [Conforms, bodyStatus, bodyMemory, exitTrace, exitAccess, List.append_nil] using done
    · intro overflow
      rw [ite_eq_right overflow] at node
      simpa only [List.append_nil] using node
  · intro overflow
    rw [ite_eq_right overflow] at db
    simpa only [List.append_nil] using db

end Lantern.Proofs.X86_64.lantern_node_size
