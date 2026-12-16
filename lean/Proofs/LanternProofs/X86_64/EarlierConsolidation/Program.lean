import LanternReference.EarlierConsolidation
import LanternModels.X86_64.lantern_get_consolidation_churn_limitImage
import LanternProofs.X86_64.BalanceChurn.Witness

namespace Lantern.Proofs.X86_64.EarlierConsolidation

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.EarlierConsolidation
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem


def stepBound (m : Lantern.Reference.Memory) (a : Args) :=
  18 + Lantern.Proofs.X86_64.BalanceChurn.stepBound m a

abbrev balanceBytes := Lantern.Models.X86_64.lantern_get_consolidation_churn_limit.bytes0

abbrev i0  : Instr := ⟨.bin .sub .q (.reg .rsp false) (.imm 40#64), 4⟩
abbrev i4  : Instr := ⟨.mov .q (.mem { base := some .rsp }) (.reg .rsi false), 4⟩
abbrev i8  : Instr := ⟨.mov .q (.mem { base := some .rsp, disp := 8#64 }) (.reg .rcx false), 5⟩


abbrev i13 : Instr := ⟨.lea .q .rcx { base := some .rsp, disp := 16#64 }, 5⟩
abbrev i18 (disp : Val) : Instr := ⟨.call (.rel disp), 5⟩
abbrev i23 := Lantern.Proofs.X86_64.BalanceChurn.i26
abbrev i26 : Instr := ⟨.jcc .ne 36#64, 2⟩
abbrev i28 := Lantern.Proofs.X86_64.BalanceChurn.i31
abbrev i32 := Lantern.Proofs.X86_64.BalanceChurn.i35
abbrev i37 : Instr :=
  ⟨.mov .q (.reg .rcx false) (.mem { base := some .rsi, disp := BitVec.ofNat 64 (capOffset .balance) }), 7⟩
abbrev i44 := Lantern.Proofs.X86_64.BalanceChurn.i56
abbrev i47 : Instr := ⟨.cmov .b .q .rcx (.reg .rax false), 4⟩
abbrev i51 : Instr := ⟨.bin .sub .q (.reg .rax false) (.reg .rcx false), 3⟩
abbrev i54 := Lantern.Proofs.X86_64.BalanceChurn.i79
abbrev i59 := Lantern.Proofs.X86_64.BalanceChurn.i84
abbrev i62 := Lantern.Proofs.X86_64.BalanceChurn.i87
abbrev i64 := Lantern.Proofs.X86_64.BalanceChurn.i89
abbrev i68 := Lantern.Proofs.X86_64.BalanceChurn.i93

def instrAt (disp : Val) : Nat → Option Instr
  | 0 => some i0
  | 4 => some i4
  | 8 => some i8
  | 13 => some i13
  | 18 => some (i18 disp)
  | 23 => some i23
  | 26 => some i26
  | 28 => some i28
  | 32 => some i32
  | 37 => some (i37)
  | 44 => some i44
  | 47 => some i47
  | 51 => some i51
  | 54 => some i54
  | 59 => some i59
  | 62 => some i62
  | 64 => some i64
  | 68 => some i68
  | _ => none

def linkedBytes (disp : Val) : ByteArray :=
  let base := balanceBytes
  let b0 := UInt8.ofNat disp.toNat
  let b1 := UInt8.ofNat (disp.toNat >>> 8)
  let b2 := UInt8.ofNat (disp.toNat >>> 16)
  let b3 := UInt8.ofNat (disp.toNat >>> 24)
  base.extract 0 19 ++ ByteArray.mk #[b0, b1, b2, b3] ++ base.extract 23 69

theorem linkedBytes_size (disp : Val) : (linkedBytes disp).size = 69 := by
  have first : (balanceBytes.extract 0 19).size = 19 := by decide +kernel
  have last : (balanceBytes.extract 23 69).size = 46 := by decide +kernel
  simp only [linkedBytes,ByteArray.size_append,first,last]
  rfl


structure Site where
  callee : Val
  chain : Lantern.Proofs.X86_64.BalanceChurn.Site

def disp (e : Contract.Env) (l : Site) := l.callee - (e.base + 23#64)

def child (e : Contract.Env) (l : Site) (s : Cpu) : Contract.Env :=
  let c := { e with base := l.callee, textSize := 94, entryOffset := 0, cpu := s, bound := 168, valid := True }
  { c with
    fetch := Lantern.Proofs.X86_64.BalanceChurn.fetch .balance c l.chain
    loaded := fun mem => bytesLoaded (Lantern.Proofs.X86_64.BalanceChurn.linkedBytes (Lantern.Proofs.X86_64.BalanceChurn.disp c l.chain) .balance) c.base mem ∧
      (Lantern.Proofs.X86_64.BalanceChurn.child c l.chain s).loaded mem }

def fetch (e : Contract.Env) (l : Site) (s : Cpu) : Option Instr :=
  match fetchAt (linkedBytes (disp e l)) (instrAt (disp e l)) e.base s with
  | some i => some i
  | none => (child e l e.cpu).fetch s

def images (l : Site) (p : Val) :=
  (p - l.callee).toNat < 94 ∨ Lantern.Proofs.X86_64.BalanceChurn.images l.chain p

structure Layout (e : Contract.Env) (a : Args) (l : Site) : Prop where
  text : e.textSize = 69
  entry : e.entryOffset = 0
  bound : e.bound = 216
  valid : e.valid = True
  nested : Lantern.Proofs.X86_64.BalanceChurn.Layout .balance (child e l e.cpu) a l.chain
  reach : disp e l = ((disp e l).setWidth 32).signExtend 64
  name : e.calleeName l.callee = (Lantern.Reference.BalanceChurn.spec .balance).name
  canon : canonical l.callee = true
  perm : ∀ q, (q - l.callee).toNat < 94 →
    e.authority.readable q ∧ e.authority.executable q ∧ ¬e.authority.writable q
  disjoint : ∀ p, code e p → ¬images l p
  code : e.fetch = fetch e l
  loaded : e.loaded = (fun mem => bytesLoaded (linkedBytes (disp e l)) e.base mem ∧
    (child e l e.cpu).loaded mem)
  separate : ∀ p, argumentByte a p → ¬stack e p
  state : ∀ p, Within a.state a.stateBytes p → e.authority.readable p
  scratch : ∀ p, Within a.scratch a.scratchBytes p →
    e.authority.readable p ∧ e.authority.writable p

abbrev Valid (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args) :=
  Admissible (argsList a) (readable m a) (Within a.out 8) e m

theorem instrAt_lt {disp : Val} {n : Nat} {i : Instr} (h : instrAt disp n = some i) :
    n < (linkedBytes disp).size := by
  by_cases hlt : n < 69
  · rw [linkedBytes_size]; exact hlt
  · exfalso
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.not_lt.mp hlt)
    simp [instrAt] at h

theorem step_lea_rcx_rsp16 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i13 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 5#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rcx = s.regs.get .rsp + 16#64 ∧
    (∀ g, g ≠ .rcx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i13 s =
      (s.setReg .q .rcx (s.regs.get .rsp + 16#64)).setRip (s.rip + 5#64) := by
    simp [X86.step, hstop, Ea.offset, Cpu.setReg]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

theorem calleeImage {e : Contract.Env} {l : Site} {s t : Cpu} {i : Instr}
    (hit : (child e l s).fetch t = some i) : images l t.rip := by
  change Lantern.Proofs.X86_64.BalanceChurn.fetch .balance (child e l s) l.chain t = _ at hit
  unfold Lantern.Proofs.X86_64.BalanceChurn.fetch at hit
  split at hit
  next j hj =>
    left
    unfold fetchAt at hj
    dsimp only at hj
    split at hj
    next ins heq =>
      have lt := Lantern.Proofs.X86_64.BalanceChurn.instrAt_lt heq
      rw [Lantern.Proofs.X86_64.BalanceChurn.linkedBytes_size] at lt
      exact lt
    next => contradiction
  next =>
    right
    change lantern_get_total_active_balance.combinedFetch _ _ _ _ _ _ _ = _ at hit
    unfold lantern_get_total_active_balance.combinedFetch at hit
    split at hit
    next j hj =>
      left
      unfold fetchAt at hj
      dsimp only at hj
      split at hj
      next ins heq =>
        have lt := lantern_get_total_active_balance.instrAt_lt heq
        rw [lantern_get_total_active_balance.linkedBytes_size] at lt
        exact lt
      next => contradiction
    next => exact Or.inr (lantern_get_total_active_balance.c1Fetch_off_lt hit)

end Lantern.Proofs.X86_64.EarlierConsolidation
