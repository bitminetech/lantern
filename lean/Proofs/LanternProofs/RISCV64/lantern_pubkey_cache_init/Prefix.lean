import LanternProofs.RISCV64.lantern_pubkey_cache_init.Flow

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_pubkey_cache_init

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.PubkeyCacheInit
open Lantern.Reference.PubkeyCacheSize (fixedBytes exactSize maxValidators)
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open lantern_pubkey_cache_size (advanceAt putSelf putOther)

set_option maxRecDepth 6000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {canRead : Addr → Nat → Bool}

structure PutStep {p : Preset} {b : Addr} {off : Nat}
    (c : Cursor canRead p b off) (ins : instruction) (d : Reg) (v : Addr) where
  transition : Transition (off' := off + 4) c ins
  view : transition.next.s = cpuPut (cpuAdvance c.s 4) d v

abbrev PutStep.next {p : Preset} {b : Addr} {off : Nat} {c : Cursor canRead p b off}
    {i : instruction} {d : Reg} {v : Addr} (t : PutStep c i d v) := t.transition.next

theorem PutStep.get {p : Preset} {b : Addr} {off : Nat} {c : Cursor canRead p b off}
    {i : instruction} {d : Reg} {v : Addr} (t : PutStep c i d v) (h : d ≠ 0) :
    t.next.s.reg d = v := by rw [t.view]; exact putSelf _ _ _ _ h

theorem PutStep.other {p : Preset} {b : Addr} {off : Nat} {c : Cursor canRead p b off}
    {i : instruction} {d : Reg} {v : Addr} (t : PutStep c i d v) {r : Reg} (h : r ≠ d) :
    t.next.s.reg r = c.s.reg r := by rw [t.view]; exact putOther _ _ _ _ _ h

theorem PutStep.memory {p : Preset} {b : Addr} {off : Nat} {c : Cursor canRead p b off}
    {i : instruction} {d : Reg} {v : Addr} (t : PutStep c i d v) :
    t.next.s.mem = c.s.mem := by rw [t.view, cpuPut_mem, cpuAdvance_mem]

theorem takePut {p : Preset} {b : Addr} {off : Nat} (c : Cursor canRead p b off)
    (i : Fin 42) (hof : off = 4 * i.val) {ins : instruction} (hlookup : (instructions p)[i.val]! = ins)
    (d : Reg) (v : Addr) (hret : Retired canRead c.m c.s 4 ins)
    (view : cpuStep c.s ins = cpuPut (cpuAdvance c.s 4) d v) :
    Nonempty (PutStep c ins d v) := by
  obtain ⟨t⟩ := noJump c i hof hlookup hret (by rw [view, cpuPut_pc])
    (by rw [view, cpuPut_mem, cpuAdvance_mem])
  exact ⟨⟨t, t.cpu.trans view⟩⟩

def kept (r : Reg) : Prop := r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 10 ∧ r ≠ 28 ∧ r ≠ 29

structure Unchanged (e : Env) (m : Reference.Memory) (s : CPU) : Prop where
  memory : s.mem = m
  saved : ∀ r, kept r → s.reg r = e.cpu.reg r

theorem Unchanged.put {e : Env} {m : Reference.Memory} {p : Preset} {off : Nat}
    {c : Cursor canRead p e.base off} {ins : instruction} {d : Reg} {v : Addr}
    (h : Unchanged e m c.s) (t : PutStep c ins d v) (hd : ∀ r, kept r → r ≠ d) :
    Unchanged e m t.next.s := ⟨t.memory.trans h.memory, fun r hr => (t.other (hd r hr)).trans (h.saved r hr)⟩

theorem Unchanged.sp {e : Env} {m : Reference.Memory} {s : CPU} (h : Unchanged e m s) :
    s.reg 2 = e.cpu.reg 2 := h.saved 2 (by unfold kept; decide)

theorem Unchanged.cache {e : Env} {m mem : Reference.Memory} {a : Args} {s : CPU}
    (h : Unchanged e mem s) (ha : admitted e m a) :
    s.reg 11 = addr a.cache :=
  (h.saved 11 (by unfold kept; decide)).trans (ha.2.argRegs 1 (by change 1 < 2; decide))

theorem startStates {e : Env} {m : Reference.Memory} {a : Args} (ha : admitted e m a) :
    ∃ c : Cursor e.canRead a.preset e.base 0, c.m = e.sail ∧ c.s = e.cpu ∧ Unchanged e m c.s := by
  obtain ⟨c, hm, hs⟩ := enter ha
  exact ⟨c, hm, hs, by rw [hs]; exact ⟨funext ha.2.memory, fun _ _ => rfl⟩⟩

def prefixEvents (e : Env) (a : Args) : List Event :=
  [plain e 0 [⟨false, addr a.validators, 8⟩], plain e 4, plain e 8, plain e 12, plain e 16,
    plain e 20, plain e 24, plain e 28, plain e 32, plain e 36]

def overflowPC (p : Preset) (n : Nat) : Nat := if maxValidators p < n then 152 else 40

structure Prefix (e : Env) (m : Reference.Memory) (a : Args) where
  cur : Cursor e.canRead a.preset e.base (overflowPC a.preset (u64At m a.validators))
  unchanged : Unchanged e m cur.s
  count : cur.s.reg 5 = addr (u64At m a.validators)
  system : SystemRegistersAgree e.sail cur.m
  extend : ∀ {mf sf tail}, SailWalk e.canRead cur.m cur.s mf sf tail →
    SailWalk e.canRead e.sail e.cpu mf sf (prefixEvents e a ++ tail)

theorem limitEncoding (p : Preset) :
    ((((((0xd7943#64 <<< 12) + 0x5e5#64) <<< 13) + 0x179#64) <<< 12) +
      (limitLow p).signExtend 64 : Addr) = addr (maxValidators p) := by cases p <;> decide

theorem replayPrefix {e : Env} {m : Reference.Memory} {a : Args} (ha : admitted e m a)
    (he : Entry m a) : Nonempty (Prefix e m a) := by
  let n := u64At m a.validators
  obtain ⟨c0, hm0, hs0, h0⟩ := startStates ha
  have src : c0.s.reg 10 = addr a.validators := by
    rw [hs0]
    exact ha.2.argRegs 0 (by change 0 < 2; decide)
  have adr : c0.s.reg 10 + (0 : BitVec 12).signExtend 64 = addr a.validators := by
    rw [show (0 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero, src]
  obtain ⟨win, span⟩ := readWord ha he.validatorsFit (fun _ h => .inl h)
  have hal : (addr a.validators).toNat % 8 = 0 := by
    rw [wordNat he.validatorsFit]
    exact he.validatorsAlign
  obtain ⟨t1⟩ := takePut c0 ⟨0, by decide⟩ rfl (ins := load64 5 10) (by cases a.preset <;> rfl)
    5 (addr n) (retireLoad _ _ c0.agree c0.board 10 5 0 (by rwa [adr]) (by rwa [adr]) (by rwa [adr]))
    (by
      change cpuPut (cpuAdvance c0.s 4) 5 (read64Mem c0.s.mem (c0.s.reg 10 + (0 : BitVec 12).signExtend 64)) = _
      rw [adr, h0.memory, read64Mem_eq_ofNat_u64At _ _ he.validatorsFit])
  have h1 := h0.put t1 (fun _ h => h.1)
  have ev1 : event c0.s (load64 5 10) = plain e 0 [⟨false, addr a.validators, 8⟩] := by
    apply eventAt c0 _ h0.sp
    change ([⟨false, c0.s.reg 10 + (0 : BitVec 12).signExtend 64, 8⟩] : List DataAccess) = _
    rw [adr]
  let c1 := t1.next
  obtain ⟨t2⟩ := takePut c1 ⟨1, by decide⟩ rfl (ins := lui 6 0xd8) (by cases a.preset <;> rfl)
    6 0xd8000#64 (retireLui _ _ c1.agree c1.board 6 0xd8) rfl
  let c2 := t2.next
  have h2 := h1.put t2 (fun _ h => h.2.1)
  have n2 : c2.s.reg 5 = addr n := (t2.other (by decide : (5 : Reg) ≠ 6)).trans (t1.get (by decide))
  obtain ⟨t3⟩ := takePut c2 ⟨2, by decide⟩ rfl (ins := addi 6 6 0x943) (by cases a.preset <;> rfl)
    6 0xd7943#64 (retireAddi _ _ c2.agree c2.board 6 6 0x943) (by simp only [cpuStep]; rw [show c2.s.reg 6 = _ from t2.get (by decide)]; rfl)
  let c3 := t3.next
  have h3 := h2.put t3 (fun _ h => h.2.1)
  have n3 : c3.s.reg 5 = addr n := (t3.other (by decide : (5 : Reg) ≠ 6)).trans n2
  obtain ⟨t4⟩ := takePut c3 ⟨3, by decide⟩ rfl (ins := slli 6 12) (by cases a.preset <;> rfl)
    6 (0xd7943#64 <<< 12) (retireShift _ _ c3.agree c3.board 6 12) (by simp only [cpuStep]; rw [show c3.s.reg 6 = _ from t3.get (by decide)]; rfl)
  let c4 := t4.next
  have h4 := h3.put t4 (fun _ h => h.2.1)
  have n4 : c4.s.reg 5 = addr n := (t4.other (by decide : (5 : Reg) ≠ 6)).trans n3
  obtain ⟨t5⟩ := takePut c4 ⟨4, by decide⟩ rfl (ins := addi 6 6 0x5e5) (by cases a.preset <;> rfl)
    6 ((0xd7943#64 <<< 12) + 0x5e5#64) (retireAddi _ _ c4.agree c4.board 6 6 0x5e5) (by simp only [cpuStep]; rw [show c4.s.reg 6 = _ from t4.get (by decide)]; rfl)
  let c5 := t5.next
  have h5 := h4.put t5 (fun _ h => h.2.1)
  have n5 : c5.s.reg 5 = addr n := (t5.other (by decide : (5 : Reg) ≠ 6)).trans n4
  obtain ⟨t6⟩ := takePut c5 ⟨5, by decide⟩ rfl (ins := slli 6 13) (by cases a.preset <;> rfl)
    6 (((0xd7943#64 <<< 12) + 0x5e5#64) <<< 13) (retireShift _ _ c5.agree c5.board 6 13) (by simp only [cpuStep]; rw [show c5.s.reg 6 = _ from t5.get (by decide)]; rfl)
  let c6 := t6.next
  have h6 := h5.put t6 (fun _ h => h.2.1)
  have n6 : c6.s.reg 5 = addr n := (t6.other (by decide : (5 : Reg) ≠ 6)).trans n5
  obtain ⟨t7⟩ := takePut c6 ⟨6, by decide⟩ rfl (ins := addi 6 6 0x179) (by cases a.preset <;> rfl)
    6 ((((0xd7943#64 <<< 12) + 0x5e5#64) <<< 13) + 0x179#64) (retireAddi _ _ c6.agree c6.board 6 6 0x179) (by simp only [cpuStep]; rw [show c6.s.reg 6 = _ from t6.get (by decide)]; rfl)
  let c7 := t7.next
  have h7 := h6.put t7 (fun _ h => h.2.1)
  have n7 : c7.s.reg 5 = addr n := (t7.other (by decide : (5 : Reg) ≠ 6)).trans n6
  obtain ⟨t8⟩ := takePut c7 ⟨7, by decide⟩ rfl (ins := slli 6 12) (by cases a.preset <;> rfl)
    6 (((((0xd7943#64 <<< 12) + 0x5e5#64) <<< 13) + 0x179#64) <<< 12) (retireShift _ _ c7.agree c7.board 6 12) (by simp only [cpuStep]; rw [show c7.s.reg 6 = _ from t7.get (by decide)]; rfl)
  let c8 := t8.next
  have h8 := h7.put t8 (fun _ h => h.2.1)
  have n8 : c8.s.reg 5 = addr n := (t8.other (by decide : (5 : Reg) ≠ 6)).trans n7
  obtain ⟨t9⟩ := takePut c8 ⟨8, by decide⟩ rfl (ins := addi 6 6 (limitLow a.preset)) (by cases a.preset <;> rfl)
    6 (addr (maxValidators a.preset)) (retireAddi _ _ c8.agree c8.board 6 6 (limitLow a.preset)) (by simp only [cpuStep]; rw [show c8.s.reg 6 = _ from t8.get (by decide)]; exact congrArg (cpuPut (cpuAdvance c8.s 4) 6) (limitEncoding a.preset))
  let c9 := t9.next
  have h9 := h8.put t9 (fun _ h => h.2.1)
  have n9 : c9.s.reg 5 = addr n := (t9.other (by decide : (5 : Reg) ≠ 6)).trans n8

  have l9 : c9.s.reg 6 = addr (maxValidators a.preset) := t9.get (by decide)
  have overIff : (c9.s.reg 6).toNat < (c9.s.reg 5).toNat ↔ maxValidators a.preset < n := by
    have lim (p : Preset) : maxValidators p < 2 ^ 64 := by cases p <;> decide
    rw [l9, n9, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lim _),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (PubkeyCacheSize.u64At_lt _ _)]
  let br := branch 6 5 116 .BLTU
  have pc : (cpuStep c9.s br).pc = e.base + addr (overflowPC a.preset n) := by
    change (branchState c9.s ((c9.s.reg 6).toNat < (c9.s.reg 5).toNat) 116).pc = _
    unfold overflowPC
    by_cases h : maxValidators a.preset < n
    · rw [branchState, ite_eq_left (overIff.2 h), ite_eq_left h]
      change c9.s.pc + addr 116 = _
      rw [c9.pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    · rw [branchState, ite_eq_right (fun hit => h (overIff.1 hit)), ite_eq_right h]
      exact advanceAt c9.pc 4
  have keepMem : (cpuStep c9.s br).mem = c9.s.mem := by
    change (branchState c9.s ((c9.s.reg 6).toNat < (c9.s.reg 5).toNat) 116).mem = _
    exact branchState_mem _ _ _
  obtain ⟨t10⟩ := takeStep c9 ⟨9, by decide⟩ rfl (ins := br) (by cases a.preset <;> rfl)
    (retireBltu _ _ c9.agree c9.board 6 5 116 (branchAlign c9 (by decide) (by decide) 116 (by decide)))
    pc (keepMem.symm ▸ c9.placed)
  have r10 (r : Reg) : t10.next.s.reg r = c9.s.reg r := by
    rw [t10.cpu]
    change (branchState c9.s ((c9.s.reg 6).toNat < (c9.s.reg 5).toNat) 116).reg r = _
    exact branchState_reg _ _ _ _
  have tail := t10.segment rfl (eventAt c9 br h9.sp (access := []) rfl)
  have whole := (t1.transition.segment rfl ev1).append ((t2.transition.segment rfl (eventAt c1 _ h1.sp (access := []) rfl)).append ((t3.transition.segment rfl (eventAt c2 _ h2.sp (access := []) rfl)).append ((t4.transition.segment rfl (eventAt c3 _ h3.sp (access := []) rfl)).append ((t5.transition.segment rfl (eventAt c4 _ h4.sp (access := []) rfl)).append ((t6.transition.segment rfl (eventAt c5 _ h5.sp (access := []) rfl)).append ((t7.transition.segment rfl (eventAt c6 _ h6.sp (access := []) rfl)).append ((t8.transition.segment rfl (eventAt c7 _ h7.sp (access := []) rfl)).append ((t9.transition.segment rfl (eventAt c8 _ h8.sp (access := []) rfl)).append (tail)))))))))

  have mm : t10.next.s.mem = m := by rw [t10.cpu, keepMem]; exact h9.memory
  refine ⟨⟨t10.next, ⟨mm, fun r hr => (r10 r).trans (h9.saved r hr)⟩, (r10 5).trans n9, ?_, ?_⟩⟩
  · exact hm0 ▸ whole.system
  · intro mf sf tail walk
    exact hs0 ▸ hm0 ▸ whole.extend walk

end Lantern.Proofs.RISCV64.lantern_pubkey_cache_init
