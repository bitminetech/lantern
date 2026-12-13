import LanternProofs.RISCV64.lantern_committee_cache_init.Execution
import LanternProofs.RISCV64.lantern_committee_cache_size.Start

namespace Lantern.RISCV64.lantern_committee_cache_init

open LeanRV64D LeanRV64D.Functions
open Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers Lantern.Proofs.RISCV64.SailData
open Lantern.Reference Lantern.Reference.CommitteeCacheInit
open Lantern.Proofs.RISCV64.lantern_seen_size (imm shift cAdd cAddi cLi br)

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

abbrev frameSP := lantern_committee_cache_size.frameSP
abbrev frameSlot := lantern_committee_cache_size.frameSlot
abbrev frameMem := lantern_committee_cache_size.frameMem
abbrev regPutSame := lantern_committee_cache_size.regPutSame
abbrev regPutOther := lantern_committee_cache_size.regPutOther
abbrev fitWord := @lantern_committee_cache_size.fitsWord

theorem retireAddi {m : SailMachine} {s : CPU} (h : StateAgrees ramWindowPred m s)
    (b : ScalarBoard m) (rd rs : Reg) (v : BitVec 12) : Retired m s 4 (imm rd rs v .ADDI) :=
  Lantern.Proofs.RISCV64.lantern_seen_size.retireAddi m s h b rd rs v

theorem retireSll {m : SailMachine} {s : CPU} (h : StateAgrees ramWindowPred m s)
    (b : ScalarBoard m) (rd rs : Reg) (v : BitVec 6) : Retired m s 4 (shift rd rs v .SLLI) :=
  Lantern.Proofs.RISCV64.lantern_seen_size.retireSll m s h b rd rs v

theorem retireSrl {m : SailMachine} {s : CPU} (h : StateAgrees ramWindowPred m s)
    (b : ScalarBoard m) (rd rs : Reg) (v : BitVec 6) : Retired m s 4 (shift rd rs v .SRLI) :=
  Lantern.Proofs.RISCV64.lantern_seen_size.retireSrl m s h b rd rs v

theorem retireCAdd {m : SailMachine} {s : CPU} (h : StateAgrees ramWindowPred m s)
    (b : ScalarBoard m) (rd rs : Reg) : Retired m s 2 (cAdd rd rs) :=
  Lantern.Proofs.RISCV64.lantern_seen_size.retireCAdd m s h b rd rs

theorem retireCAddi {m : SailMachine} {s : CPU} (h : StateAgrees ramWindowPred m s)
    (b : ScalarBoard m) (rd : Reg) (v : BitVec 6) : Retired m s 2 (cAddi rd v) :=
  Lantern.Proofs.RISCV64.lantern_seen_size.retireCAddi m s h b rd v

theorem retireCLi {m : SailMachine} {s : CPU} (h : StateAgrees ramWindowPred m s)
    (b : ScalarBoard m) (rd : Reg) (v : BitVec 6) : Retired m s 2 (cLi rd v) :=
  Lantern.Proofs.RISCV64.lantern_seen_size.retireCLi m s h b rd v

theorem retireBne {m : SailMachine} {s : CPU} (h : StateAgrees ramWindowPred m s)
    (b : ScalarBoard m) (rs rt : Reg) (v : BitVec 13) (hi : (v.signExtend 64).toNat % 2 = 0)
    (hp : s.pc.toNat % 2 = 0) : Retired m s 4 (br rs rt v .BNE) :=
  by
    obtain ⟨f, hrun, hb, ha, hsys⟩ := Lantern.Proofs.RISCV64.lantern_seen_size.retireBne m s h b rs rt v hi hp
    have he : Lantern.Proofs.RISCV64.lantern_seen_size.cpuStep s (br rs rt v .BNE) =
        cpuStep s (br rs rt v .BNE) := by
      by_cases hm : s.reg rs = s.reg rt <;> simp [Lantern.Proofs.RISCV64.lantern_seen_size.cpuStep, cpuStep,
        hm, cpuAdvance]
    exact ⟨f, hrun, hb, he ▸ ha, hsys⟩

theorem retireBltu {m : SailMachine} {s : CPU} (h : StateAgrees ramWindowPred m s)
    (b : ScalarBoard m) (rs rt : Reg) (v : BitVec 13)
    (hp : Sail.BitVec.access (s.pc + v.signExtend 64) 0 = 0#1) : Retired m s 4 (br rs rt v .BLTU) :=
  by
    obtain ⟨f, hrun, hb, ha, hsys⟩ := Lantern.Proofs.RISCV64.lantern_seen_size.retireBltu m s h b rs rt v hp
    have he : Lantern.Proofs.RISCV64.lantern_seen_size.cpuStep s (br rs rt v .BLTU) =
        cpuStep s (br rs rt v .BLTU) := by
      by_cases hm : (s.reg rs).toNat < (s.reg rt).toNat <;> simp [Lantern.Proofs.RISCV64.lantern_seen_size.cpuStep,
        cpuStep, lantern_committee_cache_size.cpuStep, hm, cpuAdvance]
    exact ⟨f, hrun, hb, he ▸ ha, hsys⟩

def event (s : CPU) (i : instruction) : Event := ⟨s.pc, s.reg 2#5, accesses s i, none⟩

structure Transition (m : SailMachine) (s : CPU) (i : instruction) where
  next : SailMachine
  view : CPU
  run : stepScalar.run m = .ok (some i) next
  board : ScalarBoard next
  agree : StateAgrees ramWindowPred next view
  system : SystemRegistersAgree m next
  viewEq : view = cpuStep s i

theorem abstractStep {m : SailMachine} {s : CPU} {i : instruction} (h : Certified m s i) :
    Nonempty (Transition m s i) := by
  obtain ⟨m', hrun, hb, ha, hsys⟩ := h
  exact ⟨⟨m', cpuStep s i, hrun, hb, ha, hsys, rfl⟩⟩

theorem Transition.chain {m : SailMachine} {s : CPU} {i : instruction} (t : Transition m s i)
    (nr : isRetIns i = false) {fm : SailMachine} {fs : CPU} {es : List Event}
    (tail : SailWalk t.next t.view fm fs es) : SailWalk m s fm fs (event s i :: es) :=
  GenericSailWalk.step nr t.run t.viewEq t.agree tail

theorem Transition.last {m : SailMachine} {s : CPU} {i : instruction} (t : Transition m s i)
    (ret : isRetIns i = true) : SailWalk m s t.next t.view [event s i] :=
  GenericSailWalk.last ret t.run t.viewEq t.agree

theorem stepHalf {m : SailMachine} {s : CPU} {base : Addr} {p : Preset} {off : Nat}
    (b : ScalarBoard m) (h : StateAgrees ramWindowPred m s) (placed : CodePlaced base p)
    (hal : base.toNat % 4 = 0) (loaded : CodeLoaded base p s.mem) (pc : s.pc = base + addr off)
    (k : Nat) (hw : BitVec 16) (i : instruction)
    (enc : (encoded p)[k]? = some (off, .inl hw)) (inst : (cpuProgram p)[k]? = some i)
    (heven : off % 2 = 0) (retire : Retired m s 2 i) :
    Nonempty (Transition m s i) := by
  have hb := List.all_eq_true.mp (encodingsMatch p) _ (List.mem_of_getElem? enc)
  have hdec := congrArg (fun xs => xs[k]?) (decodes p m b.bare)
  simp only [List.getElem?_map, enc, inst, Option.map_some, Option.some.injEq, decodeEncoding] at hdec
  simp only [encodingMatches, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb
  exact abstractStep (certifiedHalf b h placed hal loaded pc hb.1.1 heven hb.1.2 hb.2 hdec retire)

theorem stepWord {m : SailMachine} {s : CPU} {base : Addr} {p : Preset} {off : Nat}
    (b : ScalarBoard m) (h : StateAgrees ramWindowPred m s) (placed : CodePlaced base p)
    (hal : base.toNat % 4 = 0) (loaded : CodeLoaded base p s.mem) (pc : s.pc = base + addr off)
    (k : Nat) (word : BitVec 32) (i : instruction)
    (enc : (encoded p)[k]? = some (off, .inr word)) (inst : (cpuProgram p)[k]? = some i)
    (heven : off % 2 = 0) (retire : Retired m s 4 i) :
    Nonempty (Transition m s i) := by
  have hb := List.all_eq_true.mp (encodingsMatch p) _ (List.mem_of_getElem? enc)
  have hdec := congrArg (fun xs => xs[k]?) (decodes p m b.bare)
  simp only [List.getElem?_map, enc, inst, Option.map_some, Option.some.injEq, decodeEncoding] at hdec
  simp only [encodingMatches, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb
  exact abstractStep (certifiedWord b h placed hal loaded pc hb.1.1 heven hb.1.2 (by cases hq : isRVC (halfAt p off) <;> simp_all) hdec retire)

end Lantern.RISCV64.lantern_committee_cache_init
