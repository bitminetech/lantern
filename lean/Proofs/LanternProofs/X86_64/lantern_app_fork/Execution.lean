import LanternProofs.X86_64.lantern_app_fork.Loop

namespace Lantern.Proofs.X86_64.lantern_app_fork

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.AppFork Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2400000


def runTrace (m : Memory) (a : Args) (e : Contract.Env) : List (Val × Instr) :=
  [(e.base, i0), (e.base + 3#64, iShift a.preset), (e.base + 7#64, i3 7)] ++ loopTrace m a e 7

theorem execExact (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hentry : machine.admissible e m a) :
    ∃ f,
      Run e.fetch e.cpu (runTrace m a e) f ∧
      closes 0 (runTrace m a e) = true ∧
      (f.regs.get .rax).toNat = Status.OK ∧
      Returned e f ∧
      spec.result m a (f.regs.get .rax).toNat f.mem.read ∧
      (∀ p, ¬spec.writable m a p → f.mem.read p = m p) ∧
      dataBytes e false (observe e.cpu ((runTrace m a e).map Prod.snd)) =
        filtAddr e ⟨false, addr a.slot, 8⟩ ++ loopReads m a e 7 ∧
      dataBytes e true (observe e.cpu ((runTrace m a e).map Prod.snd)) =
        filtAddr e ⟨true, addr a.out, 8⟩ ∧
      calls e (observe e.cpu ((runTrace m a e).map Prod.snd)) = [] ∧
      stackUse e (observe e.cpu ((runTrace m a e).map Prod.snd)) = 8 ∧
      accessList (observe e.cpu ((runTrace m a e).map Prod.snd)) =
        ⟨false, addr a.slot, 8⟩ :: loopAccesses m a e 7 ∧
      (∀ p ∈ observe e.cpu ((runTrace m a e).map Prod.snd),
        p.1.regs.get .rsp = e.cpu.regs.get .rsp) := by
  obtain ⟨him, hadm⟩ := hentry
  have hts := him.text
  have hload : bytesLoaded (presetBytes a.preset) e.base e.cpu.mem := by
    have hl := hadm.loaded
    rw [him.loaded] at hl
    exact hl
  have hfetch := him.fetch
  have hsz := presetBytes_size a.preset
  have hlive := hadm.live
  have hrip0 : e.cpu.rip = e.base := by simpa [him.offset] using hadm.pc
  have hrdi : e.cpu.regs.get .rdi = addr a.slot := by
    simpa [argsList, AppFork.argsList, sysvArgRegs] using hadm.argValues 0 (by simp [argsList, AppFork.argsList])
  have hrsi : e.cpu.regs.get .rsi = addr a.schedule := by
    simpa [argsList, AppFork.argsList, sysvArgRegs] using hadm.argValues 1 (by simp [argsList, AppFork.argsList])
  have hrdx : e.cpu.regs.get .rdx = addr a.out := by
    simpa [argsList, AppFork.argsList, sysvArgRegs] using hadm.argValues 2 (by simp [argsList, AppFork.argsList])
  have hmem0 := hadm.memory
  have hretcan := hadm.returnCanonical
  have hdf := hadm.direction
  have hfit_e : Fits a.slot 8 := hent.slotFits
  have hfit_o : Fits a.out 8 := hent.outFits
  have hsb := him.bound
  have hapart_out : ∀ q, Within a.out 8 q → ¬((q - e.base).toNat < e.textSize) :=
    fun q hq => hadm.dataApart q hq
  have hretApart : ∀ j < 8, ¬Within a.out 8 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
    intro j hj hw
    have hst : Contract.stack e (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
      unfold Contract.stack Contract.stackLow
      rw [hsb]
      change ((e.cpu.regs.get .rsp + BitVec.ofNat 64 j) - (e.cpu.regs.get .rsp + 8#64 - 8#64)).toNat < 8
      rw [BitVec.add_sub_cancel, BitVec.add_comm (e.cpu.regs.get .rsp),
        BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)]
      exact hj
    exact (hadm.stackApart _ hst).2.2 hw

  -- +0x00: mov (%rdi), %rax
  have hf0 : e.fetch e.cpu = some i0 := by
    rw [hfetch]; exact fetchAt_of_loaded _ _ _ e.cpu 0 i0 hload (by simpa using hrip0) rfl (by rw [hsz]; decide)
  obtain ⟨s1, hs1_eq⟩ : ∃ s1 : Cpu, s1 = X86.step i0 e.cpu := ⟨_, rfl⟩
  have hst1 := step_i0 e.cpu hlive
  rw [← hs1_eq] at hst1
  obtain ⟨hs1_live, hs1_mem, hs1_rip0, hs1_df0, hs1_rax0, hs1_regs⟩ := hst1
  have hs1_rip : s1.rip = e.base + 3#64 := by rw [hs1_rip0, hrip0]
  have hs1_df : s1.flags.df = false := by rw [hs1_df0, hdf]
  have hs1_rax : s1.regs.get .rax = BitVec.ofNat 64 (u64At m a.slot) := by
    rw [hs1_rax0, hrdi]; exact readSize_q_eq_ofNat_u64At e.cpu.mem m a.slot hmem0 hfit_e
  have hs1_rsi : s1.regs.get .rsi = addr a.schedule := by rw [hs1_regs .rsi (by decide), hrsi]
  have hs1_rdx : s1.regs.get .rdx = addr a.out := by rw [hs1_regs .rdx (by decide), hrdx]
  have hs1_rsp : s1.regs.get .rsp = e.cpu.regs.get .rsp := hs1_regs .rsp (by decide)
  have hs1_cs : ∀ g ∈ sysvCalleeSaved, s1.regs.get g = e.cpu.regs.get g := fun g hg => by
    rw [hs1_regs g (by simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)]

  have hfShift : e.fetch s1 = some (iShift a.preset) := by
    rw [hfetch]
    exact fetchAt_of_loaded _ _ _ s1 3 _ (hs1_mem ▸ hload) hs1_rip rfl
      (by rw [hsz]; cases a.preset <;> decide)
  obtain ⟨q, hq⟩ : ∃ q : Cpu, q = X86.step (iShift a.preset) s1 := ⟨_, rfl⟩
  have hstq := step_shift s1 hs1_live .rax (epochShift a.preset) (by cases a.preset <;> decide)
  rw [← hq] at hstq
  obtain ⟨hqLive, hqMem0, hqPC0, hqDF0, hqEpoch0, hqRegs⟩ := hstq
  have hqPC : q.rip = e.base + 7#64 := by
    rw [hqPC0, hs1_rip, BitVec.add_assoc]; rfl
  have hqMem : q.mem = e.cpu.mem := hqMem0.trans hs1_mem
  have hqDF : q.flags.df = false := hqDF0.trans hs1_df
  have hqEpoch : q.regs.get .rax = addr (slotEpoch m a) := by
    rw [hqEpoch0, hs1_rax]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (ComputeForkVersion.u64At_lt m a.slot), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (slotEpoch_lt m a)]
    rfl
  have hqSP : q.regs.get .rsp = e.cpu.regs.get .rsp := (hqRegs _ (by decide)).trans hs1_rsp
  have hf7 : e.fetch q = some (i3 7) := by
    rw [hfetch]
    exact fetchAt_of_loaded _ _ _ q 7 _ (hqMem ▸ hload) hqPC rfl (by rw [hsz]; decide)
  obtain ⟨s2, hs2_eq⟩ : ∃ s2 : Cpu, s2 = X86.step (i3 7) q := ⟨_, rfl⟩
  have hst2 := step_i3 7 (by decide) q hqLive
  rw [← hs2_eq] at hst2
  obtain ⟨hs2_live, hs2_mem0, hs2_rip0, hs2_df0, hs2_rcx, hs2_regs⟩ := hst2
  have hs2_rip : s2.rip = e.base + 12#64 := by
    rw [hs2_rip0, hqPC, BitVec.add_assoc]; rfl
  have hs2_mem : s2.mem = e.cpu.mem := hs2_mem0.trans hqMem
  have hs2_df : s2.flags.df = false := hs2_df0.trans hqDF
  have hs2_rax : s2.regs.get .rax = addr (slotEpoch m a) :=
    (hs2_regs _ (by decide)).trans hqEpoch
  have hs2_rsi : s2.regs.get .rsi = addr a.schedule :=
    (hs2_regs _ (by decide)).trans ((hqRegs _ (by decide)).trans hs1_rsi)
  have hs2_rdx : s2.regs.get .rdx = addr a.out :=
    (hs2_regs _ (by decide)).trans ((hqRegs _ (by decide)).trans hs1_rdx)
  have hs2_rsp : s2.regs.get .rsp = e.cpu.regs.get .rsp :=
    (hs2_regs _ (by decide)).trans hqSP
  have hs2_cs : ∀ g ∈ sysvCalleeSaved, s2.regs.get g = e.cpu.regs.get g := fun g hg => by
    have hg' : g ≠ .rax ∧ g ≠ .rcx := by
      simp [sysvCalleeSaved] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hs2_regs g hg'.2, hqRegs g hg'.1, hs1_cs g hg]

  obtain ⟨f, hrun_lp, hcls_lp, hf_live, hf_df, hf_rax, hf_rsp, hf_cs, hf_rip, hf_mem,
      hobs_r, hobs_w, hobs_c, hobs_sp, hobs_raw⟩ :=
    eval_loop e m a hload hfetch hmem0 hent hapart_out hts hsb hretApart hretcan
      7 (by decide) s2 hs2_live hs2_rip hs2_df hs2_mem hs2_rax hs2_rsi hs2_rcx hs2_rdx hs2_rsp hs2_cs

  have hrun : Run e.fetch e.cpu (runTrace m a e) f := by
    have hprefix : [(e.base, i0), (e.base + 3#64, iShift a.preset), (e.base + 7#64, i3 7)] =
        [(e.cpu.rip, i0), (s1.rip, iShift a.preset), (q.rip, i3 7)] := by
      rw [hrip0, hs1_rip, hqPC]
    rw [runTrace, hprefix]
    simp only [List.cons_append, List.nil_append]
    refine Run.step hlive hf0 ?_
    rw [← hs1_eq]
    refine Run.step hs1_live hfShift ?_
    rw [← hq]
    refine Run.step hqLive hf7 ?_
    rw [← hs2_eq]
    exact hrun_lp
  have hcls : closes 0 (runTrace m a e) = true := by
    unfold runTrace
    simp only [List.cons_append, List.nil_append, closes, isReturn, isCall, i0, iShift, shift, i3, Bool.false_eq_true, ↓reduceIte]
    exact hcls_lp
  let preEvents := [(e.cpu, i0), (s1, iShift a.preset), (q, i3 7)]
  have hobs_eq : observe e.cpu ((runTrace m a e).map Prod.snd) =
      preEvents ++ observe s2 ((loopTrace m a e 7).map Prod.snd) := by
    simp only [preEvents, runTrace, List.cons_append, List.nil_append, List.map_cons,
      observe_cons, ← hs1_eq, ← hq, ← hs2_eq]
  have hacc0 : accessOf i0 e.cpu = [⟨false, addr a.slot, 8⟩] := by
    simp [accessOf, dataAccesses, i0, operandAccess, Ea.addr, Ea.offset, hrdi, Size.bytes]
  have haccShift : accessOf (iShift a.preset) s1 = [] := by
    simp [accessOf, dataAccesses, iShift, shift, operandAccess]
  have hacc7 : accessOf (i3 7) q = [] := by
    simp [accessOf, dataAccesses, i3, operandAccess]
  have hr_pre : dataBytes e false preEvents = filtAddr e ⟨false, addr a.slot, 8⟩ := by
    unfold preEvents
    rw [dataBytes_cons_single, dataBytes_single_eq _ _ _ _ _ hacc0 rfl,
      dataBytes_cons_single, dataBytes_single_nil _ _ _ _ haccShift,
      dataBytes_single_nil _ _ _ _ hacc7]
    simp
  have hw_pre : dataBytes e true preEvents = [] := by
    unfold preEvents
    rw [dataBytes_cons_single, dataBytes_single_ne _ _ _ _ _ hacc0 (by simp),
      dataBytes_cons_single, dataBytes_single_nil _ _ _ _ haccShift,
      dataBytes_single_nil _ _ _ _ hacc7]
    rfl
  have hc_pre : calls e preEvents = [] := by
    apply calls_eq_nil_of_no_call
    intro p hp
    simp only [preEvents, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> rfl
  have hhold : spec.result m a (f.regs.get .rax).toNat f.mem.read := by
    change result m a (f.regs.get .rax).toNat f.mem.read
    rw [result_iff_select, hf_rax, hf_mem]
    refine ⟨rfl, ?_⟩
    let k := select m a.schedule (slotEpoch m a) 7
    change readLE (e.cpu.mem.writeN (addr a.out) (addr k) 8).read a.out 8 = k
    have hk : k < 2 ^ 64 := by have h := select_le m a.schedule (slotEpoch m a) 7; change k ≤ 7 at h; omega
    rw [readLE_write8 _ _ _ hfit_o, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]
  have hunch : ∀ p, ¬spec.writable m a p → f.mem.read p = m p := fun p hnw => by
    rw [hf_mem, writeSize_q_unchanged e.cpu.mem a.out _ hfit_o p hnw, hmem0]

  have hstack (p : Cpu × Instr) (hp : p ∈ observe e.cpu ((runTrace m a e).map Prod.snd)) :
      p.1.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [hobs_eq, List.mem_append] at hp
    rcases hp with hp | hp
    · simp only [preEvents, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> first | rfl | exact hs1_rsp | exact hqSP
    · exact hobs_sp p hp
  refine ⟨f, hrun, hcls, by rw [hf_rax]; rfl, ⟨hf_rip, hf_rsp, hf_cs, hf_df⟩, hhold, hunch, ?_, ?_, ?_, ?_, ?_, hstack⟩
  · rw [hobs_eq, dataBytes_append, hr_pre, hobs_r]
  · rw [hobs_eq, dataBytes_append, hw_pre, List.nil_append, hobs_w]
  · rw [hobs_eq, calls_append, hc_pre, hobs_c]; rfl
  · rw [hobs_eq]
    apply stackUse_eq_of_const e _ 8 _ (by simp)
    intro p hp
    have hs := hstack p (hobs_eq.symm ▸ hp)
    simp only [hs, BitVec.add_comm, BitVec.add_sub_cancel]; decide
  · rw [hobs_eq]
    simp [preEvents, accessList, List.flatMap_append, hacc0, haccShift, hacc7, ← hobs_raw]


end Lantern.Proofs.X86_64.lantern_app_fork
