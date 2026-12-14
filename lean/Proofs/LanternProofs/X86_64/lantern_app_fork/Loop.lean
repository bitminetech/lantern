import LanternProofs.X86_64.lantern_app_fork.Body

namespace Lantern.Proofs.X86_64.lantern_app_fork

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.AppFork Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false


def slotEpoch (m : Memory) (a : Args) : Nat := epoch a.preset (u64At m a.slot)

theorem slotEpoch_lt (m : Memory) (a : Args) : slotEpoch m a < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.div_le_self ..) (ComputeForkVersion.u64At_lt _ _)

def loopTrace (m : Lantern.Reference.Memory) (a : Args) (e : Contract.Env) :
    Nat → List (Val × Instr)
  | 0 => [(e.base + 12#64, i8), (e.base + 15#64, i11)] ++ epilogueTrace e
  | k + 1 =>
    if u64At m (a.schedule + 16 * (k + 1)) ≤ (slotEpoch m a) then
      [(e.base + 12#64, i8), (e.base + 15#64, i11), (e.base + 17#64, i13),
       (e.base + 21#64, i17)] ++ epilogueTrace e
    else
      [(e.base + 12#64, i8), (e.base + 15#64, i11), (e.base + 17#64, i13),
       (e.base + 21#64, i17), (e.base + 23#64, i19), (e.base + 27#64, i23)] ++ loopTrace m a e k


def loopAccesses (m : Memory) (a : Args) (e : Env) : Nat → List DataAccess
  | 0 => returnAccesses e a
  | k+1 =>
    ⟨false, addr (a.schedule + 16 * (k+1)), 8⟩ ::
      if u64At m (a.schedule + 16 * (k+1)) ≤ slotEpoch m a then returnAccesses e a
      else loopAccesses m a e k

noncomputable def loopReads (m : Memory) (a : Args) (e : Contract.Env) : Nat → List Val
  | 0 => []
  | k + 1 =>
    filtAddr e ⟨false, addr (a.schedule + 16 * (k + 1)), 8⟩ ++
      if u64At m (a.schedule + 16 * (k + 1)) ≤ slotEpoch m a then [] else loopReads m a e k

theorem loopReads_readable (m : Memory) (a : Args) (e : Contract.Env)
    (hfit : Fits a.schedule scheduleBytes) :
    ∀ k, k ≤ 7 → ∀ p ∈ loopReads m a e k, spec.readable m a p
  | 0, _, _, hp => by cases hp
  | k + 1, hk, p, hp => by
    rw [loopReads, List.mem_append] at hp
    rcases hp with hp | hp
    · unfold filtAddr at hp
      simp only [List.mem_filter, DataAccess.addresses, List.mem_map, List.mem_range] at hp
      rcases hp.1 with ⟨j, hj, rfl⟩
      right
      simp only [Fits, scheduleBytes] at hfit
      rw [addr_add_nat _ j (by omega)]
      unfold Within
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      unfold scheduleBytes
      omega
    · split at hp
      · cases hp
      · exact loopReads_readable m a e hfit k (by omega) p hp

theorem eval_loop (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hload : bytesLoaded (presetBytes a.preset) e.base e.cpu.mem)
    (hfetch : e.fetch = fetchAt (presetBytes a.preset) (instrAt a.preset) e.base)
    (hm : ∀ p, e.cpu.mem.read p = m p)
    (hent : spec.entry m a)
    (hapart_out : ∀ q, Within a.out 8 q → ¬((q - e.base).toNat < e.textSize))
    (hts : e.textSize = 39) (hbound : e.bound = 8)
    (hretApart : ∀ j < 8, ¬Within a.out 8 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j))
    (hretCan : canonical (e.cpu.mem.readSize .q (e.cpu.regs.get .rsp)) = true) :
    ∀ (k : Nat) (_hk : k ≤ 7) (s : Cpu),
      s.ms = none → s.rip = e.base + 12#64 → s.flags.df = false → s.mem = e.cpu.mem →
      s.regs.get .rax = BitVec.ofNat 64 (slotEpoch m a) →
      s.regs.get .rsi = addr a.schedule →
      s.regs.get .rcx = BitVec.ofNat 64 (16 * k) →
      s.regs.get .rdx = addr a.out →
      s.regs.get .rsp = e.cpu.regs.get .rsp →
      (∀ g ∈ sysvCalleeSaved, s.regs.get g = e.cpu.regs.get g) →
      ∃ f, Run e.fetch s (loopTrace m a e k) f ∧ closes 0 (loopTrace m a e k) = true ∧
        f.ms = none ∧ f.flags.df = false ∧ f.regs.get .rax = 0#64 ∧
        f.regs.get .rsp = e.cpu.regs.get .rsp + 8#64 ∧
        (∀ g ∈ sysvCalleeSaved, f.regs.get g = e.cpu.regs.get g) ∧
        f.rip = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) ∧
        f.mem = e.cpu.mem.writeSize .q (addr a.out)
          (addr (select m a.schedule (slotEpoch m a) k)) ∧
        dataBytes e false (observe s ((loopTrace m a e k).map Prod.snd)) = loopReads m a e k ∧
        dataBytes e true (observe s ((loopTrace m a e k).map Prod.snd)) =
          filtAddr e ⟨true, addr a.out, 8⟩ ∧
        calls e (observe s ((loopTrace m a e k).map Prod.snd)) = [] ∧
        (∀ p ∈ observe s ((loopTrace m a e k).map Prod.snd), p.1.regs.get .rsp = e.cpu.regs.get .rsp) ∧
        accessList (observe s ((loopTrace m a e k).map Prod.snd)) = loopAccesses m a e k
  | 0, _, s, hlive, hrip, hdf, hmem, hrax, hrsi, hrcx, hrdx, hrsp, hsaved => by
    have hsz := presetBytes_size a.preset
    have hload_s : bytesLoaded (presetBytes a.preset) e.base s.mem := hmem ▸ hload
    -- +0x0c: test rcx, rcx
    have hf8 : e.fetch s = some i8 := by
      rw [hfetch]; exact fetchAt_of_loaded _ _ _ s 12 i8 hload_s hrip rfl (by rw [hsz]; decide)
    obtain ⟨s1, hs1_eq⟩ : ∃ s1 : Cpu, s1 = X86.step i8 s := ⟨_, rfl⟩
    have hst1 := step_i8 s hlive
    rw [← hs1_eq] at hst1
    obtain ⟨hs1_live, hs1_mem0, hs1_rip0, hs1_df0, hs1_zf0, hs1_regs⟩ := hst1
    have hs1_rip : s1.rip = e.base + 15#64 := by
      rw [hs1_rip0, hrip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1_mem0, hmem]
    have hs1_df : s1.flags.df = false := by rw [hs1_df0, hdf]
    have hs1_zf : s1.flags.zf = true := by rw [hs1_zf0, hrcx]; rfl
    have hs1_rcx : s1.regs.get .rcx = 0#64 := by rw [hs1_regs, hrcx]
    have hs1_rsi : s1.regs.get .rsi = addr a.schedule := by rw [hs1_regs, hrsi]
    have hs1_rdx : s1.regs.get .rdx = addr a.out := by rw [hs1_regs, hrdx]
    have hs1_rsp : s1.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs1_regs, hrsp]
    have hs1_cs : ∀ g ∈ sysvCalleeSaved, s1.regs.get g = e.cpu.regs.get g := fun g hg => by
      rw [hs1_regs, hsaved g hg]

    -- +0x0f: jz to +0x1d
    have hcan29 : canonical (s1.rip + 2#64 + 0x0c#64) = true := by
      have h29 : s1.rip + 2#64 + 0x0c#64 = e.base + BitVec.ofNat 64 29 := by
        rw [hs1_rip, BitVec.add_assoc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      rw [h29]; exact bytesLoaded_canonical_at hload 29 (by rw [hsz]; decide)
    have hf11 : e.fetch s1 = some i11 := by
      rw [hfetch]; exact fetchAt_of_loaded _ _ _ s1 15 i11 (hs1_mem ▸ hload) hs1_rip rfl (by rw [hsz]; decide)
    obtain ⟨s2, hs2_eq⟩ : ∃ s2 : Cpu, s2 = X86.step i11 s1 := ⟨_, rfl⟩
    have hst2 := step_i11_taken s1 hs1_live hs1_zf hcan29
    rw [← hs2_eq] at hst2
    obtain ⟨hs2_live, hs2_mem0, hs2_rip0, hs2_df0, hs2_regs⟩ := hst2
    have hs2_rip : s2.rip = e.base + 29#64 := by
      rw [hs2_rip0, hs1_rip, BitVec.add_assoc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs2_mem : s2.mem = e.cpu.mem := by rw [hs2_mem0, hs1_mem]
    have hs2_df : s2.flags.df = false := by rw [hs2_df0, hs1_df]
    have hs2_rcx : s2.regs.get .rcx = BitVec.ofNat 64 0 := by rw [hs2_regs, hs1_rcx]
    have hs2_rsi : s2.regs.get .rsi = addr a.schedule := by rw [hs2_regs, hs1_rsi]
    have hs2_rdx : s2.regs.get .rdx = addr a.out := by rw [hs2_regs, hs1_rdx]
    have hs2_rsp : s2.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs2_regs, hs1_rsp]
    have hs2_cs : ∀ g ∈ sysvCalleeSaved, s2.regs.get g = e.cpu.regs.get g := fun g hg => by
      rw [hs2_regs, hs1_cs g hg]

    obtain ⟨f, hrun_ep, hcls_ep, hf_live, hf_df, hf_rax, hf_rsp, hf_cs, hf_rip, hf_mem,
        hobs_r, hobs_w, hobs_c, hobs_sp, hobs_raw⟩ :=
      eval_epilogue (m := m) e a s2 0 (by decide) (hs2_mem ▸ hload) hfetch hs2_live hs2_rip hs2_df
        hs2_rcx hs2_rdx hs2_rsp hs2_cs hs2_mem hent hapart_out hts hbound hretApart hretCan
    have hrun : Run e.fetch s (loopTrace m a e 0) f := by
      unfold loopTrace
      rw [show (e.base + 12#64) = s.rip from hrip.symm, show (e.base + 15#64) = s1.rip from hs1_rip.symm]
      exact .step hlive hf8 (hs1_eq ▸ .step hs1_live hf11 (hs2_eq ▸ hrun_ep))
    have hcls : closes 0 (loopTrace m a e 0) = true := by
      unfold loopTrace
      simp only [List.cons_append, List.nil_append, closes, isReturn, isCall, i8, i11, Bool.false_eq_true, ↓reduceIte]
      exact hcls_ep
    have hobs_eq : observe s ((loopTrace m a e 0).map Prod.snd) =
        [(s, i8), (s1, i11)] ++ observe s2 ((epilogueTrace e).map Prod.snd) := by
      unfold loopTrace
      rw [List.map_append, List.map_cons, List.map_cons, List.map_nil,
        List.cons_append, List.cons_append, List.nil_append,
        observe_cons, ← hs1_eq, observe_cons, ← hs2_eq]
      rfl
    have hacc8 : accessOf i8 s = [] := by simp [accessOf, dataAccesses, i8, operandAccess]
    have hacc11 : accessOf i11 s1 = [] := by simp [accessOf, dataAccesses, i11]
    have hr_pre : dataBytes e false [(s, i8), (s1, i11)] = [] := by
      rw [dataBytes_cons_single, dataBytes_single_nil _ _ _ _ hacc8, dataBytes_single_nil _ _ _ _ hacc11]; rfl
    have hw_pre : dataBytes e true [(s, i8), (s1, i11)] = [] := by
      rw [dataBytes_cons_single, dataBytes_single_nil _ _ _ _ hacc8, dataBytes_single_nil _ _ _ _ hacc11]; rfl
    have hc_pre : calls e [(s, i8), (s1, i11)] = [] :=
      calls_eq_nil_of_no_call e _ (fun p hp => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · rfl
        · rfl)
    refine ⟨f, hrun, hcls, hf_live, hf_df, hf_rax, hf_rsp, hf_cs, hf_rip, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [select] using hf_mem
    · rw [hobs_eq, dataBytes_append, hr_pre, hobs_r]; rfl
    · rw [hobs_eq, dataBytes_append, hw_pre, List.nil_append, hobs_w]
    · rw [hobs_eq, calls_append, hc_pre, hobs_c]; rfl
    · rw [hobs_eq]
      intro p hp
      rw [List.mem_append] at hp
      rcases hp with hp | hp
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact hrsp
        · exact hs1_rsp
      · exact hobs_sp p hp

    · rw [hobs_eq]
      simp [accessList, List.flatMap_append, hacc8, hacc11, loopAccesses, ← hobs_raw]

  | k + 1, hk, s, hlive, hrip, hdf, hmem, hrax, hrsi, hrcx, hrdx, hrsp, hsaved => by
    have hsz := presetBytes_size a.preset
    have hload_s : bytesLoaded (presetBytes a.preset) e.base s.mem := hmem ▸ hload
    have hfit_c : Fits a.schedule scheduleBytes := hent.scheduleFits
    have hcmp_fit : Fits (a.schedule + 16 * (k + 1)) 8 := by
      unfold Fits at hfit_c ⊢; unfold scheduleBytes at hfit_c; omega

    -- +0x0c: test rcx, rcx
    have hf8 : e.fetch s = some i8 := by
      rw [hfetch]; exact fetchAt_of_loaded _ _ _ s 12 i8 hload_s hrip rfl (by rw [hsz]; decide)
    obtain ⟨s1, hs1_eq⟩ : ∃ s1 : Cpu, s1 = X86.step i8 s := ⟨_, rfl⟩
    have hst1 := step_i8 s hlive
    rw [← hs1_eq] at hst1
    obtain ⟨hs1_live, hs1_mem0, hs1_rip0, hs1_df0, hs1_zf0, hs1_regs⟩ := hst1
    have hs1_rip : s1.rip = e.base + 15#64 := by
      rw [hs1_rip0, hrip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1_mem0, hmem]
    have hs1_df : s1.flags.df = false := by rw [hs1_df0, hdf]
    have hs1_zf : s1.flags.zf = false := by
      rw [hs1_zf0, hrcx]
      apply Bool.eq_false_iff.mpr
      intro hbeq
      rw [beq_iff_eq] at hbeq
      have ht := congrArg BitVec.toNat hbeq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 16 * (k + 1) < 2 ^ 64)] at ht
      change 16 * (k + 1) = 0 at ht
      omega
    have hs1_rax : s1.regs.get .rax = BitVec.ofNat 64 (slotEpoch m a) := by rw [hs1_regs, hrax]
    have hs1_rsi : s1.regs.get .rsi = addr a.schedule := by rw [hs1_regs, hrsi]
    have hs1_rcx : s1.regs.get .rcx = BitVec.ofNat 64 (16 * (k + 1)) := by rw [hs1_regs, hrcx]
    have hs1_rdx : s1.regs.get .rdx = addr a.out := by rw [hs1_regs, hrdx]
    have hs1_rsp : s1.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs1_regs, hrsp]
    have hs1_cs : ∀ g ∈ sysvCalleeSaved, s1.regs.get g = e.cpu.regs.get g := fun g hg => by
      rw [hs1_regs, hsaved g hg]

    -- +0x0f: jz falls through to +0x11
    have hf11 : e.fetch s1 = some i11 := by
      rw [hfetch]; exact fetchAt_of_loaded _ _ _ s1 15 i11 (hs1_mem ▸ hload) hs1_rip rfl (by rw [hsz]; decide)
    obtain ⟨s2, hs2_eq⟩ : ∃ s2 : Cpu, s2 = X86.step i11 s1 := ⟨_, rfl⟩
    have hst2 := step_i11_fall s1 hs1_live hs1_zf
    rw [← hs2_eq] at hst2
    obtain ⟨hs2_live, hs2_mem0, hs2_rip0, hs2_df0, hs2_regs⟩ := hst2
    have hs2_rip : s2.rip = e.base + 17#64 := by
      rw [hs2_rip0, hs1_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs2_mem : s2.mem = e.cpu.mem := by rw [hs2_mem0, hs1_mem]
    have hs2_df : s2.flags.df = false := by rw [hs2_df0, hs1_df]
    have hs2_rax : s2.regs.get .rax = BitVec.ofNat 64 (slotEpoch m a) := by rw [hs2_regs, hs1_rax]
    have hs2_rsi : s2.regs.get .rsi = addr a.schedule := by rw [hs2_regs, hs1_rsi]
    have hs2_rcx : s2.regs.get .rcx = BitVec.ofNat 64 (16 * (k + 1)) := by rw [hs2_regs, hs1_rcx]
    have hs2_rdx : s2.regs.get .rdx = addr a.out := by rw [hs2_regs, hs1_rdx]
    have hs2_rsp : s2.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs2_regs, hs1_rsp]
    have hs2_cs : ∀ g ∈ sysvCalleeSaved, s2.regs.get g = e.cpu.regs.get g := fun g hg => by
      rw [hs2_regs, hs1_cs g hg]
    have hs2_cmp_addr : s2.regs.get .rsi + s2.regs.get .rcx = addr (a.schedule + 16 * (k + 1)) := by
      rw [hs2_rsi, hs2_rcx]; exact addr_add_nat a.schedule (16 * (k + 1)) (by unfold Fits at hcmp_fit; omega)

    -- +0x11: cmp (%rsi, %rcx), %rax
    have hf13 : e.fetch s2 = some i13 := by
      rw [hfetch]; exact fetchAt_of_loaded _ _ _ s2 17 i13 (hs2_mem ▸ hload) hs2_rip rfl (by rw [hsz]; decide)
    obtain ⟨s3, hs3_eq⟩ : ∃ s3 : Cpu, s3 = X86.step i13 s2 := ⟨_, rfl⟩
    have hst3 := step_i13 s2 hs2_live
    rw [← hs3_eq] at hst3
    obtain ⟨hs3_live, hs3_mem0, hs3_rip0, hs3_df0, hs3_cf0, hs3_regs⟩ := hst3
    have hs3_rip : s3.rip = e.base + 21#64 := by
      rw [hs3_rip0, hs2_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs3_mem : s3.mem = e.cpu.mem := by rw [hs3_mem0, hs2_mem]
    have hs3_df : s3.flags.df = false := by rw [hs3_df0, hs2_df]
    have hs3_cf : s3.flags.cf = decide (slotEpoch m a < u64At m (a.schedule + 16 * (k + 1))) := by
      rw [hs3_cf0, hs2_rax, hs2_mem, hs2_cmp_addr]
      rw [readSize_q_u64At e.cpu.mem m (a.schedule + 16 * (k + 1)) hm hcmp_fit]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (slotEpoch_lt m a)]
    have hs3_rax : s3.regs.get .rax = BitVec.ofNat 64 (slotEpoch m a) := by rw [hs3_regs, hs2_rax]
    have hs3_rsi : s3.regs.get .rsi = addr a.schedule := by rw [hs3_regs, hs2_rsi]
    have hs3_rcx : s3.regs.get .rcx = BitVec.ofNat 64 (16 * (k + 1)) := by rw [hs3_regs, hs2_rcx]
    have hs3_rdx : s3.regs.get .rdx = addr a.out := by rw [hs3_regs, hs2_rdx]
    have hs3_rsp : s3.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs3_regs, hs2_rsp]
    have hs3_cs : ∀ g ∈ sysvCalleeSaved, s3.regs.get g = e.cpu.regs.get g := fun g hg => by
      rw [hs3_regs, hs2_cs g hg]

    have hf17 : e.fetch s3 = some i17 := by
      rw [hfetch]; exact fetchAt_of_loaded _ _ _ s3 21 i17 (hs3_mem ▸ hload) hs3_rip rfl (by rw [hsz]; decide)
    have hs1_sc : Scale.s1.toVal = 1#64 := rfl
    have hacc8 : accessOf i8 s = [] := by simp [accessOf, dataAccesses, i8, operandAccess]
    have hacc11 : accessOf i11 s1 = [] := by simp [accessOf, dataAccesses, i11]
    have hacc13 : accessOf i13 s2 = [⟨false, addr (a.schedule + 16 * (k + 1)), 8⟩] := by
      simp [accessOf, dataAccesses, i13, operandAccess, Ea.addr, Ea.offset, hs1_sc,
        BitVec.mul_one, hs2_cmp_addr, Size.bytes]
    have hacc17 : accessOf i17 s3 = [] := by simp [accessOf, dataAccesses, i17]

    by_cases hle : u64At m (a.schedule + 16 * (k + 1)) ≤ slotEpoch m a
    · -- Match: jae +0x06 (-> +0x19)
      have hcf_f : s3.flags.cf = false := by rw [hs3_cf]; exact decide_eq_false (by omega)
      have hcan25 : canonical (s3.rip + 2#64 + 0x06#64) = true := by
        have h25 : s3.rip + 2#64 + 0x06#64 = e.base + BitVec.ofNat 64 29 := by
          rw [hs3_rip, BitVec.add_assoc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
        rw [h25]; exact bytesLoaded_canonical_at hload 29 (by rw [hsz]; decide)
      obtain ⟨s4, hs4_eq⟩ : ∃ s4 : Cpu, s4 = X86.step i17 s3 := ⟨_, rfl⟩
      have hst4 := step_i17_taken s3 hs3_live hcf_f hcan25
      rw [← hs4_eq] at hst4
      obtain ⟨hs4_live, hs4_mem0, hs4_rip0, hs4_df0, hs4_regs⟩ := hst4
      have hs4_rip : s4.rip = e.base + 29#64 := by
        rw [hs4_rip0, hs3_rip, BitVec.add_assoc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      have hs4_mem : s4.mem = e.cpu.mem := by rw [hs4_mem0, hs3_mem]
      have hs4_df : s4.flags.df = false := by rw [hs4_df0, hs3_df]
      have hs4_rsi : s4.regs.get .rsi = addr a.schedule := by rw [hs4_regs, hs3_rsi]
      have hs4_rcx : s4.regs.get .rcx = BitVec.ofNat 64 (16 * (k + 1)) := by rw [hs4_regs, hs3_rcx]
      have hs4_rdx : s4.regs.get .rdx = addr a.out := by rw [hs4_regs, hs3_rdx]
      have hs4_rsp : s4.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs4_regs, hs3_rsp]
      have hs4_cs : ∀ g ∈ sysvCalleeSaved, s4.regs.get g = e.cpu.regs.get g := fun g hg => by
        rw [hs4_regs, hs3_cs g hg]

      -- A hit reaches the result store with the current schedule offset.
      obtain ⟨f, hrun_ep, hcls_ep, hf_live, hf_df, hf_rax, hf_rsp, hf_cs, hf_rip, hf_mem,
          hobs_r, hobs_w, hobs_c, hobs_sp, hobs_raw⟩ :=
        eval_epilogue (m := m) e a s4 (k + 1) hk (hs4_mem ▸ hload) hfetch
          hs4_live hs4_rip hs4_df hs4_rcx hs4_rdx hs4_rsp hs4_cs hs4_mem hent
          hapart_out hts hbound hretApart hretCan
      have hrun : Run e.fetch s (loopTrace m a e (k + 1)) f := by
        unfold loopTrace; rw [ite_eq_left hle]
        rw [show e.base + 12#64 = s.rip from hrip.symm, show e.base + 15#64 = s1.rip from hs1_rip.symm,
          show e.base + 17#64 = s2.rip from hs2_rip.symm, show e.base + 21#64 = s3.rip from hs3_rip.symm]
        exact .step hlive hf8 (hs1_eq ▸ .step hs1_live hf11 (hs2_eq ▸ .step hs2_live hf13
          (hs3_eq ▸ .step hs3_live hf17 (hs4_eq ▸ hrun_ep))))
      have hcls : closes 0 (loopTrace m a e (k + 1)) = true := by
        unfold loopTrace; rw [ite_eq_left hle]
        simp only [List.cons_append, List.nil_append, closes, isReturn, isCall,
          i8, i11, i13, i17, Bool.false_eq_true, ↓reduceIte]
        exact hcls_ep
      have hobs_eq : observe s ((loopTrace m a e (k + 1)).map Prod.snd) =
          [(s, i8), (s1, i11), (s2, i13), (s3, i17)] ++
            observe s4 ((epilogueTrace e).map Prod.snd) := by
        unfold loopTrace; rw [ite_eq_left hle]
        rw [List.map_append, List.map_cons, List.map_cons, List.map_cons, List.map_cons,
          List.map_nil, List.cons_append, List.cons_append, List.cons_append, List.cons_append,
          List.nil_append,
          observe_cons, ← hs1_eq, observe_cons, ← hs2_eq, observe_cons, ← hs3_eq,
          observe_cons, ← hs4_eq]
        rfl
      have hr_pre : dataBytes e false [(s, i8), (s1, i11), (s2, i13), (s3, i17)] =
          filtAddr e ⟨false, addr (a.schedule + 16 * (k + 1)), 8⟩ := by
        rw [dataBytes_cons_single, dataBytes_single_nil _ _ _ _ hacc8,
          dataBytes_cons_single, dataBytes_single_nil _ _ _ _ hacc11,
          dataBytes_cons_single, dataBytes_single_eq _ _ _ _ _ hacc13 rfl,
          dataBytes_single_nil _ _ _ _ hacc17]
        simp
      have hw_pre : dataBytes e true [(s, i8), (s1, i11), (s2, i13), (s3, i17)] = [] := by
        rw [dataBytes_cons_single, dataBytes_single_nil _ _ _ _ hacc8,
          dataBytes_cons_single, dataBytes_single_nil _ _ _ _ hacc11,
          dataBytes_cons_single, dataBytes_single_ne _ _ _ _ _ hacc13 (by simp),
          dataBytes_single_nil _ _ _ _ hacc17]
        rfl
      have hc_pre : calls e [(s, i8), (s1, i11), (s2, i13), (s3, i17)] = [] :=
        calls_eq_nil_of_no_call e _ (fun p hp => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · rfl
          · rfl
          · rfl
          · rfl)
      refine ⟨f, hrun, hcls, hf_live, hf_df, hf_rax, hf_rsp, hf_cs, hf_rip, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [select, hle] using hf_mem
      · rw [hobs_eq, dataBytes_append, hr_pre, hobs_r, loopReads, ite_eq_left hle]
      · rw [hobs_eq, dataBytes_append, hw_pre, List.nil_append, hobs_w]
      · rw [hobs_eq, calls_append, hc_pre, hobs_c]; rfl
      · rw [hobs_eq]
        intro p hp; rw [List.mem_append] at hp
        rcases hp with hp | hp
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · exact hrsp
          · exact hs1_rsp
          · exact hs2_rsp
          · exact hs3_rsp
        · exact hobs_sp p hp

      · rw [hobs_eq]
        simp [accessList, List.flatMap_append, hacc8, hacc11, hacc13, hacc17,
          loopAccesses, hle, ← hobs_raw]

    · -- Miss: fall through to +0x17, subtract 16, then jump to +0x0c.
      have hcf_t : s3.flags.cf = true := by rw [hs3_cf]; exact decide_eq_true (by omega)
      obtain ⟨s4, hs4_eq⟩ : ∃ s4 : Cpu, s4 = X86.step i17 s3 := ⟨_, rfl⟩
      have hst4 := step_i17_fall s3 hs3_live hcf_t
      rw [← hs4_eq] at hst4
      obtain ⟨hs4_live, hs4_mem0, hs4_rip0, hs4_df0, hs4_regs⟩ := hst4
      have hs4_rip : s4.rip = e.base + 23#64 := by
        rw [hs4_rip0, hs3_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      have hs4_mem : s4.mem = e.cpu.mem := by rw [hs4_mem0, hs3_mem]
      have hs4_df : s4.flags.df = false := by rw [hs4_df0, hs3_df]
      have hs4_rax : s4.regs.get .rax = BitVec.ofNat 64 (slotEpoch m a) := by rw [hs4_regs, hs3_rax]
      have hs4_rsi : s4.regs.get .rsi = addr a.schedule := by rw [hs4_regs, hs3_rsi]
      have hs4_rcx : s4.regs.get .rcx = BitVec.ofNat 64 (16 * (k + 1)) := by rw [hs4_regs, hs3_rcx]
      have hs4_rdx : s4.regs.get .rdx = addr a.out := by rw [hs4_regs, hs3_rdx]
      have hs4_rsp : s4.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs4_regs, hs3_rsp]
      have hs4_cs : ∀ g ∈ sysvCalleeSaved, s4.regs.get g = e.cpu.regs.get g := fun g hg => by
        rw [hs4_regs, hs3_cs g hg]

      -- +0x17: sub $16, %rcx
      have hf19 : e.fetch s4 = some i19 := by
        rw [hfetch]; exact fetchAt_of_loaded _ _ _ s4 23 i19 (hs4_mem ▸ hload) hs4_rip rfl (by rw [hsz]; decide)
      obtain ⟨s5, hs5_eq⟩ : ∃ s5 : Cpu, s5 = X86.step i19 s4 := ⟨_, rfl⟩
      have hst5 := step_i19 s4 hs4_live
      rw [← hs5_eq] at hst5
      obtain ⟨hs5_live, hs5_mem0, hs5_rip0, hs5_df0, hs5_rcx0, hs5_regs⟩ := hst5
      have hs5_rip : s5.rip = e.base + 27#64 := by
        rw [hs5_rip0, hs4_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      have hs5_mem : s5.mem = e.cpu.mem := by rw [hs5_mem0, hs4_mem]
      have hs5_df : s5.flags.df = false := by rw [hs5_df0, hs4_df]
      have hs5_rcx : s5.regs.get .rcx = BitVec.ofNat 64 (16 * k) := by
        rw [hs5_rcx0, hs4_rcx]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : 16 * (k + 1) < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 16 * k < 2 ^ 64),
          Nat.mod_eq_of_lt (by decide : 16 < 2 ^ 64)]
        omega
      have hs5_rax : s5.regs.get .rax = BitVec.ofNat 64 (slotEpoch m a) := by
        rw [hs5_regs .rax (by decide), hs4_rax]
      have hs5_rsi : s5.regs.get .rsi = addr a.schedule := by rw [hs5_regs .rsi (by decide), hs4_rsi]
      have hs5_rdx : s5.regs.get .rdx = addr a.out := by rw [hs5_regs .rdx (by decide), hs4_rdx]
      have hs5_rsp : s5.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs5_regs .rsp (by decide), hs4_rsp]
      have hs5_cs : ∀ g ∈ sysvCalleeSaved, s5.regs.get g = e.cpu.regs.get g := fun g hg => by
        rw [hs5_regs g (by simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)]
        exact hs4_cs g hg

      -- +0x1b: jmp to +0x0c
      have hcan8 : canonical (s5.rip + 2#64 + 0xffffffffffffffef#64) = true := by
        have h8 : s5.rip + 2#64 + 0xffffffffffffffef#64 = e.base + 12#64 := by
          rw [hs5_rip, BitVec.add_assoc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
        rw [h8]; exact bytesLoaded_canonical_at hload 12 (by rw [hsz]; decide)
      have hf23 : e.fetch s5 = some i23 := by
        rw [hfetch]; exact fetchAt_of_loaded _ _ _ s5 27 i23 (hs5_mem ▸ hload) hs5_rip rfl (by rw [hsz]; decide)
      obtain ⟨s6, hs6_eq⟩ : ∃ s6 : Cpu, s6 = X86.step i23 s5 := ⟨_, rfl⟩
      have hst6 := step_i23 s5 hs5_live hcan8
      rw [← hs6_eq] at hst6
      obtain ⟨hs6_live, hs6_mem0, hs6_rip0, hs6_df0, hs6_regs⟩ := hst6
      have hs6_rip : s6.rip = e.base + 12#64 := by
        rw [hs6_rip0, hs5_rip, BitVec.add_assoc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      have hs6_mem : s6.mem = e.cpu.mem := by rw [hs6_mem0, hs5_mem]
      have hs6_df : s6.flags.df = false := by rw [hs6_df0, hs5_df]
      have hs6_rax : s6.regs.get .rax = BitVec.ofNat 64 (slotEpoch m a) := by rw [hs6_regs, hs5_rax]
      have hs6_rsi : s6.regs.get .rsi = addr a.schedule := by rw [hs6_regs, hs5_rsi]
      have hs6_rcx : s6.regs.get .rcx = BitVec.ofNat 64 (16 * k) := by rw [hs6_regs, hs5_rcx]
      have hs6_rdx : s6.regs.get .rdx = addr a.out := by rw [hs6_regs, hs5_rdx]
      have hs6_rsp : s6.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs6_regs, hs5_rsp]
      have hs6_cs : ∀ g ∈ sysvCalleeSaved, s6.regs.get g = e.cpu.regs.get g := fun g hg => by
        rw [hs6_regs, hs5_cs g hg]

      obtain ⟨f, hrun_rec, hcls_rec, hf_live, hf_df, hf_rax, hf_rsp, hf_cs, hf_rip, hf_mem,
          hobs_r, hobs_w, hobs_c, hobs_sp, hobs_raw⟩ :=
        eval_loop e m a hload hfetch hm hent hapart_out hts hbound hretApart hretCan k (by omega) s6
          hs6_live hs6_rip hs6_df hs6_mem hs6_rax hs6_rsi hs6_rcx hs6_rdx hs6_rsp hs6_cs
      have hlt_eq : loopTrace m a e (k + 1) =
          [(e.base + 12#64, i8), (e.base + 15#64, i11), (e.base + 17#64, i13),
           (e.base + 21#64, i17), (e.base + 23#64, i19), (e.base + 27#64, i23)] ++
          loopTrace m a e k := by
        change (if u64At m (a.schedule + 16 * (k + 1)) ≤ slotEpoch m a then _ else _) = _
        rw [ite_eq_right hle]
      have hrun : Run e.fetch s (loopTrace m a e (k + 1)) f := by
        rw [hlt_eq]
        rw [show e.base + 12#64 = s.rip from hrip.symm, show e.base + 15#64 = s1.rip from hs1_rip.symm,
          show e.base + 17#64 = s2.rip from hs2_rip.symm, show e.base + 21#64 = s3.rip from hs3_rip.symm,
          show e.base + 23#64 = s4.rip from hs4_rip.symm, show e.base + 27#64 = s5.rip from hs5_rip.symm]
        exact .step hlive hf8 (hs1_eq ▸ .step hs1_live hf11 (hs2_eq ▸ .step hs2_live hf13
          (hs3_eq ▸ .step hs3_live hf17 (hs4_eq ▸ .step hs4_live hf19
            (hs5_eq ▸ .step hs5_live hf23 (hs6_eq ▸ hrun_rec))))))
      have hcls : closes 0 (loopTrace m a e (k + 1)) = true := by
        rw [hlt_eq]
        simp only [List.cons_append, List.nil_append, closes, isReturn, isCall,
          i8, i11, i13, i17, i19, i23, Bool.false_eq_true, ↓reduceIte]
        exact hcls_rec
      have hobs_eq : observe s ((loopTrace m a e (k + 1)).map Prod.snd) =
          [(s, i8), (s1, i11), (s2, i13), (s3, i17), (s4, i19), (s5, i23)] ++
            observe s6 ((loopTrace m a e k).map Prod.snd) := by
        rw [hlt_eq]
        rw [List.map_append, List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_cons,
          List.map_cons, List.map_nil, List.cons_append, List.cons_append, List.cons_append,
          List.cons_append, List.cons_append, List.cons_append, List.nil_append,
          observe_cons, ← hs1_eq, observe_cons, ← hs2_eq, observe_cons, ← hs3_eq,
          observe_cons, ← hs4_eq, observe_cons, ← hs5_eq, observe_cons, ← hs6_eq]
        rfl
      have hacc19 : accessOf i19 s4 = [] := by simp [accessOf, dataAccesses, i19, operandAccess]
      have hacc23 : accessOf i23 s5 = [] := by simp [accessOf, dataAccesses, i23]
      have hr_pre : dataBytes e false [(s, i8), (s1, i11), (s2, i13), (s3, i17), (s4, i19), (s5, i23)] =
          filtAddr e ⟨false, addr (a.schedule + 16 * (k + 1)), 8⟩ := by
        rw [dataBytes_cons_single, dataBytes_single_nil _ _ _ _ hacc8,
          dataBytes_cons_single, dataBytes_single_nil _ _ _ _ hacc11,
          dataBytes_cons_single, dataBytes_single_eq _ _ _ _ _ hacc13 rfl,
          dataBytes_cons_single, dataBytes_single_nil _ _ _ _ hacc17,
          dataBytes_cons_single, dataBytes_single_nil _ _ _ _ hacc19,
          dataBytes_single_nil _ _ _ _ hacc23]
        simp
      have hw_pre : dataBytes e true [(s, i8), (s1, i11), (s2, i13), (s3, i17), (s4, i19), (s5, i23)] = [] := by
        rw [dataBytes_cons_single, dataBytes_single_nil _ _ _ _ hacc8,
          dataBytes_cons_single, dataBytes_single_nil _ _ _ _ hacc11,
          dataBytes_cons_single, dataBytes_single_ne _ _ _ _ _ hacc13 (by simp),
          dataBytes_cons_single, dataBytes_single_nil _ _ _ _ hacc17,
          dataBytes_cons_single, dataBytes_single_nil _ _ _ _ hacc19,
          dataBytes_single_nil _ _ _ _ hacc23]
        rfl
      have hc_pre : calls e [(s, i8), (s1, i11), (s2, i13), (s3, i17), (s4, i19), (s5, i23)] = [] :=
        calls_eq_nil_of_no_call e _ (fun p hp => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
          · rfl
          · rfl
          · rfl
          · rfl
          · rfl
          · rfl)
      refine ⟨f, hrun, hcls, hf_live, hf_df, hf_rax, hf_rsp, hf_cs, hf_rip, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [select, hle] using hf_mem
      · rw [hobs_eq, dataBytes_append, hr_pre, hobs_r]
        have hl_eq : loopReads m a e (k + 1) =
            filtAddr e ⟨false, addr (a.schedule + 16 * (k + 1)), 8⟩ ++ loopReads m a e k := by
          rw [loopReads, ite_eq_right hle]
        rw [hl_eq]
      · rw [hobs_eq, dataBytes_append, hw_pre, List.nil_append, hobs_w]
      · rw [hobs_eq, calls_append, hc_pre, hobs_c]; rfl
      · rw [hobs_eq]
        intro p hp; rw [List.mem_append] at hp
        rcases hp with hp | hp
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
          · exact hrsp
          · exact hs1_rsp
          · exact hs2_rsp
          · exact hs3_rsp
          · exact hs4_rsp
          · exact hs5_rsp
        · exact hobs_sp p hp
      · rw [hobs_eq]
        simp [accessList, List.flatMap_append, hacc8, hacc11, hacc13, hacc17, hacc19, hacc23,
          loopAccesses, hle, ← hobs_raw]


end Lantern.Proofs.X86_64.lantern_app_fork
