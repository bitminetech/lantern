import LanternProofs.X86_64.lantern_merkle_add.Loop
import LanternProofs.X86_64.lantern_merkle_add.Trace

/-!
The even branch copies the frontier node and calls short SHA with separate buffers.
-/
namespace Lantern.Proofs.X86_64.lantern_merkle_add

open X86
open Lantern.Models.X86_64
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Reference
open Lantern.Reference.MerkleAdd


private abbrev i3d : Instr := ⟨.mov .q (.reg .rax) (.reg .r12), 3⟩
private abbrev i40 : Instr := ⟨.shift .shl .q (.reg .rax) (.imm8 5#8), 4⟩
private abbrev i44 : Instr := ⟨.lea .q .rax { base := some .rbx, index := some .rax, scale := .s1, disp := 8#64 }, 5⟩
private abbrev i49 : Instr := ⟨.lea .q .rcx { base := some .rsp, disp := 0x20#64 }, 5⟩
private abbrev i60 : Instr := ⟨.lea .q .rdi { base := some .rsp, disp := 0x20#64 }, 5⟩
private abbrev i65 : Instr := ⟨.lea .q .rsi { base := some .rsp, disp := 0x80#64 }, 8⟩
private abbrev i6a : Instr := ⟨.lea .q .rdx { base := some .rsp, disp := 0x60#64 }, 5⟩
private abbrev i6f (disp : Val) : Instr := ⟨.call (.rel disp), 5⟩

set_option maxHeartbeats 2500000 in
theorem runEvenToHash
    (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : HasLinkedCode e)
    (hadm : Lantern.Proofs.X86_64.Contract.Admissible (argsList a)
      (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = 864)
    (branch : Vector Root MERKLE_DEPTH) (size level rem : Nat) (node : Root) (s : Cpu)
    (hls : LoopState e m a branch size level rem node s)
    (heven : size % 2 = 0) :
    let rspFrame := e.cpu.regs.get .rsp - 200#64
    let shaShortBase := e.base
    ∃ sPreCall sCall trPre,
      Run e.fetch s trPre sPreCall ∧
      e.fetch sPreCall = some (i6f (shortDisp e)) ∧
      sCall = X86.step (i6f (shortDisp e)) sPreCall ∧
      sPreCall.ms = none ∧
      sPreCall.rip = caller e + 0x81#64 ∧
      sPreCall.regs.get .rsp = rspFrame ∧
      sCall.ms = none ∧
      sCall.rip = shaShortBase ∧
      sCall.regs.get .rsp = rspFrame - 8#64 ∧
      sCall.flags.df = false ∧
      sCall.regs.get .rdi = addr (rspFrame.toNat + 32) ∧
      sCall.regs.get .rsi = addr (rspFrame.toNat + 128) ∧
      sCall.regs.get .rdx = addr (rspFrame.toNat + 96) ∧
      sCall.mem.readSize .q (rspFrame - 8#64) = caller e + 0x86#64 ∧
      (∀ g, g ≠ .rsp → g ≠ .rax → g ≠ .rcx → g ≠ .rdi → g ≠ .rsi → g ≠ .rdx →
        sCall.regs.get g = s.regs.get g) ∧
      bytesLoaded (linkedBytes (shortDisp e)) (caller e) sCall.mem ∧
      bytesLoaded (lantern_sha256_short.linkedBytes (cryptoDisp e)) shaShortBase sCall.mem ∧
      Crypto.X86_64.ImageLoaded (crypto e) sCall.mem ∧
      (∀ p, ¬Within (rspFrame.toNat + 32) 32 p → ¬Within (rspFrame.toNat - 8) 8 p →
        sCall.mem.read p = s.mem.read p) ∧
      HoldsRoot sCall.mem.read (rspFrame.toNat + 32) branch[level]! ∧
      HoldsRoot sCall.mem.read (rspFrame.toNat + 64) node ∧
      trPre.length = 13 ∧
      (∀ p ∈ trPre, isCall p.2 = false ∧ isReturn p.2 = false) ∧
      (∀ x ∈ observe s (trPre.map Prod.snd),
        (e.cpu.regs.get .rsp).toNat - 200 ≤ (x.1.regs.get .rsp).toNat ∧
          (x.1.regs.get .rsp).toNat ≤ (e.cpu.regs.get .rsp).toNat) ∧
      fnDataBytes e false (observe s (trPre.map Prod.snd)) =
        ([⟨false, addr (a.tree + 8 + 32 * level), 16⟩,
          ⟨false, addr (a.tree + 8 + 32 * level + 16), 16⟩].flatMap DataAccess.addresses).filter
          (fun p => !(decide (Lantern.Proofs.X86_64.Contract.stack e p)) &&
            !(decide (Lantern.Proofs.X86_64.Contract.code e p))) ∧
      fnDataBytes e true (observe s (trPre.map Prod.snd)) = [] ∧
      calls e (observe s (trPre.map Prod.snd)) = [] := by
  intro rspFrame shaShortBase
  let rsp0 := e.cpu.regs.get .rsp
  have hrsp0_def : rsp0 = e.cpu.regs.get .rsp := rfl
  have placed := hfix.placed
  have order := hfix.cryptoAfterCaller
  have cryptoNat : (crypto e).toNat = e.base.toNat + (e.textSize - 1200) :=
    addr_add_eq e.base (e.textSize - 1200) (by omega)
  have shortLength : (lantern_sha256_short.linkedBytes (cryptoDisp e)).size = 69 := Array.size_ofFn
  have hstkFits := hadm.stackFits
  rw [hbound, ← hrsp0_def] at hstkFits
  have hstkSub := stack_sub_range hstkFits hrsp0_def.symm hbound
  have hrsp_ge : 856 ≤ rsp0.toNat := by omega
  have hrsp_le : rsp0.toNat ≤ 2 ^ 64 - 8 := by omega
  have hrspF_nat : rspFrame.toNat = rsp0.toNat - 200 := addr_sub_eq rsp0 200 (by omega)
  have hstk_L : ∀ p, Within (rspFrame.toNat + 32) 64 p → Lantern.Proofs.X86_64.Contract.stack e p := by
    intro p hw; unfold Within at hw; rw [hrspF_nat] at hw; exact hstkSub p ⟨by omega, by omega⟩
  have hstk_sub656 : ∀ p, Within (rspFrame.toNat - 656) 656 p → Lantern.Proofs.X86_64.Contract.stack e p := by
    intro p hw; unfold Within at hw; rw [hrspF_nat] at hw; exact hstkSub p ⟨by omega, by omega⟩
  have hlv40 : level < 40 := by have := hls.rem_pos; have := hls.level_rem; unfold MERKLE_DEPTH at *; omega
  have htree_tb : a.tree + 1288 ≤ 2 ^ 64 := hent.2.1
  have hsrc_fit : Fits (a.tree + 8 + 32 * level) 32 := by unfold Fits; omega
  have hdst_fit : Fits (rspFrame.toNat + 32) 32 := by unfold Fits; omega
  have ⟨hc_caller, hc_sha, hc_crypto⟩ := codeRanges e hfix
  -- Step 1: test $1, %rbp (0x43)
  have hf0 : e.fetch s = some i34 := by
    exact callerFetch hfix s 0x43 i34 hls.loadCaller hls.rip rfl (by decide) (by decide)
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = X86.step i34 s := ⟨_, rfl⟩
  have ⟨hlive1, hrip1, hrg1, hmem1, _, hdf1, hzf1⟩ := hs1_eq ▸ step_test_q_imm1 .rbp hls.live
  have hs1_rip : s1.rip = caller e + 0x4a#64 := by rw [hrip1, hls.rip, BitVec.add_assoc]; rfl
  have hs1_zf : s1.flags.zf = true := by
    rw [hzf1, hls.rbp]
    have hand : ((BitVec.ofNat 64 size &&& 1#64) == 0#64) = true := by
      rw [beq_iff_eq]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hls.size_lt,
        show (1#64 : Val).toNat = 1 from rfl, Nat.and_one_is_mod, show (0#64 : Val).toNat = 0 from rfl]
      omega
    exact hand
  -- Step 2: jne 0xb0 (0x4a, NOT taken -> 0x4c)
  have hf1 : e.fetch s1 = some i3b := by
    exact callerFetch hfix s1 0x4a i3b (hmem1 ▸ hls.loadCaller) hs1_rip rfl (by decide) (by decide)
  have hcan1 : Cc.eval .ne s1.flags = true → canonical (s1.rip + 2#64 + 0x64#64) = true := by
    intro hne; simp [Cc.eval, hs1_zf] at hne
  obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = X86.step i3b s1 := ⟨_, rfl⟩
  have ⟨hlive2, hrip2, hrg2, hmem2, hfl2, _⟩ := hs2_eq ▸ step_jcc_inst .ne 0x64#64 hlive1 hcan1
  have hs2_rip : s2.rip = caller e + 0x4c#64 := by
    have hne : Cc.eval .ne s1.flags = false := by simp [Cc.eval, hs1_zf]
    rw [hrip2, hne]; simp only [Bool.false_eq_true, ↓reduceIte, hs1_rip, BitVec.add_assoc]; rfl
  have hs2_regs : s2.regs = s.regs := by rw [hrg2, hrg1]
  have hs2_mem : s2.mem = s.mem := by rw [hmem2, hmem1]
  have hs2_df : s2.flags.df = false := by rw [hfl2, hdf1, hls.df]
  -- Step 3: mov %r12, %rax (0x4c)
  have hf2 : e.fetch s2 = some i3d := by
    exact callerFetch hfix s2 0x4c i3d (hs2_mem ▸ hls.loadCaller) hs2_rip rfl (by decide) (by decide)
  obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = X86.step i3d s2 := ⟨_, rfl⟩
  have ⟨hlive3, hrip3, hrax3, hrg3, hmem3, hfl3, _⟩ := hs3_eq ▸ step_mov_rr_q .rax .r12 hlive2
  have hs3_rip : s3.rip = caller e + 0x4f#64 := by rw [hrip3, hs2_rip, BitVec.add_assoc]; rfl
  -- Step 4: shl $5, %rax (0x4f)
  have hf3 : e.fetch s3 = some i40 := by
    exact callerFetch hfix s3 0x4f i40 (hmem3 ▸ hs2_mem ▸ hls.loadCaller) hs3_rip rfl (by decide) (by decide)
  obtain ⟨s4, hs4_eq⟩ : ∃ s4, s4 = X86.step i40 s3 := ⟨_, rfl⟩
  have ⟨hlive4, hrip4, hrax4, hrg4, hmem4, hfl4, _⟩ := hs4_eq ▸ step_shl_5 .rax hlive3
  have hs4_rip : s4.rip = caller e + 0x53#64 := by rw [hrip4, hs3_rip, BitVec.add_assoc]; rfl
  have hs4_rax : s4.regs.get .rax = BitVec.ofNat 64 (32 * level) := by
    rw [hrax4, hrax3, hs2_regs, hls.r12]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
    omega
  -- Step 5: lea 8(%rbx,%rax,1), %rax (0x53)
  have hf4 : e.fetch s4 = some i44 := by
    exact callerFetch hfix s4 0x53 i44 (hmem4 ▸ hmem3 ▸ hs2_mem ▸ hls.loadCaller) hs4_rip rfl (by decide) (by decide)
  obtain ⟨s5, hs5_eq⟩ : ∃ s5, s5 = X86.step i44 s4 := ⟨_, rfl⟩
  have ⟨hlive5, hrip5, hrax5, hrg5, hmem5, hfl5, _⟩ :=
    hs5_eq ▸ step_lea_q .rax { base := some .rbx, index := some .rax, scale := .s1, disp := 8#64 } hlive4 rfl
  have hs5_rip : s5.rip = caller e + 0x58#64 := by rw [hrip5, hs4_rip, BitVec.add_assoc]; rfl
  have hs5_rax : s5.regs.get .rax = addr (a.tree + 8 + 32 * level) := by
    rw [hrax5]
    have hrbx4 : s4.regs.get .rbx = addr a.tree := by
      rw [hrg4 .rbx (by decide), hrg3 .rbx (by decide), hs2_regs, hls.rbx]
    simp only [Ea.addr, Ea.offset, Bool.false_eq_true, ↓reduceIte, hrbx4, hs4_rax, Scale.toVal,
      addr, BitVec.ofNat_add]
    bv_omega
  -- Step 6: lea 0x20(%rsp), %rcx (0x58)
  have hf5 : e.fetch s5 = some i49 := by
    exact callerFetch hfix s5 0x58 i49
      (hmem5 ▸ hmem4 ▸ hmem3 ▸ hs2_mem ▸ hls.loadCaller) hs5_rip rfl (by decide) (by decide)
  obtain ⟨s6, hs6_eq⟩ : ∃ s6, s6 = X86.step i49 s5 := ⟨_, rfl⟩
  have ⟨hlive6, hrip6, hrcx6, hrg6, hmem6, hfl6, _⟩ :=
    hs6_eq ▸ step_lea_q .rcx { base := some .rsp, disp := 0x20#64 } hlive5 rfl
  have hs6_rip : s6.rip = caller e + 0x5d#64 := by rw [hrip6, hs5_rip, BitVec.add_assoc]; rfl
  have hs6_rsp : s6.regs.get .rsp = rspFrame := by
    rw [hrg6 .rsp (by decide), hrg5 .rsp (by decide), hrg4 .rsp (by decide), hrg3 .rsp (by decide),
      hs2_regs, hls.rsp]
  have hs6_rax : s6.regs.get .rax = addr (a.tree + 8 + 32 * level) := by
    rw [hrg6 .rax (by decide), hs5_rax]
  have hs6_rcx : s6.regs.get .rcx = addr (rspFrame.toNat + 32) := by
    rw [hrcx6]
    have hrsp5 : s5.regs.get .rsp = rspFrame := by
      rw [hrg5 .rsp (by decide), hrg4 .rsp (by decide), hrg3 .rsp (by decide), hs2_regs, hls.rsp]
    simp only [Ea.addr, Ea.offset, Bool.false_eq_true, ↓reduceIte, hrsp5]
    apply BitVec.eq_of_toNat_eq; simp [addr, BitVec.toNat_add, BitVec.toNat_ofNat, hrspF_nat]
  have hs6_mem : s6.mem = s.mem := by rw [hmem6, hmem5, hmem4, hmem3, hs2_mem]
  have hs6_df : s6.flags.df = false := by rw [hfl6, hfl5, hfl4, hfl3, hs2_df]
  -- Steps 7-10: COPY32 %rcx, %rax (0x5d..0x6f)
  have hdst_away : Apart (rspFrame.toNat + 32) 32 (caller e).toNat 231 := by
    by_cases hle : (caller e).toNat + 231 ≤ rspFrame.toNat + 32
    · exact Or.inr hle
    · apply Or.inl; by_contra hlt
      simp only [not_le] at hlt
      have hmax_lt1 : max (rspFrame.toNat + 32) (caller e).toNat < rspFrame.toNat + 64 := by omega
      have hmax_lt2 : max (rspFrame.toNat + 32) (caller e).toNat < (caller e).toNat + 231 := by omega
      have hmax_nat : (addr (max (rspFrame.toNat + 32) (caller e).toNat)).toNat = max (rspFrame.toNat + 32) (caller e).toNat := by
        simp only [addr, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      exact (hadm.stackApart _ (hstkSub _ (by rw [hmax_nat]; omega))).1
        (hc_caller _ (by unfold Within; rw [hmax_nat]; omega))
  obtain ⟨s10, trCopy, hrunCopy, hlive10, hs10_rip, hs10_regs, hs10_fl, hs10_copy, hs10_pres,
      hloadCaller10, hlenCopy, hncCopy, hrspCopy, hrdCopy, hwrCopy⟩ :=
    runCopy32 e hfix s6 0x5d .rax .rcx (a.tree + 8 + 32 * level) (rspFrame.toNat + 32)
      hs6_rax hs6_rcx hsrc_fit hdst_fit hlive6 hs6_rip (hs6_mem ▸ hls.loadCaller)
      (by decide) rfl rfl rfl rfl hdst_away
  have hs10_rip' : s10.rip = caller e + 0x6f#64 := by simpa using hs10_rip
  have hs10_rsp : s10.regs.get .rsp = rspFrame := by rw [hs10_regs]; exact hs6_rsp
  have hs10_df : s10.flags.df = false := by rw [hs10_fl]; exact hs6_df
  -- Step 11: lea 0x20(%rsp), %rdi (0x6f)
  have hf10 : e.fetch s10 = some i60 := by
    exact callerFetch hfix s10 0x6f i60 hloadCaller10 hs10_rip' rfl (by decide) (by decide)
  obtain ⟨s11, hs11_eq⟩ : ∃ s11, s11 = X86.step i60 s10 := ⟨_, rfl⟩
  have ⟨hlive11, hrip11, hrdi11, hrg11, hmem11, hfl11, _⟩ :=
    hs11_eq ▸ step_lea_q .rdi { base := some .rsp, disp := 0x20#64 } hlive10 rfl
  have hs11_rip : s11.rip = caller e + 0x74#64 := by rw [hrip11, hs10_rip', BitVec.add_assoc]; rfl
  have hs11_rdi : s11.regs.get .rdi = addr (rspFrame.toNat + 32) := by
    rw [hrdi11]; simp only [Ea.addr, Ea.offset, Bool.false_eq_true, ↓reduceIte, hs10_rsp]
    apply BitVec.eq_of_toNat_eq; simp [addr, BitVec.toNat_add, BitVec.toNat_ofNat, hrspF_nat]
  have hs11_rsp : s11.regs.get .rsp = rspFrame := by rw [hrg11 .rsp (by decide), hs10_rsp]
  -- Step 12: lea 0x80(%rsp), %rsi (0x74)
  have hf11 : e.fetch s11 = some i65 := by
    exact callerFetch hfix s11 0x74 i65 (hmem11 ▸ hloadCaller10) hs11_rip rfl (by decide) (by decide)
  obtain ⟨s12, hs12_eq⟩ : ∃ s12, s12 = X86.step i65 s11 := ⟨_, rfl⟩
  have ⟨hlive12, hrip12, hrsi12, hrg12, hmem12, hfl12, _⟩ := hs12_eq ▸ step_lea_q .rsi { base := some .rsp, disp := 0x80#64 } hlive11 rfl
  have hs12_rip : s12.rip = caller e + 0x7c#64 := by rw [hrip12, hs11_rip, BitVec.add_assoc]; rfl
  have hs12_rsi : s12.regs.get .rsi = addr (rspFrame.toNat + 128) := by
    rw [hrsi12]
    simp only [Ea.addr, Ea.offset, Bool.false_eq_true, ↓reduceIte, hs11_rsp]
    apply BitVec.eq_of_toNat_eq
    simp [addr, BitVec.toNat_add, BitVec.toNat_ofNat, hrspF_nat]
  have hs12_rsp : s12.regs.get .rsp = rspFrame := by rw [hrg12 .rsp (by decide), hs11_rsp]
  -- Step 13: lea 0x60(%rsp), %rdx (0x7c)
  have hf12 : e.fetch s12 = some i6a := by
    exact callerFetch hfix s12 0x7c i6a (hmem12 ▸ hmem11 ▸ hloadCaller10) hs12_rip rfl (by decide) (by decide)
  obtain ⟨s13, hs13_eq⟩ : ∃ s13, s13 = X86.step i6a s12 := ⟨_, rfl⟩
  have ⟨hlive13, hrip13, hrdx13, hrg13, hmem13, hfl13, _⟩ :=
    hs13_eq ▸ step_lea_q .rdx { base := some .rsp, disp := 0x60#64 } hlive12 rfl
  have hs13_rip : s13.rip = caller e + 0x81#64 := by rw [hrip13, hs12_rip, BitVec.add_assoc]; rfl
  have hs13_rdx : s13.regs.get .rdx = addr (rspFrame.toNat + 96) := by
    rw [hrdx13]; simp only [Ea.addr, Ea.offset, Bool.false_eq_true, ↓reduceIte, hs12_rsp]
    apply BitVec.eq_of_toNat_eq; simp [addr, BitVec.toNat_add, BitVec.toNat_ofNat, hrspF_nat]
  have hs13_rsp : s13.regs.get .rsp = rspFrame := by rw [hrg13 .rsp (by decide), hs12_rsp]
  have hs13_mem : s13.mem = s10.mem := by rw [hmem13, hmem12, hmem11]
  have hs13_loadCaller : bytesLoaded (linkedBytes (shortDisp e)) (caller e) s13.mem := hs13_mem ▸ hloadCaller10
  have hs13_df : s13.flags.df = false := by rw [hfl13, hfl12, hfl11, hs10_df]
  -- Step 14: call short SHA (0x81)
  have hf13 : e.fetch s13 = some (i6f (shortDisp e)) := by
    exact callerFetch hfix s13 0x81 (i6f (shortDisp e)) hs13_loadCaller hs13_rip rfl (by change 129 + 5 ≤ 231; decide) (by decide)
  have hs13_shaLoad : bytesLoaded (lantern_sha256_short.linkedBytes (cryptoDisp e)) shaShortBase s13.mem := by
    apply bytesLoaded_preserved (fun p hp => ?_) hls.loadSha
    rw [shortLength] at hp
    have hns : ¬Within (rspFrame.toNat + 32) 32 p := fun hw =>
      (hadm.stackApart p (hstkSub p (by unfold Within at hw; omega))).1 (hc_sha p hp)
    rw [hs13_mem, hs10_pres p hns, hs6_mem]
  have hcan_call : canonical e.base = true := by
    have h0 := (hs13_shaLoad.2 ⟨0, by rw [shortLength]; decide⟩).1
    simpa [shaShortBase, BitVec.add_zero] using h0
  obtain ⟨sCall, hsCall_eq⟩ : ∃ sCall, sCall = X86.step (i6f (shortDisp e)) s13 := ⟨_, rfl⟩
  have ⟨hliveCall, hsCall_rip, hrspCall, hrgCall, hmemCall, hflCall⟩ :=
    hsCall_eq ▸ stepCall hs13_rip hlive13 hcan_call
  have hsCall_rsp : sCall.regs.get .rsp = rspFrame - 8#64 := by rw [hrspCall, hs13_rsp]
  have hsCall_rsp_nat : (sCall.regs.get .rsp).toNat = rspFrame.toNat - 8 := by
    rw [hsCall_rsp, addr_sub_eq rspFrame 8 (by omega)]
  have hsp8_eq : s13.regs.get .rsp - 8#64 = addr (rspFrame.toNat - 8) := by
    apply BitVec.eq_of_toNat_eq; rw [hs13_rsp, addr_sub_eq rspFrame 8 (by omega)]
    simp [addr, BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt (by omega)).symm
  have hsp8_fit : Fits (rspFrame.toNat - 8) 8 := by unfold Fits; omega
  have hsCall_ret : sCall.mem.readSize .q (rspFrame - 8#64) = caller e + 0x86#64 := by
    rw [hmemCall, ← hs13_rsp, readSize_q_writeSize_q s13.mem _ _ (by rw [hs13_rsp, addr_sub_eq rspFrame 8 (by omega)]; unfold Fits; omega)]
  have hsCall_pres : ∀ p, ¬Within (rspFrame.toNat + 32) 32 p → ¬Within (rspFrame.toNat - 8) 8 p →
      sCall.mem.read p = s.mem.read p := by
    intro p hn1 hn2
    rw [hmemCall, show s13.regs.get .rsp - 8#64 = addr (rspFrame.toNat - 8) from hsp8_eq]
    rw [writeMem_q_unchanged s13.mem (rspFrame.toNat - 8) _ hsp8_fit p hn2, hs13_mem, hs10_pres p hn1, hs6_mem]
  have hsCall_loadCaller : bytesLoaded (linkedBytes (shortDisp e)) (caller e) sCall.mem := by
    apply bytesLoaded_preserved (fun p hp => hsCall_pres p ?_ ?_) hls.loadCaller
    · rw [linkedBytes_size] at hp
      intro hw; exact (hadm.stackApart p (hstkSub p (by unfold Within at hw; omega))).1 (hc_caller p hp)
    · rw [linkedBytes_size] at hp
      intro hw; exact (hadm.stackApart p (hstkSub p (by unfold Within at hw; omega))).1 (hc_caller p hp)
  have hsCall_loadSha : bytesLoaded (lantern_sha256_short.linkedBytes (cryptoDisp e)) shaShortBase sCall.mem := by
    apply bytesLoaded_preserved (fun p hp => hsCall_pres p ?_ ?_) hls.loadSha
    · rw [shortLength] at hp
      intro hw; exact (hadm.stackApart p (hstkSub p (by unfold Within at hw; omega))).1 (hc_sha p hp)
    · rw [shortLength] at hp
      intro hw; exact (hadm.stackApart p (hstkSub p (by unfold Within at hw; omega))).1 (hc_sha p hp)
  have hsCall_loadCrypto : Crypto.X86_64.ImageLoaded (crypto e) sCall.mem := by
    apply shaLoaded_preserved (fun p hp => hsCall_pres p ?_ ?_) (by rw [cryptoNat]; omega) hls.loadCrypto
    · intro hw; exact (hadm.stackApart p (hstkSub p (by unfold Within at hw; omega))).1 (hc_crypto p hp)
    · intro hw; exact (hadm.stackApart p (hstkSub p (by unfold Within at hw; omega))).1 (hc_crypto p hp)
  have hsCall_L0 : HoldsRoot sCall.mem.read (rspFrame.toNat + 32) branch[level]! := by
    rw [getElem!_pos _ _ (by unfold MERKLE_DEPTH; exact hlv40)]
    intro k
    have hk : k.val < 32 := by have := k.isLt; simpa [ByteArray.size] using this
    have hn2 : ¬Within (rspFrame.toNat - 8) 8 (addr (rspFrame.toNat + 32 + k.val)) := by
      unfold Within addr; simp only [BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; omega
    have h1 : sCall.mem.read (addr (rspFrame.toNat + 32 + k.val)) = s10.mem.read (addr (rspFrame.toNat + 32 + k.val)) := by
      rw [hmemCall, show s13.regs.get .rsp - 8#64 = addr (rspFrame.toNat - 8) from hsp8_eq]
      rw [writeMem_q_unchanged s13.mem (rspFrame.toNat - 8) _ hsp8_fit _ hn2, hs13_mem]
    have hbyte : byteAt sCall.mem.read (rspFrame.toNat + 32 + k.val) = byteAt s.mem.read (a.tree + 8 + 32 * level + k.val) := by
      unfold byteAt; rw [h1, hs10_copy k.val hk, hs6_mem]
    exact hbyte.trans (hls.branchOk ⟨level, hlv40⟩ k)
  have hsCall_L1 : HoldsRoot sCall.mem.read (rspFrame.toNat + 64) node := by
    apply holdsRoot_congr (m₁ := s.mem.read) _ hls.nodeOk
    intro i hi
    have hnat : (addr (rspFrame.toNat + 64 + i)).toNat = rspFrame.toNat + 64 + i := by
      simp only [addr, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    exact (hsCall_pres _ (by unfold Within; rw [hnat]; omega) (by unfold Within; rw [hnat]; omega)).symm
  have hsCall_rdi : sCall.regs.get .rdi = addr (rspFrame.toNat + 32) := by
    rw [hrgCall .rdi (by decide), hrg13 .rdi (by decide), hrg12 .rdi (by decide), hs11_rdi]
  have hsCall_rsi : sCall.regs.get .rsi = addr (rspFrame.toNat + 128) := by
    rw [hrgCall .rsi (by decide), hrg13 .rsi (by decide), hs12_rsi]
  have hsCall_rdx : sCall.regs.get .rdx = addr (rspFrame.toNat + 96) := by
    rw [hrgCall .rdx (by decide), hs13_rdx]
  let trA : List (Val × Instr) :=
    [(s.rip, i34), (s1.rip, i3b), (s2.rip, i3d), (s3.rip, i40), (s4.rip, i44), (s5.rip, i49)]
  let trB : List (Val × Instr) := [(s10.rip, i60), (s11.rip, i65), (s12.rip, i6a)]
  let trPre := trA ++ trCopy ++ trB
  have hrunA : Run e.fetch s trA s6 :=
    .step hls.live hf0 (hs1_eq ▸ .step hlive1 hf1 (hs2_eq ▸ .step hlive2 hf2
      (hs3_eq ▸ .step hlive3 hf3 (hs4_eq ▸ .step hlive4 hf4 (hs5_eq ▸ .step hlive5 hf5 (hs6_eq ▸ .nil s6))))))
  have hrunB : Models.X86_64.Run e.fetch s10 trB s13 :=
    .step hlive10 hf10 (hs11_eq ▸ .step hlive11 hf11 (hs12_eq ▸ .step hlive12 hf12 (hs13_eq ▸ .nil s13)))
  have hrunPre : Models.X86_64.Run e.fetch s trPre s13 := by
    dsimp only [trPre]; rw [List.append_assoc]; exact Run.append hrunA (Run.append hrunCopy hrunB)
  have hnc_A : ∀ p ∈ trA, isCall p.2 = false ∧ isReturn p.2 = false := fun p hp => by
    simp only [trA, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  have hnc_B : ∀ p ∈ trB, isCall p.2 = false ∧ isReturn p.2 = false := fun p hp => by
    simp only [trB, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  have hncPre : ∀ p ∈ trPre, isCall p.2 = false ∧ isReturn p.2 = false := fun p hp => by
    dsimp only [trPre] at hp
    rcases List.mem_append.mp hp with h1 | h2
    · rcases List.mem_append.mp h1 with ha | hcp
      · exact hnc_A p ha
      · exact ⟨(hncCopy p hcp).1, (hncCopy p hcp).2⟩
    · exact hnc_B p h2
  have hobsA : observe s (trA.map Prod.snd) =
      [(s, i34), (s1, i3b), (s2, i3d), (s3, i40), (s4, i44), (s5, i49)] := by
    simp only [trA, List.map_cons, List.map_nil, observe, ← hs1_eq, ← hs2_eq, ← hs3_eq, ← hs4_eq, ← hs5_eq]
  have hobsB : observe s10 (trB.map Prod.snd) =
      [(s10, i60), (s11, i65), (s12, i6a)] := by
    simp only [trB, List.map_cons, List.map_nil, observe, ← hs11_eq, ← hs12_eq]
  have hobsPre : observe s (trPre.map Prod.snd) =
      observe s (trA.map Prod.snd) ++ observe s6 (trCopy.map Prod.snd) ++ observe s10 (trB.map Prod.snd) := by
    dsimp only [trPre]
    rw [List.append_assoc, List.map_append, List.map_append, observe_append, run_foldl_eq hrunA,
      observe_append, run_foldl_eq hrunCopy, ← List.append_assoc]
  have ha_rd0 : fnDataBytes e false (observe s (trA.map Prod.snd)) = [] := by
    rw [hobsA]; simp [fnDataBytes, fnAccessList, fnAccessOf, fnDataAccesses, dataAccesses, i34, i3b, i3d, i40, i44, i49, operandAccess]
  have ha_wr0 : fnDataBytes e true (observe s (trA.map Prod.snd)) = [] := by
    rw [hobsA]; simp [fnDataBytes, fnAccessList, fnAccessOf, fnDataAccesses, dataAccesses, i34, i3b, i3d, i40, i44, i49, operandAccess]
  have hb_rd0 : fnDataBytes e false (observe s10 (trB.map Prod.snd)) = [] := by
    rw [hobsB]; simp [fnDataBytes, fnAccessList, fnAccessOf, fnDataAccesses, dataAccesses, i60, i65, i6a, operandAccess]
  have hb_wr0 : fnDataBytes e true (observe s10 (trB.map Prod.snd)) = [] := by
    rw [hobsB]; simp [fnDataBytes, fnAccessList, fnAccessOf, fnDataAccesses, dataAccesses, i60, i65, i6a, operandAccess]
  have hcopy_wr0 : fnDataBytes e true (observe s6 (trCopy.map Prod.snd)) = [] := by
    rw [hwrCopy, List.filter_eq_nil_iff]
    intro p hp
    simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with ⟨da, rfl | rfl, hpa⟩
    · have hw := dataAccess_addresses_within (by unfold Fits; simp only [addr, BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; omega) hpa
      have hstk := hstkSub p (by unfold Within at hw; simp only [addr, BitVec.toNat_ofNat] at hw; rw [Nat.mod_eq_of_lt (by omega)] at hw; omega)
      simp [hstk]
    · have hw := dataAccess_addresses_within (by unfold Fits; simp only [addr, BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; omega) hpa
      have hstk := hstkSub p (by unfold Within at hw; simp only [addr, BitVec.toNat_ofNat] at hw; rw [Nat.mod_eq_of_lt (by omega)] at hw; omega)
      simp [hstk]
  refine ⟨s13, sCall, trPre, hrunPre, hf13, hsCall_eq, hlive13, hs13_rip, hs13_rsp,
    hliveCall, hsCall_rip, hsCall_rsp, by rw [hflCall, hs13_df], hsCall_rdi, hsCall_rsi, hsCall_rdx,
    hsCall_ret, ?_, hsCall_loadCaller, hsCall_loadSha, hsCall_loadCrypto, hsCall_pres,
    hsCall_L0, hsCall_L1, by simp [trPre, trA, trB, hlenCopy], hncPre, ?_, ?_, ?_, ?_⟩
  · intro g hrsp hrax hrcx hrdi hrsi hrdx
    rw [hrgCall g hrsp, hrg13 g hrdx, hrg12 g hrsi, hrg11 g hrdi, hs10_regs,
      hrg6 g hrcx, hrg5 g hrax, hrg4 g hrax, hrg3 g hrax, hs2_regs]
  · intro x hx
    rw [hobsPre] at hx
    simp only [List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · rw [hobsA] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hls.rsp, hrspF_nat, ← hrsp0_def]; omega
      · rw [hrg1, hls.rsp, hrspF_nat, ← hrsp0_def]; omega
      · rw [hs2_regs, hls.rsp, hrspF_nat, ← hrsp0_def]; omega
      · rw [hrg3 .rsp (by decide), hs2_regs, hls.rsp, hrspF_nat, ← hrsp0_def]; omega
      · rw [hrg4 .rsp (by decide), hrg3 .rsp (by decide), hs2_regs, hls.rsp, hrspF_nat, ← hrsp0_def]; omega
      · rw [hrg5 .rsp (by decide), hrg4 .rsp (by decide), hrg3 .rsp (by decide), hs2_regs, hls.rsp, hrspF_nat, ← hrsp0_def]; omega
    · rw [hrspCopy x hx, hs6_rsp, hrspF_nat, ← hrsp0_def]; omega
    · rw [hobsB] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · rw [hs10_rsp, hrspF_nat, ← hrsp0_def]; omega
      · rw [hs11_rsp, hrspF_nat, ← hrsp0_def]; omega
      · rw [hs12_rsp, hrspF_nat, ← hrsp0_def]; omega
  · rw [hobsPre, fnDataBytes_append, fnDataBytes_append, ha_rd0, List.nil_append, hrdCopy, hb_rd0, List.append_nil]
  · rw [hobsPre, fnDataBytes_append, fnDataBytes_append, ha_wr0, hcopy_wr0, hb_wr0]; rfl
  · rw [hobsPre, calls_append, calls_append]
    rw [show calls e (observe s (trA.map Prod.snd)) = [] from by
      rw [hobsA]; exact calls_eq_nil_of_no_call e _ (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)]
    rw [show calls e (observe s6 (trCopy.map Prod.snd)) = [] from by
      apply calls_eq_nil_of_no_call; intro x hx
      have := observe_mem_snd hx
      simp only [List.mem_map] at this; rcases this with ⟨p, hp, hpeq⟩
      rw [← hpeq]; exact (hncCopy p hp).1]
    rw [show calls e (observe s10 (trB.map Prod.snd)) = [] from by
      rw [hobsB]; exact calls_eq_nil_of_no_call e _ (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> rfl)]
    rfl



/-- The wrapper's downward-growing stack ends immediately before the caller's frame. -/
theorem shortStackRange (e : Env) (s : Cpu) (frame : Val)
    (sp : s.regs.get .rsp = frame - 8#64) (bottom : 656 ≤ frame.toNat)
    (_top : frame.toNat < 2 ^ 64) (p : Val) (inside : stack (shortEnv e s) p) :
    Within (frame.toNat - 656) 656 p := by
  let low := frame - 656#64
  have lowNat : low.toNat = frame.toNat - 656 := addr_sub_eq frame 656 (by omega)
  have lowEq : s.regs.get .rsp + 8 - BitVec.ofNat 64 656 = low := by
    rw [sp]; dsimp only [low]; bv_omega
  change (p - (s.regs.get .rsp + 8 - BitVec.ofNat 64 656)).toNat < 656 at inside
  rw [lowEq] at inside
  have pEq : p = low + (p - low) := by bv_omega
  have noWrap : low.toNat + (p - low).toNat < 2 ^ 64 := by omega
  have pNat : p.toNat = low.toNat + (p - low).toNat := by
    have h := congrArg BitVec.toNat pEq
    rwa [BitVec.toNat_add, Nat.mod_eq_of_lt noWrap] at h
  unfold Within
  omega

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2500000 in
/-- The pointer ABI, frame bounds, memory permissions, and separation required by
short SHA follow from the caller's frame and the concrete call transition. -/
theorem shortAdmissible (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (adm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = 864) (s : Cpu)
    (live : s.ms = none) (pc : s.rip = e.base)
    (sp : s.regs.get .rsp = (e.cpu.regs.get .rsp - 200#64) - 8#64)
    (df : s.flags.df = false)
    (loadedCaller : bytesLoaded (linkedBytes (shortDisp e)) (caller e) s.mem)
    (loadedShort : bytesLoaded (lantern_sha256_short.linkedBytes (cryptoDisp e)) e.base s.mem)
    (loadedCrypto : Crypto.X86_64.ImageLoaded (crypto e) s.mem)
    (ret : s.mem.readSize .q (s.regs.get .rsp) = caller e + 0x86#64)
    (rdi : s.regs.get .rdi = addr ((e.cpu.regs.get .rsp - 200#64).toNat + 32))
    (rsi : s.regs.get .rsi = addr ((e.cpu.regs.get .rsp - 200#64).toNat + 128))
    (rdx : s.regs.get .rdx = addr ((e.cpu.regs.get .rsp - 200#64).toNat + 96))
    (lengthWord : u64At s.mem.read ((e.cpu.regs.get .rsp - 200#64).toNat + 128) = 64) :
    let args := shortArgs (e.cpu.regs.get .rsp - 200#64)
    Lantern.Reference.Sha256Short.entry s.mem.read args ∧
      Admissible (Lantern.Reference.Sha256Short.argsList args)
        (Lantern.Reference.Sha256Short.spec.readable s.mem.read args)
        (Lantern.Reference.Sha256Short.spec.writable s.mem.read args) (shortEnv e s) s.mem.read := by
  let callerSP := e.cpu.regs.get .rsp
  let frame := callerSP - 200#64
  let args := shortArgs frame
  change Lantern.Reference.Sha256Short.entry s.mem.read args ∧ _
  have fits := adm.stackFits
  rw [hbound] at fits
  change 864 ≤ callerSP.toNat + 8 ∧ callerSP.toNat + 8 ≤ 2 ^ 64 at fits
  have callerAligned := adm.aligned
  change callerSP.toNat % 16 = 8 at callerAligned
  have frameNat : frame.toNat = callerSP.toNat - 200 := addr_sub_eq callerSP 200 (by omega)
  have shortSP : (s.regs.get .rsp).toNat = frame.toNat - 8 := by
    rw [sp]
    exact addr_sub_eq frame 8 (by omega)
  have rangeInOuter := stack_sub_range (rsp0 := callerSP) (e := e) fits rfl hbound
  have rangeForRead (p : Val) (rd : Lantern.Reference.Sha256Short.readable s.mem.read args p) :
      frame.toNat ≤ p.toNat ∧ p.toNat < frame.toNat + 136 := by
    unfold Lantern.Reference.Sha256Short.readable at rd
    dsimp only [args, shortArgs, Lantern.Reference.Sha256Short.Args.byteCount] at rd
    rw [lengthWord] at rd
    unfold Within at rd
    omega
  have rangeForWrite (p : Val) (wr : Lantern.Reference.Sha256Short.writable s.mem.read args p) :
      frame.toNat ≤ p.toNat ∧ p.toNat < frame.toNat + 136 := by
    unfold Lantern.Reference.Sha256Short.writable at wr
    dsimp only [args, shortArgs] at wr
    unfold Within at wr
    omega
  have localPerm (p : Val) (range : frame.toNat ≤ p.toNat ∧ p.toNat < frame.toNat + 136) :
      e.authority.readable p ∧ e.authority.writable p :=
    adm.stackPerm p (rangeInOuter p (by omega))
  refine ⟨shortEntry frame s.mem.read (by omega) (by omega) lengthWord, {
    valid := trivial
    loaded := ⟨loadedShort, loadedCrypto⟩
    live := live
    pc := ?_
    memory := fun _ => rfl
    argCount := by change 3 ≤ 6; decide
    argFit := ?_
    argValues := ?_
    direction := df
    aligned := ?_
    stackFits := ?_
    returnCanonical := ?_
    stackApart := ?_
    dataApart := ?_
    codePerm := adm.codePerm
    stackPerm := ?_
    readPerm := fun p hp => (localPerm p (rangeForRead p hp)).1
    writePerm := fun p hp => localPerm p (rangeForWrite p hp) }⟩
  · change s.rip = e.base + 0#64
    rw [BitVec.add_zero]; exact pc
  · intro x hx
    change x ∈ [frame.toNat + 32, frame.toNat + 128, frame.toNat + 96] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> omega
  · intro i hi
    change i < 3 at hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · exact rdi
    · exact rsi
    · exact rdx
  · change (s.regs.get .rsp).toNat % 16 = 8
    rw [shortSP]; omega
  · change 656 ≤ (s.regs.get .rsp).toNat + 8 ∧ (s.regs.get .rsp).toNat + 8 ≤ 2 ^ 64
    rw [shortSP]; omega
  · change canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
    rw [ret]
    exact (loadedCaller.2 ⟨0x86, by rw [linkedBytes_size]; decide⟩).1
  · intro p hp
    have range := shortStackRange e s frame sp (by omega) (by omega) p hp
    unfold Within at range
    have outer := rangeInOuter p (by omega)
    refine ⟨(adm.stackApart p outer).1, ?_, ?_⟩
    · intro h
      change Lantern.Reference.Sha256Short.readable s.mem.read args p at h
      have := rangeForRead p h
      omega
    · intro h
      change Lantern.Reference.Sha256Short.writable s.mem.read args p at h
      have := rangeForWrite p h
      omega
  · intro p hp
    have range := rangeForWrite p hp
    exact (adm.stackApart p (rangeInOuter p (by omega))).1
  · intro p hp
    have range := shortStackRange e s frame sp (by omega) (by omega) p hp
    unfold Within at range
    exact adm.stackPerm p (rangeInOuter p (by omega))


theorem closesPlain {t rest : List (Val × Instr)}
    (plain : ∀ p ∈ t, isCall p.2 = false ∧ isReturn p.2 = false) :
    closes 0 (t ++ rest) = closes 0 rest := by
  induction t with
  | nil => rfl
  | cons h t ih =>
    have head := plain h (List.mem_cons_self ..)
    simp only [List.cons_append, closes, head.1, head.2, Bool.false_eq_true, ↓reduceIte]
    exact ih (fun p pMem => plain p (List.mem_cons_of_mem _ pMem))

private theorem closesNested {t rest : List (Val × Instr)} {d : Nat}
    (closed : closes d t = true) : closes (d + 1) (t ++ rest) = closes 0 rest := by
  induction t generalizing d with
  | nil => simp [closes] at closed
  | cons h t ih =>
    simp only [List.cons_append, closes] at closed ⊢
    by_cases ret : isReturn h.2 = true
    · simp only [ret, ↓reduceIte] at closed ⊢
      cases d with
      | zero =>
        cases t with
        | nil => rfl
        | cons _ _ => simp at closed
      | succ d => exact ih closed
    · simp only [ret, Bool.false_eq_true, ↓reduceIte] at closed ⊢
      by_cases call : isCall h.2 = true
      · simp only [call, ↓reduceIte] at closed ⊢
        exact ih (d := d + 1) closed
      · simp only [call, Bool.false_eq_true, ↓reduceIte] at closed ⊢
        exact ih closed

def frontierBytes (e : Env) (a : Args) (level : Nat) (write : Bool) : List Val :=
  ([⟨write, addr (a.tree + 8 + 32 * level), 16⟩,
    ⟨write, addr (a.tree + 8 + 32 * level + 16), 16⟩].flatMap DataAccess.addresses).filter
      (visible e)

structure DigestReplay (e : Env) (m : Lantern.Reference.Memory) (a : Args) (level : Nat) (s f : Cpu) (digest : Root)
    (trace : List (Val × Instr)) : Prop where
  run : Run e.fetch s trace f
  balanced : ∀ tail, closes 0 (trace ++ tail) = closes 0 tail
  live : f.ms = none
  rip : f.rip = caller e + 0x86#64
  rsp : f.regs.get .rsp = e.cpu.regs.get .rsp - 200#64
  direction : f.flags.df = false
  saved : ∀ g ∈ sysvCalleeSaved, f.regs.get g = s.regs.get g
  digestWritten : HoldsRoot f.mem.read ((e.cpu.regs.get .rsp - 200#64).toNat + 96) digest
  preserved : ∀ p,
    ¬Within ((e.cpu.regs.get .rsp - 200#64).toNat + 32) 32 p →
    ¬Within ((e.cpu.regs.get .rsp - 200#64).toNat + 96) 32 p →
    ¬Within ((e.cpu.regs.get .rsp - 200#64).toNat - 656) 656 p →
    f.mem.read p = s.mem.read p
  steps : trace.length = 14 + 64 + 17 + Crypto.X86_64.callSteps 64
  observed : TraceSafe e m a (observe s (trace.map Prod.snd)) ∧
    fnDataBytes e false (observe s (trace.map Prod.snd)) = frontierBytes e a level false ∧
    fnDataBytes e true (observe s (trace.map Prod.snd)) = [] ∧
    Contract.calls e (observe s (trace.map Prod.snd)) = ["lantern_sha256_short", "crypto_sha256"]

set_option maxHeartbeats 3000000 in
/-- Execute the real even path through the verified SHA return and recover the
EthLib hash of the two frontier nodes from the disjoint digest buffer. -/
theorem runEvenToDigest (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (entry : spec.entry m a) (hfix : HasLinkedCode e)
    (adm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = 864)
    (branch : Vector Root MERKLE_DEPTH) (size level rem : Nat) (node : Root) (s : Cpu)
    (inv : LoopState e m a branch size level rem node s) (even : size % 2 = 0) :
    ∃ f tr, DigestReplay e m a level s f (EthLib.Consensus.DepositMerkleTree.hashPair branch[level]! node) tr := by
  obtain ⟨pre, call, preTrace, runPre, fetchCall, step, livePre, prePC, preSP, liveCall, pcCall, spCall,
    direction, argBytes, argLength, argDigest, savedReturn, kept, loadedCaller, loadedShort,
    loadedCrypto, unchanged, left, right, lenPre, plainPre, preStack, preReads, preWrites, preCalls⟩ :=
    runEvenToHash e m a entry hfix adm hbound branch size level rem node s inv even
  let frame := e.cpu.regs.get .rsp - 200#64
  let args := shortArgs frame
  have fits := adm.stackFits
  rw [hbound] at fits
  have frameNat : frame.toNat = (e.cpu.regs.get .rsp).toNat - 200 :=
    addr_sub_eq _ 200 (by omega)
  have lenCall : u64At call.mem.read (frame.toNat + 128) = 64 := by
    have lenBefore := inv.lengthOk
    change u64At s.mem.read (frame.toNat + 128) = 64 at lenBefore
    have fit : Fits (frame.toNat + 128) 8 := by unfold Fits; omega
    have sameCount : call.mem.readSize .q (addr (frame.toNat + 128)) =
        s.mem.readSize .q (addr (frame.toNat + 128)) := by
      apply readSize_q_congr
        (by unfold Fits addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
      intro j hj
      rw [addr_add_nat _ _ (by omega)]
      let p := addr (frame.toNat + 128 + j)
      have pNat : p.toNat = frame.toNat + 128 + j := by
        unfold p addr
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have awayPair : ¬Within (frame.toNat + 32) 32 p := by
        unfold Within; rw [pNat]; omega
      have awayReturn : ¬Within (frame.toNat - 8) 8 p := by
        unfold Within; rw [pNat]; omega
      exact unchanged p awayPair awayReturn
    rw [readSize_q_eq_ofNat_u64At call.mem call.mem.read _ (fun _ => rfl) fit,
      readSize_q_eq_ofNat_u64At s.mem s.mem.read _ (fun _ => rfl) fit, lenBefore] at sameCount
    have bound := u64At_lt call.mem.read (frame.toNat + 128)
    have sameNat := congrArg BitVec.toNat sameCount
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound] at sameNat
    exact sameNat
  have returnSlot : call.mem.readSize .q (call.regs.get .rsp) = caller e + 0x86#64 := by
    rw [spCall]; exact savedReturn
  obtain ⟨shaEntry, shaAdm⟩ :=
    shortAdmissible e m a adm hbound call liveCall pcCall spCall direction loadedCaller loadedShort
      loadedCrypto returnSlot argBytes argLength argDigest lenCall
  obtain ⟨f, shaTrace, runSha, executedSha, closedSha, live, post, returned, exactShaCalls, exactShaSteps⟩ :=
    runShort hfix call call.mem.read args shaEntry returnSlot shaAdm
  let trace := preTrace ++ (pre.rip, i6f (shortDisp e)) :: shaTrace
  have ran : Run e.fetch s trace f := Run.append runPre (.step livePre fetchCall (step ▸ runSha))
  refine ⟨f, trace, ⟨ran, ?_, live, returned.1.trans returnSlot, ?_, returned.2.2.2, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro tail
    dsimp only [trace]
    rw [List.append_assoc, closesPlain plainPre]
    simp only [List.cons_append, closes, show isReturn (i6f (shortDisp e)) = false from rfl,
      show isCall (i6f (shortDisp e)) = true from rfl, Bool.false_eq_true, ↓reduceIte]
    exact closesNested (d := 0) closedSha
  · have h := returned.2.1
    change f.regs.get .rsp = call.regs.get .rsp + 8#64 at h
    rw [h, spCall]
    bv_omega
  · intro g hg
    have h := returned.2.2.1 g hg
    change f.regs.get g = call.regs.get g at h
    have distinct : g ≠ .rsp ∧ g ≠ .rax ∧ g ≠ .rcx ∧ g ≠ .rdi ∧ g ≠ .rsi ∧ g ≠ .rdx := by
      simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact h.trans (kept g distinct.1 distinct.2.1 distinct.2.2.1 distinct.2.2.2.1
      distinct.2.2.2.2.1 distinct.2.2.2.2.2)
  · have dig := post.result.2
    change HoldsBytes f.mem.read (frame.toNat + 96)
      (Lantern.Reference.Sha256Short.sha256Digest call.mem.read args) at dig
    exact holdsRoot_of_sha256Short call.mem.read (frame.toNat + 32) (frame.toNat + 128)
      (frame.toNat + 96) branch[level]! node lenCall left right f.mem.read dig
  · intro p awayPair awayDigest awaySha
    have awayStack : ¬stack (shortEnv e call) p :=
      fun h => awaySha (shortStackRange e call frame spCall (by omega) (by omega) p h)
    have preserve := post.unchanged p awayDigest (fun h => h) awayStack
    exact preserve.trans (unchanged p awayPair (by
      intro h; apply awaySha; unfold Within at h ⊢; omega))
  · have bound := exactShaSteps
    change shaTrace.length = lantern_sha256_short.stepBound call.mem.read args at bound
    unfold lantern_sha256_short.stepBound Lantern.Reference.Sha256Short.Args.byteCount at bound
    change shaTrace.length = u64At call.mem.read (frame.toNat + 128) + 17 +
      Crypto.X86_64.callSteps (u64At call.mem.read (frame.toNat + 128)) at bound
    rw [lenCall] at bound
    simp only [trace, List.length_append, List.length_cons, lenPre]
    omega

  · have outerStack := stack_sub_range (e := e) fits rfl hbound
    have nestedStack (p : Val) (inside : stack (shortEnv e call) p) : stack e p := by
      have h := shortStackRange e call frame spCall (by omega) (by omega) p inside
      change Within (frame.toNat - 656) 656 p at h
      unfold Within at h
      rw [frameNat] at h
      exact outerStack p ⟨by omega, by omega⟩
    have payload (p : Val) (h : Lantern.Reference.Sha256Short.readable call.mem.read args p) :
        stack e p := by
      change Within (frame.toNat + 32) (u64At call.mem.read (frame.toNat + 128)) p ∨
        Within (frame.toNat + 128) 8 p at h
      rw [lenCall] at h
      unfold Within at h
      rw [frameNat] at h
      exact outerStack p ⟨by rcases h with h | h <;> omega, by rcases h with h | h <;> omega⟩
    have digest (p : Val) (h : Lantern.Reference.Sha256Short.writable call.mem.read args p) :
        stack e p := by
      change Within (frame.toNat + 96) 32 p at h
      unfold Within at h
      rw [frameNat] at h
      exact outerStack p ⟨by omega, by omega⟩
    let obs := observe call (shaTrace.map Prod.snd)
    have shaRead : fnDataBytes e false obs = [] := by
      apply shortOuterData e executedSha false nestedStack
      intro p hp
      rcases post.reads p hp with h | h | false
      · exact payload p h
      · exact digest p h
      · exact False.elim false
    have shaWrite : fnDataBytes e true obs = [] := by
      apply shortOuterData e executedSha true nestedStack
      intro p hp
      rcases post.writes p hp with h | false
      · exact digest p h
      · exact False.elim false
    have shaSafe : TraceSafe e m a obs := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [shaRead]; simp
      · rw [shaWrite]; simp
      · intro c hc
        have name := post.calls c hc
        simpa [Lantern.Reference.Sha256Short.spec, MerkleAdd.spec] using
          (show c ∈ ["lantern_sha256_short", "crypto_sha256"] from
            List.mem_cons_of_mem _ name)
      · intro x hx
        have seen := (obsStackLePeak (shortEnv e call) obs x hx).trans post.stack
        change (call.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 656 at seen
        have eq : e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp =
            (call.regs.get .rsp + 8 - x.1.regs.get .rsp) + 208#64 := by
          rw [spCall]
          bv_omega
        rw [eq, BitVec.toNat_add, show (208#64 : Val).toNat = 208 from rfl, Nat.mod_eq_of_lt (by omega)]
        omega
    have callRead : fnDataBytes e false [(pre, i6f (shortDisp e))] = [] := by
      apply fnDataBytes_eq_nil_of_filtered
      intro x hx da hd hw
      simp only [List.mem_singleton] at hx
      subst x
      simp only [fnAccessOf, fnDataAccesses, dataAccesses, Option.getD_some,
        List.mem_singleton] at hd
      subst da
      cases hw
    have callWrite : fnDataBytes e true [(pre, i6f (shortDisp e))] = [] := by
      apply fnDataBytes_eq_nil_of_filtered
      intro x hx da hd hw p hp
      simp only [List.mem_singleton] at hx
      subst x
      simp only [fnAccessOf, fnDataAccesses, dataAccesses, Option.getD_some,
        List.mem_singleton] at hd
      subst da
      have hn : (pre.regs.get .rsp - 8#64).toNat = frame.toNat - 8 := by
        rw [preSP]
        exact addr_sub_eq frame 8 (by omega)
      have location : Fits (pre.regs.get .rsp - 8#64).toNat 8 := by
        unfold Fits
        rw [hn]
        omega
      have onStack : Within (pre.regs.get .rsp - 8#64).toNat 8 p :=
        dataAccess_addresses_within location hp
      unfold Within at onStack
      rw [hn, frameNat] at onStack
      exact Or.inl (outerStack p ⟨by omega, by omega⟩)
    have callNameEq : calls e [(pre, i6f (shortDisp e))] = ["lantern_sha256_short"] := by
      have target : pre.rip + 5#64 + shortDisp e = e.base := by
        rw [prePC, BitVec.add_assoc (caller e) _ _, show 0x81#64 + 5#64 = 0x86#64 from rfl,
          shortTarget]
      simp only [calls, List.filterMap_cons, List.filterMap_nil, callName, i6f]
      rw [target, hfix.shortName]
    have callSafe : TraceSafe e m a [(pre, i6f (shortDisp e))] := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [callRead]; simp
      · rw [callWrite]; simp
      · intro c hc
        rw [callNameEq, List.mem_singleton] at hc
        subst c
        exact List.mem_cons_self ..
      · intro x hx
        rw [List.mem_singleton] at hx
        subst x
        rw [preSP]
        exact localStackDepth _ _ fits.2 (by rw [frameNat]) (by rw [frameNat]; omega)
    have preSafe : TraceSafe e m a (observe s (preTrace.map Prod.snd)) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro p hp
        rw [preReads] at hp
        simp only [List.mem_filter, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
          or_false] at hp
        have levelFits : level < MERKLE_DEPTH := by have := inv.level_rem; have := inv.rem_pos; omega
        have fit := entry.2.1
        unfold Fits at fit
        rcases hp with ⟨⟨da, rfl | rfl, hpa⟩, _⟩
        all_goals
          have stackWidth := dataAccess_addresses_within
            (by unfold Fits addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold TREE_BYTES at fit; omega)]; unfold TREE_BYTES at fit; omega) hpa
          apply Or.inl
          unfold Within addr at stackWidth
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold TREE_BYTES at fit; omega)] at stackWidth
          unfold Within TREE_BYTES at *
          omega
      · rw [preWrites]; simp
      · rw [preCalls]; simp
      · intro x hx
        obtain ⟨lo, hi⟩ := preStack x hx
        exact localStackDepth _ _ fits.2 lo hi
    have afterCall : observe pre (((pre.rip, i6f (shortDisp e)) :: shaTrace).map Prod.snd) =
        [(pre, i6f (shortDisp e))] ++ obs := by
      simp only [List.map_cons, observe, ← step, List.singleton_append, obs]
    have allObserved : observe s (trace.map Prod.snd) =
        observe s (preTrace.map Prod.snd) ++ ([(pre, i6f (shortDisp e))] ++ obs) := by
      dsimp only [trace]
      rw [List.map_append, observe_append, run_foldl_eq runPre, afterCall]
    rw [allObserved]
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact preSafe.append (callSafe.append shaSafe)
    · rw [fnDataBytes_append, fnDataBytes_append, preReads, callRead, shaRead]
      simp only [List.append_nil, frontierBytes]
      rfl
    · rw [fnDataBytes_append, fnDataBytes_append, preWrites, callWrite, shaWrite]
      rfl
    · have shaNames : calls e obs = ["crypto_sha256"] := exactShaCalls
      rw [calls_append, calls_append, preCalls, callNameEq, shaNames]
      rfl

end Lantern.Proofs.X86_64.lantern_merkle_add
