import LanternProofs.X86_64.lantern_app_fork.Steps

namespace Lantern.Proofs.X86_64.lantern_app_fork

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.AppFork Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

noncomputable def filtAddr (e : Contract.Env) (acc : DataAccess) : List Val :=
  (DataAccess.addresses acc).filter fun p =>
    !(decide (Contract.stack e p)) && !(decide (Contract.code e p))

theorem dataBytes_cons_single (e : Contract.Env) (w : Bool) (s : Cpu) (i : Instr)
    (l : List (Cpu × Instr)) :
    dataBytes e w ((s, i) :: l) = dataBytes e w [(s, i)] ++ dataBytes e w l :=
  dataBytes_append e w [(s, i)] l

theorem dataBytes_single_nil (e : Contract.Env) (w : Bool) (s : Cpu) (i : Instr)
    (h : accessOf i s = []) :
    dataBytes e w [(s, i)] = [] := by
  simp [dataBytes, accessList, h]

theorem dataBytes_single_eq (e : Contract.Env) (w : Bool) (s : Cpu) (i : Instr)
    (acc : DataAccess) (h : accessOf i s = [acc]) (hw : acc.write = w) :
    dataBytes e w [(s, i)] = filtAddr e acc := by
  simp [dataBytes, accessList, h, hw, filtAddr]

theorem dataBytes_single_ne (e : Contract.Env) (w : Bool) (s : Cpu) (i : Instr)
    (acc : DataAccess) (h : accessOf i s = [acc]) (hw : acc.write ≠ w) :
    dataBytes e w [(s, i)] = [] := by
  simp [dataBytes, accessList, h, hw]


private theorem mem_write_preserves_loaded {bs : ByteArray} {base : Val} {mem : Mem}
    {out : Nat} (hfit : Fits out 8) (hload : bytesLoaded bs base mem)
    (hapart : ∀ p, Within out 8 p → ¬((p - base).toNat < bs.size)) (value : Val) :
    bytesLoaded bs base (mem.writeSize .q (addr out) value) := by
  refine ⟨hload.1, ?_⟩
  intro i
  refine ⟨(hload.2 i).1, ?_⟩
  have hi := i.isLt
  rw [writeSize_q_unchanged _ _ _ hfit, (hload.2 i).2]
  intro hw
  have h := hapart (base + addr i) hw
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by have h := hload.1; omega : i.val < 2 ^ 64)] at h
  exact h hi

private theorem saved_ne (g : GPR) (h : g ∈ sysvCalleeSaved) :
    g ≠ .rax ∧ g ≠ .rcx ∧ g ≠ .rsp := by
  simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def epilogueTrace (e : Contract.Env) : List (Val × Instr) :=
  [(e.base + 29#64, i29), (e.base + 33#64, i32), (e.base + 36#64, i34), (e.base + 38#64, i36)]

def returnAccesses (e : Env) (a : Args) : List DataAccess :=
  [⟨true, addr a.out, 8⟩, ⟨false, e.cpu.regs.get .rsp, 8⟩]

theorem eval_epilogue (e : Contract.Env) {m : Lantern.Reference.Memory} (a : Args)
    (s : Cpu) (k : Nat) (hk : k ≤ 7)
    (hload : bytesLoaded (presetBytes a.preset) e.base s.mem)
    (hfetch : e.fetch = fetchAt (presetBytes a.preset) (instrAt a.preset) e.base)
    (hlive : s.ms = none) (hrip : s.rip = e.base + 29#64) (hdf : s.flags.df = false)
    (hrcx : s.regs.get .rcx = addr (16 * k))
    (hrdx : s.regs.get .rdx = addr a.out) (hrsp : s.regs.get .rsp = e.cpu.regs.get .rsp)
    (hsaved : ∀ g ∈ sysvCalleeSaved, s.regs.get g = e.cpu.regs.get g)
    (hmem_eq : s.mem = e.cpu.mem)
    (hent : spec.entry m a)
    (hapart_out : ∀ q, Within a.out 8 q → ¬((q - e.base).toNat < e.textSize))
    (hts : e.textSize = 39) (hbound : e.bound = 8)
    (hretApart : ∀ j < 8, ¬Within a.out 8 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j))
    (hretCan : canonical (e.cpu.mem.readSize .q (e.cpu.regs.get .rsp)) = true) :
    ∃ f, Run e.fetch s (epilogueTrace e) f ∧ closes 0 (epilogueTrace e) = true ∧
      f.ms = none ∧ f.flags.df = false ∧ f.regs.get .rax = 0#64 ∧
      f.regs.get .rsp = e.cpu.regs.get .rsp + 8#64 ∧
      (∀ g ∈ sysvCalleeSaved, f.regs.get g = e.cpu.regs.get g) ∧
      f.rip = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) ∧
      f.mem = e.cpu.mem.writeSize .q (addr a.out) (addr k) ∧
      dataBytes e false (observe s ((epilogueTrace e).map Prod.snd)) =
        [] ∧
      dataBytes e true (observe s ((epilogueTrace e).map Prod.snd)) =
        filtAddr e ⟨true, addr a.out, 8⟩ ∧
      calls e (observe s ((epilogueTrace e).map Prod.snd)) = [] ∧
      (∀ p ∈ observe s ((epilogueTrace e).map Prod.snd), p.1.regs.get .rsp = e.cpu.regs.get .rsp) ∧
      accessList (observe s ((epilogueTrace e).map Prod.snd)) = returnAccesses e a := by
  have hsz := presetBytes_size a.preset
  have hfit_o : Fits a.out 8 := hent.outFits
  have hf29 : e.fetch s = some i29 := by
    rw [hfetch]
    exact fetchAt_of_loaded _ _ _ s 29 i29 hload hrip rfl (by rw [hsz]; decide)
  obtain ⟨s1, hs1_eq⟩ : ∃ s1 : Cpu, s1 = X86.step i29 s := ⟨_, rfl⟩
  have hst1 := step_shift s hlive .rcx 4 (by decide)
  change let t := X86.step i29 s; _ at hst1
  rw [← hs1_eq] at hst1
  obtain ⟨hs1_live, hs1_mem, hs1_rip0, hs1_df, hs1_rcx0, hs1_regs⟩ := hst1
  have hs1_rip : s1.rip = e.base + 33#64 := by
    rw [hs1_rip0, hrip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs1_rcx : s1.regs.get .rcx = addr k := by
    rw [hs1_rcx0, hrcx]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 16 * k < 2 ^ 64), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
    omega
  have hs1_rdx : s1.regs.get .rdx = addr a.out := by rw [hs1_regs .rdx (by decide), hrdx]
  have hs1_rsp : s1.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs1_regs .rsp (by decide), hrsp]
  have hs1_cs : ∀ g ∈ sysvCalleeSaved, s1.regs.get g = e.cpu.regs.get g := fun g hg => by
    rw [hs1_regs g (by simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)]
    exact hsaved g hg

  -- +0x21: mov %rcx, (%rdx)
  have hf32 : e.fetch s1 = some i32 := by
    rw [hfetch]
    exact fetchAt_of_loaded _ _ _ s1 33 i32 (by rw [hs1_mem]; exact hload) hs1_rip rfl
      (by rw [hsz]; decide)
  obtain ⟨s2, hs2_eq⟩ : ∃ s2 : Cpu, s2 = X86.step i32 s1 := ⟨_, rfl⟩
  have hst2 := step_i32 s1 hs1_live
  rw [← hs2_eq] at hst2
  obtain ⟨hs2_live, hs2_mem0, hs2_rip0, hs2_df, hs2_regs⟩ := hst2
  have hs2_rip : s2.rip = e.base + 36#64 := by
    rw [hs2_rip0, hs1_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs2_mem : s2.mem = e.cpu.mem.writeSize .q (addr a.out) (addr k) := by
    rw [hs2_mem0, hs1_rdx, hs1_rcx, hs1_mem, hmem_eq]
  have hload2 : bytesLoaded (presetBytes a.preset) e.base s2.mem := by
    rw [hs2_mem]
    have hload0 : bytesLoaded (presetBytes a.preset) e.base e.cpu.mem := by
      rw [← hmem_eq]; exact hload
    exact mem_write_preserves_loaded hfit_o hload0
      (fun q hq => by rw [hsz, ← hts]; exact hapart_out q hq) _
  have hs2_rsp : s2.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs2_regs, hs1_rsp]
  have hs2_cs : ∀ g ∈ sysvCalleeSaved, s2.regs.get g = e.cpu.regs.get g := fun g hg => by
    rw [hs2_regs, hs1_cs g hg]

  -- +0x24: xor %eax, %eax
  have hf34 : e.fetch s2 = some i34 := by
    rw [hfetch]
    exact fetchAt_of_loaded _ _ _ s2 36 i34 hload2 hs2_rip rfl (by rw [hsz]; decide)
  obtain ⟨s3, hs3_eq⟩ : ∃ s3 : Cpu, s3 = X86.step i34 s2 := ⟨_, rfl⟩
  have hst3 := step_i34 s2 hs2_live
  rw [← hs3_eq] at hst3
  obtain ⟨hs3_live, hs3_mem, hs3_rip0, hs3_df, hs3_rax, hs3_regs⟩ := hst3
  have hs3_rip : s3.rip = e.base + 38#64 := by
    rw [hs3_rip0, hs2_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs3_rsp : s3.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [hs3_regs .rsp (by decide), hs2_rsp]
  have hs3_cs : ∀ g ∈ sysvCalleeSaved, s3.regs.get g = e.cpu.regs.get g := fun g hg => by
    rw [hs3_regs g (by simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)]
    exact hs2_cs g hg

  -- +0x26: ret
  have hret_slot_eq : s3.mem.readSize .q (s3.regs.get .rsp) =
      e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [hs3_mem, hs2_mem, hs3_rsp]
    change (e.cpu.mem.writeSize .q (addr a.out) (addr k)).readN
        (e.cpu.regs.get .rsp) 8 = e.cpu.mem.readN (e.cpu.regs.get .rsp) 8
    apply Mem.readN_congr
    intro j hj
    exact writeSize_q_unchanged _ _ _ hfit_o _ (hretApart j hj)
  have hs3_can : canonical (s3.mem.readSize .q (s3.regs.get .rsp)) = true := by
    rw [hret_slot_eq]; exact hretCan
  have hf36 : e.fetch s3 = some i36 := by
    rw [hfetch]
    exact fetchAt_of_loaded _ _ _ s3 38 i36 (hs3_mem ▸ hload2) hs3_rip rfl (by rw [hsz]; decide)
  obtain ⟨f, hf_eq⟩ : ∃ f : Cpu, f = X86.step i36 s3 := ⟨_, rfl⟩
  have hstf := step_i36 s3 hs3_live hs3_can
  rw [← hf_eq] at hstf
  obtain ⟨hf_live, hf_mem, hf_rip, hf_df, hf_rsp, hf_regs⟩ := hstf

  have hrun : Run e.fetch s [(s.rip, i29), (s1.rip, i32), (s2.rip, i34), (s3.rip, i36)] f :=
    .step hlive hf29
      (hs1_eq ▸ .step hs1_live hf32
        (hs2_eq ▸ .step hs2_live hf34
          (hs3_eq ▸ .step hs3_live hf36 (hf_eq ▸ .nil f))))
  have htr_eq : [(s.rip, i29), (s1.rip, i32), (s2.rip, i34), (s3.rip, i36)] = epilogueTrace e := by
    simp only [epilogueTrace, hrip, hs1_rip, hs2_rip, hs3_rip]

  have hobs : observe s ((epilogueTrace e).map Prod.snd) =
      [(s, i29), (s1, i32), (s2, i34), (s3, i36)] := by
    unfold epilogueTrace
    simp only [List.map_cons, List.map_nil, observe_cons, observe_nil, ← hs1_eq, ← hs2_eq, ← hs3_eq]
  have hacc29 : accessOf i29 s = [] := by
    simp [accessOf, dataAccesses, i29, shift, operandAccess]
  have hacc32 : accessOf i32 s1 = [⟨true, addr a.out, 8⟩] := by
    simp [accessOf, dataAccesses, i32, operandAccess, Ea.addr, Ea.offset, hs1_rdx, Size.bytes]
  have hacc34 : accessOf i34 s2 = [] := by
    simp [accessOf, dataAccesses, i34, operandAccess]
  have hret_filt := ret_accesses_filtered e s3 i36 rfl (by rw [hbound]; decide)
    (by rw [hbound]; decide) hs3_rsp

  have hr29 := dataBytes_single_nil e false s i29 hacc29
  have hr32 := dataBytes_single_ne e false s1 i32 ⟨true, addr a.out, 8⟩ hacc32 (by simp)
  have hr34 := dataBytes_single_nil e false s2 i34 hacc34
  have hw29 := dataBytes_single_nil e true s i29 hacc29
  have hw32 := dataBytes_single_eq e true s1 i32 ⟨true, addr a.out, 8⟩ hacc32 rfl
  have hw34 := dataBytes_single_nil e true s2 i34 hacc34

  refine ⟨f, htr_eq ▸ hrun, ?_, hf_live, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [epilogueTrace, closes, isReturn, isCall, i29, shift, i32, i34, i36]
  · rw [hf_df, hs3_df, hs2_df, hs1_df, hdf]
  · rw [hf_regs .rax (by decide), hs3_rax]
  · rw [hf_rsp, hs3_rsp]
  · intro g hg
    have hg' : g ≠ .rsp := by
      simp [sysvCalleeSaved] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hf_regs g hg', hs3_cs g hg]
  · rw [hf_rip, hret_slot_eq]
  · rw [hf_mem, hs3_mem, hs2_mem]
  · have hr36 : dataBytes e false [(s3, i36)] = [] := by
      unfold dataBytes accessList; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact hret_filt.1
    rw [hobs, dataBytes_cons_single, hr29, dataBytes_cons_single, hr32, dataBytes_cons_single, hr34, hr36]
    simp
  · have hw36 : dataBytes e true [(s3, i36)] = [] := by
      unfold dataBytes accessList; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact hret_filt.2
    rw [hobs, dataBytes_cons_single, hw29, dataBytes_cons_single, hw32, dataBytes_cons_single, hw34, hw36]
    simp
  · rw [hobs]
    exact calls_eq_nil_of_no_call e _ (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> rfl)
  · rw [hobs]
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> assumption

  · rw [hobs]
    have hacc36 : accessOf i36 s3 = [⟨false, e.cpu.regs.get .rsp, 8⟩] := by
      simp [accessOf, dataAccesses, i36, hs3_rsp]
    simp [accessList, hacc29, hacc32, hacc34, returnAccesses, hacc36]


end Lantern.Proofs.X86_64.lantern_app_fork
