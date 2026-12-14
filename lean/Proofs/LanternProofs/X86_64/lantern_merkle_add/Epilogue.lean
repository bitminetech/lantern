import LanternProofs.X86_64.lantern_merkle_add.Linked
import LanternReference.MerkleAdd

/-!
Return-tail replay for the Merkle-add frame. The common status instruction
precedes the first instruction handled here.
-/
namespace Lantern.Proofs.X86_64.lantern_merkle_add

open X86
open Lantern.Models.X86_64
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Reference
open Lantern.Reference.MerkleAdd

def fnDataAccesses (i : Instr) (s : Cpu) : Option (List DataAccess) :=
  let nr := s.rip + BitVec.ofNat 64 i.len
  match i.op with
  | .vload _ _ ea => some [⟨false, ea.addr s nr, 16⟩]
  | .vstore _ ea _ => some [⟨true, ea.addr s nr, 16⟩]
  | _ => dataAccesses i s

def fnAccessOf (i : Instr) (s : Cpu) : List DataAccess :=
  (fnDataAccesses i s).getD []

def fnAccessList (obs : List (Cpu × Instr)) : List DataAccess :=
  obs.flatMap fun x => fnAccessOf x.2 x.1

def fnDataBytes (e : Env) (write : Bool) (obs : List (Cpu × Instr)) : List Lantern.Reference.Address :=
  (((fnAccessList obs).filter (·.write == write)).flatMap DataAccess.addresses).filter
    fun p => !(decide (Lantern.Proofs.X86_64.Contract.stack e p)) &&
      !(decide (Lantern.Proofs.X86_64.Contract.code e p))

theorem fnDataBytes_append (e : Env) (b : Bool) (l1 l2 : List (Cpu × Instr)) :
    fnDataBytes e b (l1 ++ l2) = fnDataBytes e b l1 ++ fnDataBytes e b l2 := by
  simp [fnDataBytes, fnAccessList]

theorem fnDataBytes_eq_nil_of_filtered (e : Env) (b : Bool) (l : List (Cpu × Instr))
    (h : ∀ x ∈ l, ∀ a ∈ fnAccessOf x.2 x.1, a.write = b →
      ∀ p ∈ a.addresses, Lantern.Proofs.X86_64.Contract.stack e p ∨
        Lantern.Proofs.X86_64.Contract.code e p) :
    fnDataBytes e b l = [] := by
  unfold fnDataBytes fnAccessList
  rw [List.filter_eq_nil_iff]
  intro p hp
  simp only [List.mem_flatMap, List.mem_filter, beq_iff_eq] at hp
  rcases hp with ⟨a, ⟨⟨x, hx, ha⟩, hwb⟩, hpa⟩
  have hsc := h x hx a ha hwb p hpa
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
  intro ⟨hns, hnc⟩
  rcases hsc with hs | hc
  · exact hns hs
  · exact hnc hc

private theorem fnRet_accesses_filtered (e : Env) (s : Cpu) (i : Instr)
    (hi : i = ⟨.ret, 1⟩) (hbound : 8 ≤ e.bound) (hbound_lt : e.bound < 2 ^ 64)
    (hrsp : s.regs.get .rsp = e.cpu.regs.get .rsp) :
    fnDataBytes e false [(s, i)] = [] := by
  have h := (ret_accesses_filtered e s i (by simp [hi]) hbound hbound_lt hrsp).1
  simpa [fnDataBytes, fnAccessList, fnAccessOf, fnDataAccesses, dataBytes, accessList, accessOf, hi] using h

private theorem dataAccess_addresses_within {w : Bool} {a : Val} {n : Nat} {p : Val}
    (hfit : Fits a.toNat n) (hp : p ∈ (DataAccess.mk w a n).addresses) :
    Within a.toNat n p := by
  unfold DataAccess.addresses at hp
  simp only [List.mem_map, List.mem_range] at hp
  rcases hp with ⟨j, hj, rfl⟩
  have ha : addr a.toNat = a := by apply BitVec.eq_of_toNat_eq; simp [addr]
  rw [← ha, addr_add_nat a.toNat j (by unfold Fits at hfit; omega)]
  unfold Fits at hfit
  unfold Within
  simp only [addr, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

private theorem addr_sub_eq (a : Val) (k : Nat) (hk : k ≤ a.toNat) :
    (a - BitVec.ofNat 64 k).toNat = a.toNat - k := by
  have ha := a.isLt
  have hk64 : k < 2 ^ 64 := by omega
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64]
  have h1 : 2 ^ 64 - k + a.toNat = 2 ^ 64 + (a.toNat - k) := by omega
  rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private theorem step_pop_q {s : Cpu} {len : Nat} (r : GPR) (hr : GPR.rsp ≠ r) (h : s.ms = none) :
    let s1 := X86.step ⟨.pop .q (.reg r), len⟩ s
    s1.ms = none ∧ s1.rip = s.rip + BitVec.ofNat 64 len ∧
    s1.regs.get .rsp = s.regs.get .rsp + 8#64 ∧
    s1.regs.get r = s.mem.readSize .q (s.regs.get .rsp) ∧
    (∀ g, g ≠ .rsp → g ≠ r → s1.regs.get g = s.regs.get g) ∧
    s1.mem = s.mem ∧ s1.flags = s.flags ∧ s1.xmm = s.xmm := by
  have heq := X86.step_pop_reg (s := s) .q r (len := len) (by simpa [Live] using h) hr
  dsimp only
  rw [heq]
  refine ⟨h, rfl, ?_, ?_, ?_, rfl, rfl, rfl⟩
  · rw [Regs.get_set_ne _ _ _ _ hr.symm, Regs.get_set_same]; rfl
  · rw [Regs.get_set_same, Value.writeView]
  · intro g h1 h2
    rw [Regs.get_set_ne _ _ _ _ h2.symm, Regs.get_set_ne _ _ _ _ h1.symm]

private theorem step_add_rsp_q {s : Cpu} {len : Nat} (v : Val) (h : s.ms = none) :
    let s1 := X86.step ⟨.bin .add .q (.reg .rsp) (.imm v), len⟩ s
    s1.ms = none ∧ s1.rip = s.rip + BitVec.ofNat 64 len ∧
    s1.regs.get .rsp = s.regs.get .rsp + v ∧
    (∀ g, g ≠ .rsp → s1.regs.get g = s.regs.get g) ∧
    s1.mem = s.mem ∧ s1.flags.df = s.flags.df ∧ s1.xmm = s.xmm := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, h]
  have hres : Flags.addResult .q (s.getReg .q .rsp) v = s.regs.get .rsp + v := by
    simp [Flags.addResult, getReg_q]
  have heq : X86.step ⟨.bin .add .q (.reg .rsp) (.imm v), len⟩ s =
      ((s.setFlags (Flags.add .q (s.getReg .q .rsp) v s.flags)).setReg .q .rsp
        (s.regs.get .rsp + v)).setRip (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, hres]
  dsimp only
  rw [heq]
  refine ⟨h, rfl, ?_, ?_, rfl, ?_, rfl⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl
  · simp [Cpu.setRip, Cpu.setReg, Cpu.setFlags, Flags.add, Flags.fromResult]

private theorem step_ret_inst {s : Cpu} (h : s.ms = none)
    (hcan : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    let s1 := X86.step ⟨.ret, 1⟩ s
    s1.ms = none ∧ s1.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
    s1.regs.get .rsp = s.regs.get .rsp + 8#64 ∧
    (∀ g, g ≠ .rsp → s1.regs.get g = s.regs.get g) ∧
    s1.mem = s.mem ∧ s1.flags = s.flags := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, h]
  have heq : X86.step ⟨.ret, 1⟩ s =
      (s.setReg .q .rsp (s.regs.get .rsp + 8#64)).setRip (s.mem.readSize .q (s.regs.get .rsp)) := by
    simp [X86.step, hstop, Cpu.readMem, Cpu.setRip, Cpu.setReg, hcan]
  dsimp only
  rw [heq]
  refine ⟨h, rfl, ?_, ?_, rfl, rfl⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem rsp_sub_add (x : Val) (a b c : Nat) (h : b + c = a) :
    (x - BitVec.ofNat 64 a) + BitVec.ofNat 64 b = x - BitVec.ofNat 64 c := by
  subst h; bv_omega

private theorem rsp_sub_add_eq (x : Val) (a : Nat) :
    (x - BitVec.ofNat 64 a) + BitVec.ofNat 64 a = x := by
  bv_omega

private theorem stack_sub_range {rsp0 : Val} (hbound : 864 ≤ rsp0.toNat + 8 ∧ rsp0.toNat + 8 ≤ 2 ^ 64)
    {e : Env} (he_rsp : e.cpu.regs.get .rsp = rsp0) (he_bd : e.bound = 864) :
    ∀ p, rsp0.toNat - 856 ≤ p.toNat ∧ p.toNat < rsp0.toNat + 8 →
      Lantern.Proofs.X86_64.Contract.stack e p := by
  intro p ⟨h1, h2⟩
  change (p - (e.cpu.regs.get .rsp + 8#64 - BitVec.ofNat 64 e.bound)).toNat < e.bound
  rw [he_rsp, he_bd]
  have hlo : (rsp0 + 8#64 - BitVec.ofNat 64 864).toNat = rsp0.toNat - 856 := by
    have hrsp_ge : 856 ≤ rsp0.toNat := by omega
    have h8 : rsp0 + 8#64 - BitVec.ofNat 64 864 = rsp0 - 856#64 := by bv_omega
    rw [h8, addr_sub_eq rsp0 856 hrsp_ge]
  rw [BitVec.toNat_sub, hlo]
  have hp_lt : p.toNat < 2 ^ 64 := p.isLt
  have hsub : (2 ^ 64 - (rsp0.toNat - 856) + p.toNat) % 2 ^ 64 = p.toNat - (rsp0.toNat - 856) := by
    have : 2 ^ 64 - (rsp0.toNat - 856) + p.toNat = 2 ^ 64 + (p.toNat - (rsp0.toNat - 856)) := by omega
    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  rw [hsub]
  omega

private abbrev restoreStack : Instr := ⟨.bin .add .q (.reg .rsp) (.imm 0x98#64), 7⟩
private abbrev restoreR15 : Instr := ⟨.pop .q (.reg .r15), 2⟩
private abbrev restoreR14 : Instr := ⟨.pop .q (.reg .r14), 2⟩
private abbrev restoreR13 : Instr := ⟨.pop .q (.reg .r13), 2⟩
private abbrev restoreR12 : Instr := ⟨.pop .q (.reg .r12), 2⟩
private abbrev restoreRbp : Instr := ⟨.pop .q (.reg .rbp), 1⟩
private abbrev restoreRbx : Instr := ⟨.pop .q (.reg .rbx), 1⟩
private abbrev returnInst : Instr := ⟨.ret, 1⟩

private theorem run_pop_step
    (e : Env) (s : Cpu) (_off len : Nat) (r : GPR)
    (hr : GPR.rsp ≠ r) (hlive : s.ms = none)
    (hrip : s.rip = caller e + BitVec.ofNat 64 _off)
    (hrsp_fit : (s.regs.get .rsp).toNat + 8 ≤ 2 ^ 64)
    (haway : ∀ p, Within (s.regs.get .rsp).toNat 8 p → Lantern.Proofs.X86_64.Contract.stack e p) :
    ∃ s1,
      s1 = X86.step ⟨.pop .q (.reg r), len⟩ s ∧
      s1.ms = none ∧
      s1.rip = caller e + BitVec.ofNat 64 (_off + len) ∧
      s1.regs.get .rsp = s.regs.get .rsp + 8#64 ∧
      s1.regs.get r = s.mem.readSize .q (s.regs.get .rsp) ∧
      (∀ g, g ≠ .rsp → g ≠ r → s1.regs.get g = s.regs.get g) ∧
      s1.mem = s.mem ∧
      s1.flags = s.flags ∧
      fnDataBytes e false [(s, ⟨.pop .q (.reg r), len⟩)] = [] ∧
      fnDataBytes e true [(s, ⟨.pop .q (.reg r), len⟩)] = [] := by
  have hsp_fit : Fits (s.regs.get .rsp).toNat 8 := by unfold Fits; exact hrsp_fit
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = X86.step ⟨.pop .q (.reg r), len⟩ s := ⟨_, rfl⟩
  have ⟨hlive1, hrip1, hrsp1, hrr1, hrg1, hmem1, hfl1, _⟩ := hs1_eq ▸ step_pop_q r hr hlive
  refine ⟨s1, hs1_eq, hlive1, ?_, hrsp1, hrr1, hrg1, hmem1, hfl1, ?_, ?_⟩
  · rw [hrip1, hrip, BitVec.add_assoc, ← BitVec.ofNat_add]
  · apply fnDataBytes_eq_nil_of_filtered
    intro x hx da hda _ p hp
    simp only [List.mem_singleton] at hx; subst hx
    simp only [fnAccessOf, fnDataAccesses, dataAccesses, Option.getD_some] at hda
    simp only [List.mem_singleton] at hda; subst hda
    exact Or.inl (haway p (dataAccess_addresses_within hsp_fit hp))
  · apply fnDataBytes_eq_nil_of_filtered
    intro x hx da hda hwb
    simp only [List.mem_singleton] at hx; subst hx
    simp only [fnAccessOf, fnDataAccesses, dataAccesses, Option.getD_some] at hda
    simp only [List.mem_singleton] at hda; subst hda; cases hwb

theorem runEpilogueTail
    (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hfix : HasLinkedCode e)
    (hadm : Lantern.Proofs.X86_64.Contract.Admissible (argsList a)
      (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = 864) (s : Cpu)
    (hlive : s.ms = none)
    (hrip : s.rip = caller e + 0xd5#64)
    (hrsp : s.regs.get .rsp = e.cpu.regs.get .rsp - 200#64)
    (hdf : s.flags.df = false)
    (hloadCaller : bytesLoaded (linkedBytes (shortDisp e)) (caller e) s.mem)
    (hretSlot : s.mem.readSize .q (e.cpu.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp))
    (savedRbx : s.mem.readSize .q (e.cpu.regs.get .rsp - 200#64 + 192#64) = e.cpu.regs.get .rbx)
    (savedRbp : s.mem.readSize .q (e.cpu.regs.get .rsp - 200#64 + 184#64) = e.cpu.regs.get .rbp)
    (savedR12 : s.mem.readSize .q (e.cpu.regs.get .rsp - 200#64 + 176#64) = e.cpu.regs.get .r12)
    (savedR13 : s.mem.readSize .q (e.cpu.regs.get .rsp - 200#64 + 168#64) = e.cpu.regs.get .r13)
    (savedR14 : s.mem.readSize .q (e.cpu.regs.get .rsp - 200#64 + 160#64) = e.cpu.regs.get .r14)
    (savedR15 : s.mem.readSize .q (e.cpu.regs.get .rsp - 200#64 + 152#64) = e.cpu.regs.get .r15) :
    ∃ f tr,
      Run e.fetch s tr f ∧
      closes 0 tr = true ∧
      Returned e f ∧
      f.ms = none ∧
      f.mem = s.mem ∧
      f.regs.get .rax = s.regs.get .rax ∧
      tr.length = 8 ∧
      (∀ x ∈ observe s (tr.map Prod.snd),
        (e.cpu.regs.get .rsp).toNat - 200 ≤ (x.1.regs.get .rsp).toNat ∧
          (x.1.regs.get .rsp).toNat ≤ (e.cpu.regs.get .rsp).toNat) ∧
      fnDataBytes e false (observe s (tr.map Prod.snd)) = [] ∧
      fnDataBytes e true (observe s (tr.map Prod.snd)) = [] ∧
      calls e (observe s (tr.map Prod.snd)) = [] := by
  let rsp0 := e.cpu.regs.get .rsp
  have hrsp0_def : rsp0 = e.cpu.regs.get .rsp := rfl
  have hstkFits := hadm.stackFits
  rw [hbound, ← hrsp0_def] at hstkFits
  have hstkSub := stack_sub_range hstkFits hrsp0_def.symm hbound
  have hrsp_ge : 856 ≤ rsp0.toNat := by omega
  have hrsp_le : rsp0.toNat ≤ 2 ^ 64 - 8 := by omega
  have hstk_w : ∀ {lo : Nat}, rsp0.toNat - 856 ≤ lo → lo + 8 ≤ rsp0.toNat + 8 →
      ∀ p, Within lo 8 p → Lantern.Proofs.X86_64.Contract.stack e p :=
    fun h1 h2 p hp => hstkSub p (by unfold Within at hp; omega)
  -- Step 1: add $0x98, %rsp (0xd5)
  have hf0 : e.fetch s = some restoreStack := by
    exact callerFetch hfix s 0xd5 restoreStack hloadCaller hrip rfl (by decide) (by decide)
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = X86.step restoreStack s := ⟨_, rfl⟩
  have ⟨hlive1, hrip1, hrsp1, hrg1, hmem1, hfl1, _⟩ := hs1_eq ▸ step_add_rsp_q 0x98#64 hlive
  have hs1_rip : s1.rip = caller e + 0xdc#64 := by rw [hrip1, hrip, BitVec.add_assoc]; rfl
  have hs1_rsp : s1.regs.get .rsp = rsp0 - 48#64 := by
    rw [hrsp1, hrsp]; exact rsp_sub_add rsp0 200 0x98 48 rfl
  have hload1 : bytesLoaded (linkedBytes (shortDisp e)) (caller e) s1.mem := hmem1 ▸ hloadCaller
  -- Step 2: pop %r15 (0xdc)
  have hf1 : e.fetch s1 = some restoreR15 := by
    exact callerFetch hfix s1 0xdc restoreR15 hload1 hs1_rip rfl (by decide) (by decide)
  obtain ⟨s2, hs2_eq, hlive2, hs2_rip, hs2_rsp', hval2, hrg2, hmem2, hfl2, hrd2, hwr2⟩ :=
    run_pop_step e s1 0xdc 2 .r15 (by decide) hlive1 hs1_rip
      (by rw [hs1_rsp, addr_sub_eq rsp0 48 (by omega)]; omega)
      (by rw [hs1_rsp, addr_sub_eq rsp0 48 (by omega)]; exact hstk_w (by omega) (by omega))
  have hs2_rsp : s2.regs.get .rsp = rsp0 - 40#64 := by
    rw [hs2_rsp', hs1_rsp]; exact rsp_sub_add rsp0 48 8 40 rfl
  have hload2 : bytesLoaded (linkedBytes (shortDisp e)) (caller e) s2.mem := hmem2 ▸ hload1
  -- Step 3: pop %r14 (0xde)
  have hf2 : e.fetch s2 = some restoreR14 := by
    exact callerFetch hfix s2 0xde restoreR14 hload2 hs2_rip rfl (by decide) (by decide)
  obtain ⟨s3, hs3_eq, hlive3, hs3_rip, hs3_rsp', hval3, hrg3, hmem3, hfl3, hrd3, hwr3⟩ :=
    run_pop_step e s2 0xde 2 .r14 (by decide) hlive2 hs2_rip
      (by rw [hs2_rsp, addr_sub_eq rsp0 40 (by omega)]; omega)
      (by rw [hs2_rsp, addr_sub_eq rsp0 40 (by omega)]; exact hstk_w (by omega) (by omega))
  have hs3_rsp : s3.regs.get .rsp = rsp0 - 32#64 := by
    rw [hs3_rsp', hs2_rsp]; exact rsp_sub_add rsp0 40 8 32 rfl
  have hload3 : bytesLoaded (linkedBytes (shortDisp e)) (caller e) s3.mem := hmem3 ▸ hload2
  -- Step 4: pop %r13 (0xe0)
  have hf3 : e.fetch s3 = some restoreR13 := by
    exact callerFetch hfix s3 0xe0 restoreR13 hload3 hs3_rip rfl (by decide) (by decide)
  obtain ⟨s4, hs4_eq, hlive4, hs4_rip, hs4_rsp', hval4, hrg4, hmem4, hfl4, hrd4, hwr4⟩ :=
    run_pop_step e s3 0xe0 2 .r13 (by decide) hlive3 hs3_rip
      (by rw [hs3_rsp, addr_sub_eq rsp0 32 (by omega)]; omega)
      (by rw [hs3_rsp, addr_sub_eq rsp0 32 (by omega)]; exact hstk_w (by omega) (by omega))
  have hs4_rsp : s4.regs.get .rsp = rsp0 - 24#64 := by
    rw [hs4_rsp', hs3_rsp]; exact rsp_sub_add rsp0 32 8 24 rfl
  have hload4 : bytesLoaded (linkedBytes (shortDisp e)) (caller e) s4.mem := hmem4 ▸ hload3
  -- Step 5: pop %r12 (0xe2)
  have hf4 : e.fetch s4 = some restoreR12 := by
    exact callerFetch hfix s4 0xe2 restoreR12 hload4 hs4_rip rfl (by decide) (by decide)
  obtain ⟨s5, hs5_eq, hlive5, hs5_rip, hs5_rsp', hval5, hrg5, hmem5, hfl5, hrd5, hwr5⟩ :=
    run_pop_step e s4 0xe2 2 .r12 (by decide) hlive4 hs4_rip
      (by rw [hs4_rsp, addr_sub_eq rsp0 24 (by omega)]; omega)
      (by rw [hs4_rsp, addr_sub_eq rsp0 24 (by omega)]; exact hstk_w (by omega) (by omega))
  have hs5_rsp : s5.regs.get .rsp = rsp0 - 16#64 := by
    rw [hs5_rsp', hs4_rsp]; exact rsp_sub_add rsp0 24 8 16 rfl
  have hload5 : bytesLoaded (linkedBytes (shortDisp e)) (caller e) s5.mem := hmem5 ▸ hload4
  -- Step 6: pop %rbp (0xe4)
  have hf5 : e.fetch s5 = some restoreRbp := by
    exact callerFetch hfix s5 0xe4 restoreRbp hload5 hs5_rip rfl (by decide) (by decide)
  obtain ⟨s6, hs6_eq, hlive6, hs6_rip, hs6_rsp', hval6, hrg6, hmem6, hfl6, hrd6, hwr6⟩ :=
    run_pop_step e s5 0xe4 1 .rbp (by decide) hlive5 hs5_rip
      (by rw [hs5_rsp, addr_sub_eq rsp0 16 (by omega)]; omega)
      (by rw [hs5_rsp, addr_sub_eq rsp0 16 (by omega)]; exact hstk_w (by omega) (by omega))
  have hs6_rsp : s6.regs.get .rsp = rsp0 - 8#64 := by
    rw [hs6_rsp', hs5_rsp]; exact rsp_sub_add rsp0 16 8 8 rfl
  have hload6 : bytesLoaded (linkedBytes (shortDisp e)) (caller e) s6.mem := hmem6 ▸ hload5
  -- Step 7: pop %rbx (0xe5)
  have hf6 : e.fetch s6 = some restoreRbx := by
    exact callerFetch hfix s6 0xe5 restoreRbx hload6 hs6_rip rfl (by decide) (by decide)
  obtain ⟨s7, hs7_eq, hlive7, hs7_rip, hs7_rsp', hval7, hrg7, hmem7, hfl7, hrd7, hwr7⟩ :=
    run_pop_step e s6 0xe5 1 .rbx (by decide) hlive6 hs6_rip
      (by rw [hs6_rsp, addr_sub_eq rsp0 8 (by omega)]; omega)
      (by rw [hs6_rsp, addr_sub_eq rsp0 8 (by omega)]; exact hstk_w (by omega) (by omega))
  have hs7_rsp : s7.regs.get .rsp = rsp0 := by
    rw [hs7_rsp', hs6_rsp]; exact rsp_sub_add_eq rsp0 8
  have hload7 : bytesLoaded (linkedBytes (shortDisp e)) (caller e) s7.mem := hmem7 ▸ hload6
  -- Step 8: ret (0xe6)
  have hf7 : e.fetch s7 = some returnInst := by
    exact callerFetch hfix s7 0xe6 returnInst hload7 hs7_rip rfl (by decide) (by decide)
  have hs7_mem : s7.mem = s.mem := by rw [hmem7, hmem6, hmem5, hmem4, hmem3, hmem2, hmem1]
  have hs7_ret : s7.mem.readSize .q (s7.regs.get .rsp) = e.cpu.mem.readSize .q rsp0 := by
    rw [hs7_mem, hs7_rsp, hretSlot]
  have hcan : canonical (s7.mem.readSize .q (s7.regs.get .rsp)) = true := by
    rw [hs7_ret]; exact hadm.returnCanonical
  obtain ⟨f, hf_eq⟩ : ∃ f, f = X86.step returnInst s7 := ⟨_, rfl⟩
  have ⟨hlivef, hripf, hrspf, hrgf, hmemf, hflf⟩ := hf_eq ▸ step_ret_inst hlive7 hcan
  have hf_mem : f.mem = s.mem := by rw [hmemf, hs7_mem]
  let tr : List (Val × Instr) :=
    [(s.rip, restoreStack), (s1.rip, restoreR15), (s2.rip, restoreR14), (s3.rip, restoreR13),
     (s4.rip, restoreR12), (s5.rip, restoreRbp), (s6.rip, restoreRbx), (s7.rip, returnInst)]
  have hrun : Run e.fetch s tr f :=
    .step hlive hf0 (hs1_eq ▸ .step hlive1 hf1 (hs2_eq ▸ .step hlive2 hf2
      (hs3_eq ▸ .step hlive3 hf3 (hs4_eq ▸ .step hlive4 hf4
        (hs5_eq ▸ .step hlive5 hf5 (hs6_eq ▸ .step hlive6 hf6
          (hs7_eq ▸ .step hlive7 hf7 (hf_eq ▸ .nil f))))))))
  have hobs : observe s (tr.map Prod.snd) =
      [(s, restoreStack), (s1, restoreR15), (s2, restoreR14), (s3, restoreR13), (s4, restoreR12), (s5, restoreRbp), (s6, restoreRbx), (s7, returnInst)] := by
    simp only [tr, List.map_cons, List.map_nil, observe, ← hs1_eq, ← hs2_eq, ← hs3_eq,
      ← hs4_eq, ← hs5_eq, ← hs6_eq, ← hs7_eq]
  have hcl : closes 0 tr = true := by
    simp only [tr, closes, isReturn, isCall, restoreR15, restoreR14, restoreR13, restoreR12, restoreRbp, restoreRbx, returnInst]; rfl
  have hret_cond : Returned e f := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hripf, hs7_ret, hrsp0_def]
    · rw [hrspf, hs7_rsp, hrsp0_def]; rfl
    · intro g hg
      simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hrgf .rbx (by decide), hval7, hmem6, hmem5, hmem4, hmem3, hmem2, hmem1, hs6_rsp,
          ← rsp_sub_add rsp0 200 192 8 rfl, savedRbx]
      · rw [hrgf .rbp (by decide), hrg7 .rbp (by decide) (by decide), hval6, hmem5, hmem4, hmem3, hmem2, hmem1,
          hs5_rsp, ← rsp_sub_add rsp0 200 184 16 rfl, savedRbp]
      · rw [hrgf .r12 (by decide), hrg7 .r12 (by decide) (by decide), hrg6 .r12 (by decide) (by decide),
          hval5, hmem4, hmem3, hmem2, hmem1, hs4_rsp, ← rsp_sub_add rsp0 200 176 24 rfl, savedR12]
      · rw [hrgf .r13 (by decide), hrg7 .r13 (by decide) (by decide), hrg6 .r13 (by decide) (by decide),
          hrg5 .r13 (by decide) (by decide), hval4, hmem3, hmem2, hmem1, hs3_rsp,
          ← rsp_sub_add rsp0 200 168 32 rfl, savedR13]
      · rw [hrgf .r14 (by decide), hrg7 .r14 (by decide) (by decide), hrg6 .r14 (by decide) (by decide),
          hrg5 .r14 (by decide) (by decide), hrg4 .r14 (by decide) (by decide), hval3, hmem2, hmem1,
          hs2_rsp, ← rsp_sub_add rsp0 200 160 40 rfl, savedR14]
      · rw [hrgf .r15 (by decide), hrg7 .r15 (by decide) (by decide), hrg6 .r15 (by decide) (by decide),
          hrg5 .r15 (by decide) (by decide), hrg4 .r15 (by decide) (by decide), hrg3 .r15 (by decide) (by decide),
          hval2, hmem1, hs1_rsp, ← rsp_sub_add rsp0 200 152 48 rfl, savedR15]
    · rw [hflf, hfl7, hfl6, hfl5, hfl4, hfl3, hfl2, hfl1, hdf]
  have hobs_rsp : ∀ x ∈ observe s (tr.map Prod.snd),
      rsp0.toNat - 200 ≤ (x.1.regs.get .rsp).toNat ∧ (x.1.regs.get .rsp).toNat ≤ rsp0.toNat := by
    intro x hx
    rw [hobs] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hrsp, addr_sub_eq rsp0 200 (by omega)]; omega
    · rw [hs1_rsp, addr_sub_eq rsp0 48 (by omega)]; omega
    · rw [hs2_rsp, addr_sub_eq rsp0 40 (by omega)]; omega
    · rw [hs3_rsp, addr_sub_eq rsp0 32 (by omega)]; omega
    · rw [hs4_rsp, addr_sub_eq rsp0 24 (by omega)]; omega
    · rw [hs5_rsp, addr_sub_eq rsp0 16 (by omega)]; omega
    · rw [hs6_rsp, addr_sub_eq rsp0 8 (by omega)]; omega
    · rw [hs7_rsp]; omega
  have hrd_epi : fnDataBytes e false (observe s (tr.map Prod.snd)) = [] := by
    rw [hobs]
    rw [show [(s, restoreStack), (s1, restoreR15), (s2, restoreR14), (s3, restoreR13), (s4, restoreR12), (s5, restoreRbp), (s6, restoreRbx), (s7, returnInst)] =
      [(s, restoreStack)] ++ [(s1, restoreR15)] ++ [(s2, restoreR14)] ++ [(s3, restoreR13)] ++ [(s4, restoreR12)] ++ [(s5, restoreRbp)] ++
      [(s6, restoreRbx)] ++ [(s7, returnInst)] from rfl]
    simp only [fnDataBytes_append, hrd2, hrd3, hrd4, hrd5, hrd6, hrd7]
    have ha0 : fnDataBytes e false [(s, restoreStack)] = [] := by
      simp [fnDataBytes, fnAccessList, fnAccessOf, fnDataAccesses, dataAccesses, restoreStack, operandAccess]
    have ha7 : fnDataBytes e false [(s7, returnInst)] = [] :=
      fnRet_accesses_filtered e s7 returnInst rfl (by rw [hbound]; decide) (by rw [hbound]; decide)
        (by rw [hs7_rsp])
    rw [ha0, ha7]; rfl
  have hwr_epi : fnDataBytes e true (observe s (tr.map Prod.snd)) = [] := by
    rw [hobs]
    rw [show [(s, restoreStack), (s1, restoreR15), (s2, restoreR14), (s3, restoreR13), (s4, restoreR12), (s5, restoreRbp), (s6, restoreRbx), (s7, returnInst)] =
      [(s, restoreStack)] ++ [(s1, restoreR15)] ++ [(s2, restoreR14)] ++ [(s3, restoreR13)] ++ [(s4, restoreR12)] ++ [(s5, restoreRbp)] ++
      [(s6, restoreRbx)] ++ [(s7, returnInst)] from rfl]
    simp only [fnDataBytes_append, hwr2, hwr3, hwr4, hwr5, hwr6, hwr7]
    have ha0 : fnDataBytes e true [(s, restoreStack)] = [] := by
      simp [fnDataBytes, fnAccessList, fnAccessOf, fnDataAccesses, dataAccesses, restoreStack, operandAccess]
    have ha7 : fnDataBytes e true [(s7, returnInst)] = [] := by
      simp [fnDataBytes, fnAccessList, fnAccessOf, fnDataAccesses, dataAccesses, returnInst]
    rw [ha0, ha7]; rfl
  have hcalls_epi : calls e (observe s (tr.map Prod.snd)) = [] := by
    rw [hobs]
    exact calls_eq_nil_of_no_call e _ (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
  have hStatus : f.regs.get .rax = s.regs.get .rax := by
    rw [hrgf .rax (by decide), hrg7 .rax (by decide) (by decide),
      hrg6 .rax (by decide) (by decide), hrg5 .rax (by decide) (by decide),
      hrg4 .rax (by decide) (by decide), hrg3 .rax (by decide) (by decide),
      hrg2 .rax (by decide) (by decide), hrg1 .rax (by decide)]
  exact ⟨f, tr, hrun, hcl, hret_cond, hlivef, hf_mem, hStatus, rfl, hobs_rsp, hrd_epi, hwr_epi, hcalls_epi⟩


theorem runEpilogue
    (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hfix : HasLinkedCode e)
    (hadm : Lantern.Proofs.X86_64.Contract.Admissible (argsList a)
      (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = 864) (s : Cpu)
    (hlive : s.ms = none)
    (hrip : s.rip = caller e + 0xd3#64)
    (hrsp : s.regs.get .rsp = e.cpu.regs.get .rsp - 200#64)
    (hdf : s.flags.df = false)
    (hloadCaller : bytesLoaded (linkedBytes (shortDisp e)) (caller e) s.mem)
    (hretSlot : s.mem.readSize .q (e.cpu.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp))
    (savedRbx : s.mem.readSize .q (e.cpu.regs.get .rsp - 200#64 + 192#64) = e.cpu.regs.get .rbx)
    (savedRbp : s.mem.readSize .q (e.cpu.regs.get .rsp - 200#64 + 184#64) = e.cpu.regs.get .rbp)
    (savedR12 : s.mem.readSize .q (e.cpu.regs.get .rsp - 200#64 + 176#64) = e.cpu.regs.get .r12)
    (savedR13 : s.mem.readSize .q (e.cpu.regs.get .rsp - 200#64 + 168#64) = e.cpu.regs.get .r13)
    (savedR14 : s.mem.readSize .q (e.cpu.regs.get .rsp - 200#64 + 160#64) = e.cpu.regs.get .r14)
    (savedR15 : s.mem.readSize .q (e.cpu.regs.get .rsp - 200#64 + 152#64) = e.cpu.regs.get .r15) :
    ∃ f tr,
      Run e.fetch s tr f ∧
      closes 0 tr = true ∧
      Returned e f ∧
      f.ms = none ∧
      f.mem = s.mem ∧
      f.regs.get .rax = 0#64 ∧
      tr.length = 9 ∧
      (∀ x ∈ observe s (tr.map Prod.snd),
        (e.cpu.regs.get .rsp).toNat - 200 ≤ (x.1.regs.get .rsp).toNat ∧
          (x.1.regs.get .rsp).toNat ≤ (e.cpu.regs.get .rsp).toNat) ∧
      fnDataBytes e false (observe s (tr.map Prod.snd)) = [] ∧
      fnDataBytes e true (observe s (tr.map Prod.snd)) = [] ∧
      calls e (observe s (tr.map Prod.snd)) = [] := by
  let setStatus : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  obtain ⟨s', hs'⟩ : ∃ s', s' = X86.step setStatus s := ⟨_, rfl⟩
  obtain ⟨live, rip, status, regs, mem, df⟩ := hs' ▸ stepStatus s hlive
  have rsp : s'.regs.get .rsp = s.regs.get .rsp := regs .rsp (by decide)
  have pc : s'.rip = caller e + 0xd5#64 := by
    rw [rip, hrip, BitVec.add_assoc]
    rfl
  have fetched := callerFetch hfix s 0xd3 setStatus hloadCaller hrip rfl (by decide) (by decide)
  have loaded : bytesLoaded (linkedBytes (shortDisp e)) (caller e) s'.mem :=
    Eq.mpr (congrArg (bytesLoaded (linkedBytes (shortDisp e)) (caller e)) mem) hloadCaller
  have loadAt (p : BitVec 64) : s'.mem.readSize .q p = s.mem.readSize .q p :=
    congrArg (fun memory => memory.readSize .q p) mem
  obtain ⟨f, tail, run, closed, returned, running, memEq, statusEq, steps, stackEq, reads, writes, noCalls⟩ :=
    runEpilogueTail e m a hfix hadm hbound s' live pc (rsp.trans hrsp) (df.trans hdf)
      loaded ((loadAt _).trans hretSlot) ((loadAt _).trans savedRbx) ((loadAt _).trans savedRbp)
      ((loadAt _).trans savedR12) ((loadAt _).trans savedR13) ((loadAt _).trans savedR14)
      ((loadAt _).trans savedR15)
  let tr := (s.rip, setStatus) :: tail
  have obs : observe s (tr.map Prod.snd) = [(s, setStatus)] ++ observe s' (tail.map Prod.snd) := by
    simp only [tr, List.map_cons, observe, ← hs', List.singleton_append]
  refine ⟨f, tr, .step hlive fetched (hs' ▸ run), ?_, returned, running, memEq.trans mem,
    statusEq.trans status, ?_, ?_, ?_, ?_, ?_⟩
  · exact closed
  · simp [tr, steps]
  · intro x hx
    rw [obs, List.mem_append, List.mem_singleton] at hx
    rcases hx with h | h
    · subst h
      have stk := hadm.stackFits
      rw [hbound] at stk
      rw [hrsp, addr_sub_eq _ 200 (by omega)]
      omega
    · exact stackEq x h
  · rw [obs, fnDataBytes_append, reads]
    simp [fnDataBytes, fnAccessList, fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, setStatus]
  · rw [obs, fnDataBytes_append, writes]
    simp [fnDataBytes, fnAccessList, fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, setStatus]
  · rw [obs, calls_append, noCalls]
    rfl

end Lantern.Proofs.X86_64.lantern_merkle_add
