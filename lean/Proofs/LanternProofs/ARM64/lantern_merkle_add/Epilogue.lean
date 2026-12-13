import LanternProofs.ARM64.lantern_merkle_add.Linked
import LanternReference.MerkleAdd

/-! Return and saved-register restoration in the refreshed ARM64 frame. -/

noncomputable section
namespace Lantern.Proofs.ARM64.lantern_merkle_add

open Arm64
open Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.MerkleAdd
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem

private theorem bv_sub_toNat {a : BitVec 64} {k : Nat} (hk : k ≤ a.toNat) :
    (a - BitVec.ofNat 64 k).toNat = a.toNat - k := by
  have ha := a.isLt
  have hk64 : k < 2 ^ 64 := by omega
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64]
  have h1 : 2 ^ 64 - k + a.toNat = 2 ^ 64 + (a.toNat - k) := by omega
  rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private theorem bv_add_toNat {a : BitVec 64} {k : Nat} (h : a.toNat + k < 2 ^ 64) :
    (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt h]

private theorem stack_of_sub_range (e : Contract.Env) (hbound : e.stackBytes = 768)
    (p : BitVec 64)
    (hlo : e.state.sp.toNat - 768 ≤ p.toNat) (hhi : p.toNat < e.state.sp.toNat) :
    stack e p := by
  refine ⟨?_, hhi⟩; rw [hbound]; exact hlo

private theorem exec_ldp_sp_off_x64 (rt1 rt2 : BitVec 5) (off : BitVec 64) (s : Arm64.State)
    (hsp : s.spAligned = true)
    (hcr1 : s.mem.canRead (s.sp + off) 8 = true)
    (hcr2 : s.mem.canRead (s.sp + off + 8#64) 8 = true) :
    Arm64.execInstWithSvc (Arm64.evalSvc Arm64.noSyscalls) (.ldp .W64 false (.gpr rt1) (.gpr rt2) (.Offset .sp off)) s =
      ((s.writeReg64 (.gpr rt1) (s.mem.read64 (s.sp + off))).writeReg64
        (.gpr rt2) (s.mem.read64 (s.sp + off + 8#64))).advancePC := by
  have hc : Arm64.checkAddrSPAligned s (.Offset .sp off) = true := hsp
  have hev : Arm64.evalAddrMode s (.Offset .sp off) = (s.sp + off, none) := rfl
  have hcr : (s.mem.canRead (s.sp + off) 8 && s.mem.canRead (s.sp + off + 8#64) 8) = true := by
    rw [hcr1, hcr2]; rfl
  simp only [Arm64.execInstWithSvc, Arm64.execLdp, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hev, Arm64.MemWidth.bytes, hcr, Arm64.Memory.readSized]
  rfl

private theorem exec_ldp_sp_post_x64 (rt1 rt2 : BitVec 5) (imm : BitVec 64) (s : Arm64.State)
    (hsp : s.spAligned = true)
    (hcr1 : s.mem.canRead s.sp 8 = true)
    (hcr2 : s.mem.canRead (s.sp + 8#64) 8 = true) :
    Arm64.execInstWithSvc (Arm64.evalSvc Arm64.noSyscalls) (.ldp .W64 false (.gpr rt1) (.gpr rt2) (.PostIndex .sp imm)) s =
      ((((s.writeReg64 .sp (s.sp + imm)).writeReg64 (.gpr rt1) (s.mem.read64 s.sp)).writeReg64
        (.gpr rt2) (s.mem.read64 (s.sp + 8#64))).advancePC) := by
  have hc : Arm64.checkAddrSPAligned s (.PostIndex .sp imm) = true := hsp
  have hev : Arm64.evalAddrMode s (.PostIndex .sp imm) = (s.sp, some (.sp, s.sp + imm)) := rfl
  have hcr : (s.mem.canRead s.sp 8 && s.mem.canRead (s.sp + 8#64) 8) = true := by
    rw [hcr1, hcr2]; rfl
  simp only [Arm64.execInstWithSvc, Arm64.execLdp, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hev, Arm64.MemWidth.bytes, hcr, Arm64.Memory.readSized]
  rfl

private theorem exec_movz_64 (rd : Arm64.Reg) (imm16 : BitVec 16) (s : Arm64.State) :
    Arm64.execInstWithSvc (Arm64.evalSvc Arm64.noSyscalls) (.moveWide .W64 .MOVZ rd imm16 0) s =
      (s.writeReg64 rd (imm16.zeroExtend 64)).advancePC := by
  simp [Arm64.execInstWithSvc, Arm64.execMoveWide, Arm64.State.writeReg]

private theorem readReg64_advancePC (s : Arm64.State) (r : Arm64.Reg) :
    s.advancePC.readReg64 r = s.readReg64 r := rfl

private theorem readReg64_setPC (s : Arm64.State) (pc : BitVec 64) (r : Arm64.Reg) :
    (s.setPC pc).readReg64 r = s.readReg64 r := rfl

private theorem evalInst_ofWords (base : BitVec 64) (words : List (BitVec 32))
    (inst : Arm64.Instr) (s : Arm64.State) :
    (Arm64.Program.ofWords base words [] Arm64.noSyscalls).evalInst inst s =
      Arm64.execInstWithSvc (Arm64.evalSvc Arm64.noSyscalls) inst s := by
  simp only [Arm64.Program.evalInst, Arm64.Program.ofWords]

private theorem depthAfter_not_call_ret (inst : Arm64.Instr) (d : Nat)
    (hc : Lantern.Models.ARM64.isCall inst = false)
    (hr : Lantern.Models.ARM64.isReturn inst = false) :
    depthAfter inst d = d := by
  simp [depthAfter, hc, hr]

private theorem allPerm_of_eq (m1 m2 : Arm64.Memory) (pred : Option Arm64.Perm → Bool)
    (p : BitVec 64) (n : Nat)
    (hp : ∀ j < n, m2.perm (p + BitVec.ofNat 64 j) = m1.perm (p + BitVec.ofNat 64 j))
    (h : m1.allPerm pred p n = true) : m2.allPerm pred p n = true := by
  induction n generalizing p with
  | zero => exact h
  | succ n ih =>
    unfold Arm64.Memory.allPerm at h ⊢
    rw [Bool.and_eq_true] at h ⊢
    have h0 : m2.perm p = m1.perm p := by simpa using hp 0 (Nat.zero_lt_succ n)
    refine ⟨by rw [h0]; exact h.1, ih (p + 1#64) (fun j hj => ?_) h.2⟩
    rw [BitVec.add_assoc]; rw [show (1#64 : BitVec 64) + BitVec.ofNat 64 j = BitVec.ofNat 64 (j + 1) by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega]
    exact hp (j + 1) (Nat.succ_lt_succ hj)

private theorem allNoLazyFree_of_eq (m1 m2 : Arm64.Memory) (p : BitVec 64) (n : Nat)
    (hl : ∀ j < n, m1.isLazyFree (p + BitVec.ofNat 64 j) = false → m2.isLazyFree (p + BitVec.ofNat 64 j) = false)
    (h : m1.allNoLazyFree p n = true) : m2.allNoLazyFree p n = true := by
  induction n generalizing p with
  | zero => exact h
  | succ n ih =>
    unfold Arm64.Memory.allNoLazyFree at h ⊢
    rw [Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
    have h0 := hl 0 (Nat.zero_lt_succ n) (by simpa using h.1)
    refine ⟨by simpa using h0, ih (p + 1#64) (fun j hj => ?_) h.2⟩
    rw [BitVec.add_assoc]; rw [show (1#64 : BitVec 64) + BitVec.ofNat 64 j = BitVec.ofNat 64 (j + 1) by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega]
    exact hl (j + 1) (Nat.succ_lt_succ hj)

private theorem canRead8_of_perm_eq {m1 m2 : Arm64.Memory} (a : BitVec 64)
    (hp : ∀ j < 8, m2.perm (a + BitVec.ofNat 64 j) = m1.perm (a + BitVec.ofNat 64 j))
    (hl : ∀ j < 8, m1.isLazyFree (a + BitVec.ofNat 64 j) = false → m2.isLazyFree (a + BitVec.ofNat 64 j) = false)
    (h : m1.canRead a 8 = true) : m2.canRead a 8 = true := by
  unfold Arm64.Memory.canRead at h ⊢
  rw [Bool.and_eq_true] at h ⊢
  exact ⟨allPerm_of_eq m1 m2 _ a 8 hp h.1, allNoLazyFree_of_eq m1 m2 a 8 hl h.2⟩

private theorem spAligned_of_mod16 (s : Arm64.State) (h : s.sp.toNat % 16 = 0) :
    s.spAligned = true := by
  unfold Arm64.State.spAligned
  apply beq_iff_eq.mpr; apply BitVec.eq_of_toNat_eq
  change (s.sp.toNat &&& 15) = 0
  rw [show (15 : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  exact h

private theorem writeReg64_sp_readReg64_gpr (s : Arm64.State) (v : BitVec 64) (r : BitVec 5) :
    (s.writeReg64 .sp v).readReg64 (.gpr r) = s.readReg64 (.gpr r) := rfl

private theorem exec_ret_30 (s : Arm64.State) :
    Arm64.execInstWithSvc (Arm64.evalSvc Arm64.noSyscalls) (.ret (.gpr 30#5)) s =
      s.setPC (s.readReg64 (.gpr 30#5)) := rfl

private theorem bv_caller_pc_step (base : BitVec 64) (k : Nat) :
    (base + BitVec.ofNat 64 (4 * k)) + 4#64 = base + BitVec.ofNat 64 (4 * (k + 1)) := by
  bv_omega

private theorem bv_sub_add_lt (sp0 : BitVec 64) (a b : Nat) (hb : b ≤ a) (ha : a ≤ sp0.toNat) :
    (sp0 - BitVec.ofNat 64 a) + BitVec.ofNat 64 b = sp0 - BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [bv_add_toNat (by rw [bv_sub_toNat ha]; omega), bv_sub_toNat ha, bv_sub_toNat (by omega)]; omega

private theorem bv_sub208_back (sp0 : BitVec 64) : (sp0 - 208#64) + 0xd0#64 = sp0 := by
  bv_omega

private def i41 : Arm64.Instr := .ldp .W64 false (.gpr 27#5) (.gpr 28#5) (.Offset .sp 80#64)

private def i42 : Arm64.Instr := .ldp .W64 false (.gpr 25#5) (.gpr 26#5) (.Offset .sp 64#64)

private def i43 : Arm64.Instr := .ldp .W64 false (.gpr 23#5) (.gpr 24#5) (.Offset .sp 48#64)

private def i44 : Arm64.Instr := .ldp .W64 false (.gpr 21#5) (.gpr 22#5) (.Offset .sp 32#64)

private def i45 : Arm64.Instr := .ldp .W64 false (.gpr 19#5) (.gpr 20#5) (.Offset .sp 16#64)

private def i46 : Arm64.Instr := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 0xd0#64)

private def i47 : Arm64.Instr := .ret (.gpr 30#5)

private def evNoMem (base : BitVec 64) (idx : Nat) (low : BitVec 64)
    (tgt : Option (BitVec 64) := none) : Event :=
  ⟨base + BitVec.ofNat 64 (4 * idx), low, [], tgt⟩

private def evPairOff (write : Bool) (base : BitVec 64) (idx : Nat)
    (low addrBase off : BitVec 64) : Event :=
  ⟨base + BitVec.ofNat 64 (4 * idx), low,
    [{ write := write, address := addrBase + off, bytes := 8 },
     { write := write, address := addrBase + off + 8#64, bytes := 8 }], none⟩

private def epiEvents (base sp0 : BitVec 64) : List Event :=
  let sp1 := sp0 - 208#64
  [ evPairOff false base 50 sp1 sp1 80#64,
    evPairOff false base 51 sp1 sp1 64#64,
    evPairOff false base 52 sp1 sp1 48#64,
    evPairOff false base 53 sp1 sp1 32#64,
    evPairOff false base 54 sp1 sp1 16#64,
    ⟨base + BitVec.ofNat 64 (4 * 55), sp1,
      [{ write := false, address := sp1, bytes := 8 },
       { write := false, address := sp1 + 8#64, bytes := 8 }], none⟩,
    evNoMem base 56 sp0 ]

private theorem fetchRestored {e : Contract.Env} (h : HasLinkedCode e) (s : Arm64.State)
    (loaded : e.prog.CodeLoaded s.mem) (i : Fin 57) (ins : Arm64.Instr)
    (decoded : decode (linkedArr (shortImm e))[i.val]! = some ins) :
    e.prog.fetchMem s.mem (caller e + BitVec.ofNat 64 (4 * i.val)) = some ins :=
  (fetchCaller h s loaded i).trans decoded

theorem runRestore
    (e : Contract.Env) (layout : HasLinkedCode e) (sp0 : BitVec 64) (s41 : Arm64.State)
    (hspEq : e.state.sp = sp0) (hsb : e.stackBytes = 768) (hspAlign : sp0.toNat % 16 = 0)
    (hroom : 768 ≤ sp0.toNat)
    (hstkPerm : ∀ p, stack e p → e.state.mem.canRead p 1 = true ∧ e.state.mem.canWrite p 1 = true)
    (hcl : e.prog.CodeLoaded s41.mem)
    (hrun : s41.status = .Running)
    (hpc : s41.pc = caller e + BitVec.ofNat 64 (4 * 50))
    (hsp : s41.sp = sp0 - 208#64)
    (hx18 : s41.readReg64 (argReg 18) = e.state.readReg64 (argReg 18))
    (hperm : ∀ p, s41.mem.perm p = e.state.mem.perm p ∧ (e.state.mem.isLazyFree p = false → s41.mem.isLazyFree p = false))
    (hsav29 : s41.mem.read64 (sp0 - 208#64) = e.state.readReg64 (.gpr 29#5))
    (hsav30 : s41.mem.read64 (sp0 - 200#64) = e.state.readReg64 (.gpr 30#5))
    (hsav : ∀ k : Nat, 19 ≤ k → k ≤ 28 →
      s41.mem.read64 (sp0 - BitVec.ofNat 64 (208 - 8 * (k - 17))) = e.state.readReg64 (argReg k)) :
    ∃ sRet evs,
      DWalk e.prog e.mkEvent 0 s41 sRet evs ∧
      evs = epiEvents (caller e) sp0 ∧
      evs.length = 7 ∧
      (∀ ev ∈ evs,
        ev.target = none ∧
        (∀ acc ∈ ev.accesses, ∀ i < acc.bytes, stack e (acc.address + BitVec.ofNat 64 i)) ∧
        (sp0 - ev.low).toNat ≤ 208) ∧
      sRet.status = .Running ∧
      sRet.mem = s41.mem ∧
      Returned e sRet ∧ sRet.readReg64 (.gpr 0#5) = s41.readReg64 (.gpr 0#5) := by
  have hsub208 : (sp0 - 208#64).toNat = sp0.toNat - 208 := bv_sub_toNat (by omega)
  have hspAl : s41.spAligned = true := spAligned_of_mod16 s41 (by rw [hsp, hsub208]; omega)
  have hcr : ∀ k : Nat, 120 ≤ k → k ≤ 208 → s41.mem.canRead (sp0 - BitVec.ofNat 64 k) 8 = true := by
    intro k hk1 hk2
    refine canRead8_of_perm_eq _ (fun j hj => (hperm _).1) (fun j hj => (hperm _).2) ?_
    refine Mem.canRead8_of_canRead1 _ _ (fun j hj => (hstkPerm _ (stack_of_sub_range e hsb _
      (by rw [hspEq, bv_add_toNat (by rw [bv_sub_toNat (by omega)]; omega), bv_sub_toNat (by omega)]; omega)
      (by rw [hspEq, bv_add_toNat (by rw [bv_sub_toNat (by omega)]; omega), bv_sub_toNat (by omega)]; omega))).1)
  have hf41 : e.prog.fetchMem s41.mem s41.pc = some i41 := by rw [hpc]; exact fetchRestored layout s41 hcl ⟨50, by decide⟩ i41 (by change decode 0xa94573fb#32 = _; rfl)
  obtain ⟨s42, hs42_def⟩ : ∃ s42, s42 = e.prog.evalInst i41 s41 := ⟨_, rfl⟩
  have hs42_eq : s42 = ((s41.writeReg64 (.gpr 27#5) (e.state.readReg64 (argReg 27))).writeReg64
      (.gpr 28#5) (e.state.readReg64 (argReg 28))).advancePC := by
    rw [hs42_def, layout.program, linkedProg, evalInst_ofWords]
    change Arm64.execInstWithSvc (Arm64.evalSvc Arm64.noSyscalls) (.ldp .W64 false (.gpr 27#5) (.gpr 28#5) (.Offset .sp 80#64)) s41 = _
    have ha := hsav 27 (by omega) (by omega); have hb := hsav 28 (by omega) (by omega)
    rw [exec_ldp_sp_off_x64 27#5 28#5 80#64 s41 hspAl
      (by rw [hsp, bv_sub_add_lt sp0 208 80 (by omega) (by omega)]; exact hcr 128 (by omega) (by omega))
      (by rw [hsp, bv_sub_add_lt sp0 208 80 (by omega) (by omega), bv_sub_add_lt sp0 128 8 (by omega) (by omega)]; exact hcr 120 (by omega) (by omega)),
      hsp, bv_sub_add_lt sp0 208 80 (by omega) (by omega), bv_sub_add_lt sp0 128 8 (by omega) (by omega), ha, hb]
  have h42_run : s42.status = .Running := by rw [hs42_eq]; exact hrun
  have h42_pc : s42.pc = caller e + BitVec.ofNat 64 (4 * 51) := by
    rw [hs42_eq]; change s41.pc + 4#64 = _; rw [hpc]; exact bv_caller_pc_step (caller e) 50
  have h42_sp : s42.sp = sp0 - 208#64 := by rw [hs42_eq]; exact hsp
  have h42_mem : s42.mem = s41.mem := by rw [hs42_eq]; rfl
  have h42_al : s42.spAligned = true := spAligned_of_mod16 s42 (by rw [h42_sp, hsub208]; omega)
  have hf42 : e.prog.fetchMem s42.mem s42.pc = some i42 := by
    rw [h42_mem, h42_pc]; exact fetchRestored layout s41 hcl ⟨51, by decide⟩ i42 (by change decode 0xa9446bf9#32 = _; rfl)
  obtain ⟨s43, hs43_def⟩ : ∃ s43, s43 = e.prog.evalInst i42 s42 := ⟨_, rfl⟩
  have hs43_eq : s43 = ((s42.writeReg64 (.gpr 25#5) (e.state.readReg64 (argReg 25))).writeReg64
      (.gpr 26#5) (e.state.readReg64 (argReg 26))).advancePC := by
    rw [hs43_def, layout.program, linkedProg, evalInst_ofWords]
    change Arm64.execInstWithSvc (Arm64.evalSvc Arm64.noSyscalls) (.ldp .W64 false (.gpr 25#5) (.gpr 26#5) (.Offset .sp 64#64)) s42 = _
    have ha := hsav 25 (by omega) (by omega); have hb := hsav 26 (by omega) (by omega)
    rw [exec_ldp_sp_off_x64 25#5 26#5 64#64 s42 h42_al
      (by rw [h42_mem, h42_sp, bv_sub_add_lt sp0 208 64 (by omega) (by omega)]; exact hcr 144 (by omega) (by omega))
      (by rw [h42_mem, h42_sp, bv_sub_add_lt sp0 208 64 (by omega) (by omega), bv_sub_add_lt sp0 144 8 (by omega) (by omega)]; exact hcr 136 (by omega) (by omega)),
      h42_mem, h42_sp, bv_sub_add_lt sp0 208 64 (by omega) (by omega), bv_sub_add_lt sp0 144 8 (by omega) (by omega), ha, hb]
  have h43_run : s43.status = .Running := by rw [hs43_eq]; exact h42_run
  have h43_pc : s43.pc = caller e + BitVec.ofNat 64 (4 * 52) := by
    rw [hs43_eq]; change s42.pc + 4#64 = _; rw [h42_pc]; exact bv_caller_pc_step (caller e) 51
  have h43_sp : s43.sp = sp0 - 208#64 := by rw [hs43_eq]; exact h42_sp
  have h43_mem : s43.mem = s41.mem := by rw [hs43_eq]; exact h42_mem
  have h43_al : s43.spAligned = true := spAligned_of_mod16 s43 (by rw [h43_sp, hsub208]; omega)
  have hf43 : e.prog.fetchMem s43.mem s43.pc = some i43 := by
    rw [h43_mem, h43_pc]; exact fetchRestored layout s41 hcl ⟨52, by decide⟩ i43 (by change decode 0xa94363f7#32 = _; rfl)
  obtain ⟨s44, hs44_def⟩ : ∃ s44, s44 = e.prog.evalInst i43 s43 := ⟨_, rfl⟩
  have hs44_eq : s44 = ((s43.writeReg64 (.gpr 23#5) (e.state.readReg64 (argReg 23))).writeReg64
      (.gpr 24#5) (e.state.readReg64 (argReg 24))).advancePC := by
    rw [hs44_def, layout.program, linkedProg, evalInst_ofWords]
    change Arm64.execInstWithSvc (Arm64.evalSvc Arm64.noSyscalls) (.ldp .W64 false (.gpr 23#5) (.gpr 24#5) (.Offset .sp 48#64)) s43 = _
    have ha := hsav 23 (by omega) (by omega); have hb := hsav 24 (by omega) (by omega)
    rw [exec_ldp_sp_off_x64 23#5 24#5 48#64 s43 h43_al
      (by rw [h43_mem, h43_sp, bv_sub_add_lt sp0 208 48 (by omega) (by omega)]; exact hcr 160 (by omega) (by omega))
      (by rw [h43_mem, h43_sp, bv_sub_add_lt sp0 208 48 (by omega) (by omega), bv_sub_add_lt sp0 160 8 (by omega) (by omega)]; exact hcr 152 (by omega) (by omega)),
      h43_mem, h43_sp, bv_sub_add_lt sp0 208 48 (by omega) (by omega), bv_sub_add_lt sp0 160 8 (by omega) (by omega), ha, hb]
  have h44_run : s44.status = .Running := by rw [hs44_eq]; exact h43_run
  have h44_pc : s44.pc = caller e + BitVec.ofNat 64 (4 * 53) := by
    rw [hs44_eq]; change s43.pc + 4#64 = _; rw [h43_pc]; exact bv_caller_pc_step (caller e) 52
  have h44_sp : s44.sp = sp0 - 208#64 := by rw [hs44_eq]; exact h43_sp
  have h44_mem : s44.mem = s41.mem := by rw [hs44_eq]; exact h43_mem
  have h44_al : s44.spAligned = true := spAligned_of_mod16 s44 (by rw [h44_sp, hsub208]; omega)
  have hf44 : e.prog.fetchMem s44.mem s44.pc = some i44 := by
    rw [h44_mem, h44_pc]; exact fetchRestored layout s41 hcl ⟨53, by decide⟩ i44 (by change decode 0xa9425bf5#32 = _; rfl)
  obtain ⟨s45, hs45_def⟩ : ∃ s45, s45 = e.prog.evalInst i44 s44 := ⟨_, rfl⟩
  have hs45_eq : s45 = ((s44.writeReg64 (.gpr 21#5) (e.state.readReg64 (argReg 21))).writeReg64
      (.gpr 22#5) (e.state.readReg64 (argReg 22))).advancePC := by
    rw [hs45_def, layout.program, linkedProg, evalInst_ofWords]
    change Arm64.execInstWithSvc (Arm64.evalSvc Arm64.noSyscalls) (.ldp .W64 false (.gpr 21#5) (.gpr 22#5) (.Offset .sp 32#64)) s44 = _
    have ha := hsav 21 (by omega) (by omega); have hb := hsav 22 (by omega) (by omega)
    rw [exec_ldp_sp_off_x64 21#5 22#5 32#64 s44 h44_al
      (by rw [h44_mem, h44_sp, bv_sub_add_lt sp0 208 32 (by omega) (by omega)]; exact hcr 176 (by omega) (by omega))
      (by rw [h44_mem, h44_sp, bv_sub_add_lt sp0 208 32 (by omega) (by omega), bv_sub_add_lt sp0 176 8 (by omega) (by omega)]; exact hcr 168 (by omega) (by omega)),
      h44_mem, h44_sp, bv_sub_add_lt sp0 208 32 (by omega) (by omega), bv_sub_add_lt sp0 176 8 (by omega) (by omega), ha, hb]
  have h45_run : s45.status = .Running := by rw [hs45_eq]; exact h44_run
  have h45_pc : s45.pc = caller e + BitVec.ofNat 64 (4 * 54) := by
    rw [hs45_eq]; change s44.pc + 4#64 = _; rw [h44_pc]; exact bv_caller_pc_step (caller e) 53
  have h45_sp : s45.sp = sp0 - 208#64 := by rw [hs45_eq]; exact h44_sp
  have h45_mem : s45.mem = s41.mem := by rw [hs45_eq]; exact h44_mem
  have h45_al : s45.spAligned = true := spAligned_of_mod16 s45 (by rw [h45_sp, hsub208]; omega)
  have hf45 : e.prog.fetchMem s45.mem s45.pc = some i45 := by
    rw [h45_mem, h45_pc]; exact fetchRestored layout s41 hcl ⟨54, by decide⟩ i45 (by change decode 0xa94153f3#32 = _; rfl)
  obtain ⟨s46, hs46_def⟩ : ∃ s46, s46 = e.prog.evalInst i45 s45 := ⟨_, rfl⟩
  have hs46_eq : s46 = ((s45.writeReg64 (.gpr 19#5) (e.state.readReg64 (argReg 19))).writeReg64
      (.gpr 20#5) (e.state.readReg64 (argReg 20))).advancePC := by
    rw [hs46_def, layout.program, linkedProg, evalInst_ofWords]
    change Arm64.execInstWithSvc (Arm64.evalSvc Arm64.noSyscalls) (.ldp .W64 false (.gpr 19#5) (.gpr 20#5) (.Offset .sp 16#64)) s45 = _
    have ha := hsav 19 (by omega) (by omega); have hb := hsav 20 (by omega) (by omega)
    rw [exec_ldp_sp_off_x64 19#5 20#5 16#64 s45 h45_al
      (by rw [h45_mem, h45_sp, bv_sub_add_lt sp0 208 16 (by omega) (by omega)]; exact hcr 192 (by omega) (by omega))
      (by rw [h45_mem, h45_sp, bv_sub_add_lt sp0 208 16 (by omega) (by omega), bv_sub_add_lt sp0 192 8 (by omega) (by omega)]; exact hcr 184 (by omega) (by omega)),
      h45_mem, h45_sp, bv_sub_add_lt sp0 208 16 (by omega) (by omega), bv_sub_add_lt sp0 192 8 (by omega) (by omega), ha, hb]
  have h46_run : s46.status = .Running := by rw [hs46_eq]; exact h45_run
  have h46_pc : s46.pc = caller e + BitVec.ofNat 64 (4 * 55) := by
    rw [hs46_eq]; change s45.pc + 4#64 = _; rw [h45_pc]; exact bv_caller_pc_step (caller e) 54
  have h46_sp : s46.sp = sp0 - 208#64 := by rw [hs46_eq]; exact h45_sp
  have h46_mem : s46.mem = s41.mem := by rw [hs46_eq]; exact h45_mem
  have h46_al : s46.spAligned = true := spAligned_of_mod16 s46 (by rw [h46_sp, hsub208]; omega)
  have hf46 : e.prog.fetchMem s46.mem s46.pc = some i46 := by
    rw [h46_mem, h46_pc]; exact fetchRestored layout s41 hcl ⟨55, by decide⟩ i46 (by change decode 0xa8cd7bfd#32 = _; rfl)
  obtain ⟨s47, hs47_def⟩ : ∃ s47, s47 = e.prog.evalInst i46 s46 := ⟨_, rfl⟩
  have hs47_eq : s47 = (((s46.writeReg64 .sp sp0).writeReg64
      (.gpr 29#5) (e.state.readReg64 (.gpr 29#5))).writeReg64
      (.gpr 30#5) (e.state.readReg64 (.gpr 30#5))).advancePC := by
    rw [hs47_def, layout.program, linkedProg, evalInst_ofWords]
    change Arm64.execInstWithSvc (Arm64.evalSvc Arm64.noSyscalls) (.ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 0xd0#64)) s46 = _
    rw [exec_ldp_sp_post_x64 29#5 30#5 0xd0#64 s46 h46_al
      (by rw [h46_mem, h46_sp]; exact hcr 208 (by omega) (by omega))
      (by rw [h46_mem, h46_sp, bv_sub_add_lt sp0 208 8 (by omega) (by omega)]; exact hcr 200 (by omega) (by omega)),
      h46_mem, h46_sp, bv_sub208_back sp0, bv_sub_add_lt sp0 208 8 (by omega) (by omega), hsav29, hsav30]
  have h47_run : s47.status = .Running := by rw [hs47_eq]; exact h46_run
  have h47_pc : s47.pc = caller e + BitVec.ofNat 64 (4 * 56) := by
    rw [hs47_eq]; change s46.pc + 4#64 = _; rw [h46_pc]; exact bv_caller_pc_step (caller e) 55
  have h47_sp : s47.sp = sp0 := by rw [hs47_eq]; rfl
  have h47_mem : s47.mem = s41.mem := by rw [hs47_eq]; exact h46_mem
  have hf47 : e.prog.fetchMem s47.mem s47.pc = some i47 := by
    rw [h47_mem, h47_pc]; exact fetchRestored layout s41 hcl ⟨56, by decide⟩ i47 (by change decode 0xd65f03c0#32 = _; rfl)
  obtain ⟨sRet, hsRet_def⟩ : ∃ sRet, sRet = e.prog.evalInst i47 s47 := ⟨_, rfl⟩
  have hsRet_eq : sRet = s47.setPC (e.state.readReg64 (.gpr 30#5)) := by
    rw [hsRet_def, layout.program, linkedProg, evalInst_ofWords]
    change Arm64.execInstWithSvc (Arm64.evalSvc Arm64.noSyscalls) (.ret (.gpr 30#5)) s47 = _
    rw [exec_ret_30, hs47_eq, readReg64_advancePC, writeReg64_readReg64_same _ _ (by decide)]
  have hw47 : DWalk e.prog e.mkEvent 0 s47 sRet [e.mkEvent i47 s47] := by
    rw [hsRet_def]; exact .last h47_run hf47 rfl (by rw [← hsRet_def, hsRet_eq, hs47_eq]; exact h46_run)
  have hw41 : DWalk e.prog e.mkEvent 0 s41 sRet
      [e.mkEvent i41 s41, e.mkEvent i42 s42, e.mkEvent i43 s43, e.mkEvent i44 s44,
       e.mkEvent i45 s45, e.mkEvent i46 s46, e.mkEvent i47 s47] :=
    .step hrun hf41 (by simp [i41, Lantern.Models.ARM64.isReturn])
      (by rw [← hs42_def, depthAfter_not_call_ret i41 0 rfl rfl]
          exact .step h42_run hf42 (by simp [i42, Lantern.Models.ARM64.isReturn])
            (by rw [← hs43_def, depthAfter_not_call_ret i42 0 rfl rfl]
                exact .step h43_run hf43 (by simp [i43, Lantern.Models.ARM64.isReturn])
                  (by rw [← hs44_def, depthAfter_not_call_ret i43 0 rfl rfl]
                      exact .step h44_run hf44 (by simp [i44, Lantern.Models.ARM64.isReturn])
                        (by rw [← hs45_def, depthAfter_not_call_ret i44 0 rfl rfl]
                            exact .step h45_run hf45 (by simp [i45, Lantern.Models.ARM64.isReturn])
                              (by rw [← hs46_def, depthAfter_not_call_ret i45 0 rfl rfl]
                                  exact .step h46_run hf46 (by simp [i46, Lantern.Models.ARM64.isReturn])
                                    (by rw [← hs47_def, depthAfter_not_call_ret i46 0 rfl rfl]; exact hw47))))))
  have h41_pc : s41.pc = caller e + BitVec.ofNat 64 (4 * 50) := hpc
  have h41_sp : s41.sp = sp0 - 208#64 := hsp
  have h47_sp' : s47.sp = sp0 := by rw [h47_sp]
  have hevs_eq : [e.mkEvent i41 s41, e.mkEvent i42 s42, e.mkEvent i43 s43, e.mkEvent i44 s44,
      e.mkEvent i45 s45, e.mkEvent i46 s46, e.mkEvent i47 s47] = epiEvents (caller e) sp0 := by
    rw [layout.event]
    simp only [epiEvents, evPairOff, evNoMem, lantern_sha256_short.mkEvent, i41, i42, i43, i44, i45, i46, i47, dataAccesses,
      Arm64.evalAddrMode, h41_pc, h41_sp, h42_pc, h42_sp, h43_pc, h43_sp, h44_pc, h44_sp, h45_pc, h45_sp,
      h46_pc, h46_sp, h47_pc, h47_sp',
      show s41.readReg64 .sp = s41.sp from rfl, show s42.readReg64 .sp = s42.sp from rfl,
      show s43.readReg64 .sp = s43.sp from rfl, show s44.readReg64 .sp = s44.sp from rfl,
      show s45.readReg64 .sp = s45.sp from rfl, show s46.readReg64 .sp = s46.sp from rfl,
      Arm64.MemWidth.bytes, Bool.false_eq_true, ↓reduceIte]
  refine ⟨sRet, _, hw41, hevs_eq, rfl, ?_, by rw [hsRet_eq]; exact h47_run,
    by rw [hsRet_eq]; exact h47_mem, ?_⟩
  · intro ev hev
    have hlow208 : (sp0 - (sp0 - 208#64)).toNat ≤ 208 := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hsub208]; omega)), hsub208]; omega
    have hstk_off : ∀ off : Nat, off ≤ 88 → ∀ i < 8,
        stack e ((sp0 - 208#64 + BitVec.ofNat 64 off) + BitVec.ofNat 64 i) := by
      intro off hoff i hi
      apply stack_of_sub_range e hsb
      · rw [hspEq, bv_add_toNat (by rw [bv_add_toNat (by rw [hsub208]; omega), hsub208]; omega),
          bv_add_toNat (by rw [hsub208]; omega), hsub208]; omega
      · rw [hspEq, bv_add_toNat (by rw [bv_add_toNat (by rw [hsub208]; omega), hsub208]; omega),
          bv_add_toNat (by rw [hsub208]; omega), hsub208]; omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [layout.event]; simp only [lantern_sha256_short.mkEvent, i41, dataAccesses, Arm64.evalAddrMode, hsp,
        show s41.readReg64 .sp = s41.sp from rfl, Arm64.MemWidth.bytes, Bool.false_eq_true, ↓reduceIte]
      refine ⟨trivial, ?_, hlow208⟩
      intro acc hacc i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      rcases hacc with rfl | rfl <;> dsimp only at hi
      · exact hstk_off 80 (by omega) i hi
      · simpa only [BitVec.add_assoc, show (80#64 : BitVec 64) + 8#64 = BitVec.ofNat 64 88 from rfl] using hstk_off 88 (by omega) i hi
    · rw [layout.event]; simp only [lantern_sha256_short.mkEvent, i42, dataAccesses, Arm64.evalAddrMode, h42_sp,
        show s42.readReg64 .sp = s42.sp from rfl, Arm64.MemWidth.bytes, Bool.false_eq_true, ↓reduceIte]
      refine ⟨trivial, ?_, hlow208⟩
      intro acc hacc i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      rcases hacc with rfl | rfl <;> dsimp only at hi
      · exact hstk_off 64 (by omega) i hi
      · simpa only [BitVec.add_assoc, show (64#64 : BitVec 64) + 8#64 = BitVec.ofNat 64 72 from rfl] using hstk_off 72 (by omega) i hi
    · rw [layout.event]; simp only [lantern_sha256_short.mkEvent, i43, dataAccesses, Arm64.evalAddrMode, h43_sp,
        show s43.readReg64 .sp = s43.sp from rfl, Arm64.MemWidth.bytes, Bool.false_eq_true, ↓reduceIte]
      refine ⟨trivial, ?_, hlow208⟩
      intro acc hacc i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      rcases hacc with rfl | rfl <;> dsimp only at hi
      · exact hstk_off 48 (by omega) i hi
      · simpa only [BitVec.add_assoc, show (48#64 : BitVec 64) + 8#64 = BitVec.ofNat 64 56 from rfl] using hstk_off 56 (by omega) i hi
    · rw [layout.event]; simp only [lantern_sha256_short.mkEvent, i44, dataAccesses, Arm64.evalAddrMode, h44_sp,
        show s44.readReg64 .sp = s44.sp from rfl, Arm64.MemWidth.bytes, Bool.false_eq_true, ↓reduceIte]
      refine ⟨trivial, ?_, hlow208⟩
      intro acc hacc i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      rcases hacc with rfl | rfl <;> dsimp only at hi
      · exact hstk_off 32 (by omega) i hi
      · simpa only [BitVec.add_assoc, show (32#64 : BitVec 64) + 8#64 = BitVec.ofNat 64 40 from rfl] using hstk_off 40 (by omega) i hi
    · rw [layout.event]; simp only [lantern_sha256_short.mkEvent, i45, dataAccesses, Arm64.evalAddrMode, h45_sp,
        show s45.readReg64 .sp = s45.sp from rfl, Arm64.MemWidth.bytes, Bool.false_eq_true, ↓reduceIte]
      refine ⟨trivial, ?_, hlow208⟩
      intro acc hacc i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      rcases hacc with rfl | rfl <;> dsimp only at hi
      · exact hstk_off 16 (by omega) i hi
      · simpa only [BitVec.add_assoc, show (16#64 : BitVec 64) + 8#64 = BitVec.ofNat 64 24 from rfl] using hstk_off 24 (by omega) i hi
    · rw [layout.event]; simp only [lantern_sha256_short.mkEvent, i46, dataAccesses, Arm64.evalAddrMode, h46_sp,
        show s46.readReg64 .sp = s46.sp from rfl, Arm64.MemWidth.bytes, Bool.false_eq_true, ↓reduceIte]
      refine ⟨trivial, ?_, hlow208⟩
      intro acc hacc i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      rcases hacc with rfl | rfl <;> dsimp only at hi
      · simpa using hstk_off 0 (by omega) i hi
      · simpa using hstk_off 8 (by omega) i hi
    · rw [layout.event]; simp only [lantern_sha256_short.mkEvent, i47, dataAccesses, h47_sp]
      exact ⟨trivial, by simp, by simp⟩
  · refine ⟨?_, ?_⟩
    · refine ⟨by rw [hsRet_eq]; rfl, by rw [hsRet_eq]; exact h47_sp.trans hspEq.symm, ?_, ?_⟩
      · intro k hk1 hk2
        rw [hsRet_eq, readReg64_setPC, hs47_eq, readReg64_advancePC]
        dsimp only [argReg]
        have h30 : BitVec.ofNat 5 k ≠ 30#5 := fun h => by have := congrArg BitVec.toNat h; simp at this; omega
        rw [writeReg64_readReg64_diff _ _ _ _ h30]
        by_cases hk29 : k = 29
        · subst hk29; rw [writeReg64_readReg64_same _ _ (by decide)]
        · have h29 : BitVec.ofNat 5 k ≠ 29#5 := fun h => by have := congrArg BitVec.toNat h; simp at this; omega
          rw [writeReg64_readReg64_diff _ _ _ _ h29, writeReg64_sp_readReg64_gpr]
          by_cases h19 : k = 19 ∨ k = 20
          · rw [hs46_eq, readReg64_advancePC]; rcases h19 with rfl | rfl
            · rw [writeReg64_readReg64_diff _ _ _ _ (by decide), writeReg64_readReg64_same _ _ (by decide)]; rfl
            · rw [writeReg64_readReg64_same _ _ (by decide)]; rfl
          · rw [hs46_eq, readReg64_advancePC,
              writeReg64_readReg64_diff _ _ _ _ (fun h => by have := congrArg BitVec.toNat h; simp at this; omega),
              writeReg64_readReg64_diff _ _ _ _ (fun h => by have := congrArg BitVec.toNat h; simp at this; omega)]
            by_cases h21 : k = 21 ∨ k = 22
            · rw [hs45_eq, readReg64_advancePC]; rcases h21 with rfl | rfl
              · rw [writeReg64_readReg64_diff _ _ _ _ (by decide), writeReg64_readReg64_same _ _ (by decide)]; rfl
              · rw [writeReg64_readReg64_same _ _ (by decide)]; rfl
            · rw [hs45_eq, readReg64_advancePC,
                writeReg64_readReg64_diff _ _ _ _ (fun h => by have := congrArg BitVec.toNat h; simp at this; omega),
                writeReg64_readReg64_diff _ _ _ _ (fun h => by have := congrArg BitVec.toNat h; simp at this; omega)]
              by_cases h23 : k = 23 ∨ k = 24
              · rw [hs44_eq, readReg64_advancePC]; rcases h23 with rfl | rfl
                · rw [writeReg64_readReg64_diff _ _ _ _ (by decide), writeReg64_readReg64_same _ _ (by decide)]; rfl
                · rw [writeReg64_readReg64_same _ _ (by decide)]; rfl
              · rw [hs44_eq, readReg64_advancePC,
                  writeReg64_readReg64_diff _ _ _ _ (fun h => by have := congrArg BitVec.toNat h; simp at this; omega),
                  writeReg64_readReg64_diff _ _ _ _ (fun h => by have := congrArg BitVec.toNat h; simp at this; omega)]
                by_cases h25 : k = 25 ∨ k = 26
                · rw [hs43_eq, readReg64_advancePC]; rcases h25 with rfl | rfl
                  · rw [writeReg64_readReg64_diff _ _ _ _ (by decide), writeReg64_readReg64_same _ _ (by decide)]; rfl
                  · rw [writeReg64_readReg64_same _ _ (by decide)]; rfl
                · rw [hs43_eq, readReg64_advancePC,
                    writeReg64_readReg64_diff _ _ _ _ (fun h => by have := congrArg BitVec.toNat h; simp at this; omega),
                    writeReg64_readReg64_diff _ _ _ _ (fun h => by have := congrArg BitVec.toNat h; simp at this; omega),
                    hs42_eq, readReg64_advancePC]
                  have hk2728 : k = 27 ∨ k = 28 := by omega
                  rcases hk2728 with rfl | rfl
                  · rw [writeReg64_readReg64_diff _ _ _ _ (by decide), writeReg64_readReg64_same _ _ (by decide)]; rfl
                  · rw [writeReg64_readReg64_same _ _ (by decide)]; rfl
      · rw [hsRet_eq, readReg64_setPC, hs47_eq, readReg64_advancePC]
        dsimp only [argReg]
        rw [writeReg64_readReg64_diff _ _ _ _ (by decide), writeReg64_readReg64_diff _ _ _ _ (by decide),
          writeReg64_sp_readReg64_gpr, hs46_eq, readReg64_advancePC,
          writeReg64_readReg64_diff _ _ _ _ (by decide), writeReg64_readReg64_diff _ _ _ _ (by decide),
          hs45_eq, readReg64_advancePC,
          writeReg64_readReg64_diff _ _ _ _ (by decide), writeReg64_readReg64_diff _ _ _ _ (by decide),
          hs44_eq, readReg64_advancePC,
          writeReg64_readReg64_diff _ _ _ _ (by decide), writeReg64_readReg64_diff _ _ _ _ (by decide),
          hs43_eq, readReg64_advancePC,
          writeReg64_readReg64_diff _ _ _ _ (by decide), writeReg64_readReg64_diff _ _ _ _ (by decide),
          hs42_eq, readReg64_advancePC,
          writeReg64_readReg64_diff _ _ _ _ (by decide), writeReg64_readReg64_diff _ _ _ _ (by decide)]
        exact hx18
    · rw [hsRet_eq, readReg64_setPC, hs47_eq, readReg64_advancePC]
      rw [writeReg64_readReg64_diff _ _ _ _ (by decide), writeReg64_readReg64_diff _ _ _ _ (by decide),
        writeReg64_sp_readReg64_gpr, hs46_eq, readReg64_advancePC,
        writeReg64_readReg64_diff _ _ _ _ (by decide), writeReg64_readReg64_diff _ _ _ _ (by decide),
        hs45_eq, readReg64_advancePC,
        writeReg64_readReg64_diff _ _ _ _ (by decide), writeReg64_readReg64_diff _ _ _ _ (by decide),
        hs44_eq, readReg64_advancePC,
        writeReg64_readReg64_diff _ _ _ _ (by decide), writeReg64_readReg64_diff _ _ _ _ (by decide),
        hs43_eq, readReg64_advancePC,
        writeReg64_readReg64_diff _ _ _ _ (by decide), writeReg64_readReg64_diff _ _ _ _ (by decide),
        hs42_eq, readReg64_advancePC,
        writeReg64_readReg64_diff _ _ _ _ (by decide), writeReg64_readReg64_diff _ _ _ _ (by decide)]

def epilogueEvents (base sp0 : BitVec 64) : List Event :=
  evNoMem base 49 (sp0 - 208#64) :: epiEvents base sp0

@[simp] theorem epilogueEvents_length (base sp0 : BitVec 64) :
    (epilogueEvents base sp0).length = 8 := rfl

theorem runEpilogue
    (e : Contract.Env) (layout : HasLinkedCode e) (sp0 : BitVec 64) (s41 : Arm64.State)
    (hspEq : e.state.sp = sp0) (hsb : e.stackBytes = 768) (hspAlign : sp0.toNat % 16 = 0)
    (hroom : 768 ≤ sp0.toNat)
    (hstkPerm : ∀ p, stack e p → e.state.mem.canRead p 1 = true ∧ e.state.mem.canWrite p 1 = true)
    (hcl : e.prog.CodeLoaded s41.mem)
    (hrun : s41.status = .Running)
    (hpc : s41.pc = caller e + BitVec.ofNat 64 (4 * 49))
    (hsp : s41.sp = sp0 - 208#64)
    (hx18 : s41.readReg64 (argReg 18) = e.state.readReg64 (argReg 18))
    (hperm : ∀ p, s41.mem.perm p = e.state.mem.perm p ∧ (e.state.mem.isLazyFree p = false → s41.mem.isLazyFree p = false))
    (hsav29 : s41.mem.read64 (sp0 - 208#64) = e.state.readReg64 (.gpr 29#5))
    (hsav30 : s41.mem.read64 (sp0 - 200#64) = e.state.readReg64 (.gpr 30#5))
    (hsav : ∀ k : Nat, 19 ≤ k → k ≤ 28 →
      s41.mem.read64 (sp0 - BitVec.ofNat 64 (208 - 8 * (k - 17))) = e.state.readReg64 (argReg k)) :
    ∃ sRet evs,
      DWalk e.prog e.mkEvent 0 s41 sRet evs ∧
      evs = epilogueEvents (caller e) sp0 ∧
      evs.length = 8 ∧
      (∀ ev ∈ evs,
        ev.target = none ∧
        (∀ acc ∈ ev.accesses, ∀ i < acc.bytes, stack e (acc.address + BitVec.ofNat 64 i)) ∧
        (sp0 - ev.low).toNat ≤ 208) ∧
      sRet.status = .Running ∧
      sRet.mem = s41.mem ∧
      Returned e sRet ∧ sRet.readReg64 (.gpr 0#5) = 0#64 := by
  let ins : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
  let t := (s41.writeReg64 (.gpr 0#5) 0#64).advancePC
  have fetched : e.prog.fetchMem s41.mem s41.pc = some ins := by
    rw [hpc]
    exact fetchRestored layout s41 hcl ⟨49, by decide⟩ ins
      (by change decode 0xd2800000#32 = _; rfl)
  have step : e.prog.evalInst ins s41 = t := by
    rw [layout.program, linkedProg, evalInst_ofWords]
    exact exec_movz_64 (.gpr 0#5) 0#16 s41
  have tpc : t.pc = caller e + BitVec.ofNat 64 (4 * 50) := by
    change s41.pc + 4#64 = _
    rw [hpc]
    exact bv_caller_pc_step (caller e) 49
  have tx18 : t.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
    unfold t
    rw [readReg64_advancePC]
    rw [show argReg 18 = .gpr 18#5 from rfl, writeReg64_readReg64_diff _ _ _ _ (by decide)]
    exact hx18
  obtain ⟨sRet, events, ran, shape, length, bounds, alive, mem, ret, status⟩ :=
    runRestore e layout sp0 t hspEq hsb hspAlign hroom hstkPerm hcl hrun tpc hsp tx18
      hperm hsav29 hsav30 hsav
  have eventEq : e.mkEvent ins s41 = evNoMem (caller e) 49 (sp0 - 208#64) := by
    rw [layout.event]
    simp [lantern_sha256_short.mkEvent, ins, evNoMem, dataAccesses, hpc, hsp]
  refine ⟨sRet, e.mkEvent ins s41 :: events, ?_, ?_, ?_, ?_, alive, mem, ret, ?_⟩
  · exact .step hrun fetched (by decide) (by rw [step]; exact ran)
  · rw [eventEq, shape]; rfl
  · simp [length]
  · intro ev hev
    rcases List.mem_cons.mp hev with he | he
    · rw [he, eventEq]
      refine ⟨rfl, by simp [evNoMem], ?_⟩
      unfold evNoMem
      rw [show sp0 - (sp0 - 208#64) = 208#64 by bv_omega]
      decide
    · exact bounds ev he
  · rw [status]
    change (s41.writeReg64 (.gpr 0#5) 0#64).readReg64 (.gpr 0#5) = 0#64
    exact writeReg64_readReg64_same s41 0#5 (by decide) 0#64

end Lantern.Proofs.ARM64.lantern_merkle_add
