import LanternProofs.RISCV64.ProposerReward.Memory

noncomputable section
namespace Lantern.Proofs.RISCV64.ProposerReward

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

open Lantern.Reference.GetProposerReward

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

set_option maxRecDepth 120000
set_option linter.unusedSimpArgs false

open _root_.Lantern.Proofs.RISCV64.BaseReward (access0_of_mod2_local sail_update_even retire_store_8_expanded signExtend_auipc_shift
  read64Mem_congr read64Mem_store64Mem apart_of_not_both_within apart_zero_of_mod8 addr_add_nat pc_step
  cpuPut_reg_ne cpuPut_reg_eq lp64d_preserved_ne mask1_eq_of_even canReadSpan_of ramWindow_of_canRead8
  byteIn Saved)
open _root_.Lantern.RISCV64.lantern_get_total_active_balance (isRet isCall SailDWalk iAuipc iJalr)

open _root_.Lantern.Proofs.RISCV64.ValidatorReward (slotCode epochByte)

private theorem chain (u : SailMachine) (c : CPU) (spc : c.reg 2#5 = frame env sample)
    (mem : ∀ p, ¬stack env p → c.mem p = env.cpu.mem p) :
    ValidatorReward.Layout (child env site u c) (args env sample) site.base := by
  have top : (c.reg 2#5).toNat = 0x8fffffe0 := by rw [spc];rfl
  have low (p : Addr) (hi : p.toNat < 0x800bfa00) : c.mem p = env.cpu.mem p := by
    apply mem
    change ¬(0x90000000 - 224 ≤ p.toNat ∧ p.toNat < 0x90000000)
    omega
  have codePerm (p : Addr) (lo : 0x80000000 ≤ p.toNat) (hi : p.toNat < 0x800bfa00) :
      cr p 1 = true ∧ ¬stack (child env site u c) p ∧ ¬Within 0x800bfa00 108 p ∧ ¬cw p 1 = true := by
    change cr p 1 = true ∧ ¬((c.reg 2#5).toNat - 192 ≤ p.toNat ∧ p.toNat < (c.reg 2#5).toNat) ∧
      ¬Within 0x800bfa00 108 p ∧ ¬cw p 1 = true
    refine ⟨decide_eq_true (by unfold RAMWindow; omega),by omega,by unfold Within; omega,?_⟩
    intro h
    have : 0x81000000 ≤ p.toNat := (show RAMWindow p 1 ∧ 0x81000000 ≤ p.toNat from of_decide_eq_true h).2
    omega
  have rootBytes (i : Nat) (hi : i < 50) :
    c.mem (site.base.root + BitVec.ofNat 64 i) = _root_.Lantern.Proofs.RISCV64.lantern_integer_squareroot.linkedByte i := by
    refine (low _ ?_).trans (rootBytes i hi)
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,show site.base.root.toNat = 0x800bf000 from rfl]
    omega
  have activeBytes (i : Nat) (hi : i < 226) :
    c.mem (site.base.callee + BitVec.ofNat 64 i) = _root_.Lantern.RISCV64.lantern_get_total_active_balance.linkedByte .minimal site.base.hi1 site.base.lo1 i := by
    refine (low _ ?_).trans (activeBytes i hi)
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,show site.base.callee.toNat = 0x800bf6e0 from rfl]
    omega
  have epochBytes (i : Nat) (hi : i < 22) :
    c.mem (site.base.epoch + BitVec.ofNat 64 i) = epochByte site.base i := by
    refine (low _ ?_).trans (epochBytes i hi)
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,show site.base.epoch.toNat = 0x800bf4b0 from rfl]
    omega
  have slotBytes (i : Nat) (hi : i < 10) :
    c.mem (site.base.slot + BitVec.ofNat 64 i) = (slotCode site.base)[i]!.toBitVec := by
    refine (low _ ?_).trans (slotBytes i hi)
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,show site.base.slot.toNat = 0x800bf2f0 from rfl]
    omega
  have no (hk : site.base.k = false) : False := by cases hk
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun _ hp => of_decide_eq_true hp,rfl,
    ?_,fun _ => by change ((0x800bfa00 : Addr) + 28#64 + (site.sh.signExtend 64 <<< 12)) + site.sl.signExtend 64 = site.root;decide,fun p => (no p).elim,fun p => (no p).elim,fun p => (no p).elim,
    fun p => (no p).elim,fun p => (no p).elim,fun p => (no p).elim,fun p => (no p).elim,rfl,by decide,by decide,?_,rootBytes,?_,rfl,by decide,by decide,activeBytes,?_,by decide,by decide,rfl,rfl,by decide,by decide,?_,
    epochBytes,by decide,by decide,?_,slotBytes,?_,by decide,by decide,?_,?_⟩
  · change ((0x800bfa00 : Addr) + 14#64 + (site.base.ph.signExtend 64 <<< 12)) + site.base.pl.signExtend 64 = site.base.callee
    decide
  · intro p hp
    change Within 0x800bf000 52 p at hp
    unfold Within at hp
    obtain ⟨r,s,i,w⟩ := codePerm p (by omega) (by omega)
    exact ⟨r,s,i,w,by change ¬Within 0x800bf6e0 228 p; unfold Within; omega,
      by change ¬Within 0x800bf4b0 24 p; unfold Within; omega,
      by change ¬Within 0x800bf2f0 12 p; unfold Within; omega⟩
  · intro p hp
    exact (show RAMWindow p 1 ∧ 0x81000000 ≤ p.toNat from of_decide_eq_true hp).1
  · intro p hp
    change Within 0x800bf6e0 228 p at hp
    unfold Within at hp
    exact codePerm p (by omega) (by omega)
  · intro p hp
    change Within 0x800bf4b0 24 p at hp
    unfold Within at hp
    obtain ⟨r,s,i,w⟩ := codePerm p (by omega) (by omega)
    exact ⟨r,s,by change ¬Within 0x800bf6e0 228 p; unfold Within; omega,w,i⟩
  · intro p hp
    change Within 0x800bf2f0 12 p at hp
    unfold Within at hp
    obtain ⟨r,s,i,w⟩ := codePerm p (by omega) (by omega)
    exact ⟨r,s,by change ¬Within 0x800bf6e0 228 p; unfold Within; omega,
      by change ¬Within 0x800bf4b0 24 p; unfold Within; omega,w,i⟩
  · intro p hp
    change ¬((c.reg 2#5).toNat - 192 ≤ p.toNat ∧ p.toNat < (c.reg 2#5).toNat)
    change (Within 0x81000000 0x39c8 p ∨ Within 0x82000000 40 p ∨ Within 0x8fffffe8 8 p) ∨
      Within 0x82200000 8 p at hp
    unfold Within at hp
    omega
  · intro p hp
    change Within 0x81000000 0x39c8 p at hp
    unfold Within at hp
    exact decide_eq_true (by unfold RAMWindow; omega)
  · intro p hp
    change Within 0x82000000 40 p at hp
    unfold Within at hp
    change cr p 1 = true ∧ cw p 1 = true
    exact ⟨decide_eq_true (by unfold RAMWindow; omega),decide_eq_true (by unfold RAMWindow; omega)⟩

private theorem codePerm (p : Addr) (lo : 0x80000000 ≤ p.toNat)
    (hi : p.toNat < 0x800bfc00) : env.canRead p 1 = true ∧ ¬stack env p ∧
      ¬image env p ∧ ¬env.canWrite p 1 = true := by
  change cr p 1 = true ∧ ¬(0x90000000 - 224 ≤ p.toNat ∧ p.toNat < 0x90000000) ∧
    ¬Within 0x800bfc00 40 p ∧ ¬cw p 1 = true
  refine ⟨decide_eq_true (by unfold RAMWindow; omega),by omega,by unfold Within; omega,?_⟩
  intro h
  have : 0x81000000 ≤ p.toNat := (show RAMWindow p 1 ∧ 0x81000000 ≤ p.toNat from of_decide_eq_true h).2
  omega

private theorem placement (c : CPU) :
    (mkEnv c).placed = (RAMWindow (mkEnv c).base 42 ∧ (mkEnv c).base.toNat % 4 = 0 ∧
      Loaded (mkEnv c) site c) := rfl

private theorem wLayout : Layout env sample site := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,placement cpu,rfl,fun _ hp => of_decide_eq_true hp,rfl,
    ?_,rfl,by decide,by decide,?_,baseBytes,chain,?_,?_,by decide,by decide,?_,?_⟩
  · change ((0x800bfc00 : Addr) + 8#64 + (site.high.signExtend 64 <<< 12)) + site.low.signExtend 64 = site.target
    decide
  · intro p hp
    change Within 0x800bfa00 110 p at hp
    unfold Within at hp
    exact codePerm p (by omega) (by omega)
  · intro p hp
    exact (show RAMWindow p 1 ∧ 0x81000000 ≤ p.toNat from of_decide_eq_true hp).1
  · intro p hp
    change ¬(0x90000000 - 224 ≤ p.toNat ∧ p.toNat < 0x90000000)
    simp only [argumentByte,GetBaseReward.argumentByte,Lantern.Reference.GetTotalActiveBalance.argumentByte,sample,Within] at hp
    omega
  · intro p hp
    change Within 0x81000000 0x39c8 p at hp
    unfold Within at hp
    exact decide_eq_true (by unfold RAMWindow; omega)
  · intro p hp
    change Within 0x82000000 40 p at hp
    unfold Within at hp
    change cr p 1 = true ∧ cw p 1 = true
    exact ⟨decide_eq_true (by unfold RAMWindow; omega),decide_eq_true (by unfold RAMWindow; omega)⟩

theorem nonVacuity : ∃ e m, ∃ a : Args, spec.entry m a ∧ machine.admissible e m a := by
  refine ⟨env,cells.data,sample,entry,?_,site,wLayout⟩
  refine {
    board := scalarStateInit_board cpu.pc cpu.reg cells.ram
    view := view
    placed := by
      rw [wLayout.placed]
      exact ⟨by change RAMWindow 0x800bfc00 42; decide,by change (0x800bfc00 : Nat) % 4 = 0;decide,ownBytes⟩
    imageRead := ?_
    memory := fun _ => rfl
    pc := rfl
    argCount := by decide
    argRegs := ?_
    argFit := ?_
    spAligned := by change (0x90000000 : Nat) % 16 = 0; decide
    stackBound := rfl
    stackRAM := by change 0x80000000 + 224 ≤ 0x90000000 ∧ 0x90000000 ≤ 0x100000000; decide
    raEven := by change (0x80001000 : Nat) % 2 = 0;decide
    stackApart := ?_
    dataApart := ?_
    stackPerm := ?_
    readPerm := ?_
    writePerm := ?_ }
  · intro p hp
    change Within 0x800bfc00 42 p at hp
    unfold Within at hp
    exact decide_eq_true (by unfold RAMWindow; omega)
  · intro i hi
    change i < 4 at hi
    match i with
    | 0 | 1 | 2 | 3 => rfl
    | _ + 4 => omega
  · intro x hx
    simp only [argsList,GetBaseReward.argsList,sample,List.mem_cons,List.not_mem_nil,or_false] at hx
    omega
  · intro p hp
    change 0x90000000 - 224 ≤ p.toNat ∧ p.toNat < 0x90000000 at hp
    refine ⟨?_,fun h => ?_,?_⟩
    · change ¬Within 0x800bfc00 40 p; unfold Within; omega
    · have := readRange p h; omega
    · change ¬Within 0x83000000 8 p; unfold Within; omega
  · intro p hp
    change Within 0x83000000 8 p at hp
    change ¬Within 0x800bfc00 40 p
    unfold Within at hp ⊢
    omega
  · intro p hp
    change 0x90000000 - 224 ≤ p.toNat ∧ p.toNat < 0x90000000 at hp
    change cr p 1 = true ∧ cw p 1 = true
    exact ⟨decide_eq_true (by unfold RAMWindow; omega),decide_eq_true (by unfold RAMWindow; omega)⟩
  · intro p hp
    have := readRange p hp
    exact decide_eq_true (by unfold RAMWindow; omega)
  · intro p hp
    change Within 0x83000000 8 p at hp
    unfold Within at hp
    change cr p 1 = true ∧ cw p 1 = true
    exact ⟨decide_eq_true (by unfold RAMWindow; omega),decide_eq_true (by unfold RAMWindow; omega)⟩

end Lantern.Proofs.RISCV64.ProposerReward
