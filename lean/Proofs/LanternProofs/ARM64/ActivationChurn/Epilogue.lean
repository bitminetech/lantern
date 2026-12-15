import LanternProofs.ARM64.ActivationChurn.Invoke

namespace Lantern.Proofs.ARM64.ActivationChurn

open Lantern.Proofs.ARM64.BalanceChurn (bv64_add_add bv64_sub48_add48 bv64_sub48_add8 bv64_sub48_add_j_toNat bv64_sub48_aligned bv64_sub_add_j canRead_of_perm_mono dwalk_flat_step_state readReg64_advancePC readReg64_setPC)
open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ActivationChurn Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem


variable {k : Kind} {e : Contract.Env} {m : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s : Arm64.State}

def epilogue (k : Kind) (base sp : BitVec 64) : List Event :=
  [⟨base + BitVec.ofNat 64 (tailPC k),sp - 48#64,[⟨false,sp - 48#64,8⟩,⟨false,sp - 40#64,8⟩],none⟩,
   ⟨base + BitVec.ofNat 64 (tailPC k + 4),sp,[],none⟩]

structure Exit (k : Kind) (e : Contract.Env) (s : Arm64.State) : Prop where
  run : s.status = .Running
  pc : s.pc = e.base + BitVec.ofNat 64 (tailPC k)
  sp : s.sp = e.state.sp - 48#64
  saved : ∀ i, 18 ≤ i → i ≤ 28 → s.readReg64 (argReg i) = e.state.readReg64 (argReg i)
  fp : s.mem.read64 (e.state.sp - 48#64) = e.state.readReg64 (argReg 29)
  lr : s.mem.read64 (e.state.sp - 40#64) = e.state.readReg64 (argReg 30)
  perm : ∀ p, s.mem.perm p = e.state.mem.perm p
  lazy : ∀ p, e.state.mem.isLazyFree p = false → s.mem.isLazyFree p = false
  loaded : e.prog.CodeLoaded s.mem

namespace BalanceCode

theorem endCall (h : Layout .balance e a l) (hadm : Valid .balance e m a) (ex : Exit .balance e s) :
    ∃ f, DWalk e.prog e.mkEvent 0 s f (epilogue .balance e.base e.state.sp) ∧
      f.mem = s.mem ∧ f.readReg64 (argReg 0) = s.readReg64 (argReg 0) ∧ Returned e f := by
  let s0 := e.state
  let s12 := s
  have hProg := h.code
  have hs12_pc : s12.pc = e.base + 60#64 := ex.pc
  have hs12_sp : s12.sp = s0.sp - 48#64 := ex.sp
  have hs12_run := ex.run
  have hs12_read_x29 : s12.mem.read64 (s0.sp - 48#64) = s0.readReg64 (argReg 29) := ex.fp
  have hs12_read_x30 : s12.mem.read64 (s0.sp - 40#64) = s0.readReg64 (argReg 30) := ex.lr
  have hsp48 : 48 ≤ e.state.sp.toNat := Nat.le_trans (by decide : 48 ≤ 160) hadm.stackRoom
  have hsp48_aligned := bv64_sub48_aligned e.state.sp hsp48 hadm.spAligned
  have hfetchAt := caller_fetchAt hProg
  have hstackBytes : e.stackBytes = 160 := hadm.stackBytes
  have hsp48_eval : 48 ≤ s0.sp.toNat := hsp48
  have hstackIn : ∀ j < 48, stack e (s0.sp - 48#64 + BitVec.ofNat 64 j) := by
    intro j hj; unfold stack; rw [hstackBytes]; dsimp only [s0]
    rw [bv64_sub48_add_j_toNat e.state.sp hsp48_eval j hj]; omega

  have hf12 : e.prog.fetchMem s12.mem s12.pc = some i15 := by
    rw [hs12_pc]
    exact hfetchAt ⟨15,by decide⟩ s12.mem (hProg ▸ ex.loaded) i15 (dec15 _ _)
  have hs12_cr_a : s12.mem.canRead (s0.sp - 48#64) 8 = true := by
    apply canRead_of_perm_mono ex.perm ex.lazy
    exact canRead8_of_canRead1 s0.mem (s0.sp - 48#64) fun j hj =>
      (hadm.stackPerm _ (hstackIn j (by omega))).1
  have hs12_cr_b : s12.mem.canRead (s0.sp - 40#64) 8 = true := by
    apply canRead_of_perm_mono ex.perm ex.lazy
    exact canRead8_of_canRead1 s0.mem (s0.sp - 40#64) fun j hj => by
      have ha : s0.sp - 40#64 + BitVec.ofNat 64 j = s0.sp - 48#64 + BitVec.ofNat 64 (8 + j) := bv64_sub_add_j s0.sp 48 40 8 j rfl
      rw [ha]; exact (hadm.stackPerm _ (hstackIn (8 + j) (by omega))).1
  obtain ⟨s13, hs13_def⟩ : ∃ s13, s13 = e.prog.evalInst i15 s12 := ⟨_, rfl⟩
  have hs13_eq : s13 = (((s12.writeReg64 .sp s0.sp).writeReg64 (.gpr 29#5) (s0.readReg64 (argReg 29))).writeReg64
      (.gpr 30#5) (s0.readReg64 (argReg 30))).advancePC := by
    rw [hs13_def]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, i15, execLdp]
    have hspA : checkAddrSPAligned s12 (.PostIndex .sp 48#64) = true := by
      unfold checkAddrSPAligned AddrMode.baseReg; change s12.spAligned = true
      unfold Arm64.State.spAligned; rw [hs12_sp]; exact hsp48_aligned
    have hea : evalAddrMode s12 (.PostIndex .sp 48#64) = (s0.sp - 48#64, some (.sp, s0.sp)) := by
      simp [evalAddrMode, State.readReg64, hs12_sp, bv64_sub48_add48]
    simp only [hspA, hea, Bool.not_true, Bool.false_eq_true, ↓reduceIte, MemWidth.bytes,
      bv64_sub48_add8, hs12_cr_a, hs12_cr_b, Arm64.Memory.readSized, hs12_read_x29, hs12_read_x30, argReg]
    rfl
  have hs13_run : s13.status = .Running := by rw [hs13_eq]; exact hs12_run
  have hs13_pc : s13.pc = e.base + 64#64 := by
    rw [hs13_eq]; simp only [State.advancePC, State.writeReg64, hs12_pc]; exact bv64_add_add e.base 60#64 4#64 64#64 rfl
  have hs13_sp : s13.sp = s0.sp := by rw [hs13_eq]; rfl
  have hs13_mem : s13.mem = s12.mem := by rw [hs13_eq]; rfl
  have hf13 : e.prog.fetchMem s13.mem s13.pc = some i16 := by
    rw [hs13_pc, hs13_mem]; exact hfetchAt ⟨16, by decide⟩ s12.mem (hProg ▸ ex.loaded) i16 (dec16 _ _)
  obtain ⟨f, hf_def⟩ : ∃ f, f = e.prog.evalInst i16 s13 := ⟨_, rfl⟩
  have hf_eq : f = s13.setPC (s13.readReg64 (.gpr 30#5)) := hf_def
  have hf_run : f.status = .Running := by rw [hf_eq]; exact hs13_run
  have hf_mem : f.mem = s12.mem := by rw [hf_eq]; exact hs13_mem
  have hf_pc : f.pc = Contract.ret e := by
    rw [hf_eq, hs13_eq]
    change (((s12.writeReg64 .sp s0.sp).writeReg64 (.gpr 29#5) (s0.readReg64 (argReg 29))).writeReg64
      (.gpr 30#5) (s0.readReg64 (argReg 30))).advancePC.readReg64 (.gpr 30#5) = Contract.ret e
    rw [readReg64_advancePC, writeReg64_readReg64_same _ 30#5 (by decide)]; rfl
  have hf_sp : f.sp = s0.sp := by rw [hf_eq, hs13_eq]; rfl

  have hx : f.readReg64 (argReg 0) = s12.readReg64 (argReg 0) := by rw [hf_eq,hs13_eq]; rfl
  have hf_saved : (∀ k, 19 ≤ k → k ≤ 29 → f.readReg64 (argReg k) = s0.readReg64 (argReg k)) ∧
      f.readReg64 (argReg 18) = s0.readReg64 (argReg 18) := by
    have h1828 : ∀ k, 18 ≤ k → k ≤ 28 → f.readReg64 (argReg k) = s0.readReg64 (argReg k) := by
      intro k hk1 hk2
      have hne29 : BitVec.ofNat 5 k ≠ 29#5 := by
        intro heq; have hn := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 5)] at hn; omega
      have hne30 : BitVec.ofNat 5 k ≠ 30#5 := by
        intro heq; have hn := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 5)] at hn; omega
      rw [hf_eq, hs13_eq, readReg64_setPC, readReg64_advancePC]
      change (((s12.writeReg64 .sp s0.sp).writeReg64 (.gpr 29#5) (s0.readReg64 (argReg 29))).writeReg64
        (.gpr 30#5) (s0.readReg64 (argReg 30))).readReg64 (.gpr (BitVec.ofNat 5 k)) = _
      rw [writeReg64_readReg64_diff _ 30#5 (BitVec.ofNat 5 k) _ hne30,
        writeReg64_readReg64_diff _ 29#5 (BitVec.ofNat 5 k) _ hne29]
      change s12.readReg64 (.gpr (BitVec.ofNat 5 k)) = _

      exact ex.saved k hk1 hk2
    refine ⟨fun k hk1 hk2 => ?_, h1828 18 (by omega) (by omega)⟩
    by_cases hk29 : k = 29
    · subst hk29
      rw [hf_eq, hs13_eq, readReg64_setPC, readReg64_advancePC]
      change (((s12.writeReg64 .sp s0.sp).writeReg64 (.gpr 29#5) (s0.readReg64 (argReg 29))).writeReg64
        (.gpr 30#5) (s0.readReg64 (argReg 30))).readReg64 (.gpr 29#5) = s0.readReg64 (argReg 29)
      rw [writeReg64_readReg64_diff _ 30#5 29#5 _ (by decide), writeReg64_readReg64_same _ 29#5 (by decide)]
    · exact h1828 k (by omega) (by omega)
  have hret : Returned e f := ⟨hf_pc, hf_sp, hf_saved.1, hf_saved.2⟩

  have he1 : e.mkEvent i15 s12 = ⟨e.base + 60#64,s0.sp - 48#64,
      [⟨false,s0.sp - 48#64,8⟩,⟨false,s0.sp - 40#64,8⟩],none⟩ := by
    rw [h.events]
    dsimp only [mkEvent,lantern_get_total_active_balance.mkEvent,i15,dataAccesses,evalAddrMode,State.readReg64]
    simp only [Bool.false_eq_true,ite_false]
    rw [hs12_pc,hs12_sp,bv64_sub48_add8]
  have he2 : e.mkEvent i16 s13 = ⟨e.base + 64#64,s0.sp,[],none⟩ := by
    rw [h.events]
    dsimp only [mkEvent,lantern_get_total_active_balance.mkEvent,i16,dataAccesses]
    rw [hs13_pc,hs13_sp]
  have last : DWalk e.prog e.mkEvent 0 s13 f [e.mkEvent i16 s13] :=
    hf_def ▸ .last hs13_run hf13 rfl (hf_def ▸ hf_run)
  have walk := dwalk_flat_step_state hs12_run hf12 rfl rfl hs13_def last
  rw [he1,he2] at walk
  exact ⟨f,walk,hf_mem,hx,hret⟩

end BalanceCode

namespace ExitCode

theorem endCall (h : Layout .exit e a l) (hadm : Valid .exit e m a) (ex : Exit .exit e s) :
    ∃ f, DWalk e.prog e.mkEvent 0 s f (epilogue .exit e.base e.state.sp) ∧
      f.mem = s.mem ∧ f.readReg64 (argReg 0) = s.readReg64 (argReg 0) ∧ Returned e f := by
  let s0 := e.state
  let s12 := s
  have hProg := h.code
  have hs12_pc : s12.pc = e.base + 52#64 := ex.pc
  have hs12_sp : s12.sp = s0.sp - 48#64 := ex.sp
  have hs12_run := ex.run
  have hs12_read_x29 : s12.mem.read64 (s0.sp - 48#64) = s0.readReg64 (argReg 29) := ex.fp
  have hs12_read_x30 : s12.mem.read64 (s0.sp - 40#64) = s0.readReg64 (argReg 30) := ex.lr
  have hsp48 : 48 ≤ e.state.sp.toNat := Nat.le_trans (by decide : 48 ≤ 160) hadm.stackRoom
  have hsp48_aligned := bv64_sub48_aligned e.state.sp hsp48 hadm.spAligned
  have hfetchAt := caller_fetchAt hProg
  have hstackBytes : e.stackBytes = 160 := hadm.stackBytes
  have hsp48_eval : 48 ≤ s0.sp.toNat := hsp48
  have hstackIn : ∀ j < 48, stack e (s0.sp - 48#64 + BitVec.ofNat 64 j) := by
    intro j hj; unfold stack; rw [hstackBytes]; dsimp only [s0]
    rw [bv64_sub48_add_j_toNat e.state.sp hsp48_eval j hj]; omega

  have hf12 : e.prog.fetchMem s12.mem s12.pc = some i13 := by
    rw [hs12_pc]
    exact hfetchAt ⟨13,by decide⟩ s12.mem (hProg ▸ ex.loaded) i13 (dec13 _ _)
  have hs12_cr_a : s12.mem.canRead (s0.sp - 48#64) 8 = true := by
    apply canRead_of_perm_mono ex.perm ex.lazy
    exact canRead8_of_canRead1 s0.mem (s0.sp - 48#64) fun j hj =>
      (hadm.stackPerm _ (hstackIn j (by omega))).1
  have hs12_cr_b : s12.mem.canRead (s0.sp - 40#64) 8 = true := by
    apply canRead_of_perm_mono ex.perm ex.lazy
    exact canRead8_of_canRead1 s0.mem (s0.sp - 40#64) fun j hj => by
      have ha : s0.sp - 40#64 + BitVec.ofNat 64 j = s0.sp - 48#64 + BitVec.ofNat 64 (8 + j) := bv64_sub_add_j s0.sp 48 40 8 j rfl
      rw [ha]; exact (hadm.stackPerm _ (hstackIn (8 + j) (by omega))).1
  obtain ⟨s13, hs13_def⟩ : ∃ s13, s13 = e.prog.evalInst i13 s12 := ⟨_, rfl⟩
  have hs13_eq : s13 = (((s12.writeReg64 .sp s0.sp).writeReg64 (.gpr 29#5) (s0.readReg64 (argReg 29))).writeReg64
      (.gpr 30#5) (s0.readReg64 (argReg 30))).advancePC := by
    rw [hs13_def]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, i13, execLdp]
    have hspA : checkAddrSPAligned s12 (.PostIndex .sp 48#64) = true := by
      unfold checkAddrSPAligned AddrMode.baseReg; change s12.spAligned = true
      unfold Arm64.State.spAligned; rw [hs12_sp]; exact hsp48_aligned
    have hea : evalAddrMode s12 (.PostIndex .sp 48#64) = (s0.sp - 48#64, some (.sp, s0.sp)) := by
      simp [evalAddrMode, State.readReg64, hs12_sp, bv64_sub48_add48]
    simp only [hspA, hea, Bool.not_true, Bool.false_eq_true, ↓reduceIte, MemWidth.bytes,
      bv64_sub48_add8, hs12_cr_a, hs12_cr_b, Arm64.Memory.readSized, hs12_read_x29, hs12_read_x30, argReg]
    rfl
  have hs13_run : s13.status = .Running := by rw [hs13_eq]; exact hs12_run
  have hs13_pc : s13.pc = e.base + 56#64 := by
    rw [hs13_eq]; simp only [State.advancePC, State.writeReg64, hs12_pc]; exact bv64_add_add e.base 52#64 4#64 56#64 rfl
  have hs13_sp : s13.sp = s0.sp := by rw [hs13_eq]; rfl
  have hs13_mem : s13.mem = s12.mem := by rw [hs13_eq]; rfl
  have hf13 : e.prog.fetchMem s13.mem s13.pc = some i14 := by
    rw [hs13_pc, hs13_mem]; exact hfetchAt ⟨14, by decide⟩ s12.mem (hProg ▸ ex.loaded) i14 (dec14 _ _)
  obtain ⟨f, hf_def⟩ : ∃ f, f = e.prog.evalInst i14 s13 := ⟨_, rfl⟩
  have hf_eq : f = s13.setPC (s13.readReg64 (.gpr 30#5)) := hf_def
  have hf_run : f.status = .Running := by rw [hf_eq]; exact hs13_run
  have hf_mem : f.mem = s12.mem := by rw [hf_eq]; exact hs13_mem
  have hf_pc : f.pc = Contract.ret e := by
    rw [hf_eq, hs13_eq]
    change (((s12.writeReg64 .sp s0.sp).writeReg64 (.gpr 29#5) (s0.readReg64 (argReg 29))).writeReg64
      (.gpr 30#5) (s0.readReg64 (argReg 30))).advancePC.readReg64 (.gpr 30#5) = Contract.ret e
    rw [readReg64_advancePC, writeReg64_readReg64_same _ 30#5 (by decide)]; rfl
  have hf_sp : f.sp = s0.sp := by rw [hf_eq, hs13_eq]; rfl

  have hx : f.readReg64 (argReg 0) = s12.readReg64 (argReg 0) := by rw [hf_eq,hs13_eq]; rfl
  have hf_saved : (∀ k, 19 ≤ k → k ≤ 29 → f.readReg64 (argReg k) = s0.readReg64 (argReg k)) ∧
      f.readReg64 (argReg 18) = s0.readReg64 (argReg 18) := by
    have h1828 : ∀ k, 18 ≤ k → k ≤ 28 → f.readReg64 (argReg k) = s0.readReg64 (argReg k) := by
      intro k hk1 hk2
      have hne29 : BitVec.ofNat 5 k ≠ 29#5 := by
        intro heq; have hn := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 5)] at hn; omega
      have hne30 : BitVec.ofNat 5 k ≠ 30#5 := by
        intro heq; have hn := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 5)] at hn; omega
      rw [hf_eq, hs13_eq, readReg64_setPC, readReg64_advancePC]
      change (((s12.writeReg64 .sp s0.sp).writeReg64 (.gpr 29#5) (s0.readReg64 (argReg 29))).writeReg64
        (.gpr 30#5) (s0.readReg64 (argReg 30))).readReg64 (.gpr (BitVec.ofNat 5 k)) = _
      rw [writeReg64_readReg64_diff _ 30#5 (BitVec.ofNat 5 k) _ hne30,
        writeReg64_readReg64_diff _ 29#5 (BitVec.ofNat 5 k) _ hne29]
      change s12.readReg64 (.gpr (BitVec.ofNat 5 k)) = _

      exact ex.saved k hk1 hk2
    refine ⟨fun k hk1 hk2 => ?_, h1828 18 (by omega) (by omega)⟩
    by_cases hk29 : k = 29
    · subst hk29
      rw [hf_eq, hs13_eq, readReg64_setPC, readReg64_advancePC]
      change (((s12.writeReg64 .sp s0.sp).writeReg64 (.gpr 29#5) (s0.readReg64 (argReg 29))).writeReg64
        (.gpr 30#5) (s0.readReg64 (argReg 30))).readReg64 (.gpr 29#5) = s0.readReg64 (argReg 29)
      rw [writeReg64_readReg64_diff _ 30#5 29#5 _ (by decide), writeReg64_readReg64_same _ 29#5 (by decide)]
    · exact h1828 k (by omega) (by omega)
  have hret : Returned e f := ⟨hf_pc, hf_sp, hf_saved.1, hf_saved.2⟩

  have he1 : e.mkEvent i13 s12 = ⟨e.base + 52#64,s0.sp - 48#64,
      [⟨false,s0.sp - 48#64,8⟩,⟨false,s0.sp - 40#64,8⟩],none⟩ := by
    rw [h.events]
    dsimp only [mkEvent,lantern_get_total_active_balance.mkEvent,i13,dataAccesses,evalAddrMode,State.readReg64]
    simp only [Bool.false_eq_true,ite_false]
    rw [hs12_pc,hs12_sp,bv64_sub48_add8]
  have he2 : e.mkEvent i14 s13 = ⟨e.base + 56#64,s0.sp,[],none⟩ := by
    rw [h.events]
    dsimp only [mkEvent,lantern_get_total_active_balance.mkEvent,i14,dataAccesses]
    rw [hs13_pc,hs13_sp]
  have last : DWalk e.prog e.mkEvent 0 s13 f [e.mkEvent i14 s13] :=
    hf_def ▸ .last hs13_run hf13 rfl (hf_def ▸ hf_run)
  have walk := dwalk_flat_step_state hs12_run hf12 rfl rfl hs13_def last
  rw [he1,he2] at walk
  exact ⟨f,walk,hf_mem,hx,hret⟩

end ExitCode

theorem endCall (h : Layout k e a l) (hadm : Valid k e m a) (ex : Exit k e s) :
    ∃ f, DWalk e.prog e.mkEvent 0 s f (epilogue k e.base e.state.sp) ∧
      f.mem = s.mem ∧ f.readReg64 (argReg 0) = s.readReg64 (argReg 0) ∧ Returned e f := by
  cases k
  · exact BalanceCode.endCall h hadm ex
  · exact ExitCode.endCall h hadm ex

end Lantern.Proofs.ARM64.ActivationChurn
