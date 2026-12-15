import LanternProofs.ARM64.ActivationChurn.Epilogue

namespace Lantern.Proofs.ARM64.ActivationChurn

open Lantern.Proofs.ARM64.BalanceChurn (bv64_add_add bv64_sub32_add8 bv64_sub48_add16 bv64_sub48_add32 bv64_sub48_add_j_toNat bv64_sub48_aligned bv64_sub_add_j canRead_of_perm_mono codeLoaded_of_mem_eq dwalk_flat_step_state read64_of_holdsU64 readReg64_advancePC step_ldr_sp)
open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ActivationChurn Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem


variable {k : Kind} {e : Contract.Env} {m : Lantern.Reference.Memory} {a : Args}
    {l : Site} {t : Arm64.State}

theorem reloaded (h : Layout k e a l) (v : Valid k e m a) (r : Resume k e m a t) :
    e.prog.CodeLoaded t.mem := by
  refine codeLoaded_of_mem_eq v.loaded (fun i hi => ?_) r.perm r.lazy
  rw [v.memory]
  apply r.outside
  apply fun hs => (v.stackApart _ hs).1 ?_
  have len : e.prog.code.length = e.textBytes := by
    rw [h.code, ofWords_code_length,h.text]; cases k <;> rfl
  have placed := v.placed
  rw [len] at hi
  have hb : e.prog.base = e.base := by rw [h.code]; rfl
  unfold image Within
  rw [hb, BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64),
    Nat.mod_eq_of_lt (by omega)]
  omega


def loadTrace (k : Kind) (b sp : BitVec 64) : List Event :=
  [⟨b + BitVec.ofNat 64 (resumePC k + 4),sp - 48#64,[⟨false,sp - 32#64,8⟩,⟨false,sp - 24#64,8⟩],none⟩,
   ⟨b + BitVec.ofNat 64 (resumePC k + 8),sp - 48#64,[⟨false,sp - BitVec.ofNat 64 (dist k),8⟩],none⟩]

structure Loaded (k : Kind) (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args) (t u : Arm64.State) : Prop where
  run : u.status = .Running
  pc : u.pc = e.base + BitVec.ofNat 64 (resumePC k + 12)
  sp : u.sp = e.state.sp - 48#64
  mem : u.mem = t.mem
  saved : ∀ i, 18 ≤ i → i ≤ 28 → u.readReg64 (argReg i) = e.state.readReg64 (argReg i)
  cfg : u.readReg64 (.gpr 1#5) = addr a.config
  out : k = .exit → u.readReg64 (.gpr 3#5) = addr a.out
  total : u.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (Lantern.Reference.BalanceChurn.rounded k m a)
  lift : ∀ f ev, DWalk e.prog e.mkEvent 0 u f ev →
    DWalk e.prog e.mkEvent 0 t.advancePC f (loadTrace k e.base e.state.sp ++ ev)

namespace BalanceCode

set_option maxHeartbeats 650000 in
theorem load (h : Layout .balance e a l) (hadm : Valid .balance e m a) (ent : Entry .balance m a)
    (r : Resume .balance e m a t) (good : (t.readReg64 (argReg 0)).toNat = Status.OK) :
    ∃ u, Loaded .balance e m a t u := by
  let fc := t.advancePC
  let s0 := e.state
  have hProg := h.code
  have hfc_load : e.prog.CodeLoaded fc.mem := reloaded (t := t) h hadm r
  have hfc_pc : fc.pc = e.base + 28#64 := by
    change t.pc + 4#64 = _
    rw [r.pc,BitVec.add_assoc]; rfl
  have hfc_run : fc.status = .Running := r.run
  have hfc_sp : fc.sp = s0.sp - 48#64 := r.sp
  have hfc_read_out : fc.mem.read64 (s0.sp - 24#64) = addr a.config := r.saved.cfg
  have hfc_perm : ∀ p, fc.mem.perm p = s0.mem.perm p := r.perm
  have hfc_lazy : ∀ p, s0.mem.isLazyFree p = false → fc.mem.isLazyFree p = false := r.lazy
  have hsp48 : 48 ≤ e.state.sp.toNat := Nat.le_trans (by decide : 48 ≤ 160) hadm.stackRoom
  have hsp48_aligned := bv64_sub48_aligned e.state.sp hsp48 hadm.spAligned
  have hfc_read_tmp : fc.mem.read64 (s0.sp - 8#64) =
      BitVec.ofNat 64 (Lantern.Reference.BalanceChurn.rounded .balance m a) := by
    change t.mem.read64 (e.state.sp - 8#64) = _
    rw [show 8#64 = BitVec.ofNat 64 (dist .balance) from rfl,← tmpAddr .balance e]
    exact read64_of_holdsU64 _ _ _ (tmpSlot h hadm ent).fits (r.result good).1 (r.result good)
  have hfetchAt := caller_fetchAt hProg
  have hstackBytes : e.stackBytes = 160 := hadm.stackBytes
  have hsp48_eval : 48 ≤ s0.sp.toNat := hsp48
  have hstackIn : ∀ j < 48, stack e (s0.sp - 48#64 + BitVec.ofNat 64 j) := by
    intro j hj; unfold stack; rw [hstackBytes]; dsimp only [s0]
    rw [bv64_sub48_add_j_toNat e.state.sp hsp48_eval j hj]; omega
  have hf5 : e.prog.fetchMem fc.mem fc.pc = some i7 := by
    rw [hfc_pc]; exact hfetchAt ⟨7, by decide⟩ fc.mem (hProg ▸ hfc_load) i7 (dec7 _ _)
  have hfc_sp_aligned : checkAddrSPAligned fc (.Offset .sp 16#64) = true := by
    unfold checkAddrSPAligned AddrMode.baseReg; change fc.spAligned = true
    unfold Arm64.State.spAligned; rw [hfc_sp]; exact hsp48_aligned
  have hfc_cr_cfg : fc.mem.canRead (s0.sp - 32#64) 8 = true := by
    apply canRead_of_perm_mono hfc_perm hfc_lazy
    exact canRead8_of_canRead1 s0.mem (s0.sp - 32#64) fun j hj => by
      have ha : s0.sp - 32#64 + BitVec.ofNat 64 j = s0.sp - 48#64 + BitVec.ofNat 64 (16 + j) := bv64_sub_add_j s0.sp 48 32 16 j rfl
      rw [ha]; exact (hadm.stackPerm _ (hstackIn (16 + j) (by omega))).1
  have hfc_cr_out : fc.mem.canRead (s0.sp - 24#64) 8 = true := by
    apply canRead_of_perm_mono hfc_perm hfc_lazy
    exact canRead8_of_canRead1 s0.mem (s0.sp - 24#64) fun j hj => by
      have ha : s0.sp - 24#64 + BitVec.ofNat 64 j = s0.sp - 48#64 + BitVec.ofNat 64 (24 + j) := bv64_sub_add_j s0.sp 48 24 24 j rfl
      rw [ha]; exact (hadm.stackPerm _ (hstackIn (24 + j) (by omega))).1
  obtain ⟨s6, hs6_def⟩ : ∃ s6, s6 = e.prog.evalInst i7 fc := ⟨_, rfl⟩
  have hs6_eq : s6 = ((fc.writeReg64 (.gpr 0#5) (fc.mem.read64 (s0.sp - 32#64))).writeReg64 (.gpr 1#5) (addr a.config)).advancePC := by
    rw [hs6_def]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, i7, execLdp]
    have hea : evalAddrMode fc (.Offset .sp 16#64) = (s0.sp - 32#64, none) := by
      simp [evalAddrMode, State.readReg64, hfc_sp, bv64_sub48_add16]
    simp only [hfc_sp_aligned, hea, Bool.not_true, Bool.false_eq_true, ↓reduceIte, MemWidth.bytes,
      bv64_sub32_add8, hfc_cr_cfg, hfc_cr_out, Bool.and_true, Arm64.Memory.readSized]
    rw [hfc_read_out]; rfl
  have hs6_run : s6.status = .Running := by rw [hs6_eq]; exact hfc_run
  have hs6_pc : s6.pc = e.base + 32#64 := by
    rw [hs6_eq]; simp only [State.advancePC, State.writeReg64, hfc_pc]; exact bv64_add_add e.base 28#64 4#64 32#64 rfl
  have hs6_sp : s6.sp = s0.sp - 48#64 := by rw [hs6_eq]; exact hfc_sp
  have hs6_mem : s6.mem = fc.mem := by rw [hs6_eq]; rfl
  have hs6_x1 : s6.readReg64 (.gpr 1#5) = addr a.config := by rw [hs6_eq]; rfl
  have hf6 : e.prog.fetchMem s6.mem s6.pc = some i8 := by
    rw [hs6_pc, hs6_mem]; exact hfetchAt ⟨8, by decide⟩ fc.mem (hProg ▸ hfc_load) i8 (dec8 _ _)
  have hs6_sp_aligned : checkAddrSPAligned s6 (.Offset .sp 40#64) = true := by
    unfold checkAddrSPAligned AddrMode.baseReg; change s6.spAligned = true
    unfold Arm64.State.spAligned; rw [hs6_sp]; exact hsp48_aligned
  have hs6_cr_tmp : s6.mem.canRead (s0.sp - 8#64) 8 = true := by
    rw [hs6_mem]; apply canRead_of_perm_mono hfc_perm hfc_lazy
    exact canRead8_of_canRead1 s0.mem (s0.sp - 8#64) fun j hj => by
      have ha : s0.sp - 8#64 + BitVec.ofNat 64 j = s0.sp - 48#64 + BitVec.ofNat 64 (40 + j) := bv64_sub_add_j s0.sp 48 8 40 j rfl
      rw [ha]; exact (hadm.stackPerm _ (hstackIn (40 + j) (by omega))).1
  obtain ⟨s7, hs7_def⟩ : ∃ s7, s7 = e.prog.evalInst i8 s6 := ⟨_, rfl⟩
  have hs7_st := step_ldr_sp e.prog s6 9#5 (by decide) 40#64 (s0.sp - 8#64) hs6_sp_aligned
    (by rw [hs6_sp]; exact (show s0.sp - 48#64 + 40#64 = s0.sp - 8#64 by bv_omega)) hs6_cr_tmp
  rw [← hs7_def] at hs7_st
  obtain ⟨hs7_pc0, hs7_mem, hs7_run0, hs7_sp0, _, hs7_x9_0, hs7_reg⟩ := hs7_st
  have hs7_pc : s7.pc = e.base + 36#64 := by
    rw [hs7_pc0, hs6_pc]; exact bv64_add_add e.base 32#64 4#64 36#64 rfl
  have hs7_run : s7.status = .Running := hs7_run0.trans hs6_run
  have hs7_sp : s7.sp = s0.sp - 48#64 := hs7_sp0.trans hs6_sp
  have hs7_x1 : s7.readReg64 (.gpr 1#5) = addr a.config := by rw [hs7_reg 1#5 (by decide), hs6_x1]
  have hs7_x9 : s7.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (Lantern.Reference.BalanceChurn.rounded .balance m a) := by
    rw [hs7_x9_0, hs6_mem, hfc_read_tmp]

  refine ⟨s7,hs7_run,hs7_pc,hs7_sp,hs7_mem.trans hs6_mem,?_,hs7_x1,(by intro eq; cases eq),hs7_x9,?_⟩
  · intro j lo hi
    have ne (q : BitVec 5) (hq : q.toNat < 18) : BitVec.ofNat 5 j ≠ q := by
      intro eq
      have hlt : (BitVec.ofNat 5 j).toNat = j := Nat.mod_eq_of_lt (by omega)
      rw [eq] at hlt
      omega
    unfold argReg
    rw [hs7_reg _ (ne 9#5 (by decide)),hs6_eq,readReg64_advancePC,
      writeReg64_readReg64_diff _ _ _ _ (ne 1#5 (by decide)),writeReg64_readReg64_diff _ _ _ _ (ne 0#5 (by decide))]
    exact r.preserved _ lo hi
  · intro f ev walk
    have he7 : e.mkEvent i7 fc = ⟨e.base + 28#64,s0.sp - 48#64,
        [⟨false,s0.sp - 32#64,8⟩,⟨false,s0.sp - 24#64,8⟩],none⟩ := by
      rw [h.events]
      dsimp only [mkEvent,lantern_get_total_active_balance.mkEvent,i7,dataAccesses,evalAddrMode,State.readReg64]
      simp only [Bool.false_eq_true,ite_false]
      rw [hfc_pc,hfc_sp,bv64_sub48_add16,bv64_sub32_add8]
    have he8 : e.mkEvent i8 s6 = ⟨e.base + 32#64,s0.sp - 48#64,[⟨false,s0.sp - 8#64,8⟩],none⟩ := by
      rw [h.events]
      dsimp only [mkEvent,lantern_get_total_active_balance.mkEvent,i8,dataAccesses,evalAddrMode,State.readReg64]
      rw [hs6_pc,hs6_sp,show s0.sp - 48#64 + 40#64 = s0.sp - 8#64 by bv_omega]
    have w := dwalk_flat_step_state hfc_run hf5 rfl rfl hs6_def
      (dwalk_flat_step_state hs6_run hf6 rfl rfl hs7_def walk)
    rw [he7,he8] at w
    exact w

end BalanceCode

namespace ExitCode

set_option maxHeartbeats 650000 in
theorem load (h : Layout .exit e a l) (hadm : Valid .exit e m a) (ent : Entry .exit m a)
    (r : Resume .exit e m a t) (good : (t.readReg64 (argReg 0)).toNat = Status.OK) :
    ∃ u, Loaded .exit e m a t u := by
  let fc := t.advancePC
  let s0 := e.state
  have hProg := h.code
  have hfc_load : e.prog.CodeLoaded fc.mem := reloaded (t := t) h hadm r
  have hfc_pc : fc.pc = e.base + 24#64 := by
    change t.pc + 4#64 = _
    rw [r.pc,BitVec.add_assoc]; rfl
  have hfc_run : fc.status = .Running := r.run
  have hfc_sp : fc.sp = s0.sp - 48#64 := r.sp
  have hfc_read_cfg : fc.mem.read64 (s0.sp - 32#64) = addr a.config := r.saved.cfg
  have hfc_read_out : fc.mem.read64 (s0.sp - 24#64) = addr a.out := r.saved.dst
  have hfc_perm : ∀ p, fc.mem.perm p = s0.mem.perm p := r.perm
  have hfc_lazy : ∀ p, s0.mem.isLazyFree p = false → fc.mem.isLazyFree p = false := r.lazy
  have hsp48 : 48 ≤ e.state.sp.toNat := Nat.le_trans (by decide : 48 ≤ 160) hadm.stackRoom
  have hsp48_aligned := bv64_sub48_aligned e.state.sp hsp48 hadm.spAligned
  have hfc_read_tmp : fc.mem.read64 (s0.sp - 16#64) =
      BitVec.ofNat 64 (Lantern.Reference.BalanceChurn.rounded .exit m a) := by
    change t.mem.read64 (e.state.sp - 16#64) = _
    rw [show 16#64 = BitVec.ofNat 64 (dist .exit) from rfl,← tmpAddr .exit e]
    exact read64_of_holdsU64 _ _ _ (tmpSlot h hadm ent).fits (r.result good).1 (r.result good)
  have hfetchAt := caller_fetchAt hProg
  have hstackBytes : e.stackBytes = 160 := hadm.stackBytes
  have hsp48_eval : 48 ≤ s0.sp.toNat := hsp48
  have hstackIn : ∀ j < 48, stack e (s0.sp - 48#64 + BitVec.ofNat 64 j) := by
    intro j hj; unfold stack; rw [hstackBytes]; dsimp only [s0]
    rw [bv64_sub48_add_j_toNat e.state.sp hsp48_eval j hj]; omega
  have hf5 : e.prog.fetchMem fc.mem fc.pc = some i6 := by
    rw [hfc_pc]; exact hfetchAt ⟨6, by decide⟩ fc.mem (hProg ▸ hfc_load) i6 (dec6 _ _)
  have hfc_sp_aligned : checkAddrSPAligned fc (.Offset .sp 16#64) = true := by
    unfold checkAddrSPAligned AddrMode.baseReg; change fc.spAligned = true
    unfold Arm64.State.spAligned; rw [hfc_sp]; exact hsp48_aligned
  have hfc_cr_cfg : fc.mem.canRead (s0.sp - 32#64) 8 = true := by
    apply canRead_of_perm_mono hfc_perm hfc_lazy
    exact canRead8_of_canRead1 s0.mem (s0.sp - 32#64) fun j hj => by
      have ha : s0.sp - 32#64 + BitVec.ofNat 64 j = s0.sp - 48#64 + BitVec.ofNat 64 (16 + j) := bv64_sub_add_j s0.sp 48 32 16 j rfl
      rw [ha]; exact (hadm.stackPerm _ (hstackIn (16 + j) (by omega))).1
  have hfc_cr_out : fc.mem.canRead (s0.sp - 24#64) 8 = true := by
    apply canRead_of_perm_mono hfc_perm hfc_lazy
    exact canRead8_of_canRead1 s0.mem (s0.sp - 24#64) fun j hj => by
      have ha : s0.sp - 24#64 + BitVec.ofNat 64 j = s0.sp - 48#64 + BitVec.ofNat 64 (24 + j) := bv64_sub_add_j s0.sp 48 24 24 j rfl
      rw [ha]; exact (hadm.stackPerm _ (hstackIn (24 + j) (by omega))).1
  obtain ⟨s6, hs6_def⟩ : ∃ s6, s6 = e.prog.evalInst i6 fc := ⟨_, rfl⟩
  have hs6_eq : s6 = ((fc.writeReg64 (.gpr 1#5) (addr a.config)).writeReg64 (.gpr 3#5) (addr a.out)).advancePC := by
    rw [hs6_def]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, i6, execLdp]
    have hea : evalAddrMode fc (.Offset .sp 16#64) = (s0.sp - 32#64, none) := by
      simp [evalAddrMode, State.readReg64, hfc_sp, bv64_sub48_add16]
    simp only [hfc_sp_aligned, hea, Bool.not_true, Bool.false_eq_true, ↓reduceIte, MemWidth.bytes,
      bv64_sub32_add8, hfc_cr_cfg, hfc_cr_out, Bool.and_true, Arm64.Memory.readSized]
    rw [hfc_read_cfg, hfc_read_out]; rfl
  have hs6_run : s6.status = .Running := by rw [hs6_eq]; exact hfc_run
  have hs6_pc : s6.pc = e.base + 28#64 := by
    rw [hs6_eq]; simp only [State.advancePC, State.writeReg64, hfc_pc]; exact bv64_add_add e.base 24#64 4#64 28#64 rfl
  have hs6_sp : s6.sp = s0.sp - 48#64 := by rw [hs6_eq]; exact hfc_sp
  have hs6_mem : s6.mem = fc.mem := by rw [hs6_eq]; rfl
  have hs6_x1 : s6.readReg64 (.gpr 1#5) = addr a.config := by
    rw [hs6_eq, readReg64_advancePC, writeReg64_readReg64_diff _ 3#5 1#5 _ (by decide),
      writeReg64_readReg64_same _ 1#5 (by decide)]
  have hs6_x3 : s6.readReg64 (.gpr 3#5) = addr a.out := by
    rw [hs6_eq, readReg64_advancePC, writeReg64_readReg64_same _ 3#5 (by decide)]
  have hf6 : e.prog.fetchMem s6.mem s6.pc = some i7 := by
    rw [hs6_pc, hs6_mem]; exact hfetchAt ⟨7, by decide⟩ fc.mem (hProg ▸ hfc_load) i7 (dec7 _ _)
  have hs6_sp_aligned : checkAddrSPAligned s6 (.Offset .sp 32#64) = true := by
    unfold checkAddrSPAligned AddrMode.baseReg; change s6.spAligned = true
    unfold Arm64.State.spAligned; rw [hs6_sp]; exact hsp48_aligned
  have hs6_cr_tmp : s6.mem.canRead (s0.sp - 16#64) 8 = true := by
    rw [hs6_mem]; apply canRead_of_perm_mono hfc_perm hfc_lazy
    exact canRead8_of_canRead1 s0.mem (s0.sp - 16#64) fun j hj => by
      have ha : s0.sp - 16#64 + BitVec.ofNat 64 j = s0.sp - 48#64 + BitVec.ofNat 64 (32 + j) := bv64_sub_add_j s0.sp 48 16 32 j rfl
      rw [ha]; exact (hadm.stackPerm _ (hstackIn (32 + j) (by omega))).1
  obtain ⟨s7, hs7_def⟩ : ∃ s7, s7 = e.prog.evalInst i7 s6 := ⟨_, rfl⟩
  have hs7_st := step_ldr_sp e.prog s6 9#5 (by decide) 32#64 (s0.sp - 16#64) hs6_sp_aligned
    (by rw [hs6_sp]; exact bv64_sub48_add32 s0.sp) hs6_cr_tmp
  rw [← hs7_def] at hs7_st
  obtain ⟨hs7_pc0, hs7_mem, hs7_run0, hs7_sp0, _, hs7_x9_0, hs7_reg⟩ := hs7_st
  have hs7_pc : s7.pc = e.base + 32#64 := by
    rw [hs7_pc0, hs6_pc]; exact bv64_add_add e.base 28#64 4#64 32#64 rfl
  have hs7_run : s7.status = .Running := hs7_run0.trans hs6_run
  have hs7_sp : s7.sp = s0.sp - 48#64 := hs7_sp0.trans hs6_sp
  have hs7_x1 : s7.readReg64 (.gpr 1#5) = addr a.config := by rw [hs7_reg 1#5 (by decide), hs6_x1]
  have hs7_x3 : s7.readReg64 (.gpr 3#5) = addr a.out := by rw [hs7_reg 3#5 (by decide), hs6_x3]
  have hs7_x9 : s7.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (Lantern.Reference.BalanceChurn.rounded .exit m a) := by
    rw [hs7_x9_0, hs6_mem, hfc_read_tmp]

  refine ⟨s7,hs7_run,hs7_pc,hs7_sp,hs7_mem.trans hs6_mem,?_,hs7_x1,fun _ => hs7_x3,hs7_x9,?_⟩
  · intro j lo hi
    have ne (q : BitVec 5) (hq : q.toNat < 18) : BitVec.ofNat 5 j ≠ q := by
      intro eq
      have hlt : (BitVec.ofNat 5 j).toNat = j := Nat.mod_eq_of_lt (by omega)
      rw [eq] at hlt
      omega
    unfold argReg
    rw [hs7_reg _ (ne 9#5 (by decide)),hs6_eq,readReg64_advancePC,
      writeReg64_readReg64_diff _ _ _ _ (ne 3#5 (by decide)),writeReg64_readReg64_diff _ _ _ _ (ne 1#5 (by decide))]
    exact r.preserved _ lo hi
  · intro f ev walk
    have he7 : e.mkEvent i6 fc = ⟨e.base + 24#64,s0.sp - 48#64,
        [⟨false,s0.sp - 32#64,8⟩,⟨false,s0.sp - 24#64,8⟩],none⟩ := by
      rw [h.events]
      dsimp only [mkEvent,lantern_get_total_active_balance.mkEvent,i6,dataAccesses,evalAddrMode,State.readReg64]
      simp only [Bool.false_eq_true,ite_false]
      rw [hfc_pc,hfc_sp,bv64_sub48_add16,bv64_sub32_add8]
    have he8 : e.mkEvent i7 s6 = ⟨e.base + 28#64,s0.sp - 48#64,[⟨false,s0.sp - 16#64,8⟩],none⟩ := by
      rw [h.events]
      dsimp only [mkEvent,lantern_get_total_active_balance.mkEvent,i7,dataAccesses,evalAddrMode,State.readReg64]
      rw [hs6_pc,hs6_sp,bv64_sub48_add32]
    have w := dwalk_flat_step_state hfc_run hf5 rfl rfl hs6_def
      (dwalk_flat_step_state hs6_run hf6 rfl rfl hs7_def walk)
    rw [he7,he8] at w
    exact w

end ExitCode

theorem load (h : Layout k e a l) (hadm : Valid k e m a) (ent : Entry k m a)
    (r : Resume k e m a t) (good : (t.readReg64 (argReg 0)).toNat = Status.OK) :
    ∃ u, Loaded k e m a t u := by
  cases k
  · exact BalanceCode.load h hadm ent r good
  · exact ExitCode.load h hadm ent r good

end Lantern.Proofs.ARM64.ActivationChurn
