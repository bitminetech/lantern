import LanternProofs.ARM64.BuilderPaymentQuorum.Last

namespace Lantern.Proofs.ARM64.BuilderPaymentQuorum

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.BuilderPaymentQuorum Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem


variable {k : Preset} {e : Contract.Env} {m : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s : Arm64.State}


def epilogue (base sp : BitVec 64) : List Event :=
  ⟨base + 84#64,sp - 112#64,[⟨false,sp - 32#64,8⟩,⟨false,sp - 24#64,8⟩],none⟩ ::
  ⟨base + 88#64,sp - 112#64,[⟨false,sp - 48#64,8⟩,⟨false,sp - 40#64,8⟩],none⟩ ::
  ⟨base + 92#64,sp - 112#64,[⟨false,sp - 64#64,8⟩,⟨false,sp - 56#64,8⟩],none⟩ ::
  ⟨base + 96#64,sp - 112#64,[⟨false,sp - 80#64,8⟩,⟨false,sp - 72#64,8⟩],none⟩ ::
  ⟨base + 100#64,sp - 112#64,[⟨false,sp - 96#64,8⟩,⟨false,sp - 88#64,8⟩],none⟩ :: retTrace base sp

structure Exit (e : Contract.Env) (s : Arm64.State) : Prop where
  run : s.status = .Running
  pc : s.pc = e.base + 84#64
  sp : s.sp = e.state.sp - 112#64

  x18 : s.readReg64 (argReg 18) = e.state.readReg64 (argReg 18)
  saved : Saved e s.mem 12
  perm : ∀ p, s.mem.perm p = e.state.mem.perm p
  lazy : ∀ p, e.state.mem.isLazyFree p = false → s.mem.isLazyFree p = false
  loaded : e.prog.CodeLoaded s.mem


set_option maxHeartbeats 1100000 in
theorem endCall (h : Layout k e a l) (hadm : Valid k e m a) (ex : Exit e s) :
    ∃ f, DWalk e.prog e.mkEvent 0 s f (epilogue e.base e.state.sp) ∧
      f.mem = s.mem ∧ f.readReg64 (argReg 0) = s.readReg64 (argReg 0) ∧ Returned e f := by

  let s21 := s
  have hProg := h.code
  have hfetchAt := caller_fetchAt hProg
  have pc21 : s21.pc = e.base + 84#64 := ex.pc
  have sp21 : s21.sp = e.state.sp - 112#64 := ex.sp
  have run21 := ex.run
  have mem21 : s21.mem = s.mem := rfl
  have align := bv64_sub112_aligned e.state.sp
    (Nat.le_trans (by decide : 112 ≤ 176) hadm.stackRoom) hadm.spAligned
  have read (i : Nat) (hi : i < 12) : s.mem.canRead (cell e i) 8 = true := by
    apply canRead_of_perm_mono ex.perm ex.lazy
    exact canRead8_of_canRead1 _ _ fun j hj => (hadm.stackPerm _ (cellIn hadm i (by omega) j hj)).1

  have hf21 : e.prog.fetchMem s21.mem s21.pc = some i21 := by
    rw [pc21,mem21]; exact hfetchAt ⟨21,by decide⟩ s.mem (hProg ▸ ex.loaded) _ (dec21 k _ _)
  have loc21 : s21.sp + 80#64 = cell e 10 := by
    rw [sp21];change e.state.sp - 112#64 + 80#64 = e.state.sp - 32#64;bv_omega
  have nxt21 : cell e 10 + 8#64 = cell e 11 := by
    change e.state.sp - 32#64 + 8#64 = e.state.sp - 24#64;bv_omega
  obtain ⟨s22,step21⟩ : ∃ t, t = e.prog.evalInst i21 s21 := ⟨_,rfl⟩
  have eq21 : s22 = ((s21.writeReg64 (.gpr 27#5) (e.state.readReg64 (argReg 27))).writeReg64
      (.gpr 28#5) (e.state.readReg64 (argReg 28))).advancePC := by
    rw [step21];dsimp only [Arm64.Program.evalInst,execInstWithSvc,i21,execLdp]
    have al : checkAddrSPAligned s21 (.Offset .sp 80#64) = true := by
      change s21.spAligned = true
      unfold State.spAligned;rw [sp21];exact align
    have hea : evalAddrMode s21 (.Offset .sp 80#64) = (cell e 10,none) := by
      simp only [evalAddrMode,State.readReg64,loc21]
    simp only [al,hea,Bool.not_true,Bool.false_eq_true,↓reduceIte,MemWidth.bytes,
      nxt21,mem21,read 10 (by decide),read 11 (by decide),Bool.and_true,Arm64.Memory.readSized]
    rw [ex.saved 10 (by decide),ex.saved 11 (by decide)];rfl
  have run22 : s22.status = .Running := by rw [eq21];exact run21
  have mem22 : s22.mem = s.mem := by rw [eq21];exact mem21
  have sp22 : s22.sp = e.state.sp - 112#64 := by rw [eq21];exact sp21
  have pc22 : s22.pc = e.base + 88#64 := by
    rw [eq21];simp only [State.advancePC,State.writeReg64,pc21,BitVec.add_assoc];rfl
  have ev21 : e.mkEvent i21 s21 = ⟨e.base + 84#64,e.state.sp - 112#64,[⟨false,e.state.sp - 32#64,8⟩,⟨false,e.state.sp - 24#64,8⟩],none⟩ := by
    rw [h.events]
    dsimp only [mkEvent,lantern_get_total_active_balance.mkEvent,i21,dataAccesses,evalAddrMode,State.readReg64]
    simp only [Bool.false_eq_true,ite_false]
    rw [pc21,loc21,nxt21,sp21]

  have hf22 : e.prog.fetchMem s22.mem s22.pc = some i22 := by
    rw [pc22,mem22]; exact hfetchAt ⟨22,by decide⟩ s.mem (hProg ▸ ex.loaded) _ (dec22 k _ _)
  have loc22 : s22.sp + 64#64 = cell e 8 := by
    rw [sp22];change e.state.sp - 112#64 + 64#64 = e.state.sp - 48#64;bv_omega
  have nxt22 : cell e 8 + 8#64 = cell e 9 := by
    change e.state.sp - 48#64 + 8#64 = e.state.sp - 40#64;bv_omega
  obtain ⟨s23,step22⟩ : ∃ t, t = e.prog.evalInst i22 s22 := ⟨_,rfl⟩
  have eq22 : s23 = ((s22.writeReg64 (.gpr 25#5) (e.state.readReg64 (argReg 25))).writeReg64
      (.gpr 26#5) (e.state.readReg64 (argReg 26))).advancePC := by
    rw [step22];dsimp only [Arm64.Program.evalInst,execInstWithSvc,i22,execLdp]
    have al : checkAddrSPAligned s22 (.Offset .sp 64#64) = true := by
      change s22.spAligned = true
      unfold State.spAligned;rw [sp22];exact align
    have hea : evalAddrMode s22 (.Offset .sp 64#64) = (cell e 8,none) := by
      simp only [evalAddrMode,State.readReg64,loc22]
    simp only [al,hea,Bool.not_true,Bool.false_eq_true,↓reduceIte,MemWidth.bytes,
      nxt22,mem22,read 8 (by decide),read 9 (by decide),Bool.and_true,Arm64.Memory.readSized]
    rw [ex.saved 8 (by decide),ex.saved 9 (by decide)];rfl
  have run23 : s23.status = .Running := by rw [eq22];exact run22
  have mem23 : s23.mem = s.mem := by rw [eq22];exact mem22
  have sp23 : s23.sp = e.state.sp - 112#64 := by rw [eq22];exact sp22
  have pc23 : s23.pc = e.base + 92#64 := by
    rw [eq22];simp only [State.advancePC,State.writeReg64,pc22,BitVec.add_assoc];rfl
  have ev22 : e.mkEvent i22 s22 = ⟨e.base + 88#64,e.state.sp - 112#64,[⟨false,e.state.sp - 48#64,8⟩,⟨false,e.state.sp - 40#64,8⟩],none⟩ := by
    rw [h.events]
    dsimp only [mkEvent,lantern_get_total_active_balance.mkEvent,i22,dataAccesses,evalAddrMode,State.readReg64]
    simp only [Bool.false_eq_true,ite_false]
    rw [pc22,loc22,nxt22,sp22]

  have hf23 : e.prog.fetchMem s23.mem s23.pc = some i23 := by
    rw [pc23,mem23]; exact hfetchAt ⟨23,by decide⟩ s.mem (hProg ▸ ex.loaded) _ (dec23 k _ _)
  have loc23 : s23.sp + 48#64 = cell e 6 := by
    rw [sp23];change e.state.sp - 112#64 + 48#64 = e.state.sp - 64#64;bv_omega
  have nxt23 : cell e 6 + 8#64 = cell e 7 := by
    change e.state.sp - 64#64 + 8#64 = e.state.sp - 56#64;bv_omega
  obtain ⟨s24,step23⟩ : ∃ t, t = e.prog.evalInst i23 s23 := ⟨_,rfl⟩
  have eq23 : s24 = ((s23.writeReg64 (.gpr 23#5) (e.state.readReg64 (argReg 23))).writeReg64
      (.gpr 24#5) (e.state.readReg64 (argReg 24))).advancePC := by
    rw [step23];dsimp only [Arm64.Program.evalInst,execInstWithSvc,i23,execLdp]
    have al : checkAddrSPAligned s23 (.Offset .sp 48#64) = true := by
      change s23.spAligned = true
      unfold State.spAligned;rw [sp23];exact align
    have hea : evalAddrMode s23 (.Offset .sp 48#64) = (cell e 6,none) := by
      simp only [evalAddrMode,State.readReg64,loc23]
    simp only [al,hea,Bool.not_true,Bool.false_eq_true,↓reduceIte,MemWidth.bytes,
      nxt23,mem23,read 6 (by decide),read 7 (by decide),Bool.and_true,Arm64.Memory.readSized]
    rw [ex.saved 6 (by decide),ex.saved 7 (by decide)];rfl
  have run24 : s24.status = .Running := by rw [eq23];exact run23
  have mem24 : s24.mem = s.mem := by rw [eq23];exact mem23
  have sp24 : s24.sp = e.state.sp - 112#64 := by rw [eq23];exact sp23
  have pc24 : s24.pc = e.base + 96#64 := by
    rw [eq23];simp only [State.advancePC,State.writeReg64,pc23,BitVec.add_assoc];rfl
  have ev23 : e.mkEvent i23 s23 = ⟨e.base + 92#64,e.state.sp - 112#64,[⟨false,e.state.sp - 64#64,8⟩,⟨false,e.state.sp - 56#64,8⟩],none⟩ := by
    rw [h.events]
    dsimp only [mkEvent,lantern_get_total_active_balance.mkEvent,i23,dataAccesses,evalAddrMode,State.readReg64]
    simp only [Bool.false_eq_true,ite_false]
    rw [pc23,loc23,nxt23,sp23]

  have hf24 : e.prog.fetchMem s24.mem s24.pc = some i24 := by
    rw [pc24,mem24]; exact hfetchAt ⟨24,by decide⟩ s.mem (hProg ▸ ex.loaded) _ (dec24 k _ _)
  have loc24 : s24.sp + 32#64 = cell e 4 := by
    rw [sp24];change e.state.sp - 112#64 + 32#64 = e.state.sp - 80#64;bv_omega
  have nxt24 : cell e 4 + 8#64 = cell e 5 := by
    change e.state.sp - 80#64 + 8#64 = e.state.sp - 72#64;bv_omega
  obtain ⟨s25,step24⟩ : ∃ t, t = e.prog.evalInst i24 s24 := ⟨_,rfl⟩
  have eq24 : s25 = ((s24.writeReg64 (.gpr 21#5) (e.state.readReg64 (argReg 21))).writeReg64
      (.gpr 22#5) (e.state.readReg64 (argReg 22))).advancePC := by
    rw [step24];dsimp only [Arm64.Program.evalInst,execInstWithSvc,i24,execLdp]
    have al : checkAddrSPAligned s24 (.Offset .sp 32#64) = true := by
      change s24.spAligned = true
      unfold State.spAligned;rw [sp24];exact align
    have hea : evalAddrMode s24 (.Offset .sp 32#64) = (cell e 4,none) := by
      simp only [evalAddrMode,State.readReg64,loc24]
    simp only [al,hea,Bool.not_true,Bool.false_eq_true,↓reduceIte,MemWidth.bytes,
      nxt24,mem24,read 4 (by decide),read 5 (by decide),Bool.and_true,Arm64.Memory.readSized]
    rw [ex.saved 4 (by decide),ex.saved 5 (by decide)];rfl
  have run25 : s25.status = .Running := by rw [eq24];exact run24
  have mem25 : s25.mem = s.mem := by rw [eq24];exact mem24
  have sp25 : s25.sp = e.state.sp - 112#64 := by rw [eq24];exact sp24
  have pc25 : s25.pc = e.base + 100#64 := by
    rw [eq24];simp only [State.advancePC,State.writeReg64,pc24,BitVec.add_assoc];rfl
  have ev24 : e.mkEvent i24 s24 = ⟨e.base + 96#64,e.state.sp - 112#64,[⟨false,e.state.sp - 80#64,8⟩,⟨false,e.state.sp - 72#64,8⟩],none⟩ := by
    rw [h.events]
    dsimp only [mkEvent,lantern_get_total_active_balance.mkEvent,i24,dataAccesses,evalAddrMode,State.readReg64]
    simp only [Bool.false_eq_true,ite_false]
    rw [pc24,loc24,nxt24,sp24]

  have hf25 : e.prog.fetchMem s25.mem s25.pc = some i25 := by
    rw [pc25,mem25]; exact hfetchAt ⟨25,by decide⟩ s.mem (hProg ▸ ex.loaded) _ (dec25 k _ _)
  have loc25 : s25.sp + 16#64 = cell e 2 := by
    rw [sp25];change e.state.sp - 112#64 + 16#64 = e.state.sp - 96#64;bv_omega
  have nxt25 : cell e 2 + 8#64 = cell e 3 := by
    change e.state.sp - 96#64 + 8#64 = e.state.sp - 88#64;bv_omega
  obtain ⟨s26,step25⟩ : ∃ t, t = e.prog.evalInst i25 s25 := ⟨_,rfl⟩
  have eq25 : s26 = ((s25.writeReg64 (.gpr 19#5) (e.state.readReg64 (argReg 19))).writeReg64
      (.gpr 20#5) (e.state.readReg64 (argReg 20))).advancePC := by
    rw [step25];dsimp only [Arm64.Program.evalInst,execInstWithSvc,i25,execLdp]
    have al : checkAddrSPAligned s25 (.Offset .sp 16#64) = true := by
      change s25.spAligned = true
      unfold State.spAligned;rw [sp25];exact align
    have hea : evalAddrMode s25 (.Offset .sp 16#64) = (cell e 2,none) := by
      simp only [evalAddrMode,State.readReg64,loc25]
    simp only [al,hea,Bool.not_true,Bool.false_eq_true,↓reduceIte,MemWidth.bytes,
      nxt25,mem25,read 2 (by decide),read 3 (by decide),Bool.and_true,Arm64.Memory.readSized]
    rw [ex.saved 2 (by decide),ex.saved 3 (by decide)];rfl
  have run26 : s26.status = .Running := by rw [eq25];exact run25
  have mem26 : s26.mem = s.mem := by rw [eq25];exact mem25
  have sp26 : s26.sp = e.state.sp - 112#64 := by rw [eq25];exact sp25
  have pc26 : s26.pc = e.base + 104#64 := by
    rw [eq25];simp only [State.advancePC,State.writeReg64,pc25,BitVec.add_assoc];rfl
  have ev25 : e.mkEvent i25 s25 = ⟨e.base + 100#64,e.state.sp - 112#64,[⟨false,e.state.sp - 96#64,8⟩,⟨false,e.state.sp - 88#64,8⟩],none⟩ := by
    rw [h.events]
    dsimp only [mkEvent,lantern_get_total_active_balance.mkEvent,i25,dataAccesses,evalAddrMode,State.readReg64]
    simp only [Bool.false_eq_true,ite_false]
    rw [pc25,loc25,nxt25,sp25]

  have last : Last e s26 := by
    refine ⟨run26,pc26,sp26,?_,?_,?_,?_,?_,?_⟩
    · intro r hr hl
      have cases : r = 18 ∨ r = 19 ∨ r = 20 ∨ r = 21 ∨ r = 22 ∨ r = 23 ∨ r = 24 ∨ r = 25 ∨ r = 26 ∨ r = 27 ∨ r = 28 := by omega
      rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rw [eq25,eq24,eq23,eq22,eq21] <;> first | rfl | exact ex.x18
    · rw [mem26];exact ex.saved 0 (by decide)
    · rw [mem26];exact ex.saved 1 (by decide)
    · rw [mem26];exact ex.perm
    · rw [mem26];exact ex.lazy
    · rw [mem26];exact ex.loaded
  obtain ⟨f,walk,mem,reg,ret⟩ := finishReturn h hadm last
  refine ⟨f,?_,mem.trans mem26,?_,ret⟩
  · have w26 := walk
    have w25 := dwalk_flat_step_state run25 hf25 rfl rfl step25 w26
    have w24 := dwalk_flat_step_state run24 hf24 rfl rfl step24 w25
    have w23 := dwalk_flat_step_state run23 hf23 rfl rfl step23 w24
    have w22 := dwalk_flat_step_state run22 hf22 rfl rfl step22 w23
    have w21 := dwalk_flat_step_state run21 hf21 rfl rfl step21 w22

    rw [ev21,ev22,ev23,ev24,ev25] at w21
    exact w21
  · rw [reg,eq25,eq24,eq23,eq22,eq21];rfl

end Lantern.Proofs.ARM64.BuilderPaymentQuorum
