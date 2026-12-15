import LanternProofs.ARM64.BuilderPaymentQuorum.Epilogue

namespace Lantern.Proofs.ARM64.BuilderPaymentQuorum

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.BuilderPaymentQuorum Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem


variable {k : Preset} {e : Contract.Env} {m : Lantern.Reference.Memory} {a : Args}
    {l : Site} {t : Arm64.State}

theorem reloaded (h : Layout k e a l) (v : Valid k e m a) (r : Resume e m a t) :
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

def loadTrace (b sp : BitVec 64) : List Event :=
  [⟨b + 44#64,sp - 112#64,[⟨false,sp - 16#64,8⟩],none⟩]

structure Loaded (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args) (t u : Arm64.State) : Prop where
  run : u.status = .Running
  pc : u.pc = e.base + 48#64
  sp : u.sp = e.state.sp - 112#64
  mem : u.mem = t.mem

  x18 : u.readReg64 (argReg 18) = e.state.readReg64 (argReg 18)
  out : u.readReg64 (.gpr 19#5) = addr a.out
  total : u.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (GetTotalActiveBalance.expectedTotalActiveBalance m a)
  lift : ∀ f ev, DWalk e.prog e.mkEvent 0 u f ev →
    DWalk e.prog e.mkEvent 0 t.advancePC f (loadTrace e.base e.state.sp ++ ev)

set_option maxHeartbeats 650000 in
theorem load (h : Layout k e a l) (hadm : Valid k e m a) (ent : Entry m a)
    (r : Resume e m a t) (good : (t.readReg64 (argReg 0)).toNat = Status.OK) :
    ∃ u, Loaded e m a t u := by
  let fc := t.advancePC
  let s0 := e.state
  have hProg := h.code
  have hfc_load : e.prog.CodeLoaded fc.mem := reloaded (t := t) h hadm r
  have hfc_pc : fc.pc = e.base + 44#64 := by
    change t.pc + 4#64 = _
    rw [r.pc,BitVec.add_assoc]; rfl
  have hfc_run : fc.status = .Running := r.run
  have hfc_sp : fc.sp = s0.sp - 112#64 := r.sp
  have hfc_perm : ∀ p, fc.mem.perm p = s0.mem.perm p := r.perm
  have hfc_lazy : ∀ p, s0.mem.isLazyFree p = false → fc.mem.isLazyFree p = false := r.lazy
  have hsp112 : 112 ≤ e.state.sp.toNat := Nat.le_trans (by decide : 112 ≤ 176) hadm.stackRoom
  have hsp112_aligned := bv64_sub112_aligned e.state.sp hsp112 hadm.spAligned
  have hfc_read_tmp : fc.mem.read64 (s0.sp - 16#64) =
      BitVec.ofNat 64 (GetTotalActiveBalance.expectedTotalActiveBalance m a) := by
    change t.mem.read64 (e.state.sp - 16#64) = _
    rw [← tmpAddr e]
    exact read64_of_holdsU64 _ _ _ (tmpSlot h hadm ent).fits (r.result good).1 (r.result good)
  have hfetchAt := caller_fetchAt hProg
  have hstackBytes : e.stackBytes = 176 := hadm.stackBytes
  have hsp112_eval : 112 ≤ s0.sp.toNat := hsp112
  have hstackIn : ∀ j < 112, stack e (s0.sp - 112#64 + BitVec.ofNat 64 j) := by
    intro j hj; unfold stack; rw [hstackBytes]; dsimp only [s0]
    rw [bv64_sub112_add_j_toNat e.state.sp hsp112_eval j hj]; omega
  have hf11 : e.prog.fetchMem fc.mem fc.pc = some i11 := by
    rw [hfc_pc]; exact hfetchAt ⟨11, by omega⟩ fc.mem (hProg ▸ hfc_load) i11 (dec11 k _ _)
  have hfc_sp_aligned : checkAddrSPAligned fc (.Offset .sp 96#64) = true := by
    unfold checkAddrSPAligned AddrMode.baseReg; change fc.spAligned = true
    unfold Arm64.State.spAligned; rw [hfc_sp]; exact hsp112_aligned
  have hfc_cr_tmp : fc.mem.canRead (s0.sp - 16#64) 8 = true := by
    apply canRead_of_perm_mono hfc_perm hfc_lazy
    exact canRead8_of_canRead1 s0.mem (s0.sp - 16#64) fun j hj => by
      have ha : s0.sp - 16#64 + BitVec.ofNat 64 j = s0.sp - 112#64 + BitVec.ofNat 64 (96 + j) := bv64_sub_add_j s0.sp 112 16 96 j rfl
      rw [ha]; exact (hadm.stackPerm _ (hstackIn (96 + j) (by omega))).1
  obtain ⟨s7, hs7_def⟩ : ∃ s7, s7 = e.prog.evalInst i11 fc := ⟨_, rfl⟩
  have hs7_st := step_ldr_sp e.prog fc 9#5 (by decide) 96#64 (s0.sp - 16#64) hfc_sp_aligned
    (by rw [hfc_sp]; bv_omega) hfc_cr_tmp
  rw [← hs7_def] at hs7_st
  obtain ⟨hs7_pc0, hs7_mem, hs7_run0, hs7_sp0, _, hs7_x9_0, hs7_reg⟩ := hs7_st
  have hs7_pc : s7.pc = e.base + 48#64 := by
    rw [hs7_pc0, hfc_pc]; exact bv64_add_add e.base 44#64 4#64 48#64 rfl
  have hs7_run : s7.status = .Running := hs7_run0.trans hfc_run
  have hs7_sp : s7.sp = s0.sp - 112#64 := hs7_sp0.trans hfc_sp

  have val : s7.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (GetTotalActiveBalance.expectedTotalActiveBalance m a) :=
    hs7_x9_0.trans hfc_read_tmp
  refine ⟨s7,hs7_run,hs7_pc,hs7_sp,hs7_mem,?_,?_,val,?_⟩
  · exact (hs7_reg 18#5 (by decide)).trans r.x18
  · exact (hs7_reg 19#5 (by decide)).trans r.dst
  · intro f ev walk
    have he : e.mkEvent i11 fc = ⟨e.base + 44#64,s0.sp - 112#64,[⟨false,s0.sp - 16#64,8⟩],none⟩ := by
      rw [h.events]
      dsimp only [mkEvent,lantern_get_total_active_balance.mkEvent,i11,dataAccesses,evalAddrMode,State.readReg64]
      rw [hfc_pc,hfc_sp,show s0.sp - 112#64 + 96#64 = s0.sp - 16#64 by bv_omega]
    have w := dwalk_flat_step_state hfc_run hf11 rfl rfl hs7_def walk
    rw [he] at w
    exact w

end Lantern.Proofs.ARM64.BuilderPaymentQuorum
