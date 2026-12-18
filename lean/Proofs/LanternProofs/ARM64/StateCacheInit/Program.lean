import LanternProofs.ARM64.SrLayout
import LanternProofs.ARM64.lantern_node_eth1_check.Facts
import LanternProofs.StateCacheInit
import LanternModels.ARM64.lantern_state_cache_initImage

namespace Lantern.ARM64.StateCacheInit

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.StateCacheInit
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_node_eth1_check
  (value putValue putOther putPC putMemPC pcNext putMemValue putSameMem wordCanRead wordCanWrite
   read64_eq_of_read8_eq read64_write64 r movz setFp iRet saves restores put putMem moveZero retStep
   step_stp_sp_pre step_stp_sp_off step_ldp_sp_off step_ldp_sp_post step_add_imm_zero)
open Lantern.Proofs.ARM64.lantern_app_store_slot (event immOp regOp)

set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

abbrev stackBase (e : Env) := e.state.sp.toNat - 48
abbrev low (e : Env) := addr (stackBase e)

abbrev saveFirst : Instr := .stp .W64 (r 29) (r 30) (.PreIndex .sp (-48))
abbrev loadFirst : Instr := .ldp .W64 false (r 29) (r 30) (.PostIndex .sp 48)
abbrev copyReg (dst src : Nat) : Instr := .logicalShift .W64 .ORR (r dst) .xzr (r src) .LSL 0

def page (x : BitVec 64) := x &&& 0xfffffffffffff000#64
def distance (base table : BitVec 64) : BitVec 21 :=
  ((page table - page (base+12)) >>> 12).truncate 21
def highWord (d : BitVec 21) : BitVec 32 :=
  1#1 ++ d.extractLsb' 0 2 ++ 16#5 ++ d.extractLsb' 2 19 ++ 1#5
def lowWord (k : BitVec 12) : BitVec 32 := 0x244#10 ++ k ++ 0x21#10

def words (d h : BitVec 21) (k : BitVec 12) : Array (BitVec 32) :=
  #[0xa9bd7bfd,0x910003fd,0xa90107e0,highWord d,lowWord k,0x910083e2,
    0xd2800003,0x97ffffb1,0xa94107e0,0xf94013e9,0xf940002a,0xeb09015f,
    0x54000163,0xf9400009,0xf9000429,0xf900083f,0x91006023,highWord h,
    lowWord k,0x910083e2,0x97ffffa4,0xa8c37bfd,0xd65f03c0,0xd2800020,
    0xa8c37bfd,0xd65f03c0]
theorem template (d h : BitVec 21) (k : BitVec 12) : words d h k =
  (((((lantern_state_cache_init.words0.set! 3 (highWord d)).set! 4 (lowWord k)).set! 7 0x97ffffb1).set!
    17 (highWord h)).set! 18 (lowWord k)).set! 20 0x97ffffa4 := by rfl

def instructions (d h : BitVec 21) (k : BitVec 12) : List Instr :=
  [saveFirst,setFp,.stp .W64 (r 0) (r 1) (.Offset .sp 16),
    .adr true (r 1) ((d.signExtend 64) <<< 12),.addSubImm .W64 .ADD (r 1) (r 1) k false,.addSubImm .W64 .ADD (r 2) .sp 32 false,
    movz 3 0,.bl (-316),.ldp .W64 false (r 0) (r 1) (.Offset .sp 16),
    .ldr .W64 .X64 false (r 9) (.Offset .sp 32),SrLayout.field 10 1 0,regOp .SUBS .xzr (r 10) (r 9),
    .bCond .CC 44,SrLayout.field 9 0 0,SrLayout.store 9 1 8,
    SrLayout.store 31 1 16,immOp .ADD 3 1 24,.adr true (r 1) ((h.signExtend 64) <<< 12),
    .addSubImm .W64 .ADD (r 1) (r 1) k false,.addSubImm .W64 .ADD (r 2) .sp 32 false,.bl (-368),
    loadFirst,iRet,movz 0 1,
    loadFirst,iRet]

theorem decodehighWord (d : BitVec 21) : decode (highWord d) = some (.adr true (r 1) ((d.signExtend 64) <<< 12)) := by
  have h0 : ((highWord d) == 0xd503201f#32) = false := by
    unfold highWord
    apply Bool.eq_false_iff.mpr
    intro h
    have bad := congrArg (fun v : BitVec 32 => v.getLsbD 1) (beq_iff_eq.mp h)
    revert bad;bv_normalize
  have h1 : (((highWord d) &&& 0xffe0001f#32) == 0xd4000001#32) = false := by
    unfold highWord
    apply Bool.eq_false_iff.mpr
    intro h
    have bad := congrArg (fun v : BitVec 32 => v.getLsbD 26) (beq_iff_eq.mp h)
    revert bad;bv_normalize
  have h2 : (((highWord d) &&& 0xffe0001f#32) == 0xd4200000#32) = false := by
    unfold highWord
    apply Bool.eq_false_iff.mpr
    intro h
    have bad := congrArg (fun v : BitVec 32 => v.getLsbD 0) (beq_iff_eq.mp h)
    revert bad;bv_normalize
  have h3 : (((highWord d) &&& 0xfffff01f#32) == 0xd503201f#32) = false := by
    unfold highWord
    apply Bool.eq_false_iff.mpr
    intro h
    have bad := congrArg (fun v : BitVec 32 => v.getLsbD 1) (beq_iff_eq.mp h)
    revert bad;bv_normalize
  have h4 : (((highWord d) &&& 0xffff0000#32) == 0#32) = false := by
    unfold highWord
    apply Bool.eq_false_iff.mpr
    intro h
    have bad := congrArg (fun v : BitVec 32 => v.getLsbD 28) (beq_iff_eq.mp h)
    revert bad;bv_normalize
  have h5 : (((highWord d) &&& 0xffffffe0#32) == 0xd50b7420#32) = false := by
    unfold highWord
    apply Bool.eq_false_iff.mpr
    intro h
    have bad := congrArg (fun v : BitVec 32 => v.getLsbD 24) (beq_iff_eq.mp h)
    revert bad;bv_normalize
  have h6 : (((highWord d) &&& 0x1f000000#32) == 0x10000000#32) = true := by
    unfold highWord
    apply beq_iff_eq.mpr
    apply BitVec.eq_of_getElem_eq
    intro i hi
    have indices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by omega
    rcases indices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> bv_normalize
  have sf : (highWord d).getLsbD 31 = true := by unfold highWord;bv_normalize
  rw [decode]
  simp only [h0,h1,h2,h3,h4,h5,h6,sf,Bool.false_eq_true,Bool.false_and,ite_false,ite_true]
  rw [show (highWord d).extractLsb' 5 19 ++ (highWord d).extractLsb' 29 2 = d by unfold highWord;bv_normalize,
    show (highWord d).extractLsb' 0 5 = 1#5 by unfold highWord;bv_normalize]
  rfl

theorem decodelowWord (k : BitVec 12) : decode (lowWord k) = some (.addSubImm .W64 .ADD (r 1) (r 1) k false) := by
  have h0 : ((lowWord k) == 0xd503201f#32) = false := by
    unfold lowWord
    apply Bool.eq_false_iff.mpr
    intro h
    have bad := congrArg (fun v : BitVec 32 => v.getLsbD 1) (beq_iff_eq.mp h)
    revert bad;bv_normalize
  have h1 : (((lowWord k) &&& 0xffe0001f#32) == 0xd4000001#32) = false := by
    unfold lowWord
    apply Bool.eq_false_iff.mpr
    intro h
    have bad := congrArg (fun v : BitVec 32 => v.getLsbD 24) (beq_iff_eq.mp h)
    revert bad;bv_normalize
  have h2 : (((lowWord k) &&& 0xffe0001f#32) == 0xd4200000#32) = false := by
    unfold lowWord
    apply Bool.eq_false_iff.mpr
    intro h
    have bad := congrArg (fun v : BitVec 32 => v.getLsbD 0) (beq_iff_eq.mp h)
    revert bad;bv_normalize
  have h3 : (((lowWord k) &&& 0xfffff01f#32) == 0xd503201f#32) = false := by
    unfold lowWord
    apply Bool.eq_false_iff.mpr
    intro h
    have bad := congrArg (fun v : BitVec 32 => v.getLsbD 1) (beq_iff_eq.mp h)
    revert bad;bv_normalize
  have h4 : (((lowWord k) &&& 0xffff0000#32) == 0#32) = false := by
    unfold lowWord
    apply Bool.eq_false_iff.mpr
    intro h
    have bad := congrArg (fun v : BitVec 32 => v.getLsbD 24) (beq_iff_eq.mp h)
    revert bad;bv_normalize
  have h5 : (((lowWord k) &&& 0xffffffe0#32) == 0xd50b7420#32) = false := by
    unfold lowWord
    apply Bool.eq_false_iff.mpr
    intro h
    have bad := congrArg (fun v : BitVec 32 => v.getLsbD 26) (beq_iff_eq.mp h)
    revert bad;bv_normalize
  have h6 : (((lowWord k) &&& 0x1f000000#32) == 0x10000000#32) = false := by
    unfold lowWord
    apply Bool.eq_false_iff.mpr
    intro h
    have bad := congrArg (fun v : BitVec 32 => v.getLsbD 24) (beq_iff_eq.mp h)
    revert bad;bv_normalize
  have h7 : (((lowWord k) &&& 0x1f800000#32) == 0x11000000#32) = true := by
    unfold lowWord
    apply beq_iff_eq.mpr
    apply BitVec.eq_of_getElem_eq
    intro i hi
    have indices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by omega
    rcases indices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> bv_normalize
  have sf : (lowWord k).getLsbD 31 = true := by unfold lowWord;bv_normalize
  rw [decode]
  simp only [h0,h1,h2,h3,h4,h5,h6,h7,sf,Bool.false_eq_true,Bool.false_and,ite_false,ite_true]
  rw [show (lowWord k).getLsbD 30 = false by unfold lowWord;bv_normalize,
    show (lowWord k).getLsbD 29 = false by unfold lowWord;bv_normalize,
    show (lowWord k).getLsbD 22 = false by unfold lowWord;bv_normalize,
    show (lowWord k).extractLsb' 10 12 = k by unfold lowWord;bv_normalize,
    show (lowWord k).extractLsb' 0 5 = 1#5 by unfold lowWord;bv_normalize,
    show (lowWord k).extractLsb' 5 5 = 1#5 by unfold lowWord;bv_normalize]
  rfl

private theorem transport {w v : BitVec 32} {x y : Instr}
    (hw : w = v) (hx : x = y) (h : decode v = some y) : decode w = some x := by
  subst v y;exact h

theorem decodeWords (d h : BitVec 21) (k : BitVec 12) (i : Fin 26) :
    decode (words d h k)[i.val]! = some (instructions d h k)[i.val]! := by
  obtain ⟨i,hi⟩ := i
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact transport (w:=(words d h k)[0]!) (v:=0xa9bd7bfd#32)
      (x:=(instructions d h k)[0]!) (y:=saveFirst) rfl rfl (by decide)
  · exact transport (w:=(words d h k)[1]!) (v:=0x910003fd#32)
      (x:=(instructions d h k)[1]!) (y:=setFp) rfl rfl (by decide)
  · exact transport (w:=(words d h k)[2]!) (v:=0xa90107e0#32)
      (x:=(instructions d h k)[2]!) (y:=.stp .W64 (r 0) (r 1) (.Offset .sp 16)) rfl rfl (by decide)
  · exact decodehighWord d
  · exact decodelowWord k
  · exact transport (w:=(words d h k)[5]!) (v:=0x910083e2#32)
      (x:=(instructions d h k)[5]!) (y:=.addSubImm .W64 .ADD (r 2) .sp 32 false) rfl rfl (by decide)
  · exact transport (w:=(words d h k)[6]!) (v:=0xd2800003#32)
      (x:=(instructions d h k)[6]!) (y:=movz 3 0) rfl rfl (by decide)
  · exact transport (w:=(words d h k)[7]!) (v:=0x97ffffb1#32)
      (x:=(instructions d h k)[7]!) (y:=.bl (-316)) rfl rfl (by decide)
  · exact transport (w:=(words d h k)[8]!) (v:=0xa94107e0#32)
      (x:=(instructions d h k)[8]!) (y:=.ldp .W64 false (r 0) (r 1) (.Offset .sp 16)) rfl rfl (by decide)
  · exact transport (w:=(words d h k)[9]!) (v:=0xf94013e9#32)
      (x:=(instructions d h k)[9]!) (y:=.ldr .W64 .X64 false (r 9) (.Offset .sp 32)) rfl rfl (by decide)
  · exact transport (w:=(words d h k)[10]!) (v:=0xf940002a#32)
      (x:=(instructions d h k)[10]!) (y:=SrLayout.field 10 1 0) rfl rfl (by decide)
  · exact transport (w:=(words d h k)[11]!) (v:=0xeb09015f#32)
      (x:=(instructions d h k)[11]!) (y:=regOp .SUBS .xzr (r 10) (r 9)) rfl rfl (by decide)
  · exact transport (w:=(words d h k)[12]!) (v:=0x54000163#32)
      (x:=(instructions d h k)[12]!) (y:=.bCond .CC 44) rfl rfl (by decide)
  · exact transport (w:=(words d h k)[13]!) (v:=0xf9400009#32)
      (x:=(instructions d h k)[13]!) (y:=SrLayout.field 9 0 0) rfl rfl (by decide)
  · exact transport (w:=(words d h k)[14]!) (v:=0xf9000429#32)
      (x:=(instructions d h k)[14]!) (y:=SrLayout.store 9 1 8) rfl rfl (by decide)
  · exact transport (w:=(words d h k)[15]!) (v:=0xf900083f#32)
      (x:=(instructions d h k)[15]!) (y:=SrLayout.store 31 1 16) rfl rfl (by decide)
  · exact transport (w:=(words d h k)[16]!) (v:=0x91006023#32)
      (x:=(instructions d h k)[16]!) (y:=immOp .ADD 3 1 24) rfl rfl (by decide)
  · exact decodehighWord h
  · exact decodelowWord k
  · exact transport (w:=(words d h k)[19]!) (v:=0x910083e2#32)
      (x:=(instructions d h k)[19]!) (y:=.addSubImm .W64 .ADD (r 2) .sp 32 false) rfl rfl (by decide)
  · exact transport (w:=(words d h k)[20]!) (v:=0x97ffffa4#32)
      (x:=(instructions d h k)[20]!) (y:=.bl (-368)) rfl rfl (by decide)
  · exact transport (w:=(words d h k)[21]!) (v:=0xa8c37bfd#32)
      (x:=(instructions d h k)[21]!) (y:=loadFirst) rfl rfl (by decide)
  · exact transport (w:=(words d h k)[22]!) (v:=0xd65f03c0#32)
      (x:=(instructions d h k)[22]!) (y:=iRet) rfl rfl (by decide)
  · exact transport (w:=(words d h k)[23]!) (v:=0xd2800020#32)
      (x:=(instructions d h k)[23]!) (y:=movz 0 1) rfl rfl (by decide)
  · exact transport (w:=(words d h k)[24]!) (v:=0xa8c37bfd#32)
      (x:=(instructions d h k)[24]!) (y:=loadFirst) rfl rfl (by decide)
  · exact transport (w:=(words d h k)[25]!) (v:=0xd65f03c0#32)
      (x:=(instructions d h k)[25]!) (y:=iRet) rfl rfl (by decide)

abbrev delta (e : Env) (a : Args) := distance e.base (addr a.table)
abbrev delta2 (e : Env) (a : Args) := distance (e.base+56) (addr a.table)
abbrev offset (a : Args) := (addr a.table).truncate 12
abbrev ops (e : Env) (a : Args) := instructions (delta e a) (delta2 e a) (offset a)

def program (e : Env) (a : Args) : Program := .ofWords e.base (words (delta e a) (delta2 e a) (offset a)).toList

def target (e : Env) := e.base - 288
def subprog (e : Env) : Program := .ofWords (target e) SrLayout.words.toList
def subimage (e : Env) := Within (target e).toNat 240

structure Match (e : Env) (a : Args) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 104
  program : e.prog = program e a
  event : e.mkEvent = event
  placed : 288 ≤ e.base.toNat
  reach : ((delta e a).signExtend 64 <<< 12) = page (addr a.table) - page (e.base+12)
  reach2 : ((delta2 e a).signExtend 64 <<< 12) = page (addr a.table) - page (e.base+68)
  name : e.calleeName (target e) = "lantern_sr_layout"
  loaded : (subprog e).CodeLoaded e.state.mem
  apart : ∀ q, subimage e q → ¬stack e q ∧ ¬Writable a q

abbrev admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  Match e a ∧ Admissible (argsList a) 48 (Readable a) (Writable a) e m

def floatingState (s : State) := (s.vregs, s.fpsr)

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := State
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ floatingState f = floatingState e.state
  samePublic := SamePublic

abbrev stepBound (_ : Lantern.Reference.Memory) (a : Args) := budget a

theorem fetch {e : Env} {a : Args} (hm : Match e a) {s : State}
    (hload : e.prog.CodeLoaded s.mem) (i : Fin 26)
    (hpc : s.pc = e.base + addr (4 * i.val)) :
    e.prog.fetchMem s.mem s.pc = some (ops e a)[i.val]! := by
  rw [hm.program] at hload ⊢
  rw [hpc, program, fetch_word_at _ _ _ hload ⟨i.val,i.isLt⟩]
  have h := decodeWords (delta e a) (delta2 e a) (offset a) i
  rw [getElem!_pos _ i.val i.isLt] at h
  exact h

end Lantern.ARM64.StateCacheInit
