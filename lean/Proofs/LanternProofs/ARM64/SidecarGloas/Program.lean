import LanternReference.GetMaxPayloadGasLimit
import LanternReference.SidecarCall
import LanternModels.ARM64.lantern_verify_data_column_sidecarImage
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.ARM64.SidecarGloas

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.VerifyDataColumnSidecar
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6144

abbrev contract := gloasSpec


abbrev stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 16

def words (_ : Preset) := lantern_verify_data_column_sidecar.words1

abbrev field (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)

def publish (reg : Reg) : Instr := .str .X64 reg (.Offset (r 2) 0)
def cmpIdx : Instr := .addSubImm .W64 .SUBS .xzr (r 9) 128 false
def cmpLen : Instr := regOp .SUBS .xzr (r 9) (r 10)
def instrs (_ : Preset) : Array Instr :=
  #[publish .xzr,field 9 0 8,cmpIdx,.bCond .CS 44,field 9 0 24,.cbz .W64 false (r 9) 36,
    field 10 1 208,cmpLen,.bCond .NE 24,field 10 0 40,cmpLen,.bCond .NE 12,
    movZ 9 1,publish (r 9),movZ 0 0,retInst]

theorem decoded (p : Preset) (i : Fin 16) :
    decode (words p)[i.val]! = some (instrs p)[i.val]! := by cases p <;> decide +revert

def program (p : Preset) (e : Env) : Program := .ofWords e.base (words p).toList

structure Image (p : Preset) (e : Env) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 64
  prog : e.prog = program p e
  mkEvent : e.mkEvent = event

def admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  Image a.preset e ∧ Admissible (argsList a) 0 (contract.readable m a) (contract.writable m a) e m

def floatingState (s : State) := (s.vregs, s.fpsr)

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := State
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ floatingState f = floatingState e.state
  samePublic := SamePublic

theorem fetch {e : Env} {p : Preset} (h : Image p e) {s : State}
    (placed : e.prog.CodeLoaded s.mem) {i : Fin 16} (pc : s.pc = pcAt e i.val) :
    e.prog.fetchMem s.mem s.pc = some (instrs p)[i.val]! := by
  rw [h.prog] at placed ⊢
  rw [pc, pcAt, program, fetch_word_at _ _ _ placed ⟨i.val, by cases p <;> exact i.isLt⟩]
  have ix : i.val < (words p).size := by cases p <;> exact i.isLt
  simpa only [getElem!_pos (words p) i.val ix] using decoded p i

theorem getPS (s : State) (p : PState) (i : Nat) : get (s.setPState p) i = get s i := rfl



theorem loadField (p : Program) (s : State) (dst base : Nat) (off : BitVec 64)
    (hc : s.mem.canRead (get s base + off) 8 = true) :
    p.evalInst (field dst base off) s =
      (put s dst (s.mem.read64 (get s base + off))).advancePC := by
  change s.mem.canRead (s.readReg64 (.gpr (BitVec.ofNat 5 base)) + off) 8 = true at hc
  simp [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.readSized, argReg, hc]
  rfl

end Lantern.ARM64.SidecarGloas
