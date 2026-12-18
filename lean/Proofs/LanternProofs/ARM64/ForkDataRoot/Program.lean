import LanternProofs.ARM64.lantern_sr_hash.Equal
import LanternProofs.ARM64.lantern_app_store_slot.Loop
import LanternProofs.ARM64.SeenFindKey.Steps
import LanternModels.ARM64.lantern_compute_fork_data_rootImage
import LanternProofs.ForkDataRoot

namespace Lantern.ARM64.ForkDataRoot

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ForkDataRoot
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

open Lantern.Proofs.ARM64.lantern_sha256_at
  (linkedWords linkedArr linkedWords_length callDisp shaAddress shaOffset mkEvent fixEnv)
variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

abbrev field (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)
abbrev store (src base : Nat) (off : BitVec 64) : Instr :=
  .str .X64 (if src = 31 then .xzr else r src) (.Offset (r base) off)

abbrev shortField : Instr := .ldr .W32 .W32 false (r 9) (.Offset (r 0) 0)
abbrev cmpLimit : Instr := .addSubImm .W64 .SUBS .xzr (r 9) 256 true

def ops : Array Instr :=
  #[field 9 2 0, cmpLimit, .bCond .CC 80, shortField, store 9 2 32,
    store 31 2 40, store 31 2 48, store 31 2 56,
    field 9 1 0, store 9 2 64, field 9 1 8, store 9 2 72,
    field 9 1 16, store 9 2 80, field 9 1 24, store 9 2 88,
    movZ 9 64, store 9 2 96, immOp .ADD 0 2 32, immOp .ADD 1 2 96,
    immOp .ADD 2 2 8, .b (-164), movZ 0 1, retInst]

/-- B at byte 84 of the caller targets the first instruction of sr_hash, 80 bytes before it. -/
def words := lantern_compute_fork_data_root.words0.set! 21 0x17ffffd7#32
theorem decoded (i : Fin 24) : decode words[i.val]! = some ops[i.val]! := by
  decide +revert

abbrev startPC (e : Env) := e.base + 80#64
abbrev atPC (e : Env) (i : Nat) := startPC e + addr (4*i)
def program (e : Env) : Program := .ofWords (startPC e) words.toList
def tailEnv (e : Env) (s : State) : Env := { e with state := s, entryOffset := 0 }
structure Image (e : Env) : Prop where
  offset : e.entryOffset = 80
  space : 176 ≤ shaOffset e
  loaded : (program e).CodeLoaded e.state.mem
  tail : fixEnv (tailEnv e e.state)

abbrev stepBound (m : Lantern.Reference.Memory) (a : Args) :=
  24 + Lantern.ARM64.lantern_sr_hash.stepBound m (pair a)

def platform (s : State) := (s.vregs,s.fpsr,s.tpidrEl0)
def machine : Lantern.Contract.Machine Args :=
  { Lantern.Proofs.ARM64.Contract.machine spec argsList Image with
    returned := fun e f => Returned e f ∧ platform f = platform e.state }

abbrev admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  Image e ∧ Admissible (argsList a) 432 (Readable a) (Writable a) e m

theorem Image.prog (h : Image e) :
    e.prog = Program.ofWords e.base (linkedWords e) [] Arm64.noSyscalls := h.tail.2.2.2.1
theorem Image.mkEvent (h : Image e) : e.mkEvent = mkEvent := h.tail.2.2.1

theorem fetch (hm : Image e) (hload : (program e).CodeLoaded s.mem) (i : Fin 24)
    (hpc : s.pc = atPC e i.val) : e.prog.fetchMem s.mem s.pc = some ops[i.val]! := by
  have hw := fetch_word_at (startPC e) words s.mem hload ⟨i.val,i.isLt⟩
  have hd := decoded i
  rw [getElem!_pos _ i.val i.isLt] at hd
  rw [hm.prog,hpc]
  have same : (Program.ofWords e.base (linkedWords e) [] Arm64.noSyscalls).fetchMem =
      (program e).fetchMem := by
    funext mem pc
    simp [Program.fetchMem, Program.externAt?, Program.hookAtOff?,program,Program.ofWords]
  rw [same]
  exact hw.trans hd

theorem forward (h : s.pc = atPC e i) : s.advancePC.pc = atPC e (i+1) := by
  change s.pc + 4#64 = _
  rw [h,atPC,atPC,Nat.mul_add,Nat.mul_one,addr,addr,BitVec.ofNat_add,BitVec.add_assoc]

end Lantern.ARM64.ForkDataRoot
