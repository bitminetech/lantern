import LanternProofs.ARM64.lantern_compute_domain.Equal
import LanternProofs.ARM64.lantern_merkle_add.MemoryMetadata
import LanternModels.ARM64.lantern_get_domainImage
import LanternProofs.GetDomain

namespace Lantern.ARM64.GetDomain

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.GetDomain
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2800000
set_option maxRecDepth 16000

open Lantern.Proofs.ARM64.lantern_sha256_at
  (linkedWords linkedArr linkedWords_length callDisp shaAddress shaOffset mkEvent fixEnv)
variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

open Lantern.ARM64.ForkDataRoot (platform field addImm byteIn)
open Lantern.Reference.ForkDataRoot (Wrote)


abbrev choose : Instr := .condSelect .W64 .CSEL (r 11) (r 11) (r 12) .CC
abbrev mv := ComputeDomain.mv

def ops : Array Instr :=
  #[field 9 2 0, field 10 0 64, immOp .ADD 11 0 56, immOp .ADD 12 0 60,
    regOp .SUBS .xzr (r 9) (r 10), choose, immOp .ADD 2 0 16, mv 0 1, mv 1 11, .b (-132)]

/-- Branch at +36 to compute_domain at -96. -/
def words := lantern_get_domain.words0.set! 9 0x17ffffdf#32
theorem decoded (i : Fin 10) : decode words[i.val]! = some ops[i.val]! := by
  decide +revert

abbrev startPC (e : Env) := e.base + 272#64
abbrev atPC (e : Env) (i : Nat) := startPC e + addr (4*i)
def program (e : Env) : Program := .ofWords (startPC e) words.toList
def sub (e : Env) (s : State) : Env := { e with state := s, entryOffset := 176 }
structure Image (e : Env) : Prop where
  offset : e.entryOffset = 272
  space : 312 ≤ shaOffset e
  loaded : (program e).CodeLoaded e.state.mem
  nested : ComputeDomain.Image (sub e e.state)

def stepBound (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  10 + ComputeDomain.stepBound m (child m a)

def machine : Lantern.Contract.Machine Args :=
  { Lantern.Proofs.ARM64.Contract.machine spec argsList Image with
    returned := fun e f => Returned e f ∧ platform f = platform e.state }

abbrev admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  Image e ∧ Admissible (argsList a) 496 (Readable a) (Writable a) e m

theorem Image.prog (h : Image e) :
    e.prog = Program.ofWords e.base (linkedWords e) [] Arm64.noSyscalls := h.nested.prog
theorem Image.mkEvent (h : Image e) : e.mkEvent = mkEvent := h.nested.mkEvent

theorem fetch (hm : Image e) (hload : (program e).CodeLoaded s.mem) (i : Fin 10)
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

end Lantern.ARM64.GetDomain
