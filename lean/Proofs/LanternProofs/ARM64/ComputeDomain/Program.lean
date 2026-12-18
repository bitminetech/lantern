import LanternProofs.ARM64.lantern_compute_fork_data_root.Equal
import LanternProofs.ARM64.lantern_merkle_add.MemoryMetadata
import LanternModels.ARM64.lantern_compute_domainImage
import LanternProofs.ComputeDomain

namespace Lantern.ARM64.ComputeDomain

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ComputeDomain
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

open Lantern.ARM64.ForkDataRoot (Stable platform field store)
open Lantern.Reference.ForkDataRoot (Wrote)


abbrev enter : Instr := .stp .W64 (r 29) (r 30) (.PreIndex .sp (-64))
abbrev frame : Instr := .addSubImm .W64 .ADD (r 29) .sp 0 false
abbrev save : Instr := .stp .W64 (r 0) (r 4) (.Offset .sp 16)
abbrev mv (d b : Nat) : Instr := .logicalShift .W64 .ORR (r d) .xzr (r b) .LSL 0
abbrev temp : Instr := .addSubImm .W64 .ADD (r 3) .sp 32 false
abbrev invoke : Instr := .bl (-124)
abbrev branch : Instr := .cbz .W64 true (r 0) 56
abbrev restore : Instr := .ldp .W64 false (r 9) (r 10) (.Offset .sp 16)
abbrev short (dst base off : Nat) : Instr := .ldr .W32 .W32 false (r dst) (.Offset (r base) (addr off))
abbrev put32 (d off : Nat) : Instr := .str .W32 (r d) (.Offset (r 10) (addr off))
abbrev unscaled (off : Nat) : Instr := .str .X64 (r 12) (.UnscaledOffset (r 10) (addr off))
abbrev rootPtr : Instr := .addSubImm .W64 .ADD (r 11) .sp 32 false
abbrev leave : Instr := .ldp .W64 false (r 29) (r 30) (.PostIndex .sp 64)
def ops : Array Instr :=
  #[enter,frame,save,mv 0 1,mv 1 2,mv 2 3,temp,invoke,branch,restore,
    short 11 9 0,put32 11 0,rootPtr,
    field 12 11 0,unscaled 4,field 12 11 8,unscaled 12,
    field 12 11 16,unscaled 20,short 12 11 24,put32 12 28,
    movZ 0 0,leave,retInst]

/-- BL at entry+28 reaches the preceding ForkDataRoot entry at entry-96. -/
def words := lantern_compute_domain.words0.set! 7 0x97ffffe1#32
theorem decoded (i : Fin 24) : decode words[i.val]! = some ops[i.val]! := by
  decide +revert

abbrev startPC (e : Env) := e.base + 176#64
abbrev atPC (e : Env) (i : Nat) := startPC e + addr (4*i)
def program (e : Env) : Program := .ofWords (startPC e) words.toList
def sub (e : Env) (s : State) : Env := { e with state := s, entryOffset := 80,stackBytes := 432 }
def low (e : Env) : Nat := e.state.sp.toNat - 64
def dst (e : Env) : Nat := low e + 32

structure Image (e : Env) : Prop where
  offset : e.entryOffset = 176
  space : 272 ≤ shaOffset e
  loaded : (program e).CodeLoaded e.state.mem
  nested : ForkDataRoot.Image (sub e e.state)
  call : e.calleeName (ForkDataRoot.startPC e) = "lantern_compute_fork_data_root"

def stepBound (m : Lantern.Reference.Memory) (a : Args) : Nat := 24 + ForkDataRoot.stepBound m (fork a a.out)

def machine : Lantern.Contract.Machine Args :=
  { Lantern.Proofs.ARM64.Contract.machine spec argsList Image with
    returned := fun e f => Returned e f ∧ platform f = platform e.state }

abbrev admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  Image e ∧ Admissible (argsList a) 496 (Readable a) (Writable a) e m

theorem Image.prog (h : Image e) :
    e.prog = Program.ofWords e.base (linkedWords e) [] Arm64.noSyscalls := h.nested.prog
theorem Image.mkEvent (h : Image e) : e.mkEvent = mkEvent := h.nested.mkEvent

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

theorem dwalk_shift_bind {prog : Arm64.Program} {mkEv : Arm64.Instr → Arm64.State → Event}
    {d k : Nat} {s m f : Arm64.State} {evs1 evs2 : List Event}
    (w1 : DWalk prog mkEv d s m evs1) (w2 : DWalk prog mkEv k m f evs2) :
    DWalk prog mkEv (d + k + 1) s f (evs1 ++ evs2) := by
  induction w1 with
  | @last s i run fetched isret alive =>
    rw [List.singleton_append]
    have hdepth : depthAfter i (0 + k + 1) = k := by
      have hnc : isCall i = false := by cases i <;> simp_all [isReturn, isCall]
      simp [depthAfter, isret, hnc]
    exact .step run fetched (by omega) (by rw [hdepth]; exact w2)
  | @step d s mid i evs run fetched inner rest ih =>
    rw [List.cons_append]
    have hdepth : depthAfter i (d + k + 1) = depthAfter i d + k + 1 := by
      have hsh := depthAfter_shift i d (k + 1) inner
      omega
    exact .step run fetched (by omega) (by rw [hdepth]; exact ih w2)


theorem lowFit (_ha : admitted e m a) : Fits (low e) 64 := by
  have := e.state.sp.isLt
  unfold low Fits
  omega

theorem lowAligned (ha : admitted e m a) : low e % 16 = 0 := by
  have := ha.2.spAligned
  unfold low
  omega

theorem localStack (ha : admitted e m a) {q : Reference.Address} (h : Within (low e) 64 q) : stack e q := by
  have := ha.2.stackRoom
  rw [stack,ha.2.stackBytes]
  unfold low Within at *
  omega

theorem localByte (ha : admitted e m a) (hi : i+n ≤ 64) {q : Reference.Address}
    (h : Within (low e+i) n q) : stack e q := by
  apply localStack ha
  unfold Within at *
  omega

theorem localFit (ha : admitted e m a) (hi : i+n ≤ 64) : Fits (low e+i) n := by
  have := lowFit ha
  unfold Fits at *
  omega

theorem lowAddr (ha : admitted e m a) : e.state.sp + (-64#64) = addr (low e) := by
  have := ha.2.stackRoom
  have z : e.state.sp.toNat = low e + 64 := by unfold low;omega
  have eq : e.state.sp = addr (low e) + 64#64 := by
    rw [show 64#64 = addr 64 from rfl,← BitVec.ofNat_add,← z];simp
  rw [eq,BitVec.add_assoc]
  exact BitVec.add_zero _

theorem childStack (ha : admitted e m a) (hsp : s.sp = addr (low e)) {q : Reference.Address}
    (h : stack (sub e s) q) : stack e q ∧ ¬Within (low e) 64 q := by
  have hl := lowFit ha
  unfold Fits at hl
  simp only [stack,sub,hsp,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : low e < 2^64)] at h
  rw [stack,ha.2.stackBytes]
  unfold Within low at *
  omega

structure Ready (e : Env) (i : Nat) (s : State) : Prop where
  pc : s.pc = atPC e i
  running : s.status = .Running
  sp : s.sp = addr (low e)
  fp : platform s = platform e.state
  saved : ∀ j, 18 ≤ j → j ≤ 28 → get s j = get e.state j
  stable : Stable e s.mem

theorem Ready.loaded (ha : admitted e m a) (h : Ready e i s) :
    (program e).CodeLoaded s.mem := by
  have r := ha.1.space
  unfold shaOffset at r
  have fit := ha.2.placed
  have len : (program e).code.length = 96 := by rw [program, ofWords_code_length];rfl
  have base : (program e).base.toNat = e.base.toNat + 176 := by
    change (e.base + 176#64).toNat = _
    rw [BitVec.toNat_add,show (176#64).toNat = 176 by rfl,Nat.mod_eq_of_lt (by omega)]
  apply h.stable.keep ha.1.loaded <;> omega

end Lantern.ARM64.ComputeDomain
