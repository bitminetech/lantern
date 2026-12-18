import LanternProofs.ARM64.lantern_compute_fork_data_root.Equal
import LanternProofs.ARM64.lantern_merkle_add.MemoryMetadata
import LanternModels.ARM64.lantern_is_valid_merkle_branchImage
import LanternProofs.MerkleBranch

namespace Lantern.ARM64.MerkleBranch

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.MerkleBranch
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


abbrev enter : Instr := .stp .W64 (r 29) (r 30) (.PreIndex .sp (-224))
abbrev frame : Instr := .addSubImm .W64 .ADD (r 29) .sp 0 false
abbrev save (j : Nat) (o : BitVec 64) : Instr := .stp .W64 (r j) (r (j+1)) (.Offset .sp o)
abbrev popPair (j : Nat) (o : BitVec 64) : Instr := .ldp .W64 false (r j) (r (j+1)) (.Offset .sp o)
abbrev mv (d b : Nat) : Instr := .logicalShift .W64 .ORR (r d) .xzr (r b) .LSL 0
abbrev spReg (j : Nat) (o : BitVec 12) : Instr := .addSubImm .W64 .ADD (r j) .sp o false
abbrev saveWord (o : BitVec 64) : Instr := .str .X64 (r 11) (.Offset .sp o)
abbrev invoke : Instr := .bl (-484)
abbrev stop : Instr := .cbz .W64 false (r 20) 136
abbrev bit : Instr := .tbz .W32 false (r 21) 0 12
abbrev shift : Instr := .bitfield .W64 .UBFM (r 21) (r 21) 1 63
abbrev xorOp : Instr := .logicalShift .W64 .EOR (r 10) (r 10) (r 11) .LSL 0
abbrev orOp : Instr := .logicalShift .W64 .ORR (r 9) (r 9) (r 10) .LSL 0
abbrev zeroCmp : Instr := .addSubImm .W64 .SUBS .xzr (r 9) 0 false
abbrev flag : Instr := .condSelect .W64 .CSINC (r 9) .xzr .xzr .NE
abbrev leave : Instr := .ldp .W64 false (r 29) (r 30) (.PostIndex .sp 224)

def ops : Array Instr :=
  #[enter,frame,save 19 16,save 21 32,save 23 48,save 25 64,save 27 80,
    mv 19 1,field 20 2 0,field 21 3 0,mv 22 4,mv 23 5,mv 24 0,
    stop,mv 9 24,mv 10 19,bit,mv 9 19,mv 10 24,
    field 11 9 0,saveWord 120,field 11 10 0,saveWord 152,
    field 11 9 8,saveWord 128,field 11 10 8,saveWord 160,
    field 11 9 16,saveWord 136,field 11 10 16,saveWord 168,
    field 11 9 24,saveWord 144,field 11 10 24,saveWord 176,
    movZ 11 64,saveWord 184,spReg 0 120,spReg 1 184,spReg 2 96,spReg 3 192,invoke,
    spReg 24 192,immOp .ADD 19 19 32,shift,immOp .SUB 20 20 1,.b (-132),
    movZ 9 0,field 10 24 0,field 11 22 0,xorOp,orOp,
    field 10 24 8,field 11 22 8,xorOp,orOp,
    field 10 24 16,field 11 22 16,xorOp,orOp,
    field 10 24 24,field 11 22 24,xorOp,orOp,
    zeroCmp,flag,store 9 23 0,movZ 0 0,
    popPair 27 80,popPair 25 64,popPair 23 48,popPair 21 32,popPair 19 16,leave,retInst]

def words := lantern_is_valid_merkle_branch.words0.set! 41 0x97ffff87#32
theorem decoded (i : Fin 75) : decode words[i.val]! = some ops[i.val]! := by
  decide +revert

abbrev startPC (e : Env) := e.base + 320#64
abbrev atPC (e : Env) (i : Nat) := startPC e + addr (4*i)
def program (e : Env) : Program := .ofWords (startPC e) words.toList
def sub (e : Env) (s : State) : Env := { e with state := s, entryOffset := 0,stackBytes := 432 }
def low (e : Env) : Nat := e.state.sp.toNat - 224

structure Image (e : Env) : Prop where
  offset : e.entryOffset = 320
  space : 620 ≤ shaOffset e
  loaded : (program e).CodeLoaded e.state.mem
  nested : fixEnv (sub e e.state)
  call : e.calleeName e.base = "lantern_sr_hash"

def stepBound (_ : Lantern.Reference.Memory) (a : Args) : Nat := 80 + 8600*a.count

def machine : Lantern.Contract.Machine Args :=
  { Lantern.Proofs.ARM64.Contract.machine spec argsList Image with
    returned := fun e f => Returned e f ∧ platform f = platform e.state }

abbrev admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  Image e ∧ Admissible (argsList a) 656 (Readable a) (Writable a) e m

theorem Image.prog (h : Image e) :
    e.prog = Program.ofWords e.base (linkedWords e) [] Arm64.noSyscalls := h.nested.2.2.2.1
theorem Image.mkEvent (h : Image e) : e.mkEvent = mkEvent := h.nested.2.2.1

theorem fetch (hm : Image e) (hload : (program e).CodeLoaded s.mem) (i : Fin 75)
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


theorem lowFit (_ha : admitted e m a) : Fits (low e) 224 := by
  have := e.state.sp.isLt
  unfold low Fits
  omega

theorem lowAligned (ha : admitted e m a) : low e % 16 = 0 := by
  have := ha.2.spAligned
  unfold low
  omega

theorem localStack (ha : admitted e m a) {q : Reference.Address} (h : Within (low e) 224 q) : stack e q := by
  have := ha.2.stackRoom
  rw [stack,ha.2.stackBytes]
  unfold low Within at *
  omega

theorem localByte (ha : admitted e m a) (hi : i+n ≤ 224) {q : Reference.Address}
    (h : Within (low e+i) n q) : stack e q := by
  apply localStack ha
  unfold Within at *
  omega

theorem localFit (ha : admitted e m a) (hi : i+n ≤ 224) : Fits (low e+i) n := by
  have := lowFit ha
  unfold Fits at *
  omega

theorem lowAddr (ha : admitted e m a) : e.state.sp + (-224#64) = addr (low e) := by
  have := ha.2.stackRoom
  have z : e.state.sp.toNat = low e + 224 := by unfold low;omega
  have eq : e.state.sp = addr (low e) + 224#64 := by
    rw [show 224#64 = addr 224 from rfl,← BitVec.ofNat_add,← z];simp
  rw [eq,BitVec.add_assoc]
  exact BitVec.add_zero _

theorem childStack (ha : admitted e m a) (hsp : s.sp = addr (low e)) {q : Reference.Address}
    (h : stack (sub e s) q) : stack e q ∧ ¬Within (low e) 224 q := by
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
  saved : ∀ j, j = 18 ∨ 25 ≤ j → j ≤ 28 → get s j = get e.state j
  stable : Stable e s.mem

theorem Ready.loaded (ha : admitted e m a) (h : Ready e i s) :
    (program e).CodeLoaded s.mem := by
  have r := ha.1.space
  unfold shaOffset at r
  have fit := ha.2.placed
  have len : (program e).code.length = 300 := by rw [program, ofWords_code_length];rfl
  have base : (program e).base.toNat = e.base.toNat + 320 := by
    change (e.base + 320#64).toNat = _
    rw [BitVec.toNat_add,show (320#64).toNat = 320 by rfl,Nat.mod_eq_of_lt (by omega)]
  apply h.stable.keep ha.1.loaded <;> omega

end Lantern.ARM64.MerkleBranch
