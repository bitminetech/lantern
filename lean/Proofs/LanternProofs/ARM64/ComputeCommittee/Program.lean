import LanternProofs.ARM64.ShuffledIndex.Equal
import LanternProofs.ARM64.lantern_compute_fork_data_root.Equal
import LanternProofs.ARM64.lantern_merkle_add.MemoryMetadata
import LanternModels.ARM64.lantern_compute_committeeImage
import LanternProofs.ComputeCommitteeMemory
import LanternProofs.ARM64.lantern_sha256_short.Equal

namespace Lantern.ARM64.ComputeCommittee

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ComputeCommittee
open Lantern.Reference.ShuffledIndex (rounds roundBound prefixIndex prefixBound seedAt Seed inside rootExt)
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000

open Lantern.Proofs.ARM64.lantern_sha256_short
  (linkedWords linkedArr linkedWords_length shaAddress shaOffset mkEvent fixEnv)
variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

open Lantern.ARM64.ForkDataRoot (Stable platform field store)
open Lantern.Reference.ForkDataRoot (Wrote)


abbrev enter : Instr := .stp .W64 (r 29) (r 30) (.PreIndex .sp (-128))
abbrev frame : Instr := .addSubImm .W64 .ADD (r 29) .sp 0 false
abbrev save (j : Nat) (o : BitVec 64) : Instr := .stp .W64 (r j) (r (j+1)) (.Offset .sp o)
abbrev popPair (j : Nat) (o : BitVec 64) : Instr := .ldp .W64 false (r j) (r (j+1)) (.Offset .sp o)
abbrev mv (d b : Nat) : Instr := .logicalShift .W64 .ORR (r d) .xzr (r b) .LSL 0
abbrev spReg (j : Nat) (o : BitVec 12) : Instr := .addSubImm .W64 .ADD (r j) .sp o false
abbrev stackWord (j : Nat) (o : BitVec 64) : Instr := .str .X64 (r j) (.Offset .sp o)
abbrev cmp (j k : Nat) : Instr := .addSubShift .W64 .SUBS .xzr (r j) (r k) .LSL 0
abbrev leave : Instr := .ldp .W64 false (r 29) (r 30) (.PostIndex .sp 128)

def ops (_ : Preset) : Array Instr :=
  #[enter,frame,save 19 16,save 21 32,save 23 48,save 25 64,save 27 80,
    mv 19 0,mv 20 1,mv 23 4,field 9 19 16,stackWord 9 96,field 10 2 0,field 11 3 0,
    .cbz .W64 false (r 11) 200,immOp .ADD 10 10 1,.cbz .W64 false (r 10) 184,
    .dataProc3 .W64 .UMULH (r 13) (r 9) (r 10) .xzr,.cbz .W64 true (r 13) 176,
    .dataProc3 .W64 .MADD (r 12) (r 9) (r 10) .xzr,.dataProc2 .W64 .UDIV (r 22) (r 12) (r 11),
    .addSubShift .W64 .SUB (r 12) (r 12) (r 9) .LSL 0,.dataProc2 .W64 .UDIV (r 21) (r 12) (r 11),
    cmp 21 22,.bCond .EQ 12,cmp 9 22,.bCond .CC 152,
    .addSubShift .W64 .SUB (r 12) (r 22) (r 21) .LSL 0,.bitfield .W64 .UBFM (r 13) (r 12) 61 60,
    immOp .ADD 13 13 24,field 14 5 0,cmp 14 13,.bCond .CC 136,
    movZ 13 24,store 13 5 8,store 12 5 16,immOp .ADD 24 5 24,cmp 21 22,.bCond .CS 64,
    stackWord 21 104,spReg 0 104,spReg 1 96,mv 2 20,mv 3 23,spReg 4 112,.bl (-948),
    .cbz .W64 true (r 0) 36,.ldr .W64 .X64 false (r 9) (.Offset .sp 112),immOp .ADD 10 19 24,
    .ldr .W64 .X64 false (r 9) (.RegOffset (r 10) (r 9) .UXTX 3),
    store 9 24 0,immOp .ADD 24 24 8,immOp .ADD 21 21 1,.b (-64),movZ 0 0,
    popPair 27 80,popPair 25 64,popPair 23 48,popPair 21 32,popPair 19 16,leave,retInst,
    movZ 0 4,.b (-32),movZ 0 5,.b (-40),movZ 0 1,.b (-48)]

theorem relocations : lantern_compute_committee.relocations0 = [⟨180,"lantern_compute_shuffled_index","call"⟩] := by decide
def words (_ : Preset) := lantern_compute_committee.words0.set! 45 0x97ffff13#32
theorem decoded (pr : Preset) (i : Fin 68) : decode (words pr)[i.val]! = some (ops pr)[i.val]! := by
  cases pr <;> decide +revert

abbrev startPC (e : Env) := e.base + 864#64
abbrev atPC (e : Env) (i : Nat) := startPC e + addr (4*i)
def program (e : Env) (pr : Preset) : Program := .ofWords (startPC e) (words pr).toList
def sub (e : Env) (s : State) : Env := { e with state := s, entryOffset := 96,stackBytes := 736 }
def low (e : Env) : Nat := e.state.sp.toNat - 128

structure Image (e : Env) (pr : Preset) : Prop where
  offset : e.entryOffset = 864
  space : 1136 ≤ shaOffset e
  loaded : (program e pr).CodeLoaded e.state.mem
  nested : ShuffledIndex.Image (sub e e.state) pr
  call : e.calleeName (ShuffledIndex.startPC e) = "lantern_compute_shuffled_index"

def stepBound (m : Lantern.Reference.Memory) (a : Args) : Nat := 100 + (80 + 18100*rounds a.preset)*width m a

def machine : Lantern.Contract.Machine Args :=
  { Lantern.Proofs.ARM64.Contract.machine spec argsList (fun _ => True) with
    admissible := fun e m a => Image e a.preset ∧ Admissible (argsList a) 864 (Readable a) (Writable a) e m
    returned := fun e f => Returned e f ∧ platform f = platform e.state }

abbrev admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  Image e a.preset ∧ Admissible (argsList a) 864 (Readable a) (Writable a) e m

theorem Image.prog {pr : Preset} (h : Image e pr) :
    e.prog = Program.ofWords e.base (linkedWords (shaOffset e)) [] Arm64.noSyscalls := h.nested.prog
theorem Image.mkEvent {pr : Preset} (h : Image e pr) : e.mkEvent = mkEvent := h.nested.mkEvent

theorem fetch {pr : Preset} (hm : Image e pr) (hload : (program e pr).CodeLoaded s.mem) (i : Fin 68)
    (hpc : s.pc = atPC e i.val) : e.prog.fetchMem s.mem s.pc = some (ops pr)[i.val]! := by
  have sz : (words pr).size = 68 := by cases pr <;> rfl
  have lt : i.val < (words pr).size := sz.symm ▸ i.isLt
  have hw := fetch_word_at (startPC e) (words pr) s.mem hload ⟨i.val,lt⟩
  have hd := decoded pr i
  rw [getElem!_pos _ i.val lt] at hd
  rw [hm.prog,hpc]
  have same : (Program.ofWords e.base (linkedWords (shaOffset e)) [] Arm64.noSyscalls).fetchMem =
      (program e pr).fetchMem := by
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


theorem lowFit (_ha : admitted e m a) : Fits (low e) 128 := by
  have := e.state.sp.isLt
  unfold low Fits
  omega

theorem lowAligned (ha : admitted e m a) : low e % 16 = 0 := by
  have := ha.2.spAligned
  unfold low
  omega

theorem localStack (ha : admitted e m a) {q : Reference.Address} (h : Within (low e) 128 q) : stack e q := by
  have := ha.2.stackRoom
  rw [stack,ha.2.stackBytes]
  unfold low Within at *
  omega

theorem localByte (ha : admitted e m a) (hi : i+n ≤ 128) {q : Reference.Address}
    (h : Within (low e+i) n q) : stack e q := by
  apply localStack ha
  unfold Within at *
  omega

theorem localFit (ha : admitted e m a) (hi : i+n ≤ 128) : Fits (low e+i) n := by
  have := lowFit ha
  unfold Fits at *
  omega

theorem lowAddr (ha : admitted e m a) : e.state.sp + (-128#64) = addr (low e) := by
  have := ha.2.stackRoom
  have z : e.state.sp.toNat = low e + 128 := by unfold low;omega
  have eq : e.state.sp = addr (low e) + 128#64 := by
    rw [show 128#64 = addr 128 from rfl,← BitVec.ofNat_add,← z];simp
  rw [eq,BitVec.add_assoc]
  exact BitVec.add_zero _

theorem childStack (ha : admitted e m a) (hsp : s.sp = addr (low e)) {q : Reference.Address}
    (h : stack (sub e s) q) : stack e q ∧ ¬Within (low e) 128 q := by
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
    (program e a.preset).CodeLoaded s.mem := by
  have r := ha.1.space
  unfold shaOffset at r
  have fit := ha.2.placed
  have len : (program e a.preset).code.length = 272 := by rw [program, ofWords_code_length];cases a.preset <;> rfl
  have base : (program e a.preset).base.toNat = e.base.toNat + 864 := by
    change (e.base + 864#64).toNat = _
    rw [BitVec.toNat_add,show (864#64).toNat = 864 by rfl,Nat.mod_eq_of_lt (by omega)]
  apply h.stable.keep ha.1.loaded <;> omega

end Lantern.ARM64.ComputeCommittee
