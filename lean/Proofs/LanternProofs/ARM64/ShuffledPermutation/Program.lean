import LanternProofs.ARM64.lantern_compute_fork_data_root.Equal
import LanternProofs.ARM64.lantern_merkle_add.MemoryMetadata
import LanternModels.ARM64.lantern_compute_shuffled_permutationImage
import LanternProofs.ShuffledPermutation
import LanternProofs.ARM64.lantern_sha256_short.Equal

namespace Lantern.ARM64.ShuffledPermutation

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ShuffledPermutation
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


abbrev enter : Instr := .stp .W64 (r 29) (r 30) (.PreIndex .sp (-176))
abbrev frame : Instr := .addSubImm .W64 .ADD (r 29) .sp 0 false
abbrev save (j : Nat) (o : BitVec 64) : Instr := .stp .W64 (r j) (r (j+1)) (.Offset .sp o)
abbrev popPair (j : Nat) (o : BitVec 64) : Instr := .ldp .W64 false (r j) (r (j+1)) (.Offset .sp o)
abbrev mv (d b : Nat) : Instr := .logicalShift .W64 .ORR (r d) .xzr (r b) .LSL 0
abbrev spReg (j : Nat) (o : BitVec 12) : Instr := .addSubImm .W64 .ADD (r j) .sp o false
abbrev stackWord (j : Nat) (o : BitVec 64) : Instr := .str .X64 (r j) (.Offset .sp o)
abbrev cmp (j k : Nat) : Instr := .addSubShift .W64 .SUBS .xzr (r j) (r k) .LSL 0
abbrev checkRounds (pr : Preset) : Instr := .addSubImm .W64 .SUBS .xzr (r 24) (BitVec.ofNat 12 (rounds pr)) false
abbrev getPair (o : BitVec 64) : Instr := .ldp .W64 false (r 16) (r 17) (.Offset (r 20) o)
abbrev putPair (o : BitVec 64) : Instr := .stp .W64 (r 16) (r 17) (.Offset (r 9) o)
abbrev leave : Instr := .ldp .W64 false (r 29) (r 30) (.PostIndex .sp 176)

def ops (pr : Preset) : Array Instr :=
  #[enter,frame,save 19 16,save 21 32,save 23 48,save 25 64,save 27 80,
    field 19 0 0,mv 20 1,mv 21 2,mv 22 3,.moveWide .W64 .MOVZ (r 9) 256 32,
    cmp 19 9,.bCond .HI 340,immOp .ADD 26 19 255,.bitfield .W64 .UBFM (r 26) (r 26) 8 63,
    .bitfield .W64 .UBFM (r 9) (r 26) 59 58,immOp .ADD 9 9 8,field 10 21 0,cmp 10 9,.bCond .CC 344,
    .bitfield .W64 .UBFM (r 9) (r 19) 61 60,immOp .ADD 9 9 24,field 10 22 0,cmp 10 9,.bCond .CC 324,
    movZ 9 24,store 9 22 8,store 19 22 16,.cbz .W64 false (r 19) 244,immOp .ADD 23 22 24,
    movZ 9 0,.str .X64 (r 9) (.RegOffset (r 23) (r 9) .UXTX 3),immOp .ADD 9 9 1,
    cmp 9 19,.bCond .CC (-12),immOp .ADD 27 21 8,spReg 9 96,getPair 0,putPair 0,getPair 16,putPair 16,
    movZ 24 0,checkRounds pr,.bCond .CS 184,stackWord 24 128,spReg 0 96,movZ 9 33,stackWord 9 168,
    spReg 1 168,spReg 2 136,.bl (-604),
    .ldr .W64 .X64 false (r 9) (.Offset .sp 136),.dataProc2 .W64 .UDIV (r 10) (r 9) (r 19),
    .dataProc3 .W64 .MSUB (r 25) (r 10) (r 19) (r 9),movZ 28 0,cmp 28 26,.bCond .CS 48,
    .bitfield .W64 .UBFM (r 9) (r 28) 56 55,.logicalShift .W64 .ORR (r 9) (r 9) (r 24) .LSL 0,
    stackWord 9 128,spReg 0 96,movZ 9 37,stackWord 9 168,spReg 1 168,
    .addSubShift .W64 .ADD (r 2) (r 27) (r 28) .LSL 5,.bl (-664),immOp .ADD 28 28 1,.b (-48),
    movZ 9 0,.ldr .W64 .X64 false (r 10) (.RegOffset (r 23) (r 9) .UXTX 3),
    .addSubShift .W64 .ADD (r 11) (r 25) (r 19) .LSL 0,
    .addSubShift .W64 .SUB (r 11) (r 11) (r 10) .LSL 0,cmp 11 19,.bCond .CC 8,
    .addSubShift .W64 .SUB (r 11) (r 11) (r 19) .LSL 0,cmp 10 11,
    .condSelect .W64 .CSEL (r 12) (r 10) (r 11) .HI,
    .bitfield .W64 .UBFM (r 13) (r 12) 3 63,.ldr .W32 .B8 false (r 13) (.RegOffset (r 27) (r 13) .UXTX 0),
    .logicalImm .W64 .AND (r 12) (r 12) 7,.dataProc2 .W32 .LSRV (r 13) (r 13) (r 12),
    .logicalImm .W32 .ANDS .xzr (r 13) 0x100000001,.condSelect .W64 .CSEL (r 10) (r 11) (r 10) .NE,
    .str .X64 (r 10) (.RegOffset (r 23) (r 9) .UXTX 3),immOp .ADD 9 9 1,cmp 9 19,.bCond .CC (-68),
    immOp .ADD 24 24 1,.b (-184),
    movZ 0 0,popPair 27 80,popPair 25 64,popPair 23 48,popPair 21 32,popPair 19 16,leave,retInst,
    movZ 0 5,popPair 27 80,popPair 25 64,popPair 23 48,popPair 21 32,popPair 19 16,leave,retInst,
    movZ 0 1,popPair 27 80,popPair 25 64,popPair 23 48,popPair 21 32,popPair 19 16,leave,retInst]

def words (pr : Preset) := ((match pr with
  | .mainnet => lantern_compute_shuffled_permutation.words0
  | .minimal => lantern_compute_shuffled_permutation.words1).set! 51 0x97ffff69#32).set! 66 0x97ffff5a#32
theorem decoded (pr : Preset) (i : Fin 114) : decode (words pr)[i.val]! = some (ops pr)[i.val]! := by
  cases pr <;> decide +revert

abbrev startPC (e : Env) := e.base + 400#64
abbrev atPC (e : Env) (i : Nat) := startPC e + addr (4*i)
def program (e : Env) (pr : Preset) : Program := .ofWords (startPC e) (words pr).toList
def sub (e : Env) (s : State) : Env := { e with state := s, entryOffset := 0,stackBytes := 560 }
def low (e : Env) : Nat := e.state.sp.toNat - 176

structure Image (e : Env) (pr : Preset) : Prop where
  offset : e.entryOffset = 400
  space : 856 ≤ shaOffset e
  loaded : (program e pr).CodeLoaded e.state.mem
  nested : fixEnv (sub e e.state)
  call : e.calleeName e.base = "lantern_sha256_short"

def stepBound (m : Lantern.Reference.Memory) (a : Args) : Nat := 100 + 8*u64At m a.count + (9100 + 9100*buckets (u64At m a.count) + 30*u64At m a.count)*rounds a.preset

def machine : Lantern.Contract.Machine Args :=
  { Lantern.Proofs.ARM64.Contract.machine spec argsList (fun _ => True) with
    admissible := fun e m a => Image e a.preset ∧ Admissible (argsList a) 736 (Readable a) (Writable a) e m
    returned := fun e f => Returned e f ∧ platform f = platform e.state }

abbrev admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  Image e a.preset ∧ Admissible (argsList a) 736 (Readable a) (Writable a) e m

theorem Image.prog {pr : Preset} (h : Image e pr) :
    e.prog = Program.ofWords e.base (linkedWords (shaOffset e)) [] Arm64.noSyscalls := h.nested.2.2.2.1
theorem Image.mkEvent {pr : Preset} (h : Image e pr) : e.mkEvent = mkEvent := h.nested.2.2.1

theorem fetch {pr : Preset} (hm : Image e pr) (hload : (program e pr).CodeLoaded s.mem) (i : Fin 114)
    (hpc : s.pc = atPC e i.val) : e.prog.fetchMem s.mem s.pc = some (ops pr)[i.val]! := by
  have sz : (words pr).size = 114 := by cases pr <;> rfl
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


theorem lowFit (_ha : admitted e m a) : Fits (low e) 176 := by
  have := e.state.sp.isLt
  unfold low Fits
  omega

theorem lowAligned (ha : admitted e m a) : low e % 16 = 0 := by
  have := ha.2.spAligned
  unfold low
  omega

theorem localStack (ha : admitted e m a) {q : Reference.Address} (h : Within (low e) 176 q) : stack e q := by
  have := ha.2.stackRoom
  rw [stack,ha.2.stackBytes]
  unfold low Within at *
  omega

theorem localByte (ha : admitted e m a) (hi : i+n ≤ 176) {q : Reference.Address}
    (h : Within (low e+i) n q) : stack e q := by
  apply localStack ha
  unfold Within at *
  omega

theorem localFit (ha : admitted e m a) (hi : i+n ≤ 176) : Fits (low e+i) n := by
  have := lowFit ha
  unfold Fits at *
  omega

theorem lowAddr (ha : admitted e m a) : e.state.sp + (-176#64) = addr (low e) := by
  have := ha.2.stackRoom
  have z : e.state.sp.toNat = low e + 176 := by unfold low;omega
  have eq : e.state.sp = addr (low e) + 176#64 := by
    rw [show 176#64 = addr 176 from rfl,← BitVec.ofNat_add,← z];simp
  rw [eq,BitVec.add_assoc]
  exact BitVec.add_zero _

theorem childStack (ha : admitted e m a) (hsp : s.sp = addr (low e)) {q : Reference.Address}
    (h : stack (sub e s) q) : stack e q ∧ ¬Within (low e) 176 q := by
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
  saved : get s 18 = get e.state 18
  stable : Stable e s.mem

theorem Ready.loaded (ha : admitted e m a) (h : Ready e i s) :
    (program e a.preset).CodeLoaded s.mem := by
  have r := ha.1.space
  unfold shaOffset at r
  have fit := ha.2.placed
  have len : (program e a.preset).code.length = 456 := by rw [program, ofWords_code_length];cases a.preset <;> rfl
  have base : (program e a.preset).base.toNat = e.base.toNat + 400 := by
    change (e.base + 400#64).toNat = _
    rw [BitVec.toNat_add,show (400#64).toNat = 400 by rfl,Nat.mod_eq_of_lt (by omega)]
  apply h.stable.keep ha.1.loaded <;> omega

end Lantern.ARM64.ShuffledPermutation
