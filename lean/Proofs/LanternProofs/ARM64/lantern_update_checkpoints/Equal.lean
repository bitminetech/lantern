import LanternReference.UpdateCheckpoints
import LanternModels.ARM64.lantern_update_checkpointsImage
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers

/-!
ARM64 (`Armv8.0-A`, AAPCS64) formal verification (`equal`, `publicTrace`, `nonVacuity`) for
`lantern_update_checkpoints` (`fork` object, 92 bytes / 23 words, presets `mainnet` and `minimal`,
all 8 forks `phase0`..`gloas`, all 3 OSes `linux`/`windows`/`macos`).
-/
namespace Lantern.ARM64.lantern_update_checkpoints

open Arm64
open Lantern.Models
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_update_checkpoints
open Lantern.Reference
open Lantern.Reference.UpdateCheckpoints
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem

abbrev spec := Lantern.Reference.UpdateCheckpoints.spec

private theorem words0_size : words0.size = 23 := by decide

private abbrev iAddJust : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 3#5) (.gpr 0#5) 0x18#12 false
private abbrev iAddFin  : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 3#5) (.gpr 0#5) 0x40#12 false
private abbrev iRet     : Arm64.Instr := .ret (.gpr 30#5)

private abbrev rLdrSrcEpoch (src : BitVec 5) : Arm64.Instr := .ldr .W64 .X64 false (.gpr 16#5) (.Offset (.gpr src) 0#64)
private abbrev rLdrDstEpoch : Arm64.Instr := .ldr .W64 .X64 false (.gpr 17#5) (.Offset (.gpr 3#5) 0#64)
private abbrev rCmpEpoch    : Arm64.Instr := .addSubShift .W64 .SUBS .xzr (.gpr 16#5) (.gpr 17#5) .LSL 0
private abbrev rBls         : Arm64.Instr := .bCond .LS 0x1c#64
private abbrev rLdp0 (src : BitVec 5) : Arm64.Instr := .ldp .W64 false (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr src) 0#64)
private abbrev rStp0        : Arm64.Instr := .stp .W64 (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr 3#5) 0#64)
private abbrev rLdp1 (src : BitVec 5) : Arm64.Instr := .ldp .W64 false (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr src) 0x10#64)
private abbrev rStp1        : Arm64.Instr := .stp .W64 (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr 3#5) 0x10#64)
private abbrev rLdrTail (src : BitVec 5) : Arm64.Instr := .ldr .W64 .X64 false (.gpr 16#5) (.Offset (.gpr src) 0x20#64)
private abbrev rStrTail     : Arm64.Instr := .str .X64 (.gpr 16#5) (.Offset (.gpr 3#5) 0x20#64)

private def raiseInstr (src : BitVec 5) : Nat → Arm64.Instr
  | 0 => rLdrSrcEpoch src
  | 1 => rLdrDstEpoch
  | 2 => rCmpEpoch
  | 3 => rBls
  | 4 => rLdp0 src
  | 5 => rStp0
  | 6 => rLdp1 src
  | 7 => rStp1
  | 8 => rLdrTail src
  | _ => rStrTail

private theorem dec_0  : Arm64.decode words0[0]  = some iAddJust := by decide
private theorem dec_1  : Arm64.decode words0[1]  = some (rLdrSrcEpoch 1#5) := by decide
private theorem dec_2  : Arm64.decode words0[2]  = some rLdrDstEpoch := by decide
private theorem dec_3  : Arm64.decode words0[3]  = some rCmpEpoch := by decide
private theorem dec_4  : Arm64.decode words0[4]  = some rBls := by decide
private theorem dec_5  : Arm64.decode words0[5]  = some (rLdp0 1#5) := by decide
private theorem dec_6  : Arm64.decode words0[6]  = some rStp0 := by decide
private theorem dec_7  : Arm64.decode words0[7]  = some (rLdp1 1#5) := by decide
private theorem dec_8  : Arm64.decode words0[8]  = some rStp1 := by decide
private theorem dec_9  : Arm64.decode words0[9]  = some (rLdrTail 1#5) := by decide
private theorem dec_10 : Arm64.decode words0[10] = some rStrTail := by decide
private theorem dec_11 : Arm64.decode words0[11] = some iAddFin := by decide
private theorem dec_12 : Arm64.decode words0[12] = some (rLdrSrcEpoch 2#5) := by decide
private theorem dec_13 : Arm64.decode words0[13] = some rLdrDstEpoch := by decide
private theorem dec_14 : Arm64.decode words0[14] = some rCmpEpoch := by decide
private theorem dec_15 : Arm64.decode words0[15] = some rBls := by decide
private theorem dec_16 : Arm64.decode words0[16] = some (rLdp0 2#5) := by decide
private theorem dec_17 : Arm64.decode words0[17] = some rStp0 := by decide
private theorem dec_18 : Arm64.decode words0[18] = some (rLdp1 2#5) := by decide
private theorem dec_19 : Arm64.decode words0[19] = some rStp1 := by decide
private theorem dec_20 : Arm64.decode words0[20] = some (rLdrTail 2#5) := by decide
private theorem dec_21 : Arm64.decode words0[21] = some rStrTail := by decide
private theorem dec_22 : Arm64.decode words0[22] = some iRet := by decide

private theorem dec_block1 (k : Nat) (hk : k < 10) :
    Arm64.decode (words0[1 + k]'(by rw [words0_size]; omega)) = some (raiseInstr 1#5 k) := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact dec_1
  · exact dec_2
  · exact dec_3
  · exact dec_4
  · exact dec_5
  · exact dec_6
  · exact dec_7
  · exact dec_8
  · exact dec_9
  · exact dec_10

private theorem dec_block2 (k : Nat) (hk : k < 10) :
    Arm64.decode (words0[12 + k]'(by rw [words0_size]; omega)) = some (raiseInstr 2#5 k) := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact dec_12
  · exact dec_13
  · exact dec_14
  · exact dec_15
  · exact dec_16
  · exact dec_17
  · exact dec_18
  · exact dec_19
  · exact dec_20
  · exact dec_21

def mkEv (inst : Arm64.Instr) (s : Arm64.State) : Event :=
  { pc := s.pc
    low := s.sp
    accesses := dataAccesses inst s
    target := match inst with
      | .bl offset => some (s.pc + offset)
      | .blr rn => some (s.readReg64 rn)
      | _ => none }

def HasImage (e : Env) : Prop :=
  e.prog = Arm64.Program.ofWords e.base words0.toList ∧
  e.textBytes = 92 ∧
  e.mkEvent = mkEv ∧
  e.entryOffset = 0

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.ARM64.Contract.machine spec argsList HasImage

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 23

private theorem regFile_read_write_ne (rf : RegFile) {i j : BitVec 5} (v : BitVec 64) (h : i ≠ j) :
    (rf.write j v).read i = rf.read i := by
  simp [RegFile.read, RegFile.write, h]

private theorem regFile_read_write_same (rf : RegFile) (i : BitVec 5) (v : BitVec 64) :
    (rf.write i v).read i = v := by
  simp [RegFile.read, RegFile.write]

private def pubFilter (e : Env) (p : Lantern.Reference.Address) : Bool :=
  !(decide (Lantern.Proofs.ARM64.Contract.stack e p)) &&
    !(decide (Lantern.Proofs.ARM64.Contract.image e p))

private theorem pubFilter_eq {e₁ e₂ : Env} (hpub : SamePublic e₁ e₂) :
    pubFilter e₁ = pubFilter e₂ := by
  rcases hpub with ⟨hbase, htb, _, hsb, _, hsp, _⟩
  funext p
  simp [pubFilter, Lantern.Proofs.ARM64.Contract.stack, Lantern.Proofs.ARM64.Contract.image,
    Within, hbase, htb, hsb, hsp]

private theorem dataBytes_append (e : Env) (w : Bool) (xs ys : List Event) :
    dataBytes e w (xs ++ ys) = dataBytes e w xs ++ dataBytes e w ys := by
  simp [dataBytes, List.flatMap_append, List.filter_append]

private theorem calls_append (e : Env) (xs ys : List Event) :
    calls e (xs ++ ys) = calls e xs ++ calls e ys := by
  simp [calls, List.filterMap_append]

private inductive DSeg (prog : Arm64.Program) (mkEv : Arm64.Instr → Arm64.State → Event) :
    Arm64.State → Arm64.State → List Event → Prop
  | nil (s : Arm64.State) : DSeg prog mkEv s s []
  | step {s t : Arm64.State} {i : Arm64.Instr} {evs : List Event}
      (running : s.status = .Running)
      (fetched : prog.fetchMem s.mem s.pc = some i)
      (nr : isReturn i = false)
      (nc : isCall i = false)
      (_alive : (prog.evalInst i s).status = .Running)
      (rest : DSeg prog mkEv (prog.evalInst i s) t evs) :
      DSeg prog mkEv s t (mkEv i s :: evs)

private theorem dwalk_prepend_steps {prog : Arm64.Program} {mkEv : Arm64.Instr → Arm64.State → Event}
    {s1 s2 s3 : Arm64.State} {evs1 evs2 : List Event}
    (w1 : DSeg prog mkEv s1 s2 evs1) (w2 : DWalk prog mkEv 0 s2 s3 evs2) :
    DWalk prog mkEv 0 s1 s3 (evs1 ++ evs2) := by
  induction w1 with
  | nil => exact w2
  | step hrun hfetch hnr hnc _halive _rest ih =>
    refine DWalk.step hrun hfetch (fun h => by simp [hnr] at h) ?_
    rw [depthAfter_flat 0 hnr hnc]
    exact ih w2

private theorem read64_extractLsb_byte (mem : Arm64.Memory) (s : Nat) (hs : Fits s 8)
    (j : Nat) (hj : j < 8) :
    (mem.read64 (addr s)).extractLsb' (8 * j) 8 = mem.read8 (addr (s + j)) := by
  have ha : ∀ k < 8, addr s + BitVec.ofNat 64 k = addr (s + k) := fun k hk =>
    addr_add_nat s k (by unfold Fits at hs; omega)
  simp only [Arm64.Memory.read64, ha 0 (by omega), ha 1 (by omega), ha 2 (by omega),
    ha 3 (by omega), ha 4 (by omega), ha 5 (by omega), ha 6 (by omega), ha 7 (by omega)]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, BitVec.getLsbD_append,
    BitVec.getLsbD_append, BitVec.getLsbD_append, BitVec.getLsbD_append,
    BitVec.getLsbD_append, BitVec.getLsbD_append]
  have hjc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  have hkc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases hjc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hkc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp

private theorem read64_toNat_eq_u64At' (mem : Arm64.Memory) (m : Lantern.Reference.Memory)
    (hm : ∀ p, mem.read8 p = m p) (a : Nat) (_hfit : Fits a 8) :
    (mem.read64 (addr a)).toNat = u64At m a :=
  read64_toNat_eq_u64At mem m hm a

private theorem step_add_imm (prog : Arm64.Program) (rd rn : BitVec 5) (imm : BitVec 12) (s : Arm64.State)
    (hrd : rd ≠ 31#5) :
    let s' := prog.evalInst (.addSubImm .W64 .ADD (.gpr rd) (.gpr rn) imm false) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr rd) = s.readReg64 (.gpr rn) + imm.zeroExtend 64 ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heval : prog.evalInst (.addSubImm .W64 .ADD (.gpr rd) (.gpr rn) imm false) s =
      (s.writeReg64 (.gpr rd) (AddWithCarry64 (s.readReg64 (.gpr rn)) (imm.zeroExtend 64) false).1).advancePC := by
    unfold Arm64.Program.evalInst Arm64.execInstWithSvc Arm64.execAddSubImm
    simp [evalAddSub, Arm64.State.writeReg, Arm64.State.readReg]
  rw [heval]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => ?_⟩
  · exact (writeReg64_readReg64_same s rd hrd _).trans (addWithCarry64_false_res _ _)
  · exact writeReg64_readReg64_diff s rd k _ hk

private theorem step_ldr (prog : Arm64.Program) (rt rn : BitVec 5) (off ea : BitVec 64) (s : Arm64.State)
    (hrt : rt ≠ 31#5) (hea : s.readReg64 (.gpr rn) + off = ea) (hcan : s.mem.canRead ea 8 = true) :
    let s' := prog.evalInst (.ldr .W64 .X64 false (.gpr rt) (.Offset (.gpr rn) off)) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr rt) = s.mem.read64 ea ∧
    (∀ k : BitVec 5, k ≠ rt → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execLdr, checkAddrSPAligned,
    checkRegSPAligned, evalAddrMode, AddrMode.baseReg, Arm64.State.writeReg,
    Arm64.MemWidth.bytes, Arm64.Memory.readSized, hea, hcan,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrt _

private theorem step_str (prog : Arm64.Program) (rt rn : BitVec 5) (off ea : BitVec 64) (s : Arm64.State)
    (_hrn : rn ≠ 31#5) (hea : s.readReg64 (.gpr rn) + off = ea) (hcan : s.mem.canWrite ea 8 = true) :
    let s' := prog.evalInst (.str .X64 (.gpr rt) (.Offset (.gpr rn) off)) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem.write64 ea (s.readReg64 (.gpr rt)) ∧
    s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execStr, checkAddrSPAligned,
    checkRegSPAligned, evalAddrMode, AddrMode.baseReg, hea, hcan,
    Bool.false_eq_true, Bool.not_true, ↓reduceIte, Arm64.MemWidth.bytes,
    Arm64.Memory.writeSized, Arm64.State.advancePC, Arm64.State.setMem]
  exact ⟨trivial, trivial, trivial, trivial, fun _ => rfl⟩

private theorem allPerm_write64 (mem : Arm64.Memory) (a v : BitVec 64) (pred : Option Perm → Bool) :
    ∀ n (p : BitVec 64), (mem.write64 a v).allPerm pred p n = mem.allPerm pred p n
  | 0, _ => rfl
  | n + 1, p => by simp only [Arm64.Memory.allPerm, perm_write64, allPerm_write64 mem a v pred n]

private theorem isLazyFree_write8_ne (m : Arm64.Memory) {a p : BitVec 64} (v : BitVec 8) (h : p ≠ a) :
    (m.write8 a v).isLazyFree p = m.isLazyFree p := by
  simp [Arm64.Memory.isLazyFree, Arm64.Memory.write8, h]

private theorem isLazyFree_write64_outside (m : Arm64.Memory) (base : Nat) (hFits : Fits base 8)
    (v : BitVec 64) (p : BitVec 64) (hOut : ¬Within base 8 p) :
    (m.write64 (addr base) v).isLazyFree p = m.isLazyFree p := by
  have hNe : ∀ j < 8, p ≠ addr base + BitVec.ofNat 64 j := by
    intro j hj heq; apply hOut; rw [heq]; exact addr_within_sub hFits (off := 0) (by omega) hj
  simp only [Arm64.Memory.write64]
  rw [isLazyFree_write8_ne _ _ (hNe 7 (by omega)), isLazyFree_write8_ne _ _ (hNe 6 (by omega)),
    isLazyFree_write8_ne _ _ (hNe 5 (by omega)), isLazyFree_write8_ne _ _ (hNe 4 (by omega)),
    isLazyFree_write8_ne _ _ (hNe 3 (by omega)), isLazyFree_write8_ne _ _ (hNe 2 (by omega)),
    isLazyFree_write8_ne _ _ (hNe 1 (by omega)), isLazyFree_write8_ne _ _ (hNe 0 (by omega))]

private theorem dataBytes_nil (e : Env) (w : Bool) : dataBytes e w [] = [] := rfl

private theorem dataBytes_of_empty (e : Env) (w : Bool) (ev : Event) (evs : List Event)
    (h : ev.accesses = []) : dataBytes e w (ev :: evs) = dataBytes e w evs := by
  simp only [dataBytes, List.flatMap_cons, h, List.nil_append]

private theorem dataBytes_of_read8 (e : Env) (a : BitVec 64) (ev : Event) (evs : List Event)
    (h : ev.accesses = [⟨false, a, 8⟩]) :
    dataBytes e false (ev :: evs) =
      ((List.range 8).map fun j => a + BitVec.ofNat 64 j).filter (pubFilter e) ++ dataBytes e false evs ∧
    dataBytes e true (ev :: evs) = dataBytes e true evs := by
  constructor
  · simp only [dataBytes, List.flatMap_cons, h, List.filter_append,
      show (([{ write := false, address := a, bytes := 8 }] : List DataAccess).filter fun x => x.write == false) =
        [⟨false, a, 8⟩] from rfl,
      List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, DataAccess.addresses]; rfl
  · simp only [dataBytes, List.flatMap_cons, h, List.filter_append,
      show (([{ write := false, address := a, bytes := 8 }] : List DataAccess).filter fun x => x.write == true) =
        [] from rfl,
      List.nil_append]

private theorem dataBytes_of_read8_pair (e : Env) (a b : BitVec 64) (ev : Event) (evs : List Event)
    (h : ev.accesses = [⟨false, a, 8⟩, ⟨false, b, 8⟩]) :
    dataBytes e false (ev :: evs) =
      ((List.range 8).map fun j => a + BitVec.ofNat 64 j).filter (pubFilter e) ++
      ((List.range 8).map fun j => b + BitVec.ofNat 64 j).filter (pubFilter e) ++
      dataBytes e false evs ∧
    dataBytes e true (ev :: evs) = dataBytes e true evs := by
  constructor
  · simp only [dataBytes, List.flatMap_cons, h, List.filter_append,
      show (([{ write := false, address := a, bytes := 8 }, ⟨false, b, 8⟩] : List DataAccess).filter fun x => x.write == false) =
        [⟨false, a, 8⟩, ⟨false, b, 8⟩] from rfl,
      List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, DataAccess.addresses, List.append_assoc]; rfl
  · simp only [dataBytes, List.flatMap_cons, h, List.filter_append,
      show (([{ write := false, address := a, bytes := 8 }, ⟨false, b, 8⟩] : List DataAccess).filter fun x => x.write == true) =
        [] from rfl,
      List.nil_append]

private theorem dataBytes_of_write8 (e : Env) (a : BitVec 64) (ev : Event) (evs : List Event)
    (h : ev.accesses = [⟨true, a, 8⟩]) :
    dataBytes e false (ev :: evs) = dataBytes e false evs ∧
    dataBytes e true (ev :: evs) =
      ((List.range 8).map fun j => a + BitVec.ofNat 64 j).filter (pubFilter e) ++ dataBytes e true evs := by
  constructor
  · simp only [dataBytes, List.flatMap_cons, h, List.filter_append,
      show (([{ write := true, address := a, bytes := 8 }] : List DataAccess).filter fun x => x.write == false) =
        [] from rfl,
      List.nil_append]
  · simp only [dataBytes, List.flatMap_cons, h, List.filter_append,
      show (([{ write := true, address := a, bytes := 8 }] : List DataAccess).filter fun x => x.write == true) =
        [⟨true, a, 8⟩] from rfl,
      List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, DataAccess.addresses]; rfl

private theorem dataBytes_of_write8_pair (e : Env) (a b : BitVec 64) (ev : Event) (evs : List Event)
    (h : ev.accesses = [⟨true, a, 8⟩, ⟨true, b, 8⟩]) :
    dataBytes e false (ev :: evs) = dataBytes e false evs ∧
    dataBytes e true (ev :: evs) =
      ((List.range 8).map fun j => a + BitVec.ofNat 64 j).filter (pubFilter e) ++
      ((List.range 8).map fun j => b + BitVec.ofNat 64 j).filter (pubFilter e) ++
      dataBytes e true evs := by
  constructor
  · simp only [dataBytes, List.flatMap_cons, h, List.filter_append,
      show (([{ write := true, address := a, bytes := 8 }, ⟨true, b, 8⟩] : List DataAccess).filter fun x => x.write == false) =
        [] from rfl,
      List.nil_append]
  · simp only [dataBytes, List.flatMap_cons, h, List.filter_append,
      show (([{ write := true, address := a, bytes := 8 }, ⟨true, b, 8⟩] : List DataAccess).filter fun x => x.write == true) =
        [⟨true, a, 8⟩, ⟨true, b, 8⟩] from rfl,
      List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, DataAccess.addresses, List.append_assoc]; rfl

private theorem allNoLazyFree_write64_of_true (mem : Arm64.Memory) (a v : BitVec 64) :
    ∀ n (p : BitVec 64), mem.allNoLazyFree p n = true → (mem.write64 a v).allNoLazyFree p n = true
  | 0, _, _ => rfl
  | n + 1, p, h => by
    simp only [Arm64.Memory.allNoLazyFree, Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
    exact ⟨isLazyFree_write64_false mem a p v h.1, allNoLazyFree_write64_of_true mem a v n (p + 1#64) h.2⟩

private theorem canRead_write64_of_true (mem : Arm64.Memory) (a v p : BitVec 64) (n : Nat)
    (h : mem.canRead p n = true) : (mem.write64 a v).canRead p n = true := by
  simp only [Arm64.Memory.canRead, Bool.and_eq_true] at h ⊢
  exact ⟨by rw [allPerm_write64]; exact h.1, allNoLazyFree_write64_of_true mem a v n p h.2⟩

private theorem canWrite_write64 (mem : Arm64.Memory) (a v p : BitVec 64) (n : Nat) :
    (mem.write64 a v).canWrite p n = mem.canWrite p n := by
  simp only [Arm64.Memory.canWrite, allPerm_write64]

private theorem step_ldp (prog : Arm64.Program) (rt1 rt2 rn : BitVec 5) (off ea1 ea2 : BitVec 64) (s : Arm64.State)
    (h1 : rt1 ≠ 31#5) (h2 : rt2 ≠ 31#5) (hea1 : s.readReg64 (.gpr rn) + off = ea1) (hea2 : ea1 + 8#64 = ea2)
    (hcan1 : s.mem.canRead ea1 8 = true) (hcan2 : s.mem.canRead ea2 8 = true) :
    prog.evalInst (.ldp .W64 false (.gpr rt1) (.gpr rt2) (.Offset (.gpr rn) off)) s =
      { s with
        regs := (s.regs.write rt1 (s.mem.read64 ea1)).write rt2 (s.mem.read64 ea2)
        pc := s.pc + 4#64 } := by
  have hb1 : (rt1 == 31#5) = false := beq_false_of_ne h1
  have hb2 : (rt2 == 31#5) = false := beq_false_of_ne h2
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execLdp, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, evalAddrMode, hea1, hea2, MemWidth.bytes,
    hcan1, hcan2, Bool.and_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Arm64.Memory.readSized, Arm64.State.writeReg, Arm64.State.writeReg64, hb1, hb2,
    Arm64.State.advancePC]

private theorem step_stp (prog : Arm64.Program) (rt1 rt2 rn : BitVec 5) (off ea1 ea2 : BitVec 64) (s : Arm64.State)
    (hea1 : s.readReg64 (.gpr rn) + off = ea1) (hea2 : ea1 + 8#64 = ea2)
    (hcan1 : s.mem.canWrite ea1 8 = true) (hcan2 : s.mem.canWrite ea2 8 = true) :
    prog.evalInst (.stp .W64 (.gpr rt1) (.gpr rt2) (.Offset (.gpr rn) off)) s =
      { s with
        mem := (s.mem.write64 ea1 (s.readReg64 (.gpr rt1))).write64 ea2 (s.readReg64 (.gpr rt2))
        pc := s.pc + 4#64 } := by
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execStp, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, evalAddrMode, hea1, hea2, MemWidth.bytes,
    hcan1, hcan2, Bool.and_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Arm64.Memory.writeSized, Arm64.State.advancePC, Arm64.State.setMem]

private theorem sub_carry64_c (a b : BitVec 64) :
    (AddWithCarry64 a (~~~b) true).2.c = decide (b.toNat ≤ a.toNat) := by
  unfold AddWithCarry64; dsimp only
  change (1#65 + ((~~~b).setWidth 65 + a.setWidth 65)).msb = decide (b.toNat ≤ a.toNat)
  have ha := a.isLt; have hb := b.isLt
  have hnot : (~~~b).toNat = 2 ^ 64 - 1 - b.toNat := BitVec.toNat_not
  have hsum : (1#65 + ((~~~b).setWidth 65 + a.setWidth 65)).toNat = 2 ^ 64 + a.toNat - b.toNat := by
    simp only [BitVec.toNat_add, BitVec.toNat_setWidth, hnot, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [BitVec.msb_eq_decide, hsum]
  by_cases hle : b.toNat ≤ a.toNat <;> simp [hle] <;> omega

private theorem sub_carry64_z (a b : BitVec 64) :
    (AddWithCarry64 a (~~~b) true).2.z = decide (a = b) := by
  unfold AddWithCarry64; dsimp only
  change ((1#65 + ((~~~b).setWidth 65 + a.setWidth 65)).setWidth 64 == 0#64) = decide (a = b)
  have ha := a.isLt; have hb := b.isLt
  have hnot : (~~~b).toNat = 2 ^ 64 - 1 - b.toNat := BitVec.toNat_not
  have hsum : (1#65 + ((~~~b).setWidth 65 + a.setWidth 65)).toNat = 2 ^ 64 + a.toNat - b.toNat := by
    simp only [BitVec.toNat_add, BitVec.toNat_setWidth, hnot, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have htrunc : ((1#65 + ((~~~b).setWidth 65 + a.setWidth 65)).setWidth 64).toNat = (a - b).toNat := by
    simp only [BitVec.toNat_setWidth, hsum, BitVec.toNat_sub]; omega
  have hbeq : ((1#65 + ((~~~b).setWidth 65 + a.setWidth 65)).setWidth 64) = a - b :=
    BitVec.eq_of_toNat_eq htrunc
  rw [hbeq]
  by_cases heq : a = b
  · subst heq; simp
  · have hne : a - b ≠ 0#64 := by
      intro h; apply heq
      have ht := congrArg BitVec.toNat h
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat] at ht
      apply BitVec.eq_of_toNat_eq; omega
    simp [heq, hne]

private theorem step_cmp_rr (prog : Arm64.Program) (rn rm : BitVec 5) (s : Arm64.State) :
    let x := s.readReg64 (.gpr rn)
    let y := s.readReg64 (.gpr rm)
    let s' := prog.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr rn) (.gpr rm) .LSL 0) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate.c = decide (y.toNat ≤ x.toNat) ∧
    s'.pstate.z = decide (x = y) ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heval : prog.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr rn) (.gpr rm) .LSL 0) s =
      ((s.writeReg64 .xzr (AddWithCarry64 (s.readReg64 (.gpr rn)) (~~~(s.readReg64 (.gpr rm))) true).1).setPState
        (AddWithCarry64 (s.readReg64 (.gpr rn)) (~~~(s.readReg64 (.gpr rm))) true).2).advancePC := by
    unfold Arm64.Program.evalInst Arm64.execInstWithSvc Arm64.execAddSubShift
    simp [shiftVal, shift64, evalAddSub, Arm64.State.writeReg, Arm64.State.readReg]
  rw [heval]
  refine ⟨rfl, rfl, rfl, rfl, sub_carry64_c _ _, sub_carry64_z _ _, ?_⟩
  intro k
  simp [Arm64.State.setPState, Arm64.State.advancePC, Arm64.State.writeReg64,
    Arm64.State.readReg64]

private theorem step_bCond (prog : Arm64.Program) (c : CondCode) (off : BitVec 64) (s : Arm64.State) :
    let s' := prog.evalInst (.bCond c off) s
    s'.pc = (if ConditionHolds c s.pstate then s.pc + off else s.pc + 4#64) ∧
    s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heval : prog.evalInst (.bCond c off) s =
      if ConditionHolds c s.pstate then s.setPC (s.pc + off) else s.advancePC := rfl
  rw [heval]
  split <;> exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem eval_raise (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (himg : HasImage e)
    (_hadm : Admissible (argsList a) (spec.stackBound .arm64 m a) (spec.readable m a) (spec.writable m a) e m)
    (s : Arm64.State) (srcReg : BitVec 5) (baseIdx dstAddr srcAddr : Nat)
    (hBaseBound : baseIdx + 10 ≤ 22)
    (hdecBlock : ∀ (k : Nat) (hk : k < 10), Arm64.decode (words0[baseIdx + k]'(by have := hBaseBound; rw [words0_size]; omega)) = some (raiseInstr srcReg k))
    (hSrcNe : srcReg ≠ 3#5 ∧ srcReg ≠ 16#5 ∧ srcReg ≠ 17#5 ∧ srcReg ≠ 31#5)
    (hRun : s.status = .Running)
    (hLoaded : e.prog.CodeLoaded s.mem)
    (hPc : s.pc = e.base + BitVec.ofNat 64 (4 * baseIdx))
    (hSp : s.sp = e.state.sp)
    (hX3 : s.readReg64 (.gpr 3#5) = addr dstAddr)
    (hSrc : s.readReg64 (.gpr srcReg) = addr srcAddr)
    (hDstFit : Fits dstAddr 40)
    (hSrcFit : Fits srcAddr 40)
    (hApart : Apart dstAddr 40 srcAddr 40)
    (hCanReadSrc : ∀ p, Within srcAddr 40 p → s.mem.canRead p 1 = true)
    (hCanRW_Dst : ∀ p, Within dstAddr 40 p → s.mem.canRead p 1 = true ∧ s.mem.canWrite p 1 = true)
    (hDstNotImg : ∀ p, Within dstAddr 40 p → ¬image e p) :
    ∃ evs f,
      DSeg e.prog e.mkEvent s f evs ∧
      f.status = .Running ∧
      f.pc = e.base + BitVec.ofNat 64 (4 * (baseIdx + 10)) ∧
      f.sp = s.sp ∧
      e.prog.CodeLoaded f.mem ∧
      (∀ k : BitVec 5, k ≠ 16#5 → k ≠ 17#5 → f.readReg64 (.gpr k) = s.readReg64 (.gpr k)) ∧
      (∀ p, ¬Within dstAddr 40 p → f.mem.read8 p = s.mem.read8 p) ∧
      (∀ p, ¬Within dstAddr 40 p → f.mem.perm p = s.mem.perm p ∧ f.mem.isLazyFree p = s.mem.isLazyFree p) ∧
      (∀ ev ∈ evs, ev.low = e.state.sp) ∧
      (if u64At (fun p => s.mem.read8 p) dstAddr < u64At (fun p => s.mem.read8 p) srcAddr then
        (∀ i < 40, f.mem.read8 (addr (dstAddr + i)) = s.mem.read8 (addr (srcAddr + i))) ∧
        dataBytes e false evs =
          ((List.range 8).map (fun j => addr srcAddr + BitVec.ofNat 64 j) ++
           (List.range 8).map (fun j => addr dstAddr + BitVec.ofNat 64 j) ++
           (List.range 8).map (fun j => addr srcAddr + BitVec.ofNat 64 j) ++
           (List.range 8).map (fun j => addr (srcAddr + 8) + BitVec.ofNat 64 j) ++
           (List.range 8).map (fun j => addr (srcAddr + 16) + BitVec.ofNat 64 j) ++
           (List.range 8).map (fun j => addr (srcAddr + 24) + BitVec.ofNat 64 j) ++
           (List.range 8).map (fun j => addr (srcAddr + 32) + BitVec.ofNat 64 j)).filter (pubFilter e) ∧
        dataBytes e true evs =
          ((List.range 8).map (fun j => addr dstAddr + BitVec.ofNat 64 j) ++
           (List.range 8).map (fun j => addr (dstAddr + 8) + BitVec.ofNat 64 j) ++
           (List.range 8).map (fun j => addr (dstAddr + 16) + BitVec.ofNat 64 j) ++
           (List.range 8).map (fun j => addr (dstAddr + 24) + BitVec.ofNat 64 j) ++
           (List.range 8).map (fun j => addr (dstAddr + 32) + BitVec.ofNat 64 j)).filter (pubFilter e) ∧
        calls e evs = [] ∧
        evs.length = 10
      else
        f.mem = s.mem ∧
        dataBytes e false evs =
          ((List.range 8).map (fun j => addr srcAddr + BitVec.ofNat 64 j) ++
           (List.range 8).map (fun j => addr dstAddr + BitVec.ofNat 64 j)).filter (pubFilter e) ∧
        dataBytes e true evs = [] ∧
        calls e evs = [] ∧
        evs.length = 4) := by
  rcases himg with ⟨hProg, hText, hMkEv, hEntry⟩
  have hDstFit0 : Fits dstAddr 8 := by unfold Fits at hDstFit ⊢; omega
  have hDstFit8 : Fits (dstAddr + 8) 8 := by unfold Fits at hDstFit ⊢; omega
  have hDstFit16 : Fits (dstAddr + 16) 8 := by unfold Fits at hDstFit ⊢; omega
  have hDstFit24 : Fits (dstAddr + 24) 8 := by unfold Fits at hDstFit ⊢; omega
  have hDstFit32 : Fits (dstAddr + 32) 8 := by unfold Fits at hDstFit ⊢; omega
  have hSrcFit0 : Fits srcAddr 8 := by unfold Fits at hSrcFit ⊢; omega
  have hSrcFit8 : Fits (srcAddr + 8) 8 := by unfold Fits at hSrcFit ⊢; omega
  have hSrcFit16 : Fits (srcAddr + 16) 8 := by unfold Fits at hSrcFit ⊢; omega
  have hSrcFit24 : Fits (srcAddr + 24) 8 := by unfold Fits at hSrcFit ⊢; omega
  have hSrcFit32 : Fits (srcAddr + 32) 8 := by unfold Fits at hSrcFit ⊢; omega

  have fetchAt : ∀ (k : Nat) (hk : k < 10) (mem : Arm64.Memory) (hL : e.prog.CodeLoaded mem),
      e.prog.fetchMem mem (e.base + BitVec.ofNat 64 (4 * (baseIdx + k))) = some (raiseInstr srcReg k) := by
    intro k hk mem hL
    rw [hProg, fetch_word_at e.base words0 mem (by simpa [hProg] using hL) ⟨baseIdx + k, by rw [words0_size]; omega⟩]
    exact hdecBlock k hk

  have hCanR_src0 : s.mem.canRead (addr srcAddr) 8 = true :=
    canRead8_of_canRead1 s.mem (addr srcAddr) fun j hj => by
      rw [addr_add_nat srcAddr j (by unfold Fits at hSrcFit; omega)]
      exact hCanReadSrc _ ⟨by unfold Fits at hSrcFit; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega,
        by unfold Fits at hSrcFit; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega⟩
  have hCanR_dst0 : s.mem.canRead (addr dstAddr) 8 = true :=
    canRead8_of_canRead1 s.mem (addr dstAddr) fun j hj => by
      rw [addr_add_nat dstAddr j (by unfold Fits at hDstFit; omega)]
      exact (hCanRW_Dst _ ⟨by unfold Fits at hDstFit; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega,
        by unfold Fits at hDstFit; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega⟩).1

  -- Step 0: ldr x16, [srcReg]
  have f0 : e.prog.fetchMem s.mem s.pc = some (rLdrSrcEpoch srcReg) := by
    rw [hPc]; exact fetchAt 0 (by omega) s.mem hLoaded
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst (rLdrSrcEpoch srcReg) s := ⟨_, rfl⟩
  have hst0 := step_ldr e.prog 16#5 srcReg 0#64 (addr srcAddr) s (by decide) (by rw [hSrc, BitVec.add_zero]) hCanR_src0
  change let s' := e.prog.evalInst (rLdrSrcEpoch srcReg) s; _ at hst0
  rw [← hs1] at hst0
  rcases hst0 with ⟨hPc1, hMem1, hStat1, hSp1, hX16_1, hReg1⟩
  have hPc1' : s1.pc = e.base + BitVec.ofNat 64 (4 * (baseIdx + 1)) := by
    rw [hPc1, hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; try exact congrArg (fun x => e.base + BitVec.ofNat 64 x) (by omega)
  have hRun1 : s1.status = .Running := by rw [hStat1, hRun]
  have hLoaded1 : e.prog.CodeLoaded s1.mem := by rw [hMem1]; exact hLoaded
  have hX3_1 : s1.readReg64 (.gpr 3#5) = addr dstAddr := by rw [hReg1 3#5 (by decide), hX3]
  have hSrc_1 : s1.readReg64 (.gpr srcReg) = addr srcAddr := by rw [hReg1 srcReg hSrcNe.2.1, hSrc]

  -- Step 1: ldr x17, [x3]
  have f1 : e.prog.fetchMem s1.mem s1.pc = some rLdrDstEpoch := by
    rw [hMem1, hPc1']; exact fetchAt 1 (by omega) s.mem hLoaded
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = e.prog.evalInst rLdrDstEpoch s1 := ⟨_, rfl⟩
  have hst1 := step_ldr e.prog 17#5 3#5 0#64 (addr dstAddr) s1 (by decide)
    (by rw [hX3_1, BitVec.add_zero]) (by rw [hMem1]; exact hCanR_dst0)
  change let s' := e.prog.evalInst rLdrDstEpoch s1; _ at hst1
  rw [← hs2] at hst1
  rcases hst1 with ⟨hPc2, hMem2, hStat2, hSp2, hX17_2, hReg2⟩
  have hPc2' : s2.pc = e.base + BitVec.ofNat 64 (4 * (baseIdx + 2)) := by
    rw [hPc2, hPc1', BitVec.add_assoc, ← BitVec.ofNat_add]; try exact congrArg (fun x => e.base + BitVec.ofNat 64 x) (by omega)
  have hRun2 : s2.status = .Running := by rw [hStat2, hRun1]
  have hLoaded2 : e.prog.CodeLoaded s2.mem := by rw [hMem2]; exact hLoaded1
  have hX16_2 : s2.readReg64 (.gpr 16#5) = s.mem.read64 (addr srcAddr) := by
    rw [hReg2 16#5 (by decide), hX16_1]
  have hX17_2' : s2.readReg64 (.gpr 17#5) = s.mem.read64 (addr dstAddr) := by
    rw [hX17_2, hMem1]

  -- Step 2: cmp x16, x17
  have f2 : e.prog.fetchMem s2.mem s2.pc = some rCmpEpoch := by
    rw [hMem2, hMem1, hPc2']; exact fetchAt 2 (by omega) s.mem hLoaded
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = e.prog.evalInst rCmpEpoch s2 := ⟨_, rfl⟩
  have hst2 := step_cmp_rr e.prog 16#5 17#5 s2
  dsimp only at hst2
  rw [← hs3] at hst2
  rcases hst2 with ⟨hPc3, hMem3, hStat3, hSp3, hC3, hZ3, hReg3⟩
  have hPc3' : s3.pc = e.base + BitVec.ofNat 64 (4 * (baseIdx + 3)) := by
    rw [hPc3, hPc2', BitVec.add_assoc, ← BitVec.ofNat_add]; try exact congrArg (fun x => e.base + BitVec.ofNat 64 x) (by omega)
  have hRun3 : s3.status = .Running := by rw [hStat3, hRun2]
  have hLoaded3 : e.prog.CodeLoaded s3.mem := by rw [hMem3]; exact hLoaded2
  have hNewNat : (s2.readReg64 (.gpr 16#5)).toNat = u64At (fun p => s.mem.read8 p) srcAddr := by
    rw [hX16_2]; exact read64_toNat_eq_u64At' s.mem _ (fun _ => rfl) srcAddr hSrcFit0
  have hOldNat : (s2.readReg64 (.gpr 17#5)).toNat = u64At (fun p => s.mem.read8 p) dstAddr := by
    rw [hX17_2']; exact read64_toNat_eq_u64At' s.mem _ (fun _ => rfl) dstAddr hDstFit0

  -- Step 3: b.ls +0x1c
  have f3 : e.prog.fetchMem s3.mem s3.pc = some rBls := by
    rw [hMem3, hMem2, hMem1, hPc3']; exact fetchAt 3 (by omega) s.mem hLoaded
  obtain ⟨s4, hs4⟩ : ∃ s4, s4 = e.prog.evalInst rBls s3 := ⟨_, rfl⟩
  have hst3 := step_bCond e.prog .LS 0x1c#64 s3
  change let s' := e.prog.evalInst rBls s3; _ at hst3
  rw [← hs4] at hst3
  rcases hst3 with ⟨hPc4, hMem4, hStat4, hSp4, hReg4⟩
  have hRun4 : s4.status = .Running := by rw [hStat4, hRun3]
  have hLoaded4 : e.prog.CodeLoaded s4.mem := by rw [hMem4]; exact hLoaded3
  have hs4_mem : s4.mem = s.mem := by rw [hMem4, hMem3, hMem2, hMem1]
  have hs4_sp : s4.sp = s.sp := by rw [hSp4, hSp3, hSp2, hSp1]
  have hReg04 : ∀ k : BitVec 5, k ≠ 16#5 → k ≠ 17#5 → s4.readReg64 (.gpr k) = s.readReg64 (.gpr k) := by
    intro k hk16 hk17
    rw [hReg4 k, hReg3 k, hReg2 k hk17, hReg1 k hk16]

  by_cases hlt : u64At (fun p => s.mem.read8 p) dstAddr < u64At (fun p => s.mem.read8 p) srcAddr
  · -- Branch NOT taken: ConditionHolds .LS s3.pstate = false
    have hHoldFalse : ConditionHolds .LS s3.pstate = false := by
      have hc : s3.pstate.c = true := by
        rw [hC3, hNewNat, hOldNat]
        exact decide_eq_true (by omega)
      have hz : s3.pstate.z = false := by
        rw [hZ3]
        have hne : s2.readReg64 (.gpr 16#5) ≠ s2.readReg64 (.gpr 17#5) := by
          intro heq
          have := congrArg BitVec.toNat heq
          rw [hNewNat, hOldNat] at this; omega
        exact decide_eq_false hne
      simp [ConditionHolds, hc, hz]
    have hPc4' : s4.pc = e.base + BitVec.ofNat 64 (4 * (baseIdx + 4)) := by
      rw [hPc4]; simp only [hHoldFalse, Bool.false_eq_true, ↓reduceIte]; rw [hPc3', BitVec.add_assoc, ← BitVec.ofNat_add]
      try exact congrArg (fun x => e.base + BitVec.ofNat 64 x) (by omega)
    have hX3_4 : s4.readReg64 (.gpr 3#5) = addr dstAddr := by
      rw [hReg04 3#5 (by decide) (by decide), hX3]
    have hSrc_4 : s4.readReg64 (.gpr srcReg) = addr srcAddr := by
      rw [hReg04 srcReg hSrcNe.2.1 hSrcNe.2.2.1, hSrc]

    -- Precompute permissions for src[8..40) and dst[0..40)
    have hCanR_src8 : s.mem.canRead (addr (srcAddr + 8)) 8 = true :=
      canRead8_of_canRead1 s.mem (addr (srcAddr + 8)) fun j hj => by
        rw [addr_add_nat (srcAddr + 8) j (by unfold Fits at hSrcFit; omega)]
        exact hCanReadSrc _ ⟨by unfold Fits at hSrcFit; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega,
          by unfold Fits at hSrcFit; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega⟩
    have hCanR_src16 : s.mem.canRead (addr (srcAddr + 16)) 8 = true :=
      canRead8_of_canRead1 s.mem (addr (srcAddr + 16)) fun j hj => by
        rw [addr_add_nat (srcAddr + 16) j (by unfold Fits at hSrcFit; omega)]
        exact hCanReadSrc _ ⟨by unfold Fits at hSrcFit; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega,
          by unfold Fits at hSrcFit; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega⟩
    have hCanR_src24 : s.mem.canRead (addr (srcAddr + 24)) 8 = true :=
      canRead8_of_canRead1 s.mem (addr (srcAddr + 24)) fun j hj => by
        rw [addr_add_nat (srcAddr + 24) j (by unfold Fits at hSrcFit; omega)]
        exact hCanReadSrc _ ⟨by unfold Fits at hSrcFit; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega,
          by unfold Fits at hSrcFit; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega⟩
    have hCanR_src32 : s.mem.canRead (addr (srcAddr + 32)) 8 = true :=
      canRead8_of_canRead1 s.mem (addr (srcAddr + 32)) fun j hj => by
        rw [addr_add_nat (srcAddr + 32) j (by unfold Fits at hSrcFit; omega)]
        exact hCanReadSrc _ ⟨by unfold Fits at hSrcFit; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega,
          by unfold Fits at hSrcFit; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega⟩
    have hCanW_dst : ∀ off, off + 8 ≤ 40 → s.mem.canWrite (addr (dstAddr + off)) 8 = true := fun off hoff =>
      canWrite8_of_canWrite1 s.mem (addr (dstAddr + off)) fun j hj => by
        rw [addr_add_nat (dstAddr + off) j (by unfold Fits at hDstFit; omega)]
        exact (hCanRW_Dst _ ⟨by unfold Fits at hDstFit; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega,
          by unfold Fits at hDstFit; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega⟩).2

    let v0 := s.mem.read64 (addr srcAddr)
    let v1 := s.mem.read64 (addr (srcAddr + 8))
    let v2 := s.mem.read64 (addr (srcAddr + 16))
    let v3 := s.mem.read64 (addr (srcAddr + 24))
    let v4 := s.mem.read64 (addr (srcAddr + 32))

    -- Step 4: ldp x16, x17, [srcReg]
    have f4 : e.prog.fetchMem s4.mem s4.pc = some (rLdp0 srcReg) := by
      rw [hs4_mem, hPc4']; exact fetchAt 4 (by omega) s.mem hLoaded
    obtain ⟨s5, hs5⟩ : ∃ s5, s5 = e.prog.evalInst (rLdp0 srcReg) s4 := ⟨_, rfl⟩
    have hAddSrc8 : addr srcAddr + 8#64 = addr (srcAddr + 8) := addr_add_nat srcAddr 8 (by unfold Fits at hSrcFit; omega)
    have s5_eq : s5 = { s4 with
        regs := (s4.regs.write 16#5 v0).write 17#5 v1
        pc := e.base + BitVec.ofNat 64 (4 * (baseIdx + 5)) } := by
      have hpc' : e.base + BitVec.ofNat 64 (4 * (baseIdx + 4)) + 4#64 = e.base + BitVec.ofNat 64 (4 * (baseIdx + 5)) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact congrArg (fun x => e.base + BitVec.ofNat 64 x) (by omega)
      rw [hs5, step_ldp e.prog 16#5 17#5 srcReg 0#64 (addr srcAddr) (addr (srcAddr + 8)) s4
        (by decide) (by decide) (by rw [hSrc_4, BitVec.add_zero]) hAddSrc8
        (by rw [hs4_mem]; exact hCanR_src0) (by rw [hs4_mem]; exact hCanR_src8),
        hs4_mem, hPc4', hpc']
    have hRun5 : s5.status = .Running := by rw [s5_eq]; exact hRun4
    have hX3_5 : s5.readReg64 (.gpr 3#5) = addr dstAddr := by
      rw [s5_eq, Arm64.State.readReg64]
      simp only [beq_iff_eq, show (3#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
      rw [regFile_read_write_ne _ _ (by decide : (3#5 : BitVec 5) ≠ 17#5),
        regFile_read_write_ne _ _ (by decide : (3#5 : BitVec 5) ≠ 16#5)]
      exact hX3_4
    have hSrc_5 : s5.readReg64 (.gpr srcReg) = addr srcAddr := by
      rw [s5_eq, Arm64.State.readReg64]
      simp only [beq_iff_eq, hSrcNe.2.2.2, ite_false]
      rw [regFile_read_write_ne _ _ hSrcNe.2.2.1, regFile_read_write_ne _ _ hSrcNe.2.1]
      simpa only [Arm64.State.readReg64, beq_iff_eq, hSrcNe.2.2.2, ite_false] using hSrc_4
    have hX16_5 : s5.readReg64 (.gpr 16#5) = v0 := by
      rw [s5_eq, Arm64.State.readReg64]
      simp only [beq_iff_eq, show (16#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
      rw [regFile_read_write_ne _ _ (by decide : (16#5 : BitVec 5) ≠ 17#5)]
      exact regFile_read_write_same _ 16#5 _
    have hX17_5 : s5.readReg64 (.gpr 17#5) = v1 := by
      rw [s5_eq, Arm64.State.readReg64]
      simp only [beq_iff_eq, show (17#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
      exact regFile_read_write_same _ 17#5 _

    -- Step 5: stp x16, x17, [x3]
    have f5 : e.prog.fetchMem s5.mem s5.pc = some rStp0 := by
      rw [show s5.mem = s.mem by rw [s5_eq, hs4_mem],
        show s5.pc = e.base + BitVec.ofNat 64 (4 * (baseIdx + 5)) by rw [s5_eq]]
      exact fetchAt 5 (by omega) s.mem hLoaded
    obtain ⟨s6, hs6⟩ : ∃ s6, s6 = e.prog.evalInst rStp0 s5 := ⟨_, rfl⟩
    have hAddDst8 : addr dstAddr + 8#64 = addr (dstAddr + 8) := addr_add_nat dstAddr 8 (by unfold Fits at hDstFit; omega)
    let mem1 := (s.mem.write64 (addr dstAddr) v0).write64 (addr (dstAddr + 8)) v1
    have s6_eq : s6 = { s5 with
        mem := mem1
        pc := e.base + BitVec.ofNat 64 (4 * (baseIdx + 6)) } := by
      have hsm5 : s5.mem = s.mem := by rw [s5_eq, hs4_mem]
      have hspc5 : s5.pc = e.base + BitVec.ofNat 64 (4 * (baseIdx + 5)) := by rw [s5_eq]
      have hpc' : e.base + BitVec.ofNat 64 (4 * (baseIdx + 5)) + 4#64 = e.base + BitVec.ofNat 64 (4 * (baseIdx + 6)) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact congrArg (fun x => e.base + BitVec.ofNat 64 x) (by omega)
      rw [hs6, step_stp e.prog 16#5 17#5 3#5 0#64 (addr dstAddr) (addr (dstAddr + 8)) s5
        (by rw [hX3_5, BitVec.add_zero]) hAddDst8
        (by rw [hsm5]; simpa using hCanW_dst 0 (by omega)) (by rw [hsm5]; exact hCanW_dst 8 (by omega)),
        hsm5, hX16_5, hX17_5, hspc5, hpc']
    have hRun6 : s6.status = .Running := by rw [s6_eq]; exact hRun5
    have hLoaded6 : e.prog.CodeLoaded mem1 := by
      unfold Arm64.Program.CodeLoaded at hLoaded ⊢
      obtain ⟨hal, hfit, hbytes⟩ := hLoaded
      refine ⟨hal, hfit, fun i hi => ?_⟩
      have hbase_eq : e.prog.base = e.base := by rw [hProg]; rfl
      have hlen : e.prog.code.length = 92 := by
        rw [hProg, ofWords_code_length]; rw [show words0.toList.length = 23 by decide]
      have hfit' : e.base.toNat + 92 ≤ 2 ^ 64 := by rw [← hbase_eq, ← hlen]; exact hfit
      have hi92 : i < 92 := by rw [hlen] at hi; exact hi
      have hNotW : ¬Within dstAddr 40 (e.prog.base + BitVec.ofNat 64 i) := by
        intro hw
        apply hDstNotImg _ hw
        change Within e.base.toNat e.textBytes _
        rw [hbase_eq]
        have hlt : e.base.toNat + i < 2 ^ 64 := by omega
        have hi64 : i < 2 ^ 64 := by omega
        have hnat : (e.base + BitVec.ofNat 64 i).toNat = e.base.toNat + i := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64, Nat.mod_eq_of_lt hlt]
        refine ⟨by rw [hnat]; omega, by rw [hnat, hText]; omega⟩
      have hnot0 : ¬Within dstAddr 8 (e.prog.base + BitVec.ofNat 64 i) :=
        fun h => hNotW ⟨by unfold Within at h; omega, by unfold Within at h; omega⟩
      have hnot8 : ¬Within (dstAddr + 8) 8 (e.prog.base + BitVec.ofNat 64 i) :=
        fun h => hNotW ⟨by unfold Within at h; omega, by unfold Within at h; omega⟩
      obtain ⟨hb, hp, hlf⟩ := hbytes i hi
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [mem1]
        rw [read8_write64_outside _ (dstAddr + 8) hDstFit8 v1 _ hnot8,
          read8_write64_outside _ dstAddr hDstFit0 v0 _ hnot0]
        exact hb
      · dsimp only [mem1]; rw [perm_write64, perm_write64]; exact hp
      · dsimp only [mem1]; exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ hlf)

    -- Step 6: ldp x16, x17, [srcReg, #16]
    have f6 : e.prog.fetchMem s6.mem s6.pc = some (rLdp1 srcReg) := by
      rw [show s6.mem = mem1 by rw [s6_eq],
        show s6.pc = e.base + BitVec.ofNat 64 (4 * (baseIdx + 6)) by rw [s6_eq]]
      exact fetchAt 6 (by omega) mem1 hLoaded6
    obtain ⟨s7, hs7⟩ : ∃ s7, s7 = e.prog.evalInst (rLdp1 srcReg) s6 := ⟨_, rfl⟩
    have hSrc_6 : s6.readReg64 (.gpr srcReg) = addr srcAddr := by rw [s6_eq]; exact hSrc_5
    have hX3_6 : s6.readReg64 (.gpr 3#5) = addr dstAddr := by rw [s6_eq]; exact hX3_5
    have hAddSrc16 : addr srcAddr + 0x10#64 = addr (srcAddr + 16) := addr_add_nat srcAddr 16 (by unfold Fits at hSrcFit; omega)
    have hAddSrc24 : addr (srcAddr + 16) + 8#64 = addr (srcAddr + 24) := addr_add_nat (srcAddr + 16) 8 (by unfold Fits at hSrcFit; omega)
    have hmem1_src : ∀ j, j < 40 → mem1.read8 (addr (srcAddr + j)) = s.mem.read8 (addr (srcAddr + j)) := by
      intro j hj
      have hnotW : ¬Within dstAddr 40 (addr (srcAddr + j)) := by
        have hlt : srcAddr + j < 2 ^ 64 := by unfold Fits at hSrcFit; omega
        unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
        unfold Apart at hApart; omega
      have hnot0 : ¬Within dstAddr 8 (addr (srcAddr + j)) := fun h => hnotW ⟨by unfold Within at h; omega, by unfold Within at h; omega⟩
      have hnot8 : ¬Within (dstAddr + 8) 8 (addr (srcAddr + j)) := fun h => hnotW ⟨by unfold Within at h; omega, by unfold Within at h; omega⟩
      dsimp only [mem1]
      rw [read8_write64_outside _ (dstAddr + 8) hDstFit8 v1 _ hnot8,
        read8_write64_outside _ dstAddr hDstFit0 v0 _ hnot0]
    have hmem1_read64_16 : mem1.read64 (addr (srcAddr + 16)) = v2 := by
      have ha : ∀ k < 8, addr (srcAddr + 16) + BitVec.ofNat 64 k = addr (srcAddr + 16 + k) :=
        fun k hk => addr_add_nat (srcAddr + 16) k (by unfold Fits at hSrcFit; omega)
      simp only [Arm64.Memory.read64, v2, BitVec.add_zero,
        show addr (srcAddr + 16) + 1#64 = addr (srcAddr + 17) from ha 1 (by omega), hmem1_src 17 (by omega),
        show addr (srcAddr + 16) + 2#64 = addr (srcAddr + 18) from ha 2 (by omega), hmem1_src 18 (by omega),
        show addr (srcAddr + 16) + 3#64 = addr (srcAddr + 19) from ha 3 (by omega), hmem1_src 19 (by omega),
        show addr (srcAddr + 16) + 4#64 = addr (srcAddr + 20) from ha 4 (by omega), hmem1_src 20 (by omega),
        show addr (srcAddr + 16) + 5#64 = addr (srcAddr + 21) from ha 5 (by omega), hmem1_src 21 (by omega),
        show addr (srcAddr + 16) + 6#64 = addr (srcAddr + 22) from ha 6 (by omega), hmem1_src 22 (by omega),
        show addr (srcAddr + 16) + 7#64 = addr (srcAddr + 23) from ha 7 (by omega), hmem1_src 23 (by omega),
        hmem1_src 16 (by omega)]
    have hmem1_read64_24 : mem1.read64 (addr (srcAddr + 24)) = v3 := by
      have ha : ∀ k < 8, addr (srcAddr + 24) + BitVec.ofNat 64 k = addr (srcAddr + 24 + k) :=
        fun k hk => addr_add_nat (srcAddr + 24) k (by unfold Fits at hSrcFit; omega)
      simp only [Arm64.Memory.read64, v3, BitVec.add_zero,
        show addr (srcAddr + 24) + 1#64 = addr (srcAddr + 25) from ha 1 (by omega), hmem1_src 25 (by omega),
        show addr (srcAddr + 24) + 2#64 = addr (srcAddr + 26) from ha 2 (by omega), hmem1_src 26 (by omega),
        show addr (srcAddr + 24) + 3#64 = addr (srcAddr + 27) from ha 3 (by omega), hmem1_src 27 (by omega),
        show addr (srcAddr + 24) + 4#64 = addr (srcAddr + 28) from ha 4 (by omega), hmem1_src 28 (by omega),
        show addr (srcAddr + 24) + 5#64 = addr (srcAddr + 29) from ha 5 (by omega), hmem1_src 29 (by omega),
        show addr (srcAddr + 24) + 6#64 = addr (srcAddr + 30) from ha 6 (by omega), hmem1_src 30 (by omega),
        show addr (srcAddr + 24) + 7#64 = addr (srcAddr + 31) from ha 7 (by omega), hmem1_src 31 (by omega),
        hmem1_src 24 (by omega)]
    have hCanR_s6_16 : mem1.canRead (addr (srcAddr + 16)) 8 = true := by
      dsimp only [mem1]; exact canRead_write64_of_true _ _ _ _ _ (canRead_write64_of_true _ _ _ _ _ hCanR_src16)
    have hCanR_s6_24 : mem1.canRead (addr (srcAddr + 24)) 8 = true := by
      dsimp only [mem1]; exact canRead_write64_of_true _ _ _ _ _ (canRead_write64_of_true _ _ _ _ _ hCanR_src24)
    have s7_eq : s7 = { s6 with
        regs := (s6.regs.write 16#5 v2).write 17#5 v3
        pc := e.base + BitVec.ofNat 64 (4 * (baseIdx + 7)) } := by
      have hsm6 : s6.mem = mem1 := by rw [s6_eq]
      have hspc6 : s6.pc = e.base + BitVec.ofNat 64 (4 * (baseIdx + 6)) := by rw [s6_eq]
      have hpc' : e.base + BitVec.ofNat 64 (4 * (baseIdx + 6)) + 4#64 = e.base + BitVec.ofNat 64 (4 * (baseIdx + 7)) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact congrArg (fun x => e.base + BitVec.ofNat 64 x) (by omega)
      rw [hs7, step_ldp e.prog 16#5 17#5 srcReg 0x10#64 (addr (srcAddr + 16)) (addr (srcAddr + 24)) s6
        (by decide) (by decide) (by rw [hSrc_6, hAddSrc16]) hAddSrc24
        (by rw [hsm6]; exact hCanR_s6_16) (by rw [hsm6]; exact hCanR_s6_24),
        hsm6, hmem1_read64_16, hmem1_read64_24, hspc6, hpc']
    have hRun7 : s7.status = .Running := by rw [s7_eq]; exact hRun6
    have hX3_7 : s7.readReg64 (.gpr 3#5) = addr dstAddr := by
      rw [s7_eq, Arm64.State.readReg64]
      simp only [beq_iff_eq, show (3#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
      rw [regFile_read_write_ne _ _ (by decide : (3#5 : BitVec 5) ≠ 17#5),
        regFile_read_write_ne _ _ (by decide : (3#5 : BitVec 5) ≠ 16#5)]
      exact hX3_6
    have hSrc_7 : s7.readReg64 (.gpr srcReg) = addr srcAddr := by
      rw [s7_eq, Arm64.State.readReg64]
      simp only [beq_iff_eq, hSrcNe.2.2.2, ite_false]
      rw [regFile_read_write_ne _ _ hSrcNe.2.2.1, regFile_read_write_ne _ _ hSrcNe.2.1]
      simpa only [Arm64.State.readReg64, beq_iff_eq, hSrcNe.2.2.2, ite_false] using hSrc_6
    have hX16_7 : s7.readReg64 (.gpr 16#5) = v2 := by
      rw [s7_eq, Arm64.State.readReg64]
      simp only [beq_iff_eq, show (16#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
      rw [regFile_read_write_ne _ _ (by decide : (16#5 : BitVec 5) ≠ 17#5)]
      exact regFile_read_write_same _ 16#5 _
    have hX17_7 : s7.readReg64 (.gpr 17#5) = v3 := by
      rw [s7_eq, Arm64.State.readReg64]
      simp only [beq_iff_eq, show (17#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
      exact regFile_read_write_same _ 17#5 _

    -- Step 7: stp x16, x17, [x3, #16]
    have f7 : e.prog.fetchMem s7.mem s7.pc = some rStp1 := by
      rw [show s7.mem = mem1 by rw [s7_eq, s6_eq],
        show s7.pc = e.base + BitVec.ofNat 64 (4 * (baseIdx + 7)) by rw [s7_eq]]
      exact fetchAt 7 (by omega) mem1 hLoaded6
    obtain ⟨s8, hs8⟩ : ∃ s8, s8 = e.prog.evalInst rStp1 s7 := ⟨_, rfl⟩
    have hAddDst16 : addr dstAddr + 0x10#64 = addr (dstAddr + 16) := addr_add_nat dstAddr 16 (by unfold Fits at hDstFit; omega)
    have hAddDst24 : addr (dstAddr + 16) + 8#64 = addr (dstAddr + 24) := addr_add_nat (dstAddr + 16) 8 (by unfold Fits at hDstFit; omega)
    have hCanW_s7_16 : mem1.canWrite (addr (dstAddr + 16)) 8 = true := by
      dsimp only [mem1]; rw [canWrite_write64, canWrite_write64]; exact hCanW_dst 16 (by omega)
    have hCanW_s7_24 : mem1.canWrite (addr (dstAddr + 24)) 8 = true := by
      dsimp only [mem1]; rw [canWrite_write64, canWrite_write64]; exact hCanW_dst 24 (by omega)
    let mem2 := (mem1.write64 (addr (dstAddr + 16)) v2).write64 (addr (dstAddr + 24)) v3
    have s8_eq : s8 = { s7 with
        mem := mem2
        pc := e.base + BitVec.ofNat 64 (4 * (baseIdx + 8)) } := by
      have hsm7 : s7.mem = mem1 := by rw [s7_eq, s6_eq]
      have hspc7 : s7.pc = e.base + BitVec.ofNat 64 (4 * (baseIdx + 7)) := by rw [s7_eq]
      have hpc' : e.base + BitVec.ofNat 64 (4 * (baseIdx + 7)) + 4#64 = e.base + BitVec.ofNat 64 (4 * (baseIdx + 8)) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact congrArg (fun x => e.base + BitVec.ofNat 64 x) (by omega)
      rw [hs8, step_stp e.prog 16#5 17#5 3#5 0x10#64 (addr (dstAddr + 16)) (addr (dstAddr + 24)) s7
        (by rw [hX3_7, hAddDst16]) hAddDst24
        (by rw [hsm7]; exact hCanW_s7_16) (by rw [hsm7]; exact hCanW_s7_24),
        hsm7, hX16_7, hX17_7, hspc7, hpc']
    have hRun8 : s8.status = .Running := by rw [s8_eq]; exact hRun7
    have hLoaded8 : e.prog.CodeLoaded mem2 := by
      unfold Arm64.Program.CodeLoaded at hLoaded6 ⊢
      obtain ⟨hal, hfit, hbytes⟩ := hLoaded6
      refine ⟨hal, hfit, fun i hi => ?_⟩
      have hbase_eq : e.prog.base = e.base := by rw [hProg]; rfl
      have hlen : e.prog.code.length = 92 := by
        rw [hProg, ofWords_code_length]; rw [show words0.toList.length = 23 by decide]
      have hfit' : e.base.toNat + 92 ≤ 2 ^ 64 := by rw [← hbase_eq, ← hlen]; exact hfit
      have hi92 : i < 92 := by rw [hlen] at hi; exact hi
      have hNotW : ¬Within dstAddr 40 (e.prog.base + BitVec.ofNat 64 i) := by
        intro hw
        apply hDstNotImg _ hw
        change Within e.base.toNat e.textBytes _
        rw [hbase_eq]
        have hlt : e.base.toNat + i < 2 ^ 64 := by omega
        have hi64 : i < 2 ^ 64 := by omega
        have hnat : (e.base + BitVec.ofNat 64 i).toNat = e.base.toNat + i := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64, Nat.mod_eq_of_lt hlt]
        refine ⟨by rw [hnat]; omega, by rw [hnat, hText]; omega⟩
      have hnot16 : ¬Within (dstAddr + 16) 8 (e.prog.base + BitVec.ofNat 64 i) :=
        fun h => hNotW ⟨by unfold Within at h; omega, by unfold Within at h; omega⟩
      have hnot24 : ¬Within (dstAddr + 24) 8 (e.prog.base + BitVec.ofNat 64 i) :=
        fun h => hNotW ⟨by unfold Within at h; omega, by unfold Within at h; omega⟩
      obtain ⟨hb, hp, hlf⟩ := hbytes i hi
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [mem2]
        rw [read8_write64_outside _ (dstAddr + 24) hDstFit24 v3 _ hnot24,
          read8_write64_outside _ (dstAddr + 16) hDstFit16 v2 _ hnot16]
        exact hb
      · dsimp only [mem2]; rw [perm_write64, perm_write64]; exact hp
      · dsimp only [mem2]; exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ hlf)

    -- Step 8: ldr x16, [srcReg, #32]
    have f8 : e.prog.fetchMem s8.mem s8.pc = some (rLdrTail srcReg) := by
      rw [show s8.mem = mem2 by rw [s8_eq],
        show s8.pc = e.base + BitVec.ofNat 64 (4 * (baseIdx + 8)) by rw [s8_eq]]
      exact fetchAt 8 (by omega) mem2 hLoaded8
    obtain ⟨s9, hs9⟩ : ∃ s9, s9 = e.prog.evalInst (rLdrTail srcReg) s8 := ⟨_, rfl⟩
    have hSrc_8 : s8.readReg64 (.gpr srcReg) = addr srcAddr := by rw [s8_eq]; exact hSrc_7
    have hX3_8 : s8.readReg64 (.gpr 3#5) = addr dstAddr := by rw [s8_eq]; exact hX3_7
    have hAddSrc32 : addr srcAddr + 0x20#64 = addr (srcAddr + 32) := addr_add_nat srcAddr 32 (by unfold Fits at hSrcFit; omega)
    have hmem2_src : ∀ j, j < 40 → mem2.read8 (addr (srcAddr + j)) = s.mem.read8 (addr (srcAddr + j)) := by
      intro j hj
      have hnotW : ¬Within dstAddr 40 (addr (srcAddr + j)) := by
        have hlt : srcAddr + j < 2 ^ 64 := by unfold Fits at hSrcFit; omega
        unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
        unfold Apart at hApart; omega
      have hnot16 : ¬Within (dstAddr + 16) 8 (addr (srcAddr + j)) := fun h => hnotW ⟨by unfold Within at h; omega, by unfold Within at h; omega⟩
      have hnot24 : ¬Within (dstAddr + 24) 8 (addr (srcAddr + j)) := fun h => hnotW ⟨by unfold Within at h; omega, by unfold Within at h; omega⟩
      dsimp only [mem2]
      rw [read8_write64_outside _ (dstAddr + 24) hDstFit24 v3 _ hnot24,
        read8_write64_outside _ (dstAddr + 16) hDstFit16 v2 _ hnot16, hmem1_src j hj]
    have hmem2_read64_32 : mem2.read64 (addr (srcAddr + 32)) = v4 := by
      have ha : ∀ k < 8, addr (srcAddr + 32) + BitVec.ofNat 64 k = addr (srcAddr + 32 + k) :=
        fun k hk => addr_add_nat (srcAddr + 32) k (by unfold Fits at hSrcFit; omega)
      simp only [Arm64.Memory.read64, v4, BitVec.add_zero,
        show addr (srcAddr + 32) + 1#64 = addr (srcAddr + 33) from ha 1 (by omega), hmem2_src 33 (by omega),
        show addr (srcAddr + 32) + 2#64 = addr (srcAddr + 34) from ha 2 (by omega), hmem2_src 34 (by omega),
        show addr (srcAddr + 32) + 3#64 = addr (srcAddr + 35) from ha 3 (by omega), hmem2_src 35 (by omega),
        show addr (srcAddr + 32) + 4#64 = addr (srcAddr + 36) from ha 4 (by omega), hmem2_src 36 (by omega),
        show addr (srcAddr + 32) + 5#64 = addr (srcAddr + 37) from ha 5 (by omega), hmem2_src 37 (by omega),
        show addr (srcAddr + 32) + 6#64 = addr (srcAddr + 38) from ha 6 (by omega), hmem2_src 38 (by omega),
        show addr (srcAddr + 32) + 7#64 = addr (srcAddr + 39) from ha 7 (by omega), hmem2_src 39 (by omega),
        hmem2_src 32 (by omega)]
    have hCanR_s8_32 : mem2.canRead (addr (srcAddr + 32)) 8 = true := by
      dsimp only [mem2, mem1]
      exact canRead_write64_of_true _ _ _ _ _ (canRead_write64_of_true _ _ _ _ _
        (canRead_write64_of_true _ _ _ _ _ (canRead_write64_of_true _ _ _ _ _ hCanR_src32)))
    have hst8 := step_ldr e.prog 16#5 srcReg 0x20#64 (addr (srcAddr + 32)) s8 (by decide)
      (by rw [hSrc_8, hAddSrc32]) (by rw [s8_eq]; exact hCanR_s8_32)
    change let s' := e.prog.evalInst (rLdrTail srcReg) s8; _ at hst8
    rw [← hs9] at hst8
    rcases hst8 with ⟨hPc9, hMem9, hStat9, hSp9, hX16_9, hReg9⟩
    have hPc9' : s9.pc = e.base + BitVec.ofNat 64 (4 * (baseIdx + 9)) := by
      rw [hPc9, s8_eq]; simp only; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; try exact congrArg (fun x => e.base + BitVec.ofNat 64 x) (by omega)
    have hRun9 : s9.status = .Running := by rw [hStat9]; exact hRun8
    have hX16_9' : s9.readReg64 (.gpr 16#5) = v4 := by rw [hX16_9, s8_eq]; exact hmem2_read64_32
    have hX3_9 : s9.readReg64 (.gpr 3#5) = addr dstAddr := by rw [hReg9 3#5 (by decide), hX3_8]

    -- Step 9: str x16, [x3, #32]
    have f9 : e.prog.fetchMem s9.mem s9.pc = some rStrTail := by
      rw [hMem9, show s8.mem = mem2 by rw [s8_eq], hPc9']
      exact fetchAt 9 (by omega) mem2 hLoaded8
    obtain ⟨s10, hs10⟩ : ∃ s10, s10 = e.prog.evalInst rStrTail s9 := ⟨_, rfl⟩
    have hAddDst32 : addr dstAddr + 0x20#64 = addr (dstAddr + 32) := addr_add_nat dstAddr 32 (by unfold Fits at hDstFit; omega)
    have hCanW_s9_32 : s9.mem.canWrite (addr (dstAddr + 32)) 8 = true := by
      rw [hMem9, show s8.mem = mem2 by rw [s8_eq]]
      dsimp only [mem2, mem1]; rw [canWrite_write64, canWrite_write64, canWrite_write64, canWrite_write64]
      exact hCanW_dst 32 (by omega)
    have hst9 := step_str e.prog 16#5 3#5 0x20#64 (addr (dstAddr + 32)) s9
      (by decide) (by rw [hX3_9, hAddDst32]) hCanW_s9_32
    change let s' := e.prog.evalInst rStrTail s9; _ at hst9
    rw [← hs10] at hst9
    rcases hst9 with ⟨hPc10, hMem10, hStat10, hSp10, hReg10⟩
    have hPc10' : s10.pc = e.base + BitVec.ofNat 64 (4 * (baseIdx + 10)) := by
      rw [hPc10, hPc9', BitVec.add_assoc, ← BitVec.ofNat_add]; try exact congrArg (fun x => e.base + BitVec.ofNat 64 x) (by omega)
    have hRun10 : s10.status = .Running := by rw [hStat10]; exact hRun9
    have hSp10' : s10.sp = s.sp := by rw [hSp10, hSp9, s8_eq, s7_eq, s6_eq, s5_eq, hs4_sp]
    let mem3 := mem2.write64 (addr (dstAddr + 32)) v4
    have hMem10' : s10.mem = mem3 := by rw [hMem10, hX16_9', hMem9, show s8.mem = mem2 by rw [s8_eq]]
    have hLoaded10 : e.prog.CodeLoaded s10.mem := by
      rw [hMem10']
      unfold Arm64.Program.CodeLoaded at hLoaded8 ⊢
      obtain ⟨hal, hfit, hbytes⟩ := hLoaded8
      refine ⟨hal, hfit, fun i hi => ?_⟩
      have hbase_eq : e.prog.base = e.base := by rw [hProg]; rfl
      have hlen : e.prog.code.length = 92 := by
        rw [hProg, ofWords_code_length]; rw [show words0.toList.length = 23 by decide]
      have hfit' : e.base.toNat + 92 ≤ 2 ^ 64 := by rw [← hbase_eq, ← hlen]; exact hfit
      have hi92 : i < 92 := by rw [hlen] at hi; exact hi
      have hNotW : ¬Within dstAddr 40 (e.prog.base + BitVec.ofNat 64 i) := by
        intro hw
        apply hDstNotImg _ hw
        change Within e.base.toNat e.textBytes _
        rw [hbase_eq]
        have hlt : e.base.toNat + i < 2 ^ 64 := by omega
        have hi64 : i < 2 ^ 64 := by omega
        have hnat : (e.base + BitVec.ofNat 64 i).toNat = e.base.toNat + i := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64, Nat.mod_eq_of_lt hlt]
        refine ⟨by rw [hnat]; omega, by rw [hnat, hText]; omega⟩
      have hnot32 : ¬Within (dstAddr + 32) 8 (e.prog.base + BitVec.ofNat 64 i) :=
        fun h => hNotW ⟨by unfold Within at h; omega, by unfold Within at h; omega⟩
      obtain ⟨hb, hp, hlf⟩ := hbytes i hi
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [mem3]; rw [read8_write64_outside _ (dstAddr + 32) hDstFit32 v4 _ hnot32]; exact hb
      · dsimp only [mem3]; rw [perm_write64]; exact hp
      · dsimp only [mem3]; exact isLazyFree_write64_false _ _ _ _ hlf

    -- Build DSeg for 10 steps
    have hseg : DSeg e.prog e.mkEvent s s10
        [e.mkEvent (rLdrSrcEpoch srcReg) s, e.mkEvent rLdrDstEpoch s1, e.mkEvent rCmpEpoch s2,
         e.mkEvent rBls s3, e.mkEvent (rLdp0 srcReg) s4, e.mkEvent rStp0 s5,
         e.mkEvent (rLdp1 srcReg) s6, e.mkEvent rStp1 s7, e.mkEvent (rLdrTail srcReg) s8,
         e.mkEvent rStrTail s9] :=
      .step hRun f0 (by simp [isReturn]) (by simp [isCall]) (hs1 ▸ hRun1) (hs1 ▸
      .step hRun1 f1 (by decide) (by decide) (hs2 ▸ hRun2) (hs2 ▸
      .step hRun2 f2 (by decide) (by decide) (hs3 ▸ hRun3) (hs3 ▸
      .step hRun3 f3 (by decide) (by decide) (hs4 ▸ hRun4) (hs4 ▸
      .step hRun4 f4 (by simp [isReturn]) (by simp [isCall]) (hs5 ▸ hRun5) (hs5 ▸
      .step hRun5 f5 (by decide) (by decide) (hs6 ▸ hRun6) (hs6 ▸
      .step hRun6 f6 (by simp [isReturn]) (by simp [isCall]) (hs7 ▸ hRun7) (hs7 ▸
      .step hRun7 f7 (by decide) (by decide) (hs8 ▸ hRun8) (hs8 ▸
      .step hRun8 f8 (by simp [isReturn]) (by simp [isCall]) (hs9 ▸ hRun9) (hs9 ▸
      .step hRun9 f9 (by decide) (by decide) (hs10 ▸ hRun10) (hs10 ▸ .nil _))))))))))

    refine ⟨_, s10, hseg, hRun10, hPc10', hSp10', hLoaded10, ?_, ?_, ?_, ?_, ?_⟩
    · intro k hk16 hk17
      rw [hReg10 k, hReg9 k hk16, s8_eq, s7_eq, Arm64.State.readReg64]
      -- Simplify intermediate writes to 16#5 and 17#5
      by_cases hne31 : k = 31#5
      · subst hne31; simp [Arm64.State.readReg64]
      · simp only [beq_iff_eq, hne31, ite_false]
        rw [regFile_read_write_ne _ _ hk17, regFile_read_write_ne _ _ hk16,
          s6_eq, s5_eq]
        rw [regFile_read_write_ne _ _ hk17, regFile_read_write_ne _ _ hk16]
        have h4 := hReg04 k hk16 hk17
        simp only [Arm64.State.readReg64, beq_iff_eq, hne31, ite_false] at h4 ⊢
        exact h4
    · intro p hnw
      have hnot0 : ¬Within dstAddr 8 p := fun h => hnw ⟨by unfold Within at h; omega, by unfold Within at h; omega⟩
      have hnot8 : ¬Within (dstAddr + 8) 8 p := fun h => hnw ⟨by unfold Within at h; omega, by unfold Within at h; omega⟩
      have hnot16 : ¬Within (dstAddr + 16) 8 p := fun h => hnw ⟨by unfold Within at h; omega, by unfold Within at h; omega⟩
      have hnot24 : ¬Within (dstAddr + 24) 8 p := fun h => hnw ⟨by unfold Within at h; omega, by unfold Within at h; omega⟩
      have hnot32 : ¬Within (dstAddr + 32) 8 p := fun h => hnw ⟨by unfold Within at h; omega, by unfold Within at h; omega⟩
      rw [hMem10']
      dsimp only [mem3, mem2, mem1]
      rw [read8_write64_outside _ (dstAddr + 32) hDstFit32 v4 p hnot32,
        read8_write64_outside _ (dstAddr + 24) hDstFit24 v3 p hnot24,
        read8_write64_outside _ (dstAddr + 16) hDstFit16 v2 p hnot16,
        read8_write64_outside _ (dstAddr + 8) hDstFit8 v1 p hnot8,
        read8_write64_outside _ dstAddr hDstFit0 v0 p hnot0]
    · intro p hnw
      have hnot0 : ¬Within dstAddr 8 p := fun h => hnw ⟨by unfold Within at h; omega, by unfold Within at h; omega⟩
      have hnot8 : ¬Within (dstAddr + 8) 8 p := fun h => hnw ⟨by unfold Within at h; omega, by unfold Within at h; omega⟩
      have hnot16 : ¬Within (dstAddr + 16) 8 p := fun h => hnw ⟨by unfold Within at h; omega, by unfold Within at h; omega⟩
      have hnot24 : ¬Within (dstAddr + 24) 8 p := fun h => hnw ⟨by unfold Within at h; omega, by unfold Within at h; omega⟩
      have hnot32 : ¬Within (dstAddr + 32) 8 p := fun h => hnw ⟨by unfold Within at h; omega, by unfold Within at h; omega⟩
      rw [hMem10']
      dsimp only [mem3, mem2, mem1]
      rw [perm_write64, perm_write64, perm_write64, perm_write64, perm_write64,
        isLazyFree_write64_outside _ (dstAddr + 32) hDstFit32 v4 p hnot32,
        isLazyFree_write64_outside _ (dstAddr + 24) hDstFit24 v3 p hnot24,
        isLazyFree_write64_outside _ (dstAddr + 16) hDstFit16 v2 p hnot16,
        isLazyFree_write64_outside _ (dstAddr + 8) hDstFit8 v1 p hnot8,
        isLazyFree_write64_outside _ dstAddr hDstFit0 v0 p hnot0]
      exact ⟨rfl, rfl⟩
    · intro ev hev
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [hMkEv, mkEv, hSp, hSp1, hSp2, hSp3, hs4_sp, s5_eq, s6_eq, s7_eq, s8_eq, hSp9]
    · simp only [hlt, ↓reduceIte]
      refine ⟨?_, ?_, ?_, ?_, rfl⟩
      · intro i hi
        rw [hMem10']
        rcases (by omega : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) ∨ 32 ≤ i) with
          h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h
        · have hnw8  : ¬Within (dstAddr + 8) 8 (addr (dstAddr + i)) := by unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hDstFit; omega)]; omega
          have hnw16 : ¬Within (dstAddr + 16) 8 (addr (dstAddr + i)) := by unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hDstFit; omega)]; omega
          have hnw24 : ¬Within (dstAddr + 24) 8 (addr (dstAddr + i)) := by unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hDstFit; omega)]; omega
          have hnw32 : ¬Within (dstAddr + 32) 8 (addr (dstAddr + i)) := by unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hDstFit; omega)]; omega
          dsimp only [mem3, mem2, mem1]
          rw [read8_write64_outside _ (dstAddr + 32) hDstFit32 v4 _ hnw32,
            read8_write64_outside _ (dstAddr + 24) hDstFit24 v3 _ hnw24,
            read8_write64_outside _ (dstAddr + 16) hDstFit16 v2 _ hnw16,
            read8_write64_outside _ (dstAddr + 8) hDstFit8 v1 _ hnw8,
            read8_write64_byte _ dstAddr hDstFit0 v0 i h]
          exact read64_extractLsb_byte s.mem srcAddr hSrcFit0 i h
        · have hnw16 : ¬Within (dstAddr + 16) 8 (addr (dstAddr + i)) := by unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hDstFit; omega)]; omega
          have hnw24 : ¬Within (dstAddr + 24) 8 (addr (dstAddr + i)) := by unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hDstFit; omega)]; omega
          have hnw32 : ¬Within (dstAddr + 32) 8 (addr (dstAddr + i)) := by unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hDstFit; omega)]; omega
          have heq : dstAddr + i = (dstAddr + 8) + (i - 8) := by omega
          have heqs : srcAddr + i = (srcAddr + 8) + (i - 8) := by omega
          dsimp only [mem3, mem2, mem1]
          rw [read8_write64_outside _ (dstAddr + 32) hDstFit32 v4 _ hnw32,
            read8_write64_outside _ (dstAddr + 24) hDstFit24 v3 _ hnw24,
            read8_write64_outside _ (dstAddr + 16) hDstFit16 v2 _ hnw16,
            heq, read8_write64_byte _ (dstAddr + 8) hDstFit8 v1 (i - 8) (by omega), heqs]
          exact read64_extractLsb_byte s.mem (srcAddr + 8) hSrcFit8 (i - 8) (by omega)
        · have hnw24 : ¬Within (dstAddr + 24) 8 (addr (dstAddr + i)) := by unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hDstFit; omega)]; omega
          have hnw32 : ¬Within (dstAddr + 32) 8 (addr (dstAddr + i)) := by unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hDstFit; omega)]; omega
          have heq : dstAddr + i = (dstAddr + 16) + (i - 16) := by omega
          have heqs : srcAddr + i = (srcAddr + 16) + (i - 16) := by omega
          dsimp only [mem3, mem2]
          rw [read8_write64_outside _ (dstAddr + 32) hDstFit32 v4 _ hnw32,
            read8_write64_outside _ (dstAddr + 24) hDstFit24 v3 _ hnw24,
            heq, read8_write64_byte _ (dstAddr + 16) hDstFit16 v2 (i - 16) (by omega), heqs]
          exact read64_extractLsb_byte s.mem (srcAddr + 16) hSrcFit16 (i - 16) (by omega)
        · have hnw32 : ¬Within (dstAddr + 32) 8 (addr (dstAddr + i)) := by unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hDstFit; omega)]; omega
          have heq : dstAddr + i = (dstAddr + 24) + (i - 24) := by omega
          have heqs : srcAddr + i = (srcAddr + 24) + (i - 24) := by omega
          dsimp only [mem3, mem2]
          rw [read8_write64_outside _ (dstAddr + 32) hDstFit32 v4 _ hnw32,
            heq, read8_write64_byte _ (dstAddr + 24) hDstFit24 v3 (i - 24) (by omega), heqs]
          exact read64_extractLsb_byte s.mem (srcAddr + 24) hSrcFit24 (i - 24) (by omega)
        · have heq : dstAddr + i = (dstAddr + 32) + (i - 32) := by omega
          have heqs : srcAddr + i = (srcAddr + 32) + (i - 32) := by omega
          dsimp only [mem3]
          rw [heq, read8_write64_byte _ (dstAddr + 32) hDstFit32 v4 (i - 32) (by omega), heqs]
          exact read64_extractLsb_byte s.mem (srcAddr + 32) hSrcFit32 (i - 32) (by omega)
      · have ha0 : (e.mkEvent (rLdrSrcEpoch srcReg) s).accesses = [⟨false, addr srcAddr, 8⟩] := by
          simp [hMkEv, mkEv, dataAccesses, evalAddrMode, hSrc, MemWidth.bytes]
        have ha1 : (e.mkEvent rLdrDstEpoch s1).accesses = [⟨false, addr dstAddr, 8⟩] := by
          simp [hMkEv, mkEv, dataAccesses, evalAddrMode, hX3_1, MemWidth.bytes]
        have ha2 : (e.mkEvent rCmpEpoch s2).accesses = [] := by simp [hMkEv, mkEv, dataAccesses]
        have ha3 : (e.mkEvent rBls s3).accesses = [] := by simp [hMkEv, mkEv, dataAccesses]
        have ha4 : (e.mkEvent (rLdp0 srcReg) s4).accesses = [⟨false, addr srcAddr, 8⟩, ⟨false, addr (srcAddr + 8), 8⟩] := by
          simp [hMkEv, mkEv, dataAccesses, evalAddrMode, hSrc_4, hAddSrc8, MemWidth.bytes]
        have ha5 : (e.mkEvent rStp0 s5).accesses = [⟨true, addr dstAddr, 8⟩, ⟨true, addr (dstAddr + 8), 8⟩] := by
          simp [hMkEv, mkEv, dataAccesses, evalAddrMode, hX3_5, hAddDst8, MemWidth.bytes]
        have ha6 : (e.mkEvent (rLdp1 srcReg) s6).accesses = [⟨false, addr (srcAddr + 16), 8⟩, ⟨false, addr (srcAddr + 24), 8⟩] := by
          simp [hMkEv, mkEv, dataAccesses, evalAddrMode, hSrc_6, hAddSrc16, hAddSrc24, MemWidth.bytes]
        have ha7 : (e.mkEvent rStp1 s7).accesses = [⟨true, addr (dstAddr + 16), 8⟩, ⟨true, addr (dstAddr + 24), 8⟩] := by
          simp [hMkEv, mkEv, dataAccesses, evalAddrMode, hX3_7, hAddDst16, hAddDst24, MemWidth.bytes]
        have ha8 : (e.mkEvent (rLdrTail srcReg) s8).accesses = [⟨false, addr (srcAddr + 32), 8⟩] := by
          simp [hMkEv, mkEv, dataAccesses, evalAddrMode, hSrc_8, hAddSrc32, MemWidth.bytes]
        have ha9 : (e.mkEvent rStrTail s9).accesses = [⟨true, addr (dstAddr + 32), 8⟩] := by
          simp [hMkEv, mkEv, dataAccesses, evalAddrMode, hX3_9, hAddDst32, MemWidth.bytes]
        rw [(dataBytes_of_read8 e _ _ _ ha0).1, (dataBytes_of_read8 e _ _ _ ha1).1,
          dataBytes_of_empty e false _ _ ha2, dataBytes_of_empty e false _ _ ha3,
          (dataBytes_of_read8_pair e _ _ _ _ ha4).1, (dataBytes_of_write8_pair e _ _ _ _ ha5).1,
          (dataBytes_of_read8_pair e _ _ _ _ ha6).1, (dataBytes_of_write8_pair e _ _ _ _ ha7).1,
          (dataBytes_of_read8 e _ _ _ ha8).1, (dataBytes_of_write8 e _ _ _ ha9).1,
          dataBytes_nil, List.append_nil, ← List.filter_append, ← List.filter_append,
          ← List.filter_append, ← List.filter_append, ← List.filter_append, ← List.filter_append]
        simp only [List.append_assoc]
      · have ha0 : (e.mkEvent (rLdrSrcEpoch srcReg) s).accesses = [⟨false, addr srcAddr, 8⟩] := by
          simp [hMkEv, mkEv, dataAccesses, evalAddrMode, hSrc, MemWidth.bytes]
        have ha1 : (e.mkEvent rLdrDstEpoch s1).accesses = [⟨false, addr dstAddr, 8⟩] := by
          simp [hMkEv, mkEv, dataAccesses, evalAddrMode, hX3_1, MemWidth.bytes]
        have ha2 : (e.mkEvent rCmpEpoch s2).accesses = [] := by simp [hMkEv, mkEv, dataAccesses]
        have ha3 : (e.mkEvent rBls s3).accesses = [] := by simp [hMkEv, mkEv, dataAccesses]
        have ha4 : (e.mkEvent (rLdp0 srcReg) s4).accesses = [⟨false, addr srcAddr, 8⟩, ⟨false, addr (srcAddr + 8), 8⟩] := by
          simp [hMkEv, mkEv, dataAccesses, evalAddrMode, hSrc_4, hAddSrc8, MemWidth.bytes]
        have ha5 : (e.mkEvent rStp0 s5).accesses = [⟨true, addr dstAddr, 8⟩, ⟨true, addr (dstAddr + 8), 8⟩] := by
          simp [hMkEv, mkEv, dataAccesses, evalAddrMode, hX3_5, hAddDst8, MemWidth.bytes]
        have ha6 : (e.mkEvent (rLdp1 srcReg) s6).accesses = [⟨false, addr (srcAddr + 16), 8⟩, ⟨false, addr (srcAddr + 24), 8⟩] := by
          simp [hMkEv, mkEv, dataAccesses, evalAddrMode, hSrc_6, hAddSrc16, hAddSrc24, MemWidth.bytes]
        have ha7 : (e.mkEvent rStp1 s7).accesses = [⟨true, addr (dstAddr + 16), 8⟩, ⟨true, addr (dstAddr + 24), 8⟩] := by
          simp [hMkEv, mkEv, dataAccesses, evalAddrMode, hX3_7, hAddDst16, hAddDst24, MemWidth.bytes]
        have ha8 : (e.mkEvent (rLdrTail srcReg) s8).accesses = [⟨false, addr (srcAddr + 32), 8⟩] := by
          simp [hMkEv, mkEv, dataAccesses, evalAddrMode, hSrc_8, hAddSrc32, MemWidth.bytes]
        have ha9 : (e.mkEvent rStrTail s9).accesses = [⟨true, addr (dstAddr + 32), 8⟩] := by
          simp [hMkEv, mkEv, dataAccesses, evalAddrMode, hX3_9, hAddDst32, MemWidth.bytes]
        rw [(dataBytes_of_read8 e _ _ _ ha0).2, (dataBytes_of_read8 e _ _ _ ha1).2,
          dataBytes_of_empty e true _ _ ha2, dataBytes_of_empty e true _ _ ha3,
          (dataBytes_of_read8_pair e _ _ _ _ ha4).2, (dataBytes_of_write8_pair e _ _ _ _ ha5).2,
          (dataBytes_of_read8_pair e _ _ _ _ ha6).2, (dataBytes_of_write8_pair e _ _ _ _ ha7).2,
          (dataBytes_of_read8 e _ _ _ ha8).2, (dataBytes_of_write8 e _ _ _ ha9).2,
          dataBytes_nil, List.append_nil, ← List.filter_append, ← List.filter_append,
          ← List.filter_append, ← List.filter_append]
        simp only [List.append_assoc]
      · simp [calls, hMkEv, mkEv]

  · -- Branch TAKEN: ConditionHolds .LS s3.pstate = true
    have hHoldTrue : ConditionHolds .LS s3.pstate = true := by
      have hle : u64At (fun p => s.mem.read8 p) srcAddr ≤ u64At (fun p => s.mem.read8 p) dstAddr := by omega
      by_cases heq : u64At (fun p => s.mem.read8 p) srcAddr = u64At (fun p => s.mem.read8 p) dstAddr
      · have hz : s3.pstate.z = true := by
          rw [hZ3]
          have hbv : s2.readReg64 (.gpr 16#5) = s2.readReg64 (.gpr 17#5) := by
            apply BitVec.eq_of_toNat_eq; rw [hNewNat, hOldNat, heq]
          exact decide_eq_true hbv
        simp [ConditionHolds, hz]
      · have hc : s3.pstate.c = false := by
          rw [hC3, hNewNat, hOldNat]
          exact decide_eq_false (by omega)
        simp [ConditionHolds, hc]
    have hPc4' : s4.pc = e.base + BitVec.ofNat 64 (4 * (baseIdx + 10)) := by
      rw [hPc4]; simp only [hHoldTrue, ↓reduceIte]; rw [hPc3', BitVec.add_assoc, ← BitVec.ofNat_add]
      try exact congrArg (fun x => e.base + BitVec.ofNat 64 x) (by omega)
    have hseg : DSeg e.prog e.mkEvent s s4
        [e.mkEvent (rLdrSrcEpoch srcReg) s, e.mkEvent rLdrDstEpoch s1,
         e.mkEvent rCmpEpoch s2, e.mkEvent rBls s3] :=
      .step hRun f0 (by simp [isReturn]) (by simp [isCall]) (hs1 ▸ hRun1) (hs1 ▸
      .step hRun1 f1 (by decide) (by decide) (hs2 ▸ hRun2) (hs2 ▸
      .step hRun2 f2 (by decide) (by decide) (hs3 ▸ hRun3) (hs3 ▸
      .step hRun3 f3 (by decide) (by decide) (hs4 ▸ hRun4) (hs4 ▸ .nil _))))
    refine ⟨_, s4, hseg, hRun4, hPc4', hs4_sp, hLoaded4, hReg04,
      fun p _ => by rw [hs4_mem], fun p _ => by rw [hs4_mem]; exact ⟨rfl, rfl⟩, ?_, ?_⟩
    · intro ev hev
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl <;>
        simp [hMkEv, mkEv, hSp, hSp1, hSp2, hSp3]
    · simp only [hlt, ↓reduceIte]
      refine ⟨hs4_mem, ?_, ?_, ?_, rfl⟩
      · have ha0 : (e.mkEvent (rLdrSrcEpoch srcReg) s).accesses = [⟨false, addr srcAddr, 8⟩] := by
          simp [hMkEv, mkEv, dataAccesses, evalAddrMode, hSrc, MemWidth.bytes]
        have ha1 : (e.mkEvent rLdrDstEpoch s1).accesses = [⟨false, addr dstAddr, 8⟩] := by
          simp [hMkEv, mkEv, dataAccesses, evalAddrMode, hX3_1, MemWidth.bytes]
        have ha2 : (e.mkEvent rCmpEpoch s2).accesses = [] := by simp [hMkEv, mkEv, dataAccesses]
        have ha3 : (e.mkEvent rBls s3).accesses = [] := by simp [hMkEv, mkEv, dataAccesses]
        rw [(dataBytes_of_read8 e _ _ _ ha0).1, (dataBytes_of_read8 e _ _ _ ha1).1,
          dataBytes_of_empty e false _ _ ha2, dataBytes_of_empty e false _ _ ha3,
          dataBytes_nil, List.append_nil, ← List.filter_append]
      · have ha0 : (e.mkEvent (rLdrSrcEpoch srcReg) s).accesses = [⟨false, addr srcAddr, 8⟩] := by
          simp [hMkEv, mkEv, dataAccesses, evalAddrMode, hSrc, MemWidth.bytes]
        have ha1 : (e.mkEvent rLdrDstEpoch s1).accesses = [⟨false, addr dstAddr, 8⟩] := by
          simp [hMkEv, mkEv, dataAccesses, evalAddrMode, hX3_1, MemWidth.bytes]
        have ha2 : (e.mkEvent rCmpEpoch s2).accesses = [] := by simp [hMkEv, mkEv, dataAccesses]
        have ha3 : (e.mkEvent rBls s3).accesses = [] := by simp [hMkEv, mkEv, dataAccesses]
        rw [(dataBytes_of_read8 e _ _ _ ha0).2, (dataBytes_of_read8 e _ _ _ ha1).2,
          dataBytes_of_empty e true _ _ ha2, dataBytes_of_empty e true _ _ ha3,
          dataBytes_nil]
      · simp [calls, hMkEv, mkEv]

private def expectedReads (e : Env) (m : Lantern.Reference.Memory) (a : Args) :
    List Lantern.Reference.Address :=
  let justPtr := a.store + STORE_JUSTIFIED_CHECKPOINT_OFFSET
  let finPtr := a.store + STORE_FINALIZED_CHECKPOINT_OFFSET
  let r1 :=
    if u64At m justPtr < u64At m a.justified then
      (List.range 8).map (fun j => addr a.justified + BitVec.ofNat 64 j) ++
      (List.range 8).map (fun j => addr justPtr + BitVec.ofNat 64 j) ++
      (List.range 8).map (fun j => addr a.justified + BitVec.ofNat 64 j) ++
      (List.range 8).map (fun j => addr (a.justified + 8) + BitVec.ofNat 64 j) ++
      (List.range 8).map (fun j => addr (a.justified + 16) + BitVec.ofNat 64 j) ++
      (List.range 8).map (fun j => addr (a.justified + 24) + BitVec.ofNat 64 j) ++
      (List.range 8).map (fun j => addr (a.justified + 32) + BitVec.ofNat 64 j)
    else
      (List.range 8).map (fun j => addr a.justified + BitVec.ofNat 64 j) ++
      (List.range 8).map (fun j => addr justPtr + BitVec.ofNat 64 j)
  let r2 :=
    if u64At m finPtr < u64At m a.finalized then
      (List.range 8).map (fun j => addr a.finalized + BitVec.ofNat 64 j) ++
      (List.range 8).map (fun j => addr finPtr + BitVec.ofNat 64 j) ++
      (List.range 8).map (fun j => addr a.finalized + BitVec.ofNat 64 j) ++
      (List.range 8).map (fun j => addr (a.finalized + 8) + BitVec.ofNat 64 j) ++
      (List.range 8).map (fun j => addr (a.finalized + 16) + BitVec.ofNat 64 j) ++
      (List.range 8).map (fun j => addr (a.finalized + 24) + BitVec.ofNat 64 j) ++
      (List.range 8).map (fun j => addr (a.finalized + 32) + BitVec.ofNat 64 j)
    else
      (List.range 8).map (fun j => addr a.finalized + BitVec.ofNat 64 j) ++
      (List.range 8).map (fun j => addr finPtr + BitVec.ofNat 64 j)
  (r1 ++ r2).filter (pubFilter e)

private def expectedWrites (e : Env) (m : Lantern.Reference.Memory) (a : Args) :
    List Lantern.Reference.Address :=
  let justPtr := a.store + STORE_JUSTIFIED_CHECKPOINT_OFFSET
  let finPtr := a.store + STORE_FINALIZED_CHECKPOINT_OFFSET
  let w1 :=
    if u64At m justPtr < u64At m a.justified then
      (List.range 8).map (fun j => addr justPtr + BitVec.ofNat 64 j) ++
      (List.range 8).map (fun j => addr (justPtr + 8) + BitVec.ofNat 64 j) ++
      (List.range 8).map (fun j => addr (justPtr + 16) + BitVec.ofNat 64 j) ++
      (List.range 8).map (fun j => addr (justPtr + 24) + BitVec.ofNat 64 j) ++
      (List.range 8).map (fun j => addr (justPtr + 32) + BitVec.ofNat 64 j)
    else []
  let w2 :=
    if u64At m finPtr < u64At m a.finalized then
      (List.range 8).map (fun j => addr finPtr + BitVec.ofNat 64 j) ++
      (List.range 8).map (fun j => addr (finPtr + 8) + BitVec.ofNat 64 j) ++
      (List.range 8).map (fun j => addr (finPtr + 16) + BitVec.ofNat 64 j) ++
      (List.range 8).map (fun j => addr (finPtr + 24) + BitVec.ofNat 64 j) ++
      (List.range 8).map (fun j => addr (finPtr + 32) + BitVec.ofNat 64 j)
    else []
  (w1 ++ w2).filter (pubFilter e)

private def expectedSteps (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  let justPtr := a.store + STORE_JUSTIFIED_CHECKPOINT_OFFSET
  let finPtr := a.store + STORE_FINALIZED_CHECKPOINT_OFFSET
  3 + (if u64At m justPtr < u64At m a.justified then 10 else 4) +
    (if u64At m finPtr < u64At m a.finalized then 10 else 4)

private theorem readLE_congr_mem (m₁ m₂ : Lantern.Reference.Memory) (base : Nat) :
    ∀ w off, (∀ j < w, m₁ (addr (base + off + j)) = m₂ (addr (base + off + j))) →
      readLE m₁ (base + off) w = readLE m₂ (base + off) w
  | 0, _, _ => rfl
  | w + 1, off, hb => by
    have ih := readLE_congr_mem m₁ m₂ base w (off + 1) (fun j hj => by
      have h1 := hb (j + 1) (by omega)
      rwa [show base + off + (j + 1) = base + (off + 1) + j by omega] at h1)
    have h0 := hb 0 (by omega)
    simp only [Nat.add_zero] at h0
    have hbyte : byteAt m₁ (base + off) = byteAt m₂ (base + off) := UInt8.eq_of_toBitVec_eq h0
    simp only [readLE, Nat.add_assoc, hbyte, ih]

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (himg : HasImage e)
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a) (spec.readable m a) (spec.writable m a) e m) :
    ∃ evs f,
      DWalk e.prog e.mkEvent 0 e.state f evs ∧
      spec.Guarantees .arm64 stepBound (stack e) m a (project e f evs) ∧
      Returned e f ∧
      (project e f evs).reads = expectedReads e m a ∧
      (project e f evs).writes = expectedWrites e m a ∧
      (project e f evs).calls = [] ∧
      (project e f evs).effects = [] ∧
      (project e f evs).steps = expectedSteps m a := by
  rcases hent with ⟨hStoreAl, hStoreFit, hJustAl, hJustFit, hFinAl, hFinFit, hApartJust, hApartFin⟩
  have ⟨hProg, hText, hMkEv, hEntry⟩ := himg
  have hX0 : e.state.readReg64 (.gpr 0#5) = addr a.store := by
    simpa [argsList, argReg] using hadm.argRegs 0 (by simp [argsList])
  have hX1 : e.state.readReg64 (.gpr 1#5) = addr a.justified := by
    simpa [argsList, argReg] using hadm.argRegs 1 (by simp [argsList])
  have hX2 : e.state.readReg64 (.gpr 2#5) = addr a.finalized := by
    simpa [argsList, argReg] using hadm.argRegs 2 (by simp [argsList])
  have hPc0 : e.state.pc = e.base + BitVec.ofNat 64 0 := by rw [hadm.pc, hEntry]
  let justPtr := a.store + STORE_JUSTIFIED_CHECKPOINT_OFFSET
  let finPtr := a.store + STORE_FINALIZED_CHECKPOINT_OFFSET
  have hJustPtrFit : Fits justPtr 40 := by
    unfold Fits STORE_FIXED STORE_CONFIG_OFFSET CONFIG_SIZE at hStoreFit; dsimp only [justPtr]
    unfold Fits STORE_JUSTIFIED_CHECKPOINT_OFFSET; omega
  have hFinPtrFit : Fits finPtr 40 := by
    unfold Fits STORE_FIXED STORE_CONFIG_OFFSET CONFIG_SIZE at hStoreFit; dsimp only [finPtr]
    unfold Fits STORE_FINALIZED_CHECKPOINT_OFFSET; omega
  have hJustApartPair : Apart justPtr 40 a.justified 40 := by
    unfold Apart at hApartJust ⊢; dsimp only [justPtr]
    unfold STORE_JUSTIFIED_CHECKPOINT_OFFSET CHECKPOINT_BYTES at *; omega
  have hFinApartPair : Apart finPtr 40 a.finalized 40 := by
    unfold Apart at hApartFin ⊢; dsimp only [finPtr]
    unfold STORE_JUSTIFIED_CHECKPOINT_OFFSET STORE_FINALIZED_CHECKPOINT_OFFSET CHECKPOINT_BYTES at *; omega
  have hJustNotImg : ∀ p, Within justPtr 40 p → ¬image e p := fun p hp => hadm.dataApart p (Or.inl hp)
  have hFinNotImg : ∀ p, Within finPtr 40 p → ¬image e p := fun p hp => hadm.dataApart p (Or.inr hp)

  -- Step 0: add x3, x0, #24
  have f0 : e.prog.fetchMem e.state.mem e.state.pc = some iAddJust := by
    rw [hPc0, hProg, show BitVec.ofNat 64 0 = BitVec.ofNat 64 (4 * (⟨0, by rw [words0_size]; decide⟩ : Fin words0.size).val) from rfl,
      fetch_word_at e.base words0 e.state.mem (by simpa [hProg] using hadm.loaded) ⟨0, by rw [words0_size]; decide⟩]
    exact dec_0
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst iAddJust e.state := ⟨_, rfl⟩
  have hst0 := step_add_imm e.prog 3#5 0#5 0x18#12 e.state (by decide)
  change let s' := e.prog.evalInst iAddJust e.state; _ at hst0
  rw [← hs1] at hst0
  rcases hst0 with ⟨hPc1, hMem1, hStat1, hSp1, hX3_1, hReg1⟩
  have hPc1' : s1.pc = e.base + BitVec.ofNat 64 (4 * 1) := by
    rw [hPc1, hPc0, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hRun1 : s1.status = .Running := by rw [hStat1, hadm.running]
  have hLoaded1 : e.prog.CodeLoaded s1.mem := by rw [hMem1]; exact hadm.loaded
  have hX3_1' : s1.readReg64 (.gpr 3#5) = addr justPtr := by
    rw [hX3_1, hX0]; exact addr_add_nat a.store 24 (by unfold Fits STORE_FIXED STORE_CONFIG_OFFSET CONFIG_SIZE at hStoreFit; omega)
  have hX0_1 : s1.readReg64 (.gpr 0#5) = addr a.store := by rw [hReg1 0#5 (by decide), hX0]
  have hX1_1 : s1.readReg64 (.gpr 1#5) = addr a.justified := by rw [hReg1 1#5 (by decide), hX1]
  have hX2_1 : s1.readReg64 (.gpr 2#5) = addr a.finalized := by rw [hReg1 2#5 (by decide), hX2]

  -- Block 1: RAISE x3, x1 at baseIdx = 1
  obtain ⟨evs1, s2, hseg1, hRun2, hPc2, hSp2, hLoaded2, hReg2, hUnch1, hPerm1, hEvSp1, hPost1⟩ :=
    eval_raise e m a himg hadm s1 1#5 1 justPtr a.justified
      (by decide) (fun k hk => dec_block1 k hk) (by decide)
      hRun1 hLoaded1 hPc1' hSp1 hX3_1' hX1_1 hJustPtrFit hJustFit hJustApartPair
      (fun p hp => by rw [hMem1]; exact hadm.readPerm p (Or.inr (Or.inr (Or.inl hp))))
      (fun p hp => by rw [hMem1]; exact hadm.writePerm p (Or.inl hp))
      hJustNotImg

  have hX0_2 : s2.readReg64 (.gpr 0#5) = addr a.store := by rw [hReg2 0#5 (by decide) (by decide), hX0_1]
  have hX2_2 : s2.readReg64 (.gpr 2#5) = addr a.finalized := by rw [hReg2 2#5 (by decide) (by decide), hX2_1]

  -- Step 11: add x3, x0, #64
  have f11 : e.prog.fetchMem s2.mem s2.pc = some iAddFin := by
    rw [hPc2, hProg, fetch_word_at e.base words0 s2.mem (by simpa [hProg] using hLoaded2) ⟨11, by rw [words0_size]; decide⟩]
    exact dec_11
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = e.prog.evalInst iAddFin s2 := ⟨_, rfl⟩
  have hst11 := step_add_imm e.prog 3#5 0#5 0x40#12 s2 (by decide)
  change let s' := e.prog.evalInst iAddFin s2; _ at hst11
  rw [← hs3] at hst11
  rcases hst11 with ⟨hPc3, hMem3, hStat3, hSp3, hX3_3, hReg3⟩
  have hPc3' : s3.pc = e.base + BitVec.ofNat 64 (4 * 12) := by
    rw [hPc3, hPc2, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hRun3 : s3.status = .Running := by rw [hStat3, hRun2]
  have hLoaded3 : e.prog.CodeLoaded s3.mem := by rw [hMem3]; exact hLoaded2
  have hX3_3' : s3.readReg64 (.gpr 3#5) = addr finPtr := by
    rw [hX3_3, hX0_2]; exact addr_add_nat a.store 64 (by unfold Fits STORE_FIXED STORE_CONFIG_OFFSET CONFIG_SIZE at hStoreFit; omega)
  have hX2_3 : s3.readReg64 (.gpr 2#5) = addr a.finalized := by rw [hReg3 2#5 (by decide), hX2_2]

  -- Block 2: RAISE x3, x2 at baseIdx = 12
  have hPermS3_fin : ∀ p, Within a.finalized 40 p → s3.mem.canRead p 1 = true := by
    intro p hp
    have hnotJ : ¬Within justPtr 40 p := by
      unfold Within at hp ⊢; unfold Apart at hApartFin; dsimp only [justPtr]
      unfold STORE_JUSTIFIED_CHECKPOINT_OFFSET CHECKPOINT_BYTES at *; omega
    have hpm := hPerm1 p hnotJ
    have hr := hadm.readPerm p (Or.inr (Or.inr (Or.inr hp)))
    rw [hMem3]
    simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
      Bool.and_true, Bool.and_eq_true, Bool.not_eq_true'] at hr ⊢
    rw [hpm.1, hpm.2, hMem1]; exact hr
  have hPermS3_finPtr : ∀ p, Within finPtr 40 p → s3.mem.canRead p 1 = true ∧ s3.mem.canWrite p 1 = true := by
    intro p hp
    have hnotJ : ¬Within justPtr 40 p := by
      unfold Within at hp ⊢; dsimp only [justPtr, finPtr] at hp ⊢
      unfold STORE_JUSTIFIED_CHECKPOINT_OFFSET STORE_FINALIZED_CHECKPOINT_OFFSET CHECKPOINT_BYTES at *; omega
    have hpm := hPerm1 p hnotJ
    have hw := hadm.writePerm p (Or.inr hp)
    rw [hMem3]
    simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
      Bool.and_true, Bool.and_eq_true, Bool.not_eq_true'] at hw ⊢
    rw [hpm.1, hpm.2, hMem1]; exact hw
  obtain ⟨evs2, s4, hseg2, hRun4, hPc4, hSp4, hLoaded4, hReg4, hUnch2, hPerm2, hEvSp2, hPost2⟩ :=
    eval_raise e m a himg hadm s3 2#5 12 finPtr a.finalized
      (by decide) (fun k hk => dec_block2 k hk) (by decide)
      hRun3 hLoaded3 hPc3' (hSp3.trans (hSp2.trans hSp1)) hX3_3' hX2_3 hFinPtrFit hFinFit hFinApartPair
      hPermS3_fin hPermS3_finPtr hFinNotImg

  -- Step 22: ret
  have f22 : e.prog.fetchMem s4.mem s4.pc = some iRet := by
    rw [hPc4, hProg, fetch_word_at e.base words0 s4.mem (by simpa [hProg] using hLoaded4) ⟨22, by rw [words0_size]; decide⟩]
    exact dec_22
  obtain ⟨s5, hs5⟩ : ∃ s5, s5 = e.prog.evalInst iRet s4 := ⟨_, rfl⟩
  have s5_eq : s5 = { s4 with pc := s4.readReg64 (.gpr 30#5) } := by
    rw [hs5]; rfl
  have hRun5 : s5.status = .Running := by rw [s5_eq]; exact hRun4

  -- Combine DWalk
  let evs : List Event := [e.mkEvent iAddJust e.state] ++ evs1 ++ [e.mkEvent iAddFin s2] ++ evs2 ++ [e.mkEvent iRet s4]
  have hwalk_end : DWalk e.prog e.mkEvent 0 s4 s5 [e.mkEvent iRet s4] :=
    hs5 ▸ DWalk.last hRun4 f22 rfl (hs5 ▸ hRun5)
  have hwalk_b2 : DWalk e.prog e.mkEvent 0 s3 s5 (evs2 ++ [e.mkEvent iRet s4]) :=
    dwalk_prepend_steps hseg2 hwalk_end
  have hwalk_add2 : DWalk e.prog e.mkEvent 0 s2 s5 (e.mkEvent iAddFin s2 :: (evs2 ++ [e.mkEvent iRet s4])) :=
    dwalk_flat_step hRun2 f11 (by decide) (by decide) (hs3 ▸ hwalk_b2)
  have hwalk_b1 : DWalk e.prog e.mkEvent 0 s1 s5 (evs1 ++ (e.mkEvent iAddFin s2 :: (evs2 ++ [e.mkEvent iRet s4]))) :=
    dwalk_prepend_steps hseg1 hwalk_add2
  have hwalk : DWalk e.prog e.mkEvent 0 e.state s5 evs := by
    simpa only [evs, List.append_assoc, List.cons_append, List.nil_append] using
      dwalk_flat_step hadm.running f0 (by decide) (by decide) (hs1 ▸ hwalk_b1)

  -- Memory agreement lemmas
  have hm1 : ∀ p, s1.mem.read8 p = m p := fun p => by rw [hMem1]; exact hadm.memory p
  have huJustOld : u64At (fun p => s1.mem.read8 p) justPtr = u64At m justPtr :=
    readLE_congr_mem _ m justPtr 8 0 fun j hj => by simpa using hm1 (addr (justPtr + j))
  have huJustNew : u64At (fun p => s1.mem.read8 p) a.justified = u64At m a.justified :=
    readLE_congr_mem _ m a.justified 8 0 fun j hj => by simpa using hm1 (addr (a.justified + j))
  have hFinPtr_unch : ∀ i < 40, s3.mem.read8 (addr (finPtr + i)) = m (addr (finPtr + i)) := by
    intro i hi
    have hnot : ¬Within justPtr 40 (addr (finPtr + i)) := by
      unfold Within
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hFinPtrFit; omega)]
      dsimp only [justPtr, finPtr]
      unfold STORE_JUSTIFIED_CHECKPOINT_OFFSET STORE_FINALIZED_CHECKPOINT_OFFSET; omega
    rw [hMem3, hUnch1 _ hnot, hm1]
  have hFin_unch : ∀ i < 40, s3.mem.read8 (addr (a.finalized + i)) = m (addr (a.finalized + i)) := by
    intro i hi
    have hnot : ¬Within justPtr 40 (addr (a.finalized + i)) := by
      unfold Within
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits CHECKPOINT_BYTES at hFinFit; omega)]
      unfold Apart at hApartFin; dsimp only [justPtr]
      unfold STORE_JUSTIFIED_CHECKPOINT_OFFSET CHECKPOINT_BYTES at *; omega
    rw [hMem3, hUnch1 _ hnot, hm1]
  have huFinOld : u64At (fun p => s3.mem.read8 p) finPtr = u64At m finPtr :=
    readLE_congr_mem _ m finPtr 8 0 fun j hj => by simpa using hFinPtr_unch j (by omega)
  have huFinNew : u64At (fun p => s3.mem.read8 p) a.finalized = u64At m a.finalized :=
    readLE_congr_mem _ m a.finalized 8 0 fun j hj => by simpa using hFin_unch j (by omega)

  have hs5_mem : s5.mem = s4.mem := by rw [s5_eq]
  have hRet : Returned e s5 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [s5_eq]
      have h30 : s4.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5) := by
        rw [hReg4 30#5 (by decide) (by decide), hReg3 30#5 (by decide),
          hReg2 30#5 (by decide) (by decide), hReg1 30#5 (by decide)]
      rw [h30]; rfl
    · rw [s5_eq]; dsimp only
      rw [hSp4, hSp3, hSp2, hSp1]
    · intro i hi1 hi2
      rw [s5_eq]; dsimp only [Arm64.State.readReg64]
      change s4.readReg64 (.gpr i) = e.state.readReg64 (.gpr i)
      have hbvNe : ∀ m < 32, i ≠ m → BitVec.ofNat 5 i ≠ BitVec.ofNat 5 m := fun m hm hne heq =>
        hne (by have ht := congrArg BitVec.toNat heq; simpa [Nat.mod_eq_of_lt (show i < 32 by omega), Nat.mod_eq_of_lt hm] using ht)
      have hne3 : BitVec.ofNat 5 i ≠ 3#5 := hbvNe 3 (by decide) (by omega)
      have hne16 : BitVec.ofNat 5 i ≠ 16#5 := hbvNe 16 (by decide) (by omega)
      have hne17 : BitVec.ofNat 5 i ≠ 17#5 := hbvNe 17 (by decide) (by omega)
      rw [hReg4 i hne16 hne17, hReg3 i hne3, hReg2 i hne16 hne17, hReg1 i hne3]
    · rw [s5_eq]; dsimp only [Arm64.State.readReg64]
      change s4.readReg64 (.gpr 18#5) = e.state.readReg64 (.gpr 18#5)
      rw [hReg4 18#5 (by decide) (by decide), hReg3 18#5 (by decide),
        hReg2 18#5 (by decide) (by decide), hReg1 18#5 (by decide)]

  -- Result proof
  have hResult : spec.result m a (project e s5 evs).status (project e s5 evs).after := by
    change HoldsCheckpoint _ _ (expectedStore m a).justifiedCheckpoint ∧
      HoldsCheckpoint _ _ (expectedStore m a).finalizedCheckpoint
    rw [expectedStore_justifiedCheckpoint, expectedStore_finalizedCheckpoint]
    constructor
    · by_cases hj : u64At m justPtr < u64At m a.justified
      · have hj_s : u64At m (a.store + STORE_JUSTIFIED_CHECKPOINT_OFFSET) < u64At m a.justified := hj
        simp only [hj_s, ↓reduceIte]
        rw [holdsCheckpoint_checkpointAt_iff]
        intro i hi
        have hj' : u64At (fun p => s1.mem.read8 p) justPtr < u64At (fun p => s1.mem.read8 p) a.justified := by
          rw [huJustOld, huJustNew]; exact hj
        simp only [hj', ↓reduceIte] at hPost1
        have hnotFin : ¬Within finPtr 40 (addr (justPtr + i)) := by
          unfold Within
          rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hJustPtrFit; unfold CHECKPOINT_BYTES at hi; omega)]
          unfold CHECKPOINT_BYTES at hi
          dsimp only [justPtr, finPtr]
          unfold STORE_JUSTIFIED_CHECKPOINT_OFFSET STORE_FINALIZED_CHECKPOINT_OFFSET; omega
        change s5.mem.read8 (addr (justPtr + i)) = m (addr (a.justified + i))
        rw [hs5_mem, hUnch2 _ hnotFin, hMem3, hPost1.1 i hi, hm1]
      · have hj_s : ¬(u64At m (a.store + STORE_JUSTIFIED_CHECKPOINT_OFFSET) < u64At m a.justified) := hj
        simp only [hj_s, ↓reduceIte]
        rw [holdsCheckpoint_checkpointAt_iff]
        intro i hi
        have hj' : ¬(u64At (fun p => s1.mem.read8 p) justPtr < u64At (fun p => s1.mem.read8 p) a.justified) := by
          rw [huJustOld, huJustNew]; exact hj
        simp only [hj', ↓reduceIte] at hPost1
        have hnotFin : ¬Within finPtr 40 (addr (justPtr + i)) := by
          unfold Within
          rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hJustPtrFit; unfold CHECKPOINT_BYTES at hi; omega)]
          unfold CHECKPOINT_BYTES at hi
          dsimp only [justPtr, finPtr]
          unfold STORE_JUSTIFIED_CHECKPOINT_OFFSET STORE_FINALIZED_CHECKPOINT_OFFSET; omega
        change s5.mem.read8 (addr (justPtr + i)) = m (addr (justPtr + i))
        rw [hs5_mem, hUnch2 _ hnotFin, hMem3, hPost1.1, hm1]
    · by_cases hf : u64At m finPtr < u64At m a.finalized
      · have hf_s : u64At m (a.store + STORE_FINALIZED_CHECKPOINT_OFFSET) < u64At m a.finalized := hf
        simp only [hf_s, ↓reduceIte]
        rw [holdsCheckpoint_checkpointAt_iff]
        intro i hi
        have hf' : u64At (fun p => s3.mem.read8 p) finPtr < u64At (fun p => s3.mem.read8 p) a.finalized := by
          rw [huFinOld, huFinNew]; exact hf
        simp only [hf', ↓reduceIte] at hPost2
        change s5.mem.read8 (addr (finPtr + i)) = m (addr (a.finalized + i))
        rw [hs5_mem, hPost2.1 i hi, hFin_unch i hi]
      · have hf_s : ¬(u64At m (a.store + STORE_FINALIZED_CHECKPOINT_OFFSET) < u64At m a.finalized) := hf
        simp only [hf_s, ↓reduceIte]
        rw [holdsCheckpoint_checkpointAt_iff]
        intro i hi
        have hf' : ¬(u64At (fun p => s3.mem.read8 p) finPtr < u64At (fun p => s3.mem.read8 p) a.finalized) := by
          rw [huFinOld, huFinNew]; exact hf
        simp only [hf', ↓reduceIte] at hPost2
        change s5.mem.read8 (addr (finPtr + i)) = m (addr (finPtr + i))
        rw [hs5_mem, hPost2.1, hFinPtr_unch i hi]

  have hUnchanged : ∀ p, ¬spec.writable m a p → ¬spec.resourceFootprint m a p →
      ¬Lantern.Proofs.ARM64.Contract.stack e p → (project e s5 evs).after p = m p := by
    intro p hnw _ _
    have hnotJ : ¬Within justPtr 40 p := fun h => hnw (Or.inl h)
    have hnotF : ¬Within finPtr 40 p := fun h => hnw (Or.inr h)
    change s5.mem.read8 p = m p
    rw [hs5_mem, hUnch2 p hnotF, hMem3, hUnch1 p hnotJ, hm1 p]

  -- Trace projection equalities
  have hAdd1F : dataBytes e false [e.mkEvent iAddJust e.state] = [] := by
    simp [dataBytes, hMkEv, mkEv, dataAccesses]
  have hAdd1W : dataBytes e true [e.mkEvent iAddJust e.state] = [] := by
    simp [dataBytes, hMkEv, mkEv, dataAccesses]
  have hAdd2F : dataBytes e false [e.mkEvent iAddFin s2] = [] := by
    simp [dataBytes, hMkEv, mkEv, dataAccesses]
  have hAdd2W : dataBytes e true [e.mkEvent iAddFin s2] = [] := by
    simp [dataBytes, hMkEv, mkEv, dataAccesses]
  have hRetF : dataBytes e false [e.mkEvent iRet s4] = [] := by
    simp [dataBytes, hMkEv, mkEv, dataAccesses]
  have hRetW : dataBytes e true [e.mkEvent iRet s4] = [] := by
    simp [dataBytes, hMkEv, mkEv, dataAccesses]

  have hReadsEq : (project e s5 evs).reads = expectedReads e m a := by
    change dataBytes e false evs = expectedReads e m a
    dsimp only [evs]
    rw [dataBytes_append, dataBytes_append, dataBytes_append, dataBytes_append,
      hAdd1F, hAdd2F, hRetF, List.nil_append, List.append_nil, List.append_nil]
    have hr1 : dataBytes e false evs1 =
        (if u64At m justPtr < u64At m a.justified then
          (List.range 8).map (fun j => addr a.justified + BitVec.ofNat 64 j) ++
          (List.range 8).map (fun j => addr justPtr + BitVec.ofNat 64 j) ++
          (List.range 8).map (fun j => addr a.justified + BitVec.ofNat 64 j) ++
          (List.range 8).map (fun j => addr (a.justified + 8) + BitVec.ofNat 64 j) ++
          (List.range 8).map (fun j => addr (a.justified + 16) + BitVec.ofNat 64 j) ++
          (List.range 8).map (fun j => addr (a.justified + 24) + BitVec.ofNat 64 j) ++
          (List.range 8).map (fun j => addr (a.justified + 32) + BitVec.ofNat 64 j)
        else
          (List.range 8).map (fun j => addr a.justified + BitVec.ofNat 64 j) ++
          (List.range 8).map (fun j => addr justPtr + BitVec.ofNat 64 j)).filter (pubFilter e) := by
      by_cases hj : u64At m justPtr < u64At m a.justified
      · have hj' : u64At (fun p => s1.mem.read8 p) justPtr < u64At (fun p => s1.mem.read8 p) a.justified := by
          rw [huJustOld, huJustNew]; exact hj
        simp only [hj', ↓reduceIte] at hPost1; simp only [hj, ↓reduceIte]; exact hPost1.2.1
      · have hj' : ¬(u64At (fun p => s1.mem.read8 p) justPtr < u64At (fun p => s1.mem.read8 p) a.justified) := by
          rw [huJustOld, huJustNew]; exact hj
        simp only [hj', ↓reduceIte] at hPost1; simp only [hj, ↓reduceIte]; exact hPost1.2.1
    have hr2 : dataBytes e false evs2 =
        (if u64At m finPtr < u64At m a.finalized then
          (List.range 8).map (fun j => addr a.finalized + BitVec.ofNat 64 j) ++
          (List.range 8).map (fun j => addr finPtr + BitVec.ofNat 64 j) ++
          (List.range 8).map (fun j => addr a.finalized + BitVec.ofNat 64 j) ++
          (List.range 8).map (fun j => addr (a.finalized + 8) + BitVec.ofNat 64 j) ++
          (List.range 8).map (fun j => addr (a.finalized + 16) + BitVec.ofNat 64 j) ++
          (List.range 8).map (fun j => addr (a.finalized + 24) + BitVec.ofNat 64 j) ++
          (List.range 8).map (fun j => addr (a.finalized + 32) + BitVec.ofNat 64 j)
        else
          (List.range 8).map (fun j => addr a.finalized + BitVec.ofNat 64 j) ++
          (List.range 8).map (fun j => addr finPtr + BitVec.ofNat 64 j)).filter (pubFilter e) := by
      by_cases hf : u64At m finPtr < u64At m a.finalized
      · have hf' : u64At (fun p => s3.mem.read8 p) finPtr < u64At (fun p => s3.mem.read8 p) a.finalized := by
          rw [huFinOld, huFinNew]; exact hf
        simp only [hf', ↓reduceIte] at hPost2; simp only [hf, ↓reduceIte]; exact hPost2.2.1
      · have hf' : ¬(u64At (fun p => s3.mem.read8 p) finPtr < u64At (fun p => s3.mem.read8 p) a.finalized) := by
          rw [huFinOld, huFinNew]; exact hf
        simp only [hf', ↓reduceIte] at hPost2; simp only [hf, ↓reduceIte]; exact hPost2.2.1
    rw [hr1, hr2, ← List.filter_append]
    rfl

  have hWritesEq : (project e s5 evs).writes = expectedWrites e m a := by
    change dataBytes e true evs = expectedWrites e m a
    dsimp only [evs]
    rw [dataBytes_append, dataBytes_append, dataBytes_append, dataBytes_append,
      hAdd1W, hAdd2W, hRetW, List.nil_append, List.append_nil, List.append_nil]
    have hw1 : dataBytes e true evs1 =
        (if u64At m justPtr < u64At m a.justified then
          (List.range 8).map (fun j => addr justPtr + BitVec.ofNat 64 j) ++
          (List.range 8).map (fun j => addr (justPtr + 8) + BitVec.ofNat 64 j) ++
          (List.range 8).map (fun j => addr (justPtr + 16) + BitVec.ofNat 64 j) ++
          (List.range 8).map (fun j => addr (justPtr + 24) + BitVec.ofNat 64 j) ++
          (List.range 8).map (fun j => addr (justPtr + 32) + BitVec.ofNat 64 j)
        else []).filter (pubFilter e) := by
      by_cases hj : u64At m justPtr < u64At m a.justified
      · have hj' : u64At (fun p => s1.mem.read8 p) justPtr < u64At (fun p => s1.mem.read8 p) a.justified := by
          rw [huJustOld, huJustNew]; exact hj
        simp only [hj', ↓reduceIte] at hPost1; simp only [hj, ↓reduceIte]; exact hPost1.2.2.1
      · have hj' : ¬(u64At (fun p => s1.mem.read8 p) justPtr < u64At (fun p => s1.mem.read8 p) a.justified) := by
          rw [huJustOld, huJustNew]; exact hj
        simp only [hj', ↓reduceIte] at hPost1; simp only [hj, ↓reduceIte, hPost1.2.2.1]; rfl
    have hw2 : dataBytes e true evs2 =
        (if u64At m finPtr < u64At m a.finalized then
          (List.range 8).map (fun j => addr finPtr + BitVec.ofNat 64 j) ++
          (List.range 8).map (fun j => addr (finPtr + 8) + BitVec.ofNat 64 j) ++
          (List.range 8).map (fun j => addr (finPtr + 16) + BitVec.ofNat 64 j) ++
          (List.range 8).map (fun j => addr (finPtr + 24) + BitVec.ofNat 64 j) ++
          (List.range 8).map (fun j => addr (finPtr + 32) + BitVec.ofNat 64 j)
        else []).filter (pubFilter e) := by
      by_cases hf : u64At m finPtr < u64At m a.finalized
      · have hf' : u64At (fun p => s3.mem.read8 p) finPtr < u64At (fun p => s3.mem.read8 p) a.finalized := by
          rw [huFinOld, huFinNew]; exact hf
        simp only [hf', ↓reduceIte] at hPost2; simp only [hf, ↓reduceIte]; exact hPost2.2.2.1
      · have hf' : ¬(u64At (fun p => s3.mem.read8 p) finPtr < u64At (fun p => s3.mem.read8 p) a.finalized) := by
          rw [huFinOld, huFinNew]; exact hf
        simp only [hf', ↓reduceIte] at hPost2; simp only [hf, ↓reduceIte, hPost2.2.2.1]; rfl
    rw [hw1, hw2, ← List.filter_append]
    rfl

  have hCallsEq : (project e s5 evs).calls = [] := by
    change calls e evs = []
    dsimp only [evs]
    rw [calls_append, calls_append, calls_append, calls_append]
    have hc1 : calls e evs1 = [] := by
      by_cases hj : u64At (fun p => s1.mem.read8 p) justPtr < u64At (fun p => s1.mem.read8 p) a.justified
      · simp only [hj, ↓reduceIte] at hPost1; exact hPost1.2.2.2.1
      · simp only [hj, ↓reduceIte] at hPost1; exact hPost1.2.2.2.1
    have hc2 : calls e evs2 = [] := by
      by_cases hf : u64At (fun p => s3.mem.read8 p) finPtr < u64At (fun p => s3.mem.read8 p) a.finalized
      · simp only [hf, ↓reduceIte] at hPost2; exact hPost2.2.2.2.1
      · simp only [hf, ↓reduceIte] at hPost2; exact hPost2.2.2.2.1
    have hcA1 : calls e [e.mkEvent iAddJust e.state] = [] := by simp [calls, hMkEv, mkEv]
    have hcA2 : calls e [e.mkEvent iAddFin s2] = [] := by simp [calls, hMkEv, mkEv]
    have hcR : calls e [e.mkEvent iRet s4] = [] := by simp [calls, hMkEv, mkEv]
    rw [hcA1, hc1, hcA2, hc2, hcR]; rfl

  have hStepsEq : (project e s5 evs).steps = expectedSteps m a := by
    change evs.length = expectedSteps m a
    have hl1 : evs1.length = if u64At m justPtr < u64At m a.justified then 10 else 4 := by
      by_cases hj : u64At m justPtr < u64At m a.justified
      · have hj' : u64At (fun p => s1.mem.read8 p) justPtr < u64At (fun p => s1.mem.read8 p) a.justified := by
          rw [huJustOld, huJustNew]; exact hj
        simp only [hj', ↓reduceIte] at hPost1; simp only [hj, ↓reduceIte]; exact hPost1.2.2.2.2
      · have hj' : ¬(u64At (fun p => s1.mem.read8 p) justPtr < u64At (fun p => s1.mem.read8 p) a.justified) := by
          rw [huJustOld, huJustNew]; exact hj
        simp only [hj', ↓reduceIte] at hPost1; simp only [hj, ↓reduceIte]; exact hPost1.2.2.2.2
    have hl2 : evs2.length = if u64At m finPtr < u64At m a.finalized then 10 else 4 := by
      by_cases hf : u64At m finPtr < u64At m a.finalized
      · have hf' : u64At (fun p => s3.mem.read8 p) finPtr < u64At (fun p => s3.mem.read8 p) a.finalized := by
          rw [huFinOld, huFinNew]; exact hf
        simp only [hf', ↓reduceIte] at hPost2; simp only [hf, ↓reduceIte]; exact hPost2.2.2.2.2
      · have hf' : ¬(u64At (fun p => s3.mem.read8 p) finPtr < u64At (fun p => s3.mem.read8 p) a.finalized) := by
          rw [huFinOld, huFinNew]; exact hf
        simp only [hf', ↓reduceIte] at hPost2; simp only [hf, ↓reduceIte]; exact hPost2.2.2.2.2
    dsimp only [justPtr, finPtr] at hl1 hl2
    simp only [evs, List.length_append, List.length_cons, List.length_nil, hl1, hl2, expectedSteps]
    split <;> split <;> omega

  have hStackZero : (project e s5 evs).stack = 0 := by
    apply stackUse_eq_zero_of_sp e evs
    intro ev hev
    simp only [evs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with (((rfl | hev1) | rfl) | hev2) | rfl
    · simp [hMkEv, mkEv]
    · exact hEvSp1 ev hev1
    · simp [hMkEv, mkEv, hSp2, hSp1]
    · exact hEvSp2 ev hev2
    · simp [hMkEv, mkEv, hSp4, hSp3, hSp2, hSp1]

  have hWithinAdd : ∀ base off (hfit : Fits base 40) (ho : off + 8 ≤ 40) {p},
      p ∈ (List.range 8).map (fun j => addr (base + off) + BitVec.ofNat 64 j) → Within base 40 p := by
    intro base off hfit ho p hp
    rcases List.mem_map.mp hp with ⟨j, hj, rfl⟩
    have hj8 : j < 8 := List.mem_range.mp hj
    rw [addr_add_nat (base + off) j (by unfold Fits at hfit; omega)]
    have hlt : base + off + j < 2 ^ 64 := by unfold Fits at hfit; omega
    exact ⟨by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega,
           by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega⟩

  have hReadsPerm : ∀ p ∈ (project e s5 evs).reads,
      spec.readable m a p ∨ spec.writable m a p ∨ spec.resourceFootprint m a p := by
    intro p hp
    rw [hReadsEq] at hp
    dsimp only [expectedReads] at hp
    have hmem := (List.mem_filter.mp hp).1
    rcases List.mem_append.mp hmem with h1 | h2
    · left
      split at h1
      · rcases List.mem_append.mp h1 with h1 | h1
        · rcases List.mem_append.mp h1 with h1 | h1
          · rcases List.mem_append.mp h1 with h1 | h1
            · rcases List.mem_append.mp h1 with h1 | h1
              · rcases List.mem_append.mp h1 with h1 | h1
                · rcases List.mem_append.mp h1 with h1 | h1
                  · exact Or.inr (Or.inr (Or.inl (hWithinAdd a.justified 0 hJustFit (by decide) (by simpa using h1))))
                  · exact Or.inl (hWithinAdd justPtr 0 hJustPtrFit (by decide) (by simpa using h1))
                · exact Or.inr (Or.inr (Or.inl (hWithinAdd a.justified 0 hJustFit (by decide) (by simpa using h1))))
              · exact Or.inr (Or.inr (Or.inl (hWithinAdd a.justified 8 hJustFit (by decide) h1)))
            · exact Or.inr (Or.inr (Or.inl (hWithinAdd a.justified 16 hJustFit (by decide) h1)))
          · exact Or.inr (Or.inr (Or.inl (hWithinAdd a.justified 24 hJustFit (by decide) h1)))
        · exact Or.inr (Or.inr (Or.inl (hWithinAdd a.justified 32 hJustFit (by decide) h1)))
      · rcases List.mem_append.mp h1 with h1 | h1
        · exact Or.inr (Or.inr (Or.inl (hWithinAdd a.justified 0 hJustFit (by decide) (by simpa using h1))))
        · exact Or.inl (hWithinAdd justPtr 0 hJustPtrFit (by decide) (by simpa using h1))
    · left
      split at h2
      · rcases List.mem_append.mp h2 with h2 | h2
        · rcases List.mem_append.mp h2 with h2 | h2
          · rcases List.mem_append.mp h2 with h2 | h2
            · rcases List.mem_append.mp h2 with h2 | h2
              · rcases List.mem_append.mp h2 with h2 | h2
                · rcases List.mem_append.mp h2 with h2 | h2
                  · exact Or.inr (Or.inr (Or.inr (hWithinAdd a.finalized 0 hFinFit (by decide) (by simpa using h2))))
                  · exact Or.inr (Or.inl (hWithinAdd finPtr 0 hFinPtrFit (by decide) (by simpa using h2)))
                · exact Or.inr (Or.inr (Or.inr (hWithinAdd a.finalized 0 hFinFit (by decide) (by simpa using h2))))
              · exact Or.inr (Or.inr (Or.inr (hWithinAdd a.finalized 8 hFinFit (by decide) h2)))
            · exact Or.inr (Or.inr (Or.inr (hWithinAdd a.finalized 16 hFinFit (by decide) h2)))
          · exact Or.inr (Or.inr (Or.inr (hWithinAdd a.finalized 24 hFinFit (by decide) h2)))
        · exact Or.inr (Or.inr (Or.inr (hWithinAdd a.finalized 32 hFinFit (by decide) h2)))
      · rcases List.mem_append.mp h2 with h2 | h2
        · exact Or.inr (Or.inr (Or.inr (hWithinAdd a.finalized 0 hFinFit (by decide) (by simpa using h2))))
        · exact Or.inr (Or.inl (hWithinAdd finPtr 0 hFinPtrFit (by decide) (by simpa using h2)))

  have hWritesPerm : ∀ p ∈ (project e s5 evs).writes,
      spec.writable m a p ∨ spec.resourceFootprint m a p := by
    intro p hp
    rw [hWritesEq] at hp
    dsimp only [expectedWrites] at hp
    have hmem := (List.mem_filter.mp hp).1
    rcases List.mem_append.mp hmem with h1 | h2
    · left
      split at h1
      · rcases List.mem_append.mp h1 with h1 | h1
        · rcases List.mem_append.mp h1 with h1 | h1
          · rcases List.mem_append.mp h1 with h1 | h1
            · rcases List.mem_append.mp h1 with h1 | h1
              · exact Or.inl (hWithinAdd justPtr 0 hJustPtrFit (by decide) (by simpa using h1))
              · exact Or.inl (hWithinAdd justPtr 8 hJustPtrFit (by decide) h1)
            · exact Or.inl (hWithinAdd justPtr 16 hJustPtrFit (by decide) h1)
          · exact Or.inl (hWithinAdd justPtr 24 hJustPtrFit (by decide) h1)
        · exact Or.inl (hWithinAdd justPtr 32 hJustPtrFit (by decide) h1)
      · cases h1
    · left
      split at h2
      · rcases List.mem_append.mp h2 with h2 | h2
        · rcases List.mem_append.mp h2 with h2 | h2
          · rcases List.mem_append.mp h2 with h2 | h2
            · rcases List.mem_append.mp h2 with h2 | h2
              · exact Or.inr (hWithinAdd finPtr 0 hFinPtrFit (by decide) (by simpa using h2))
              · exact Or.inr (hWithinAdd finPtr 8 hFinPtrFit (by decide) h2)
            · exact Or.inr (hWithinAdd finPtr 16 hFinPtrFit (by decide) h2)
          · exact Or.inr (hWithinAdd finPtr 24 hFinPtrFit (by decide) h2)
        · exact Or.inr (hWithinAdd finPtr 32 hFinPtrFit (by decide) h2)
      · cases h2

  have hStepsBound : (project e s5 evs).steps ≤ stepBound m a := by
    rw [hStepsEq]
    unfold expectedSteps stepBound
    dsimp only; split <;> split <;> omega

  refine ⟨evs, s5, hwalk, ⟨hResult, hWritesPerm, hReadsPerm, hUnchanged, ?_, ?_, ?_, ?_, hStepsBound, rfl⟩,
    hRet, hReadsEq, hWritesEq, hCallsEq, rfl, hStepsEq⟩
  · intro _ p hst; exact False.elim hst
  · intro _; rfl
  · intro c hc; rw [hCallsEq] at hc; cases hc
  · rw [hStackZero]; exact Nat.zero_le _

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a hent ⟨himg, hadm⟩
  obtain ⟨evs, f, hwalk, hguar, hret, _⟩ := eval_fn e m a hent himg hadm
  refine ⟨⟨f, project e f evs, evs, hwalk, rfl⟩, ?_⟩
  intro f' run' ⟨evs', hwalk', hproj'⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk hwalk'
  rw [hproj']
  exact ⟨hguar, hret⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨himg1, hadm1⟩ ⟨himg2, hadm2⟩ hpub hnonsec hex1 hex2
  obtain ⟨evs1, f1', hw1, _, _, hR1, hW1, hC1, hE1, hS1⟩ := eval_fn e₁ m₁ a hent1 himg1 hadm1
  obtain ⟨evs2, f2', hw2, _, _, hR2, hW2, hC2, hE2, hS2⟩ := eval_fn e₂ m₂ a hent2 himg2 hadm2
  rcases hex1 with ⟨evs1', hw1', hp1'⟩
  rcases hex2 with ⟨evs2', hw2', hp2'⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw1 hw1'
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw2 hw2'
  rw [hp1', hp2', hR1, hR2, hW1, hW2, hC1, hC2, hE1, hE2, hS1, hS2]
  unfold expectedReads expectedWrites expectedSteps
  rw [pubFilter_eq hpub]
  rcases hent1 with ⟨_, hStoreFit, _, hJustFit, _, hFinFit, _, _⟩
  have heq_jold : u64At m₁ (a.store + STORE_JUSTIFIED_CHECKPOINT_OFFSET) =
      u64At m₂ (a.store + STORE_JUSTIFIED_CHECKPOINT_OFFSET) :=
    readLE_congr_mem m₁ m₂ (a.store + STORE_JUSTIFIED_CHECKPOINT_OFFSET) 8 0 fun j hj => by
      have hp : spec.readable m₁ a (addr (a.store + STORE_JUSTIFIED_CHECKPOINT_OFFSET + j)) :=
        Or.inl ⟨by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits STORE_FIXED STORE_CONFIG_OFFSET CONFIG_SIZE at hStoreFit; unfold STORE_JUSTIFIED_CHECKPOINT_OFFSET; omega)]; omega,
          by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits STORE_FIXED STORE_CONFIG_OFFSET CONFIG_SIZE at hStoreFit; unfold STORE_JUSTIFIED_CHECKPOINT_OFFSET; omega)]; unfold CHECKPOINT_BYTES; omega⟩
      simpa using hnonsec _ hp (fun h => h)
  have heq_jnew : u64At m₁ a.justified = u64At m₂ a.justified :=
    readLE_congr_mem m₁ m₂ a.justified 8 0 fun j hj => by
      have hp : spec.readable m₁ a (addr (a.justified + j)) :=
        Or.inr (Or.inr (Or.inl ⟨by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits CHECKPOINT_BYTES at hJustFit; omega)]; omega,
          by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits CHECKPOINT_BYTES at hJustFit; omega)]; unfold CHECKPOINT_BYTES; omega⟩))
      simpa using hnonsec _ hp (fun h => h)
  have heq_fold : u64At m₁ (a.store + STORE_FINALIZED_CHECKPOINT_OFFSET) =
      u64At m₂ (a.store + STORE_FINALIZED_CHECKPOINT_OFFSET) :=
    readLE_congr_mem m₁ m₂ (a.store + STORE_FINALIZED_CHECKPOINT_OFFSET) 8 0 fun j hj => by
      have hp : spec.readable m₁ a (addr (a.store + STORE_FINALIZED_CHECKPOINT_OFFSET + j)) :=
        Or.inr (Or.inl ⟨by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits STORE_FIXED STORE_CONFIG_OFFSET CONFIG_SIZE at hStoreFit; unfold STORE_FINALIZED_CHECKPOINT_OFFSET; omega)]; omega,
          by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits STORE_FIXED STORE_CONFIG_OFFSET CONFIG_SIZE at hStoreFit; unfold STORE_FINALIZED_CHECKPOINT_OFFSET; omega)]; unfold CHECKPOINT_BYTES; omega⟩)
      simpa using hnonsec _ hp (fun h => h)
  have heq_fnew : u64At m₁ a.finalized = u64At m₂ a.finalized :=
    readLE_congr_mem m₁ m₂ a.finalized 8 0 fun j hj => by
      have hp : spec.readable m₁ a (addr (a.finalized + j)) :=
        Or.inr (Or.inr (Or.inr ⟨by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits CHECKPOINT_BYTES at hFinFit; omega)]; omega,
          by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits CHECKPOINT_BYTES at hFinFit; omega)]; unfold CHECKPOINT_BYTES; omega⟩))
      simpa using hnonsec _ hp (fun h => h)
  simp only [heq_jold, heq_jnew, heq_fold, heq_fnew, and_self]

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let base : BitVec 64 := 0x400000#64
  let sp : BitVec 64 := 0x300000#64
  let a : Args := ⟨0x100000, 0x200000, 0x280000⟩
  let prog : Arm64.Program := Arm64.Program.ofWords base words0.toList
  let codeMem : Arm64.Memory := mkCodeMem base prog
  let mem : Arm64.Memory :=
    { cells := fun p =>
        if (0x100000 + 24 ≤ p.toNat ∧ p.toNat < 0x100000 + 104) ∨
           (0x200000 ≤ p.toNat ∧ p.toNat < 0x200000 + 40) ∨
           (0x280000 ≤ p.toNat ∧ p.toNat < 0x280000 + 40) then
          some (some Perm.rw, 0#8)
        else codeMem.cells p }
  let regs : RegFile :=
    ((((default : RegFile).write 0#5 (addr a.store)).write 1#5 (addr a.justified)).write 2#5 (addr a.finalized))
  let s : Arm64.State :=
    { regs := regs
      sp := sp
      pc := base
      pstate := PState.ofBits4 0#4
      mem := mem
      status := .Running }
  let e : Env :=
    { state := s
      prog := prog
      base := base
      textBytes := 92
      calleeName := fun _ => ""
      mkEvent := mkEv
      stackBytes := 0
      entryOffset := 0 }
  have hCodeLoad : prog.CodeLoaded codeMem :=
    mkCodeMem_codeLoaded base words0 (by decide) (by decide)
  have hLoaded : prog.CodeLoaded mem := by
    unfold Arm64.Program.CodeLoaded at hCodeLoad ⊢
    obtain ⟨hal, hfit, hbytes⟩ := hCodeLoad
    refine ⟨hal, hfit, fun i hi => ?_⟩
    have hlen : prog.code.length = 92 := by
      simpa [prog] using (ofWords_code_length base words0.toList).trans (by decide)
    have hi92 : i < 92 := by rw [hlen] at hi; exact hi
    have haddr : (prog.base + BitVec.ofNat 64 i).toNat = 0x400000 + i := by
      change (0x400000#64 + BitVec.ofNat 64 i).toNat = 0x400000 + i
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by decide : 0x400000 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 0x400000 + i < 2 ^ 64)]
    have hnotData : ¬((0x100000 + 24 ≤ (prog.base + BitVec.ofNat 64 i).toNat ∧
        (prog.base + BitVec.ofNat 64 i).toNat < 0x100000 + 104) ∨
        (0x200000 ≤ (prog.base + BitVec.ofNat 64 i).toNat ∧
        (prog.base + BitVec.ofNat 64 i).toNat < 0x200000 + 40) ∨
        (0x280000 ≤ (prog.base + BitVec.ofNat 64 i).toNat ∧
        (prog.base + BitVec.ofNat 64 i).toNat < 0x280000 + 40)) := by
      rw [haddr]; omega
    have hcell : mem.cells (prog.base + BitVec.ofNat 64 i) =
        codeMem.cells (prog.base + BitVec.ofNat 64 i) := by
      dsimp only [mem]; rw [ite_eq_right hnotData]
    change mem.read8 _ = prog.code[i] ∧ mem.perm _ = some Perm.rx ∧ mem.isLazyFree _ = false
    simp only [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hcell]
    exact hbytes i hi
  refine ⟨e, fun p => mem.read8 p, a, ?_, ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  · refine ⟨by decide, by unfold Fits a STORE_FIXED STORE_CONFIG_OFFSET CONFIG_SIZE; decide,
      by decide, by unfold Fits a CHECKPOINT_BYTES; decide,
      by decide, by unfold Fits a CHECKPOINT_BYTES; decide,
      Or.inl (by unfold a STORE_JUSTIFIED_CHECKPOINT_OFFSET CHECKPOINT_BYTES; decide),
      Or.inl (by unfold a STORE_JUSTIFIED_CHECKPOINT_OFFSET CHECKPOINT_BYTES; decide)⟩
  · refine
      { loaded := hLoaded
        placed := by change (0x400000#64 : BitVec 64).toNat + 92 ≤ 2 ^ 64; decide
        running := rfl
        pc := rfl
        memory := fun _ => rfl
        argCount := by decide
        argRegs := fun i hi => by
          have hi3 : i < 3 := hi
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
            simp [e, s, regs, argReg, argsList, a, Arm64.State.readReg64,
              Arm64.RegFile.write, Arm64.RegFile.read]
        argFit := fun x hx => by
          simp [argsList, a] at hx
          rcases hx with rfl | rfl | rfl <;> decide
        spAligned := by decide
        stackBytes := rfl
        stackRoom := by decide
        stackApart := fun p hp => by
          simp [Lantern.Proofs.ARM64.Contract.stack, e, s, sp] at hp; omega
        dataApart := fun p hw hc => by
          change Within _ _ _ ∨ Within _ _ _ at hw
          rcases hw with hw | hw <;>
            (unfold Within at hw; dsimp only [a] at hw;
             try unfold STORE_JUSTIFIED_CHECKPOINT_OFFSET at hw;
             try unfold STORE_FINALIZED_CHECKPOINT_OFFSET at hw;
             unfold CHECKPOINT_BYTES at hw;
             change 0x400000 ≤ p.toNat ∧ p.toNat < 0x400000 + 92 at hc; omega)
        stackPerm := fun p hp => by
          simp [Lantern.Proofs.ARM64.Contract.stack, e, s, sp] at hp; omega
        readPerm := fun p hp => by
          have hcond : (0x100000 + 24 ≤ p.toNat ∧ p.toNat < 0x100000 + 104) ∨
              (0x200000 ≤ p.toNat ∧ p.toNat < 0x200000 + 40) ∨
              (0x280000 ≤ p.toNat ∧ p.toNat < 0x280000 + 40) := by
            rcases hp with h | h | h | h <;>
              (unfold Within at h; dsimp only [a] at h;
               try unfold STORE_JUSTIFIED_CHECKPOINT_OFFSET at h;
               try unfold STORE_FINALIZED_CHECKPOINT_OFFSET at h;
               unfold CHECKPOINT_BYTES at h; omega)
          have hcell : mem.cells p = some (some Perm.rw, 0#8) := by simp only [mem, hcond, ite_true]
          dsimp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
            Arm64.Memory.perm, Arm64.Memory.isLazyFree, e, s]
          rw [hcell]; decide
        writePerm := fun p hp => by
          have hcond : (0x100000 + 24 ≤ p.toNat ∧ p.toNat < 0x100000 + 104) ∨
              (0x200000 ≤ p.toNat ∧ p.toNat < 0x200000 + 40) ∨
              (0x280000 ≤ p.toNat ∧ p.toNat < 0x280000 + 40) := by
            rcases hp with h | h <;>
              (unfold Within at h; dsimp only [a] at h;
               try unfold STORE_JUSTIFIED_CHECKPOINT_OFFSET at h;
               try unfold STORE_FINALIZED_CHECKPOINT_OFFSET at h;
               unfold CHECKPOINT_BYTES at h; omega)
          have hcell : mem.cells p = some (some Perm.rw, 0#8) := by simp only [mem, hcond, ite_true]
          dsimp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm,
            Arm64.Memory.allNoLazyFree, Arm64.Memory.perm, Arm64.Memory.isLazyFree, e, s]
          rw [hcell]; decide }

end Lantern.ARM64.lantern_update_checkpoints
