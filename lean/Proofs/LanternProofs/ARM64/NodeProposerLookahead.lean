import LanternProofs.ARM64.lantern_seen_size.TailOps
import LanternProofs.ARM64.lantern_store_size.Execution
import LanternReference.GetMaxPayloadGasLimit
import LanternReference.NodeProposerLookahead
import LanternModels.ARM64.lantern_node_proposer_lookaheadImage
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.ARM64.NodeProposerLookahead

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.NodeProposerLookahead
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6144


open Lantern.Proofs.ARM64.lantern_seen_size (lsr lsrStep)
private abbrev contract := spec
abbrev stepBound (_m : Lantern.Reference.Memory) (_a : Args) := 36

def words (p : Variant) := match p with
  | .earlier => lantern_node_proposer_lookahead.words0
  | .mainnetF => lantern_node_proposer_lookahead.words1
  | .mainnetG => lantern_node_proposer_lookahead.words2
  | .minimalF => lantern_node_proposer_lookahead.words3
  | .minimalG => lantern_node_proposer_lookahead.words4

private abbrev high (p : Variant) : BitVec 12 := BitVec.ofNat 12 (offset p / 4096)
private abbrev addBase (p : Variant) : Instr := .addSubImm .W64 .ADD (r 10) (r 0) (high p) true

private abbrev addLow (p : Variant) := immOp .ADD 10 10 (BitVec.ofNat 12 (offset p % 4096))
private abbrev takePair (i : Nat) : Instr := .ldpSimd .Q128 0#5 1#5 (.Offset (r 10) (addr i))
private abbrev sendPair (i : Nat) : Instr := .stpSimd .Q128 0#5 1#5 (.Offset (r 1) (addr i))
private abbrev Enc (p : Variant) (i : Nat) (op : Instr) :=
  i < (words p).size ∧ decode (words p)[i]! = some op
def groups (p : Variant) := count p / 4
theorem total (p : Variant) : 32 * groups p = size p := by cases p <;> decide
private theorem decoded (p : Variant) (i : Fin (groups p)) :
    Enc p (2+2*i.val) (takePair (32*i.val)) ∧ Enc p (2+2*i.val+1) (sendPair (32*i.val)) := by
  cases p <;> decide +revert

private theorem endpoints (p : Variant) (ok : p ≠ .earlier) :
    Enc p 0 (addBase p) ∧ Enc p 1 (addLow p) ∧
    Enc p (2+2*groups p) (movZ 0 0) ∧ Enc p (2+2*groups p+1) retInst := by
  cases p <;> first | contradiction | decide

def program (e : Env) (p : Variant) : Program := .ofWords e.base (words p).toList

structure Image (e : Env) (p : Variant) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 4 * (words p).size
  prog : e.prog = program e p
  mkEvent : e.mkEvent = event

def admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  Image e a.version ∧ Admissible (argsList a) 0 (spec.readable m a) (spec.writable m a) e m

def floatingState (s : State) := (fun i : {j : BitVec 5 // 2 ≤ j.toNat} => s.readVReg128 i, s.fpsr)

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := State
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ floatingState f = floatingState e.state
  samePublic := SamePublic

private theorem fetch {e : Env} {p : Variant} (h : Image e p) {s : State}
    (placed : e.prog.CodeLoaded s.mem) {i : Nat} {op : Instr} (enc : Enc p i op) (pc : s.pc = pcAt e i) :
    e.prog.fetchMem s.mem s.pc = some op := by
  rw [h.prog] at placed ⊢
  rw [pc, pcAt, program, fetch_word_at _ _ _ placed ⟨i, enc.1⟩]
  have ix : i < (words p).size := enc.1
  simpa only [getElem!_pos (words p) i ix] using enc.2

private theorem canRead16_of_canRead1 (m : Arm64.Memory) (base : BitVec 64)
    (h : ∀ j < 16, m.canRead (base + BitVec.ofNat 64 j) 1 = true) :
    m.canRead base 16 = true := by
  simp only [Arm64.Memory.canRead, Bool.and_eq_true]
  refine ⟨allPerm_of_forall 16 fun j hj => ?_, allNoLazyFree_of_canRead1 16 h⟩
  have hj1 := h j hj
  simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Bool.and_eq_true, Bool.and_true] at hj1
  exact hj1.1

private theorem canWrite16_of_canWrite1 (m : Arm64.Memory) (base : BitVec 64)
    (h : ∀ j < 16, m.canWrite (base + BitVec.ofNat 64 j) 1 = true) :
    m.canWrite base 16 = true := by
  apply allPerm_of_forall 16
  intro j hj
  have hj1 := h j hj
  simp only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, Bool.and_true] at hj1
  exact hj1

private theorem perm_write128 (m : Arm64.Memory) (a p : BitVec 64) (v : BitVec 128) :
    (m.write128 a v).perm p = m.perm p := by
  simp only [Arm64.Memory.write128, perm_write64]

private theorem isLazyFree_write128_false (m : Arm64.Memory) (a p : BitVec 64) (v : BitVec 128)
    (h : m.isLazyFree p = false) :
    (m.write128 a v).isLazyFree p = false := by
  simp only [Arm64.Memory.write128]
  exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ h)

private theorem canRead1_of_perm_lazy {m1 m2 : Arm64.Memory} {p : BitVec 64}
    (hp : m1.perm p = m2.perm p) (hl : m2.isLazyFree p = false → m1.isLazyFree p = false) :
    m2.canRead p 1 = true → m1.canRead p 1 = true := by
  intro h
  simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Bool.and_eq_true, Bool.and_true] at h ⊢
  exact ⟨hp.symm ▸ h.1, by simpa using hl (by simpa using h.2)⟩

private theorem canWrite1_of_perm {m1 m2 : Arm64.Memory} {p : BitVec 64}
    (hp : m1.perm p = m2.perm p) :
    m2.canWrite p 1 = true → m1.canWrite p 1 = true := by
  intro h
  simp only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, Bool.and_true] at h ⊢
  exact hp.symm ▸ h

private theorem read8_write128_outside (m : Arm64.Memory) (base : Nat) (hFits : Fits base 16)
    (v : BitVec 128) (p : BitVec 64) (hOut : ¬Within base 16 p) :
    (m.write128 (addr base) v).read8 p = m.read8 p := by
  have hFits0 : Fits base 8 := by unfold Fits at hFits ⊢; omega
  have hFits8 : Fits (base + 8) 8 := by unfold Fits at hFits ⊢; omega
  have hOut0 : ¬Within base 8 p := fun h => hOut (by unfold Within at h ⊢; omega)
  have hOut8 : ¬Within (base + 8) 8 p := fun h => hOut (by unfold Within at h ⊢; omega)
  have hadd8 : addr base + 8#64 = addr (base + 8) := addr_add_nat base 8 (by unfold Fits at hFits; omega)
  unfold Arm64.Memory.write128
  rw [hadd8, read8_write64_outside _ _ hFits8 _ _ hOut8,
    read8_write64_outside _ _ hFits0 _ _ hOut0]

private theorem read64_extractLsb_byte (m : Arm64.Memory) (base : Nat) (hFits : Fits base 8)
    (j : Nat) (hj : j < 8) :
    (m.read64 (addr base)).extractLsb' (8 * j) 8 = m.read8 (addr (base + j)) := by
  have hAddr : ∀ k : Nat, k < 8 → addr base + BitVec.ofNat 64 k = addr (base + k) := fun k hk =>
    addr_add_nat base k (by unfold Fits at hFits; omega)
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  dsimp only [Arm64.Memory.read64]
  rw [BitVec.getLsbD_extractLsb']
  simp only [hb, decide_true, Bool.true_and]
  rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, hAddr 0 (by omega),
    show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, hAddr 1 (by omega),
    show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, hAddr 2 (by omega),
    show (3#64 : BitVec 64) = BitVec.ofNat 64 3 from rfl, hAddr 3 (by omega),
    show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, hAddr 4 (by omega),
    show (5#64 : BitVec 64) = BitVec.ofNat 64 5 from rfl, hAddr 5 (by omega),
    show (6#64 : BitVec 64) = BitVec.ofNat 64 6 from rfl, hAddr 6 (by omega),
    show (7#64 : BitVec 64) = BitVec.ofNat 64 7 from rfl, hAddr 7 (by omega)]
  have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [BitVec.getLsbD_append]
  · simp [hb]
  · simp [show ¬(8 * 1 + b < 8) by omega, show 8 * 1 + b - 8 = b by omega, hb]
  · simp [show ¬(8 * 2 + b < 8) by omega, show ¬(8 * 2 + b - 8 < 8) by omega,
      show 8 * 2 + b - 8 - 8 = b by omega, hb]
  · simp [show ¬(8 * 3 + b < 8) by omega, show ¬(8 * 3 + b - 8 < 8) by omega,
      show ¬(8 * 3 + b - 8 - 8 < 8) by omega, show 8 * 3 + b - 8 - 8 - 8 = b by omega, hb]
  · simp [show ¬(8 * 4 + b < 8) by omega, show ¬(8 * 4 + b - 8 < 8) by omega,
      show ¬(8 * 4 + b - 8 - 8 < 8) by omega, show ¬(8 * 4 + b - 8 - 8 - 8 < 8) by omega,
      show 8 * 4 + b - 8 - 8 - 8 - 8 = b by omega, hb]
  · simp [show ¬(8 * 5 + b < 8) by omega, show ¬(8 * 5 + b - 8 < 8) by omega,
      show ¬(8 * 5 + b - 8 - 8 < 8) by omega, show ¬(8 * 5 + b - 8 - 8 - 8 < 8) by omega,
      show ¬(8 * 5 + b - 8 - 8 - 8 - 8 < 8) by omega, show 8 * 5 + b - 8 - 8 - 8 - 8 - 8 = b by omega, hb]
  · simp [show ¬(8 * 6 + b < 8) by omega, show ¬(8 * 6 + b - 8 < 8) by omega,
      show ¬(8 * 6 + b - 8 - 8 < 8) by omega, show ¬(8 * 6 + b - 8 - 8 - 8 < 8) by omega,
      show ¬(8 * 6 + b - 8 - 8 - 8 - 8 < 8) by omega,
      show ¬(8 * 6 + b - 8 - 8 - 8 - 8 - 8 < 8) by omega,
      show 8 * 6 + b - 8 - 8 - 8 - 8 - 8 - 8 = b by omega, hb]
  · simp [show ¬(8 * 7 + b < 8) by omega, show ¬(8 * 7 + b - 8 < 8) by omega,
      show ¬(8 * 7 + b - 8 - 8 < 8) by omega, show ¬(8 * 7 + b - 8 - 8 - 8 < 8) by omega,
      show ¬(8 * 7 + b - 8 - 8 - 8 - 8 < 8) by omega,
      show ¬(8 * 7 + b - 8 - 8 - 8 - 8 - 8 < 8) by omega,
      show ¬(8 * 7 + b - 8 - 8 - 8 - 8 - 8 - 8 < 8) by omega,
      show 8 * 7 + b - 8 - 8 - 8 - 8 - 8 - 8 - 8 = b by omega, hb]

private theorem read128_lo_hi (m : Arm64.Memory) (base : Nat) (hFits : Fits base 16) :
    (m.read128 (addr base)).extractLsb' 0 64 = m.read64 (addr base) ∧
    (m.read128 (addr base)).extractLsb' 64 64 = m.read64 (addr (base + 8)) := by
  have hadd8 : addr base + 8#64 = addr (base + 8) := addr_add_nat base 8 (by unfold Fits at hFits; omega)
  dsimp only [Arm64.Memory.read128]
  rw [hadd8]
  constructor
  · apply BitVec.eq_of_getLsbD_eq; intro b hb
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [hb]
  · apply BitVec.eq_of_getLsbD_eq; intro b hb
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [hb, show ¬(64 + b < 64) by omega]

private theorem read8_write128_read128 (m m0 : Arm64.Memory) (dst src : Nat)
    (hFitD : Fits dst 16) (hFitS : Fits src 16) (j : Nat) (hj : j < 16) :
    (m.write128 (addr dst) (m0.read128 (addr src))).read8 (addr (dst + j)) =
      m0.read8 (addr (src + j)) := by
  have hFitsD0 : Fits dst 8 := by unfold Fits at hFitD ⊢; omega
  have hFitsD8 : Fits (dst + 8) 8 := by unfold Fits at hFitD ⊢; omega
  have hFitsS0 : Fits src 8 := by unfold Fits at hFitS ⊢; omega
  have hFitsS8 : Fits (src + 8) 8 := by unfold Fits at hFitS ⊢; omega
  have hadd8 : addr dst + 8#64 = addr (dst + 8) := addr_add_nat dst 8 (by unfold Fits at hFitD; omega)
  obtain ⟨hlo, hhi⟩ := read128_lo_hi m0 src hFitS
  unfold Arm64.Memory.write128
  rw [hadd8, hlo, hhi]
  by_cases hj8 : j < 8
  · have hOut : ¬Within (dst + 8) 8 (addr (dst + j)) := by
      unfold Within
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hFitD; omega)]
      omega
    rw [read8_write64_outside _ _ hFitsD8 _ _ hOut,
      read8_write64_byte _ _ hFitsD0 _ j hj8,
      read64_extractLsb_byte _ _ hFitsS0 j hj8]
  · have hj' : j - 8 < 8 := by omega
    have hidxD : dst + j = (dst + 8) + (j - 8) := by omega
    have hidxS : src + j = (src + 8) + (j - 8) := by omega
    rw [hidxD, read8_write64_byte _ _ hFitsD8 _ (j - 8) hj',
      read64_extractLsb_byte _ _ hFitsS8 (j - 8) hj', ← hidxS]

private theorem codeAfterStore {e : Env} {p : Variant} (h : Image e p) {mem : Arm64.Memory} {out : Nat}
    (hf : Fits out 16) (v : BitVec 128) (apart : ∀ p, Within out 16 p → ¬image e p)
    (hc : e.prog.CodeLoaded mem) : e.prog.CodeLoaded (mem.write128 (addr out) v) := by
  rw [Program.CodeLoaded] at hc ⊢
  obtain ⟨hal, hfit, hcells⟩ := hc
  refine ⟨hal, hfit, fun i hi => ?_⟩
  obtain ⟨hread, hp, hl⟩ := hcells i hi
  have hsize : e.prog.code.length = 4 * (words p).size := by
    rw [h.prog, program, ofWords_code_length]
    cases p <;> decide
  have hbase : e.prog.base = e.base := by rw [h.prog, program]; rfl
  have hout : ¬Within out 16 (e.prog.base + addr i) := fun hw => by
    apply apart _ hw
    rw [hbase, hsize] at hfit
    have hi' : i < 4 * (words p).size := hsize ▸ hi
    unfold image Within
    rw [h.size, hbase, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨?_, ?_, ?_⟩
  · rwa [read8_write128_outside _ out hf v _ hout]
  · rwa [perm_write128]
  · exact isLazyFree_write128_false _ _ _ _ hl

local instance : Inhabited Event := ⟨⟨0, 0, [], none⟩⟩

private abbrev Fragment (e : Env) (s t : State) (ev : Event) : Prop :=
  ∀ f events, DWalk e.prog e.mkEvent 0 t f events → DWalk e.prog e.mkEvent 0 s f (ev :: events)

private theorem one {e : Env} {s t : State} {ev : Event} {i : Nat} {op : Instr}
    {p : Variant} (hi : Image e p) (enc : Enc p i op) (hc : e.prog.CodeLoaded s.mem) (hr : s.status = .Running)
    (hp : s.pc = pcAt e i) (noRet : isReturn op = false)
    (noCall : isCall op = false)
    (step : e.prog.evalInst op s = t)
    (observed : event op s = ev) : Fragment e s t ev := by
  intro f events walk
  have hw := dwalk_flat_step (prog := e.prog) (mkEv := e.mkEvent) (t := f) (evs := events)
    hr (fetch hi hc enc hp) noRet noCall
  rw [step, show e.mkEvent op s = ev by rw [hi.mkEvent, observed]] at hw
  exact hw walk

def quiet (e : Env) (i : Nat) : Event := ⟨pcAt e i, e.state.sp, [], none⟩



def writeLog (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i,e.state.sp,[⟨true,addr p,16⟩,⟨true,addr (p+16),16⟩],none⟩

private def Runs (e : Env) (m : Lantern.Reference.Memory) (a : Args) (s : State)
    (log : List Event) : Prop :=
  ∃ f, DWalk e.prog e.mkEvent 0 s f log ∧ machine.returned e f ∧
    Post m a (get f 0).toNat f.mem.read8

private theorem apartReg {k j : Nat} (lo : 18 ≤ k) (hi : k ≤ 30) (small : j < 18) :
    BitVec.ofNat 5 k ≠ BitVec.ofNat 5 j := by
  intro heq
  have h := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_ofNat] at h
  omega

def readLog (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i,e.state.sp,[⟨false,addr p,16⟩,⟨false,addr (p+16),16⟩],none⟩


private theorem pageStep (p : Program) (s : State) (pr : Variant) :
    p.evalInst (addBase pr) s =
      (put s 10 (get s 0 + addr (offset pr / 4096 * 4096))).advancePC := by
  cases pr <;> simp [Program.evalInst, execInstWithSvc, evalAddSub, State.writeReg,
    State.readReg, addWithCarry64_false_res] <;> rfl

private theorem writeVReg128_readReg64 (s : Arm64.State) (idx : BitVec 5) (v : BitVec 128) (r : Reg) :
    (s.writeVReg128 idx v).readReg64 r = s.readReg64 r := by
  cases r <;> rfl

private theorem writeVReg128_readVReg128_same (s : Arm64.State) (idx : BitVec 5) (v : BitVec 128) :
    (s.writeVReg128 idx v).readVReg128 idx = v := by
  simp [Arm64.State.readVReg128, Arm64.State.writeVReg128, VRegFile.read, VRegFile.write]

private theorem writeVReg128_readVReg128_diff (s : Arm64.State) (i j : BitVec 5) (v : BitVec 128)
    (hne : j ≠ i) :
    (s.writeVReg128 i v).readVReg128 j = s.readVReg128 j := by
  simp [Arm64.State.readVReg128, Arm64.State.writeVReg128, VRegFile.read, VRegFile.write, hne]

private structure Ready (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i pc : Nat) (s : State) : Prop where
  code : e.prog.CodeLoaded s.mem
  running : s.status = .Running
  pcEq : s.pc = pcAt e pc
  copied : Copied m a s.mem.read8 i
  sp : s.sp = e.state.sp
  fp : floatingState s = floatingState e.state
  base : get s 10 = addr (src a)
  out : get s 1 = addr a.out
  saved : ∀ k, 18 ≤ k → k ≤ 30 → get s k = get e.state k
  read : ∀ q, Within a.state a.stateBytes q → s.mem.canRead q 1 = true
  write : ∀ q, Writable a q → s.mem.canWrite q 1 = true



private theorem within16 {p n i j : Nat} (hf : Fits p n) (hk : i+16 ≤ n) (hj : j < 16) :
    Within p n (addr (p+i) + addr j) := by
  unfold Fits at hf
  unfold Within
  rw [← BitVec.ofNat_add, BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

private theorem fitsSrc {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a) :
    Fits (src a) (extent a) := by
  have := layout he
  have := he.stateFit
  unfold Fits src at *
  omega

private theorem copied16 {m : Lantern.Reference.Memory} {a : Args} {i : Nat}
    (he : Entry m a) (le : i+16 ≤ extent a)
    (b t : Arm64.Memory) (h : Copied m a b.read8 i) (old : ∀ q, ¬Writable a q → t.read8 q = m q) :
    Copied m a (b.write128 (addr (a.out+i)) (t.read128 (addr (src a+i)))).read8 (i+16) := by
  have hf := he.outFits
  have hg := fitsSrc he
  have hd : Fits (a.out+i) 16 := by unfold Fits at *;omega
  have hs : Fits (src a+i) 16 := by unfold Fits at *;omega
  constructor
  · intro q hq
    have no : ¬Within (a.out+i) 16 q := by unfold Writable Within at *;omega
    rw [read8_write128_outside _ _ hd _ _ no,h.frame q hq]
  · intro j hj
    by_cases lt : j < i
    · have no : ¬Within (a.out+i) 16 (addr (a.out+j)) := by
        unfold Fits at hf
        unfold Within
        rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
        omega
      rw [read8_write128_outside _ _ hd _ _ no,h.bytes j lt]
    · let k := j-i
      have hk : k < 16 := by unfold k;omega
      rw [show a.out+j = a.out+i+k by unfold k;omega,show src a+j = src a+i+k by unfold k;omega,
        read8_write128_read128 _ _ _ _ hd hs k hk]
      apply old
      apply disjoint he
      apply sourceWithin he
      unfold Fits at hg
      unfold Within
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      omega

private theorem pair {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {i pc : Nat} {s : State} (h : Ready e m a i pc s)
    (le : i+32 ≤ extent a) (enc : Enc a.version pc (takePair i))
    (enc' : Enc a.version (pc+1) (sendPair i)) :
    ∃ f, Ready e m a (i+32) (pc+2) f ∧ ∀ l, Runs e m a f l →
      Runs e m a s (readLog e pc (src a+i) :: writeLog e (pc+1) (a.out+i) :: l) := by
  have add16 (n : Nat) : addr n + 16#64 = addr (n+16) := (BitVec.ofNat_add ..).symm
  have read (k : Nat) (hk : k+16 ≤ extent a) : s.mem.canRead (addr (src a+k)) 16 = true :=
    canRead16_of_canRead1 _ _ (fun _ hj => h.read _ (sourceWithin he (within16 (fitsSrc he) hk hj)))
  have write (k : Nat) (hk : k+16 ≤ extent a) : s.mem.canWrite (addr (a.out+k)) 16 = true :=
    canWrite16_of_canWrite1 _ _ (fun _ hj => h.write _ (within16 he.outFits hk hj))
  have ptr : s.readReg64 (r 10) + addr i = addr (src a+i) := by
    change get s 10 + _ = _
    rw [h.base,← BitVec.ofNat_add]
  let v0 := s.mem.read128 (addr (src a+i))
  let v1 := s.mem.read128 (addr (src a+(i+16)))
  let t := ((s.writeVReg128 0 v0).writeVReg128 1 v1).advancePC
  have loadEv : Fragment e s t (readLog e pc (src a+i)) := by
    apply one ha.1 enc h.code h.running h.pcEq rfl rfl
    · have hs : checkAddrSPAligned s (.Offset (r 10) (addr i)) = true := rfl
      dsimp only [Program.evalInst, execInstWithSvc, takePair, evalAddrMode]
      simp only [hs, Bool.not_true, Bool.false_eq_true, ↓reduceIte,ptr, add16,Nat.add_assoc,
        read i (by omega), read (i+16) le, Bool.and_self, SimdMemSize.bytes]
      rfl
    · exact Event.mk.injEq .. |>.mpr ⟨h.pcEq,h.sp,by simp only [dataAccesses,takePair,evalAddrMode,ptr,add16,SimdMemSize.bytes],rfl⟩
  have unchanged (j : Nat) : get t j = get s j := by
    unfold Lantern.Proofs.ARM64.lantern_app_store_slot.get
    simp only [t,State.advancePC,State.setPC,State.readReg64,r,State.writeVReg128] <;> rfl
  have dest : t.readReg64 (r 1) + addr i = addr (a.out+i) := by
    change get t 1 + _ = _
    rw [unchanged,h.out,← BitVec.ofNat_add]
  have pc1 : t.pc = pcAt e (pc+1) := advancePcAt (s := (s.writeVReg128 0 v0).writeVReg128 1 v1) h.pcEq
  let mb := s.mem.write128 (addr (a.out+i)) v0
  let mc := mb.write128 (addr (a.out+(i+16))) v1
  let f := (t.setMem mc).advancePC
  have storeEv : Fragment e t f (writeLog e (pc+1) (a.out+i)) := by
    apply one (s := t) ha.1 enc' h.code h.running pc1 rfl rfl
    · have hs : checkAddrSPAligned t (.Offset (r 1) (addr i)) = true := rfl
      have h0 : t.readVReg128 0 = v0 := by
        change ((s.writeVReg128 0 v0).writeVReg128 1 v1).readVReg128 0 = _
        rw [writeVReg128_readVReg128_diff _ _ _ _ (by decide),writeVReg128_readVReg128_same]
      have h1 : t.readVReg128 1 = v1 := writeVReg128_readVReg128_same _ _ _
      dsimp only [Program.evalInst, execInstWithSvc, sendPair, evalAddrMode]
      simp only [hs, Bool.not_true, Bool.false_eq_true, ↓reduceIte,dest,add16,Nat.add_assoc,
        show t.mem = s.mem from rfl,write i (by omega),write (i+16) le,h0,h1,Bool.and_self,SimdMemSize.bytes]
      rfl
    · exact Event.mk.injEq .. |>.mpr ⟨pc1,h.sp,by simp only [dataAccesses,sendPair,evalAddrMode,dest,add16,SimdMemSize.bytes],rfl⟩
  have code (k : Nat) (hk : k+16 ≤ extent a) {b : Arm64.Memory} (hb : e.prog.CodeLoaded b) (v : BitVec 128) :
      e.prog.CodeLoaded (b.write128 (addr (a.out+k)) v) := by
    apply codeAfterStore ha.1 _ v _ hb
    · have := he.outFits;unfold Fits at *;omega
    · intro q hq
      apply ha.2.dataApart
      change Within a.out (extent a) q
      unfold Within at hq ⊢
      omega
  have perm (q) : mc.perm q = s.mem.perm q := by simp only [mc,mb,perm_write128]
  have lazy (q) : s.mem.isLazyFree q = false → mc.isLazyFree q = false :=
    fun hq => isLazyFree_write128_false _ _ _ _ (isLazyFree_write128_false _ _ _ _ hq)
  refine ⟨f,⟨code (i+16) le (code i (by omega) h.code v0) v1,h.running,
    advancePcAt (s := t.setMem mc) pc1,?_,h.sp,?_,(unchanged 10).trans h.base,
    (unchanged 1).trans h.out,fun j l u => (unchanged j).trans (h.saved j l u),
    fun q hq => canRead1_of_perm_lazy (perm q) (lazy q) (h.read q hq),
    fun q hq => canWrite1_of_perm (perm q) (h.write q hq)⟩,?_⟩
  · exact copied16 he (i := i+16) le mb s.mem
      (copied16 he (i := i) (by omega) s.mem s.mem h.copied h.copied.frame) h.copied.frame
  · apply Eq.trans _ h.fp
    refine Prod.ext (funext fun j => ?_) rfl
    change ((s.writeVReg128 0 v0).writeVReg128 1 v1).readVReg128 j.val = _
    have := j.property
    rw [writeVReg128_readVReg128_diff _ _ _ _ (by intro heq;rw [heq] at this; revert this;decide),
      writeVReg128_readVReg128_diff _ _ _ _ (by intro heq;rw [heq] at this; revert this;decide)]
    rfl
  · rintro l ⟨g,walk,ret,ok⟩
    exact ⟨g,loadEv _ _ (storeEv _ _ walk),ret,ok⟩

private theorem finish {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {c : State} {k : Nat} (run : c.status = .Running)
    (pc : c.pc = pcAt e k) (loaded2 : e.prog.CodeLoaded c.mem)
    (sp : c.sp = e.state.sp) (fp : floatingState c = floatingState e.state)
    (saved0 : ∀ j, 18 ≤ j → j ≤ 30 → get c j = get e.state j) (status : BitVec 16)
    (enc : Enc a.version k (movZ 0 status)) (lastOp : Enc a.version (k+1) retInst)
    (ok : Post m a (status.zeroExtend 64).toNat c.mem.read8) :
    Runs e m a c [quiet e k,quiet e (k+1)] := by
  let d := (put c 0 (status.zeroExtend 64)).advancePC
  let f := d.setPC (ret e)
  have pd : d.pc = pcAt e (k+1) := advancePcAt (s := put c 0 (status.zeroExtend 64)) pc
  have saved (k : Nat) (lo : 18 ≤ k) (up : k ≤ 30) : get d k = get e.state k := by
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18))]
    exact saved0 k lo up
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have fetched := fetch (s := d) ha.1 loaded2 lastOp pd
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) run
    fetched (by rfl) (by rw [last]; exact run)
  have obs : e.mkEvent retInst d = quiet e (k+1) := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,sp,rfl,rfl⟩
  rw [last,obs] at done

  have third : Fragment e c d (quiet e k) :=
    one (s := c) ha.1 enc loaded2 run pc rfl rfl
      (movZStep e.prog c 0 status) (Event.mk.injEq .. |>.mpr ⟨pc,sp,rfl,rfl⟩)
  refine ⟨f,third _ _ done,⟨⟨rfl,sp,?_,?_⟩,fp⟩,?_⟩
  · intro j lo up
    exact saved j (by omega) (by omega)
  · exact saved 18 (by decide) (by decide)
  · simp only [f,d,getPc,getNext,getPutSame _ 0 _ (by decide)]
    exact ok

def copyLog (e : Env) (a : Args) : Nat → Nat → List Event
  | i,0 => [quiet e (2+2*i),quiet e (2+2*i+1)]
  | i,n+1 => readLog e (2+2*i) (src a+32*i) :: writeLog e (2+2*i+1) (a.out+32*i) :: copyLog e a (i+1) n

def footprint (e : Env) (_m : Lantern.Reference.Memory) (a : Args) :=
  if a.version = .earlier then [quiet e 0,quiet e 1] else
    quiet e 0::quiet e 1::copyLog e a 0 (groups a.version)

private theorem schedule {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State}
    (he : Entry m a) (ha : admitted e m a) (valid : a.version ≠ .earlier)
    (n i : Nat) (hn : i+n = groups a.version)
    (h : Ready e m a (32*i) (2+2*i) s) : Runs e m a s (copyLog e a i n) := by
  induction n generalizing i s with
  | zero =>
    have eq : i = groups a.version := by omega
    subst i
    have hc := h.copied
    rw [total] at hc
    have enc := (endpoints _ valid).2.2
    exact finish (c := s) ha h.running h.pcEq h.code h.sp h.fp h.saved 0 enc.1 enc.2 (after valid hc)
  | succ n ih =>
    obtain ⟨a1,a2⟩ := decoded a.version ⟨i,by omega⟩
    have lim : 32*i+32 ≤ extent a := by unfold extent;rw [← total];omega
    obtain ⟨f,hf,st⟩ := pair he ha h lim a1 a2
    have next : Ready e m a (32*(i+1)) (2+2*(i+1)) f := by
      rw [Nat.mul_succ, Nat.mul_succ 2,← Nat.add_assoc];exact hf
    exact st _ (ih (i+1) (by omega) next)

private theorem lowStep (p : Program) (s : State) (pr : Variant) :
    p.evalInst (addLow pr) s =
      (put s 10 (get s 10 + addr (offset pr % 4096))).advancePC := by
  cases pr <;> simp [Program.evalInst, execInstWithSvc, evalAddSub, State.writeReg,
    State.readReg, addWithCarry64_false_res] <;> rfl

theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.state (footprint e m a) := by
  let s0 := e.state
  have pc : s0.pc = pcAt e 0 := by simpa [s0,pcAt,ha.1.offset] using ha.2.pc
  have base : get s0 0 = addr a.state := ha.2.argRegs 0 (by simp [argsList])
  have out : get s0 1 = addr a.out := ha.2.argRegs 1 (by simp [argsList])
  rw [footprint]
  by_cases valid : a.version = .earlier
  · rw [ite_eq_left valid]
    apply finish (c := s0) ha ha.2.running pc ha.2.loaded rfl rfl (fun _ _ _ => rfl) 66
    · rw [valid];decide
    · rw [valid];decide
    · change Post m a 66 e.state.mem.read8
      rw [show e.state.mem.read8 = m from funext ha.2.memory]
      exact early valid
  rw [ite_eq_right valid]
  have ops := endpoints _ valid
  let s1 := (put s0 10 (get s0 0 + addr (offset a.version / 4096 * 4096))).advancePC
  have first : Fragment e s0 s1 (quiet e 0) :=
    one (s := s0) ha.1 ops.1 ha.2.loaded ha.2.running pc rfl rfl
      (pageStep _ _ a.version) (Event.mk.injEq .. |>.mpr ⟨pc,rfl,rfl,rfl⟩)
  let s2 := (put s1 10 (get s1 10 + addr (offset a.version % 4096))).advancePC
  have pc1 : s1.pc = pcAt e 1 := advancePcAt (s := put s0 10 _) pc
  have second : Fragment e s1 s2 (quiet e 1) :=
    one (s := s1) ha.1 ops.2.1 ha.2.loaded ha.2.running pc1 rfl rfl
      (lowStep _ _ a.version) (Event.mk.injEq .. |>.mpr ⟨pc1,rfl,rfl,rfl⟩)
  have H0 : Ready e m a 0 2 s2 := by
    refine ⟨ha.2.loaded,ha.2.running,advancePcAt (s := put s1 10 _) pc1,?_,rfl,rfl,?_,?_,?_,
      ha.2.readPerm,fun q h => (ha.2.writePerm q h).2⟩
    · change Copied m a e.state.mem.read8 0
      rw [show e.state.mem.read8 = m from funext ha.2.memory]
      exact start m a
    · simp (config := {decide := true}) only [s2,s1,getNext,getPutSame,base,← BitVec.ofNat_add]
      unfold src
      rw [Nat.add_assoc,show offset a.version / 4096 * 4096 + offset a.version % 4096 = offset a.version by omega]
    · simp (config := {decide := true}) only [s2,s1,getNext,getPutOther,out]
    · intro k l u
      simp only [s2,s1,getNext,getPutOther _ _ _ _ (apartReg l u (by decide : 10 < 18))]
      rfl
  obtain ⟨f,walk,abi,ok⟩ := schedule he ha valid _ 0 (Nat.zero_add _) H0
  exact ⟨f,first _ _ (second _ _ walk),abi,ok⟩

private structure Safe (e : Env) (a : Args) (l : List Event) (fuel : Nat) : Prop where
  sp : ∀ ev ∈ l, ev.low = e.state.sp
  silent : calls e l = []
  accesses : ∀ x ∈ l.flatMap Event.accesses,
    ∃ d, d+16 ≤ extent a ∧ (x = ⟨false,addr (src a+d),16⟩ ∨ x = ⟨true,addr (a.out+d),16⟩)
  steps : l.length ≤ fuel

private theorem safeCopy (e : Env) (a : Args) (i n : Nat) (h : i+n = groups a.version) :
    Safe e a (copyLog e a i n) (2*n+2) := by
  induction n generalizing i with
  | zero =>
    rw [copyLog]
    exact ⟨by simp [quiet],rfl,by simp [quiet],by simp⟩
  | succ n ih =>
    have t := ih (i+1) (by omega)
    rw [copyLog]
    refine ⟨?_,t.silent,?_,?_⟩
    · intro v hv
      simp only [List.mem_cons] at hv
      rcases hv with rfl|rfl|hv
      · rfl
      · rfl
      · exact t.sp _ hv
    · intro x hx
      simp only [List.flatMap_cons,readLog,writeLog,List.cons_append,List.nil_append,List.mem_cons] at hx
      rcases hx with hx|hx|hx|hx|hx
      · exact ⟨32*i,by unfold extent;rw [← total];omega,.inl hx⟩
      · refine ⟨32*i+16,by unfold extent;rw [← total];omega,.inl ?_⟩
        simpa only [Nat.add_assoc] using hx
      · exact ⟨32*i,by unfold extent;rw [← total];omega,.inr hx⟩
      · refine ⟨32*i+16,by unfold extent;rw [← total];omega,.inr ?_⟩
        simpa only [Nat.add_assoc] using hx
      · exact t.accesses _ hx
    · simp only [List.length_cons]
      have := t.steps
      omega

private theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (_he : Entry m a) :
    Safe e a (footprint e m a) (stepBound m a) := by
  rw [footprint]
  split
  · exact ⟨by simp [quiet],rfl,by simp [quiet],by simp [stepBound]⟩
  have t := safeCopy e a 0 _ (Nat.zero_add _)
  refine ⟨?_,t.silent,t.accesses,?_⟩
  · intro v hv
    simp only [List.mem_cons] at hv
    rcases hv with rfl|rfl|hv
    · rfl
    · rfl
    · exact t.sp _ hv
  · simp only [List.length_cons,stepBound]
    have := t.steps
    have h : groups a.version ≤ 16 := by cases a.version <;> decide
    omega

private theorem access {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    {l : List Event} (hs : Safe e a l (stepBound m a))
    (w : Bool) (q : Lantern.Reference.Address) (h : q ∈ dataBytes e w l) :
    if w then contract.writable m a q else contract.readable m a q := by
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  rw [← beq_iff_eq.mp hw]
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  have hf : Fits (src a) (extent a) := by
    have := he.stateFit
    have := layout he
    unfold Fits src at *
    omega
  obtain ⟨d,hd,hx⟩ := hs.accesses _ hx
  rcases hx with rfl|rfl
  · exact sourceWithin he (within16 hf hd (List.mem_range.mp hj))
  · exact within16 he.outFits hd (List.mem_range.mp hj)

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a he ha
  have hs := safety e m a he
  have runOK := execution e m a he ha
  generalize footprint e m a = l at hs runOK
  obtain ⟨t,walk,retOk,out,frame⟩ := runOK
  refine ⟨⟨t, project e t l, l, walk, rfl⟩, ?_⟩
  intro f run ex
  obtain ⟨trace, hw, rfl⟩ := ex
  obtain ⟨rfl,rfl⟩ := DWalk.unique hw walk
  refine ⟨⟨out, fun q hq => Or.inl (access (e := e) he hs true q hq),
    fun q hq => Or.inl (access (e := e) he hs false q hq), fun q hq _ _ => frame q hq,
    fun bad p _ => congrFun (onFailure out bad) p, fun _ => rfl, ?_, ?_, hs.steps, rfl⟩, retOk⟩
  · intro c hc
    change c ∈ calls e trace at hc
    rw [hs.silent] at hc
    exact (List.not_mem_nil hc).elim
  · exact Nat.le_of_eq (stackUse_eq_zero_of_sp e _ hs.sp)


private theorem sameLog {e₁ e₂ : Env} {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (_he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (_hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    footprint e₁ m₁ a = footprint e₂ m₂ a := by
  have eq (i n : Nat) : copyLog e₁ a i n = copyLog e₂ a i n := by
    induction n generalizing i with
    | zero => simp only [copyLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.1]
    | succ n ih => simp only [copyLog,ih,readLog,writeLog,pcAt,hp.1,hp.2.2.2.2.2.1]
  simp only [footprint,eq,readLog,writeLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.1]

theorem publicTrace : contract.PublicTrace (machine) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ run₁ run₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]

  have same := sameLog he₁ hp hm
  have hs := (safety e₁ m₁ a he₁).silent
  have ht := (safety e₂ m₂ a he₂).silent
  generalize footprint e₁ m₁ a = l at hs same ⊢
  generalize footprint e₂ m₂ a = t at ht same ⊢
  have hd (w : Bool) : dataBytes e₁ w l = dataBytes e₂ w t := by
    simp only [same,dataBytes,stack,image,hp.1,hp.2.1,hp.2.2.2.1,hp.2.2.2.2.2.1]
  exact ⟨hd false,hd true,hs.trans ht.symm,
    rfl,congrArg List.length same⟩

def controlExecution (e : Env) (f : State) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ trace, DWalk e.prog e.mkEvent 0 e.state f trace ∧ pcs = trace.map Event.pc

abbrev ControlTrace := Lantern.Reference.NodeProposerLookahead.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  exact congrArg (List.map Event.pc) (sameLog he₁ hp hm)

private def sampleArgs : Args := ⟨.minimalG, 0x2000038, 0x2100000, 0x2978⟩
private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase (words .minimalG).toList
private def sampleData (_p : Lantern.Reference.Address) : BitVec 8 := 0
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 48 then
    some (some Perm.rx, (sampleProg).code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := (RegFile.empty.write 0 (addr sampleArgs.state)).write 1 (addr sampleArgs.out)
    mem := (sampleMem)
    status := .Running
  }
  prog := (sampleProg)
  base := sampleBase
  textBytes := 48
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 48 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 48),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 48 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 48 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 48))]
  simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc]
  exact ⟨rfl, rfl⟩

theorem nonVacuity : ∃ e m a, contract.entry m a ∧ (machine).admissible e m a := by
  refine ⟨(sampleEnv), (sampleMem).read8, sampleArgs, ?_, ?_⟩
  · change Entry (sampleMem).read8 sampleArgs
    constructor
    all_goals first
      | (unfold Fits; decide)
      | (unfold Apart; decide)
      | (decide +kernel)
  · refine ⟨⟨rfl, rfl, rfl, rfl⟩,
      { loaded := (sampleLoaded)
        placed := by decide
        running := rfl
        pc := rfl
        memory := fun _ => rfl
        argCount := by decide
        argRegs := ?_
        argFit := by decide
        spAligned := by decide
        stackBytes := rfl
        stackRoom := by decide
        stackApart := ?_
        dataApart := ?_
        stackPerm := ?_
        readPerm := ?_
        writePerm := ?_ }⟩
    · intro i hi
      match i with
      | 0 | 1 => rfl
      | _ + 2 => change _ < 2 at hi; omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq h
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 128 at hq
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 48 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change 0x2000038 ≤ q.toNat ∧ q.toNat < 0x2000038 + 0x2978 at hq
      exact ((samplePerm) q (by omega)).1
    · intro q hq
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 128 at hq
      exact (samplePerm) q (by omega)

end Lantern.ARM64.NodeProposerLookahead
