import LanternModels.ARM64.lantern_merkle_addImage
import LanternProofs.ARM64.lantern_sha256_short.Equal

/-!
The Phase0 short SHA wrapper precedes the caller. ARM64 BL adds a signed
26-bit word displacement to the address of the BL instruction itself.
-/
noncomputable section

namespace Lantern.Proofs.ARM64.lantern_merkle_add

open Arm64
open Lantern.Proofs.ARM64.Contract
open Lantern.Models.ARM64.lantern_merkle_add

def caller (e : Contract.Env) : BitVec 64 :=
  e.base + BitVec.ofNat 64 e.entryOffset

def shortDisp (e : Contract.Env) : BitVec 64 :=
  e.base - (caller e + 120#64)

def shortImm (e : Contract.Env) : BitVec 26 :=
  (shortDisp e).extractLsb' 2 26

private def blWord (imm : BitVec 26) : BitVec 32 :=
  0x25#6 ++ imm

private theorem beq_false_of_bit {a b : BitVec 32} (i : Nat)
    (h : a.getLsbD i ≠ b.getLsbD i) : (a == b) = false := by
  cases heq : a == b
  · rfl
  · obtain rfl := beq_iff_eq.mp heq
    exact False.elim (h rfl)

private theorem decodeBl (imm : BitVec 26) :
    decode (blWord imm) = some (.bl ((imm.signExtend 64) <<< 2)) := by
  let w := blWord imm
  change decode w = _
  have hPrefix (i : Nat) (hi : 26 ≤ i) : w.getLsbD i = (0x25#6).getLsbD (i - 26) := by
    simp only [w, blWord, BitVec.getLsbD_append, Nat.not_lt.mpr hi, ↓reduceIte]
  have h0 : (w == 0xd503201f#32) = false := by
    apply beq_false_of_bit 30
    rw [hPrefix 30 (by decide)]
    decide
  have h1 : ((w &&& 0xffe0001f#32) == 0xd4000001#32) = false := by
    apply beq_false_of_bit 30
    rw [BitVec.getLsbD_and, hPrefix 30 (by decide)]
    decide
  have h2 : ((w &&& 0xffe0001f#32) == 0xd4200000#32) = false := by
    apply beq_false_of_bit 30
    rw [BitVec.getLsbD_and, hPrefix 30 (by decide)]
    decide
  have h3 : ((w &&& 0xfffff01f#32) == 0xd503201f#32) = false := by
    apply beq_false_of_bit 30
    rw [BitVec.getLsbD_and, hPrefix 30 (by decide)]
    decide
  have h4 : ((w &&& 0xffff0000#32) == 0#32) = false := by
    apply beq_false_of_bit 31
    rw [BitVec.getLsbD_and, hPrefix 31 (by decide)]
    decide
  have h5 : ((w &&& 0xffffffe0#32) == 0xd50b7420#32) = false := by
    apply beq_false_of_bit 30
    rw [BitVec.getLsbD_and, hPrefix 30 (by decide)]
    decide
  have h6 : ((w &&& 0x1f000000#32) == 0x10000000#32) = false := by
    apply beq_false_of_bit 26
    rw [BitVec.getLsbD_and, hPrefix 26 (by decide)]
    decide
  have h7 : ((w &&& 0x1f800000#32) == 0x11000000#32) = false := by
    apply beq_false_of_bit 26
    rw [BitVec.getLsbD_and, hPrefix 26 (by decide)]
    decide
  have h8 : ((w &&& 0x1f800000#32) == 0x12000000#32) = false := by
    apply beq_false_of_bit 26
    rw [BitVec.getLsbD_and, hPrefix 26 (by decide)]
    decide
  have h9 : ((w &&& 0x1f800000#32) == 0x12800000#32) = false := by
    apply beq_false_of_bit 26
    rw [BitVec.getLsbD_and, hPrefix 26 (by decide)]
    decide
  have h10 : ((w &&& 0x1f800000#32) == 0x13000000#32) = false := by
    apply beq_false_of_bit 26
    rw [BitVec.getLsbD_and, hPrefix 26 (by decide)]
    decide
  have h11 : ((w &&& 0x7f800000#32) == 0x13800000#32) = false := by
    apply beq_false_of_bit 26
    rw [BitVec.getLsbD_and, hPrefix 26 (by decide)]
    decide
  have h12 : ((w &&& 0x7c000000#32) == 0x14000000#32) = true := by
    change (((0x25#6 ++ imm) &&& (0x1f#6 ++ 0#26)) == 0x14000000#32) = true
    rw [BitVec.and_append, BitVec.and_zero]
    decide
  have h13 : w.getLsbD 31 = true := hPrefix 31 (by decide)
  have h14 : w.extractLsb' 0 26 = imm := BitVec.extractLsb'_append_eq_right
  unfold decode
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
    Bool.false_eq_true, Bool.false_and, ↓reduceIte]

def linkedWords (imm : BitVec 26) : List (BitVec 32) :=
  words0.toList.take 30 ++ [blWord imm] ++ words0.toList.drop 31

def linkedArr (imm : BitVec 26) : Array (BitVec 32) := (linkedWords imm).toArray

theorem linkedArr_size (imm : BitVec 26) : (linkedArr imm).size = 57 := rfl

theorem decodeCall (imm : BitVec 26) :
    decode (linkedArr imm)[30]! = some (.bl ((imm.signExtend 64) <<< 2)) := by
  change decode (blWord imm) = _
  exact decodeBl imm

def linkedProg (e : Contract.Env) : Arm64.Program :=
  Arm64.Program.ofWords (caller e) (linkedWords (shortImm e)) [] Arm64.noSyscalls

def shortProg (e : Contract.Env) : Arm64.Program :=
  Arm64.Program.ofWords e.base (lantern_sha256_short.linkedWords (lantern_sha256_short.shaOffset e))
    [] Arm64.noSyscalls

structure HasLinkedCode (e : Contract.Env) : Prop where
  callerAfterShort : 84 ≤ e.entryOffset
  cryptoAfterCaller : e.entryOffset + 228 + 896 ≤ e.textBytes
  shortSigned : (shortImm e).signExtend 64 <<< 2 = shortDisp e
  shortName : e.calleeName e.base = "lantern_sha256_short"
  cryptoName : e.calleeName (lantern_sha256_short.shaAddress e) = "crypto_sha256"
  shortLoaded : (shortProg e).CodeLoaded e.state.mem
  cryptoLoaded : (Crypto.ARM64.Imported.program (lantern_sha256_short.shaAddress e)).CodeLoaded e.state.mem
  cryptoDecode : decode (lantern_sha256_short.linkedArr (lantern_sha256_short.shaOffset e))[17]! =
    some (.bl (BitVec.ofNat 64 (lantern_sha256_short.shaOffset e - 68)))
  program : e.prog = linkedProg e
  event : e.mkEvent = lantern_sha256_short.mkEvent

theorem shortTarget {e : Contract.Env} (h : HasLinkedCode e) :
    caller e + 120#64 + ((shortImm e).signExtend 64 <<< 2) = e.base := by
  rw [h.shortSigned]
  unfold shortDisp
  bv_omega

/-- Fetch a decoded word directly from the linked executable memory. -/
theorem fetchCaller {e : Contract.Env} (h : HasLinkedCode e) (s : Arm64.State)
    (loaded : e.prog.CodeLoaded s.mem) (i : Fin 57) :
    e.prog.fetchMem s.mem (caller e + BitVec.ofNat 64 (4 * i.val)) =
      decode (linkedArr (shortImm e))[i.val]! := by
  let words := linkedArr (shortImm e)
  have wi : i.val < words.size := by rw [linkedArr_size]; exact i.isLt
  have loaded' : (Arm64.Program.ofWords (caller e) words.toList).CodeLoaded s.mem := by
    rw [h.program] at loaded
    simpa only [linkedProg, words, linkedArr, List.toList_toArray, Arm64.Program.CodeLoaded,
      Arm64.Program.ofWords] using loaded
  have fetched := Lantern.Proofs.ARM64.Helpers.fetch_word_at (caller e) words s.mem loaded' ⟨i.val, wi⟩
  rw [h.program]
  change (Arm64.Program.ofWords (caller e) words.toList).fetchMem s.mem _ = decode words[i.val]!
  rw [fetched, getElem!_pos words i.val wi]

/-- The actual BL transfers control backward and saves the next caller PC in LR. -/
theorem stepCall {e : Contract.Env} (h : HasLinkedCode e) (s : Arm64.State)
    (loaded : e.prog.CodeLoaded s.mem) (pc : s.pc = caller e + 120#64) :
    let inst := Instr.bl ((shortImm e).signExtend 64 <<< 2)
    e.prog.fetchMem s.mem s.pc = some inst ∧
    e.prog.evalInst inst s = (s.writeReg64 (.gpr 30#5) (caller e + 124#64)).setPC e.base := by
  dsimp only
  constructor
  · rw [pc]
    have fetched := fetchCaller h s loaded ⟨30, by decide⟩
    change _ = decode (linkedArr (shortImm e))[30]! at fetched
    rw [decodeCall] at fetched
    exact fetched
  · rw [h.program]
    change (s.writeReg64 (.gpr 30#5) (s.pc + 4#64)).setPC
      (s.pc + ((shortImm e).signExtend 64 <<< 2)) = _
    rw [pc, shortTarget h, BitVec.add_assoc]
    rfl


def shortEnv (e : Contract.Env) (s : Arm64.State) : Contract.Env :=
  { e with state := s, entryOffset := 0, stackBytes := 560, prog := shortProg e }

theorem HasLinkedCode.toShort {e : Contract.Env} {s : Arm64.State} (h : HasLinkedCode e)
    (loaded : (Crypto.ARM64.Imported.program (lantern_sha256_short.shaAddress e)).CodeLoaded s.mem) :
    lantern_sha256_short.fixEnv (shortEnv e s) := by
  have hOrder := h.cryptoAfterCaller
  refine ⟨?_, rfl, h.event, rfl, h.cryptoName, loaded, h.cryptoDecode⟩
  change 84 ≤ e.textBytes - 896
  omega

def shortArgs (sp : BitVec 64) : Lantern.Reference.Sha256Short.Args :=
  ⟨sp.toNat + 96, sp.toNat + 192, sp.toNat + 160⟩

theorem shortEntry (sp : BitVec 64) (m : Lantern.Reference.Memory)
    (aligned : sp.toNat % 8 = 0)
    (fit : sp.toNat + 200 ≤ 2 ^ 64)
    (length : Lantern.Reference.u64At m (sp.toNat + 192) = 64) :
    Lantern.Reference.Sha256Short.entry m (shortArgs sp) := by
  unfold Lantern.Reference.Sha256Short.entry
  dsimp only [shortArgs, Lantern.Reference.Sha256Short.Args.byteCount]
  rw [length]
  unfold Lantern.Reference.Fits Lantern.Reference.Apart
  omega

/-- Fetches and steps of the short wrapper continue in the linked caller.
Both hook-free programs fetch the same instructions from executable memory. -/
theorem liftShort {e : Contract.Env} (h : HasLinkedCode e)
    {d : Nat} {s f : Arm64.State} {events : List Event}
    (run : DWalk (shortProg e) e.mkEvent d s f events) :
    DWalk e.prog e.mkEvent d s f events := by
  have fetchEq (mem : Arm64.Memory) (pc : BitVec 64) :
      e.prog.fetchMem mem pc = (shortProg e).fetchMem mem pc := by
    rw [h.program]
    rfl
  have evalEq (inst : Instr) (state : Arm64.State) :
      e.prog.evalInst inst state = (shortProg e).evalInst inst state := by
    rw [h.program]
    rfl
  induction run with
  | @last start i running fetched isret alive =>
    rw [← evalEq] at alive ⊢
    exact .last running (by rwa [fetchEq]) isret alive
  | @step depth start finish i rest running fetched inner tail ih =>
    rw [← evalEq] at ih
    exact .step running (by rwa [fetchEq]) inner ih

theorem runShort {e : Contract.Env} (h : HasLinkedCode e) (s : Arm64.State)
    (m : Lantern.Reference.Memory) (a : Lantern.Reference.Sha256Short.Args)
    (entry : Lantern.Reference.Sha256Short.entry m a)
    (loaded : (Crypto.ARM64.Imported.program (lantern_sha256_short.shaAddress e)).CodeLoaded s.mem)
    (adm : Admissible (Lantern.Reference.Sha256Short.argsList a) 560
      (Lantern.Reference.Sha256Short.spec.readable m a)
      (Lantern.Reference.Sha256Short.spec.writable m a) (shortEnv e s) m) :
    ∃ (f : Arm64.State) (events : List Event),
      DWalk e.prog e.mkEvent 0 s f events ∧
      Lantern.Reference.Sha256Short.spec.Guarantees .arm64 lantern_sha256_short.stepBound
        (stack (shortEnv e s)) m a (project (shortEnv e s) f events) ∧
      Returned (shortEnv e s) f := by
  have hAdm : lantern_sha256_short.machine.admissible (shortEnv e s) m a :=
    ⟨h.toShort loaded, adm⟩
  obtain ⟨⟨f, run, events, walked, hProj⟩, guarantees⟩ :=
    lantern_sha256_short.equal (shortEnv e s) m a entry hAdm
  have hPost := guarantees f run ⟨events, walked, hProj⟩
  rw [hProj] at hPost
  exact ⟨f, events, liftShort h walked, hPost.1, hPost.2⟩


private theorem codeLoaded_of_mem_eq {prog : Arm64.Program} {m1 m2 : Arm64.Memory}
    (hcl : prog.CodeLoaded m1)
    (heq : ∀ i, i < prog.code.length →
      m2.cells (prog.base + BitVec.ofNat 64 i) = m1.cells (prog.base + BitVec.ofNat 64 i)) :
    prog.CodeLoaded m2 := by
  rw [Arm64.Program.CodeLoaded] at hcl ⊢
  obtain ⟨hal, hfit, hbytes⟩ := hcl
  refine ⟨hal, hfit, fun i hi => ?_⟩
  have hc := heq i hi
  have h8 : m2.read8 (prog.base + BitVec.ofNat 64 i) = m1.read8 (prog.base + BitVec.ofNat 64 i) := by
    simp [Arm64.Memory.read8, hc]
  have hp : m2.perm (prog.base + BitVec.ofNat 64 i) = m1.perm (prog.base + BitVec.ofNat 64 i) := by
    simp [Arm64.Memory.perm, hc]
  have hl : m2.isLazyFree (prog.base + BitVec.ofNat 64 i) = m1.isLazyFree (prog.base + BitVec.ofNat 64 i) := by
    simp [Arm64.Memory.isLazyFree, hc]
  rw [h8, hp, hl]; exact hbytes i hi

/-- Writes outside the executable image preserve all three relocated bodies. -/
theorem preserveLoaded {e : Contract.Env} (h : HasLinkedCode e)
    (placed : e.base.toNat + e.textBytes ≤ 2 ^ 64) {m0 m1 : Arm64.Memory}
    (unchanged : ∀ p, image e p → m1.cells p = m0.cells p)
    (cl : e.prog.CodeLoaded m0) (sl : (shortProg e).CodeLoaded m0)
    (cr : (Crypto.ARM64.Imported.program (lantern_sha256_short.shaAddress e)).CodeLoaded m0) :
    e.prog.CodeLoaded m1 ∧ (shortProg e).CodeLoaded m1 ∧
      (Crypto.ARM64.Imported.program (lantern_sha256_short.shaAddress e)).CodeLoaded m1 := by
  have preserve (p : Arm64.Program) (o : Nat)
      (base : p.base = e.base + BitVec.ofNat 64 o)
      (bound : o + p.code.length ≤ e.textBytes) (loaded : p.CodeLoaded m0) :
      p.CodeLoaded m1 := by
    apply codeLoaded_of_mem_eq loaded
    intro i hi
    rw [base, BitVec.add_assoc, ← BitVec.ofNat_add]
    apply unchanged
    unfold image Lantern.Reference.Within
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : o + i < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : e.base.toNat + (o + i) < 2 ^ 64)]
    omega
  have hOrder := h.cryptoAfterCaller
  refine ⟨preserve e.prog e.entryOffset ?_ ?_ cl, preserve (shortProg e) 0 ?_ ?_ sl,
    preserve _ (e.textBytes - 896) rfl ?_ cr⟩
  · rw [h.program]; rfl
  · rw [h.program, linkedProg]
    change e.entryOffset + 228 ≤ e.textBytes
    omega
  · simp [shortProg, Arm64.Program.ofWords]
  · change 0 + ((Arm64.Program.ofWords e.base
      (lantern_sha256_short.linkedWords (lantern_sha256_short.shaOffset e))).code.length) ≤ e.textBytes
    rw [Lantern.Proofs.ARM64.Helpers.ofWords_code_length,
      lantern_sha256_short.linkedWords_length]
    omega
  · rw [Crypto.ARM64.Imported.program_code_length]
    omega

end Lantern.Proofs.ARM64.lantern_merkle_add
