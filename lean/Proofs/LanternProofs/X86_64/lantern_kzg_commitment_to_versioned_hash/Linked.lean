import LanternModels.X86_64.lantern_kzg_commitment_to_versioned_hashImage
import LanternProofs.X86_64.lantern_sha256_short.Equal
import X86.Theorems

/-!
Exact KZG versioned hash instruction image and its position-dependent signed call.
The short SHA wrapper precedes the KZG body within the same fork.
The two local bodies and pinned scalar SHA image occupy disjoint ranges.
-/
namespace Lantern.Proofs.X86_64.lantern_kzg_commitment_to_versioned_hash

open X86
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_kzg_commitment_to_versioned_hash
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.CryptoCall

private abbrev i00 : Instr := ⟨.bin .sub .q (.reg .rsp) (.imm 24#64), 4⟩
private abbrev i04 : Instr := ⟨.mov .q (.mem { base := some .rsp }) (.reg .rsi), 4⟩
private abbrev i08 : Instr := ⟨.mov .q (.reg .rdx) (.reg .rsi), 3⟩
private abbrev iLength : Instr :=
  ⟨.mov .q (.mem { base := some .rsp, disp := 8#64 }) (.imm 48#64), 9⟩
private abbrev i14 : Instr := ⟨.lea .q .rsi { base := some .rsp, disp := 8#64 }, 5⟩
private abbrev i19 (disp : Val) : Instr := ⟨.call (.rel disp), 5⟩
private abbrev i1e : Instr := ⟨.mov .q (.reg .rsi) (.mem { base := some .rsp }), 4⟩
private abbrev i22 : Instr := ⟨.mov .b (.mem { base := some .rsi }) (.imm 1#64), 3⟩
private abbrev iStatus : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private abbrev i27 : Instr := ⟨.bin .add .q (.reg .rsp) (.imm 24#64), 4⟩
private abbrev i2b : Instr := ⟨.ret, 1⟩

def instrAt (disp : Val) : Nat → Option Instr
  | 0x00 => some i00
  | 0x04 => some i04
  | 0x08 => some i08
  | 0x0b => some iLength
  | 0x14 => some i14
  | 0x19 => some (i19 disp)
  | 0x1e => some i1e
  | 0x22 => some i22
  | 0x25 => some iStatus
  | 0x27 => some i27
  | 0x2b => some i2b
  | _ => none

/-- Patch the four displacement bytes of the signed CALL rel32. -/
def linkedBytes (disp : Val) : ByteArray :=
  ByteArray.mk (Array.ofFn (n := 44) fun k : Fin 44 =>
    if k.val = 0x1a then UInt8.ofNat disp.toNat
    else if k.val = 0x1b then UInt8.ofNat (disp.toNat >>> 8)
    else if k.val = 0x1c then UInt8.ofNat (disp.toNat >>> 16)
    else if k.val = 0x1d then UInt8.ofNat (disp.toNat >>> 24)
    else bytes0[k.val]!)

theorem linkedBytes_size (disp : Val) : (linkedBytes disp).size = 44 :=
  Array.size_ofFn

def caller (e : Env) : Val := e.base + BitVec.ofNat 64 e.entryOffset

def crypto (e : Env) : Val := e.base + BitVec.ofNat 64 (e.textSize - 1200)

/-- The x86 CALL displacement is relative to the next instruction. -/
def shortDisp (e : Env) : Val := e.base - (caller e + 0x1e#64)

def cryptoDisp (e : Env) : Val := crypto e - (e.base + 59#64)

def shortFetch (e : Env) : Cpu → Option Instr :=
  fetchWithSha
    (fetchAt (lantern_sha256_short.linkedBytes (cryptoDisp e))
      (lantern_sha256_short.instrAt (cryptoDisp e)) e.base)
    (crypto e)

def linkedFetch (e : Env) (s : Cpu) : Option Instr :=
  (shortFetch e s).or (fetchAt (linkedBytes (shortDisp e)) (instrAt (shortDisp e)) (caller e) s)

structure HasLinkedCode (e : Env) : Prop where
  placed : e.base.toNat + e.textSize ≤ 2 ^ 64
  callerAfterShort : 69 ≤ e.entryOffset
  cryptoAfterCaller : e.entryOffset + 44 + 1200 ≤ e.textSize
  shortSigned : shortDisp e = ((shortDisp e).setWidth 32).signExtend 64
  cryptoSigned : cryptoDisp e = ((cryptoDisp e).setWidth 32).signExtend 64
  shortName : e.calleeName e.base = "lantern_sha256_short"
  cryptoName : e.calleeName (crypto e) = "crypto_sha256"
  cryptoCanonical : ∀ p, (Crypto.X86_64.imageRegion (crypto e)).Contains p → canonical p = true
  fetch : e.fetch = linkedFetch e
  loaded : e.loaded = (fun mem =>
    bytesLoaded (lantern_sha256_short.linkedBytes (cryptoDisp e)) e.base mem ∧
    bytesLoaded (linkedBytes (shortDisp e)) (caller e) mem ∧
    Crypto.X86_64.ImageLoaded (crypto e) mem)

theorem shortTarget (e : Env) : caller e + 0x1e#64 + shortDisp e = e.base := by
  unfold shortDisp
  bv_omega

theorem cryptoTarget (e : Env) : e.base + 59#64 + cryptoDisp e = crypto e := by
  unfold cryptoDisp
  bv_omega

/-- A run in the verified short SHA fetch remains a run in the linked caller. -/
theorem liftShort {e : Env} (h : HasLinkedCode e)
    {s f : Cpu} {tr : List (Val × Instr)} (run : Run (shortFetch e) s tr f) :
    Run e.fetch s tr f := by
  rw [h.fetch]
  induction run with
  | nil s => exact .nil s
  | step live fetched _ ih =>
    exact .step live (by simp [linkedFetch, fetched]) ih

/-- The wrapper uses only its own and the pinned crypto code ranges. -/
def shortEnv (e : Env) (s : Cpu) : Env :=
  { e with
    cpu := s
    entryOffset := 0
    bound := 656
    valid := True
    fetch := shortFetch e
    loaded := fun mem =>
      bytesLoaded (lantern_sha256_short.linkedBytes (cryptoDisp e)) e.base mem ∧
      Crypto.X86_64.ImageLoaded (crypto e) mem }

private theorem toNat_add_of_fit (base : Val) (off : Nat)
    (h : base.toNat + off < 2 ^ 64) :
    (base + BitVec.ofNat 64 off).toNat = base.toNat + off := by
  have hOff : off < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hOff, Nat.mod_eq_of_lt h]

private theorem crypto_size : Crypto.X86_64.image.size = 1200 := by decide +kernel

theorem HasLinkedCode.toShort {e : Env} (h : HasLinkedCode e) (s : Cpu) :
    lantern_sha256_short.HasImage (shortEnv e s) := by
  have hText := h.placed
  have hOrder := h.cryptoAfterCaller
  have hBefore := h.callerAfterShort
  have hCryptoNat : (crypto e).toNat = e.base.toNat + (e.textSize - 1200) :=
    toNat_add_of_fit _ _ (by omega)
  refine ⟨rfl, rfl, hText, crypto e, h.cryptoName, ?_, ?_, h.cryptoCanonical,
    h.cryptoSigned, rfl, rfl⟩
  · change e.base.toNat + 69 ≤ (crypto e).toNat
    omega
  · change (crypto e).toNat + Crypto.X86_64.image.size ≤ e.base.toNat + e.textSize
    rw [crypto_size]
    omega

/-- A caller address cannot fetch from the disjoint short SHA or crypto body. -/
theorem shortFetchAbsent {e : Env} (h : HasLinkedCode e) (s : Cpu) (off : Nat)
    (pc : s.rip = caller e + BitVec.ofNat 64 off) (extent : off < 44) :
    shortFetch e s = none := by
  have hText := h.placed
  have hOrder := h.cryptoAfterCaller
  have hBefore := h.callerAfterShort
  have hpc : s.rip = e.base + BitVec.ofNat 64 (e.entryOffset + off) := by
    rw [pc, caller, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hpcNat : s.rip.toNat = e.base.toNat + (e.entryOffset + off) := by
    rw [hpc, toNat_add_of_fit _ _ (by omega)]
  have hShortOff : (s.rip - e.base).toNat = e.entryOffset + off := by
    rw [hpc, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)]
  have hShort : fetchAt (lantern_sha256_short.linkedBytes (cryptoDisp e))
      (lantern_sha256_short.instrAt (cryptoDisp e)) e.base s = none := by
    have hNone : lantern_sha256_short.instrAt (cryptoDisp e) (e.entryOffset + off) = none := by
      generalize hIndex : e.entryOffset + off = index
      have hIndexGe : 69 ≤ index := by omega
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hIndexGe
      rfl
    simp only [fetchAt, hShortOff, hNone]
  have hCrypto : Crypto.X86_64.fetch (crypto e) s = none := by
    cases hc : Crypto.X86_64.fetch (crypto e) s with
    | none => rfl
    | some inst =>
      obtain ⟨k, hkpc, hk⟩ := Crypto.X86_64.fetched_extent hc
      have hcode : Crypto.X86_64.codeEnd < 1200 := by decide +kernel
      rw [crypto, BitVec.add_assoc, ← BitVec.ofNat_add] at hkpc
      have hnat := congrArg BitVec.toNat hkpc
      have hFitCrypto : e.base.toNat + (e.textSize - 1200 + k) < 2 ^ 64 := by omega
      rw [hpcNat, toNat_add_of_fit _ _ hFitCrypto] at hnat
      omega
  simp [shortFetch, fetchWithSha, hShort, hCrypto]

/-- KZG's own instructions fetch from the caller range, after the wrapper. -/
theorem callerFetch {e : Env} (h : HasLinkedCode e) (s : Cpu) (off : Nat) (i : Instr)
    (loaded : bytesLoaded (linkedBytes (shortDisp e)) (caller e) s.mem)
    (pc : s.rip = caller e + BitVec.ofNat 64 off)
    (decode : instrAt (shortDisp e) off = some i) (fit : off + i.len ≤ 44)
    (extent : off < 44) :
    e.fetch s = some i := by
  have hCaller : fetchAt (linkedBytes (shortDisp e)) (instrAt (shortDisp e)) (caller e) s =
      some i := fetchAt_of_loaded _ _ _ _ _ _ loaded pc decode (by simpa [linkedBytes_size])
  simp only [h.fetch, linkedFetch, shortFetchAbsent h s off pc extent, hCaller, Option.none_or]


/-- Execute the actual caller's CALL and save the address of the output reload. -/
theorem stepCall {e : Env} {s : Cpu}
    (pc : s.rip = caller e + 0x19#64) (live : s.ms = none)
    (targetCanonical : canonical e.base = true) :
    let f := X86.step (i19 (shortDisp e)) s
    f.ms = none ∧ f.rip = e.base ∧ f.regs.get .rsp = s.regs.get .rsp - 8#64 ∧
      (∀ g, g ≠ .rsp → f.regs.get g = s.regs.get g) ∧
      f.mem = s.mem.writeSize .q (s.regs.get .rsp - 8#64) (caller e + 0x1e#64) ∧
      f.flags = s.flags := by
  have next : s.rip + BitVec.ofNat 64 5 = caller e + 0x1e#64 := by
    rw [pc]
    bv_omega
  have target : s.rip + BitVec.ofNat 64 5 + shortDisp e = e.base := by
    rw [next, shortTarget]
  have hStep := X86.step_call_rel (s := s) (shortDisp e) (len := 5)
    (by simpa [Live] using live) (by rwa [target])
  dsimp only [i19]
  rw [hStep]
  refine ⟨live, target, ?_, ?_, ?_, rfl⟩
  · rw [Regs.get_set_same]; rfl
  · intro g hg
    exact Regs.get_set_ne _ _ _ _ hg.symm
  · rw [next]; rfl

private theorem closedReturnIsLive {fetch : Cpu → Option Instr} {s f : Cpu}
    {tr : List (Val × Instr)} {depth : Nat}
    (ran : Run fetch s tr f) (closed : closes depth tr = true)
    (offCode : fetch f = none ∧ ∀ t, t.rip = f.rip → fetch t = none) :
    f.ms = none := by
  induction ran generalizing depth with
  | nil _ => simp [closes] at closed
  | @step start i rest last running got next ih =>
    by_cases isRet : isReturn i = true
    · cases depth with
      | zero =>
        simp only [closes, isRet, ↓reduceIte, List.isEmpty_iff] at closed
        subst closed
        cases next
        obtain ⟨op, len⟩ := i
        have ret : op = .ret := by
          cases op <;> simp [isReturn] at isRet ⊢
        subst op
        have live : X86.Live start := running
        by_cases canon : canonical (start.readMem .q (start.regs.get .rsp)) = true
        · rw [X86.step_ret_taken (len := len) live canon]
          exact running
        · have refused := X86.step_ret_refused_frame (len := len) live (Bool.eq_false_iff.mpr canon)
          have noneAtStart := offCode.2 start refused.2.1.symm
          rw [got] at noneAtStart
          cases noneAtStart
      | succ d =>
        exact ih (by simpa only [closes, isRet, ↓reduceIte] using closed) offCode
    · have noRet := Bool.eq_false_iff.mpr isRet
      by_cases isDirect : isCall i = true
      · exact ih (by simpa only [closes, noRet, isDirect, Bool.false_eq_true, ↓reduceIte] using closed) offCode
      · have noDirect := Bool.eq_false_iff.mpr isDirect
        exact ih (by simpa only [closes, noRet, noDirect, Bool.false_eq_true, ↓reduceIte] using closed) offCode

/-- Compose the existing verified SHA execution with the caller's exact linked fetch. -/
theorem runShort {e : Env} (h : HasLinkedCode e) (s : Cpu)
    (m : Lantern.Reference.Memory) (a : Lantern.Reference.Sha256Short.Args)
    (entry : Lantern.Reference.Sha256Short.entry m a)
    (returnSlot : s.mem.readSize .q (s.regs.get .rsp) = caller e + 0x1e#64)
    (adm : Admissible (Lantern.Reference.Sha256Short.argsList a)
      (Lantern.Reference.Sha256Short.spec.readable m a) (Lantern.Reference.Sha256Short.spec.writable m a)
      (shortEnv e s) m) :
    ∃ (f : Cpu) (tr : List (Val × Instr)), Run e.fetch s tr f ∧ closes 0 tr = true ∧
      f.ms = none ∧ Lantern.Reference.Sha256Short.spec.Guarantees .x86_64 lantern_sha256_short.stepBound
        (stack (shortEnv e s)) m a (project (shortEnv e s) f tr) ∧
      Returned (shortEnv e s) f := by
  have hAdm : lantern_sha256_short.machine.admissible (shortEnv e s) m a :=
    ⟨h.toShort s, adm, rfl⟩
  obtain ⟨⟨f, run, tr, ran, closed, hProj⟩, guarantees⟩ :=
    lantern_sha256_short.equal (shortEnv e s) m a entry hAdm
  have hPost := guarantees f run ⟨tr, ran, closed, hProj⟩
  rw [hProj] at hPost
  have ret : f.rip = caller e + 0x1e#64 := hPost.2.1.trans returnSlot
  have noneAtReturn (t : Cpu) (pc : t.rip = f.rip) : shortFetch e t = none :=
    shortFetchAbsent h t 0x1e (pc.trans ret) (by decide)
  have live := closedReturnIsLive ran closed ⟨noneAtReturn f rfl, noneAtReturn⟩
  exact ⟨f, tr, liftShort h ran, closed, live, hPost.1, hPost.2⟩


theorem stepLength (s : Cpu) (live : s.ms = none) :
    let f := X86.step iLength s
    f.ms = none ∧ f.rip = s.rip + 9#64 ∧ f.regs = s.regs ∧ f.flags = s.flags ∧
      f.mem = s.mem.writeSize .q (s.regs.get .rsp + 8#64) 48#64 := by
  have running : s.stopped = false := by simp [Cpu.stopped, live]
  have hStep : X86.step iLength s =
      (s.writeMem .q (s.regs.get .rsp + 8#64) 48#64).setRip (s.rip + 9#64) := by
    simp [X86.step, running, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Ea.addr, Ea.offset, Cpu.writeMem]
  rw [hStep]
  exact ⟨live, rfl, rfl, rfl, rfl⟩

theorem stepStatus (s : Cpu) (live : s.ms = none) :
    let f := X86.step iStatus s
    f.ms = none ∧ f.rip = s.rip + 2#64 ∧ f.regs.get .rax = 0#64 ∧
      (∀ g, g ≠ .rax → f.regs.get g = s.regs.get g) ∧
      f.mem = s.mem ∧ f.flags.df = s.flags.df := by
  have hStep := X86.step_xor_reg_reg (s := s) .d .rax .rax (len := 2)
    (by simpa [Live] using live)
  dsimp only [iStatus]
  rw [hStep]
  refine ⟨live, rfl, ?_, ?_, rfl, ?_⟩
  · rw [Regs.get_set_same]
    simp [Value.writeView, Value.trunc]
  · intro g hg
    exact Regs.get_set_ne _ _ _ _ hg.symm
  · simp [Flags.logic, Flags.fromResult]


end Lantern.Proofs.X86_64.lantern_kzg_commitment_to_versioned_hash
