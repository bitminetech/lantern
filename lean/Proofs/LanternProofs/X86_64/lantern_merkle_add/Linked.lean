import LanternModels.X86_64.lantern_merkle_addImage
import LanternProofs.X86_64.lantern_sha256_short.Equal
import X86.Theorems

/-!
Exact Merkle-add instruction image and its position-dependent signed call.
The short SHA wrapper precedes the Phase0 Merkle-add body in the fork text.
The two local bodies and pinned scalar SHA image occupy disjoint ranges.
-/
namespace Lantern.Proofs.X86_64.lantern_merkle_add

open X86
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_merkle_add
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.CryptoCall

private abbrev i00 : Instr := ⟨.push .q (.reg .rbx), 1⟩
private abbrev i01 : Instr := ⟨.push .q (.reg .rbp), 1⟩
private abbrev i02 : Instr := ⟨.push .q (.reg .r12), 2⟩
private abbrev i04 : Instr := ⟨.push .q (.reg .r13), 2⟩
private abbrev i06 : Instr := ⟨.push .q (.reg .r14), 2⟩
private abbrev i08 : Instr := ⟨.push .q (.reg .r15), 2⟩
private abbrev i0a : Instr := ⟨.bin .sub .q (.reg .rsp) (.imm 0x98#64), 7⟩
private abbrev i0e : Instr := ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩
private abbrev i11 : Instr := ⟨.lea .q .rax { base := some .rsp, disp := 0x40#64 }, 5⟩
private abbrev i16 : Instr := ⟨.vload .dqu .x0 { base := some .rsi }, 4⟩
private abbrev i1a : Instr := ⟨.vload .dqu .x1 { base := some .rsi, disp := 0x10#64 }, 5⟩
private abbrev i1f : Instr := ⟨.vstore .dqu { base := some .rax } .x0, 4⟩
private abbrev i23 : Instr := ⟨.vstore .dqu { base := some .rax, disp := 0x10#64 } .x1, 5⟩
private abbrev i28 : Instr := ⟨.mov .q (.reg .rbp) (.mem { base := some .rbx }), 3⟩
private abbrev i2b : Instr := ⟨.un .inc .q (.reg .rbp), 3⟩
private abbrev i2e : Instr := ⟨.mov .q (.mem { base := some .rbx }) (.reg .rbp), 3⟩
private abbrev i31 : Instr := ⟨.bin .xor .d (.reg .r12) (.reg .r12), 3⟩

private abbrev i34 : Instr := ⟨.bin .test .q (.reg .rbp) (.imm 1#64), 7⟩
private abbrev i3b : Instr := ⟨.jcc .ne 0x64#64, 2⟩
private abbrev i3d : Instr := ⟨.mov .q (.reg .rax) (.reg .r12), 3⟩
private abbrev i40 : Instr := ⟨.shift .shl .q (.reg .rax) (.imm8 5#8), 4⟩
private abbrev i44 : Instr := ⟨.lea .q .rax { base := some .rbx, index := some .rax, scale := .s1, disp := 8#64 }, 5⟩
private abbrev i49 : Instr := ⟨.lea .q .rcx { base := some .rsp, disp := 0x20#64 }, 5⟩
private abbrev i4e : Instr := ⟨.vload .dqu .x0 { base := some .rax }, 4⟩
private abbrev i52 : Instr := ⟨.vload .dqu .x1 { base := some .rax, disp := 0x10#64 }, 5⟩
private abbrev i57 : Instr := ⟨.vstore .dqu { base := some .rcx } .x0, 4⟩
private abbrev i5b : Instr := ⟨.vstore .dqu { base := some .rcx, disp := 0x10#64 } .x1, 5⟩
private abbrev i60 : Instr := ⟨.lea .q .rdi { base := some .rsp, disp := 0x20#64 }, 5⟩
private abbrev i65 : Instr := ⟨.lea .q .rsi { base := some .rsp, disp := 0x80#64 }, 8⟩
private abbrev i6a : Instr := ⟨.lea .q .rdx { base := some .rsp, disp := 0x60#64 }, 5⟩
private abbrev i6f (disp : Val) : Instr := ⟨.call (.rel disp), 5⟩
private abbrev i74 : Instr := ⟨.shift .shr .q (.reg .rbp) (.imm8 1#8), 3⟩
private abbrev i77 : Instr := ⟨.un .inc .q (.reg .r12), 3⟩
private abbrev i7a : Instr := ⟨.bin .cmp .q (.reg .r12) (.imm 0x28#64), 4⟩
private abbrev i7e : Instr := ⟨.jcc .b 0xffffffffffffff95#64, 2⟩
private abbrev i80 : Instr := ⟨.jmp (.rel 0x23#64), 2⟩

private abbrev i82 : Instr := ⟨.mov .q (.reg .rax) (.reg .r12), 3⟩
private abbrev i85 : Instr := ⟨.shift .shl .q (.reg .rax) (.imm8 5#8), 4⟩
private abbrev i89 : Instr := ⟨.lea .q .rax { base := some .rbx, index := some .rax, scale := .s1, disp := 8#64 }, 5⟩
private abbrev i8e : Instr := ⟨.lea .q .rcx { base := some .rsp, disp := 0x40#64 }, 5⟩
private abbrev i93 : Instr := ⟨.vload .dqu .x0 { base := some .rcx }, 4⟩
private abbrev i97 : Instr := ⟨.vload .dqu .x1 { base := some .rcx, disp := 0x10#64 }, 5⟩
private abbrev i9c : Instr := ⟨.vstore .dqu { base := some .rax } .x0, 4⟩
private abbrev ia0 : Instr := ⟨.vstore .dqu { base := some .rax, disp := 0x10#64 } .x1, 5⟩

private abbrev ia5 : Instr := ⟨.bin .add .q (.reg .rsp) (.imm 0x98#64), 7⟩
private abbrev ia9 : Instr := ⟨.pop .q (.reg .r15), 2⟩
private abbrev iab : Instr := ⟨.pop .q (.reg .r14), 2⟩
private abbrev iad : Instr := ⟨.pop .q (.reg .r13), 2⟩
private abbrev iaf : Instr := ⟨.pop .q (.reg .r12), 2⟩
private abbrev ib1 : Instr := ⟨.pop .q (.reg .rbp), 1⟩
private abbrev ib2 : Instr := ⟨.pop .q (.reg .rbx), 1⟩
private abbrev ib3 : Instr := ⟨.ret, 1⟩

private abbrev iLength : Instr :=
  ⟨.mov .q (.mem { base := some .rsp, disp := 0x80#64 }) (.imm 64#64), 12⟩
private abbrev iPairRight : Instr := ⟨.lea .q .rcx { base := some .rsp, disp := 0x40#64 }, 5⟩
private abbrev iDigest : Instr := ⟨.lea .q .rax { base := some .rsp, disp := 0x60#64 }, 5⟩
private abbrev iCopyLo : Instr := ⟨.vstore .dqu { base := some .rcx } .x0, 4⟩
private abbrev iCopyHi : Instr := ⟨.vstore .dqu { base := some .rcx, disp := 0x10#64 } .x1, 5⟩
private abbrev iStatus : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩

def instrAt (disp : Val) : Nat → Option Instr
  | 0x00 => some i00
  | 0x01 => some i01
  | 0x02 => some i02
  | 0x04 => some i04
  | 0x06 => some i06
  | 0x08 => some i08
  | 0x0a => some i0a
  | 0x11 => some i0e
  | 0x14 => some i11
  | 0x19 => some i16
  | 0x1d => some i1a
  | 0x22 => some i1f
  | 0x26 => some i23
  | 0x2b => some iLength
  | 0x37 => some i28
  | 0x3a => some i2b
  | 0x3d => some i2e
  | 0x40 => some i31
  | 0x43 => some i34
  | 0x4a => some i3b
  | 0x4c => some i3d
  | 0x4f => some i40
  | 0x53 => some i44
  | 0x58 => some i49
  | 0x5d => some i4e
  | 0x61 => some i52
  | 0x66 => some i57
  | 0x6a => some i5b
  | 0x6f => some i60
  | 0x74 => some i65
  | 0x7c => some i6a
  | 0x81 => some (i6f disp)
  | 0x86 => some iPairRight
  | 0x8b => some iDigest
  | 0x90 => some i4e
  | 0x94 => some i52
  | 0x99 => some iCopyLo
  | 0x9d => some iCopyHi
  | 0xa2 => some i74
  | 0xa5 => some i77
  | 0xa8 => some i7a
  | 0xac => some i7e
  | 0xae => some i80
  | 0xb0 => some i82
  | 0xb3 => some i85
  | 0xb7 => some i89
  | 0xbc => some i8e
  | 0xc1 => some i93
  | 0xc5 => some i97
  | 0xca => some i9c
  | 0xce => some ia0
  | 0xd3 => some iStatus
  | 0xd5 => some ia5
  | 0xdc => some ia9
  | 0xde => some iab
  | 0xe0 => some iad
  | 0xe2 => some iaf
  | 0xe4 => some ib1
  | 0xe5 => some ib2
  | 0xe6 => some ib3
  | _ => none

/-- Patch the four displacement bytes of the signed CALL rel32. -/
def linkedBytes (disp : Val) : ByteArray :=
  ByteArray.mk (Array.ofFn (n := 231) fun k : Fin 231 =>
    if k.val = 0x82 then UInt8.ofNat disp.toNat
    else if k.val = 0x83 then UInt8.ofNat (disp.toNat >>> 8)
    else if k.val = 0x84 then UInt8.ofNat (disp.toNat >>> 16)
    else if k.val = 0x85 then UInt8.ofNat (disp.toNat >>> 24)
    else bytes0[k.val]!)

theorem linkedBytes_size (disp : Val) : (linkedBytes disp).size = 231 :=
  Array.size_ofFn

def caller (e : Env) : Val := e.base + BitVec.ofNat 64 e.entryOffset

def crypto (e : Env) : Val := e.base + BitVec.ofNat 64 (e.textSize - 1200)

/-- The x86 CALL displacement is relative to the next instruction. -/
def shortDisp (e : Env) : Val := e.base - (caller e + 0x86#64)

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
  cryptoAfterCaller : e.entryOffset + 231 + 1200 ≤ e.textSize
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

theorem shortTarget (e : Env) : caller e + 0x86#64 + shortDisp e = e.base := by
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

/-- Local stack layout after the 200-byte caller frame is reserved. -/
def shortArgs (frame : Val) : Lantern.Reference.Sha256Short.Args :=
  ⟨frame.toNat + 32, frame.toNat + 128, frame.toNat + 96⟩

theorem shortEntry (frame : Val) (m : Lantern.Reference.Memory)
    (aligned : frame.toNat % 8 = 0)
    (fit : frame.toNat + 136 ≤ 2 ^ 64)
    (length : Lantern.Reference.u64At m (frame.toNat + 128) = 64) :
    Lantern.Reference.Sha256Short.entry m (shortArgs frame) := by
  unfold Lantern.Reference.Sha256Short.entry
  dsimp only [shortArgs, Lantern.Reference.Sha256Short.Args.byteCount]
  rw [length]
  unfold Lantern.Reference.Fits Lantern.Reference.Apart
  omega

/-- A caller address cannot fetch from the disjoint short SHA or crypto body. -/
theorem shortFetchAbsent {e : Env} (h : HasLinkedCode e) (s : Cpu) (off : Nat)
    (pc : s.rip = caller e + BitVec.ofNat 64 off) (extent : off < 231) :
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

/-- Merkle-add's own instructions fetch from the caller range, after the wrapper. -/
theorem callerFetch {e : Env} (h : HasLinkedCode e) (s : Cpu) (off : Nat) (i : Instr)
    (loaded : bytesLoaded (linkedBytes (shortDisp e)) (caller e) s.mem)
    (pc : s.rip = caller e + BitVec.ofNat 64 off)
    (decode : instrAt (shortDisp e) off = some i) (fit : off + i.len ≤ 231)
    (extent : off < 231) :
    e.fetch s = some i := by
  have hCaller : fetchAt (linkedBytes (shortDisp e)) (instrAt (shortDisp e)) (caller e) s =
      some i := fetchAt_of_loaded _ _ _ _ _ _ loaded pc decode (by simpa [linkedBytes_size])
  simp only [h.fetch, linkedFetch, shortFetchAbsent h s off pc extent, hCaller, Option.none_or]


/-- Execute the actual caller's CALL and save the address of the digest copy. -/
theorem stepCall {e : Env} {s : Cpu}
    (pc : s.rip = caller e + 0x81#64) (live : s.ms = none)
    (targetCanonical : canonical e.base = true) :
    let f := X86.step (i6f (shortDisp e)) s
    f.ms = none ∧ f.rip = e.base ∧ f.regs.get .rsp = s.regs.get .rsp - 8#64 ∧
      (∀ g, g ≠ .rsp → f.regs.get g = s.regs.get g) ∧
      f.mem = s.mem.writeSize .q (s.regs.get .rsp - 8#64) (caller e + 0x86#64) ∧
      f.flags = s.flags := by
  have next : s.rip + BitVec.ofNat 64 5 = caller e + 0x86#64 := by
    rw [pc]
    bv_omega
  have target : s.rip + BitVec.ofNat 64 5 + shortDisp e = e.base := by
    rw [next, shortTarget]
  have hStep := X86.step_call_rel (s := s) (shortDisp e) (len := 5)
    (by simpa [Live] using live) (by rwa [target])
  dsimp only [i6f]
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
    (returnSlot : s.mem.readSize .q (s.regs.get .rsp) = caller e + 0x86#64)
    (adm : Admissible (Lantern.Reference.Sha256Short.argsList a)
      (Lantern.Reference.Sha256Short.spec.readable m a) (Lantern.Reference.Sha256Short.spec.writable m a)
      (shortEnv e s) m) :
    ∃ (f : Cpu) (tr : List (Val × Instr)), Run e.fetch s tr f ∧ Run (shortFetch e) s tr f ∧ closes 0 tr = true ∧
      f.ms = none ∧ Lantern.Reference.Sha256Short.spec.Guarantees .x86_64 lantern_sha256_short.stepBound
        (stack (shortEnv e s)) m a (project (shortEnv e s) f tr) ∧
      Returned (shortEnv e s) f ∧
      (project (shortEnv e s) f tr).calls = ["crypto_sha256"] ∧
      tr.length = lantern_sha256_short.stepBound m a := by
  obtain ⟨tr, f, ran, closed, post, returned, _, _, names, _, steps⟩ :=
    lantern_sha256_short.eval_fn (shortEnv e s) m a entry (h.toShort s) adm rfl
  have ret : f.rip = caller e + 0x86#64 := returned.1.trans returnSlot
  have noneAtReturn (t : Cpu) (pc : t.rip = f.rip) : shortFetch e t = none :=
    shortFetchAbsent h t 0x86 (pc.trans ret) (by decide)
  have live := closedReturnIsLive ran closed ⟨noneAtReturn f rfl, noneAtReturn⟩
  exact ⟨f, tr, liftShort h ran, ran, closed, live, post, returned, names, steps⟩


theorem stepLength (s : Cpu) (live : s.ms = none) :
    let f := X86.step iLength s
    f.ms = none ∧ f.rip = s.rip + 12#64 ∧ f.regs = s.regs ∧ f.flags = s.flags ∧
      f.mem = s.mem.writeSize .q (s.regs.get .rsp + 128#64) 64#64 := by
  have running : s.stopped = false := by simp [Cpu.stopped, live]
  have hStep : X86.step iLength s =
      (s.writeMem .q (s.regs.get .rsp + 128#64) 64#64).setRip (s.rip + 12#64) := by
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


end Lantern.Proofs.X86_64.lantern_merkle_add
