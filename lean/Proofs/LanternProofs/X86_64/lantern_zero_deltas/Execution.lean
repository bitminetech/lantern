import X86.Theorems
import X86.Program
import LanternReference.ZeroDeltas
import LanternModels.X86_64.lantern_zero_deltasImage
import LanternProofs.X86_64.Helpers
import LanternProofs.X86_64.lantern_zero.Equal

namespace Lantern.Proofs.X86_64.lantern_zero_deltas

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_zero_deltas
open Lantern.Reference Lantern.Reference.ZeroDeltas
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxHeartbeats 2500000
set_option maxRecDepth 2048

abbrev spec := Lantern.Reference.ZeroDeltas.spec
abbrev subSp : Instr := ⟨.bin .sub .q (.reg .rsp) (.imm 8), 4⟩
abbrev loadN : Instr := ⟨.mov .q (.reg .rdx) (.mem { base := some .rdi }), 3⟩
abbrev setLimit : Instr := ⟨.mov .q (.reg .rax) (.imm (addr (2 ^ 40))), 10⟩
abbrev compareN : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .rdx), 3⟩
abbrev jumpInvalid : Instr := ⟨.jcc .b 47, 2⟩
abbrev requiredSize : Instr := ⟨.lea .q .rcx { index := some .rdx, scale := .s8, disp := 24 }, 8⟩
abbrev compareSize : Instr := ⟨.bin .cmp .q (.mem { base := some .rsi }) (.reg .rcx), 3⟩
abbrev jumpShort : Instr := ⟨.jcc .b 41, 2⟩
abbrev storeOffset : Instr := ⟨.mov .q (.mem { base := some .rsi, disp := 8 }) (.imm 24), 8⟩
abbrev storeCount : Instr := ⟨.mov .q (.mem { base := some .rsi, disp := 16 }) (.reg .rdx), 4⟩
abbrev scaleCount : Instr := ⟨.shift .shl .q (.reg .rdx) (.imm8 3), 4⟩
abbrev saveLength : Instr := ⟨.mov .q (.mem { base := some .rsp }) (.reg .rdx), 4⟩
abbrev passLength : Instr := ⟨.mov .q (.reg .rdi) (.reg .rsp), 3⟩
abbrev passBuffer : Instr := ⟨.bin .add .q (.reg .rsi) (.imm 24), 4⟩
abbrev invokeZero (displacement : Val) : Instr := ⟨.call (.rel displacement), 5⟩
abbrev jumpDone : Instr := ⟨.jmp (.rel 12), 2⟩
abbrev setInvalid : Instr := ⟨.mov .d (.reg .rax) (.imm 70), 5⟩
abbrev skipShort : Instr := ⟨.jmp (.rel 5), 2⟩
abbrev setShort : Instr := ⟨.mov .d (.reg .rax) (.imm 1), 5⟩
abbrev addSp : Instr := ⟨.bin .add .q (.reg .rsp) (.imm 8), 4⟩
abbrev returnInst : Instr := ⟨.ret, 1⟩

def callField (disp : Val) : List UInt8 :=
  [UInt8.ofNat disp.toNat, UInt8.ofNat (disp.toNat >>> 8),
   UInt8.ofNat (disp.toNat >>> 16), UInt8.ofNat (disp.toNat >>> 24)]

def program (disp : Val) : List (Nat × Instr × List UInt8) :=
  [(0, subSp, [0x48, 0x83, 0xec, 0x08]),
   (4, loadN, [0x48, 0x8b, 0x17]),
   (7, setLimit, [0x48, 0xb8, 0, 0, 0, 0, 0, 1, 0, 0]),
   (17, compareN, [0x48, 0x39, 0xd0]),
   (20, jumpInvalid, [0x72, 0x2f]),
   (22, requiredSize, [0x48, 0x8d, 0x0c, 0xd5, 0x18, 0, 0, 0]),
   (30, compareSize, [0x48, 0x39, 0x0e]),
   (33, jumpShort, [0x72, 0x29]),
   (35, storeOffset, [0x48, 0xc7, 0x46, 0x08, 0x18, 0, 0, 0]),
   (43, storeCount, [0x48, 0x89, 0x56, 0x10]),
   (47, scaleCount, [0x48, 0xc1, 0xe2, 0x03]),
   (51, saveLength, [0x48, 0x89, 0x14, 0x24]),
   (55, passLength, [0x48, 0x89, 0xe7]),
   (58, passBuffer, [0x48, 0x83, 0xc6, 0x18]),
   (62, invokeZero disp, 0xe8 :: callField disp),
   (67, jumpDone, [0xeb, 0x0c]),
   (69, setInvalid, [0xb8, 0x46, 0, 0, 0]),
   (74, skipShort, [0xeb, 0x05]),
   (76, setShort, [0xb8, 0x01, 0, 0, 0]),
   (81, addSp, [0x48, 0x83, 0xc4, 0x08]),
   (85, returnInst, [0xc3])]

def linkedBytes (disp : Val) : ByteArray :=
  ByteArray.mk ((program disp).flatMap fun row => row.2.2).toArray

theorem programEncoding : linkedBytes 0 = bytes0 ∧
    relocations0 = [⟨63, "lantern_zero", "rel32"⟩] := by decide

theorem imageSize (disp : Val) : (linkedBytes disp).size = 86 := rfl

def instrAt (disp : Val) (off : Nat) : Option Instr :=
  ((program disp).find? fun row => row.1 == off).map (fun row => row.2.1)

abbrev zBytes := Lantern.Models.X86_64.lantern_zero.bytes0
abbrev zInstrAt := Lantern.Proofs.X86_64.lantern_zero.instrAt

def callDisp (e : Env) (callee : Val) : Val :=
  callee - (e.base + 67)

def CombinedFetch (e : Env) (callee : Val) (s : Cpu) : Option Instr :=
  if code e s.rip then
    fetchAt (linkedBytes (callDisp e callee)) (instrAt (callDisp e callee)) e.base s
  else fetchAt zBytes zInstrAt callee s

def calleeCode (callee p : Val) : Prop :=
  (p - callee).toNat < zBytes.size

structure Match (e : Env) (callee : Val) : Prop where
  offset : e.entryOffset = 0
  size : e.textSize = 86
  bound : e.bound = 24
  valid : e.valid = True
  displacement : callDisp e callee = ((callDisp e callee).setWidth 32).signExtend 64
  loaded : e.loaded = fun mem =>
    bytesLoaded (linkedBytes (callDisp e callee)) e.base mem ∧ bytesLoaded zBytes callee mem
  fetch : e.fetch = CombinedFetch e callee
  calleeName : e.calleeName callee = "lantern_zero"
  calleePermissions : ∀ p, calleeCode callee p →
    e.authority.readable p ∧ e.authority.executable p ∧ ¬e.authority.writable p
  calleeApart : ∀ p, calleeCode callee p → ¬code e p

def admitted (e : Env) (m : Memory) (a : Args) : Prop :=
  (∃ callee, Match e callee) ∧ Admissible (argsList a) (readable m a) (writable m a) e m

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := Cpu
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ Lantern.Proofs.X86_64.lantern_zero.floatState f =
    Lantern.Proofs.X86_64.lantern_zero.floatState e.cpu
  samePublic e e' := SamePublic e e' ∧
    ∀ callee callee', Match e callee → Match e' callee' → callee = callee'

def stepBound (m : Memory) (a : Args) : Nat :=
  if expectedStatus m a = Status.OK then 8 * count m a + 23 else 11

theorem fetch {e : Env} {c : Val} (hm : Match e c) {s : Cpu}
    (hload : bytesLoaded (linkedBytes (callDisp e c)) e.base s.mem) {off : Nat} {i : Instr}
    (hpc : s.rip = e.base + addr off) (hin : instrAt (callDisp e c) off = some i)
    (hsize : off + i.len ≤ 86) (hoff : off < 86) : e.fetch s = some i := by
  have hc : code e s.rip := by
    unfold code
    rw [hpc, hm.size, show e.base + addr off - e.base = addr off by bv_omega,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact hoff
  rw [hm.fetch]
  unfold CombinedFetch
  rw [ite_eq_left hc]
  exact fetchAt_of_loaded _ _ _ _ _ _ hload hpc hin (by rwa [imageSize])

end Lantern.Proofs.X86_64.lantern_zero_deltas
