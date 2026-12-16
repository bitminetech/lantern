import LanternReference.AppendPendingDeposit
import LanternModels.X86_64.lantern_append_pending_depositImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.AppendPendingDeposit

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.AppendPendingDeposit Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 5000000


set_option maxRecDepth 12000


abbrev stepBound (_ : Memory) (_ : Args) := 210

def imageBytes (k : Shape) := match k with
  | .mainnet => lantern_append_pending_deposit.bytes0
  | .mainnetG => lantern_append_pending_deposit.bytes1
  | .minimal => lantern_append_pending_deposit.bytes2
  | .minimalG => lantern_append_pending_deposit.bytes3


def cut (k : Shape) := if k.capped then 30 else 21
def bodyLen (k : Shape) := cut k + 52

def load (rd : GPR) (off : Nat) : Instr :=
  ⟨.mov .q (.reg rd) (.mem {base := some .rdi,disp := addr off}),7⟩

def publish (k : Shape) : Instr :=
  ⟨.mov .q (.mem {base := some .rdi,disp := addr (k.offset+8)}) (.reg .rcx),7⟩

def checkLimit : Instr := ⟨.bin .cmp .q (.reg .rcx) (.imm 134217728),7⟩
def rejectLimit : Instr := ⟨.jcc .ae 46,2⟩
def scale : Instr := ⟨.imulr .q .r8 (.reg .rcx) (some 192),7⟩
def cursor : Instr := ⟨.bin .add .q (.reg .rax) (.reg .r8),3⟩
def capacityLeft : Instr := ⟨.bin .sub .q (.reg .rdx) (.reg .rax),3⟩
def checkRoom : Instr := ⟨.bin .cmp .q (.reg .rdx) (.imm 192),7⟩
def rejectRoom : Instr := ⟨.jcc .b 24,2⟩
def inc : Instr := ⟨.bin .add .q (.reg .rcx) (.imm 1),4⟩
def target : Instr := ⟨.bin .add .q (.reg .rdi) (.reg .rax),3⟩
def length : Instr := ⟨.mov .d (.reg .rcx) (.imm 192),5⟩
def copyByte : Instr := ⟨.repstrop .rep .movs .b,2⟩
def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36
def failStatus : Instr := ⟨.mov .d (.reg .rax) (.imm 1),5⟩

def disp (n : Nat) : List UInt8 :=
  [n.toUInt8, (n/256).toUInt8, (n/65536).toUInt8, (n/16777216).toUInt8]

def program (k : Shape) : List (Nat × Instr × List UInt8) :=
  [(0,load .rax k.offset,[0x48,0x8b,0x87] ++ disp k.offset),
   (7,load .rcx (k.offset+8),[0x48,0x8b,0x8f] ++ disp (k.offset+8)),
   (14,load .rdx (k.offset+16),[0x48,0x8b,0x97] ++ disp (k.offset+16))] ++
  (if k.capped then [(21,checkLimit,[0x48,0x81,0xf9,0,0,0,8]),(28,rejectLimit,[0x73,0x2e])] else []) ++
  [(cut k,scale,[0x4c,0x69,0xc1,0xc0,0,0,0]),
   (cut k+7,cursor,[0x4c,1,0xc0]),
   (cut k+10,capacityLeft,[0x48,0x29,0xc2]),
   (cut k+13,checkRoom,[0x48,0x81,0xfa,0xc0,0,0,0]),
   (cut k+20,rejectRoom,[0x72,0x18]),
   (cut k+22,inc,[0x48,0x83,0xc1,1]),
   (cut k+26,publish k,[0x48,0x89,0x8f] ++ disp (k.offset+8)),
   (cut k+33,target,[0x48,1,0xc7]),
   (cut k+36,length,[0xb9,0xc0,0,0,0]),
   (cut k+41,copyByte,[0xf3,0xa4]),
   (cut k+43,zeroStatus,[0x31,0xc0]),
   (cut k+45,returnInstr,[0xc3]),
   (cut k+46,failStatus,[0xb8,1,0,0,0]),
   (cut k+51,returnInstr,[0xc3])]

theorem encodingMatches (k : Shape) : (program k).flatMap (·.2.2) = (imageBytes k).data.toList := by
  cases k <;> decide

def instrAt (k : Shape) (offset : Nat) : Option Instr :=
  ((program k).find? (·.1 == offset)).map (·.2.1)

theorem bodySize (k : Shape) : (imageBytes k).size = bodyLen k := by cases k <;> decide

def floatingState (s : Cpu) := (s.xmm, s.mxcsr, s.mmx)

structure Image (k : Shape) (e : Env) : Prop where
  offset : e.entryOffset = 0
  size : e.textSize = ((imageBytes k)).size
  bound : e.bound = 8
  valid : e.valid = True
  fetch : e.fetch = fetchAt ((imageBytes k)) ((instrAt k)) e.base
  loaded : e.loaded = bytesLoaded ((imageBytes k)) e.base

def admitted (e : Env) (m : Memory) (a : Args) : Prop :=
  Image (shape a) e ∧ Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := Cpu
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ floatingState f = floatingState e.cpu
  samePublic := SamePublic


end Lantern.X86_64.AppendPendingDeposit
