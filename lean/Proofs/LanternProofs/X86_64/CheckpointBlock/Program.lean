import LanternProofs.X86_64.BuilderPaymentQuorum.Program
import LanternReference.CheckpointCall
import LanternModels.X86_64.lantern_checkpoint_blockImage
import LanternProofs.X86_64.Ancestor

namespace Lantern.Proofs.X86_64.CheckpointBlock

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.CheckpointBlock
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem


open Lantern.Reference.Ancestor (Args argsList Shape Readable Writable)
open Lantern.Reference.GetAncestor (Slots loc word byte address location)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

def stepBound (_m : Memory) (a : Args) := 36 + 8*a.size
def len (_g : Bool) : Nat := 47
def resume (_g : Bool) : Nat := 32
def depth (_g : Bool) : Nat := 40

def objBytes (g : Bool) :=
  if g then lantern_checkpoint_block.bytes1 else lantern_checkpoint_block.bytes0

def linkedBytes (g : Bool) (d : Val) : ByteArray :=
  let o := resume g
  (objBytes g).extract 0 (o-4) ++ ByteArray.mk #[UInt8.ofNat d.toNat, UInt8.ofNat (d.toNat >>> 8),
    UInt8.ofNat (d.toNat >>> 16), UInt8.ofNat (d.toNat >>> 24)] ++ (objBytes g).extract o (len g)

theorem linkedSize (g : Bool) (d : Val) : (linkedBytes g d).size = len g := by
  cases g <;> rfl

abbrev f0 : Instr := ⟨.bin .sub .q (.reg .rsp) (.imm 24), 4⟩
abbrev f4 : Instr := ⟨.mov .q (.reg .rdx) (.mem { base := some .rdx }), 3⟩
abbrev f7 : Instr := ⟨.mov .q (.reg .rax) (.reg .rdx), 3⟩
abbrev f10 : Instr := ⟨.shift .shr .q (.reg .rax) (.imm8 59#8), 4⟩
abbrev f14 : Instr := ⟨.jcc .ne 21, 2⟩
abbrev f16 : Instr := ⟨.shift .shl .q (.reg .rdx) (.imm8 5#8), 4⟩
abbrev f20 : Instr := ⟨.mov .q (.mem { base := some .rsp }) (.reg .rdx), 4⟩
abbrev f24 : Instr := ⟨.mov .q (.reg .rdx) (.reg .rsp), 3⟩
abbrev f27 (d : Val) : Instr := ⟨.call (.rel d), 5⟩
abbrev f32 : Instr := ⟨.bin .add .q (.reg .rsp) (.imm 24), 4⟩
abbrev f36 : Instr := ⟨.ret, 1⟩
abbrev f37 : Instr := ⟨.mov .d (.reg .rax) (.imm 4#64), 5⟩
abbrev f42 : Instr := ⟨.bin .add .q (.reg .rsp) (.imm 24), 4⟩
abbrev f46 : Instr := ⟨.ret, 1⟩

def fProgram (d : Val) : List (Nat × Instr × List UInt8) :=
  [(0, f0, [0x48, 0x83, 0xec, 0x18]),
   (4, f4, [0x48, 0x8b, 0x12]),
   (7, f7, [0x48, 0x89, 0xd0]),
   (10, f10, [0x48, 0xc1, 0xe8, 0x3b]),
   (14, f14, [0x75, 0x15]),
   (16, f16, [0x48, 0xc1, 0xe2, 0x05]),
   (20, f20, [0x48, 0x89, 0x14, 0x24]),
   (24, f24, [0x48, 0x89, 0xe2]),
   (27, f27 d, [0xe8, 0x00, 0x00, 0x00, 0x00]),
   (32, f32, [0x48, 0x83, 0xc4, 0x18]),
   (36, f36, [0xc3]),
   (37, f37, [0xb8, 0x04, 0x00, 0x00, 0x00]),
   (42, f42, [0x48, 0x83, 0xc4, 0x18]),
   (46, f46, [0xc3])]

abbrev t0 : Instr := ⟨.bin .sub .q (.reg .rsp) (.imm 24), 4⟩
abbrev t4 : Instr := ⟨.mov .q (.reg .rdx) (.mem { base := some .rdx }), 3⟩
abbrev t7 : Instr := ⟨.mov .q (.reg .rax) (.reg .rdx), 3⟩
abbrev t10 : Instr := ⟨.shift .shr .q (.reg .rax) (.imm8 61#8), 4⟩
abbrev t14 : Instr := ⟨.jcc .ne 21, 2⟩
abbrev t16 : Instr := ⟨.shift .shl .q (.reg .rdx) (.imm8 3#8), 4⟩
abbrev t20 : Instr := ⟨.mov .q (.mem { base := some .rsp }) (.reg .rdx), 4⟩
abbrev t24 : Instr := ⟨.mov .q (.reg .rdx) (.reg .rsp), 3⟩
abbrev t27 (d : Val) : Instr := ⟨.call (.rel d), 5⟩
abbrev t32 : Instr := ⟨.bin .add .q (.reg .rsp) (.imm 24), 4⟩
abbrev t36 : Instr := ⟨.ret, 1⟩
abbrev t37 : Instr := ⟨.mov .d (.reg .rax) (.imm 4#64), 5⟩
abbrev t42 : Instr := ⟨.bin .add .q (.reg .rsp) (.imm 24), 4⟩
abbrev t46 : Instr := ⟨.ret, 1⟩

def tProgram (d : Val) : List (Nat × Instr × List UInt8) :=
  [(0, t0, [0x48, 0x83, 0xec, 0x18]),
   (4, t4, [0x48, 0x8b, 0x12]),
   (7, t7, [0x48, 0x89, 0xd0]),
   (10, t10, [0x48, 0xc1, 0xe8, 0x3d]),
   (14, t14, [0x75, 0x15]),
   (16, t16, [0x48, 0xc1, 0xe2, 0x03]),
   (20, t20, [0x48, 0x89, 0x14, 0x24]),
   (24, t24, [0x48, 0x89, 0xe2]),
   (27, t27 d, [0xe8, 0x00, 0x00, 0x00, 0x00]),
   (32, t32, [0x48, 0x83, 0xc4, 0x18]),
   (36, t36, [0xc3]),
   (37, t37, [0xb8, 0x04, 0x00, 0x00, 0x00]),
   (42, t42, [0x48, 0x83, 0xc4, 0x18]),
   (46, t46, [0xc3])]

def program (g : Bool) (d : Val) := if g then tProgram d else fProgram d
def instrAt (g : Bool) (d : Val) (o : Nat) :=
  ((program g d).find? (·.1 == o)).map (·.2.1)
theorem encoded (g : Bool) (d : Val) :
    (program g d).flatMap (·.2.2) = (objBytes g).data.toList := by cases g <;> rfl

def disp (g : Bool) (e : Contract.Env) (c : Val) := c - (e.base + addr (resume g))

def child (e : Contract.Env) (c : Val) (a : Args) (s : Cpu) : Contract.Env :=
  let b := Lantern.X86_64.Ancestor.imageBytes a.shape
  {e with
    base := c, textSize := b.size, entryOffset := 0, cpu := s, bound := 8,
    valid := True, fetch := fetchAt b (Lantern.X86_64.Ancestor.instrAt a.shape) c,
    loaded := bytesLoaded b c}

def fetch (g : Bool) (e : Contract.Env) (a : Args) (c : Val) (s : Cpu) : Option Instr :=
  let d := disp g e c
  match fetchAt (linkedBytes g d) (instrAt g d) e.base s with
  | some i => some i
  | none => (child e c a e.cpu).fetch s

structure Layout (g : Bool) (e : Contract.Env) (a : Args) (c : Val) : Prop where
  chosen : g = decide (a.preset = .minimal)
  text : e.textSize = len g
  entry : e.entryOffset = 0
  bound : e.bound = depth g
  valid : e.valid = True
  reach : disp g e c = ((disp g e c).setWidth 32).signExtend 64
  name : e.calleeName c = "lantern_ancestor"
  canon : canonical c = true
  perm : ∀ q, (q - c).toNat < 69 →
    e.authority.readable q ∧ e.authority.executable q ∧ ¬e.authority.writable q
  disjoint : ∀ p, code e p → ¬(p - c).toNat < 69
  code : e.fetch = fetch g e a c
  loaded : e.loaded = (fun mem => bytesLoaded (linkedBytes g (disp g e c)) e.base mem ∧
    (child e c a e.cpu).loaded mem)

abbrev Valid (e : Contract.Env) (m : Memory) (a : Args) :=
  Admissible (argsList a) (Readable a) (Writable a) e m

end Lantern.Proofs.X86_64.CheckpointBlock
