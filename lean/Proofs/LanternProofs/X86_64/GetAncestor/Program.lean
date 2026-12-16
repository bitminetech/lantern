import LanternProofs.X86_64.BuilderPaymentQuorum.Program
import LanternReference.AncestorCall
import LanternModels.X86_64.lantern_get_ancestorImage
import LanternProofs.X86_64.Ancestor

namespace Lantern.Proofs.X86_64.GetAncestor

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetAncestor
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem


open Lantern.Reference.Ancestor (Args argsList Shape)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

def stepBound (_m : Memory) (a : Args) := 36 + 8*a.size
def len (g : Bool) : Nat := if g then 14 else 85
def resume (g : Bool) : Nat := if g then 9 else 52
def depth (g : Bool) : Nat := if g then 24 else 72

def raw (g : Bool) :=
  if g then lantern_get_ancestor.bytes1 else lantern_get_ancestor.bytes0

def linkedBytes (g : Bool) (d : Val) : ByteArray :=
  let o := resume g
  (raw g).extract 0 (o-4) ++ ByteArray.mk #[UInt8.ofNat d.toNat, UInt8.ofNat (d.toNat >>> 8),
    UInt8.ofNat (d.toNat >>> 16), UInt8.ofNat (d.toNat >>> 24)] ++ (raw g).extract o (len g)

theorem linkedSize (g : Bool) (d : Val) : (linkedBytes g d).size = len g := by
  cases g <;> rfl

abbrev f0 : Instr := ⟨.bin .sub .q (.reg .rsp) (.imm 56), 4⟩
abbrev f4 : Instr := ⟨.mov .q (.mem { base := some .rsp, disp := 40 }) (.reg .rcx), 5⟩
abbrev f9 : Instr := ⟨.mov .q (.reg .rsi) (.mem { base := some .rsi }), 3⟩
abbrev f12 : Instr := ⟨.mov .q (.reg .rdx) (.mem { base := some .rdx }), 3⟩
abbrev f15 : Instr := ⟨.mov .q (.mem { base := some .rsp }) (.reg .rsi), 4⟩
abbrev f19 : Instr := ⟨.mov .q (.mem { base := some .rsp, disp := 8 }) (.imm 2), 9⟩
abbrev f28 : Instr := ⟨.mov .q (.mem { base := some .rsp, disp := 16 }) (.reg .rdx), 5⟩
abbrev f33 : Instr := ⟨.lea .q .rsi { base := some .rsp }, 4⟩
abbrev f37 : Instr := ⟨.lea .q .rdx { base := some .rsp, disp := 16 }, 5⟩
abbrev f42 : Instr := ⟨.lea .q .rcx { base := some .rsp, disp := 24 }, 5⟩
abbrev f47 (d : Val) : Instr := ⟨.call (.rel d), 5⟩
abbrev f52 : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
abbrev f55 : Instr := ⟨.jcc .ne 10, 2⟩
abbrev f57 : Instr := ⟨.mov .q (.reg .rdx) (.mem { base := some .rsp, disp := 24 }), 5⟩
abbrev f62 : Instr := ⟨.mov .q (.reg .r9) (.mem { base := some .rsp, disp := 32 }), 5⟩
abbrev f67 : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
abbrev f70 : Instr := ⟨.jcc .ne 8, 2⟩
abbrev f72 : Instr := ⟨.mov .q (.reg .rcx) (.mem { base := some .rsp, disp := 40 }), 5⟩
abbrev f77 : Instr := ⟨.mov .q (.mem { base := some .rcx }) (.reg .rdx), 3⟩
abbrev f80 : Instr := ⟨.bin .add .q (.reg .rsp) (.imm 56), 4⟩
abbrev f84 : Instr := ⟨.ret, 1⟩

def fProgram (d : Val) : List (Nat × Instr × List UInt8) :=
  [(0, f0, [0x48, 0x83, 0xec, 0x38]),
   (4, f4, [0x48, 0x89, 0x4c, 0x24, 0x28]),
   (9, f9, [0x48, 0x8b, 0x36]),
   (12, f12, [0x48, 0x8b, 0x12]),
   (15, f15, [0x48, 0x89, 0x34, 0x24]),
   (19, f19, [0x48, 0xc7, 0x44, 0x24, 0x08, 0x02, 0x00, 0x00, 0x00]),
   (28, f28, [0x48, 0x89, 0x54, 0x24, 0x10]),
   (33, f33, [0x48, 0x8d, 0x34, 0x24]),
   (37, f37, [0x48, 0x8d, 0x54, 0x24, 0x10]),
   (42, f42, [0x48, 0x8d, 0x4c, 0x24, 0x18]),
   (47, f47 d, [0xe8, 0x00, 0x00, 0x00, 0x00]),
   (52, f52, [0x48, 0x85, 0xc0]),
   (55, f55, [0x75, 0x0a]),
   (57, f57, [0x48, 0x8b, 0x54, 0x24, 0x18]),
   (62, f62, [0x4c, 0x8b, 0x4c, 0x24, 0x20]),
   (67, f67, [0x48, 0x85, 0xc0]),
   (70, f70, [0x75, 0x08]),
   (72, f72, [0x48, 0x8b, 0x4c, 0x24, 0x28]),
   (77, f77, [0x48, 0x89, 0x11]),
   (80, f80, [0x48, 0x83, 0xc4, 0x38]),
   (84, f84, [0xc3])]

abbrev t0 : Instr := ⟨.bin .sub .q (.reg .rsp) (.imm 8), 4⟩
abbrev t4 (d : Val) : Instr := ⟨.call (.rel d), 5⟩
abbrev t9 : Instr := ⟨.bin .add .q (.reg .rsp) (.imm 8), 4⟩
abbrev t13 : Instr := ⟨.ret, 1⟩

def tProgram (d : Val) : List (Nat × Instr × List UInt8) :=
  [(0, t0, [0x48, 0x83, 0xec, 0x08]),
   (4, t4 d, [0xe8, 0x00, 0x00, 0x00, 0x00]),
   (9, t9, [0x48, 0x83, 0xc4, 0x08]),
   (13, t13, [0xc3])]

def program (g : Bool) (d : Val) := if g then tProgram d else fProgram d
def instrAt (g : Bool) (d : Val) (o : Nat) :=
  ((program g d).find? (·.1 == o)).map (·.2.1)
theorem encoded (g : Bool) (d : Val) :
    (program g d).flatMap (·.2.2) = (raw g).data.toList := by cases g <;> rfl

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
  chosen : g = decide (a.fork = .gloas)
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

end Lantern.Proofs.X86_64.GetAncestor
