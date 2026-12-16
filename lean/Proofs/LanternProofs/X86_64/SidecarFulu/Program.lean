import LanternProofs.X86_64.SidecarGloas.Witness
import LanternProofs.X86_64.BuilderPaymentQuorum.Program
import LanternReference.SidecarCall
import LanternModels.X86_64.lantern_verify_data_column_sidecarImage
import LanternProofs.X86_64.lantern_get_blob_parameters.Equal

namespace Lantern.Proofs.X86_64.SidecarFulu

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.VerifyDataColumnSidecar
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

abbrev contract := fuluSpec
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

def stepBound (_m : Memory) (_a : Args) := 293
def len (_g : Bool) : Nat := 110
def resume (_g : Bool) : Nat := 63
def depth (_g : Bool) : Nat := 72

def objBytes (g : Bool) :=
  if g then lantern_verify_data_column_sidecar.bytes2 else lantern_verify_data_column_sidecar.bytes0

def linkedBytes (g : Bool) (d : Val) : ByteArray :=
  let o := resume g
  (objBytes g).extract 0 (o-4) ++ ByteArray.mk #[UInt8.ofNat d.toNat, UInt8.ofNat (d.toNat >>> 8),
    UInt8.ofNat (d.toNat >>> 16), UInt8.ofNat (d.toNat >>> 24)] ++ (objBytes g).extract o (len g)

theorem linkedSize (g : Bool) (d : Val) : (linkedBytes g d).size = len g := by
  cases g <;> rfl

abbrev f0 : Instr := ⟨.bin .sub .q (.reg .rsp) (.imm 56), 4⟩
abbrev f4 : Instr := ⟨.mov .q (.mem { base := some .rsp, disp := 24 }) (.reg .rdi), 5⟩
abbrev f9 : Instr := ⟨.mov .q (.mem { base := some .rsp, disp := 32 }) (.reg .rdx), 5⟩
abbrev f14 : Instr := ⟨.mov .q (.mem { base := some .rdx }) (.imm 0), 7⟩
abbrev f21 : Instr := ⟨.bin .cmp .q (.mem { base := some .rdi, disp := 8 }) (.imm 128), 8⟩
abbrev f29 : Instr := ⟨.jcc .ae 72, 2⟩
abbrev f31 : Instr := ⟨.bin .cmp .q (.mem { base := some .rdi, disp := 40 }) (.imm 0), 5⟩
abbrev f36 : Instr := ⟨.jcc .e 65, 2⟩
abbrev f38 : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rdi, disp := 64 }), 4⟩
abbrev f42 : Instr := ⟨.shift .shr .q (.reg .rax) (.imm8 5#8), 4⟩
abbrev f46 : Instr := ⟨.mov .q (.mem { base := some .rsp }) (.reg .rax), 4⟩
abbrev f50 : Instr := ⟨.mov .q (.reg .rdi) (.reg .rsp), 3⟩
abbrev f53 : Instr := ⟨.lea .q .rdx { base := some .rsp, disp := 8#64 }, 5⟩
abbrev f58 (d : Val) : Instr := ⟨.call (.rel d), 5⟩
abbrev f63 : Instr := ⟨.mov .q (.reg .rdi) (.mem { base := some .rsp, disp := 24 }), 5⟩
abbrev f68 : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rdi, disp := 40 }), 4⟩
abbrev f72 : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem { base := some .rsp, disp := 16 }), 5⟩
abbrev f77 : Instr := ⟨.jcc .a 24, 2⟩
abbrev f79 : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem { base := some .rdi, disp := 24 }), 4⟩
abbrev f83 : Instr := ⟨.jcc .ne 18, 2⟩
abbrev f85 : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem { base := some .rdi, disp := 56 }), 4⟩
abbrev f89 : Instr := ⟨.jcc .ne 12, 2⟩
abbrev f91 : Instr := ⟨.mov .q (.reg .rdx) (.mem { base := some .rsp, disp := 32 }), 5⟩
abbrev f96 : Instr := ⟨.mov .q (.mem { base := some .rdx }) (.imm 1), 7⟩
abbrev f103 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
abbrev f105 : Instr := ⟨.bin .add .q (.reg .rsp) (.imm 56), 4⟩
abbrev f109 : Instr := ⟨.ret, 1⟩

def fProgram (d : Val) : List (Nat × Instr × List UInt8) :=
  [(0, f0, [0x48, 0x83, 0xec, 0x38]),
   (4, f4, [0x48, 0x89, 0x7c, 0x24, 0x18]),
   (9, f9, [0x48, 0x89, 0x54, 0x24, 0x20]),
   (14, f14, [0x48, 0xc7, 0x2, 0x0, 0x0, 0x0, 0x0]),
   (21, f21, [0x48, 0x81, 0x7f, 0x8, 0x80, 0x0, 0x0, 0x0]),
   (29, f29, [0x73, 0x48]),
   (31, f31, [0x48, 0x83, 0x7f, 0x28, 0x0]),
   (36, f36, [0x74, 0x41]),
   (38, f38, [0x48, 0x8b, 0x47, 0x40]),
   (42, f42, [0x48, 0xc1, 0xe8, 0x5]),
   (46, f46, [0x48, 0x89, 0x4, 0x24]),
   (50, f50, [0x48, 0x89, 0xe7]),
   (53, f53, [0x48, 0x8d, 0x54, 0x24, 0x8]),
   (58, f58 d, [0xe8, 0x0, 0x0, 0x0, 0x0]),
   (63, f63, [0x48, 0x8b, 0x7c, 0x24, 0x18]),
   (68, f68, [0x48, 0x8b, 0x47, 0x28]),
   (72, f72, [0x48, 0x3b, 0x44, 0x24, 0x10]),
   (77, f77, [0x77, 0x18]),
   (79, f79, [0x48, 0x3b, 0x47, 0x18]),
   (83, f83, [0x75, 0x12]),
   (85, f85, [0x48, 0x3b, 0x47, 0x38]),
   (89, f89, [0x75, 0xc]),
   (91, f91, [0x48, 0x8b, 0x54, 0x24, 0x20]),
   (96, f96, [0x48, 0xc7, 0x2, 0x1, 0x0, 0x0, 0x0]),
   (103, f103, [0x31, 0xc0]),
   (105, f105, [0x48, 0x83, 0xc4, 0x38]),
   (109, f109, [0xc3])]

abbrev t42 : Instr := ⟨.shift .shr .q (.reg .rax) (.imm8 3#8), 4⟩

def tProgram (d : Val) : List (Nat × Instr × List UInt8) :=
  [(0, f0, [0x48, 0x83, 0xec, 0x38]),
   (4, f4, [0x48, 0x89, 0x7c, 0x24, 0x18]),
   (9, f9, [0x48, 0x89, 0x54, 0x24, 0x20]),
   (14, f14, [0x48, 0xc7, 0x2, 0x0, 0x0, 0x0, 0x0]),
   (21, f21, [0x48, 0x81, 0x7f, 0x8, 0x80, 0x0, 0x0, 0x0]),
   (29, f29, [0x73, 0x48]),
   (31, f31, [0x48, 0x83, 0x7f, 0x28, 0x0]),
   (36, f36, [0x74, 0x41]),
   (38, f38, [0x48, 0x8b, 0x47, 0x40]),
   (42, t42, [0x48, 0xc1, 0xe8, 0x3]),
   (46, f46, [0x48, 0x89, 0x4, 0x24]),
   (50, f50, [0x48, 0x89, 0xe7]),
   (53, f53, [0x48, 0x8d, 0x54, 0x24, 0x8]),
   (58, f58 d, [0xe8, 0x0, 0x0, 0x0, 0x0]),
   (63, f63, [0x48, 0x8b, 0x7c, 0x24, 0x18]),
   (68, f68, [0x48, 0x8b, 0x47, 0x28]),
   (72, f72, [0x48, 0x3b, 0x44, 0x24, 0x10]),
   (77, f77, [0x77, 0x18]),
   (79, f79, [0x48, 0x3b, 0x47, 0x18]),
   (83, f83, [0x75, 0x12]),
   (85, f85, [0x48, 0x3b, 0x47, 0x38]),
   (89, f89, [0x75, 0xc]),
   (91, f91, [0x48, 0x8b, 0x54, 0x24, 0x20]),
   (96, f96, [0x48, 0xc7, 0x2, 0x1, 0x0, 0x0, 0x0]),
   (103, f103, [0x31, 0xc0]),
   (105, f105, [0x48, 0x83, 0xc4, 0x38]),
   (109, f109, [0xc3])]

def program (g : Bool) (d : Val) := if g then tProgram d else fProgram d
def instrAt (g : Bool) (d : Val) (o : Nat) :=
  ((program g d).find? (·.1 == o)).map (·.2.1)
theorem encoded (g : Bool) (d : Val) :
    (program g d).flatMap (·.2.2) = (objBytes g).data.toList := by cases g <;> rfl

def disp (g : Bool) (e : Contract.Env) (c : Val) := c - (e.base + addr (resume g))

def child (e : Contract.Env) (c : Val) (_a : Args) (s : Cpu) : Contract.Env :=
  let b := lantern_get_blob_parameters.bytes0
  {e with
    base := c, textSize := b.size, entryOffset := 0, cpu := s, bound := 8,
    valid := True, fetch := fetchAt b (lantern_get_blob_parameters.instrAt) c,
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
  name : e.calleeName c = "lantern_get_blob_parameters"
  canon : canonical c = true
  perm : ∀ q, (q - c).toNat < 77 →
    e.authority.readable q ∧ e.authority.executable q ∧ ¬e.authority.writable q
  disjoint : ∀ p, code e p → ¬(p - c).toNat < 77
  code : e.fetch = fetch g e a c
  loaded : e.loaded = (fun mem => bytesLoaded (linkedBytes g (disp g e c)) e.base mem ∧
    (child e c a e.cpu).loaded mem)

abbrev Valid (e : Contract.Env) (m : Memory) (a : Args) :=
  Admissible (argsList a) (contract.readable m a) (contract.writable m a) e m

end Lantern.Proofs.X86_64.SidecarFulu
