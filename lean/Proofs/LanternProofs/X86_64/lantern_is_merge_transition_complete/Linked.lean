import LanternReference.IsMergeTransitionComplete
import LanternModels.X86_64.lantern_is_merge_transition_completeImage
import LanternProofs.X86_64.lantern_all_zero.Execution

/-! Exact Bellatrix x86-64 wrapper instruction bytes and linked all-zero transfers. -/
namespace Lantern.Proofs.X86_64.lantern_is_merge_transition_complete

open X86 Lantern.Models Lantern.Models.X86_64.lantern_is_merge_transition_complete
open Lantern.Reference Lantern.Reference.IsMergeTransitionComplete
open Lantern.Proofs.X86_64.Helpers
set_option maxRecDepth 10000

def objectBytes : Preset → ByteArray
  | .mainnet => bytes0
  | .minimal => bytes1

def refBytes (p : Preset) (off count : Nat) : List UInt8 :=
  (objectBytes p).data.toList.drop off |>.take count

def callSites : List Nat := [0x34, 0x5d, 0x92, 0xbb]

def leafBase (base : Val) : Val := base - 32#64

def callDisp (off : Nat) : Val := 0#64 - addr (off + 37)

theorem callTarget (base : Val) {off : Nat} (h : off ∈ callSites) :
    base + addr off + 5#64 + callDisp off = leafBase base ∧
      ((callDisp off).setWidth 32).signExtend 64 = callDisp off := by
  simp only [callSites, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> constructor <;>
    simp [addr, leafBase, callDisp] <;> bv_omega

def program (preset : Preset) : List (Nat × Instr × List UInt8) := [
  (0x0, ⟨.push .q (.reg .rbx), 1⟩, [0x53]),
  (0x1, ⟨.push .q (.reg .rbp), 1⟩, [0x55]),
  (0x2, ⟨.push .q (.reg .r12), 2⟩, [0x41, 0x54]),
  (0x4, ⟨.push .q (.reg .r13), 2⟩, [0x41, 0x55]),
  (0x6, ⟨.push .q (.reg .r14), 2⟩, [0x41, 0x56]),
  (0x8, ⟨.push .q (.reg .r15), 2⟩, [0x41, 0x57]),
  (0xa, ⟨.bin .sub .q (.reg .rsp) (.imm 0x48#64), 4⟩, [0x48, 0x83, 0xec, 0x48]),
  (0xe, ⟨.mov .q (.mem { base := some .rsp, disp := 0x20#64 }) (.reg .rsi), 5⟩, [0x48, 0x89, 0x74, 0x24, 0x20]),
  (0x13, ⟨.bin .add .q (.reg .rdi) (.mem { base := some .rdi, disp := addr (headerPart preset) }), 7⟩, refBytes preset 19 7),
  (0x1a, ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩, [0x48, 0x89, 0xfb]),
  (0x1d, ⟨.lea .q .rdi { base := some .rbx, disp := 0x8#64 }, 4⟩, [0x48, 0x8d, 0x7b, 0x08]),
  (0x21, ⟨.mov .q (.mem { base := some .rsp, disp := 0x28#64 }) (.imm 0x194#64), 9⟩, [0x48, 0xc7, 0x44, 0x24, 0x28, 0x94, 0x01, 0x00, 0x00]),
  (0x2a, ⟨.lea .q .rsi { base := some .rsp, disp := 0x28#64 }, 5⟩, [0x48, 0x8d, 0x74, 0x24, 0x28]),
  (0x2f, ⟨.lea .q .rdx { base := some .rsp, disp := 0x30#64 }, 5⟩, [0x48, 0x8d, 0x54, 0x24, 0x30]),
  (0x34, ⟨.call (.rel (callDisp 0x34)), 5⟩, [0xe8, 0xa7, 0xff, 0xff, 0xff]),
  (0x39, ⟨.mov .q (.reg .rax) (.mem { base := some .rsp, disp := 0x30#64 }), 5⟩, [0x48, 0x8b, 0x44, 0x24, 0x30]),
  (0x3e, ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩, [0x48, 0x85, 0xc0]),
  (0x41, ⟨.jcc .e 0x59#64, 2⟩, [0x74, 0x59]),
  (0x43, ⟨.lea .q .rdi { base := some .rbx, disp := 0x1a0#64 }, 7⟩, [0x48, 0x8d, 0xbb, 0xa0, 0x01, 0x00, 0x00]),
  (0x4a, ⟨.mov .q (.mem { base := some .rsp, disp := 0x28#64 }) (.imm 0x20#64), 9⟩, [0x48, 0xc7, 0x44, 0x24, 0x28, 0x20, 0x00, 0x00, 0x00]),
  (0x53, ⟨.lea .q .rsi { base := some .rsp, disp := 0x28#64 }, 5⟩, [0x48, 0x8d, 0x74, 0x24, 0x28]),
  (0x58, ⟨.lea .q .rdx { base := some .rsp, disp := 0x30#64 }, 5⟩, [0x48, 0x8d, 0x54, 0x24, 0x30]),
  (0x5d, ⟨.call (.rel (callDisp 0x5d)), 5⟩, [0xe8, 0x7e, 0xff, 0xff, 0xff]),
  (0x62, ⟨.mov .q (.reg .rax) (.mem { base := some .rsp, disp := 0x30#64 }), 5⟩, [0x48, 0x8b, 0x44, 0x24, 0x30]),
  (0x67, ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩, [0x48, 0x85, 0xc0]),
  (0x6a, ⟨.jcc .e 0x30#64, 2⟩, [0x74, 0x30]),
  (0x6c, ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩, [0x31, 0xc0]),
  (0x6e, ⟨.bin .cmp .q (.mem { base := some .rbx, disp := 0x1c8#64 }) (.imm 0x0#64), 8⟩, [0x48, 0x83, 0xbb, 0xc8, 0x01, 0x00, 0x00, 0x00]),
  (0x76, ⟨.jcc .ne 0x24#64, 2⟩, [0x75, 0x24]),
  (0x78, ⟨.lea .q .rdi { base := some .rbx, disp := 0x1d0#64 }, 7⟩, [0x48, 0x8d, 0xbb, 0xd0, 0x01, 0x00, 0x00]),
  (0x7f, ⟨.mov .q (.mem { base := some .rsp, disp := 0x28#64 }) (.imm 0x40#64), 9⟩, [0x48, 0xc7, 0x44, 0x24, 0x28, 0x40, 0x00, 0x00, 0x00]),
  (0x88, ⟨.lea .q .rsi { base := some .rsp, disp := 0x28#64 }, 5⟩, [0x48, 0x8d, 0x74, 0x24, 0x28]),
  (0x8d, ⟨.lea .q .rdx { base := some .rsp, disp := 0x30#64 }, 5⟩, [0x48, 0x8d, 0x54, 0x24, 0x30]),
  (0x92, ⟨.call (.rel (callDisp 0x92)), 5⟩, [0xe8, 0x49, 0xff, 0xff, 0xff]),
  (0x97, ⟨.mov .q (.reg .rax) (.mem { base := some .rsp, disp := 0x30#64 }), 5⟩, [0x48, 0x8b, 0x44, 0x24, 0x30]),
  (0x9c, ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩, [0x48, 0x85, 0xc0]),
  (0x9f, ⟨.jcc .e 0x24#64, 2⟩, [0x74, 0x24]),
  (0xa1, ⟨.lea .q .rdi { base := some .rbx, disp := 0x210#64 }, 7⟩, [0x48, 0x8d, 0xbb, 0x10, 0x02, 0x00, 0x00]),
  (0xa8, ⟨.mov .q (.mem { base := some .rsp, disp := 0x28#64 }) (.imm 0x20#64), 9⟩, [0x48, 0xc7, 0x44, 0x24, 0x28, 0x20, 0x00, 0x00, 0x00]),
  (0xb1, ⟨.lea .q .rsi { base := some .rsp, disp := 0x28#64 }, 5⟩, [0x48, 0x8d, 0x74, 0x24, 0x28]),
  (0xb6, ⟨.lea .q .rdx { base := some .rsp, disp := 0x30#64 }, 5⟩, [0x48, 0x8d, 0x54, 0x24, 0x30]),
  (0xbb, ⟨.call (.rel (callDisp 0xbb)), 5⟩, [0xe8, 0x20, 0xff, 0xff, 0xff]),
  (0xc0, ⟨.mov .q (.reg .rax) (.mem { base := some .rsp, disp := 0x30#64 }), 5⟩, [0x48, 0x8b, 0x44, 0x24, 0x30]),
  (0xc5, ⟨.bin .xor .d (.reg .rax) (.imm 0x1#64), 3⟩, [0x83, 0xf0, 0x01]),
  (0xc8, ⟨.mov .q (.reg .rcx) (.mem { base := some .rsp, disp := 0x20#64 }), 5⟩, [0x48, 0x8b, 0x4c, 0x24, 0x20]),
  (0xcd, ⟨.mov .q (.mem { base := some .rcx, disp := 0x0#64 }) (.reg .rax), 3⟩, [0x48, 0x89, 0x01]),
  (0xd0, ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩, [0x31, 0xc0]),
  (0xd2, ⟨.bin .add .q (.reg .rsp) (.imm 0x48#64), 4⟩, [0x48, 0x83, 0xc4, 0x48]),
  (0xd6, ⟨.pop .q (.reg .r15), 2⟩, [0x41, 0x5f]),
  (0xd8, ⟨.pop .q (.reg .r14), 2⟩, [0x41, 0x5e]),
  (0xda, ⟨.pop .q (.reg .r13), 2⟩, [0x41, 0x5d]),
  (0xdc, ⟨.pop .q (.reg .r12), 2⟩, [0x41, 0x5c]),
  (0xde, ⟨.pop .q (.reg .rbp), 1⟩, [0x5d]),
  (0xdf, ⟨.pop .q (.reg .rbx), 1⟩, [0x5b]),
  (0xe0, ⟨.ret, 1⟩, [0xc3])
]

def linkedBytes (preset : Preset) : ByteArray :=
  ⟨(program preset |>.flatMap fun row => row.2.2).toArray⟩

def unrelocatedBytes (preset : Preset) : ByteArray :=
  ⟨((program preset).flatMap fun row =>
    if callSites.contains row.1 then [0xe8, 0, 0, 0, 0] else row.2.2).toArray⟩

theorem programEncoding (preset : Preset) :
    unrelocatedBytes preset = objectBytes preset ∧
    ((program preset).map fun row => (row.1, row.2.1.len)) =
      ((program preset).map fun row => (row.1, row.2.2.length)) := by
  cases preset <;> decide

theorem linkedSize (p : Preset) : (linkedBytes p).size = 225 := by
  cases p <;> decide

def instrAt (preset : Preset) (off : Nat) : Option Instr :=
  ((program preset).find? (·.1 == off)).map fun row => row.2.1

def fetch (preset : Preset) (base : Val) (s : Cpu) : Option Instr :=
  if (s.rip - base).toNat < (linkedBytes preset).size then
    fetchAt (linkedBytes preset) (instrAt preset) base s
  else
    fetchAt Lantern.Models.X86_64.lantern_all_zero.bytes0
      Lantern.Proofs.X86_64.lantern_all_zero.instrAt (leafBase base) s

def loaded (preset : Preset) (base : Val) (m : Mem) : Prop :=
  bytesLoaded (linkedBytes preset) base m ∧
    bytesLoaded Lantern.Models.X86_64.lantern_all_zero.bytes0 (leafBase base) m

end Lantern.Proofs.X86_64.lantern_is_merge_transition_complete
