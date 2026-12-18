import LanternProofs.X86_64.lantern_node_eth1_check.Frame
import LanternProofs.X86_64.lantern_trie_hp.Steps
import LanternProofs.StoreJustifiedCheckpointState
import LanternModels.X86_64.lantern_store_justified_checkpoint_stateImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.StoreJustifiedCheckpointState

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.StoreJustifiedCheckpointState Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

abbrev contract := spec



abbrev imageBytes : Preset → ByteArray
  | .mainnet => lantern_store_justified_checkpoint_state.bytes0
  | .minimal => lantern_store_justified_checkpoint_state.bytes1

abbrev stepBound (_ : Memory) (a : Args) := budget a

def amount (p : Preset) : BitVec 8 := if p = .mainnet then 5 else 3

abbrev i0 : Instr := ⟨.push .q (.reg .rbx), 1⟩
abbrev i1 : Instr := ⟨.push .q (.reg .rbp), 1⟩
abbrev i2 : Instr := ⟨.push .q (.reg .r12), 2⟩
abbrev i3 : Instr := ⟨.push .q (.reg .r13), 2⟩
abbrev i4 : Instr := ⟨.push .q (.reg .r14), 2⟩
abbrev i5 : Instr := ⟨.push .q (.reg .r15), 2⟩
abbrev i6 : Instr := ⟨.bin .sub .q (.reg .rsp) (.imm 40), 4⟩
abbrev i7 : Instr := ⟨.mov .q (.reg .r13) (.mem { base := some .rdi, disp := 288 }), 7⟩
abbrev i8 : Instr := ⟨.mov .q (.reg .r12) (.mem { base := some .rdi, disp := 280 }), 7⟩
abbrev i9 : Instr := ⟨.bin .add .q (.reg .r12) (.reg .rdi), 3⟩
abbrev i10 (p : Preset) : Instr := ⟨.mov .q (.reg .r15) (.mem { base := some .rsi, disp := addr (GetTotalActiveBalance.validatorsOffset p+8) }), 7⟩
abbrev i11 (p : Preset) : Instr := ⟨.mov .q (.reg .r14) (.mem { base := some .rsi, disp := addr (GetTotalActiveBalance.validatorsOffset p) }), 7⟩
abbrev i12 : Instr := ⟨.bin .add .q (.reg .r14) (.reg .rsi), 3⟩
abbrev i13 : Instr := ⟨.bin .cmp .q (.reg .r15) (.reg .r13), 3⟩
abbrev i14 : Instr := ⟨.jcc .a (259), 6⟩
abbrev i15 : Instr := ⟨.mov .q (.reg .rcx) (.mem { base := some .rsi, disp := 48 }), 4⟩
abbrev i16 (p : Preset) : Instr := ⟨.shift .shr .q (.reg .rcx) (.imm8 (amount p)), 4⟩
abbrev i17 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
abbrev i18 : Instr := ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩
abbrev i19 : Instr := ⟨.mov .q (.reg .r8) (.reg .r14), 3⟩
abbrev i20 : Instr := ⟨.bin .cmp .q (.reg .rdx) (.reg .r15), 3⟩
abbrev i21 : Instr := ⟨.jcc .ae (56), 2⟩
abbrev i22 : Instr := ⟨.bin .xor .q (.reg .r9) (.reg .r9), 3⟩
abbrev i23 : Instr := ⟨.bin .cmp .q (.mem { base := some .r8, disp := 104 }) (.reg .rcx), 4⟩
abbrev i24 : Instr := ⟨.jcc .a (20), 2⟩
abbrev i25 : Instr := ⟨.bin .cmp .q (.mem { base := some .r8, disp := 112 }) (.reg .rcx), 4⟩
abbrev i26 : Instr := ⟨.jcc .be (14), 2⟩
abbrev i27 : Instr := ⟨.bin .cmp .b (.mem { base := some .r8, disp := 88 }) (.imm 0), 5⟩
abbrev i28 : Instr := ⟨.jcc .ne (7), 2⟩
abbrev i29 : Instr := ⟨.mov .q (.reg .r9) (.imm 1), 7⟩
abbrev i30 : Instr := ⟨.bin .test .q (.reg .r9) (.reg .r9), 3⟩
abbrev i31 : Instr := ⟨.jcc .e (10), 2⟩
abbrev i32 : Instr := ⟨.bin .add .q (.reg .rax) (.mem { base := some .r8, disp := 80 }), 4⟩
abbrev i33 : Instr := ⟨.jcc .b (175), 6⟩
abbrev i34 : Instr := ⟨.bin .add .q (.reg .r8) (.imm 128), 7⟩
abbrev i35 : Instr := ⟨.un .inc .q (.reg .rdx), 3⟩
abbrev i36 : Instr := ⟨.jmp (.rel (-61)), 2⟩
abbrev i37 : Instr := ⟨.mov .q (.reg .r9) (.imm 1000000000), 7⟩
abbrev i38 : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .r9), 3⟩
abbrev i39 : Instr := ⟨.cmov .b .q .rax (.reg .r9), 4⟩
abbrev i40 : Instr := ⟨.mov .q (.mem { base := some .rdi, disp := 256 }) (.reg .rax), 7⟩
abbrev i41 : Instr := ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩
abbrev i42 : Instr := ⟨.bin .cmp .q (.reg .rdx) (.reg .r13), 3⟩
abbrev i43 : Instr := ⟨.jcc .ae (81), 2⟩
abbrev i44 : Instr := ⟨.mov .q (.reg .rsi) (.mem { base := some .r12, disp := 24 }), 5⟩
abbrev i45 : Instr := ⟨.bin .and .d (.reg .rsi) (.imm 26), 3⟩
abbrev i46 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
abbrev i47 : Instr := ⟨.bin .cmp .q (.reg .rdx) (.reg .r15), 3⟩
abbrev i48 : Instr := ⟨.jcc .ae (47), 2⟩
abbrev i49 : Instr := ⟨.bin .xor .q (.reg .r9) (.reg .r9), 3⟩
abbrev i50 : Instr := ⟨.bin .cmp .q (.mem { base := some .r14, disp := 104 }) (.reg .rcx), 4⟩
abbrev i51 : Instr := ⟨.jcc .a (20), 2⟩
abbrev i52 : Instr := ⟨.bin .cmp .q (.mem { base := some .r14, disp := 112 }) (.reg .rcx), 4⟩
abbrev i53 : Instr := ⟨.jcc .be (14), 2⟩
abbrev i54 : Instr := ⟨.bin .cmp .b (.mem { base := some .r14, disp := 88 }) (.imm 0), 5⟩
abbrev i55 : Instr := ⟨.jcc .ne (7), 2⟩
abbrev i56 : Instr := ⟨.mov .q (.reg .r9) (.imm 1), 7⟩
abbrev i57 : Instr := ⟨.bin .or .q (.reg .rsi) (.imm 4), 4⟩
abbrev i58 : Instr := ⟨.bin .or .q (.reg .rsi) (.reg .r9), 3⟩
abbrev i59 : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .r14, disp := 80 }), 4⟩
abbrev i60 : Instr := ⟨.bin .add .q (.reg .r14) (.imm 128), 7⟩
abbrev i61 : Instr := ⟨.mov .q (.mem { base := some .r12, disp := 16 }) (.reg .rax), 5⟩
abbrev i62 : Instr := ⟨.mov .q (.mem { base := some .r12, disp := 24 }) (.reg .rsi), 5⟩
abbrev i63 : Instr := ⟨.bin .add .q (.reg .r12) (.imm 32), 4⟩
abbrev i64 : Instr := ⟨.un .inc .q (.reg .rdx), 3⟩
abbrev i65 : Instr := ⟨.jmp (.rel (-86)), 2⟩
abbrev i66 : Instr := ⟨.lea .q .rax { base := some .rdi, disp := 216 }, 7⟩
abbrev i67 : Instr := ⟨.lea .q .rcx { base := some .rdi, disp := 24 }, 4⟩
abbrev i68 : Instr := ⟨.vload .dqu .x0 { base := some .rcx }, 4⟩
abbrev i69 : Instr := ⟨.vload .dqu .x1 { base := some .rcx, disp := 16 }, 5⟩
abbrev i70 : Instr := ⟨.vstore .dqu { base := some .rax } .x0, 4⟩
abbrev i71 : Instr := ⟨.vstore .dqu { base := some .rax, disp := 16 } .x1, 5⟩
abbrev i72 : Instr := ⟨.mov .q (.reg .r11) (.mem { base := some .rcx, disp := 32 }), 4⟩
abbrev i73 : Instr := ⟨.mov .q (.mem { base := some .rax, disp := 32 }) (.reg .r11), 4⟩
abbrev i74 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
abbrev i75 : Instr := ⟨.bin .add .q (.reg .rsp) (.imm 40), 4⟩
abbrev i76 : Instr := ⟨.pop .q (.reg .r15), 2⟩
abbrev i77 : Instr := ⟨.pop .q (.reg .r14), 2⟩
abbrev i78 : Instr := ⟨.pop .q (.reg .r13), 2⟩
abbrev i79 : Instr := ⟨.pop .q (.reg .r12), 2⟩
abbrev i80 : Instr := ⟨.pop .q (.reg .rbp), 1⟩
abbrev i81 : Instr := ⟨.pop .q (.reg .rbx), 1⟩
abbrev i82 : Instr := ⟨.ret, 1⟩
abbrev i83 : Instr := ⟨.mov .d (.reg .rax) (.imm 4), 5⟩
abbrev i84 : Instr := ⟨.bin .add .q (.reg .rsp) (.imm 40), 4⟩
abbrev i85 : Instr := ⟨.pop .q (.reg .r15), 2⟩
abbrev i86 : Instr := ⟨.pop .q (.reg .r14), 2⟩
abbrev i87 : Instr := ⟨.pop .q (.reg .r13), 2⟩
abbrev i88 : Instr := ⟨.pop .q (.reg .r12), 2⟩
abbrev i89 : Instr := ⟨.pop .q (.reg .rbp), 1⟩
abbrev i90 : Instr := ⟨.pop .q (.reg .rbx), 1⟩
abbrev i91 : Instr := ⟨.ret, 1⟩
abbrev i92 : Instr := ⟨.mov .d (.reg .rax) (.imm 1), 5⟩
abbrev i93 : Instr := ⟨.bin .add .q (.reg .rsp) (.imm 40), 4⟩
abbrev i94 : Instr := ⟨.pop .q (.reg .r15), 2⟩
abbrev i95 : Instr := ⟨.pop .q (.reg .r14), 2⟩
abbrev i96 : Instr := ⟨.pop .q (.reg .r13), 2⟩
abbrev i97 : Instr := ⟨.pop .q (.reg .r12), 2⟩
abbrev i98 : Instr := ⟨.pop .q (.reg .rbp), 1⟩
abbrev i99 : Instr := ⟨.pop .q (.reg .rbx), 1⟩
abbrev i100 : Instr := ⟨.ret, 1⟩

def program (p : Preset) : List (Nat × Instr × List UInt8) :=
  [(0, i0, [0x53]),
   (1, i1, [0x55]),
   (2, i2, [0x41,0x54]),
   (4, i3, [0x41,0x55]),
   (6, i4, [0x41,0x56]),
   (8, i5, [0x41,0x57]),
   (10, i6, [0x48,0x83,0xec,0x28]),
   (14, i7, [0x4c,0x8b,0xaf,0x20,0x1,0x0,0x0]),
   (21, i8, [0x4c,0x8b,0xa7,0x18,0x1,0x0,0x0]),
   (28, i9, [0x49,0x1,0xfc]),
   (31, (i10 p), if p = .mainnet then [0x4c,0x8b,0xbe,0x30,0x1,0x8,0x0] else [0x4c,0x8b,0xbe,0x30,0x11,0x0,0x0]),
   (38, (i11 p), if p = .mainnet then [0x4c,0x8b,0xb6,0x28,0x1,0x8,0x0] else [0x4c,0x8b,0xb6,0x28,0x11,0x0,0x0]),
   (45, i12, [0x49,0x1,0xf6]),
   (48, i13, [0x4d,0x39,0xef]),
   (51, i14, [0xf,0x87,0x3,0x1,0x0,0x0]),
   (57, i15, [0x48,0x8b,0x4e,0x30]),
   (61, (i16 p), if p = .mainnet then [0x48,0xc1,0xe9,0x5] else [0x48,0xc1,0xe9,0x3]),
   (65, i17, [0x31,0xc0]),
   (67, i18, [0x31,0xd2]),
   (69, i19, [0x4d,0x89,0xf0]),
   (72, i20, [0x4c,0x39,0xfa]),
   (75, i21, [0x73,0x38]),
   (77, i22, [0x4d,0x31,0xc9]),
   (80, i23, [0x49,0x39,0x48,0x68]),
   (84, i24, [0x77,0x14]),
   (86, i25, [0x49,0x39,0x48,0x70]),
   (90, i26, [0x76,0xe]),
   (92, i27, [0x41,0x80,0x78,0x58,0x0]),
   (97, i28, [0x75,0x7]),
   (99, i29, [0x49,0xc7,0xc1,0x1,0x0,0x0,0x0]),
   (106, i30, [0x4d,0x85,0xc9]),
   (109, i31, [0x74,0xa]),
   (111, i32, [0x49,0x3,0x40,0x50]),
   (115, i33, [0xf,0x82,0xaf,0x0,0x0,0x0]),
   (121, i34, [0x49,0x81,0xc0,0x80,0x0,0x0,0x0]),
   (128, i35, [0x48,0xff,0xc2]),
   (131, i36, [0xeb,0xc3]),
   (133, i37, [0x49,0xc7,0xc1,0x0,0xca,0x9a,0x3b]),
   (140, i38, [0x4c,0x39,0xc8]),
   (143, i39, [0x49,0xf,0x42,0xc1]),
   (147, i40, [0x48,0x89,0x87,0x0,0x1,0x0,0x0]),
   (154, i41, [0x31,0xd2]),
   (156, i42, [0x4c,0x39,0xea]),
   (159, i43, [0x73,0x51]),
   (161, i44, [0x49,0x8b,0x74,0x24,0x18]),
   (166, i45, [0x83,0xe6,0x1a]),
   (169, i46, [0x31,0xc0]),
   (171, i47, [0x4c,0x39,0xfa]),
   (174, i48, [0x73,0x2f]),
   (176, i49, [0x4d,0x31,0xc9]),
   (179, i50, [0x49,0x39,0x4e,0x68]),
   (183, i51, [0x77,0x14]),
   (185, i52, [0x49,0x39,0x4e,0x70]),
   (189, i53, [0x76,0xe]),
   (191, i54, [0x41,0x80,0x7e,0x58,0x0]),
   (196, i55, [0x75,0x7]),
   (198, i56, [0x49,0xc7,0xc1,0x1,0x0,0x0,0x0]),
   (205, i57, [0x48,0x83,0xce,0x4]),
   (209, i58, [0x4c,0x9,0xce]),
   (212, i59, [0x49,0x8b,0x46,0x50]),
   (216, i60, [0x49,0x81,0xc6,0x80,0x0,0x0,0x0]),
   (223, i61, [0x49,0x89,0x44,0x24,0x10]),
   (228, i62, [0x49,0x89,0x74,0x24,0x18]),
   (233, i63, [0x49,0x83,0xc4,0x20]),
   (237, i64, [0x48,0xff,0xc2]),
   (240, i65, [0xeb,0xaa]),
   (242, i66, [0x48,0x8d,0x87,0xd8,0x0,0x0,0x0]),
   (249, i67, [0x48,0x8d,0x4f,0x18]),
   (253, i68, [0xf3,0xf,0x6f,0x1]),
   (257, i69, [0xf3,0xf,0x6f,0x49,0x10]),
   (262, i70, [0xf3,0xf,0x7f,0x0]),
   (266, i71, [0xf3,0xf,0x7f,0x48,0x10]),
   (271, i72, [0x4c,0x8b,0x59,0x20]),
   (275, i73, [0x4c,0x89,0x58,0x20]),
   (279, i74, [0x31,0xc0]),
   (281, i75, [0x48,0x83,0xc4,0x28]),
   (285, i76, [0x41,0x5f]),
   (287, i77, [0x41,0x5e]),
   (289, i78, [0x41,0x5d]),
   (291, i79, [0x41,0x5c]),
   (293, i80, [0x5d]),
   (294, i81, [0x5b]),
   (295, i82, [0xc3]),
   (296, i83, [0xb8,0x4,0x0,0x0,0x0]),
   (301, i84, [0x48,0x83,0xc4,0x28]),
   (305, i85, [0x41,0x5f]),
   (307, i86, [0x41,0x5e]),
   (309, i87, [0x41,0x5d]),
   (311, i88, [0x41,0x5c]),
   (313, i89, [0x5d]),
   (314, i90, [0x5b]),
   (315, i91, [0xc3]),
   (316, i92, [0xb8,0x1,0x0,0x0,0x0]),
   (321, i93, [0x48,0x83,0xc4,0x28]),
   (325, i94, [0x41,0x5f]),
   (327, i95, [0x41,0x5e]),
   (329, i96, [0x41,0x5d]),
   (331, i97, [0x41,0x5c]),
   (333, i98, [0x5d]),
   (334, i99, [0x5b]),
   (335, i100, [0xc3])]

theorem encodingMatches (p : Preset) :
    (program p).flatMap (·.2.2) = (imageBytes p).data.toList := by cases p <;> decide

def instrAt (p : Preset) (offset : Nat) : Option Instr :=
  ((program p).find? (·.1 == offset)).map (·.2.1)

theorem bodySize (p : Preset) : (imageBytes p).size = 336 := by cases p <;> decide

def floatingState (s : Cpu) := (s.mxcsr,s.mmx)

structure Image (e : Env) (p : Preset) : Prop where
  offset : e.entryOffset = 0
  size : e.textSize = (imageBytes p).size
  bound : e.bound = 96
  valid : e.valid = True
  fetch : e.fetch = fetchAt (imageBytes p) (instrAt p) e.base
  loaded : e.loaded = bytesLoaded (imageBytes p) e.base

def admitted (e : Env) (m : Memory) (a : Args) : Prop :=
  Image e a.preset ∧ Admissible (argsList a) (contract.readable m a) (contract.writable m a) e m

/-- Data accesses extending `Lantern.Models.X86_64.dataAccesses` with 16-byte `movdqu`
loads (`vload`) and stores (`vstore`) so SSE2 memory accesses are tracked accurately. -/
def fnDataAccesses (i : Instr) (s : Cpu) : Option (List DataAccess) :=
  let nr := s.rip + BitVec.ofNat 64 i.len
  match i.op with
  | .vload _ _ ea => some [⟨false, ea.addr s nr, 16⟩]
  | .vstore _ ea _ => some [⟨true, ea.addr s nr, 16⟩]
  | _ => dataAccesses i s

def fnAccessOf (i : Instr) (s : Cpu) : List DataAccess :=
  (fnDataAccesses i s).getD []

def fnAccessList (obs : List (Cpu × Instr)) : List DataAccess :=
  obs.flatMap fun x => fnAccessOf x.2 x.1

def fnDataBytes (e : Env) (write : Bool) (obs : List (Cpu × Instr)) : List Lantern.Reference.Address :=
  (((fnAccessList obs).filter (·.write == write)).flatMap DataAccess.addresses).filter
    fun p => !(decide (Lantern.Proofs.X86_64.Contract.stack e p)) && !(decide (code e p))

def fnProject (e : Env) (f : Cpu) (trace : List (Val × Instr)) : Lantern.Contract.Run :=
  let obs := observe e.cpu (trace.map Prod.snd)
  { status := (f.regs.get .rax).toNat
    after := f.mem.read
    reads := fnDataBytes e false obs
    writes := fnDataBytes e true obs
    calls := calls e obs
    effects := []
    stack := stackUse e obs
    steps := trace.length }

def fnExec (e : Env) (f : Cpu) (run : Lantern.Contract.Run) : Prop :=
  ∃ trace, Run e.fetch e.cpu trace f ∧ closes 0 trace = true ∧ run = fnProject e f trace

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := Cpu
  admissible := admitted
  stack := stack
  exec := fnExec
  returned e f := Returned e f ∧ floatingState f = floatingState e.cpu
  samePublic := SamePublic

theorem encodedFetch {p : Preset} {e : Env} {s : Cpu} {off : Nat} {i : Instr}
    (h : Image e p) (hl : bytesLoaded (imageBytes p) e.base s.mem)
    (pc : s.rip = e.base + addr off) (hi : (instrAt p) off = some i)
    (fits : off + i.len ≤ (imageBytes p).size) : e.fetch s = some i := by
  rw [h.fetch]
  exact fetchAt_of_loaded (imageBytes p) (instrAt p) e.base s off i hl pc hi fits (by have := bodySize p; omega)


abbrev Log := List (Val × Instr)

def Runs (e : Env) (m : Memory) (a : Args) (s : Cpu) (tr : Log) (acc : List DataAccess) : Prop :=
  ∃ f, Run e.fetch s tr f ∧ closes 0 tr = true ∧ machine.returned e f ∧
    contract.result m a (f.regs.get .rax).toNat f.mem.read ∧
    (∀ q, ¬Writable a q → ¬stack e q → f.mem.read q = m q) ∧
    ((f.regs.get .rax).toNat ≠ 0 → ∀ q, Within a.store a.storeBytes q → f.mem.read q = m q) ∧
    fnAccessList (observe s (tr.map Prod.snd)) = acc ∧ calls e (observe s (tr.map Prod.snd)) = [] ∧
    (∀ x ∈ observe s (tr.map Prod.snd), (e.cpu.regs.get .rsp+8-x.1.regs.get .rsp).toNat ≤ 96)

def Fragment (e : Env) (m : Memory) (a : Args) (s b : Cpu) (off : Nat) (op : Instr)
    (items : List DataAccess) : Prop :=
  ∀ ⦃rest acc⦄, Runs e m a b rest acc →
    Runs e m a s ((e.base+addr off, op)::rest) (items ++ acc)

theorem prepend {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {s t : Cpu} {i : Nat} (live : s.ms = none) (pc : s.rip = e.base + addr i)
    (bytes : bytesLoaded (imageBytes a.preset) e.base s.mem)
    {op : Instr} (found : instrAt a.preset i = some op)
    (fits : i + op.len ≤ 336) (ht : t = step op s)
    (nr : isReturn op = false) (nc : isCall op = false) (nm : callName e s op = none)
    {items : List DataAccess} (acc : fnAccessOf op s = items)
    (height : (e.cpu.regs.get .rsp+8-s.regs.get .rsp).toNat ≤ 96) :
    Fragment e m a s t i op items := by
  intro rest remaining tail
  obtain ⟨f,walk,closed,abi,status,frame,rollback,data,callsTail,sp⟩ := tail
  have obs : observe s (((e.base+addr i,op)::rest).map Prod.snd) =
      (s,op)::observe t (rest.map Prod.snd) := by
    rw [ht]; rfl
  refine ⟨f,?_,?_,abi,status,frame,rollback,?_,?_,?_⟩
  · rw [← pc]
    refine .step live (encodedFetch ha.1 bytes pc found (by rw [bodySize]; exact fits)) ?_
    rw [← ht]; exact walk
  · simp only [closes, nr,nc, Bool.false_eq_true,ite_false,closed]
  · rw [obs]
    change fnAccessOf op s ++ fnAccessList _ = _
    rw [acc,data]
  · rw [obs]
    simp only [calls,List.filterMap_cons,nm]
    exact callsTail
  · intro x hx; rw [obs,List.mem_cons] at hx
    rcases hx with rfl|hx
    · exact height
    · exact sp x hx

end Lantern.X86_64.StoreJustifiedCheckpointState
