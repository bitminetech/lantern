import LanternProofs.X86_64.ProduceInSlashing
import LanternProofs.X86_64.BalanceChurn.Program
import LanternProofs.X86_64.lantern_node_eth1_check.Frame
import LanternProofs.X86_64.lantern_trie_hp.Steps
import LanternProofs.ProduceSlashed
import LanternModels.X86_64.lantern_produce_slashedImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.ProduceSlashed

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ProduceSlashed Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

abbrev imageBytes : ByteArray := ⟨lantern_produce_slashed.bytes0.data.set! 68 0x48⟩
abbrev stepBound (_ : Memory) (a : Args) := budget a

abbrev i0 : Instr := ⟨.push .q (.reg .rbx), 1⟩
abbrev i1 : Instr := ⟨.push .q (.reg .rbp), 1⟩
abbrev i2 : Instr := ⟨.push .q (.reg .r12), 2⟩
abbrev i3 : Instr := ⟨.push .q (.reg .r13), 2⟩
abbrev i4 : Instr := ⟨.push .q (.reg .r14), 2⟩
abbrev i5 : Instr := ⟨.push .q (.reg .r15), 2⟩
abbrev i6 : Instr := ⟨.bin .sub .q (.reg .rsp) (.imm 40), 4⟩
abbrev i7 : Instr := ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩
abbrev i8 : Instr := ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩
abbrev i9 : Instr := ⟨.mov .q (.reg .r12) (.mem { base := some .rdx }), 3⟩
abbrev i10 : Instr := ⟨.mov .q (.reg .r13) (.reg .rcx), 3⟩
abbrev i11 : Instr := ⟨.bin .test .q (.reg .r12) (.reg .r12), 3⟩
abbrev i12 : Instr := ⟨.jcc .e (68), 2⟩
abbrev i13 : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rbp }), 4⟩
abbrev i14 : Instr := ⟨.bin .cmp .q (.reg .rax) (.imm 5), 4⟩
abbrev i15 : Instr := ⟨.jcc .ne (11), 2⟩
abbrev i16 : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rbx }), 3⟩
abbrev i17 : Instr := ⟨.bin .cmp .q (.mem { base := some .rbp, disp := 24 }) (.reg .rax), 4⟩
abbrev i18 : Instr := ⟨.jcc .e (53), 2⟩
abbrev i19 : Instr := ⟨.jmp (.rel (27)), 2⟩
abbrev i20 : Instr := ⟨.bin .cmp .q (.reg .rax) (.imm 6), 4⟩
abbrev i21 : Instr := ⟨.jcc .ne (21), 2⟩
abbrev i22 : Instr := ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩
abbrev i23 : Instr := ⟨.mov .q (.reg .rsi) (.reg .rbp), 3⟩
abbrev i24 : Instr := ⟨.mov .q (.reg .rdx) (.reg .r13), 3⟩
abbrev i25 : Instr := ⟨.call (.rel 72), 5⟩
abbrev i26 : Instr := ⟨.bin .cmp .q (.mem { base := some .r13 }) (.imm 0), 5⟩
abbrev i27 : Instr := ⟨.jcc .ne (24), 2⟩
abbrev i28 : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rbp, disp := 8 }), 4⟩
abbrev i29 : Instr := ⟨.bin .add .q (.reg .rax) (.imm 23), 4⟩
abbrev i30 : Instr := ⟨.bin .and .q (.reg .rax) (.imm (-8)), 4⟩
abbrev i31 : Instr := ⟨.bin .sub .q (.reg .r12) (.reg .rax), 3⟩
abbrev i32 : Instr := ⟨.bin .add .q (.reg .rbp) (.reg .rax), 3⟩
abbrev i33 : Instr := ⟨.jmp (.rel (-73)), 2⟩
abbrev i34 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
abbrev i35 : Instr := ⟨.jmp (.rel (5)), 2⟩
abbrev i36 : Instr := ⟨.mov .d (.reg .rax) (.imm 1), 5⟩
abbrev i37 : Instr := ⟨.mov .q (.mem { base := some .r13 }) (.reg .rax), 4⟩
abbrev i38 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
abbrev i39 : Instr := ⟨.bin .add .q (.reg .rsp) (.imm 40), 4⟩
abbrev i40 : Instr := ⟨.pop .q (.reg .r15), 2⟩
abbrev i41 : Instr := ⟨.pop .q (.reg .r14), 2⟩
abbrev i42 : Instr := ⟨.pop .q (.reg .r13), 2⟩
abbrev i43 : Instr := ⟨.pop .q (.reg .r12), 2⟩
abbrev i44 : Instr := ⟨.pop .q (.reg .rbp), 1⟩
abbrev i45 : Instr := ⟨.pop .q (.reg .rbx), 1⟩
abbrev i46 : Instr := ⟨.ret, 1⟩

def program : List (Nat × Instr × List UInt8) :=
  [(0, i0, [0x53]),
   (1, i1, [0x55]),
   (2, i2, [0x41, 0x54]),
   (4, i3, [0x41, 0x55]),
   (6, i4, [0x41, 0x56]),
   (8, i5, [0x41, 0x57]),
   (10, i6, [0x48, 0x83, 0xec, 0x28]),
   (14, i7, [0x48, 0x89, 0xfb]),
   (17, i8, [0x48, 0x89, 0xf5]),
   (20, i9, [0x4c, 0x8b, 0x22]),
   (23, i10, [0x49, 0x89, 0xcd]),
   (26, i11, [0x4d, 0x85, 0xe4]),
   (29, i12, [0x74, 0x44]),
   (31, i13, [0x48, 0x8b, 0x45, 0x00]),
   (35, i14, [0x48, 0x83, 0xf8, 0x05]),
   (39, i15, [0x75, 0x0b]),
   (41, i16, [0x48, 0x8b, 0x03]),
   (44, i17, [0x48, 0x39, 0x45, 0x18]),
   (48, i18, [0x74, 0x35]),
   (50, i19, [0xeb, 0x1b]),
   (52, i20, [0x48, 0x83, 0xf8, 0x06]),
   (56, i21, [0x75, 0x15]),
   (58, i22, [0x48, 0x89, 0xdf]),
   (61, i23, [0x48, 0x89, 0xee]),
   (64, i24, [0x4c, 0x89, 0xea]),
   (67, i25, [0xe8, 0x48, 0x00, 0x00, 0x00]),
   (72, i26, [0x49, 0x83, 0x7d, 0x00, 0x00]),
   (77, i27, [0x75, 0x18]),
   (79, i28, [0x48, 0x8b, 0x45, 0x08]),
   (83, i29, [0x48, 0x83, 0xc0, 0x17]),
   (87, i30, [0x48, 0x83, 0xe0, 0xf8]),
   (91, i31, [0x49, 0x29, 0xc4]),
   (94, i32, [0x48, 0x01, 0xc5]),
   (97, i33, [0xeb, 0xb7]),
   (99, i34, [0x31, 0xc0]),
   (101, i35, [0xeb, 0x05]),
   (103, i36, [0xb8, 0x01, 0x00, 0x00, 0x00]),
   (108, i37, [0x49, 0x89, 0x45, 0x00]),
   (112, i38, [0x31, 0xc0]),
   (114, i39, [0x48, 0x83, 0xc4, 0x28]),
   (118, i40, [0x41, 0x5f]),
   (120, i41, [0x41, 0x5e]),
   (122, i42, [0x41, 0x5d]),
   (124, i43, [0x41, 0x5c]),
   (126, i44, [0x5d]),
   (127, i45, [0x5b]),
   (128, i46, [0xc3])]

theorem encodingMatches : (program).flatMap (·.2.2) = imageBytes.data.toList := by decide

def instrAt (offset : Nat) : Option Instr :=
  ((program).find? (·.1 == offset)).map (·.2.1)

theorem bodySize : imageBytes.size = 129 := by decide

def floatingState (s : Cpu) := (s.xmm, s.mxcsr, s.mmx)

def target (e : Env) := e.base + 144
def innerCode (e : Env) (q : Val) := (q - target e).toNat < ProduceInSlashing.imageBytes.size
def linkedFetch (e : Env) (s : Cpu) :=
  if (s.rip - e.base).toNat < imageBytes.size then fetchAt imageBytes instrAt e.base s
  else fetchAt ProduceInSlashing.imageBytes ProduceInSlashing.instrAt (target e) s

structure Image (e : Env) (a : Args) : Prop where
  offset : e.entryOffset = 0
  size : e.textSize = imageBytes.size
  bound : e.bound = 104
  valid : e.valid = True
  fetch : e.fetch = linkedFetch e
  loaded : e.loaded = bytesLoaded imageBytes e.base
  placed : e.base.toNat + 239 ≤ 2^64
  sub : bytesLoaded ProduceInSlashing.imageBytes (target e) e.cpu.mem
  apart : ∀ q, innerCode e q → ¬stack e q ∧ ¬Within a.out 8 q
  perm : ∀ q, innerCode e q → e.authority.readable q ∧ e.authority.executable q
  name : e.calleeName (target e) = "lantern_produce_in_slashing"

def admitted (e : Env) (m : Memory) (a : Args) : Prop :=
  Image e a ∧ Admissible (argsList a) (Readable a) (Within a.out 8) e m

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := Cpu
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ floatingState f = floatingState e.cpu
  samePublic := SamePublic

theorem encodedFetch {a : Args} {e : Env} {s : Cpu} {off : Nat} {i : Instr}
    (h : Image e a) (hl : bytesLoaded imageBytes e.base s.mem)
    (pc : s.rip = e.base + addr off) (hi : (instrAt) off = some i)
    (fits : off + i.len ≤ imageBytes.size) : e.fetch s = some i := by
  rw [h.fetch,linkedFetch,ite_eq_left]
  rotate_left
  · rw [pc,BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat,bodySize]
    rw [bodySize] at fits
    have pos : 0 < i.len := by
      have all : ∀ x ∈ program, 0 < x.2.1.len := by decide
      unfold instrAt at hi
      cases eq : program.find? (·.1 == off) with
      | none => simp [eq] at hi
      | some v =>
        rw [eq, Option.map_some] at hi
        rw [← Option.some.inj hi]
        exact all v (List.mem_of_find?_eq_some eq)
    omega
  exact fetchAt_of_loaded imageBytes (instrAt) e.base s off i hl pc hi fits (by have := bodySize; omega)


abbrev Log := List (Val × Instr)

def Runs (e : Env) (m : Memory) (a : Args) (s : Cpu) (tr : Log) (acc : List DataAccess) (names : List String) : Prop :=
  ∃ f, Run e.fetch s tr f ∧ closes 0 tr = true ∧ machine.returned e f ∧
    spec.result m a (f.regs.get .rax).toNat f.mem.read ∧
    (∀ q, ¬Within a.out 8 q → ¬stack e q → f.mem.read q = m q) ∧
    accessList (observe s (tr.map Prod.snd)) = acc ∧ calls e (observe s (tr.map Prod.snd)) = names ∧
    (∀ x ∈ observe s (tr.map Prod.snd), (e.cpu.regs.get .rsp+8-x.1.regs.get .rsp).toNat ≤ 104)

def Fragment (e : Env) (m : Memory) (a : Args) (s b : Cpu) (off : Nat) (op : Instr)
    (items : List DataAccess) : Prop :=
  ∀ ⦃rest acc names⦄, Runs e m a b rest acc names →
    Runs e m a s ((e.base+addr off, op)::rest) (items ++ acc) names

theorem prepend {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {s t : Cpu} {i : Nat} (live : s.ms = none) (pc : s.rip = e.base + addr i)
    (bytes : bytesLoaded imageBytes e.base s.mem)
    {op : Instr} (found : instrAt i = some op)
    (fits : i + op.len ≤ 129) (ht : t = step op s)
    (nr : isReturn op = false) (nc : isCall op = false) (nm : callName e s op = none)
    {items : List DataAccess} (acc : accessOf op s = items)
    (height : (e.cpu.regs.get .rsp+8-s.regs.get .rsp).toNat ≤ 104) :
    Fragment e m a s t i op items := by
  intro rest remaining names tail
  obtain ⟨f,walk,closed,abi,status,frame,data,callsTail,sp⟩ := tail
  have obs : observe s (((e.base+addr i,op)::rest).map Prod.snd) =
      (s,op)::observe t (rest.map Prod.snd) := by
    rw [ht]; rfl
  refine ⟨f,?_,?_,abi,status,frame,?_,?_,?_⟩
  · rw [← pc]
    refine .step live (encodedFetch ha.1 bytes pc found (by rw [bodySize]; exact fits)) ?_
    rw [← ht]; exact walk
  · simp only [closes, nr,nc, Bool.false_eq_true,ite_false,closed]
  · rw [obs]
    change accessOf op s ++ accessList _ = _
    rw [acc,data]
  · rw [obs]
    simp only [calls,List.filterMap_cons,nm]
    exact callsTail
  · intro x hx; rw [obs,List.mem_cons] at hx
    rcases hx with rfl|hx
    · exact height
    · exact sp x hx

end Lantern.X86_64.ProduceSlashed
