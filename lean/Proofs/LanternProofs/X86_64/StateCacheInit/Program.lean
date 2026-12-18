import LanternProofs.X86_64.SrLayout
import LanternProofs.X86_64.BalanceChurn.Program
import LanternProofs.X86_64.lantern_node_eth1_check.Frame
import LanternProofs.X86_64.lantern_trie_hp.Steps
import LanternProofs.StateCacheInit
import LanternModels.X86_64.lantern_state_cache_initImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.StateCacheInit

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.StateCacheInit Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

abbrev stepBound (_ : Memory) (a : Args) := budget a

def displacement (e : Env) (a : Args) := addr a.table - (e.base+20)

def byte (d : Val) (j : Nat) := (d >>> (8*j)).toNat.toUInt8

def patched (d : Val) (calls : Bool) : ByteArray := ⟨#[
  0x48,0x83,0xec,0x28,0x48,0x89,0x3c,0x24,0x48,0x89,0x74,0x24,
  0x08,0x48,0x8d,0x35,byte d 0,byte d 1,byte d 2,byte d 3,0x48,0x8d,0x54,0x24,
  0x10,0x31,0xc9,0xe8,(if calls then 0xb0 else 0),(if calls then 0xfe else 0),(if calls then 0xff else 0),(if calls then 0xff else 0),0x48,0x8b,0x3c,0x24,
  0x48,0x8b,0x74,0x24,0x08,0x48,0x8b,0x44,0x24,0x10,0x48,0x39,
  0x06,0x72,0x29,0x48,0x8b,0x07,0x48,0x89,0x46,0x08,0x48,0xc7,
  0x46,0x10,0x00,0x00,0x00,0x00,0x48,0x8d,0x4e,0x18,0x48,0x8d,
  0x35,(if calls then byte (d-57) 0 else 0),(if calls then byte (d-57) 1 else 0),(if calls then byte (d-57) 2 else 0),(if calls then byte (d-57) 3 else 0),0x48,0x8d,0x54,0x24,0x10,0xe8,(if calls then 0x79 else 0),
  (if calls then 0xfe else 0),(if calls then 0xff else 0),(if calls then 0xff else 0),0x48,0x83,0xc4,0x28,0xc3,0xb8,0x01,0x00,0x00,
  0x00,0x48,0x83,0xc4,0x28,0xc3]⟩

theorem template : patched 0 false = lantern_state_cache_init.bytes0 := by decide

def imageBytes (d : Val) := patched d true

abbrev i0 : Instr := ⟨.bin .sub .q (.reg .rsp) (.imm 40),4⟩
abbrev i1 : Instr := ⟨.mov .q (.mem { base := some .rsp }) (.reg .rdi),4⟩
abbrev i2 : Instr := ⟨.mov .q (.mem { base := some .rsp, disp := 8 }) (.reg .rsi),5⟩
abbrev i3 (d : Val) : Instr := ⟨.lea .q .rsi { ripRel := true, disp := d },7⟩
abbrev i4 : Instr := ⟨.lea .q .rdx { base := some .rsp, disp := 16 },5⟩
abbrev i5 : Instr := ⟨.bin .xor .d (.reg .rcx) (.reg .rcx),2⟩
abbrev i6 : Instr := ⟨.call (.rel (-336)),5⟩
abbrev i7 : Instr := ⟨.mov .q (.reg .rdi) (.mem { base := some .rsp }),4⟩
abbrev i8 : Instr := ⟨.mov .q (.reg .rsi) (.mem { base := some .rsp, disp := 8 }),5⟩
abbrev i9 : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rsp, disp := 16 }),5⟩
abbrev i10 : Instr := ⟨.bin .cmp .q (.mem { base := some .rsi }) (.reg .rax),3⟩
abbrev i11 : Instr := ⟨.jcc .b 41,2⟩
abbrev i12 : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rdi }),3⟩
abbrev i13 : Instr := ⟨.mov .q (.mem { base := some .rsi, disp := 8 }) (.reg .rax),4⟩
abbrev i14 : Instr := ⟨.mov .q (.mem { base := some .rsi, disp := 16 }) (.imm 0),8⟩
abbrev i15 : Instr := ⟨.lea .q .rcx { base := some .rsi, disp := 24 },4⟩
abbrev i16 (d : Val) : Instr := ⟨.lea .q .rsi { ripRel := true, disp := d - 57 },7⟩
abbrev i17 : Instr := ⟨.lea .q .rdx { base := some .rsp, disp := 16 },5⟩
abbrev i18 : Instr := ⟨.call (.rel (-391)),5⟩
abbrev i19 : Instr := ⟨.bin .add .q (.reg .rsp) (.imm 40),4⟩
abbrev i20 : Instr := ⟨.ret,1⟩
abbrev i21 : Instr := ⟨.mov .d (.reg .rax) (.imm 1),5⟩
abbrev i22 : Instr := ⟨.bin .add .q (.reg .rsp) (.imm 40),4⟩
abbrev i23 : Instr := ⟨.ret,1⟩

def program (d : Val) : List (Nat × Instr × List UInt8) :=
  [(0,i0,[0x48,0x83,0xec,0x28]),
   (4,i1,[0x48,0x89,0x3c,0x24]),
   (8,i2,[0x48,0x89,0x74,0x24,0x08]),
   (13,i3 d,[0x48,0x8d,0x35,byte d 0,byte d 1,byte d 2,byte d 3]),
   (20,i4,[0x48,0x8d,0x54,0x24,0x10]),
   (25,i5,[0x31,0xc9]),
   (27,i6,[0xe8,0xb0,0xfe,0xff,0xff]),
   (32,i7,[0x48,0x8b,0x3c,0x24]),
   (36,i8,[0x48,0x8b,0x74,0x24,0x08]),
   (41,i9,[0x48,0x8b,0x44,0x24,0x10]),
   (46,i10,[0x48,0x39,0x06]),
   (49,i11,[0x72,0x29]),
   (51,i12,[0x48,0x8b,0x07]),
   (54,i13,[0x48,0x89,0x46,0x08]),
   (58,i14,[0x48,0xc7,0x46,0x10,0x00,0x00,0x00,0x00]),
   (66,i15,[0x48,0x8d,0x4e,0x18]),
   (70,i16 d,[0x48,0x8d,0x35,byte (d-57) 0,byte (d-57) 1,byte (d-57) 2,byte (d-57) 3]),
   (77,i17,[0x48,0x8d,0x54,0x24,0x10]),
   (82,i18,[0xe8,0x79,0xfe,0xff,0xff]),
   (87,i19,[0x48,0x83,0xc4,0x28]),
   (91,i20,[0xc3]),
   (92,i21,[0xb8,0x01,0x00,0x00,0x00]),
   (97,i22,[0x48,0x83,0xc4,0x28]),
   (101,i23,[0xc3])]

theorem encodingMatches (d : Val) : (program d).flatMap (·.2.2) = (imageBytes d).data.toList := by rfl

def instrAt (d : Val) (offset : Nat) : Option Instr :=
  ((program d).find? (·.1 == offset)).map (·.2.1)

theorem bodySize (d : Val) : (imageBytes d).size = 102 := by rfl

def floatingState (s : Cpu) := (s.xmm, s.mxcsr, s.mmx)

def target (e : Env) := e.base - 304
def innerCode (e : Env) (q : Val) := (q - target e).toNat < SrLayout.imageBytes.size
def linkedFetch (e : Env) (a : Args) (s : Cpu) :=
  if (s.rip - e.base).toNat < (imageBytes (displacement e a)).size then fetchAt (imageBytes (displacement e a)) (instrAt (displacement e a)) e.base s
  else fetchAt SrLayout.imageBytes SrLayout.instrAt (target e) s

structure Image (e : Env) (a : Args) : Prop where
  offset : e.entryOffset = 0
  size : e.textSize = (imageBytes (displacement e a)).size
  bound : e.bound = 144
  valid : e.valid = True
  fetch : e.fetch = linkedFetch e a
  loaded : e.loaded = bytesLoaded (imageBytes (displacement e a)) e.base
  placed : 304 ≤ e.base.toNat ∧ e.base.toNat + 102 ≤ 2^64
  signed : ((displacement e a).truncate 32).signExtend 64 = displacement e a
  signed2 : ((displacement e a - 57).truncate 32).signExtend 64 = displacement e a - 57
  sub : bytesLoaded SrLayout.imageBytes (target e) e.cpu.mem
  apart : ∀ q, innerCode e q → ¬stack e q ∧ ¬Writable a q
  perm : ∀ q, innerCode e q → e.authority.readable q ∧ e.authority.executable q
  name : e.calleeName (target e) = "lantern_sr_layout"

def admitted (e : Env) (m : Memory) (a : Args) : Prop :=
  Image e a ∧ Admissible (argsList a) (Readable a) (Writable a) e m

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := Cpu
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ floatingState f = floatingState e.cpu
  samePublic := SamePublic

theorem encodedFetch {a : Args} {e : Env} {s : Cpu} {off : Nat} {i : Instr}
    (h : Image e a) (hl : bytesLoaded (imageBytes (displacement e a)) e.base s.mem)
    (pc : s.rip = e.base + addr off) (hi : ((instrAt (displacement e a))) off = some i)
    (fits : off + i.len ≤ (imageBytes (displacement e a)).size) : e.fetch s = some i := by
  rw [h.fetch,linkedFetch,ite_eq_left]
  rotate_left
  · rw [pc,BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat,bodySize]
    rw [bodySize] at fits
    have pos : 0 < i.len := by
      have all : ∀ x ∈ (program (displacement e a)), 0 < x.2.1.len := by
        simp [program,i0,i1,i2,i3,i4,i5,i6,i7,i8,i9,i10,i11,i12,i13,i14,i15,i16,i17,i18,i19,i20,i21,i22,i23]
      unfold instrAt at hi
      cases eq : (program (displacement e a)).find? (·.1 == off) with
      | none => simp [eq] at hi
      | some v =>
        rw [eq, Option.map_some] at hi
        rw [← Option.some.inj hi]
        exact all v (List.mem_of_find?_eq_some eq)
    omega
  exact fetchAt_of_loaded (imageBytes (displacement e a)) ((instrAt (displacement e a))) e.base s off i hl pc hi fits (by have := bodySize (displacement e a); omega)


abbrev Log := List (Val × Instr)

def Runs (e : Env) (m : Memory) (a : Args) (s : Cpu) (tr : Log) (acc : List DataAccess) (names : List String) : Prop :=
  ∃ f, Run e.fetch s tr f ∧ closes 0 tr = true ∧ machine.returned e f ∧
    spec.result m a (f.regs.get .rax).toNat f.mem.read ∧
    (∀ q, ¬Writable a q → ¬stack e q → f.mem.read q = m q) ∧
    accessList (observe s (tr.map Prod.snd)) = acc ∧ calls e (observe s (tr.map Prod.snd)) = names ∧
    (∀ x ∈ observe s (tr.map Prod.snd), (e.cpu.regs.get .rsp+8-x.1.regs.get .rsp).toNat ≤ 144)

def Fragment (e : Env) (m : Memory) (a : Args) (s b : Cpu) (off : Nat) (op : Instr)
    (items : List DataAccess) : Prop :=
  ∀ ⦃rest acc names⦄, Runs e m a b rest acc names →
    Runs e m a s ((e.base+addr off, op)::rest) (items ++ acc) names

theorem prepend {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {s t : Cpu} {i : Nat} (live : s.ms = none) (pc : s.rip = e.base + addr i)
    (bytes : bytesLoaded (imageBytes (displacement e a)) e.base s.mem)
    {op : Instr} (found : (instrAt (displacement e a)) i = some op)
    (fits : i + op.len ≤ 102) (ht : t = step op s)
    (nr : isReturn op = false) (nc : isCall op = false) (nm : callName e s op = none)
    {items : List DataAccess} (acc : accessOf op s = items)
    (height : (e.cpu.regs.get .rsp+8-s.regs.get .rsp).toNat ≤ 144) :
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

end Lantern.X86_64.StateCacheInit
