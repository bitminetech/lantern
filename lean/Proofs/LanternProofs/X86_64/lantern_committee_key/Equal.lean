import LanternProofs.X86_64.lantern_validator_room.Steps
import LanternProofs.X86_64.AppLineIp4.Ops
import LanternReference.EpochReset
import LanternProofs.X86_64.lantern_seen_size.Tail
import LanternProofs.X86_64.lantern_db_size.Execution
import LanternProofs.CommitteeKey
import LanternModels.X86_64.lantern_committee_keyImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.Proofs.X86_64.lantern_committee_key

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.CommitteeKey Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 30000
set_option maxHeartbeats 4700000

open Lantern.Proofs.SeenSize (addr_exact)
open Lantern.Reference.EpochReset (Write)
open Lantern.Proofs.CommitteeKey
open lantern_db_size (put next movMemStep movImmStep successStep)

abbrev Shape := Preset
abbrev shape (a : Args) := a.preset
def imageBytes : Shape → ByteArray
  | .mainnet => lantern_committee_key.bytes0
  | .minimal => lantern_committee_key.bytes1
def lengthOf (_ : Shape) := 166
abbrev stepBound (_ : Memory) (_ : Args) : Nat := 48

private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

private abbrev contract := spec


open lantern_seen_size (load imm32)
private abbrev i0 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi}),3⟩
private abbrev i3 : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .rdi,disp := 48}),4⟩
private abbrev i7 : Instr := ⟨.bin .cmp .q (.reg .rax) (.imm 5),4⟩
private abbrev i11 : Instr := ⟨.jcc .b 26,2⟩
private abbrev i13 : Instr := ⟨.bin .sub .q (.reg .rax) (.imm 4),4⟩
private abbrev i17 : Instr := ⟨.mov .q (.reg .rsi) (.reg .rcx),3⟩
private abbrev i20 (p : Shape) : Instr := ⟨.shift .shr .q (.reg .rsi) (.imm8 (BitVec.ofNat 8 (shift p))),4⟩
private abbrev i24 : Instr := ⟨.bin .cmp .q (.reg .rsi) (.reg .rax),3⟩
private abbrev i27 : Instr := ⟨.jcc .b 74,2⟩
private abbrev i29 (p : Shape) : Instr := ⟨.shift .shl .q (.reg .rax) (.imm8 (BitVec.ofNat 8 (shift p))),4⟩
private abbrev i33 : Instr := ⟨.bin .sub .q (.reg .rax) (.imm 1),4⟩
private abbrev i37 : Instr := ⟨.jmp (.rel 2),2⟩
private abbrev i39 : Instr := zeroStatus
private abbrev i41 : Instr := ⟨.bin .cmp .q (.reg .rcx) (.reg .rax),3⟩
private abbrev i44 : Instr := ⟨.jcc .be 57,2⟩
private abbrev i46 : Instr := ⟨.bin .sub .q (.reg .rcx) (.reg .rax),3⟩
private abbrev i49 (p : Shape) : Instr := imm32 .rsi (window p)
private abbrev i54 : Instr := ⟨.bin .cmp .q (.reg .rsi) (.reg .rcx),3⟩
private abbrev i57 : Instr := ⟨.jcc .b 44,2⟩
private abbrev i59 : Instr := ⟨.bin .sub .q (.reg .rsi) (.imm 1),4⟩
private abbrev i63 : Instr := ⟨.bin .and .q (.reg .rax) (.reg .rsi),3⟩
private abbrev i66 : Instr := ⟨.shift .shl .q (.reg .rax) (.imm8 5),4⟩
private abbrev i70 : Instr := ⟨.bin .add .q (.reg .rax) (.reg .rdi),3⟩
private abbrev i73 : Instr := ⟨.mov .q (.reg .r8) (.mem {base := some .rax,disp := 184}),7⟩
private abbrev i80 : Instr := ⟨.mov .q (.reg .r9) (.mem {base := some .rax,disp := 192}),7⟩
private abbrev i87 : Instr := ⟨.mov .q (.reg .r10) (.mem {base := some .rax,disp := 200}),7⟩
private abbrev i94 : Instr := ⟨.mov .q (.reg .r11) (.mem {base := some .rax,disp := 208}),7⟩
private abbrev i101 : Instr := ⟨.jmp (.rel 12),2⟩
private abbrev i103 : Instr := ⟨.bin .xor .d (.reg .r8) (.reg .r8),3⟩
private abbrev i106 : Instr := ⟨.bin .xor .d (.reg .r9) (.reg .r9),3⟩
private abbrev i109 : Instr := ⟨.bin .xor .d (.reg .r10) (.reg .r10),3⟩
private abbrev i112 : Instr := ⟨.bin .xor .d (.reg .r11) (.reg .r11),3⟩
private abbrev i115 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdi,disp := 16}),4⟩
private abbrev i119 : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .rdi,disp := 24}),4⟩
private abbrev i123 : Instr := ⟨.mov .q (.reg .rsi) (.mem {base := some .rdi,disp := 32}),4⟩
private abbrev i127 : Instr := ⟨.mov .q (.reg .rdi) (.mem {base := some .rdi,disp := 40}),4⟩
private abbrev i131 : Instr := ⟨.mov .q (.mem {base := some .rdx,disp := 32}) (.reg .r8),4⟩
private abbrev i135 : Instr := ⟨.mov .q (.mem {base := some .rdx,disp := 40}) (.reg .r9),4⟩
private abbrev i139 : Instr := ⟨.mov .q (.mem {base := some .rdx,disp := 48}) (.reg .r10),4⟩
private abbrev i143 : Instr := ⟨.mov .q (.mem {base := some .rdx,disp := 56}) (.reg .r11),4⟩
private abbrev i147 : Instr := ⟨.mov .q (.mem {base := some .rdx,disp := 64}) (.reg .rax),4⟩
private abbrev i151 : Instr := ⟨.mov .q (.mem {base := some .rdx,disp := 72}) (.reg .rcx),4⟩
private abbrev i155 : Instr := ⟨.mov .q (.mem {base := some .rdx,disp := 80}) (.reg .rsi),4⟩
private abbrev i159 : Instr := ⟨.mov .q (.mem {base := some .rdx,disp := 88}) (.reg .rdi),4⟩
private abbrev i163 : Instr := zeroStatus
private abbrev i165 : Instr := returnInstr
def program (p : Shape) : List (Nat × Instr × List UInt8) :=
  [(0,i0,[0x48, 0x8b, 0x6]),
   (3,i3,[0x48, 0x8b, 0x4f, 0x30]),
   (7,i7,[0x48, 0x83, 0xf8, 0x5]),
   (11,i11,[0x72, 0x1a]),
   (13,i13,[0x48, 0x83, 0xe8, 0x4]),
   (17,i17,[0x48, 0x89, 0xce]),
   (20,(i20 p),[0x48, 0xc1, 0xee, if p = .mainnet then 0x5 else 0x3]),
   (24,i24,[0x48, 0x39, 0xc6]),
   (27,i27,[0x72, 0x4a]),
   (29,(i29 p),[0x48, 0xc1, 0xe0, if p = .mainnet then 0x5 else 0x3]),
   (33,i33,[0x48, 0x83, 0xe8, 0x1]),
   (37,i37,[0xeb, 0x2]),
   (39,i39,[0x31, 0xc0]),
   (41,i41,[0x48, 0x39, 0xc1]),
   (44,i44,[0x76, 0x39]),
   (46,i46,[0x48, 0x29, 0xc1]),
   (49,(i49 p),[0xbe, if p = .mainnet then 0x0 else 0x40, if p = .mainnet then 0x20 else 0x0, 0x0, 0x0]),
   (54,i54,[0x48, 0x39, 0xce]),
   (57,i57,[0x72, 0x2c]),
   (59,i59,[0x48, 0x83, 0xee, 0x1]),
   (63,i63,[0x48, 0x21, 0xf0]),
   (66,i66,[0x48, 0xc1, 0xe0, 0x5]),
   (70,i70,[0x48, 0x1, 0xf8]),
   (73,i73,[0x4c, 0x8b, 0x80, 0xb8, 0x0, 0x0, 0x0]),
   (80,i80,[0x4c, 0x8b, 0x88, 0xc0, 0x0, 0x0, 0x0]),
   (87,i87,[0x4c, 0x8b, 0x90, 0xc8, 0x0, 0x0, 0x0]),
   (94,i94,[0x4c, 0x8b, 0x98, 0xd0, 0x0, 0x0, 0x0]),
   (101,i101,[0xeb, 0xc]),
   (103,i103,[0x45, 0x31, 0xc0]),
   (106,i106,[0x45, 0x31, 0xc9]),
   (109,i109,[0x45, 0x31, 0xd2]),
   (112,i112,[0x45, 0x31, 0xdb]),
   (115,i115,[0x48, 0x8b, 0x47, 0x10]),
   (119,i119,[0x48, 0x8b, 0x4f, 0x18]),
   (123,i123,[0x48, 0x8b, 0x77, 0x20]),
   (127,i127,[0x48, 0x8b, 0x7f, 0x28]),
   (131,i131,[0x4c, 0x89, 0x42, 0x20]),
   (135,i135,[0x4c, 0x89, 0x4a, 0x28]),
   (139,i139,[0x4c, 0x89, 0x52, 0x30]),
   (143,i143,[0x4c, 0x89, 0x5a, 0x38]),
   (147,i147,[0x48, 0x89, 0x42, 0x40]),
   (151,i151,[0x48, 0x89, 0x4a, 0x48]),
   (155,i155,[0x48, 0x89, 0x72, 0x50]),
   (159,i159,[0x48, 0x89, 0x7a, 0x58]),
   (163,i163,[0x31, 0xc0]),
   (165,i165,[0xc3])]

theorem encodingMatches (p : Shape) : (program p).flatMap (·.2.2) = (imageBytes p).data.toList := by cases p <;> decide

def instrAt (p : Shape) (offset : Nat) : Option Instr :=
  ((program p).find? (·.1 == offset)).map (·.2.1)

private theorem bodySize (p : Shape) : (imageBytes p).size = lengthOf p := by cases p <;> decide

def floatingState (s : Cpu) := (s.xmm, s.mxcsr, s.mmx)

structure Image (e : Env) (p : Shape) : Prop where
  offset : e.entryOffset = 0
  size : e.textSize = (imageBytes p).size
  bound : e.bound = 8
  valid : e.valid = True
  fetch : e.fetch = fetchAt (imageBytes p) (instrAt p) e.base
  loaded : e.loaded = bytesLoaded (imageBytes p) e.base

def admitted (e : Env) (m : Memory) (a : Args) : Prop :=
  Image e (shape a) ∧ Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := Cpu
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ floatingState f = floatingState e.cpu
  samePublic := SamePublic

structure At (e : Env) (s : Cpu) (off : Nat) (mem : Mem) : Prop where
  live : s.ms = none
  pc : s.rip = e.base + addr off
  memory : s.mem = mem
  regs : ∀ g, g ≠ .rax → g ≠ .r9 → g ≠ .rdi → g ≠ .r8 → g ≠ .r10 → g ≠ .rsi → g ≠ .rcx → g ≠ .rdx → g ≠ .r11 → s.regs.get g = e.cpu.regs.get g
  direction : s.flags.df = false
  fp : floatingState s = floatingState e.cpu

private theorem At.same {e : Env} {s t : Cpu} {off len : Nat} {mem : Mem}
    (h : At e s off mem) (live : t.ms = none) (pc : t.rip = s.rip + addr len)
    (memory : t.mem = s.mem) (regs : ∀ g, g ≠ .rax → g ≠ .r9 → g ≠ .rdi → g ≠ .r8 → g ≠ .r10 → g ≠ .rsi → g ≠ .rcx → g ≠ .rdx → g ≠ .r11 → t.regs.get g = s.regs.get g)
    (direction : t.flags.df = s.flags.df) (fp : floatingState t = floatingState s) :
    At e t (off + len) mem := by
  exact ⟨live, by rw [pc, h.pc, BitVec.add_assoc, ← BitVec.ofNat_add],
    memory.trans h.memory, fun g hg hc hd he8 h10 hs hj hk h11 => (regs g hg hc hd he8 h10 hs hj hk h11).trans (h.regs g hg hc hd he8 h10 hs hj hk h11),
    direction.trans h.direction, fp.trans h.fp⟩

private theorem zeroFP {s : Cpu} (h : s.ms = none) :
    floatingState (X86.step zeroStatus s) = floatingState s := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, zeroStatus, Lantern.Proofs.X86_64.lantern_app_fork.i34,
    hlive, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand]
  rfl

private theorem returnFP {s : Cpu} (h : s.ms = none)
    (hcan : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    floatingState (X86.step returnInstr s) = floatingState s := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, returnInstr, Lantern.Proofs.X86_64.lantern_app_fork.i36,
    Op.lockIllegal, Cpu.readMem, hlive, hcan, floatingState]
  constructor <;> rfl

private theorem encodedFetch {e : Env} {s : Cpu} {off : Nat} {i : Instr}
    {p : Shape} (h : Image e p) (hl : bytesLoaded (imageBytes p) e.base s.mem)
    (pc : s.rip = e.base + addr off) (hi : (instrAt p) off = some i)
    (fits : off + i.len ≤ (imageBytes p).size) : e.fetch s = some i := by
  rw [h.fetch]
  exact fetchAt_of_loaded (imageBytes p) (instrAt p) e.base s off i hl pc hi fits (by have := bodySize p;unfold lengthOf at *;omega)

private theorem codeRetAddr (e : Env) {p : Shape} (h : Image e p) (j : Nat) (hj : j < 8) :
    stack e (e.cpu.regs.get .rsp + addr j) := by
  unfold stack stackLow
  rw [h.bound]
  change ((e.cpu.regs.get .rsp + addr j) - (e.cpu.regs.get .rsp + 8#64 - 8#64)).toNat < 8
  rw [BitVec.add_sub_cancel, BitVec.add_comm (e.cpu.regs.get .rsp), BitVec.add_sub_cancel]
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)] using hj

abbrev Log := List (Val × Instr)

def Runs (e : Env) (m : Memory) (a : Args) (s : Cpu) (tr : Log) (acc : List DataAccess) : Prop :=
  ∃ f, Run e.fetch s tr f ∧ closes 0 tr = true ∧
    Post m a (f.regs.get .rax).toNat f.mem.read ∧
    (machine.returned e f ∧ f.ms = none) ∧ accessList (observe s (tr.map Prod.snd)) = acc ∧
    calls e (observe s (tr.map Prod.snd)) = [] ∧
    (∀ x ∈ observe s (tr.map Prod.snd), x.1.regs.get .rsp = e.cpu.regs.get .rsp)

private theorem loaded {e : Env} {s : Cpu} {m : Memory} {a : Args} {i : Nat}
    (ha : admitted e m a) (h : At e s i e.cpu.mem) :
    bytesLoaded (imageBytes (shape a)) e.base s.mem := by
  rw [h.memory, ← ha.1.loaded]
  exact ha.2.loaded

private theorem At.sp {e : Env} {s : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) :
    s.regs.get .rsp = e.cpu.regs.get .rsp := h.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem write {a : Args} {e : Env} {m : Memory} (ha : admitted e m a)
    {old : Mem} (codeOK : bytesLoaded (imageBytes (shape a)) e.base old) (p v : Nat) (hf : Fits p 8) (hv : v < 2^64)
    (allow : ∀ q, Within p 8 q → Writable a q) :
    let post := old.writeSize .q (addr p) (addr v)
    bytesLoaded (imageBytes (shape a)) e.base post ∧ Write old.read p v post.read := by
  intro post
  have outside : ∀ q, ¬Within p 8 q → post.read q = old.read q :=
    writeSize_q_unchanged _ _ _ hf
  refine ⟨⟨codeOK.1,fun j => ⟨(codeOK.2 j).1,?_⟩⟩,
    ⟨⟨hv,(readLE_write8 old p (addr v) hf).trans (Nat.mod_eq_of_lt hv)⟩,outside⟩⟩
  have inCode : Lantern.Proofs.X86_64.Contract.code e (e.base + addr j.val) := by
    unfold Lantern.Proofs.X86_64.Contract.code
    rw [ha.1.size,BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have : j.val < (imageBytes (shape a)).size := j.isLt; have := bodySize (shape a);unfold lengthOf at *;omega)]
    exact j.isLt
  rw [outside _ (fun hw => ha.2.dataApart _ (allow _ hw) inCode)]
  exact (codeOK.2 j).2

private theorem prepend {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {s t : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) (bytes : bytesLoaded (imageBytes (shape a)) e.base s.mem)
    {op : Instr} (found : instrAt (shape a) i = some op)
    (fits : i + op.len ≤ lengthOf (shape a)) (ht : t = step op s)
    (nr : isReturn op = false) (nc : isCall op = false) (nm : callName e s op = none)
    {items : List DataAccess} (acc : accessOf op s = items)
    {rest : Log} {remaining : List DataAccess}
    (tail : Runs e m a t rest remaining) :
    Runs e m a s ((e.base+addr i,op)::rest) (items ++ remaining) := by
  obtain ⟨f,walk,closed,status,abi,data,callsTail,sp⟩ := tail
  have obs : observe s (((e.base+addr i,op)::rest).map Prod.snd) =
      (s,op)::observe t (rest.map Prod.snd) := by
    rw [ht]; rfl
  refine ⟨f,?_,?_,status,abi,?_,?_,?_⟩
  · rw [← h.pc]
    refine .step h.live (encodedFetch ha.1 bytes h.pc found (by rw [bodySize]; exact fits)) ?_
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
    · exact h.sp
    · exact sp _ hx

private theorem done {e : Env} {m : Memory} {a : Args} (_he : Entry m a) (ha : admitted e m a)
    (i : Nat) (op : instrAt (shape a) i = some returnInstr) (bound : i+1 ≤ lengthOf (shape a))
    (s : Cpu) {mem : Mem} (p : At e s i mem) (bytes : bytesLoaded (imageBytes (shape a)) e.base mem)
    (ok : Post m a (s.regs.get .rax).toNat mem.read) :
    Runs e m a s [(e.base + addr i,returnInstr)] [⟨false,e.cpu.regs.get .rsp,8⟩] := by
  have mem : s.mem.readSize .q (s.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [p.memory,p.sp]
    unfold Mem.readSize
    apply Mem.readN_congr
    intro j hj
    rw [ok.2 _ (ha.2.stackApart _ (codeRetAddr e ha.1 j hj)).2.2,ha.2.memory]
  have can : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true := mem.symm ▸ ha.2.returnCanonical
  let f := step returnInstr s
  obtain ⟨live,mf,pcf,dff,spf,gf⟩ := Lantern.Proofs.X86_64.lantern_app_fork.step_i36 s p.live can
  have preserved : Returned e f := by
    refine ⟨pcf.trans mem,spf.trans (congrArg (· + 8) p.sp),?_,dff.trans p.direction⟩
    intro g hg
    simp [sysvCalleeSaved] at hg
    have nr : g ≠ .rsp := by rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    refine (gf g nr).trans ?_
    apply p.regs <;> rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have post : Post m a (f.regs.get .rax).toNat f.mem.read := by
    rw [show f.regs.get .rax = _ from gf .rax (by decide),show f.mem = _ from mf.trans p.memory]
    exact ok
  refine ⟨f,?_,rfl,post,⟨⟨preserved,(returnFP p.live can).trans p.fp⟩,live⟩,?_,rfl,?_⟩
  · rw [← p.pc]
    exact .step p.live (encodedFetch ha.1 (p.memory.symm ▸ bytes) p.pc op
      (by rw [bodySize]; exact bound)) (.nil _)
  · rw [← p.sp]; rfl
  · intro x hx
    change x ∈ [(s,returnInstr)] at hx
    rw [List.mem_singleton.mp hx]
    exact p.sp


def returnData (e : Env) : List DataAccess := [⟨false,e.cpu.regs.get .rsp,8⟩]

def okAccess (e : Env) (a : Args) (x : DataAccess) : Prop :=
  x = ⟨false,e.cpu.regs.get .rsp,8⟩ ∨
  (∃ p n, Fits p n ∧ (∀ q, Within p n q → Readable a q) ∧ x = ⟨false,addr p,n⟩) ∨
  (∃ p n, Fits p n ∧ (∀ q, Within p n q → Writable a q) ∧ x = ⟨true,addr p,n⟩)

private def Allowed (e : Env) (a : Args) (xs : List DataAccess) := ∀ x ∈ xs, okAccess e a x
private theorem Allowed.add {e : Env} {a : Args} {xs : List DataAccess} {z : DataAccess}
    (h : Allowed e a xs) (ok : okAccess e a z) : Allowed e a (z :: xs) := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hy
  · exact ok
  · exact h y hy

structure Path where
  log : Log
  data : List DataAccess
def prefixPath (l : Log) (d : List DataAccess) (t : Path) : Path := ⟨l ++ t.log,d ++ t.data⟩
def Tracks (e : Env) (m : Memory) (a : Args) (s : Cpu) (p : Path) := Runs e m a s p.log p.data

private structure Safe (e : Env) (a : Args) (p : Path) (n : Nat) : Prop where
  length : p.log.length ≤ n
  access : Allowed e a p.data

private theorem Safe.extend {e : Env} {a : Args} {p : Path} {n : Nat} (h : Safe e a p n)
    (l : Log) (d : List DataAccess) (ok : Allowed e a d) :
    Safe e a (prefixPath l d p) (n+l.length) := by
  refine ⟨?_,?_⟩
  · simp only [prefixPath,List.length_append]
    have := h.length
    omega
  · intro x hx
    exact (List.mem_append.mp hx).elim (ok x) (h.access x)
private theorem Safe.raise {e : Env} {a : Args} {p : Path} {n k : Nat} (h : Safe e a p n)
    (le : n ≤ k) : Safe e a p k := ⟨Nat.le_trans h.length le,h.access⟩

private def Link (e : Env) (m : Memory) (a : Args) (s t : Cpu) (k : Nat) (op : Instr) (d : List DataAccess) :=
  ∀ {l r}, Runs e m a t l r → Runs e m a s ((e.base+addr k,op)::l) (d++r)

private theorem link {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {s t : Cpu} {k : Nat} {mem : Mem} (h : At e s k mem) (img : bytesLoaded (imageBytes (shape a)) e.base s.mem)
    {op : Instr} (found : instrAt (shape a) k = some op)
    (fits : k + op.len ≤ lengthOf (shape a)) (st : step op s = t)
    (nr : isReturn op = false) (nc : isCall op = false) (nm : callName e s op = none)
    {d : List DataAccess} (ac : accessOf op s = d) : Link e m a s t k op d :=
  fun htail => prepend ha h img found fits st.symm nr nc nm ac htail

variable {e : Env} {m : Memory} {a : Args}

private theorem preserve (t s : Cpu)
    (b : t.regs.get .rbx = s.regs.get .rbx) (bp : t.regs.get .rbp = s.regs.get .rbp)
    (sp : t.regs.get .rsp = s.regs.get .rsp) (i : t.regs.get .r12 = s.regs.get .r12)
    (j : t.regs.get .r13 = s.regs.get .r13) (k : t.regs.get .r14 = s.regs.get .r14)
    (l : t.regs.get .r15 = s.regs.get .r15) :
    ∀ g, g ≠ .rax → g ≠ .r9 → g ≠ .rdi → g ≠ .r8 → g ≠ .r10 → g ≠ .rsi → g ≠ .rcx → g ≠ .rdx → g ≠ .r11 → t.regs.get g = s.regs.get g := by
  intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
  cases g <;> first | contradiction | assumption

private theorem branchStep {s : Cpu} {off dst len : Nat} {d : Val} (c : Cc) (e : Env)
    (hpc : s.rip = e.base + addr off) (h : Live s)
    (hc : canonical (e.base + addr dst) = true) (hd : addr off + addr len + d = addr dst) (take : Bool)
    (htake : c.eval s.flags = take) :
    step ⟨.jcc c d, len⟩ s =
      { s with rip := e.base + addr (if take then dst else off + len) } := by
  have hdest : s.rip + addr len + d = e.base + addr dst := by
    rw [hpc, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.add_assoc (addr off), hd]
  rw [step_jcc c d h (fun _ => by rwa [hdest]), htake]
  cases take
  · simp [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
  · simpa using hdest

private theorem neq (x y : Val) (f : Flags) :
    Cc.eval .ne (Flags.sub .q x y f) = decide (x ≠ y) := by
  simp only [Cc.eval,Flags.sub,Flags.subResult,Flags.fromResult,Value.isZero,trunc_q]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true',beq_eq_false_iff_ne,decide_eq_true_eq,ne_eq]
  bv_omega


private theorem movRead (s : Cpu) (dst base : GPR) (off : Val) (len : Nat) (h : Live s) :
    step ⟨.mov .q (.reg dst) (.mem { base := some base, disp := off }), len⟩ s =
      next (put s dst (s.mem.readSize .q (s.regs.get base + off))) (addr len) := by
  rw [step_mov_reg_mem .q dst _ h rfl]
  simp [Ea.addr, Ea.offset, Value.writeView]


private theorem isLower {x y : Nat} (hx : x < 2^64) (hy : y < 2^64) (f : Flags) :
    Cc.eval .b (Flags.sub .q (addr x) (addr y) f) = decide (x < y) := by
  simp [Cc.eval,Flags.sub,Flags.subCF,Size.bits,uval_q,addr_exact hx,addr_exact hy]


private theorem step_jmp_rel (s : Cpu) (disp : Val) (len : Nat) (hlive : Live s)
    (hcanon : canonical (s.rip + BitVec.ofNat 64 len + disp) = true) :
    X86.step ⟨.jmp (.rel disp), len⟩ s =
      { s with rip := s.rip + BitVec.ofNat 64 len + disp } := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, Live] at hlive ⊢; exact hlive
  simp [X86.step, hstop, Cpu.setRipChecked, hcanon]


private theorem step131 (s : Cpu) (h : Live s) :
    step i131 s = next {s with mem := s.mem.writeSize .q (s.regs.get .rdx + addr 32) (s.regs.get .r8)} 4 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step135 (s : Cpu) (h : Live s) :
    step i135 s = next {s with mem := s.mem.writeSize .q (s.regs.get .rdx + addr 40) (s.regs.get .r9)} 4 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step139 (s : Cpu) (h : Live s) :
    step i139 s = next {s with mem := s.mem.writeSize .q (s.regs.get .rdx + addr 48) (s.regs.get .r10)} 4 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step143 (s : Cpu) (h : Live s) :
    step i143 s = next {s with mem := s.mem.writeSize .q (s.regs.get .rdx + addr 56) (s.regs.get .r11)} 4 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step147 (s : Cpu) (h : Live s) :
    step i147 s = next {s with mem := s.mem.writeSize .q (s.regs.get .rdx + addr 64) (s.regs.get .rax)} 4 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step151 (s : Cpu) (h : Live s) :
    step i151 s = next {s with mem := s.mem.writeSize .q (s.regs.get .rdx + addr 72) (s.regs.get .rcx)} 4 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step155 (s : Cpu) (h : Live s) :
    step i155 s = next {s with mem := s.mem.writeSize .q (s.regs.get .rdx + addr 80) (s.regs.get .rsi)} 4 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step159 (s : Cpu) (h : Live s) :
    step i159 s = next {s with mem := s.mem.writeSize .q (s.regs.get .rdx + addr 88) (s.regs.get .rdi)} 4 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step7 (s : Cpu) (h : Live s) :
    step i7 s = next {s with flags := Flags.sub .q (s.regs.get .rax) 5 s.flags} 4 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step13 (s : Cpu) (h : Live s) :
    step i13 s = next {put s .rax ((s.regs.get .rax) - 4) with flags := Flags.sub .q (s.regs.get .rax) 4 s.flags} 4 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step24 (s : Cpu) (h : Live s) :
    step i24 s = next {s with flags := Flags.sub .q (s.regs.get .rsi) (s.regs.get .rax) s.flags} 3 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step33 (s : Cpu) (h : Live s) :
    step i33 s = next {put s .rax ((s.regs.get .rax) - 1) with flags := Flags.sub .q (s.regs.get .rax) 1 s.flags} 4 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step41 (s : Cpu) (h : Live s) :
    step i41 s = next {s with flags := Flags.sub .q (s.regs.get .rcx) (s.regs.get .rax) s.flags} 3 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step46 (s : Cpu) (h : Live s) :
    step i46 s = next {put s .rcx ((s.regs.get .rcx) - (s.regs.get .rax)) with flags := Flags.sub .q (s.regs.get .rcx) (s.regs.get .rax) s.flags} 3 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step54 (s : Cpu) (h : Live s) :
    step i54 s = next {s with flags := Flags.sub .q (s.regs.get .rsi) (s.regs.get .rcx) s.flags} 3 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step59 (s : Cpu) (h : Live s) :
    step i59 s = next {put s .rsi ((s.regs.get .rsi) - 1) with flags := Flags.sub .q (s.regs.get .rsi) 1 s.flags} 4 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step70 (s : Cpu) (h : Live s) :
    step i70 s = next {put s .rax ((s.regs.get .rax) + (s.regs.get .rdi)) with flags := Flags.add .q (s.regs.get .rax) (s.regs.get .rdi) s.flags} 3 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem lowerEq (x y : Val) (f : Flags) :
    Cc.eval .be (Flags.sub .q x y f) = decide (x.toNat ≤ y.toNat) := by
  simp only [Cc.eval,Flags.sub,Flags.subCF,uval_q,Flags.fromResult,Value.isZero,Flags.subResult,trunc_q]
  apply Bool.eq_iff_iff.mpr
  simp
  bv_omega

private theorem highZero (s : Cpu) (g : GPR) (h : Live s) :
    step ⟨.bin .xor .d (.reg g) (.reg g),3⟩ s =
    next {put s g 0 with flags := Flags.logic .d 0 (s.oracle.bits s.oracle.cursor) s.flags, oracle := {s.oracle with cursor := s.oracle.cursor + 1}} 3 := by
  have alive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [step, alive, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Oracle.draw, Value.writeView, Value.trunc] <;> rfl

def masked (s : Cpu) (v : Val) : Cpu :=
  next {put s .rax v with
    flags := Flags.logic .q v (s.oracle.bits s.oracle.cursor) s.flags
    oracle := {s.oracle with cursor := s.oracle.cursor+1}} 3

private theorem maskStep (s : Cpu) (h : Live s) :
    step i63 s = masked s (s.regs.get .rax &&& s.regs.get .rsi) := by
  rw [i63,step_and_reg_op .q .rax false _ h rfl]
  simp [masked,Cpu.readOperand,getReg_q,Value.writeView,trunc_q] <;> rfl

def answer (e : Env) : Path := ⟨[(e.base+addr 163,i163),(e.base+addr 165,i165)],returnData e⟩
def writeGenesis (e : Env) (a : Args) := prefixPath [(e.base+addr 147,i147),(e.base+addr 151,i151),(e.base+addr 155,i155),(e.base+addr 159,i159)] [⟨true,addr (dest a 4),8⟩,⟨true,addr (dest a 5),8⟩,⟨true,addr (dest a 6),8⟩,⟨true,addr (dest a 7),8⟩] (answer e)
def saveLog (e : Env) (a : Args) := prefixPath [(e.base+addr 131,i131),(e.base+addr 135,i135),(e.base+addr 139,i139),(e.base+addr 143,i143)] [⟨true,addr (dest a 0),8⟩,⟨true,addr (dest a 1),8⟩,⟨true,addr (dest a 2),8⟩,⟨true,addr (dest a 3),8⟩] (writeGenesis e a)
def tailLog (e : Env) (a : Args) := prefixPath [(e.base+addr 115,i115),(e.base+addr 119,i119),(e.base+addr 123,i123),(e.base+addr 127,i127)] [⟨false,addr (a.view+16),8⟩,⟨false,addr (a.view+24),8⟩,⟨false,addr (a.view+32),8⟩,⟨false,addr (a.view+40),8⟩] (saveLog e a)
def zeroLog (e : Env) (a : Args) := prefixPath [(e.base+addr 103,i103),(e.base+addr 106,i106),(e.base+addr 109,i109),(e.base+addr 112,i112)] [] (tailLog e a)
def loadLog (e : Env) (a : Args) := prefixPath [(e.base+addr 73,i73),(e.base+addr 80,i80),(e.base+addr 87,i87),(e.base+addr 94,i94),(e.base+addr 101,i101)] [⟨false,addr (root a+0*8),8⟩,⟨false,addr (root a+1*8),8⟩,⟨false,addr (root a+2*8),8⟩,⟨false,addr (root a+3*8),8⟩] (tailLog e a)
def selectedLog (e : Env) (a : Args) := prefixPath [(e.base+addr 59,i59),(e.base+addr 63,i63),(e.base+addr 66,i66),(e.base+addr 70,i70)] [] (loadLog e a)
def ageLog (e : Env) (a : Args) :=
  prefixPath [(e.base+addr 46,i46),(e.base+addr 49,(i49 (shape a))),(e.base+addr 54,i54),(e.base+addr 57,i57)] [] (if window a.preset < a.current-target a then zeroLog e a else selectedLog e a)
def compareLog (e : Env) (a : Args) :=
  prefixPath [(e.base+addr 41,i41),(e.base+addr 44,i44)] [] (if a.current ≤ target a then zeroLog e a else ageLog e a)
def earlyLog (e : Env) (a : Args) := prefixPath [(e.base+addr 39,i39)] [] (compareLog e a)
def computeLog (e : Env) (a : Args) := prefixPath [(e.base+addr 29,(i29 (shape a))),(e.base+addr 33,i33),(e.base+addr 37,i37)] [] (compareLog e a)
def checkLog (e : Env) (a : Args) :=
  prefixPath [(e.base+addr 13,i13),(e.base+addr 17,i17),(e.base+addr 20,(i20 (shape a))),(e.base+addr 24,i24),(e.base+addr 27,i27)] [] (if Future a then zeroLog e a else computeLog e a)
def itinerary (e : Env) (a : Args) :=
  prefixPath [(e.base+addr 0,i0),(e.base+addr 3,i3),(e.base+addr 7,i7),(e.base+addr 11,i11)] [⟨false,addr (a.epoch),8⟩,⟨false,addr (a.view+48),8⟩] (if a.number < 5 then earlyLog e a else checkLog e a)
def trace (e : Env) (_m : Memory) (a : Args) := (itinerary e a).log
def accesses (e : Env) (_m : Memory) (a : Args) := (itinerary e a).data

section
attribute [local irreducible] u64At target word

private theorem publishEnd (ha : admitted e m a) (he : Entry m a)
    (s147 : Cpu) (H147 : At e s147 147 s147.mem) (img147 : bytesLoaded (imageBytes (shape a)) e.base s147.mem)
    (c4 : Copied m s147.mem.read a 4)
    (out : s147.regs.get .rdx = addr (a.out))
    (v4 : s147.regs.get .rax = addr (word m a 4))
    (v5 : s147.regs.get .rcx = addr (word m a 5))
    (v6 : s147.regs.get .rsi = addr (word m a 6))
    (v7 : s147.regs.get .rdi = addr (word m a 7))
    : Tracks e m a s147 (writeGenesis e a) := by
  have W147 : Output a (dest a 4) := outputCell he 4 (by decide)
  have ptr147 : s147.regs.get .rdx + addr 64 = addr (dest a 4) := by change s147.regs.get .rdx + addr 64 = _;rw [out,← BitVec.ofNat_add] <;> rfl
  obtain ⟨img151,w147⟩ := write ha img147 (dest a 4) (word m a 4) W147.fit (valueBound m a 4) W147.allow
  have val147 : s147.regs.get .rax = addr (word m a 4) := v4
  let s151 := lantern_db_size.next {s147 with mem := s147.mem.writeSize .q (addr (dest a 4)) (addr (word m a 4))} 4
  have st147 : step i147 s147 = s151 := by
    unfold s151
    rw [step147 _ H147.live,ptr147,val147] <;> rfl
  have f147 : Link e m a s147 s151 147 i147 [⟨true,addr (dest a 4),8⟩] :=
    link ha (s := s147) H147 img147 rfl (by unfold lengthOf;decide) st147 rfl rfl rfl (by
      change [DataAccess.mk true (s147.regs.get .rdx + 0#64 + addr 64) 8] = _
      rw [BitVec.add_zero,ptr147])
  have H151 : At e s151 151 s151.mem := by
    refine ⟨H147.live,?_,rfl,H147.regs,H147.direction,H147.fp⟩
    change s147.rip + addr 4 = _;rw [H147.pc,BitVec.add_assoc];rfl
  have c5 : Copied m s151.mem.read a 5 := c4.push he (by decide) rfl w147
  have W151 : Output a (dest a 5) := outputCell he 5 (by decide)
  have ptr151 : s151.regs.get .rdx + addr 72 = addr (dest a 5) := by change s147.regs.get .rdx + addr 72 = _;rw [out,← BitVec.ofNat_add] <;> rfl
  obtain ⟨img155,w151⟩ := write ha img151 (dest a 5) (word m a 5) W151.fit (valueBound m a 5) W151.allow
  have val151 : s151.regs.get .rcx = addr (word m a 5) := v5
  let s155 := lantern_db_size.next {s151 with mem := s151.mem.writeSize .q (addr (dest a 5)) (addr (word m a 5))} 4
  have st151 : step i151 s151 = s155 := by
    unfold s155
    rw [step151 _ H151.live,ptr151,val151] <;> rfl
  have f151 : Link e m a s151 s155 151 i151 [⟨true,addr (dest a 5),8⟩] :=
    link ha (s := s151) H151 img151 rfl (by unfold lengthOf;decide) st151 rfl rfl rfl (by
      change [DataAccess.mk true (s151.regs.get .rdx + 0#64 + addr 72) 8] = _
      rw [BitVec.add_zero,ptr151])
  have H155 : At e s155 155 s155.mem := by
    refine ⟨H151.live,?_,rfl,H151.regs,H151.direction,H151.fp⟩
    change s151.rip + addr 4 = _;rw [H151.pc,BitVec.add_assoc];rfl
  have c6 : Copied m s155.mem.read a 6 := c5.push he (by decide) rfl w151
  have W155 : Output a (dest a 6) := outputCell he 6 (by decide)
  have ptr155 : s155.regs.get .rdx + addr 80 = addr (dest a 6) := by change s147.regs.get .rdx + addr 80 = _;rw [out,← BitVec.ofNat_add] <;> rfl
  obtain ⟨img159,w155⟩ := write ha img155 (dest a 6) (word m a 6) W155.fit (valueBound m a 6) W155.allow
  have val155 : s155.regs.get .rsi = addr (word m a 6) := v6
  let s159 := lantern_db_size.next {s155 with mem := s155.mem.writeSize .q (addr (dest a 6)) (addr (word m a 6))} 4
  have st155 : step i155 s155 = s159 := by
    unfold s159
    rw [step155 _ H155.live,ptr155,val155] <;> rfl
  have f155 : Link e m a s155 s159 155 i155 [⟨true,addr (dest a 6),8⟩] :=
    link ha (s := s155) H155 img155 rfl (by unfold lengthOf;decide) st155 rfl rfl rfl (by
      change [DataAccess.mk true (s155.regs.get .rdx + 0#64 + addr 80) 8] = _
      rw [BitVec.add_zero,ptr155])
  have H159 : At e s159 159 s159.mem := by
    refine ⟨H155.live,?_,rfl,H155.regs,H155.direction,H155.fp⟩
    change s155.rip + addr 4 = _;rw [H155.pc,BitVec.add_assoc];rfl
  have c7 : Copied m s159.mem.read a 7 := c6.push he (by decide) rfl w155
  have W159 : Output a (dest a 7) := outputCell he 7 (by decide)
  have ptr159 : s159.regs.get .rdx + addr 88 = addr (dest a 7) := by change s147.regs.get .rdx + addr 88 = _;rw [out,← BitVec.ofNat_add] <;> rfl
  obtain ⟨img163,w159⟩ := write ha img159 (dest a 7) (word m a 7) W159.fit (valueBound m a 7) W159.allow
  have val159 : s159.regs.get .rdi = addr (word m a 7) := v7
  let s163 := lantern_db_size.next {s159 with mem := s159.mem.writeSize .q (addr (dest a 7)) (addr (word m a 7))} 4
  have st159 : step i159 s159 = s163 := by
    unfold s163
    rw [step159 _ H159.live,ptr159,val159] <;> rfl
  have f159 : Link e m a s159 s163 159 i159 [⟨true,addr (dest a 7),8⟩] :=
    link ha (s := s159) H159 img159 rfl (by unfold lengthOf;decide) st159 rfl rfl rfl (by
      change [DataAccess.mk true (s159.regs.get .rdx + 0#64 + addr 88) 8] = _
      rw [BitVec.add_zero,ptr159])
  have H163 : At e s163 163 s163.mem := by
    refine ⟨H159.live,?_,rfl,H159.regs,H159.direction,H159.fp⟩
    change s159.rip + addr 4 = _;rw [H159.pc,BitVec.add_assoc];rfl
  have c8 : Copied m s163.mem.read a 8 := c7.push he (by decide) rfl w159
  let s165 := lantern_db_size.next {put s163 .rax 0 with flags := Flags.logic .d 0 (s163.oracle.bits s163.oracle.cursor) s163.flags, oracle := { s163.oracle with cursor := s163.oracle.cursor + 1 }} 2
  have st163 : step i163 s163 = s165 := by
    unfold s165
    exact successStep s163 H163.live
  have f163 : Link e m a s163 s165 163 i163 [] :=
    link ha (s := s163) H163 img163 rfl (by unfold lengthOf;decide) st163 rfl rfl rfl (rfl)
  have H165 : At e s165 165 s165.mem := by
    refine ⟨H163.live,?_,rfl,?_,H163.direction,H163.fp⟩
    · change s163.rip + addr 2 = _;rw [H163.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H163.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s165 s163 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img165 : bytesLoaded (imageBytes (shape a)) e.base s165.mem := img163
  exact f147 (f151 (f155 (f159 (f163 (done he ha 165 rfl (by unfold lengthOf;decide) s165 H165 img165 (c8.finish he))))))

private theorem publishKey (ha : admitted e m a) (he : Entry m a)
    (s131 : Cpu) (H131 : At e s131 131 s131.mem) (img131 : bytesLoaded (imageBytes (shape a)) e.base s131.mem)
    (mem : s131.mem.read = m)
    (out : s131.regs.get .rdx = addr (a.out))
    (v0 : s131.regs.get .r8 = addr (word m a 0))
    (v1 : s131.regs.get .r9 = addr (word m a 1))
    (v2 : s131.regs.get .r10 = addr (word m a 2))
    (v3 : s131.regs.get .r11 = addr (word m a 3))
    (v4 : s131.regs.get .rax = addr (word m a 4))
    (v5 : s131.regs.get .rcx = addr (word m a 5))
    (v6 : s131.regs.get .rsi = addr (word m a 6))
    (v7 : s131.regs.get .rdi = addr (word m a 7))
    : Tracks e m a s131 (saveLog e a) := by
  have c0 : Copied m s131.mem.read a 0 := by rw [mem];exact empty ..
  have W131 : Output a (dest a 0) := outputCell he 0 (by decide)
  have ptr131 : s131.regs.get .rdx + addr 32 = addr (dest a 0) := by change s131.regs.get .rdx + addr 32 = _;rw [out,← BitVec.ofNat_add] <;> rfl
  obtain ⟨img135,w131⟩ := write ha img131 (dest a 0) (word m a 0) W131.fit (valueBound m a 0) W131.allow
  have val131 : s131.regs.get .r8 = addr (word m a 0) := v0
  let s135 := lantern_db_size.next {s131 with mem := s131.mem.writeSize .q (addr (dest a 0)) (addr (word m a 0))} 4
  have st131 : step i131 s131 = s135 := by
    unfold s135
    rw [step131 _ H131.live,ptr131,val131] <;> rfl
  have f131 : Link e m a s131 s135 131 i131 [⟨true,addr (dest a 0),8⟩] :=
    link ha (s := s131) H131 img131 rfl (by unfold lengthOf;decide) st131 rfl rfl rfl (by
      change [DataAccess.mk true (s131.regs.get .rdx + 0#64 + addr 32) 8] = _
      rw [BitVec.add_zero,ptr131])
  have H135 : At e s135 135 s135.mem := by
    refine ⟨H131.live,?_,rfl,H131.regs,H131.direction,H131.fp⟩
    change s131.rip + addr 4 = _;rw [H131.pc,BitVec.add_assoc];rfl
  have c1 : Copied m s135.mem.read a 1 := c0.push he (by decide) rfl w131
  have W135 : Output a (dest a 1) := outputCell he 1 (by decide)
  have ptr135 : s135.regs.get .rdx + addr 40 = addr (dest a 1) := by change s131.regs.get .rdx + addr 40 = _;rw [out,← BitVec.ofNat_add] <;> rfl
  obtain ⟨img139,w135⟩ := write ha img135 (dest a 1) (word m a 1) W135.fit (valueBound m a 1) W135.allow
  have val135 : s135.regs.get .r9 = addr (word m a 1) := v1
  let s139 := lantern_db_size.next {s135 with mem := s135.mem.writeSize .q (addr (dest a 1)) (addr (word m a 1))} 4
  have st135 : step i135 s135 = s139 := by
    unfold s139
    rw [step135 _ H135.live,ptr135,val135] <;> rfl
  have f135 : Link e m a s135 s139 135 i135 [⟨true,addr (dest a 1),8⟩] :=
    link ha (s := s135) H135 img135 rfl (by unfold lengthOf;decide) st135 rfl rfl rfl (by
      change [DataAccess.mk true (s135.regs.get .rdx + 0#64 + addr 40) 8] = _
      rw [BitVec.add_zero,ptr135])
  have H139 : At e s139 139 s139.mem := by
    refine ⟨H135.live,?_,rfl,H135.regs,H135.direction,H135.fp⟩
    change s135.rip + addr 4 = _;rw [H135.pc,BitVec.add_assoc];rfl
  have c2 : Copied m s139.mem.read a 2 := c1.push he (by decide) rfl w135
  have W139 : Output a (dest a 2) := outputCell he 2 (by decide)
  have ptr139 : s139.regs.get .rdx + addr 48 = addr (dest a 2) := by change s131.regs.get .rdx + addr 48 = _;rw [out,← BitVec.ofNat_add] <;> rfl
  obtain ⟨img143,w139⟩ := write ha img139 (dest a 2) (word m a 2) W139.fit (valueBound m a 2) W139.allow
  have val139 : s139.regs.get .r10 = addr (word m a 2) := v2
  let s143 := lantern_db_size.next {s139 with mem := s139.mem.writeSize .q (addr (dest a 2)) (addr (word m a 2))} 4
  have st139 : step i139 s139 = s143 := by
    unfold s143
    rw [step139 _ H139.live,ptr139,val139] <;> rfl
  have f139 : Link e m a s139 s143 139 i139 [⟨true,addr (dest a 2),8⟩] :=
    link ha (s := s139) H139 img139 rfl (by unfold lengthOf;decide) st139 rfl rfl rfl (by
      change [DataAccess.mk true (s139.regs.get .rdx + 0#64 + addr 48) 8] = _
      rw [BitVec.add_zero,ptr139])
  have H143 : At e s143 143 s143.mem := by
    refine ⟨H139.live,?_,rfl,H139.regs,H139.direction,H139.fp⟩
    change s139.rip + addr 4 = _;rw [H139.pc,BitVec.add_assoc];rfl
  have c3 : Copied m s143.mem.read a 3 := c2.push he (by decide) rfl w139
  have W143 : Output a (dest a 3) := outputCell he 3 (by decide)
  have ptr143 : s143.regs.get .rdx + addr 56 = addr (dest a 3) := by change s131.regs.get .rdx + addr 56 = _;rw [out,← BitVec.ofNat_add] <;> rfl
  obtain ⟨img147,w143⟩ := write ha img143 (dest a 3) (word m a 3) W143.fit (valueBound m a 3) W143.allow
  have val143 : s143.regs.get .r11 = addr (word m a 3) := v3
  let s147 := lantern_db_size.next {s143 with mem := s143.mem.writeSize .q (addr (dest a 3)) (addr (word m a 3))} 4
  have st143 : step i143 s143 = s147 := by
    unfold s147
    rw [step143 _ H143.live,ptr143,val143] <;> rfl
  have f143 : Link e m a s143 s147 143 i143 [⟨true,addr (dest a 3),8⟩] :=
    link ha (s := s143) H143 img143 rfl (by unfold lengthOf;decide) st143 rfl rfl rfl (by
      change [DataAccess.mk true (s143.regs.get .rdx + 0#64 + addr 56) 8] = _
      rw [BitVec.add_zero,ptr143])
  have H147 : At e s147 147 s147.mem := by
    refine ⟨H143.live,?_,rfl,H143.regs,H143.direction,H143.fp⟩
    change s143.rip + addr 4 = _;rw [H143.pc,BitVec.add_assoc];rfl
  have c4 : Copied m s147.mem.read a 4 := c3.push he (by decide) rfl w143
  exact f131 (f135 (f139 (f143 (publishEnd ha he s147 H147 img147 c4 out v4 v5 v6 v7))))

private theorem genesis (ha : admitted e m a) (he : Entry m a)
    (s115 : Cpu) (H115 : At e s115 115 s115.mem) (img115 : bytesLoaded (imageBytes (shape a)) e.base s115.mem)
    (mem : s115.mem.read = m)
    (view : s115.regs.get .rdi = addr (a.view))
    (out : s115.regs.get .rdx = addr (a.out))
    (v0 : s115.regs.get .r8 = addr (word m a 0))
    (v1 : s115.regs.get .r9 = addr (word m a 1))
    (v2 : s115.regs.get .r10 = addr (word m a 2))
    (v3 : s115.regs.get .r11 = addr (word m a 3))
    : Tracks e m a s115 (tailLog e a) := by
  have ptr115 : s115.regs.get .rdi + addr 16 = addr (a.view+16) := by change s115.regs.get .rdi + addr 16 = _;rw [view,← BitVec.ofNat_add]
  have val115 : s115.mem.readSize .q (addr (a.view+16)) = addr (word m a 4) := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (fieldCell he 16 (by decide) (by decide)).fit]
    exact congrArg addr (by change u64At s115.mem.read _ = _;rw [mem];exact lastWord m a 0)
  let s119 := lantern_db_size.next (put s115 .rax (addr (word m a 4))) 4
  have st115 : step i115 s115 = s119 := by
    unfold s119
    refine Eq.trans (movRead s115 .rax .rdi (addr 16) 4 H115.live) ?_
    rw [ptr115,val115] <;> rfl
  have f115 : Link e m a s115 s119 115 i115 [⟨false,addr (a.view+16),8⟩] :=
    link ha (s := s115) H115 img115 rfl (by unfold lengthOf;decide) st115 rfl rfl rfl (by
      change [DataAccess.mk false (s115.regs.get .rdi + 0#64 + addr 16) 8] = _
      rw [BitVec.add_zero,ptr115])
  have H119 : At e s119 119 s119.mem := by
    refine ⟨H115.live,?_,rfl,?_,H115.direction,H115.fp⟩
    · change s115.rip + addr 4 = _;rw [H115.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H115.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s119 s115 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img119 : bytesLoaded (imageBytes (shape a)) e.base s119.mem := img115
  have ptr119 : s119.regs.get .rdi + addr 24 = addr (a.view+24) := by change s115.regs.get .rdi + addr 24 = _;rw [view,← BitVec.ofNat_add]
  have val119 : s119.mem.readSize .q (addr (a.view+24)) = addr (word m a 5) := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (fieldCell he 24 (by decide) (by decide)).fit]
    exact congrArg addr (by change u64At s115.mem.read _ = _;rw [mem];exact lastWord m a 1)
  let s123 := lantern_db_size.next (put s119 .rcx (addr (word m a 5))) 4
  have st119 : step i119 s119 = s123 := by
    unfold s123
    refine Eq.trans (movRead s119 .rcx .rdi (addr 24) 4 H119.live) ?_
    rw [ptr119,val119] <;> rfl
  have f119 : Link e m a s119 s123 119 i119 [⟨false,addr (a.view+24),8⟩] :=
    link ha (s := s119) H119 img119 rfl (by unfold lengthOf;decide) st119 rfl rfl rfl (by
      change [DataAccess.mk false (s119.regs.get .rdi + 0#64 + addr 24) 8] = _
      rw [BitVec.add_zero,ptr119])
  have H123 : At e s123 123 s123.mem := by
    refine ⟨H119.live,?_,rfl,?_,H119.direction,H119.fp⟩
    · change s119.rip + addr 4 = _;rw [H119.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H119.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s123 s119 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img123 : bytesLoaded (imageBytes (shape a)) e.base s123.mem := img119
  have ptr123 : s123.regs.get .rdi + addr 32 = addr (a.view+32) := by change s115.regs.get .rdi + addr 32 = _;rw [view,← BitVec.ofNat_add]
  have val123 : s123.mem.readSize .q (addr (a.view+32)) = addr (word m a 6) := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (fieldCell he 32 (by decide) (by decide)).fit]
    exact congrArg addr (by change u64At s115.mem.read _ = _;rw [mem];exact lastWord m a 2)
  let s127 := lantern_db_size.next (put s123 .rsi (addr (word m a 6))) 4
  have st123 : step i123 s123 = s127 := by
    unfold s127
    refine Eq.trans (movRead s123 .rsi .rdi (addr 32) 4 H123.live) ?_
    rw [ptr123,val123] <;> rfl
  have f123 : Link e m a s123 s127 123 i123 [⟨false,addr (a.view+32),8⟩] :=
    link ha (s := s123) H123 img123 rfl (by unfold lengthOf;decide) st123 rfl rfl rfl (by
      change [DataAccess.mk false (s123.regs.get .rdi + 0#64 + addr 32) 8] = _
      rw [BitVec.add_zero,ptr123])
  have H127 : At e s127 127 s127.mem := by
    refine ⟨H123.live,?_,rfl,?_,H123.direction,H123.fp⟩
    · change s123.rip + addr 4 = _;rw [H123.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H123.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s127 s123 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img127 : bytesLoaded (imageBytes (shape a)) e.base s127.mem := img123
  have ptr127 : s127.regs.get .rdi + addr 40 = addr (a.view+40) := by change s115.regs.get .rdi + addr 40 = _;rw [view,← BitVec.ofNat_add]
  have val127 : s127.mem.readSize .q (addr (a.view+40)) = addr (word m a 7) := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (fieldCell he 40 (by decide) (by decide)).fit]
    exact congrArg addr (by change u64At s115.mem.read _ = _;rw [mem];exact lastWord m a 3)
  let s131 := lantern_db_size.next (put s127 .rdi (addr (word m a 7))) 4
  have st127 : step i127 s127 = s131 := by
    unfold s131
    refine Eq.trans (movRead s127 .rdi .rdi (addr 40) 4 H127.live) ?_
    rw [ptr127,val127] <;> rfl
  have f127 : Link e m a s127 s131 127 i127 [⟨false,addr (a.view+40),8⟩] :=
    link ha (s := s127) H127 img127 rfl (by unfold lengthOf;decide) st127 rfl rfl rfl (by
      change [DataAccess.mk false (s127.regs.get .rdi + 0#64 + addr 40) 8] = _
      rw [BitVec.add_zero,ptr127])
  have H131 : At e s131 131 s131.mem := by
    refine ⟨H127.live,?_,rfl,?_,H127.direction,H127.fp⟩
    · change s127.rip + addr 4 = _;rw [H127.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H127.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s131 s127 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img131 : bytesLoaded (imageBytes (shape a)) e.base s131.mem := img127
  exact f115 (f119 (f123 (f127 (publishKey ha he s131 H131 img131 mem out v0 v1 v2 v3 rfl rfl rfl rfl))))

private theorem noRoot (ha : admitted e m a) (he : Entry m a) (bad : ¬Hit a)
    (s103 : Cpu) (H103 : At e s103 103 s103.mem) (img103 : bytesLoaded (imageBytes (shape a)) e.base s103.mem)
    (mem : s103.mem.read = m)
    (view : s103.regs.get .rdi = addr (a.view))
    (out : s103.regs.get .rdx = addr (a.out))
    : Tracks e m a s103 (zeroLog e a) := by
  let s106 := lantern_db_size.next {put s103 .r8 0 with flags := Flags.logic .d 0 (s103.oracle.bits s103.oracle.cursor) s103.flags, oracle := {s103.oracle with cursor := s103.oracle.cursor + 1}} 3
  have st103 : step i103 s103 = s106 := by
    unfold s106
    exact highZero s103 .r8 H103.live
  have f103 : Link e m a s103 s106 103 i103 [] :=
    link ha (s := s103) H103 img103 rfl (by unfold lengthOf;decide) st103 rfl rfl rfl (rfl)
  have H106 : At e s106 106 s106.mem := by
    refine ⟨H103.live,?_,rfl,?_,H103.direction,H103.fp⟩
    · change s103.rip + addr 3 = _;rw [H103.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H103.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s106 s103 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img106 : bytesLoaded (imageBytes (shape a)) e.base s106.mem := img103
  let s109 := lantern_db_size.next {put s106 .r9 0 with flags := Flags.logic .d 0 (s106.oracle.bits s106.oracle.cursor) s106.flags, oracle := {s106.oracle with cursor := s106.oracle.cursor + 1}} 3
  have st106 : step i106 s106 = s109 := by
    unfold s109
    exact highZero s106 .r9 H106.live
  have f106 : Link e m a s106 s109 106 i106 [] :=
    link ha (s := s106) H106 img106 rfl (by unfold lengthOf;decide) st106 rfl rfl rfl (rfl)
  have H109 : At e s109 109 s109.mem := by
    refine ⟨H106.live,?_,rfl,?_,H106.direction,H106.fp⟩
    · change s106.rip + addr 3 = _;rw [H106.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H106.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s109 s106 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img109 : bytesLoaded (imageBytes (shape a)) e.base s109.mem := img106
  let s112 := lantern_db_size.next {put s109 .r10 0 with flags := Flags.logic .d 0 (s109.oracle.bits s109.oracle.cursor) s109.flags, oracle := {s109.oracle with cursor := s109.oracle.cursor + 1}} 3
  have st109 : step i109 s109 = s112 := by
    unfold s112
    exact highZero s109 .r10 H109.live
  have f109 : Link e m a s109 s112 109 i109 [] :=
    link ha (s := s109) H109 img109 rfl (by unfold lengthOf;decide) st109 rfl rfl rfl (rfl)
  have H112 : At e s112 112 s112.mem := by
    refine ⟨H109.live,?_,rfl,?_,H109.direction,H109.fp⟩
    · change s109.rip + addr 3 = _;rw [H109.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H109.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s112 s109 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img112 : bytesLoaded (imageBytes (shape a)) e.base s112.mem := img109
  let s115 := lantern_db_size.next {put s112 .r11 0 with flags := Flags.logic .d 0 (s112.oracle.bits s112.oracle.cursor) s112.flags, oracle := {s112.oracle with cursor := s112.oracle.cursor + 1}} 3
  have st112 : step i112 s112 = s115 := by
    unfold s115
    exact highZero s112 .r11 H112.live
  have f112 : Link e m a s112 s115 112 i112 [] :=
    link ha (s := s112) H112 img112 rfl (by unfold lengthOf;decide) st112 rfl rfl rfl (rfl)
  have H115 : At e s115 115 s115.mem := by
    refine ⟨H112.live,?_,rfl,?_,H112.direction,H112.fp⟩
    · change s112.rip + addr 3 = _;rw [H112.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H112.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s115 s112 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img115 : bytesLoaded (imageBytes (shape a)) e.base s115.mem := img112
  exact f103 (f106 (f109 (f112 (genesis ha he s115 H115 img115 mem view out (by rw [noWord m bad 0 (by decide)];rfl) (by rw [noWord m bad 1 (by decide)];rfl) (by rw [noWord m bad 2 (by decide)];rfl) (by rw [noWord m bad 3 (by decide)];rfl)))))

private theorem loadRoot (ha : admitted e m a) (he : Entry m a) (ok : Hit a)
    (s73 : Cpu) (H73 : At e s73 73 s73.mem) (img73 : bytesLoaded (imageBytes (shape a)) e.base s73.mem)
    (mem : s73.mem.read = m)
    (view : s73.regs.get .rdi = addr (a.view))
    (out : s73.regs.get .rdx = addr (a.out))
    (ptr : s73.regs.get .rax = addr (a.view+stride a))
    : Tracks e m a s73 (loadLog e a) := by
  have ptr73 : s73.regs.get .rax + addr 184 = addr (root a+0*8) := by rw [show s73.regs.get .rax = _ from ptr];exact location a 0
  have val73 : s73.mem.readSize .q (addr (root a+0*8)) = addr (word m a 0) := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (rootCell he 0 (by decide)).fit]
    exact congrArg addr (by change u64At s73.mem.read _ = _;rw [mem];exact yesWord m ok 0 (by decide))
  let s80 := lantern_db_size.next (put s73 .r8 (addr (word m a 0))) 7
  have st73 : step i73 s73 = s80 := by
    unfold s80
    refine Eq.trans (movRead s73 .r8 .rax (addr 184) 7 H73.live) ?_
    rw [ptr73,val73] <;> rfl
  have f73 : Link e m a s73 s80 73 i73 [⟨false,addr (root a+0*8),8⟩] :=
    link ha (s := s73) H73 img73 rfl (by unfold lengthOf;decide) st73 rfl rfl rfl (by
      change [DataAccess.mk false (s73.regs.get .rax + 0#64 + addr 184) 8] = _
      rw [BitVec.add_zero,ptr73])
  have H80 : At e s80 80 s80.mem := by
    refine ⟨H73.live,?_,rfl,?_,H73.direction,H73.fp⟩
    · change s73.rip + addr 7 = _;rw [H73.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H73.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s80 s73 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img80 : bytesLoaded (imageBytes (shape a)) e.base s80.mem := img73
  have ptr80 : s80.regs.get .rax + addr 192 = addr (root a+1*8) := by rw [show s80.regs.get .rax = _ from ptr];exact location a 1
  have val80 : s80.mem.readSize .q (addr (root a+1*8)) = addr (word m a 1) := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (rootCell he 1 (by decide)).fit]
    exact congrArg addr (by change u64At s73.mem.read _ = _;rw [mem];exact yesWord m ok 1 (by decide))
  let s87 := lantern_db_size.next (put s80 .r9 (addr (word m a 1))) 7
  have st80 : step i80 s80 = s87 := by
    unfold s87
    refine Eq.trans (movRead s80 .r9 .rax (addr 192) 7 H80.live) ?_
    rw [ptr80,val80] <;> rfl
  have f80 : Link e m a s80 s87 80 i80 [⟨false,addr (root a+1*8),8⟩] :=
    link ha (s := s80) H80 img80 rfl (by unfold lengthOf;decide) st80 rfl rfl rfl (by
      change [DataAccess.mk false (s80.regs.get .rax + 0#64 + addr 192) 8] = _
      rw [BitVec.add_zero,ptr80])
  have H87 : At e s87 87 s87.mem := by
    refine ⟨H80.live,?_,rfl,?_,H80.direction,H80.fp⟩
    · change s80.rip + addr 7 = _;rw [H80.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H80.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s87 s80 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img87 : bytesLoaded (imageBytes (shape a)) e.base s87.mem := img80
  have ptr87 : s87.regs.get .rax + addr 200 = addr (root a+2*8) := by rw [show s87.regs.get .rax = _ from ptr];exact location a 2
  have val87 : s87.mem.readSize .q (addr (root a+2*8)) = addr (word m a 2) := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (rootCell he 2 (by decide)).fit]
    exact congrArg addr (by change u64At s73.mem.read _ = _;rw [mem];exact yesWord m ok 2 (by decide))
  let s94 := lantern_db_size.next (put s87 .r10 (addr (word m a 2))) 7
  have st87 : step i87 s87 = s94 := by
    unfold s94
    refine Eq.trans (movRead s87 .r10 .rax (addr 200) 7 H87.live) ?_
    rw [ptr87,val87] <;> rfl
  have f87 : Link e m a s87 s94 87 i87 [⟨false,addr (root a+2*8),8⟩] :=
    link ha (s := s87) H87 img87 rfl (by unfold lengthOf;decide) st87 rfl rfl rfl (by
      change [DataAccess.mk false (s87.regs.get .rax + 0#64 + addr 200) 8] = _
      rw [BitVec.add_zero,ptr87])
  have H94 : At e s94 94 s94.mem := by
    refine ⟨H87.live,?_,rfl,?_,H87.direction,H87.fp⟩
    · change s87.rip + addr 7 = _;rw [H87.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H87.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s94 s87 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img94 : bytesLoaded (imageBytes (shape a)) e.base s94.mem := img87
  have ptr94 : s94.regs.get .rax + addr 208 = addr (root a+3*8) := by rw [show s94.regs.get .rax = _ from ptr];exact location a 3
  have val94 : s94.mem.readSize .q (addr (root a+3*8)) = addr (word m a 3) := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (rootCell he 3 (by decide)).fit]
    exact congrArg addr (by change u64At s73.mem.read _ = _;rw [mem];exact yesWord m ok 3 (by decide))
  let s101 := lantern_db_size.next (put s94 .r11 (addr (word m a 3))) 7
  have st94 : step i94 s94 = s101 := by
    unfold s101
    refine Eq.trans (movRead s94 .r11 .rax (addr 208) 7 H94.live) ?_
    rw [ptr94,val94] <;> rfl
  have f94 : Link e m a s94 s101 94 i94 [⟨false,addr (root a+3*8),8⟩] :=
    link ha (s := s94) H94 img94 rfl (by unfold lengthOf;decide) st94 rfl rfl rfl (by
      change [DataAccess.mk false (s94.regs.get .rax + 0#64 + addr 208) 8] = _
      rw [BitVec.add_zero,ptr94])
  have H101 : At e s101 101 s101.mem := by
    refine ⟨H94.live,?_,rfl,?_,H94.direction,H94.fp⟩
    · change s94.rip + addr 7 = _;rw [H94.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H94.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s101 s94 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img101 : bytesLoaded (imageBytes (shape a)) e.base s101.mem := img94
  let s103 := {s101 with rip := e.base + addr 115}
  have st101 : step i101 s101 = s103 := by
    unfold s103
    have pc : s101.rip + addr 2 + addr 12 = e.base + addr 115 := by
      rw [H101.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
    rw [i101,step_jmp_rel s101 _ _ H101.live (by
      change canonical (s101.rip + addr 2 + addr 12) = true
      rw [pc];exact bytesLoaded_canonical_at img101 115 (by rw [bodySize];unfold lengthOf;decide))]
    change {s101 with rip := s101.rip + addr 2 + addr 12} = _
    rw [pc]
  have f101 : Link e m a s101 s103 101 i101 [] :=
    link ha (s := s101) H101 img101 rfl (by unfold lengthOf;decide) st101 rfl rfl rfl (rfl)
  have H103 : At e s103 115 s103.mem :=
    ⟨H101.live,rfl,rfl,H101.regs,H101.direction,H101.fp⟩
  have img103 : bytesLoaded (imageBytes (shape a)) e.base s103.mem := img101
  exact f73 (f80 (f87 (f94 (f101 (genesis ha he s103 H103 img103 mem view out rfl rfl rfl rfl)))))

private theorem selectRoot (ha : admitted e m a) (he : Entry m a) (ok : Hit a)
    (s59 : Cpu) (H59 : At e s59 59 s59.mem) (img59 : bytesLoaded (imageBytes (shape a)) e.base s59.mem)
    (mem : s59.mem.read = m)
    (view : s59.regs.get .rdi = addr (a.view))
    (out : s59.regs.get .rdx = addr (a.out))
    (goal : s59.regs.get .rax = addr (target a))
    (win : s59.regs.get .rsi = addr (window a.preset))
    : Tracks e m a s59 (selectedLog e a) := by
  let s63 := lantern_db_size.next {put s59 .rsi (addr (window a.preset-1)) with flags := Flags.sub .q (addr (window a.preset)) 1 s59.flags} 4
  have st59 : step i59 s59 = s63 := by
    unfold s63
    rw [step59 _ H59.live,win,← maskEq];rfl
  have f59 : Link e m a s59 s63 59 i59 [] :=
    link ha (s := s59) H59 img59 rfl (by unfold lengthOf;decide) st59 rfl rfl rfl (rfl)
  have H63 : At e s63 63 s63.mem := by
    refine ⟨H59.live,?_,rfl,?_,H59.direction,H59.fp⟩
    · change s59.rip + addr 4 = _;rw [H59.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H59.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s63 s59 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img63 : bytesLoaded (imageBytes (shape a)) e.base s63.mem := img59
  let s66 := masked s63 (addr (target a % window a.preset))
  have st63 : step i63 s63 = s66 := by
    unfold s66
    rw [maskStep _ H63.live,show s63.regs.get .rax = _ from goal,show s63.regs.get .rsi = addr (window a.preset-1) from rfl,mask he ok]
  have f63 : Link e m a s63 s66 63 i63 [] :=
    link ha (s := s63) H63 img63 rfl (by unfold lengthOf;decide) st63 rfl rfl rfl (rfl)
  have H66 : At e s66 66 s66.mem := by
    refine ⟨H63.live,?_,rfl,?_,H63.direction,H63.fp⟩
    · change s63.rip + addr 3 = _;rw [H63.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H63.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s66 s63 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img66 : bytesLoaded (imageBytes (shape a)) e.base s66.mem := img63
  let s70 := lantern_validator_room.shifted s66 .shl .rax 5 (addr (stride a)) 4
  have st66 : step i66 s66 = s70 := by
    unfold s70
    refine Eq.trans (lantern_validator_room.shlStep s66 .rax 5 5 4 H66.live (by decide) (by decide)) ?_
    rw [← scale];rfl
  have f66 : Link e m a s66 s70 66 i66 [] :=
    link ha (s := s66) H66 img66 rfl (by unfold lengthOf;decide) st66 rfl rfl rfl (rfl)
  have H70 : At e s70 70 s70.mem := by
    refine ⟨H66.live,?_,rfl,?_,H66.direction,H66.fp⟩
    · change s66.rip + addr 4 = _;rw [H66.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H66.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s70 s66 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img70 : bytesLoaded (imageBytes (shape a)) e.base s70.mem := img66
  let s73 := lantern_db_size.next {put s70 .rax (addr (a.view+stride a)) with flags := Flags.add .q (addr (stride a)) (addr a.view) s70.flags} 3
  have st70 : step i70 s70 = s73 := by
    unfold s73
    rw [step70 _ H70.live,show s70.regs.get .rax = addr (stride a) from rfl,show s70.regs.get .rdi = _ from view,BitVec.add_comm,← BitVec.ofNat_add]
  have f70 : Link e m a s70 s73 70 i70 [] :=
    link ha (s := s70) H70 img70 rfl (by unfold lengthOf;decide) st70 rfl rfl rfl (rfl)
  have H73 : At e s73 73 s73.mem := by
    refine ⟨H70.live,?_,rfl,?_,H70.direction,H70.fp⟩
    · change s70.rip + addr 3 = _;rw [H70.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H70.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s73 s70 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img73 : bytesLoaded (imageBytes (shape a)) e.base s73.mem := img70
  exact f59 (f63 (f66 (f70 (loadRoot ha he ok s73 H73 img73 mem view out rfl))))

private theorem checkAge (ha : admitted e m a) (he : Entry m a) (past : target a < a.current)
    (s46 : Cpu) (H46 : At e s46 46 s46.mem) (img46 : bytesLoaded (imageBytes (shape a)) e.base s46.mem)
    (mem : s46.mem.read = m)
    (view : s46.regs.get .rdi = addr (a.view))
    (out : s46.regs.get .rdx = addr (a.out))
    (goal : s46.regs.get .rax = addr (target a))
    (now : s46.regs.get .rcx = addr (a.current))
    : Tracks e m a s46 (ageLog e a) := by
  let s49 := lantern_db_size.next {put s46 .rcx (addr (a.current-target a)) with flags := Flags.sub .q (addr a.current) (addr (target a)) s46.flags} 3
  have st46 : step i46 s46 = s49 := by
    unfold s49
    rw [step46 _ H46.live,now,goal,age he past]
  have f46 : Link e m a s46 s49 46 i46 [] :=
    link ha (s := s46) H46 img46 rfl (by unfold lengthOf;decide) st46 rfl rfl rfl (rfl)
  have H49 : At e s49 49 s49.mem := by
    refine ⟨H46.live,?_,rfl,?_,H46.direction,H46.fp⟩
    · change s46.rip + addr 3 = _;rw [H46.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H46.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s49 s46 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img49 : bytesLoaded (imageBytes (shape a)) e.base s49.mem := img46
  let s54 := lantern_db_size.next (put s49 .rsi (addr (window a.preset))) 5
  have st49 : step (i49 (shape a)) s49 = s54 := by
    unfold s54
    rw [i49,imm32,movImmStep _ _ _ H49.live];unfold shape;cases a.preset <;> rfl
  have f49 : Link e m a s49 s54 49 (i49 (shape a)) [] :=
    link ha (s := s49) H49 img49 rfl (by cases shape a <;> decide) st49 rfl rfl rfl (rfl)
  have H54 : At e s54 54 s54.mem := by
    refine ⟨H49.live,?_,rfl,?_,H49.direction,H49.fp⟩
    · change s49.rip + addr 5 = _;rw [H49.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H49.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s54 s49 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img54 : bytesLoaded (imageBytes (shape a)) e.base s54.mem := img49
  let s57 := lantern_db_size.next {s54 with flags := Flags.sub .q (addr (window a.preset)) (addr (a.current-target a)) s54.flags} 3
  have st54 : step i54 s54 = s57 := by
    unfold s57
    rw [step54 _ H54.live];rfl
  have f54 : Link e m a s54 s57 54 i54 [] :=
    link ha (s := s54) H54 img54 rfl (by unfold lengthOf;decide) st54 rfl rfl rfl (rfl)
  have H57 : At e s57 57 s57.mem := by
    refine ⟨H54.live,?_,rfl,?_,H54.direction,H54.fp⟩
    · change s54.rip + addr 3 = _;rw [H54.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H54.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s57 s54 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img57 : bytesLoaded (imageBytes (shape a)) e.base s57.mem := img54
  have flag57 : Cc.eval .b s57.flags = decide (window a.preset < a.current-target a) := by
    have := currentBound he
    exact isLower (x := window a.preset) (y := a.current-target a) (by cases a.preset <;> decide) (by omega) s54.flags
  let s59 := {s57 with rip := e.base + addr (if decide (window a.preset < a.current-target a) then 103 else 59)}
  have st57 : step i57 s57 = s59 :=
    branchStep (len := 2) (off := 57) (d := 44) (dst := 103) .b e H57.pc H57.live
      (bytesLoaded_canonical_at img57 103 (by rw [bodySize];unfold lengthOf;decide)) rfl _ flag57
  have f57 : Link e m a s57 s59 57 i57 [] :=
    link ha (s := s57) H57 img57 rfl (by unfold lengthOf;decide) st57 rfl rfl rfl (rfl)
  have img59 : bytesLoaded (imageBytes (shape a)) e.base s59.mem := img57
  refine f46 (f49 (f54 (f57 (?_))))
  by_cases choice : window a.preset < a.current-target a
  · have H59 : At e s59 103 s59.mem :=
      ⟨H57.live,by unfold s59;rw [decide_eq_true choice];rfl,rfl,H57.regs,H57.direction,H57.fp⟩
    rw [ite_eq_left choice]
    exact noRoot ha he (fun h => Nat.not_lt_of_ge h.2 choice) s59 H59 img59 mem view out
  have H59 : At e s59 59 s59.mem :=
      ⟨H57.live,by unfold s59;rw [decide_eq_false choice];rfl,rfl,H57.regs,H57.direction,H57.fp⟩
  rw [ite_eq_right choice]
  exact selectRoot ha he ⟨past,Nat.le_of_not_lt choice⟩ s59 H59 img59 mem view out goal rfl

private theorem checkSlot (ha : admitted e m a) (he : Entry m a) (lim : target a ≤ a.current)
    (s41 : Cpu) (H41 : At e s41 41 s41.mem) (img41 : bytesLoaded (imageBytes (shape a)) e.base s41.mem)
    (mem : s41.mem.read = m)
    (view : s41.regs.get .rdi = addr (a.view))
    (out : s41.regs.get .rdx = addr (a.out))
    (goal : s41.regs.get .rax = addr (target a))
    (now : s41.regs.get .rcx = addr (a.current))
    : Tracks e m a s41 (compareLog e a) := by
  let s44 := lantern_db_size.next {s41 with flags := Flags.sub .q (addr a.current) (addr (target a)) s41.flags} 3
  have st41 : step i41 s41 = s44 := by
    unfold s44
    rw [step41 _ H41.live,now,goal]
  have f41 : Link e m a s41 s44 41 i41 [] :=
    link ha (s := s41) H41 img41 rfl (by unfold lengthOf;decide) st41 rfl rfl rfl (rfl)
  have H44 : At e s44 44 s44.mem := by
    refine ⟨H41.live,?_,rfl,?_,H41.direction,H41.fp⟩
    · change s41.rip + addr 3 = _;rw [H41.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H41.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s44 s41 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img44 : bytesLoaded (imageBytes (shape a)) e.base s44.mem := img41
  have flag44 : Cc.eval .be s44.flags = decide (a.current ≤ target a) := by
    have := currentBound he
    change Cc.eval .be (Flags.sub .q (addr a.current) (addr (target a)) s41.flags) = _
    rw [lowerEq,addr_exact (by omega),addr_exact (by omega)]
  let s46 := {s44 with rip := e.base + addr (if decide (a.current ≤ target a) then 103 else 46)}
  have st44 : step i44 s44 = s46 :=
    branchStep (len := 2) (off := 44) (d := 57) (dst := 103) .be e H44.pc H44.live
      (bytesLoaded_canonical_at img44 103 (by rw [bodySize];unfold lengthOf;decide)) rfl _ flag44
  have f44 : Link e m a s44 s46 44 i44 [] :=
    link ha (s := s44) H44 img44 rfl (by unfold lengthOf;decide) st44 rfl rfl rfl (rfl)
  have img46 : bytesLoaded (imageBytes (shape a)) e.base s46.mem := img44
  refine f41 (f44 (?_))
  by_cases choice : a.current ≤ target a
  · have H46 : At e s46 103 s46.mem :=
      ⟨H44.live,by unfold s46;rw [decide_eq_true choice];rfl,rfl,H44.regs,H44.direction,H44.fp⟩
    rw [ite_eq_left choice]
    exact noRoot ha he (fun h => Nat.not_le_of_lt h.1 choice) s46 H46 img46 mem view out
  have H46 : At e s46 46 s46.mem :=
      ⟨H44.live,by unfold s46;rw [decide_eq_false choice];rfl,rfl,H44.regs,H44.direction,H44.fp⟩
  rw [ite_eq_right choice]
  exact checkAge ha he (Nat.lt_of_not_ge choice) s46 H46 img46 mem view out goal now

private theorem calculate (ha : admitted e m a) (he : Entry m a) (big : ¬a.number < 5) (near : ¬Future a)
    (s29 : Cpu) (H29 : At e s29 29 s29.mem) (img29 : bytesLoaded (imageBytes (shape a)) e.base s29.mem)
    (mem : s29.mem.read = m)
    (view : s29.regs.get .rdi = addr (a.view))
    (out : s29.regs.get .rdx = addr (a.out))
    (prev : s29.regs.get .rax = addr (a.number-4))
    (now : s29.regs.get .rcx = addr (a.current))
    : Tracks e m a s29 (computeLog e a) := by
  let s33 := lantern_validator_room.shifted s29 .shl .rax (shift a.preset) (addr (a.number-4) <<< shift a.preset) 4
  have st29 : step (i29 (shape a)) s29 = s33 := by
    unfold s33
    refine Eq.trans (lantern_validator_room.shlStep s29 .rax (BitVec.ofNat 8 (shift a.preset)) (shift a.preset) 4 H29.live (by cases a.preset <;> decide) (by cases a.preset <;> decide)) ?_
    rw [show lantern_validator_room.get s29 .rax = _ from prev]
  have f29 : Link e m a s29 s33 29 (i29 (shape a)) [] :=
    link ha (s := s29) H29 img29 rfl (by cases shape a <;> decide) st29 rfl rfl rfl (rfl)
  have H33 : At e s33 33 s33.mem := by
    refine ⟨H29.live,?_,rfl,?_,H29.direction,H29.fp⟩
    · change s29.rip + addr 4 = _;rw [H29.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H29.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s33 s29 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img33 : bytesLoaded (imageBytes (shape a)) e.base s33.mem := img29
  let s37 := lantern_db_size.next {put s33 .rax (addr (target a)) with flags := Flags.sub .q (addr (a.number-4) <<< shift a.preset) 1 s33.flags} 4
  have st33 : step i33 s33 = s37 := by
    unfold s37
    rw [step33 _ H33.live,← scaled he big];rfl
  have f33 : Link e m a s33 s37 33 i33 [] :=
    link ha (s := s33) H33 img33 rfl (by unfold lengthOf;decide) st33 rfl rfl rfl (rfl)
  have H37 : At e s37 37 s37.mem := by
    refine ⟨H33.live,?_,rfl,?_,H33.direction,H33.fp⟩
    · change s33.rip + addr 4 = _;rw [H33.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H33.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s37 s33 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img37 : bytesLoaded (imageBytes (shape a)) e.base s37.mem := img33
  let s39 := {s37 with rip := e.base + addr 41}
  have st37 : step i37 s37 = s39 := by
    unfold s39
    have pc : s37.rip + addr 2 + addr 2 = e.base + addr 41 := by
      rw [H37.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
    rw [i37,step_jmp_rel s37 _ _ H37.live (by
      change canonical (s37.rip + addr 2 + addr 2) = true
      rw [pc];exact bytesLoaded_canonical_at img37 41 (by rw [bodySize];unfold lengthOf;decide))]
    change {s37 with rip := s37.rip + addr 2 + addr 2} = _
    rw [pc]
  have f37 : Link e m a s37 s39 37 i37 [] :=
    link ha (s := s37) H37 img37 rfl (by unfold lengthOf;decide) st37 rfl rfl rfl (rfl)
  have H39 : At e s39 41 s39.mem :=
    ⟨H37.live,rfl,rfl,H37.regs,H37.direction,H37.fp⟩
  have img39 : bytesLoaded (imageBytes (shape a)) e.base s39.mem := img37
  exact f29 (f33 (f37 (checkSlot ha he (before near) s39 H39 img39 mem view out rfl now)))

private theorem checkEpoch (ha : admitted e m a) (he : Entry m a) (big : ¬a.number < 5)
    (s13 : Cpu) (H13 : At e s13 13 s13.mem) (img13 : bytesLoaded (imageBytes (shape a)) e.base s13.mem)
    (mem : s13.mem.read = m)
    (view : s13.regs.get .rdi = addr (a.view))
    (out : s13.regs.get .rdx = addr (a.out))
    (num : s13.regs.get .rax = addr (a.number))
    (now : s13.regs.get .rcx = addr (a.current))
    : Tracks e m a s13 (checkLog e a) := by
  let s17 := lantern_db_size.next {put s13 .rax (addr (a.number-4)) with flags := Flags.sub .q (addr a.number) 4 s13.flags} 4
  have st13 : step i13 s13 = s17 := by
    unfold s17
    rw [step13 _ H13.live,num,← subFour he big];rfl
  have f13 : Link e m a s13 s17 13 i13 [] :=
    link ha (s := s13) H13 img13 rfl (by unfold lengthOf;decide) st13 rfl rfl rfl (rfl)
  have H17 : At e s17 17 s17.mem := by
    refine ⟨H13.live,?_,rfl,?_,H13.direction,H13.fp⟩
    · change s13.rip + addr 4 = _;rw [H13.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H13.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s17 s13 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img17 : bytesLoaded (imageBytes (shape a)) e.base s17.mem := img13
  let s20 := lantern_db_size.next (put s17 .rsi (addr a.current)) 3
  have st17 : step i17 s17 = s20 := by
    unfold s20
    rw [i17,step_mov_reg_reg _ _ _ H17.live,getReg_q,show s17.regs.get .rcx = _ from now];rfl
  have f17 : Link e m a s17 s20 17 i17 [] :=
    link ha (s := s17) H17 img17 rfl (by unfold lengthOf;decide) st17 rfl rfl rfl (rfl)
  have H20 : At e s20 20 s20.mem := by
    refine ⟨H17.live,?_,rfl,?_,H17.direction,H17.fp⟩
    · change s17.rip + addr 3 = _;rw [H17.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H17.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s20 s17 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img20 : bytesLoaded (imageBytes (shape a)) e.base s20.mem := img17
  let s24 := lantern_validator_room.shifted s20 .shr .rsi (shift a.preset) (addr (quarter a)) 4
  have st20 : step (i20 (shape a)) s20 = s24 := by
    unfold s24
    refine Eq.trans (lantern_validator_room.shrStep s20 .rsi (BitVec.ofNat 8 (shift a.preset)) (shift a.preset) 4 H20.live (by cases a.preset <;> decide) (by cases a.preset <;> decide)) ?_
    rw [← divide he];rfl
  have f20 : Link e m a s20 s24 20 (i20 (shape a)) [] :=
    link ha (s := s20) H20 img20 rfl (by cases shape a <;> decide) st20 rfl rfl rfl (rfl)
  have H24 : At e s24 24 s24.mem := by
    refine ⟨H20.live,?_,rfl,?_,H20.direction,H20.fp⟩
    · change s20.rip + addr 4 = _;rw [H20.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H20.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s24 s20 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img24 : bytesLoaded (imageBytes (shape a)) e.base s24.mem := img20
  let s27 := lantern_db_size.next {s24 with flags := Flags.sub .q (addr (quarter a)) (addr (a.number-4)) s24.flags} 3
  have st24 : step i24 s24 = s27 := by
    unfold s27
    rw [step24 _ H24.live];rfl
  have f24 : Link e m a s24 s27 24 i24 [] :=
    link ha (s := s24) H24 img24 rfl (by unfold lengthOf;decide) st24 rfl rfl rfl (rfl)
  have H27 : At e s27 27 s27.mem := by
    refine ⟨H24.live,?_,rfl,?_,H24.direction,H24.fp⟩
    · change s24.rip + addr 3 = _;rw [H24.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H24.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s27 s24 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img27 : bytesLoaded (imageBytes (shape a)) e.base s27.mem := img24
  have flag27 : Cc.eval .b s27.flags = decide (Future a) := by
    have := epochBound he
    exact isLower (x := quarter a) (y := a.number-4) (quarterBound he) (by omega) s24.flags
  let s29 := {s27 with rip := e.base + addr (if decide (Future a) then 103 else 29)}
  have st27 : step i27 s27 = s29 :=
    branchStep (len := 2) (off := 27) (d := 74) (dst := 103) .b e H27.pc H27.live
      (bytesLoaded_canonical_at img27 103 (by rw [bodySize];unfold lengthOf;decide)) rfl _ flag27
  have f27 : Link e m a s27 s29 27 i27 [] :=
    link ha (s := s27) H27 img27 rfl (by unfold lengthOf;decide) st27 rfl rfl rfl (rfl)
  have img29 : bytesLoaded (imageBytes (shape a)) e.base s29.mem := img27
  refine f13 (f17 (f20 (f24 (f27 (?_)))))
  by_cases choice : Future a
  · have H29 : At e s29 103 s29.mem :=
      ⟨H27.live,by unfold s29;rw [decide_eq_true choice];rfl,rfl,H27.regs,H27.direction,H27.fp⟩
    rw [ite_eq_left choice]
    exact noRoot ha he (noFuture choice) s29 H29 img29 mem view out
  have H29 : At e s29 29 s29.mem :=
      ⟨H27.live,by unfold s29;rw [decide_eq_false choice];rfl,rfl,H27.regs,H27.direction,H27.fp⟩
  rw [ite_eq_right choice]
  exact calculate ha he big choice s29 H29 img29 mem view out rfl now

private theorem genesisSlot (ha : admitted e m a) (he : Entry m a) (lo : a.number < 5)
    (s39 : Cpu) (H39 : At e s39 39 s39.mem) (img39 : bytesLoaded (imageBytes (shape a)) e.base s39.mem)
    (mem : s39.mem.read = m)
    (view : s39.regs.get .rdi = addr (a.view))
    (out : s39.regs.get .rdx = addr (a.out))
    (now : s39.regs.get .rcx = addr (a.current))
    : Tracks e m a s39 (earlyLog e a) := by
  let s41 := lantern_db_size.next {put s39 .rax 0 with flags := Flags.logic .d 0 (s39.oracle.bits s39.oracle.cursor) s39.flags, oracle := { s39.oracle with cursor := s39.oracle.cursor + 1 }} 2
  have st39 : step i39 s39 = s41 := by
    unfold s41
    exact successStep s39 H39.live
  have f39 : Link e m a s39 s41 39 i39 [] :=
    link ha (s := s39) H39 img39 rfl (by unfold lengthOf;decide) st39 rfl rfl rfl (rfl)
  have H41 : At e s41 41 s41.mem := by
    refine ⟨H39.live,?_,rfl,?_,H39.direction,H39.fp⟩
    · change s39.rip + addr 2 = _;rw [H39.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H39.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s41 s39 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img41 : bytesLoaded (imageBytes (shape a)) e.base s41.mem := img39
  exact f39 (checkSlot ha he (by rw [small lo];omega) s41 H41 img41 mem view out (by rw [small lo];rfl) now)

theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.cpu (trace e m a) (accesses e m a) := by
  change Tracks e m a e.cpu (itinerary e a)
  let s0 := e.cpu
  have H0 : At e s0 0 s0.mem :=
    ⟨ha.2.live, by rw [← ha.1.offset]; exact ha.2.pc, rfl, fun _ _ _ _ _ _ _ _ _ _ => rfl, ha.2.direction, rfl⟩
  have img0 := loaded ha H0
  have mem : s0.mem.read = m := funext ha.2.memory
  have view : s0.regs.get .rdi = addr a.view := ha.2.argValues 0 (by simp [argsList])
  have epoch : s0.regs.get .rsi = addr a.epoch := ha.2.argValues 1 (by simp [argsList])
  have out : s0.regs.get .rdx = addr a.out := ha.2.argValues 2 (by simp [argsList])
  have ptr0 : s0.regs.get .rsi + addr 0 = addr (a.epoch) := by rw [epoch,← BitVec.ofNat_add,Nat.add_zero]
  have val0 : s0.mem.readSize .q (addr (a.epoch)) = addr (a.number) := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (epochCell he).fit]
    exact congrArg addr (by rw [mem];exact he.numberEq)
  let s3 := lantern_db_size.next (put s0 .rax (addr (a.number))) 3
  have st0 : step i0 s0 = s3 := by
    unfold s3
    refine Eq.trans (movRead s0 .rax .rsi (addr 0) 3 H0.live) ?_
    rw [ptr0,val0] <;> rfl
  have f0 : Link e m a s0 s3 0 i0 [⟨false,addr (a.epoch),8⟩] :=
    link ha (s := s0) H0 img0 rfl (by unfold lengthOf;decide) st0 rfl rfl rfl (by
      change [DataAccess.mk false (s0.regs.get .rsi + 0#64 + addr 0) 8] = _
      rw [BitVec.add_zero,ptr0])
  have H3 : At e s3 3 s3.mem := by
    refine ⟨H0.live,?_,rfl,?_,H0.direction,H0.fp⟩
    · change s0.rip + addr 3 = _;rw [H0.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H0.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s3 s0 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img3 : bytesLoaded (imageBytes (shape a)) e.base s3.mem := img0
  have ptr3 : s3.regs.get .rdi + addr 48 = addr (a.view+48) := by rw [show s3.regs.get .rdi = _ from view,← BitVec.ofNat_add]
  have val3 : s3.mem.readSize .q (addr (a.view+48)) = addr (a.current) := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (fieldCell he 48 (by decide) (by decide)).fit]
    exact congrArg addr (by change u64At s0.mem.read _ = _;rw [mem];exact he.currentEq)
  let s7 := lantern_db_size.next (put s3 .rcx (addr (a.current))) 4
  have st3 : step i3 s3 = s7 := by
    unfold s7
    refine Eq.trans (movRead s3 .rcx .rdi (addr 48) 4 H3.live) ?_
    rw [ptr3,val3] <;> rfl
  have f3 : Link e m a s3 s7 3 i3 [⟨false,addr (a.view+48),8⟩] :=
    link ha (s := s3) H3 img3 rfl (by unfold lengthOf;decide) st3 rfl rfl rfl (by
      change [DataAccess.mk false (s3.regs.get .rdi + 0#64 + addr 48) 8] = _
      rw [BitVec.add_zero,ptr3])
  have H7 : At e s7 7 s7.mem := by
    refine ⟨H3.live,?_,rfl,?_,H3.direction,H3.fp⟩
    · change s3.rip + addr 4 = _;rw [H3.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H3.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s7 s3 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img7 : bytesLoaded (imageBytes (shape a)) e.base s7.mem := img3
  let s11 := lantern_db_size.next {s7 with flags := Flags.sub .q (addr a.number) 5 s7.flags} 4
  have st7 : step i7 s7 = s11 := by
    unfold s11
    rw [step7 _ H7.live];rfl
  have f7 : Link e m a s7 s11 7 i7 [] :=
    link ha (s := s7) H7 img7 rfl (by unfold lengthOf;decide) st7 rfl rfl rfl (rfl)
  have H11 : At e s11 11 s11.mem := by
    refine ⟨H7.live,?_,rfl,?_,H7.direction,H7.fp⟩
    · change s7.rip + addr 4 = _;rw [H7.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H7.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s11 s7 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img11 : bytesLoaded (imageBytes (shape a)) e.base s11.mem := img7
  have flag11 : Cc.eval .b s11.flags = decide (a.number < 5) := by
    exact isLower (epochBound he) (y := 5) (by decide) s7.flags
  let s13 := {s11 with rip := e.base + addr (if decide (a.number < 5) then 39 else 13)}
  have st11 : step i11 s11 = s13 :=
    branchStep (len := 2) (off := 11) (d := 26) (dst := 39) .b e H11.pc H11.live
      (bytesLoaded_canonical_at img11 39 (by rw [bodySize];unfold lengthOf;decide)) rfl _ flag11
  have f11 : Link e m a s11 s13 11 i11 [] :=
    link ha (s := s11) H11 img11 rfl (by unfold lengthOf;decide) st11 rfl rfl rfl (rfl)
  have img13 : bytesLoaded (imageBytes (shape a)) e.base s13.mem := img11
  refine f0 (f3 (f7 (f11 (?_))))
  by_cases lo : a.number < 5
  · have H13 : At e s13 39 s13.mem :=
      ⟨H11.live,by unfold s13;rw [decide_eq_true lo];rfl,rfl,H11.regs,H11.direction,H11.fp⟩
    rw [ite_eq_left lo]
    exact genesisSlot ha he lo s13 H13 img13 mem view out rfl
  have H13 : At e s13 13 s13.mem :=
      ⟨H11.live,by unfold s13;rw [decide_eq_false lo];rfl,rfl,H11.regs,H11.direction,H11.fp⟩
  rw [ite_eq_right lo]
  exact checkEpoch ha he lo s13 H13 img13 mem view out rfl rfl

private theorem bounded (e : Env) (m : Memory) (a : Args) (he : Entry m a) :
    Safe e a (itinerary e a) (stepBound m a) := by
  have nil : Allowed e a [] := by intro _ h;contradiction
  have ret : Allowed e a (returnData e) := nil.add (Or.inl rfl)
  have fin : Safe e a (answer e) 2 := ⟨Nat.le_refl _,ret⟩
  have tail : Safe e a (tailLog e a) 14 :=
    (fin.extend [(e.base+addr 115,i115),(e.base+addr 119,i119),(e.base+addr 123,i123),(e.base+addr 127,i127),(e.base+addr 131,i131),(e.base+addr 135,i135),(e.base+addr 139,i139),(e.base+addr 143,i143),(e.base+addr 147,i147),(e.base+addr 151,i151),(e.base+addr 155,i155),(e.base+addr 159,i159)] [⟨false,addr (a.view+16),8⟩,⟨false,addr (a.view+24),8⟩,⟨false,addr (a.view+32),8⟩,⟨false,addr (a.view+40),8⟩,⟨true,addr (dest a 0),8⟩,⟨true,addr (dest a 1),8⟩,⟨true,addr (dest a 2),8⟩,⟨true,addr (dest a 3),8⟩,⟨true,addr (dest a 4),8⟩,⟨true,addr (dest a 5),8⟩,⟨true,addr (dest a 6),8⟩,⟨true,addr (dest a 7),8⟩]
        (((((((((((((nil.add (Or.inr (Or.inr ⟨dest a 7,8,(outputCell he 7 (by decide)).fit,(outputCell he 7 (by decide)).allow,rfl⟩))).add (Or.inr (Or.inr ⟨dest a 6,8,(outputCell he 6 (by decide)).fit,(outputCell he 6 (by decide)).allow,rfl⟩))).add (Or.inr (Or.inr ⟨dest a 5,8,(outputCell he 5 (by decide)).fit,(outputCell he 5 (by decide)).allow,rfl⟩))).add (Or.inr (Or.inr ⟨dest a 4,8,(outputCell he 4 (by decide)).fit,(outputCell he 4 (by decide)).allow,rfl⟩))).add (Or.inr (Or.inr ⟨dest a 3,8,(outputCell he 3 (by decide)).fit,(outputCell he 3 (by decide)).allow,rfl⟩))).add (Or.inr (Or.inr ⟨dest a 2,8,(outputCell he 2 (by decide)).fit,(outputCell he 2 (by decide)).allow,rfl⟩))).add (Or.inr (Or.inr ⟨dest a 1,8,(outputCell he 1 (by decide)).fit,(outputCell he 1 (by decide)).allow,rfl⟩))).add (Or.inr (Or.inr ⟨dest a 0,8,(outputCell he 0 (by decide)).fit,(outputCell he 0 (by decide)).allow,rfl⟩))).add (Or.inr (Or.inl ⟨a.view+40,8,(fieldCell he 40 (by decide) (by decide)).fit,(fieldCell he 40 (by decide) (by decide)).allow,rfl⟩))).add (Or.inr (Or.inl ⟨a.view+32,8,(fieldCell he 32 (by decide) (by decide)).fit,(fieldCell he 32 (by decide) (by decide)).allow,rfl⟩))).add (Or.inr (Or.inl ⟨a.view+24,8,(fieldCell he 24 (by decide) (by decide)).fit,(fieldCell he 24 (by decide) (by decide)).allow,rfl⟩))).add (Or.inr (Or.inl ⟨a.view+16,8,(fieldCell he 16 (by decide) (by decide)).fit,(fieldCell he 16 (by decide) (by decide)).allow,rfl⟩))))).raise (by simp only [List.length_cons,List.length_nil];omega)
  have zero : Safe e a (zeroLog e a) 18 := (tail.extend [(e.base+addr 103,i103),(e.base+addr 106,i106),(e.base+addr 109,i109),(e.base+addr 112,i112)] []
        (nil)).raise (by simp only [List.length_cons,List.length_nil];omega)
  have sel : Safe e a (selectedLog e a) 23 := (tail.extend [(e.base+addr 59,i59),(e.base+addr 63,i63),(e.base+addr 66,i66),(e.base+addr 70,i70),(e.base+addr 73,i73),(e.base+addr 80,i80),(e.base+addr 87,i87),(e.base+addr 94,i94),(e.base+addr 101,i101)] [⟨false,addr (root a+0*8),8⟩,⟨false,addr (root a+1*8),8⟩,⟨false,addr (root a+2*8),8⟩,⟨false,addr (root a+3*8),8⟩]
        (((((nil.add (Or.inr (Or.inl ⟨root a+3*8,8,(rootCell he 3 (by decide)).fit,(rootCell he 3 (by decide)).allow,rfl⟩))).add (Or.inr (Or.inl ⟨root a+2*8,8,(rootCell he 2 (by decide)).fit,(rootCell he 2 (by decide)).allow,rfl⟩))).add (Or.inr (Or.inl ⟨root a+1*8,8,(rootCell he 1 (by decide)).fit,(rootCell he 1 (by decide)).allow,rfl⟩))).add (Or.inr (Or.inl ⟨root a+0*8,8,(rootCell he 0 (by decide)).fit,(rootCell he 0 (by decide)).allow,rfl⟩))))).raise (by simp only [List.length_cons,List.length_nil];omega)
  have age : Safe e a (ageLog e a) 27 := by
    unfold ageLog
    split
    · exact (zero.extend [(e.base+addr 46,i46),(e.base+addr 49,(i49 (shape a))),(e.base+addr 54,i54),(e.base+addr 57,i57)] []
        (nil)).raise (by simp only [List.length_cons,List.length_nil];omega)
    · exact (sel.extend [(e.base+addr 46,i46),(e.base+addr 49,(i49 (shape a))),(e.base+addr 54,i54),(e.base+addr 57,i57)] []
        (nil)).raise (by simp only [List.length_cons,List.length_nil];omega)
  have cmp : Safe e a (compareLog e a) 29 := by
    unfold compareLog
    split
    · exact (zero.extend [(e.base+addr 41,i41),(e.base+addr 44,i44)] []
        (nil)).raise (by simp only [List.length_cons,List.length_nil];omega)
    · exact (age.extend [(e.base+addr 41,i41),(e.base+addr 44,i44)] []
        (nil)).raise (by simp only [List.length_cons,List.length_nil];omega)
  have test : Safe e a (checkLog e a) 37 := by
    unfold checkLog
    split
    · exact (zero.extend [(e.base+addr 13,i13),(e.base+addr 17,i17),(e.base+addr 20,(i20 (shape a))),(e.base+addr 24,i24),(e.base+addr 27,i27)] []
        (nil)).raise (by simp only [List.length_cons,List.length_nil];omega)
    · exact (cmp.extend [(e.base+addr 13,i13),(e.base+addr 17,i17),(e.base+addr 20,(i20 (shape a))),(e.base+addr 24,i24),(e.base+addr 27,i27),(e.base+addr 29,(i29 (shape a))),(e.base+addr 33,i33),(e.base+addr 37,i37)] []
        (nil)).raise (by simp only [List.length_cons,List.length_nil];omega)
  unfold itinerary stepBound
  split
  · have early : Safe e a (earlyLog e a) 30 := (cmp.extend [(e.base+addr 39,i39)] []
        (nil)).raise (by simp only [List.length_cons,List.length_nil];omega)
    exact (early.extend [(e.base+addr 0,i0),(e.base+addr 3,i3),(e.base+addr 7,i7),(e.base+addr 11,i11)] [⟨false,addr (a.epoch),8⟩,⟨false,addr (a.view+48),8⟩]
        (((nil.add (Or.inr (Or.inl ⟨a.view+48,8,(fieldCell he 48 (by decide) (by decide)).fit,(fieldCell he 48 (by decide) (by decide)).allow,rfl⟩))).add (Or.inr (Or.inl ⟨a.epoch,8,(epochCell he).fit,(epochCell he).allow,rfl⟩))))).raise (by simp only [List.length_cons,List.length_nil];omega)
  · exact (test.extend [(e.base+addr 0,i0),(e.base+addr 3,i3),(e.base+addr 7,i7),(e.base+addr 11,i11)] [⟨false,addr (a.epoch),8⟩,⟨false,addr (a.view+48),8⟩]
        (((nil.add (Or.inr (Or.inl ⟨a.view+48,8,(fieldCell he 48 (by decide) (by decide)).fit,(fieldCell he 48 (by decide) (by decide)).allow,rfl⟩))).add (Or.inr (Or.inl ⟨a.epoch,8,(epochCell he).fit,(epochCell he).allow,rfl⟩))))).raise (by simp only [List.length_cons,List.length_nil];omega)

theorem allowed (e : Env) (m : Memory) (a : Args) (he : Entry m a) :
    Allowed e a (accesses e m a) := (bounded e m a he).access
private theorem dataAllowed {e : Env} {m : Memory} {a : Args} {obs : List (Cpu × Instr)}
    (him : Image e (shape a)) (he : Entry m a) (hacc : accessList obs = accesses e m a)
    (write : Bool) (q : Val) (hq : q ∈ dataBytes e write obs) :
    if write then contract.writable m a q else contract.readable m a q := by
  unfold dataBytes at hq
  rw [hacc] at hq
  have outside := (List.mem_filter.mp hq).2
  obtain ⟨x, hx, hp⟩ := List.mem_flatMap.mp (List.mem_filter.mp hq).1
  have hwrite := beq_iff_eq.mp (List.mem_filter.mp hx).2
  have hraw := (List.mem_filter.mp hx).1
  clear hx hq
  rcases allowed e m a he x hraw with rfl | ⟨d,n,fit,perm,rfl⟩ | ⟨d,n,fit,perm,rfl⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    have hstack := codeRetAddr e him j (List.mem_range.mp hj)
    simp [hstack] at outside
  all_goals
    rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    have h : j < n := List.mem_range.mp hj
    apply perm
    unfold Fits at fit
    unfold Within
    rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
private theorem stackExact {e : Env} {obs : List (Cpu × Instr)}
    (hsp : ∀ x ∈ obs, x.1.regs.get .rsp = e.cpu.regs.get .rsp) (hn : obs ≠ []) :
    stackUse e obs = 8 := by
  apply stackUse_eq_of_const e obs 8
  · intro x hx
    rw [hsp x hx, BitVec.add_comm, BitVec.add_sub_cancel]
    rfl
  · exact hn


theorem short (e : Env) (m : Memory) (a : Args) (he : Entry m a) :
    (trace e m a).length ≤ stepBound m a ∧ observe e.cpu ((trace e m a).map Prod.snd) ≠ [] := by
  refine ⟨(bounded e m a he).length,?_⟩
  unfold trace itinerary;exact List.cons_ne_nil _ _

attribute [local irreducible] result
private theorem contractAt (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a)
    (tr : Log) (hlen : tr.length ≤ stepBound m a) (hn : observe e.cpu (tr.map Prod.snd) ≠ [])
    (h : Runs e m a e.cpu tr (accesses e m a)) :
    (∃ f run, machine.exec e f run) ∧
    ∀ f run, machine.exec e f run → spec.Guarantees .x86_64 stepBound (machine.stack e) m a run ∧ machine.returned e f := by
  obtain ⟨f, hr, hcl, hs, habi, hacc, hc, hsp⟩ := h
  refine ⟨⟨f, project e f tr, ⟨tr, hr, hcl, rfl⟩⟩, ?_⟩
  intro f' run ⟨tr', hr', hcl', hrun⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hr hcl hr' hcl'
  rw [hrun]
  have w := dataAllowed ha.1 he hacc true
  have r := dataAllowed ha.1 he hacc false
  have hh := stackExact hsp hn
  refine ⟨⟨?_,fun q hq => Or.inl (w q hq),fun q hq => Or.inl (r q hq),
    fun q hq _ _ => hs.2 q hq, fun hn q _ => rollback hs.1 hn q, fun _ => rfl, ?_, Nat.le_of_eq hh, hlen,rfl⟩,habi.1⟩
  · change result m a (f.regs.get .rax).toNat f.mem.read
    exact hs.1
  · intro c hmem
    change c ∈ calls e (observe e.cpu (tr.map Prod.snd)) at hmem
    rw [hc] at hmem
    exact (List.not_mem_nil hmem).elim

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a he ha
  obtain ⟨hlen,hn⟩ := short e m a he
  exact contractAt e m a he ha _ hlen hn (execution e m a he ha)

private theorem sameData {e₁ e₂ : Env} {l₁ l₂ : List (Cpu × Instr)}
    (hpub : SamePublic e₁ e₂) (hacc : accessList l₁ = accessList l₂) (w : Bool) :
    dataBytes e₁ w l₁ = dataBytes e₂ w l₂ := by
  obtain ⟨base, text, _, bound, _, sp, _⟩ := hpub
  unfold dataBytes
  rw [hacc]
  simp only [stack, stackLow, Lantern.Proofs.X86_64.Contract.code, base, text, bound, sp]
  rfl
theorem sameFootprintAt {e₁ e₂ : Env} {m₁ m₂ : Memory} {a : Args}
    (base : e₁.base = e₂.base) (sp : e₁.cpu.regs.get .rsp = e₂.cpu.regs.get .rsp) :
    trace e₁ m₁ a = trace e₂ m₂ a ∧ accesses e₁ m₁ a = accesses e₂ m₂ a := by
  have eq : itinerary e₁ a = itinerary e₂ a := by
    simp only [itinerary,earlyLog,checkLog,computeLog,compareLog,ageLog,zeroLog,selectedLog,
      loadLog,tailLog,saveLog,writeGenesis,answer,returnData,base,sp]

  exact ⟨congrArg Path.log eq,congrArg Path.data eq⟩

private theorem samePath {e₁ e₂ : Env} {m₁ m₂ : Memory} {a : Args}
    (_he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (_hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    trace e₁ m₁ a = trace e₂ m₂ a ∧ accesses e₁ m₁ a = accesses e₂ m₂ a := by
  exact sameFootprintAt hp.1 hp.2.2.2.2.2.1

theorem publicTrace : contract.PublicTrace (machine) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ hpub hm hx₁ hx₂

  have u := execution e₁ m₁ a he₁ ha₁
  have v := execution e₂ m₂ a he₂ ha₂
  obtain ⟨ht,hd⟩ := samePath he₁ hpub hm
  generalize trace e₁ m₁ a = t₁ at u ht
  generalize trace e₂ m₂ a = t₂ at v ht
  generalize accesses e₁ m₁ a = x₁ at u hd
  generalize accesses e₂ m₂ a = x₂ at v hd
  obtain ⟨_,hw₁,hcl₁,_,_,hacc₁,hc₁,_⟩ := u
  obtain ⟨_,hw₂,hcl₂,_,_,hacc₂,hc₂,_⟩ := v
  obtain ⟨l₁, hr₁, hclose₁, hp₁⟩ := hx₁
  obtain ⟨l₂, hr₂, hclose₂, hp₂⟩ := hx₂
  obtain ⟨rfl, rfl⟩ := closes_unique hw₁ hcl₁ hr₁ hclose₁
  obtain ⟨rfl, rfl⟩ := closes_unique hw₂ hcl₂ hr₂ hclose₂
  have heq := hacc₁.trans (hd.trans hacc₂.symm)
  rw [hp₁, hp₂]
  exact ⟨sameData hpub heq false, sameData hpub heq true, hc₁.trans hc₂.symm, rfl,
    congrArg List.length ht⟩

def controlExecution (e : Env) (f : Cpu) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ l, Run e.fetch e.cpu l f ∧ closes 0 l = true ∧ pcs = l.map Prod.fst

abbrev ControlTrace : Prop := Lantern.Reference.CommitteeKey.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hpub hm hx₁ hx₂
  obtain ⟨q₁, hw₁, hcl₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨q₂, hw₂, hcl₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨l₁, hr₁, hclose₁, rfl⟩ := hx₁
  obtain ⟨l₂, hr₂, hclose₂, rfl⟩ := hx₂
  obtain ⟨rfl, rfl⟩ := closes_unique hw₁ hcl₁ hr₁ hclose₁
  obtain ⟨rfl, rfl⟩ := closes_unique hw₂ hcl₂ hr₂ hclose₂
  exact congrArg (List.map Prod.fst) (samePath he₁ hpub hm).1

set_option maxHeartbeats 7000000 in
end

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ (machine).admissible e m a := by
  let base : Val := 0x1000

  let args : Args := ⟨.minimal,0x20000,0x22000,0x31000,0,0⟩
  let mem : Mem := mkCodeMem base (imageBytes .minimal)
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := (((Regs.set default .rdi (addr args.view)).set .rsi (addr args.epoch)).set .rdx (addr args.out)).set .rsp 0x10008 }
  let e : Env := ⟨base, (imageBytes .minimal).size, fetchAt (imageBytes .minimal) (instrAt .minimal) base, bytesLoaded (imageBytes .minimal) base,
    True, fun _ => "", c, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 8, 0⟩
  have ent : Entry mem.read args := by
    constructor
    all_goals first
      | (unfold Fits; decide)
      | (unfold Apart; decide)
      | (decide +kernel)
  have written {p : Val} (hw : Writable args p) : Within 0x31020 64 p := hw
  have hload : bytesLoaded (imageBytes .minimal) base mem := by
    exact ⟨by decide, by decide⟩
  have hstack (q : Val) (h : stack e q) : 0x10008 ≤ q.toNat ∧ q.toNat < 0x10010 := by
    change (q - (0x10008#64 + 8 - 8#64)).toNat < 8 at h
    rw [show (0x10008#64 + 8 - 8#64 : Val) = 0x10008#64 from rfl] at h
    bv_omega
  refine ⟨e, mem.read, args, ent, ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩, ?_⟩
  · refine { valid := trivial
             loaded := hload
             live := rfl
             pc := by simp [e, c]
             memory := fun _ => rfl
             argCount := by decide
             argFit := ?_
             argValues := ?_
             direction := rfl
             aligned := by decide
             stackFits := by decide
             returnCanonical := by decide
             stackApart := ?_
             dataApart := ?_
             codePerm := fun _ _ => ⟨trivial, trivial⟩
             stackPerm := fun _ _ => ⟨trivial, trivial⟩
             readPerm := fun _ _ => trivial
             writePerm := fun _ _ => ⟨trivial, trivial⟩ }
    · intro i hi; simp only [argsList, args, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl <;> decide
    · intro i hi
      have h : i = 0 ∨ i = 1 ∨ i = 2 := by change i < 3 at hi; omega
      rcases h with rfl | rfl | rfl <;> rfl
    · intro p hp; have h := hstack p hp
      refine ⟨?_, ?_, ?_⟩
      · change ¬((p - 0x1000#64).toNat < (imageBytes .minimal).size)
        rw [bodySize,show lengthOf .minimal = 166 by decide]; bv_omega
      · change ¬(Within 0x20000 2232 p ∨ Within 0x22000 8 p ∨ Within 0x31000 96 p)
        unfold Within
        omega
      · intro w;have hw := written w; change Within 0x31020 64 p at hw;unfold Within at hw;omega
    · intro p hp
      have hw := written hp
      change Within 0x31020 64 p at hw
      unfold Within at hw
      change ¬((p - 0x1000#64).toNat < (imageBytes .minimal).size)
      rw [bodySize,show lengthOf .minimal = 166 by decide]; bv_omega

end Lantern.Proofs.X86_64.lantern_committee_key

namespace Lantern.X86_64.lantern_committee_key

abbrev machine := Lantern.Proofs.X86_64.lantern_committee_key.machine
abbrev stepBound := Lantern.Proofs.X86_64.lantern_committee_key.stepBound

theorem equal : Lantern.Reference.CommitteeKey.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_committee_key.equal

theorem publicTrace : Lantern.Reference.CommitteeKey.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_committee_key.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.CommitteeKey.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_committee_key.nonVacuity

theorem controlTrace : Lantern.Proofs.X86_64.lantern_committee_key.ControlTrace :=
  Lantern.Proofs.X86_64.lantern_committee_key.controlTrace

end Lantern.X86_64.lantern_committee_key
