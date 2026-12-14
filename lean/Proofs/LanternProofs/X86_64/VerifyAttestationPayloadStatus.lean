import LanternReference.GetMaxPayloadGasLimit
import LanternReference.VerifyAttestationPayloadStatus
import LanternModels.X86_64.lantern_verify_attestation_payload_statusImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.VerifyAttestationPayloadStatus

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.VerifyAttestationPayloadStatus Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 750000
set_option maxRecDepth 8192

private abbrev contract := spec


def imageBytes (_ : Preset) := lantern_verify_attestation_payload_status.bytes0
abbrev stepBound (_ : Memory) (_ : Args) : Nat := 21
private abbrev jump (cc : Cc) (delta : Val) : Instr := ⟨.jcc cc delta, 2⟩
private def i0 : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi,disp := 8}), 4⟩
private def i4 : Instr := ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩
private def i7 : Instr := jump .e 49
private def i9 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdi,disp := 64}), 4⟩
private def i13 : Instr := ⟨.mov .q (.reg .r8) (.mem {base := some .rsi,disp := 0}), 3⟩
private def i16 : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .r8), 3⟩
private def i19 : Instr := jump .e 59
private def i21 : Instr := ⟨.bin .cmp .q (.reg .rcx) (.imm 1), 4⟩
private def i25 : Instr := jump .ne 31
private def i27 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdi,disp := 272}), 7⟩
private def i34 : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
private def i37 : Instr := jump .e 30
private def i39 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdi,disp := 208}), 7⟩
private def i46 : Instr := ⟨.bin .cmp .q (.reg .rax) (.imm 2), 4⟩
private def i50 : Instr := jump .e 17
private def i52 : Instr := ⟨.bin .cmp .q (.reg .rax) (.imm 1), 4⟩
private def i56 : Instr := jump .e 22
private def i58 : Instr := ⟨.mov .d (.reg .rcx) (.imm 0), 5⟩
private def i69 : Instr := ⟨.mov .d (.reg .rcx) (.imm 44), 5⟩
private def i80 : Instr := ⟨.mov .d (.reg .rcx) (.imm 45), 5⟩
private def publish : Instr := ⟨.mov .q (.mem { base := some .rdx }) (.reg .rcx), 3⟩
private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

def program (_ : Preset) : List (Nat × Instr × List UInt8) :=
  [(0,i0,[0x48, 0x8b, 0x4e, 0x8]),
   (4,i4,[0x48, 0x85, 0xc9]),
   (7,i7,[0x74, 0x31]),
   (9,i9,[0x48, 0x8b, 0x47, 0x40]),
   (13,i13,[0x4c, 0x8b, 0x6]),
   (16,i16,[0x4c, 0x39, 0xc0]),
   (19,i19,[0x74, 0x3b]),
   (21,i21,[0x48, 0x83, 0xf9, 0x1]),
   (25,i25,[0x75, 0x1f]),
   (27,i27,[0x48, 0x8b, 0x87, 0x10, 0x1, 0x0, 0x0]),
   (34,i34,[0x48, 0x85, 0xc0]),
   (37,i37,[0x74, 0x1e]),
   (39,i39,[0x48, 0x8b, 0x87, 0xd0, 0x0, 0x0, 0x0]),
   (46,i46,[0x48, 0x83, 0xf8, 0x2]),
   (50,i50,[0x74, 0x11]),
   (52,i52,[0x48, 0x83, 0xf8, 0x1]),
   (56,i56,[0x74, 0x16]),
   (58,i58,[0xb9, 0x0, 0x0, 0x0, 0x0]),
   (63,publish,[0x48, 0x89, 0xa]),
   (66,zeroStatus,[0x31, 0xc0]),
   (68,returnInstr,[0xc3]),
   (69,i69,[0xb9, 0x2c, 0x0, 0x0, 0x0]),
   (74,publish,[0x48, 0x89, 0xa]),
   (77,zeroStatus,[0x31, 0xc0]),
   (79,returnInstr,[0xc3]),
   (80,i80,[0xb9, 0x2d, 0x0, 0x0, 0x0]),
   (85,publish,[0x48, 0x89, 0xa]),
   (88,zeroStatus,[0x31, 0xc0]),
   (90,returnInstr,[0xc3])]

theorem encodingMatches (p : Preset) : (program p).flatMap (·.2.2) = (imageBytes p).data.toList := by cases p <;> decide

def instrAt (p : Preset) (offset : Nat) : Option Instr :=
  ((program p).find? (·.1 == offset)).map (·.2.1)

private theorem bodySize (p : Preset) : (imageBytes p).size = 91 := by cases p <;> decide

def floatingState (s : Cpu) := (s.xmm, s.mxcsr, s.mmx)

structure Image (p : Preset) (e : Env) : Prop where
  offset : e.entryOffset = 0
  size : e.textSize = (imageBytes p).size
  bound : e.bound = 8
  valid : e.valid = True
  fetch : e.fetch = fetchAt (imageBytes p) (instrAt p) e.base
  loaded : e.loaded = bytesLoaded (imageBytes p) e.base

def admitted (e : Env) (m : Memory) (a : Args) : Prop :=
  Image a.preset e ∧ Admissible (argsList a) (contract.readable m a) (contract.writable m a) e m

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
  regs : ∀ g, g ≠ .rax → g ≠ .rcx → g ≠ .r8 → s.regs.get g = e.cpu.regs.get g
  direction : s.flags.df = false
  fp : floatingState s = floatingState e.cpu

private theorem At.same {e : Env} {s t : Cpu} {off len : Nat} {mem : Mem}
    (h : At e s off mem) (live : t.ms = none) (pc : t.rip = s.rip + addr len)
    (memory : t.mem = s.mem) (regs : ∀ g, g ≠ .rax → g ≠ .rcx → g ≠ .r8 → t.regs.get g = s.regs.get g)
    (direction : t.flags.df = s.flags.df) (fp : floatingState t = floatingState s) :
    At e t (off + len) mem := by
  exact ⟨live, by rw [pc, h.pc, BitVec.add_assoc, ← BitVec.ofNat_add],
    memory.trans h.memory, fun g hg hc hd => (regs g hg hc hd).trans (h.regs g hg hc hd),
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
    {p : Preset} (h : Image p e) (hl : bytesLoaded (imageBytes p) e.base s.mem)
    (pc : s.rip = e.base + addr off) (hi : (instrAt p) off = some i)
    (fits : off + i.len ≤ (imageBytes p).size) : e.fetch s = some i := by
  rw [h.fetch]
  exact fetchAt_of_loaded (imageBytes p) (instrAt p) e.base s off i hl pc hi fits (by have := bodySize p; omega)

private theorem storeStep {s : Cpu} (h : s.ms = none) :
    X86.step publish s =
      (s.writeMem .q (s.regs.get .rdx) (s.regs.get .rcx)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, publish, hlive, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Ea.addr, Ea.offset, getReg_q]

private theorem codeRetAddr (e : Env) {p : Preset} (h : Image p e) (j : Nat) (hj : j < 8) :
    stack e (e.cpu.regs.get .rsp + addr j) := by
  unfold stack stackLow
  rw [h.bound]
  change ((e.cpu.regs.get .rsp + addr j) - (e.cpu.regs.get .rsp + 8#64 - 8#64)).toNat < 8
  rw [BitVec.add_sub_cancel, BitVec.add_comm (e.cpu.regs.get .rsp), BitVec.add_sub_cancel]
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)] using hj


abbrev Log := List (Val × Instr)
private def output (e : Env) (a : Args) (v : Nat) :=
  e.cpu.mem.writeSize .q (addr a.out) (addr v)

private def Runs (e : Env) (a : Args) (s : Cpu) (v : Nat) (tr : Log) (acc : List DataAccess) : Prop :=
  ∃ f, Run e.fetch s tr f ∧ closes 0 tr = true ∧ (f.regs.get .rax).toNat = Status.OK ∧
    machine.returned e f ∧ f.mem = output e a v ∧ accessList (observe s (tr.map Prod.snd)) = acc ∧
    calls e (observe s (tr.map Prod.snd)) = [] ∧
    (∀ x ∈ observe s (tr.map Prod.snd), x.1.regs.get .rsp = e.cpu.regs.get .rsp)

private theorem loaded {e : Env} {s : Cpu} {m : Memory} {a : Args} {i : Nat}
    (ha : admitted e m a) (h : At e s i e.cpu.mem) :
    bytesLoaded (imageBytes a.preset) e.base s.mem := by
  rw [h.memory, ← ha.1.loaded]
  exact ha.2.loaded

private theorem At.sp {e : Env} {s : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) :
    s.regs.get .rsp = e.cpu.regs.get .rsp := h.regs _ (by decide) (by decide) (by decide)

private theorem unchanged {e : Env} {a : Args} {m : Memory} (he : Entry m a) {v : Nat}
    (q : Val) (hq : ¬Within a.out 8 q) : (output e a v).read q = e.cpu.mem.read q :=
  writeSize_q_unchanged _ _ _ he.outFits q hq

private theorem afterStore {e : Env} {a : Args} {m : Memory} (he : Entry m a)
    (ha : admitted e m a) (v : Nat) : bytesLoaded (imageBytes a.preset) e.base (output e a v) := by
  have hcode : bytesLoaded (imageBytes a.preset) e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
  refine ⟨hcode.1,fun j => ⟨(hcode.2 j).1,?_⟩⟩
  have inCode : code e (e.base + addr j.val) := by
    unfold Lantern.Proofs.X86_64.Contract.code
    rw [ha.1.size,BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have : j.val < (imageBytes a.preset).size := j.isLt; have := bodySize a.preset; omega)]
    exact j.isLt
  rw [unchanged he _ (fun hw => ha.2.dataApart _ hw inCode)]
  exact (hcode.2 j).2

private theorem prepend {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {s t : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) (bytes : bytesLoaded (imageBytes a.preset) e.base s.mem)
    {op : Instr} (found : instrAt a.preset i = some op)
    (fits : i + op.len ≤ 91) (ht : t = step op s)
    (nr : isReturn op = false) (nc : isCall op = false) (nm : callName e s op = none)
    {items : List DataAccess} (acc : accessOf op s = items)
    {n : Nat} {rest : Log} {remaining : List DataAccess}
    (tail : Runs e a t n rest remaining) :
    Runs e a s n ((e.base+addr i,op)::rest) (items ++ remaining) := by
  obtain ⟨f,walk,closed,status,abi,frame,data,callsTail,sp⟩ := tail
  have obs : observe s (((e.base+addr i,op)::rest).map Prod.snd) =
      (s,op)::observe t (rest.map Prod.snd) := by
    rw [ht]; rfl
  refine ⟨f,?_,?_,status,abi,frame,?_,?_,?_⟩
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


private theorem done {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (v i : Nat) (op : instrAt a.preset i = some returnInstr) (bound : i+1 ≤ 91)
    (s : Cpu) (p : At e s i (output e a v)) (zero : s.regs.get .rax = 0) :
    Runs e a s v [(e.base + addr i,returnInstr)] [⟨false,e.cpu.regs.get .rsp,8⟩] := by
  have mem : s.mem.readSize .q (s.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [p.memory,p.sp]
    unfold Mem.readSize
    apply Mem.readN_congr
    intro j hj
    exact unchanged he _ (fun hw => (ha.2.stackApart _ (codeRetAddr e ha.1 j hj)).2.2 hw)
  have can : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true := mem.symm ▸ ha.2.returnCanonical
  let f := step returnInstr s
  obtain ⟨_,mf,pcf,dff,spf,gf⟩ := Lantern.Proofs.X86_64.lantern_app_fork.step_i36 s p.live can
  have preserved : Returned e f := by
    refine ⟨pcf.trans mem,spf.trans (congrArg (· + 8) p.sp),?_,dff.trans p.direction⟩
    intro g hg
    simp [sysvCalleeSaved] at hg
    have hr : g ≠ .rsp ∧ g ≠ .rax ∧ g ≠ .rcx ∧ g ≠ .r8 := by
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (gf g hr.1).trans (p.regs g hr.2.1 hr.2.2.1 hr.2.2.2)
  have post : (f.regs.get .rax).toNat = Status.OK :=
    congrArg BitVec.toNat ((gf .rax (by decide)).trans zero)
  refine ⟨f,?_,rfl,post,⟨preserved,(returnFP p.live can).trans p.fp⟩,mf.trans p.memory,?_,rfl,?_⟩
  · rw [← p.pc]
    exact .step p.live (encodedFetch ha.1 (p.memory.symm ▸ afterStore he ha v) p.pc op
      (by rw [bodySize]; exact bound)) (.nil _)
  · rw [← p.sp]; rfl
  · intro x hx
    change x ∈ [(s,returnInstr)] at hx
    rw [List.mem_singleton.mp hx]
    exact p.sp

private theorem storeCount {e : Env} {a : Args} {m : Memory} (ha : admitted e m a)
    (i v : Nat) (s b : Cpu) (p : At e s i e.cpu.mem) (hb : b = step publish s)
    (val : s.regs.get .rcx = addr v) :
    At e b (i+3) (output e a v) ∧ accessOf publish s = [⟨true,addr a.out,8⟩] := by
  have outArg : s.regs.get .rdx = addr a.out :=
    (p.regs .rdx (by decide) (by decide) (by decide)).trans (ha.2.argValues 2 (by simp [argsList]))
  rw [hb,storeStep p.live]
  refine ⟨⟨p.live,?_,?_,p.regs,p.direction,p.fp⟩,?_⟩
  · change s.rip + addr 3 = _
    rw [p.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  · change s.mem.writeSize .q _ _ = _
    rw [p.memory,outArg,val]; rfl
  · simp [accessOf,dataAccesses,operandAccess,publish,Ea.addr,Ea.offset,outArg]

private theorem zeroed {e : Env} {s b : Cpu} {mem : Mem} {i : Nat}
    (h : At e s i mem) (hb : b = step zeroStatus s) :
    At e b (i+2) mem ∧ b.regs.get .rax = 0 := by
  obtain ⟨l,m,pc,df,v,g⟩ := Lantern.Proofs.X86_64.lantern_app_fork.step_i34 s h.live
  rw [hb]
  exact ⟨h.same (len := 2) l pc m (fun x hx _ _ => g x hx) df (zeroFP h.live),v⟩


private def exitData (e : Env) (a : Args) : List DataAccess :=
  [⟨true,addr a.out,8⟩,⟨false,e.cpu.regs.get .rsp,8⟩]


private theorem branch {e : Env} {m : Memory} {a : Args} {s t : Cpu} {i : Nat}
    (ha : admitted e m a) (h : At e s i e.cpu.mem) (cc : Cc) (delta : Val)
    (ht : t = step (jump cc delta) s)
    (target : Nat) (ok : target < 91) (offset : addr (i+2) + delta = addr target)
    (P : Prop) [Decidable P] (flag : cc.eval s.flags = decide P) :
    At e t (if P then target else i+2) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr (i+2) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have dest : s.rip + addr 2 + delta = e.base + addr target := by rw [fall,BitVec.add_assoc,offset]
  have canon : canonical (s.rip + addr 2 + delta) = true := by
    rw [dest]; exact ((loaded ha h).2 ⟨target,by rw [bodySize];exact ok⟩).1
  rw [ht,jump,step_jcc cc delta h.live (fun _ => canon)]
  simp only [flag,decide_eq_true_eq]
  rw [show BitVec.ofNat 64 2 = addr 2 from rfl,dest,fall]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,h.fp⟩,trivial⟩
  split <;> rfl


private theorem cc_eq (a b : Val) (f : Flags) :
    Cc.eval .e (Flags.sub .q a b f) = decide (a = b) := by
  simp only [Cc.eval, Flags.sub, Flags.fromResult, Value.isZero, Flags.subResult, trunc_q]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  bv_omega

private theorem outcome58 {e : Env} {m : Memory} {a : Args} (he : Entry m a)
    (ha : admitted e m a) (s : Cpu) (h : At e s 58 e.cpu.mem) :
    Runs e a s 0 [(e.base+addr 58,i58),(e.base+addr 63,publish),
      (e.base+addr 66,zeroStatus),(e.base+addr 68,returnInstr)] (exitData e a) := by
  obtain ⟨b,hb⟩ : ∃ b, b = step i58 s := ⟨_,rfl⟩
  have B : At e b 63 e.cpu.mem := by
    rw [hb,i58,step_mov_reg_imm .d .rcx 0 h.live]
    refine h.same (len := 5) h.live rfl rfl ?_ rfl rfl
    intro g _ hg _
    simp [hg,Ne.symm hg]
  have val : b.regs.get .rcx = addr 0 := by rw [hb,i58,step_mov_reg_imm .d .rcx 0 h.live];rfl
  obtain ⟨c,hc⟩ : ∃ c, c = step publish b := ⟨_,rfl⟩
  obtain ⟨d,hd⟩ : ∃ d, d = step zeroStatus c := ⟨_,rfl⟩
  obtain ⟨C,w⟩ := storeCount ha 63 0 b c B hc val
  obtain ⟨D,z⟩ := zeroed C hd
  have last := done he ha 0 68 rfl (by decide) d D z
  have clear := prepend ha C (C.memory.symm ▸ afterStore he ha 0) rfl (by decide) hd
    rfl rfl rfl (items := []) rfl last
  have publishStep := prepend ha B (loaded ha B) rfl (by decide) hc rfl rfl rfl w clear
  exact prepend ha h (loaded ha h) rfl (by decide) hb rfl rfl rfl (items := []) rfl publishStep

private theorem outcome69 {e : Env} {m : Memory} {a : Args} (he : Entry m a)
    (ha : admitted e m a) (s : Cpu) (h : At e s 69 e.cpu.mem) :
    Runs e a s 44 [(e.base+addr 69,i69),(e.base+addr 74,publish),
      (e.base+addr 77,zeroStatus),(e.base+addr 79,returnInstr)] (exitData e a) := by
  obtain ⟨b,hb⟩ : ∃ b, b = step i69 s := ⟨_,rfl⟩
  have B : At e b 74 e.cpu.mem := by
    rw [hb,i69,step_mov_reg_imm .d .rcx 44 h.live]
    refine h.same (len := 5) h.live rfl rfl ?_ rfl rfl
    intro g _ hg _
    simp [hg,Ne.symm hg]
  have val : b.regs.get .rcx = addr 44 := by rw [hb,i69,step_mov_reg_imm .d .rcx 44 h.live];rfl
  obtain ⟨c,hc⟩ : ∃ c, c = step publish b := ⟨_,rfl⟩
  obtain ⟨d,hd⟩ : ∃ d, d = step zeroStatus c := ⟨_,rfl⟩
  obtain ⟨C,w⟩ := storeCount ha 74 44 b c B hc val
  obtain ⟨D,z⟩ := zeroed C hd
  have last := done he ha 44 79 rfl (by decide) d D z
  have clear := prepend ha C (C.memory.symm ▸ afterStore he ha 44) rfl (by decide) hd
    rfl rfl rfl (items := []) rfl last
  have publishStep := prepend ha B (loaded ha B) rfl (by decide) hc rfl rfl rfl w clear
  exact prepend ha h (loaded ha h) rfl (by decide) hb rfl rfl rfl (items := []) rfl publishStep

private theorem outcome80 {e : Env} {m : Memory} {a : Args} (he : Entry m a)
    (ha : admitted e m a) (s : Cpu) (h : At e s 80 e.cpu.mem) :
    Runs e a s 45 [(e.base+addr 80,i80),(e.base+addr 85,publish),
      (e.base+addr 88,zeroStatus),(e.base+addr 90,returnInstr)] (exitData e a) := by
  obtain ⟨b,hb⟩ : ∃ b, b = step i80 s := ⟨_,rfl⟩
  have B : At e b 85 e.cpu.mem := by
    rw [hb,i80,step_mov_reg_imm .d .rcx 45 h.live]
    refine h.same (len := 5) h.live rfl rfl ?_ rfl rfl
    intro g _ hg _
    simp [hg,Ne.symm hg]
  have val : b.regs.get .rcx = addr 45 := by rw [hb,i80,step_mov_reg_imm .d .rcx 45 h.live];rfl
  obtain ⟨c,hc⟩ : ∃ c, c = step publish b := ⟨_,rfl⟩
  obtain ⟨d,hd⟩ : ∃ d, d = step zeroStatus c := ⟨_,rfl⟩
  obtain ⟨C,w⟩ := storeCount ha 85 45 b c B hc val
  obtain ⟨D,z⟩ := zeroed C hd
  have last := done he ha 45 90 rfl (by decide) d D z
  have clear := prepend ha C (C.memory.symm ▸ afterStore he ha 45) rfl (by decide) hd
    rfl rfl rfl (items := []) rfl last
  have publishStep := prepend ha B (loaded ha B) rfl (by decide) hc rfl rfl rfl w clear
  exact prepend ha h (loaded ha h) rfl (by decide) hb rfl rfl rfl (items := []) rfl publishStep

private theorem i0Step {s : Cpu} (h : s.ms = none) :
    X86.step i0 s = (s.setReg .q .rcx (s.mem.readSize .q (s.regs.get .rsi + 8))).setRip
      (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i0,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q]

private theorem i9Step {s : Cpu} (h : s.ms = none) :
    X86.step i9 s = (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rdi + 64))).setRip
      (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i9,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q]

private theorem i13Step {s : Cpu} (h : s.ms = none) :
    X86.step i13 s = (s.setReg .q .r8 (s.mem.readSize .q (s.regs.get .rsi + 0))).setRip
      (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i13,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q]

private theorem i27Step {s : Cpu} (h : s.ms = none) :
    X86.step i27 s = (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rdi + 272))).setRip
      (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i27,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q]

private theorem i39Step {s : Cpu} (h : s.ms = none) :
    X86.step i39 s = (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rdi + 208))).setRip
      (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i39,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q]

private theorem i4Step {s : Cpu} (h : s.ms = none) :
    X86.step i4 s =
      (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .rcx) s.undefBit.1 s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i4,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult]

private theorem i34Step {s : Cpu} (h : s.ms = none) :
    X86.step i34 s =
      (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .rax) s.undefBit.1 s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i34,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult]

private theorem i16Step {s : Cpu} (h : s.ms = none) :
    X86.step i16 s = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.regs.get .r8) s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i16,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q]
  <;> rfl

private theorem i21Step {s : Cpu} (h : s.ms = none) :
    X86.step i21 s = (s.setFlags (Flags.sub .q (s.regs.get .rcx) 1 s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i21,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q]
  <;> rfl

private theorem i46Step {s : Cpu} (h : s.ms = none) :
    X86.step i46 s = (s.setFlags (Flags.sub .q (s.regs.get .rax) 2 s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i46,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q]
  <;> rfl

private theorem i52Step {s : Cpu} (h : s.ms = none) :
    X86.step i52 s = (s.setFlags (Flags.sub .q (s.regs.get .rax) 1 s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i52,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q]
  <;> rfl

def events (e : Env) (_ : Preset) (route : Path) : Log :=
  match route with
  | .zero => [(e.base+addr 0,i0),
      (e.base+addr 4,i4),
      (e.base+addr 7,i7),
      (e.base+addr 58,i58),
      (e.base+addr 63,publish),
      (e.base+addr 66,zeroStatus),
      (e.base+addr 68,returnInstr)]
  | .same => [(e.base+addr 0,i0),
      (e.base+addr 4,i4),
      (e.base+addr 7,i7),
      (e.base+addr 9,i9),
      (e.base+addr 13,i13),
      (e.base+addr 16,i16),
      (e.base+addr 19,i19),
      (e.base+addr 80,i80),
      (e.base+addr 85,publish),
      (e.base+addr 88,zeroStatus),
      (e.base+addr 90,returnInstr)]
  | .other => [(e.base+addr 0,i0),
      (e.base+addr 4,i4),
      (e.base+addr 7,i7),
      (e.base+addr 9,i9),
      (e.base+addr 13,i13),
      (e.base+addr 16,i16),
      (e.base+addr 19,i19),
      (e.base+addr 21,i21),
      (e.base+addr 25,i25),
      (e.base+addr 58,i58),
      (e.base+addr 63,publish),
      (e.base+addr 66,zeroStatus),
      (e.base+addr 68,returnInstr)]
  | .unseen => [(e.base+addr 0,i0),
      (e.base+addr 4,i4),
      (e.base+addr 7,i7),
      (e.base+addr 9,i9),
      (e.base+addr 13,i13),
      (e.base+addr 16,i16),
      (e.base+addr 19,i19),
      (e.base+addr 21,i21),
      (e.base+addr 25,i25),
      (e.base+addr 27,i27),
      (e.base+addr 34,i34),
      (e.base+addr 37,i37),
      (e.base+addr 69,i69),
      (e.base+addr 74,publish),
      (e.base+addr 77,zeroStatus),
      (e.base+addr 79,returnInstr)]
  | .optimistic => [(e.base+addr 0,i0),
      (e.base+addr 4,i4),
      (e.base+addr 7,i7),
      (e.base+addr 9,i9),
      (e.base+addr 13,i13),
      (e.base+addr 16,i16),
      (e.base+addr 19,i19),
      (e.base+addr 21,i21),
      (e.base+addr 25,i25),
      (e.base+addr 27,i27),
      (e.base+addr 34,i34),
      (e.base+addr 37,i37),
      (e.base+addr 39,i39),
      (e.base+addr 46,i46),
      (e.base+addr 50,i50),
      (e.base+addr 69,i69),
      (e.base+addr 74,publish),
      (e.base+addr 77,zeroStatus),
      (e.base+addr 79,returnInstr)]
  | .invalid => [(e.base+addr 0,i0),
      (e.base+addr 4,i4),
      (e.base+addr 7,i7),
      (e.base+addr 9,i9),
      (e.base+addr 13,i13),
      (e.base+addr 16,i16),
      (e.base+addr 19,i19),
      (e.base+addr 21,i21),
      (e.base+addr 25,i25),
      (e.base+addr 27,i27),
      (e.base+addr 34,i34),
      (e.base+addr 37,i37),
      (e.base+addr 39,i39),
      (e.base+addr 46,i46),
      (e.base+addr 50,i50),
      (e.base+addr 52,i52),
      (e.base+addr 56,i56),
      (e.base+addr 80,i80),
      (e.base+addr 85,publish),
      (e.base+addr 88,zeroStatus),
      (e.base+addr 90,returnInstr)]
  | .valid => [(e.base+addr 0,i0),
      (e.base+addr 4,i4),
      (e.base+addr 7,i7),
      (e.base+addr 9,i9),
      (e.base+addr 13,i13),
      (e.base+addr 16,i16),
      (e.base+addr 19,i19),
      (e.base+addr 21,i21),
      (e.base+addr 25,i25),
      (e.base+addr 27,i27),
      (e.base+addr 34,i34),
      (e.base+addr 37,i37),
      (e.base+addr 39,i39),
      (e.base+addr 46,i46),
      (e.base+addr 50,i50),
      (e.base+addr 52,i52),
      (e.base+addr 56,i56),
      (e.base+addr 58,i58),
      (e.base+addr 63,publish),
      (e.base+addr 66,zeroStatus),
      (e.base+addr 68,returnInstr)]

def trace (e : Env) (m : Memory) (a : Args) := events e a.preset (path m a)

def memoryLog (e : Env) (a : Args) (route : Path) : List DataAccess :=
  match route with
  | .zero => ⟨false,addr (a.slot+8),8⟩ :: exitData e a
  | .same => ⟨false,addr (a.slot+8),8⟩ :: ⟨false,addr (a.node+64),8⟩ :: ⟨false,addr (a.slot+0),8⟩ :: exitData e a
  | .other => ⟨false,addr (a.slot+8),8⟩ :: ⟨false,addr (a.node+64),8⟩ :: ⟨false,addr (a.slot+0),8⟩ :: exitData e a
  | .unseen => ⟨false,addr (a.slot+8),8⟩ :: ⟨false,addr (a.node+64),8⟩ :: ⟨false,addr (a.slot+0),8⟩ :: ⟨false,addr (a.node+272),8⟩ :: exitData e a
  | .optimistic => ⟨false,addr (a.slot+8),8⟩ :: ⟨false,addr (a.node+64),8⟩ :: ⟨false,addr (a.slot+0),8⟩ :: ⟨false,addr (a.node+272),8⟩ :: ⟨false,addr (a.node+208),8⟩ :: exitData e a
  | .invalid => ⟨false,addr (a.slot+8),8⟩ :: ⟨false,addr (a.node+64),8⟩ :: ⟨false,addr (a.slot+0),8⟩ :: ⟨false,addr (a.node+272),8⟩ :: ⟨false,addr (a.node+208),8⟩ :: exitData e a
  | .valid => ⟨false,addr (a.slot+8),8⟩ :: ⟨false,addr (a.node+64),8⟩ :: ⟨false,addr (a.slot+0),8⟩ :: ⟨false,addr (a.node+272),8⟩ :: ⟨false,addr (a.node+208),8⟩ :: exitData e a

def accesses (e : Env) (m : Memory) (a : Args) := memoryLog e a (path m a)

set_option maxHeartbeats 3000000 in
theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Runs e a e.cpu (ref m a) (trace e m a) (accesses e m a) := by
  let s0 := e.cpu
  have H0 : At e s0 0 e.cpu.mem :=
    ⟨ha.2.live,by rw [← ha.1.offset];exact ha.2.pc,rfl,fun _ _ _ _ => rfl,ha.2.direction,rfl⟩
  have peer {i : Nat} {s : Cpu} (h : At e s i e.cpu.mem) : s.regs.get .rdi = addr a.node :=
    (h.regs .rdi (by decide) (by decide) (by decide)).trans (ha.2.argValues 0 (by simp [argsList]))
  have field {i : Nat} {s : Cpu} (h : At e s i e.cpu.mem) (d : Nat) (ok : d+8 ≤ 280) :
      s.mem.readSize .q (s.regs.get .rdi + addr d) = addr (u64At m (a.node+d)) := by
    rw [peer h,h.memory,← BitVec.ofNat_add]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory
      (by have := he.nodeFit;unfold Fits at *;omega)
  have dataArg {i : Nat} {s : Cpu} (h : At e s i e.cpu.mem) : s.regs.get .rsi = addr a.slot :=
    (h.regs .rsi (by decide) (by decide) (by decide)).trans (ha.2.argValues 1 (by simp [argsList]))
  have voteRead {i : Nat} {s : Cpu} (h : At e s i e.cpu.mem) (d : Nat) (ok : d+8 ≤ 16) :
      s.mem.readSize .q (s.regs.get .rsi + addr d) = addr (u64At m (a.slot+d)) := by
    rw [dataArg h,h.memory,← BitVec.ofNat_add]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory
      (by have := he.slotFit;unfold Fits at *;omega)
  rw [ref_eq,trace,accesses]
  unfold path choose
  obtain ⟨s4,w0⟩ : ∃ t, t = step i0 s0 := ⟨_,rfl⟩
  have H4 : At e s4 4 e.cpu.mem := by
    rw [w0,i0Step H0.live]
    refine H0.same (len := 4) H0.live rfl rfl ?_ rfl rfl
    intro g hg hc hr
    exact setReg_q_ne _ _ _ _ hc
  have obs0 : accessOf i0 s0 = [⟨false,addr (a.slot+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i0,Ea.addr,Ea.offset,dataArg H0,addr,BitVec.ofNat_add]
  have v4 : s4.regs.get .rcx = index m a := by
    rw [w0,i0Step H0.live,Cpu.setRip_regs,setReg_q_same]
    exact voteRead H0 8 (by decide)
  obtain ⟨s7,w4⟩ : ∃ t, t = step i4 s4 := ⟨_,rfl⟩
  have H7 : At e s7 7 e.cpu.mem := by
    rw [w4,i4Step H4.live]
    refine H4.same (len := 3) H4.live rfl rfl (fun _ _ _ _ => rfl) rfl rfl
  have flag7 : Cc.e.eval s7.flags = decide (index m a = 0) := by
    rw [w4,i4Step H4.live,v4]
    simp [Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,trunc_q]
    <;> exact Bool.eq_iff_iff.mpr (by simp)
  obtain ⟨s9,w7⟩ : ∃ t, t = step i7 s7 := ⟨_,rfl⟩
  obtain ⟨H9,regs9⟩ := branch ha H7 .e 49 w7 58 (by decide) (by decide)
    (index m a = 0) flag7
  by_cases b7 : index m a = 0
  · rw [ite_eq_left b7] at H9 ⊢
    refine prepend ha H0 (loaded ha H0) rfl (by decide) w0 rfl rfl rfl obs0 ?_
    refine prepend ha H4 (loaded ha H4) rfl (by decide) w4 rfl rfl rfl (items := []) rfl ?_
    refine prepend ha H7 (loaded ha H7) rfl (by decide) w7 rfl rfl rfl (items := []) rfl ?_
    exact outcome58 he ha _ H9
  rw [ite_eq_right b7] at H9 ⊢
  obtain ⟨s13,w9⟩ : ∃ t, t = step i9 s9 := ⟨_,rfl⟩
  have H13 : At e s13 13 e.cpu.mem := by
    rw [w9,i9Step H9.live]
    refine H9.same (len := 4) H9.live rfl rfl ?_ rfl rfl
    intro g hg hc hr
    exact setReg_q_ne _ _ _ _ hg
  have obs9 : accessOf i9 s9 = [⟨false,addr (a.node+64),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i9,Ea.addr,Ea.offset,peer H9,addr,BitVec.ofNat_add]
  have v13 : s13.regs.get .rax = blockSlot m a := by
    rw [w9,i9Step H9.live,Cpu.setRip_regs,setReg_q_same]
    exact field H9 64 (by decide)
  obtain ⟨s16,w13⟩ : ∃ t, t = step i13 s13 := ⟨_,rfl⟩
  have H16 : At e s16 16 e.cpu.mem := by
    rw [w13,i13Step H13.live]
    refine H13.same (len := 3) H13.live rfl rfl ?_ rfl rfl
    intro g hg hc hr
    exact setReg_q_ne _ _ _ _ hr
  have obs13 : accessOf i13 s13 = [⟨false,addr (a.slot+0),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i13,Ea.addr,Ea.offset,dataArg H13,addr,BitVec.ofNat_add]
  have v16 : s16.regs.get .r8 = voteSlot m a := by
    rw [w13,i13Step H13.live,Cpu.setRip_regs,setReg_q_same]
    exact voteRead H13 0 (by decide)
  obtain ⟨s19,w16⟩ : ∃ t, t = step i16 s16 := ⟨_,rfl⟩
  have H19 : At e s19 19 e.cpu.mem := by
    rw [w16,i16Step H16.live]
    refine H16.same (len := 3) H16.live rfl rfl (fun _ _ _ _ => rfl) rfl rfl
  have flag19 : Cc.e.eval s19.flags = decide (blockSlot m a = voteSlot m a) := by
    have keep : s16.regs.get .rax = blockSlot m a := by rw [w13,i13Step H13.live];exact v13
    rw [w16,i16Step H16.live,keep,v16]
    exact cc_eq ..
  obtain ⟨s21,w19⟩ : ∃ t, t = step i19 s19 := ⟨_,rfl⟩
  obtain ⟨H21,regs21⟩ := branch ha H19 .e 59 w19 80 (by decide) (by decide)
    (blockSlot m a = voteSlot m a) flag19
  by_cases b19 : blockSlot m a = voteSlot m a
  · rw [ite_eq_left b19] at H21 ⊢
    refine prepend ha H0 (loaded ha H0) rfl (by decide) w0 rfl rfl rfl obs0 ?_
    refine prepend ha H4 (loaded ha H4) rfl (by decide) w4 rfl rfl rfl (items := []) rfl ?_
    refine prepend ha H7 (loaded ha H7) rfl (by decide) w7 rfl rfl rfl (items := []) rfl ?_
    refine prepend ha H9 (loaded ha H9) rfl (by decide) w9 rfl rfl rfl obs9 ?_
    refine prepend ha H13 (loaded ha H13) rfl (by decide) w13 rfl rfl rfl obs13 ?_
    refine prepend ha H16 (loaded ha H16) rfl (by decide) w16 rfl rfl rfl (items := []) rfl ?_
    refine prepend ha H19 (loaded ha H19) rfl (by decide) w19 rfl rfl rfl (items := []) rfl ?_
    exact outcome80 he ha _ H21
  rw [ite_eq_right b19] at H21 ⊢
  obtain ⟨s25,w21⟩ : ∃ t, t = step i21 s21 := ⟨_,rfl⟩
  have H25 : At e s25 25 e.cpu.mem := by
    rw [w21,i21Step H21.live]
    refine H21.same (len := 4) H21.live rfl rfl (fun _ _ _ _ => rfl) rfl rfl
  have flag25 : Cc.ne.eval s25.flags = decide (index m a ≠ 1) := by
    have keep : s21.regs.get .rcx = index m a := by
      rw [regs21,w16,i16Step H16.live,w13,i13Step H13.live]
      change (s13.setReg .q .r8 (s13.mem.readSize .q (s13.regs.get .rsi + 0))).regs.get .rcx = _
      rw [setReg_q_ne _ _ _ _ (by decide),w9,i9Step H9.live,Cpu.setRip_regs,setReg_q_ne _ _ _ _ (by decide)]
      rw [regs9,w4,i4Step H4.live]
      exact v4
    rw [w21,i21Step H21.live,keep]
    change (!Cc.e.eval (Flags.sub .q _ _ _)) = _
    rw [cc_eq];simp
  obtain ⟨s27,w25⟩ : ∃ t, t = step i25 s25 := ⟨_,rfl⟩
  obtain ⟨H27,regs27⟩ := branch ha H25 .ne 31 w25 58 (by decide) (by decide)
    (index m a ≠ 1) flag25
  by_cases b25 : index m a ≠ 1
  · rw [ite_eq_left b25] at H27 ⊢
    refine prepend ha H0 (loaded ha H0) rfl (by decide) w0 rfl rfl rfl obs0 ?_
    refine prepend ha H4 (loaded ha H4) rfl (by decide) w4 rfl rfl rfl (items := []) rfl ?_
    refine prepend ha H7 (loaded ha H7) rfl (by decide) w7 rfl rfl rfl (items := []) rfl ?_
    refine prepend ha H9 (loaded ha H9) rfl (by decide) w9 rfl rfl rfl obs9 ?_
    refine prepend ha H13 (loaded ha H13) rfl (by decide) w13 rfl rfl rfl obs13 ?_
    refine prepend ha H16 (loaded ha H16) rfl (by decide) w16 rfl rfl rfl (items := []) rfl ?_
    refine prepend ha H19 (loaded ha H19) rfl (by decide) w19 rfl rfl rfl (items := []) rfl ?_
    refine prepend ha H21 (loaded ha H21) rfl (by decide) w21 rfl rfl rfl (items := []) rfl ?_
    refine prepend ha H25 (loaded ha H25) rfl (by decide) w25 rfl rfl rfl (items := []) rfl ?_
    exact outcome58 he ha _ H27
  rw [ite_eq_right b25] at H27 ⊢
  obtain ⟨s34,w27⟩ : ∃ t, t = step i27 s27 := ⟨_,rfl⟩
  have H34 : At e s34 34 e.cpu.mem := by
    rw [w27,i27Step H27.live]
    refine H27.same (len := 7) H27.live rfl rfl ?_ rfl rfl
    intro g hg hc hr
    exact setReg_q_ne _ _ _ _ hg
  have obs27 : accessOf i27 s27 = [⟨false,addr (a.node+272),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i27,Ea.addr,Ea.offset,peer H27,addr,BitVec.ofNat_add]
  have v34 : s34.regs.get .rax = verified m a := by
    rw [w27,i27Step H27.live,Cpu.setRip_regs,setReg_q_same]
    exact field H27 272 (by decide)
  obtain ⟨s37,w34⟩ : ∃ t, t = step i34 s34 := ⟨_,rfl⟩
  have H37 : At e s37 37 e.cpu.mem := by
    rw [w34,i34Step H34.live]
    refine H34.same (len := 3) H34.live rfl rfl (fun _ _ _ _ => rfl) rfl rfl
  have flag37 : Cc.e.eval s37.flags = decide (verified m a = 0) := by
    rw [w34,i34Step H34.live,v34]
    simp [Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,trunc_q]
    <;> exact Bool.eq_iff_iff.mpr (by simp)
  obtain ⟨s39,w37⟩ : ∃ t, t = step i37 s37 := ⟨_,rfl⟩
  obtain ⟨H39,regs39⟩ := branch ha H37 .e 30 w37 69 (by decide) (by decide)
    (verified m a = 0) flag37
  by_cases b37 : verified m a = 0
  · rw [ite_eq_left b37] at H39 ⊢
    refine prepend ha H0 (loaded ha H0) rfl (by decide) w0 rfl rfl rfl obs0 ?_
    refine prepend ha H4 (loaded ha H4) rfl (by decide) w4 rfl rfl rfl (items := []) rfl ?_
    refine prepend ha H7 (loaded ha H7) rfl (by decide) w7 rfl rfl rfl (items := []) rfl ?_
    refine prepend ha H9 (loaded ha H9) rfl (by decide) w9 rfl rfl rfl obs9 ?_
    refine prepend ha H13 (loaded ha H13) rfl (by decide) w13 rfl rfl rfl obs13 ?_
    refine prepend ha H16 (loaded ha H16) rfl (by decide) w16 rfl rfl rfl (items := []) rfl ?_
    refine prepend ha H19 (loaded ha H19) rfl (by decide) w19 rfl rfl rfl (items := []) rfl ?_
    refine prepend ha H21 (loaded ha H21) rfl (by decide) w21 rfl rfl rfl (items := []) rfl ?_
    refine prepend ha H25 (loaded ha H25) rfl (by decide) w25 rfl rfl rfl (items := []) rfl ?_
    refine prepend ha H27 (loaded ha H27) rfl (by decide) w27 rfl rfl rfl obs27 ?_
    refine prepend ha H34 (loaded ha H34) rfl (by decide) w34 rfl rfl rfl (items := []) rfl ?_
    refine prepend ha H37 (loaded ha H37) rfl (by decide) w37 rfl rfl rfl (items := []) rfl ?_
    exact outcome69 he ha _ H39
  rw [ite_eq_right b37] at H39 ⊢
  obtain ⟨s46,w39⟩ : ∃ t, t = step i39 s39 := ⟨_,rfl⟩
  have H46 : At e s46 46 e.cpu.mem := by
    rw [w39,i39Step H39.live]
    refine H39.same (len := 7) H39.live rfl rfl ?_ rfl rfl
    intro g hg hc hr
    exact setReg_q_ne _ _ _ _ hg
  have obs39 : accessOf i39 s39 = [⟨false,addr (a.node+208),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i39,Ea.addr,Ea.offset,peer H39,addr,BitVec.ofNat_add]
  have v46 : s46.regs.get .rax = status m a := by
    rw [w39,i39Step H39.live,Cpu.setRip_regs,setReg_q_same]
    exact field H39 208 (by decide)
  obtain ⟨s50,w46⟩ : ∃ t, t = step i46 s46 := ⟨_,rfl⟩
  have H50 : At e s50 50 e.cpu.mem := by
    rw [w46,i46Step H46.live]
    refine H46.same (len := 4) H46.live rfl rfl (fun _ _ _ _ => rfl) rfl rfl
  have flag50 : Cc.e.eval s50.flags = decide (status m a = 2) := by
    rw [w46,i46Step H46.live,v46]
    exact cc_eq ..
  obtain ⟨s52,w50⟩ : ∃ t, t = step i50 s50 := ⟨_,rfl⟩
  obtain ⟨H52,regs52⟩ := branch ha H50 .e 17 w50 69 (by decide) (by decide)
    (status m a = 2) flag50
  by_cases b50 : status m a = 2
  · rw [ite_eq_left b50] at H52 ⊢
    refine prepend ha H0 (loaded ha H0) rfl (by decide) w0 rfl rfl rfl obs0 ?_
    refine prepend ha H4 (loaded ha H4) rfl (by decide) w4 rfl rfl rfl (items := []) rfl ?_
    refine prepend ha H7 (loaded ha H7) rfl (by decide) w7 rfl rfl rfl (items := []) rfl ?_
    refine prepend ha H9 (loaded ha H9) rfl (by decide) w9 rfl rfl rfl obs9 ?_
    refine prepend ha H13 (loaded ha H13) rfl (by decide) w13 rfl rfl rfl obs13 ?_
    refine prepend ha H16 (loaded ha H16) rfl (by decide) w16 rfl rfl rfl (items := []) rfl ?_
    refine prepend ha H19 (loaded ha H19) rfl (by decide) w19 rfl rfl rfl (items := []) rfl ?_
    refine prepend ha H21 (loaded ha H21) rfl (by decide) w21 rfl rfl rfl (items := []) rfl ?_
    refine prepend ha H25 (loaded ha H25) rfl (by decide) w25 rfl rfl rfl (items := []) rfl ?_
    refine prepend ha H27 (loaded ha H27) rfl (by decide) w27 rfl rfl rfl obs27 ?_
    refine prepend ha H34 (loaded ha H34) rfl (by decide) w34 rfl rfl rfl (items := []) rfl ?_
    refine prepend ha H37 (loaded ha H37) rfl (by decide) w37 rfl rfl rfl (items := []) rfl ?_
    refine prepend ha H39 (loaded ha H39) rfl (by decide) w39 rfl rfl rfl obs39 ?_
    refine prepend ha H46 (loaded ha H46) rfl (by decide) w46 rfl rfl rfl (items := []) rfl ?_
    refine prepend ha H50 (loaded ha H50) rfl (by decide) w50 rfl rfl rfl (items := []) rfl ?_
    exact outcome69 he ha _ H52
  rw [ite_eq_right b50] at H52 ⊢
  obtain ⟨s56,w52⟩ : ∃ t, t = step i52 s52 := ⟨_,rfl⟩
  have H56 : At e s56 56 e.cpu.mem := by
    rw [w52,i52Step H52.live]
    refine H52.same (len := 4) H52.live rfl rfl (fun _ _ _ _ => rfl) rfl rfl
  have flag56 : Cc.e.eval s56.flags = decide (status m a = 1) := by
    have keep : s52.regs.get .rax = status m a := by rw [regs52,w46,i46Step H46.live];exact v46
    rw [w52,i52Step H52.live,keep]
    exact cc_eq ..
  obtain ⟨s58,w56⟩ : ∃ t, t = step i56 s56 := ⟨_,rfl⟩
  obtain ⟨H58,regs58⟩ := branch ha H56 .e 22 w56 80 (by decide) (by decide)
    (status m a = 1) flag56
  by_cases b56 : status m a = 1
  · rw [ite_eq_left b56] at H58 ⊢
    refine prepend ha H0 (loaded ha H0) rfl (by decide) w0 rfl rfl rfl obs0 ?_
    refine prepend ha H4 (loaded ha H4) rfl (by decide) w4 rfl rfl rfl (items := []) rfl ?_
    refine prepend ha H7 (loaded ha H7) rfl (by decide) w7 rfl rfl rfl (items := []) rfl ?_
    refine prepend ha H9 (loaded ha H9) rfl (by decide) w9 rfl rfl rfl obs9 ?_
    refine prepend ha H13 (loaded ha H13) rfl (by decide) w13 rfl rfl rfl obs13 ?_
    refine prepend ha H16 (loaded ha H16) rfl (by decide) w16 rfl rfl rfl (items := []) rfl ?_
    refine prepend ha H19 (loaded ha H19) rfl (by decide) w19 rfl rfl rfl (items := []) rfl ?_
    refine prepend ha H21 (loaded ha H21) rfl (by decide) w21 rfl rfl rfl (items := []) rfl ?_
    refine prepend ha H25 (loaded ha H25) rfl (by decide) w25 rfl rfl rfl (items := []) rfl ?_
    refine prepend ha H27 (loaded ha H27) rfl (by decide) w27 rfl rfl rfl obs27 ?_
    refine prepend ha H34 (loaded ha H34) rfl (by decide) w34 rfl rfl rfl (items := []) rfl ?_
    refine prepend ha H37 (loaded ha H37) rfl (by decide) w37 rfl rfl rfl (items := []) rfl ?_
    refine prepend ha H39 (loaded ha H39) rfl (by decide) w39 rfl rfl rfl obs39 ?_
    refine prepend ha H46 (loaded ha H46) rfl (by decide) w46 rfl rfl rfl (items := []) rfl ?_
    refine prepend ha H50 (loaded ha H50) rfl (by decide) w50 rfl rfl rfl (items := []) rfl ?_
    refine prepend ha H52 (loaded ha H52) rfl (by decide) w52 rfl rfl rfl (items := []) rfl ?_
    refine prepend ha H56 (loaded ha H56) rfl (by decide) w56 rfl rfl rfl (items := []) rfl ?_
    exact outcome80 he ha _ H58
  rw [ite_eq_right b56] at H58 ⊢
  refine prepend ha H0 (loaded ha H0) rfl (by decide) w0 rfl rfl rfl obs0 ?_
  refine prepend ha H4 (loaded ha H4) rfl (by decide) w4 rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H7 (loaded ha H7) rfl (by decide) w7 rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H9 (loaded ha H9) rfl (by decide) w9 rfl rfl rfl obs9 ?_
  refine prepend ha H13 (loaded ha H13) rfl (by decide) w13 rfl rfl rfl obs13 ?_
  refine prepend ha H16 (loaded ha H16) rfl (by decide) w16 rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H19 (loaded ha H19) rfl (by decide) w19 rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H21 (loaded ha H21) rfl (by decide) w21 rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H25 (loaded ha H25) rfl (by decide) w25 rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H27 (loaded ha H27) rfl (by decide) w27 rfl rfl rfl obs27 ?_
  refine prepend ha H34 (loaded ha H34) rfl (by decide) w34 rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H37 (loaded ha H37) rfl (by decide) w37 rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H39 (loaded ha H39) rfl (by decide) w39 rfl rfl rfl obs39 ?_
  refine prepend ha H46 (loaded ha H46) rfl (by decide) w46 rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H50 (loaded ha H50) rfl (by decide) w50 rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H52 (loaded ha H52) rfl (by decide) w52 rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H56 (loaded ha H56) rfl (by decide) w56 rfl rfl rfl (items := []) rfl ?_
  exact outcome58 he ha _ H58

private theorem writeAccess {a : Args} {m : Memory} (he : Entry m a) {q : Val}
    (hq : q ∈ (DataAccess.mk true (addr a.out) 8).addresses) : contract.writable m a q := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
  exact within_of_add he.outFits (List.mem_range.mp hj)


private theorem dataAllowed {e : Env} {m : Memory} {a : Args} {obs : List (Cpu × Instr)}
    (him : Image a.preset e) (he : Entry m a) (hacc : accessList obs = accesses e m a)
    (write : Bool) (q : Val) (hq : q ∈ dataBytes e write obs) :
    if write then contract.writable m a q else contract.readable m a q := by
  unfold dataBytes at hq
  rw [hacc] at hq
  have outside := (List.mem_filter.mp hq).2
  obtain ⟨x, hx, hp⟩ := List.mem_flatMap.mp (List.mem_filter.mp hq).1
  have hwrite := beq_iff_eq.mp (List.mem_filter.mp hx).2
  have hraw := (List.mem_filter.mp hx).1
  clear hx hq
  have shape : x = ⟨false,addr (a.slot+8),8⟩ ∨
      x = ⟨false,addr (a.node+64),8⟩ ∨
      x = ⟨false,addr (a.slot+0),8⟩ ∨
      x = ⟨false,addr (a.node+272),8⟩ ∨
      x = ⟨false,addr (a.node+208),8⟩ ∨ x ∈ exitData e a := by
    unfold accesses at hraw
    generalize path m a = route at hraw
    cases route <;> simp [memoryLog] at hraw <;> grind only
  have field (d : Nat) (ok : d+8 ≤ 280) (h : q ∈ (DataAccess.mk false (addr (a.node+d)) 8).addresses) :
      contract.readable m a q := by
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    have h8 : j < 8 := List.mem_range.mp hj
    have := he.nodeFit
    apply Or.inl
    unfold Fits at this
    unfold Within
    rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  have voteRead (d : Nat) (ok : d+8 ≤ 16) (h : q ∈ (DataAccess.mk false (addr (a.slot+d)) 8).addresses) :
      contract.readable m a q := by
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    have h8 : j < 8 := List.mem_range.mp hj
    have := he.slotFit
    apply Or.inr
    unfold Fits at this
    unfold Within
    rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  simp only [exitData,List.mem_cons,List.not_mem_nil,or_false] at shape
  rcases shape with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [← hwrite];exact voteRead 8 (by decide) hp
  · rw [← hwrite];exact field 64 (by decide) hp
  · rw [← hwrite];exact voteRead 0 (by decide) hp
  · rw [← hwrite];exact field 272 (by decide) hp
  · rw [← hwrite];exact field 208 (by decide) hp
  · rw [← hwrite];exact writeAccess he hp
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    have hstack := codeRetAddr e him j (List.mem_range.mp hj)
    simp [hstack] at outside

private theorem stackExact {e : Env} {obs : List (Cpu × Instr)}
    (hsp : ∀ x ∈ obs, x.1.regs.get .rsp = e.cpu.regs.get .rsp) (hn : obs ≠ []) :
    stackUse e obs = 8 := by
  apply stackUse_eq_of_const e obs 8
  · intro x hx
    rw [hsp x hx, BitVec.add_comm, BitVec.add_sub_cancel]
    rfl
  · exact hn


private theorem lengthBound (e : Env) (m : Memory) (a : Args) : (trace e m a).length ≤ stepBound m a := by
  unfold trace
  cases path m a <;> simp [events,stepBound]

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a he ha

  have hrun := execution e m a he ha
  have len := lengthBound e m a
  have live : (trace e m a).map Prod.snd ≠ [] := by
    unfold trace;cases path m a <;> simp [events]
  generalize trace e m a = tr at hrun len live
  obtain ⟨f,hr,hcl,hs,habi,mem,hacc,hc,hsp⟩ := hrun
  refine ⟨⟨f,project e f tr,⟨tr,hr,hcl,rfl⟩⟩,?_⟩
  intro f' run ⟨tr',hr',hcl',hrun'⟩
  obtain ⟨rfl,rfl⟩ := closes_unique hr hcl hr' hcl'
  rw [hrun']

  have holds : HoldsU64 f.mem.read a.out (ref m a) := by
    have h : ref m a < 2^64 := by rw [ref_eq];exact code_lt _
    refine ⟨h,?_⟩
    rw [mem]
    exact (readLE_write8 e.cpu.mem a.out (addr (ref m a)) he.outFits).trans
      (show (addr (ref m a)).toNat = ref m a from Nat.mod_eq_of_lt h)
  refine ⟨{ result := ⟨hs,holds⟩
            writes := fun q hq => Or.inl (dataAllowed ha.1 he hacc true q hq)
            reads := fun q hq => Or.inl (dataAllowed ha.1 he hacc false q hq)
            unchanged := fun q hq _ _ => by change f.mem.read q = _; rw [mem,unchanged (e := e) (v := ref m a) he q hq,ha.2.memory]
            rollback := fun _ _ h => h.elim
            noFailedEffects := fun _ => rfl
            calls := by change ∀ _, _ ∈ calls e _ → _; rw [hc]; simp
            effects := rfl
            stack := ?_
            steps := ?_ }, habi⟩
  · change stackUse e _ ≤ 8
    rw [stackExact hsp] <;> try exact Nat.le_refl _
    cases ht : tr.map Prod.snd with
    | nil => contradiction
    | cons => simp [observe]
  · exact len

private theorem sameData {e₁ e₂ : Env} {l₁ l₂ : List (Cpu × Instr)}
    (hpub : SamePublic e₁ e₂) (hacc : accessList l₁ = accessList l₂) (w : Bool) :
    dataBytes e₁ w l₁ = dataBytes e₂ w l₂ := by
  obtain ⟨base, text, _, bound, _, sp, _⟩ := hpub
  unfold dataBytes
  rw [hacc]
  simp only [stack, stackLow, Lantern.Proofs.X86_64.Contract.code, base, text, bound, sp]
  rfl


private theorem sameRoutes {e₁ e₂ : Env} {m₁ m₂ : Memory} {a : Args}
    (he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    trace e₁ m₁ a = trace e₂ m₂ a ∧ accesses e₁ m₁ a = accesses e₂ m₂ a := by
  unfold trace accesses
  rw [samePath he hm]
  cases path m₂ a <;> simp only [events,memoryLog,exitData,hp.1,hp.2.2.2.2.2.1,and_self]

theorem publicTrace : contract.PublicTrace (machine) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ hpub hm hx₁ hx₂

  have u := execution e₁ m₁ a he₁ ha₁
  have v := execution e₂ m₂ a he₂ ha₂
  obtain ⟨ht,hd⟩ := sameRoutes he₁ hpub hm
  generalize trace e₁ m₁ a = t₁ at u ht
  generalize trace e₂ m₂ a = t₂ at v ht
  generalize accesses e₁ m₁ a = x₁ at u hd
  generalize accesses e₂ m₂ a = x₂ at v hd
  obtain ⟨_,hw₁,hcl₁,_,_,_,hacc₁,hc₁,_⟩ := u
  obtain ⟨_,hw₂,hcl₂,_,_,_,hacc₂,hc₂,_⟩ := v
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

abbrev ControlTrace : Prop := Lantern.Reference.VerifyAttestationPayloadStatus.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hpub hm hx₁ hx₂
  obtain ⟨q₁, hw₁, hcl₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨q₂, hw₂, hcl₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨l₁, hr₁, hclose₁, rfl⟩ := hx₁
  obtain ⟨l₂, hr₂, hclose₂, rfl⟩ := hx₂
  obtain ⟨rfl, rfl⟩ := closes_unique hw₁ hcl₁ hr₁ hclose₁
  obtain ⟨rfl, rfl⟩ := closes_unique hw₂ hcl₂ hr₂ hclose₂
  exact congrArg (List.map Prod.fst) (sameRoutes he₁ hpub hm).1

set_option maxHeartbeats 7000000 in
theorem nonVacuity : ∃ e m a, contract.entry m a ∧ (machine).admissible e m a := by
  let base : Val := 0x1000
  let args : Args := ⟨.mainnet, 0x20038, 0x22000, 0x30000⟩
  let mem : Mem := mkCodeMem base (imageBytes args.preset)
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := (((Regs.set default .rdi (addr args.node)).set .rsi (addr args.slot)).set .rdx (addr args.out)).set .rsp 0x10008 }
  let e : Env := ⟨base, (imageBytes args.preset).size, fetchAt (imageBytes args.preset) (instrAt args.preset) base, bytesLoaded (imageBytes args.preset) base,
    True, fun _ => "", c, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 8, 0⟩
  have ent : Entry mem.read args := by
    constructor
    all_goals first | (unfold Fits; decide) | (unfold Apart; decide) | decide | (decide +kernel)
  have hload : bytesLoaded (imageBytes args.preset) base mem := by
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
      · change ¬((p - 0x1000#64).toNat < (imageBytes args.preset).size)
        rw [bodySize]; bv_omega
      · change ¬(Within 0x20038 280 p ∨ Within 0x22000 16 p); unfold Within; omega
      · change ¬Within 0x30000 8 p; unfold Within; omega
    · intro p hp
      change Within 0x30000 8 p at hp
      unfold Within at hp
      change ¬((p - 0x1000#64).toNat < (imageBytes args.preset).size)
      rw [bodySize]; bv_omega


end Lantern.X86_64.VerifyAttestationPayloadStatus
