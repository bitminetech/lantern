import LanternReference.GetMaxPayloadGasLimit
import LanternReference.BlockBodyOperationLimits
import LanternModels.X86_64.lantern_verify_block_body_operation_limitsImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.lantern_verify_block_body_operation_limits

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.BlockBodyOperationLimits Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 1700000
set_option maxRecDepth 8192


def imageBytes : Preset → ByteArray
  | .mainnet => lantern_verify_block_body_operation_limits.bytes0
  | .minimal => lantern_verify_block_body_operation_limits.bytes1

abbrev stepBound (_ : Memory) (_ : Args) : Nat := 23

abbrev limit (k : Val) : Instr := ⟨.mov .q (.reg .rcx) (.imm k), 7⟩
abbrev compareField (d : Val) (len : Nat) : Instr :=
  ⟨.bin .cmp .q (.mem { base := some .rdi, disp := d }) (.reg .rcx), len⟩
abbrev above (delta : Val) : Instr := ⟨.jcc .a delta, 2⟩
abbrev rejectCode : Instr := ⟨.mov .d (.reg .rax) (.imm 45), 5⟩
private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

def program : Preset → List (Nat × Instr × List UInt8)
  | .mainnet => [
      (0, limit 16, [0x48, 0xc7, 0xc1, 0x10, 0x00, 0x00, 0x00]),
      (7, compareField 216 7, [0x48, 0x39, 0x8f, 0xd8, 0x00, 0x00, 0x00]),
      (14, above 99, [0x77, 0x63]),
      (16, limit 1, [0x48, 0xc7, 0xc1, 0x01, 0x00, 0x00, 0x00]),
      (23, compareField 232 7, [0x48, 0x39, 0x8f, 0xe8, 0x00, 0x00, 0x00]),
      (30, above 83, [0x77, 0x53]),
      (32, limit 8, [0x48, 0xc7, 0xc1, 0x08, 0x00, 0x00, 0x00]),
      (39, compareField 248 7, [0x48, 0x39, 0x8f, 0xf8, 0x00, 0x00, 0x00]),
      (46, above 67, [0x77, 0x43]),
      (48, limit 0, [0x48, 0xc7, 0xc1, 0x00, 0x00, 0x00, 0x00]),
      (55, compareField 264 7, [0x48, 0x39, 0x8f, 0x08, 0x01, 0x00, 0x00]),
      (62, above 51, [0x77, 0x33]),
      (64, limit 16, [0x48, 0xc7, 0xc1, 0x10, 0x00, 0x00, 0x00]),
      (71, compareField 280 7, [0x48, 0x39, 0x8f, 0x18, 0x01, 0x00, 0x00]),
      (78, above 35, [0x77, 0x23]),
      (80, limit 16, [0x48, 0xc7, 0xc1, 0x10, 0x00, 0x00, 0x00]),
      (87, compareField 456 7, [0x48, 0x39, 0x8f, 0xc8, 0x01, 0x00, 0x00]),
      (94, above 19, [0x77, 0x13]),
      (96, limit 4, [0x48, 0xc7, 0xc1, 0x04, 0x00, 0x00, 0x00]),
      (103, compareField 488 7, [0x48, 0x39, 0x8f, 0xe8, 0x01, 0x00, 0x00]),
      (110, above 3, [0x77, 0x03]),
      (112, zeroStatus, [0x31, 0xc0]),
      (114, returnInstr, [0xc3]),
      (115, rejectCode, [0xb8, 0x2d, 0x00, 0x00, 0x00]),
      (120, returnInstr, [0xc3])]
  | .minimal => [
      (0, limit 16, [0x48, 0xc7, 0xc1, 0x10, 0x00, 0x00, 0x00]),
      (7, compareField 216 7, [0x48, 0x39, 0x8f, 0xd8, 0x00, 0x00, 0x00]),
      (14, above 99, [0x77, 0x63]),
      (16, limit 1, [0x48, 0xc7, 0xc1, 0x01, 0x00, 0x00, 0x00]),
      (23, compareField 232 7, [0x48, 0x39, 0x8f, 0xe8, 0x00, 0x00, 0x00]),
      (30, above 83, [0x77, 0x53]),
      (32, limit 8, [0x48, 0xc7, 0xc1, 0x08, 0x00, 0x00, 0x00]),
      (39, compareField 248 7, [0x48, 0x39, 0x8f, 0xf8, 0x00, 0x00, 0x00]),
      (46, above 67, [0x77, 0x43]),
      (48, limit 0, [0x48, 0xc7, 0xc1, 0x00, 0x00, 0x00, 0x00]),
      (55, compareField 264 7, [0x48, 0x39, 0x8f, 0x08, 0x01, 0x00, 0x00]),
      (62, above 51, [0x77, 0x33]),
      (64, limit 16, [0x48, 0xc7, 0xc1, 0x10, 0x00, 0x00, 0x00]),
      (71, compareField 280 7, [0x48, 0x39, 0x8f, 0x18, 0x01, 0x00, 0x00]),
      (78, above 35, [0x77, 0x23]),
      (80, limit 16, [0x48, 0xc7, 0xc1, 0x10, 0x00, 0x00, 0x00]),
      (87, compareField 400 7, [0x48, 0x39, 0x8f, 0x90, 0x01, 0x00, 0x00]),
      (94, above 19, [0x77, 0x13]),
      (96, limit 4, [0x48, 0xc7, 0xc1, 0x04, 0x00, 0x00, 0x00]),
      (103, compareField 432 7, [0x48, 0x39, 0x8f, 0xb0, 0x01, 0x00, 0x00]),
      (110, above 3, [0x77, 0x03]),
      (112, zeroStatus, [0x31, 0xc0]),
      (114, returnInstr, [0xc3]),
      (115, rejectCode, [0xb8, 0x2d, 0x00, 0x00, 0x00]),
      (120, returnInstr, [0xc3])]

theorem encodingMatches (p : Preset) :
    (program p).flatMap (·.2.2) = (imageBytes p).data.toList := by cases p <;> decide

def instrAt (p : Preset) (offset : Nat) : Option Instr :=
  ((program p).find? (·.1 == offset)).map (·.2.1)

theorem bodySize (p : Preset) : (imageBytes p).size = 121 := by cases p <;> decide

def floatingState (s : Cpu) := (s.xmm, s.mxcsr, s.mmx)

structure Image (e : Env) (p : Preset) : Prop where
  offset : e.entryOffset = 0
  size : e.textSize = (imageBytes p).size
  bound : e.bound = 8
  valid : e.valid = True
  fetch : e.fetch = fetchAt (imageBytes p) (instrAt p) e.base
  loaded : e.loaded = bytesLoaded (imageBytes p) e.base

def admitted (e : Env) (m : Memory) (a : Args) : Prop :=
  Image e a.preset ∧ Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m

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
  regs : ∀ g, g ≠ .rax → g ≠ .rcx → g ≠ .rdx → g ≠ .r8 → s.regs.get g = e.cpu.regs.get g
  direction : s.flags.df = false
  fp : floatingState s = floatingState e.cpu

private theorem At.same {e : Env} {s t : Cpu} {off len : Nat} {mem : Mem}
    (h : At e s off mem) (live : t.ms = none) (pc : t.rip = s.rip + addr len)
    (memory : t.mem = s.mem) (regs : ∀ g, g ≠ .rax → g ≠ .rcx → g ≠ .rdx → g ≠ .r8 → t.regs.get g = s.regs.get g)
    (direction : t.flags.df = s.flags.df) (fp : floatingState t = floatingState s) :
    At e t (off + len) mem := by
  exact ⟨live, by rw [pc, h.pc, BitVec.add_assoc, ← BitVec.ofNat_add],
    memory.trans h.memory, fun g hg hc hd hi => (regs g hg hc hd hi).trans (h.regs g hg hc hd hi),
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

private theorem encodedFetch {e : Env} {p : Preset} {s : Cpu} {off : Nat} {i : Instr}
    (h : Image e p) (hl : bytesLoaded (imageBytes p) e.base s.mem)
    (pc : s.rip = e.base + addr off) (hi : (instrAt p) off = some i)
    (fits : off + i.len ≤ (imageBytes p).size) : e.fetch s = some i := by
  rw [h.fetch]
  exact fetchAt_of_loaded (imageBytes p) (instrAt p) e.base s off i hl pc hi fits (by have := bodySize p; omega)

private theorem condAbove (x y : Val) (f : Flags) :
    Cc.a.eval (Flags.sub .q x y f) = decide (y.toNat < x.toNat) := by
  unfold Cc.eval Flags.sub Flags.subCF Flags.fromResult Flags.subResult Value.isZero
  simp only [uval_q, trunc_q]
  by_cases he : x = y
  · subst y; simp
  · have hn : x - y ≠ 0 := by
      intro hz
      have hz' := congrArg (· + y) hz
      apply he
      rw [BitVec.sub_add_cancel] at hz'
      simpa only [show (0 : Val) = 0#64 by rfl, BitVec.zero_add] using hz'
    have hne : x.toNat ≠ y.toNat := fun h => he (BitVec.eq_of_toNat_eq h)
    by_cases hlt : x.toNat < y.toNat
    · have hnlt : ¬ y.toNat < x.toNat := by omega
      simp [hlt, hnlt]
    · have hgt : y.toNat < x.toNat := by omega
      simp [hlt, hgt]
      exact hn


private theorem doLimit (s : Cpu) (live : Live s) (k : Val) :
    step (limit k) s = (s.setReg .q .rcx k).setRip (s.rip + 7) := by
  unfold limit; rw [step_mov_reg_imm .q .rcx _ live, trunc_q]; rfl

private theorem doReject (s : Cpu) (live : Live s) :
    step rejectCode s = (s.setReg .q .rax 45).setRip (s.rip + 5) := by
  unfold rejectCode; rw [step_mov_reg_imm .d .rax _ live]; rfl

private theorem doCompare (s : Cpu) (live : Live s) (d : Val) :
    step (compareField d 7) s =
      (s.setFlags (Flags.sub .q (s.mem.readSize .q (s.regs.get .rdi + d))
        (s.regs.get .rcx) s.flags)).setRip (s.rip + 7) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, live]
  simp [X86.step, compareField, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
    Ea.addr, Ea.offset, Cpu.readOperand, Cpu.readMem, getReg_q]

abbrev Log := List (Val × Instr)
private def stopLog (e : Env) (i : Nat) (op : Instr) : Log :=
  [(e.base + addr i, op), (e.base + addr (i + op.len), returnInstr)]

private def path (e : Env) (m : Memory) (v : Nat) : Nat → List (Nat × Nat) → Log
  | i, [] => stopLog e i zeroStatus
  | i, (d,k)::xs =>
    (e.base + addr i,limit (addr k)) ::
    (e.base + addr (i+7),compareField (addr d) 7) ::
    (e.base + addr (i+14),above (addr (115-(i+16)))) ::
    (if k < u64At m (v+d) then stopLog e 115 rejectCode else path e m v (i+16) xs)

private def reads (e : Env) (m : Memory) (v : Nat) : List (Nat × Nat) → List DataAccess
  | [] => [⟨false,e.cpu.regs.get .rsp,8⟩]
  | (d,k)::xs => ⟨false,addr (v+d),8⟩ ::
      (if k < u64At m (v+d) then [⟨false,e.cpu.regs.get .rsp,8⟩] else reads e m v xs)

private def Runs (e : Env) (s : Cpu) (status : Nat) (tr : Log) (acc : List DataAccess) : Prop :=
  ∃ f, Run e.fetch s tr f ∧ closes 0 tr = true ∧ (f.regs.get .rax).toNat = status ∧
    machine.returned e f ∧ f.mem = e.cpu.mem ∧ accessList (observe s (tr.map Prod.snd)) = acc ∧
    calls e (observe s (tr.map Prod.snd)) = [] ∧
    (∀ x ∈ observe s (tr.map Prod.snd), x.1.regs.get .rsp = e.cpu.regs.get .rsp)

private theorem loaded {e : Env} {s : Cpu} {m : Memory} {a : Args} {i : Nat}
    (ha : admitted e m a) (h : At e s i e.cpu.mem) :
    bytesLoaded (imageBytes a.preset) e.base s.mem := by
  rw [h.memory, ← ha.1.loaded]
  exact ha.2.loaded

private theorem At.sp {e : Env} {s : Cpu} {i : Nat} (h : At e s i e.cpu.mem) :
    s.regs.get .rsp = e.cpu.regs.get .rsp := h.regs _ (by decide) (by decide) (by decide) (by decide)

private theorem finish {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    (i : Nat) (ins : Instr) (status : Nat) (kind : ins = zeroStatus ∨ ins = rejectCode)
    (eq : instrAt a.preset i = some ins) (last : instrAt a.preset (i+ins.len) = some returnInstr)
    (fits : i + ins.len + 1 ≤ 121)
    (runOp : ∀ s, At e s i e.cpu.mem →
      At e (step ins s) (i+ins.len) e.cpu.mem ∧ ((step ins s).regs.get .rax).toNat = status)
    (s : Cpu) (h : At e s i e.cpu.mem) :
    Runs e s status (stopLog e i ins) [⟨false,e.cpu.regs.get .rsp,8⟩] := by
  obtain ⟨u, hu⟩ : ∃ u, u = step ins s := ⟨_,rfl⟩
  obtain ⟨p,v⟩ := runOp s h
  rw [← hu] at p v
  have mem : u.mem.readSize .q (u.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [p.memory,p.sp]
  have can : canonical (u.mem.readSize .q (u.regs.get .rsp)) = true := mem.symm ▸ ha.2.returnCanonical
  let f := step returnInstr u
  obtain ⟨_,mf,pcf,dff,spf,gf⟩ := Lantern.Proofs.X86_64.lantern_app_fork.step_i36 u p.live can
  have statusEq : (f.regs.get .rax).toNat = status := by
    exact (congrArg BitVec.toNat (gf .rax (by decide))).trans v
  have preserved : Returned e f := by
    refine ⟨pcf.trans mem, ?_, ?_, dff.trans p.direction⟩
    · exact spf.trans (congrArg (· + 8) p.sp)
    · intro g hg
      simp [sysvCalleeSaved] at hg
      have hr : g ≠ .rsp ∧ g ≠ .rax ∧ g ≠ .rcx ∧ g ≠ .rdx ∧ g ≠ .r8 := by
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact (gf g hr.1).trans (p.regs g hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2)
  have walk : Run e.fetch s (stopLog e i ins) f := by
    rw [stopLog, ← h.pc, ← p.pc]
    refine .step h.live (encodedFetch ha.1 (loaded ha h) h.pc eq (by rw [bodySize]; omega)) ?_
    rw [← hu]
    exact .step p.live (encodedFetch ha.1 (loaded ha p) p.pc last
      (by rw [bodySize]; exact fits)) (.nil _)
  have obs : observe s ((stopLog e i ins).map Prod.snd) = [(s,ins),(u,returnInstr)] := by
    rw [hu]; rfl
  refine ⟨f,walk,?_,statusEq,⟨preserved,(returnFP p.live can).trans p.fp⟩,mf.trans p.memory,?_,?_,?_⟩
  · rcases kind with rfl|rfl <;> rfl
  · rw [obs,← p.sp]; rcases kind with rfl|rfl <;> rfl
  · rw [obs]; rcases kind with rfl|rfl <;> rfl
  · intro x hx; rw [obs] at hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl
    · exact h.sp
    · exact p.sp

private def Chain (e : Env) (m : Memory) (a : Args) (i : Nat) (xs : List (Nat × Nat)) : Prop :=
  ∀ s, At e s i e.cpu.mem → Runs e s (check m a.view xs) (path e m a.view i xs) (reads e m a.view xs)

private theorem done {e : Env} {m : Memory} {a : Args} (ha : admitted e m a) :
    Chain e m a 112 [] := by
  apply finish ha 112 zeroStatus Status.OK (Or.inl rfl) (by cases a.preset <;> rfl)
    (by cases a.preset <;> rfl) (by decide)
  intro s h
  obtain ⟨l,mem,pc,df,v,g⟩ := Lantern.Proofs.X86_64.lantern_app_fork.step_i34 s h.live
  exact ⟨h.same (len := 2) l pc mem (fun x hx _ _ _ => g x hx) df (zeroFP h.live), by rw [show step zeroStatus s = step Lantern.Proofs.X86_64.lantern_app_fork.i34 s from rfl,v]; rfl⟩

private theorem rejected {e : Env} {m : Memory} {a : Args} (ha : admitted e m a) :
    ∀ s, At e s 115 e.cpu.mem → Runs e s Status.GOSSIP_REJECT (stopLog e 115 rejectCode)
      [⟨false,e.cpu.regs.get .rsp,8⟩] := by
  apply finish ha 115 rejectCode Status.GOSSIP_REJECT (Or.inr rfl) (by cases a.preset <;> rfl)
    (by cases a.preset <;> rfl) (by decide)
  intro s h
  rw [doReject s h.live]
  refine ⟨h.same (len := 5) h.live rfl rfl ?_ rfl rfl, ?_⟩
  · intro g ha hb hc hd
    cases g <;> first | rfl | exact (ha rfl).elim
  · rw [Cpu.setRip_regs,setReg_q_same]; rfl

private theorem runCompare {e : Env} {m : Memory} {a : Args} (he : Entry m a)
    (ha : admitted e m a) (i d k : Nat)
    (fit : d + 8 ≤ extent a.preset) (small : k < 2^64) (bound : i+16 ≤ 115)
    (s : Cpu) (h : At e s i e.cpu.mem) (b c q : Cpu)
    (hb : b = step (limit (addr k)) s)
    (hc : c = step (compareField (addr d) 7) b)
    (hq : q = step (above (addr (115-(i+16)))) c) :
    At e b (i+7) e.cpu.mem ∧ At e c (i+14) e.cpu.mem ∧
    b.regs.get .rdi + addr d = addr (a.view + d) ∧
    At e q (if k < u64At m (a.view+d) then 115 else i+16) e.cpu.mem := by
  let delta := addr (115-(i+16))
  change q = step (above delta) c at hq
  have B : At e b (i+7) e.cpu.mem := by
    rw [hb,doLimit _ h.live]
    refine h.same (len := 7) h.live rfl rfl ?_ rfl rfl
    intro g ha hb hc hd
    cases g <;> first | rfl | exact (hb rfl).elim
  have C : At e c (i+14) e.cpu.mem := by
    rw [hc,doCompare _ B.live]
    exact B.same (len := 7) B.live rfl rfl (fun _ _ _ _ _ => rfl) rfl rfl
  have ptr : b.regs.get .rdi + addr d = addr (a.view + d) := by
    have arg : e.cpu.regs.get .rdi = addr a.view := ha.2.argValues 0 (by simp [argsList])
    rw [B.regs _ (by decide) (by decide) (by decide) (by decide), arg, ← BitVec.ofNat_add]
  have read : b.mem.readSize .q (b.regs.get .rdi + addr d) = addr (u64At m (a.view+d)) := by
    rw [ptr,B.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory
      (show Fits (a.view+d) 8 by have := he.viewFit; unfold Fits at this ⊢; omega)
  have flag : Cc.a.eval c.flags = decide (k < u64At m (a.view+d)) := by
    have lim : b.regs.get .rcx = addr k := by
      rw [hb,doLimit _ h.live,Cpu.setRip_regs,setReg_q_same]
    rw [hc,doCompare _ B.live,read,lim]
    change Cc.a.eval (Flags.sub .q _ _ _) = _
    rw [condAbove, show (addr k).toNat = k from Nat.mod_eq_of_lt small,
      show (addr (u64At m (a.view+d))).toNat = _ from Nat.mod_eq_of_lt (SeenSize.u64At_lt _ _)]
  have fall : c.rip + addr 2 = e.base + addr (i+16) := by
    rw [C.pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have jump : c.rip + addr 2 + delta = e.base + addr 115 := by
    rw [fall, BitVec.add_assoc, show addr (i+16) + delta = addr 115 from by
      unfold delta; rw [← BitVec.ofNat_add, Nat.add_sub_of_le bound]]
  have canon : canonical (c.rip + addr 2 + delta) = true := by
    rw [jump]
    exact ((loaded ha C).2 ⟨115,by rw [bodySize]; decide⟩).1
  have stepQ : q = { c with rip := (if k < u64At m (a.view+d)
        then (e.base + (addr 115)) else (e.base + addr (i+16))) } := by
    rw [hq,above,step_jcc .a delta C.live (fun _ => canon)]
    simp only [flag, decide_eq_true_eq]
    rw [show BitVec.ofNat 64 2 = addr 2 from rfl, jump, fall]
  have Q : At e q (if k < u64At m (a.view+d) then 115 else i+16) e.cpu.mem := by
    rw [stepQ]
    refine ⟨C.live,?_,C.memory,C.regs,C.direction,C.fp⟩
    split <;> rfl
  exact ⟨B,C,ptr,Q⟩

private theorem prepend {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {s t : Cpu} {i : Nat} (h : At e s i e.cpu.mem)
    {op : Instr} (found : instrAt a.preset i = some op)
    (fits : i + op.len ≤ 121) (ht : t = step op s)
    (nr : isReturn op = false) (nc : isCall op = false) (nm : callName e s op = none)
    {items : List DataAccess} (acc : accessOf op s = items)
    {n : Nat} {rest : Log} {remaining : List DataAccess}
    (tail : Runs e t n rest remaining) :
    Runs e s n ((e.base+addr i,op)::rest) (items ++ remaining) := by
  obtain ⟨f,walk,closed,status,abi,frame,data,callsTail,sp⟩ := tail
  have obs : observe s (((e.base+addr i,op)::rest).map Prod.snd) =
      (s,op)::observe t (rest.map Prod.snd) := by
    rw [ht]; rfl
  refine ⟨f,?_,?_,status,abi,frame,?_,?_,?_⟩
  · rw [← h.pc]
    refine .step h.live (encodedFetch ha.1 (loaded ha h) h.pc found (by rw [bodySize]; exact fits)) ?_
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

private theorem cmpAccess (s : Cpu) (d : Val) :
    accessOf (compareField d 7) s = [⟨false,s.regs.get .rdi+d,8⟩] := by
  simp [accessOf,dataAccesses,operandAccess,compareField,Ea.addr,Ea.offset]

set_option maxHeartbeats 480000 in
private theorem chooseTail {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    (i d k : Nat) (xs : List (Nat × Nat))
    (next : Chain e m a (i+16) xs) (q : Cpu)
    (Q : At e q (if k < u64At m (a.view+d) then 115 else i+16) e.cpu.mem) :
    Runs e q (check m a.view ((d,k)::xs))
      (if k < u64At m (a.view+d) then stopLog e 115 rejectCode else path e m a.view (i+16) xs)
      (if k < u64At m (a.view+d) then [DataAccess.mk false (e.cpu.regs.get .rsp) 8]
       else reads e m a.view xs) := by
  rw [check]
  by_cases over : k < u64At m (a.view+d)
  · rw [ite_eq_left over] at Q
    rw [ite_eq_left over,ite_eq_left over,ite_eq_left over]
    exact rejected ha q Q
  · rw [ite_eq_right over] at Q
    rw [ite_eq_right over,ite_eq_right over,ite_eq_right over]
    exact next q Q

set_option maxHeartbeats 480000 in
private theorem combine {e : Env} {m : Memory} {a : Args} (he : Entry m a)
    (ha : admitted e m a) (i d k : Nat) (xs : List (Nat × Nat))
    (fit : d + 8 ≤ extent a.preset) (small : k < 2^64) (bound : i+16 ≤ 115)
    (op0 : instrAt a.preset i = some (limit (addr k)))
    (op1 : instrAt a.preset (i+7) = some (compareField (addr d) 7))
    (op2 : instrAt a.preset (i+14) = some (above (addr (115-(i+16)))))
    (next : Chain e m a (i+16) xs)
    (s : Cpu) (h : At e s i e.cpu.mem) (b c q : Cpu)
    (hb : b = step (limit (addr k)) s)
    (hc : c = step (compareField (addr d) 7) b)
    (hq : q = step (above (addr (115-(i+16)))) c) :
    Runs e s (check m a.view ((d,k)::xs)) (path e m a.view i ((d,k)::xs))
      (reads e m a.view ((d,k)::xs)) := by
  obtain ⟨B,C,ptr,Q⟩ := runCompare he ha i d k fit small bound s h b c q hb hc hq
  have tail := chooseTail ha i d k xs next q Q
  have addrEq : accessOf (compareField (addr d) 7) b = [⟨false,addr (a.view+d),8⟩] := by
    rw [cmpAccess,ptr]
  have z := prepend ha C op2 (by change i+14+2 ≤ 121; omega) hq rfl rfl rfl (items := []) rfl tail
  have y := prepend ha B op1 (by change i+7+7 ≤ 121; omega) hc rfl rfl rfl addrEq z
  have x := prepend ha h op0 (by change i+7 ≤ 121; omega) hb rfl rfl rfl (items := []) rfl y
  rw [path,reads]
  simp only [List.nil_append,List.cons_append] at x
  exact x

private theorem compareNext {e : Env} {m : Memory} {a : Args} (he : Entry m a)
    (ha : admitted e m a) (i d k : Nat) (xs : List (Nat × Nat))
    (fit : d + 8 ≤ extent a.preset) (small : k < 2^64) (bound : i+16 ≤ 115)
    (op0 : instrAt a.preset i = some (limit (addr k)))
    (op1 : instrAt a.preset (i+7) = some (compareField (addr d) 7))
    (op2 : instrAt a.preset (i+14) = some (above (addr (115-(i+16)))))
    (next : Chain e m a (i+16) xs) : Chain e m a i ((d,k)::xs) := by
  intro s h
  exact combine he ha i d k xs fit small bound op0 op1 op2 next s h _ _ _ rfl rfl rfl

def trace (e : Env) (m : Memory) (a : Args) := path e m a.view 0 (tests a.preset)
def accesses (e : Env) (m : Memory) (a : Args) := reads e m a.view (tests a.preset)

theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Runs e e.cpu (ref m a) (trace e m a) (accesses e m a) := by
  rw [ref_eq]
  have init : At e e.cpu 0 e.cpu.mem :=
    ⟨ha.2.live, by rw [← ha.1.offset]; exact ha.2.pc, rfl, fun _ _ _ _ _ => rfl, ha.2.direction, rfl⟩
  suffices h : Chain e m a 0 (tests a.preset) from h e.cpu init
  have last := done ha
  obtain ⟨pr,view⟩ := a
  cases pr
  · have c6 := compareNext he ha 96 488 4 _ (by change 488 + 8 ≤ extent .mainnet; decide) (by decide) (by decide) rfl rfl rfl last
    have c5 := compareNext he ha 80 456 16 _ (by change 456 + 8 ≤ extent .mainnet; decide) (by decide) (by decide) rfl rfl rfl c6
    have c4 := compareNext he ha 64 280 16 _ (by change 280 + 8 ≤ extent .mainnet; decide) (by decide) (by decide) rfl rfl rfl c5
    have c3 := compareNext he ha 48 264 0 _ (by change 264 + 8 ≤ extent .mainnet; decide) (by decide) (by decide) rfl rfl rfl c4
    have c2 := compareNext he ha 32 248 8 _ (by change 248 + 8 ≤ extent .mainnet; decide) (by decide) (by decide) rfl rfl rfl c3
    have c1 := compareNext he ha 16 232 1 _ (by change 232 + 8 ≤ extent .mainnet; decide) (by decide) (by decide) rfl rfl rfl c2
    have c0 := compareNext he ha 0 216 16 _ (by change 216 + 8 ≤ extent .mainnet; decide) (by decide) (by decide) rfl rfl rfl c1
    exact c0
  · have c6 := compareNext he ha 96 432 4 _ (by change 432 + 8 ≤ extent .minimal; decide) (by decide) (by decide) rfl rfl rfl last
    have c5 := compareNext he ha 80 400 16 _ (by change 400 + 8 ≤ extent .minimal; decide) (by decide) (by decide) rfl rfl rfl c6
    have c4 := compareNext he ha 64 280 16 _ (by change 280 + 8 ≤ extent .minimal; decide) (by decide) (by decide) rfl rfl rfl c5
    have c3 := compareNext he ha 48 264 0 _ (by change 264 + 8 ≤ extent .minimal; decide) (by decide) (by decide) rfl rfl rfl c4
    have c2 := compareNext he ha 32 248 8 _ (by change 248 + 8 ≤ extent .minimal; decide) (by decide) (by decide) rfl rfl rfl c3
    have c1 := compareNext he ha 16 232 1 _ (by change 232 + 8 ≤ extent .minimal; decide) (by decide) (by decide) rfl rfl rfl c2
    have c0 := compareNext he ha 0 216 16 _ (by change 216 + 8 ≤ extent .minimal; decide) (by decide) (by decide) rfl rfl rfl c1
    exact c0

private theorem codeRetAddr (e : Env) {p : Preset} (h : Image e p) (j : Nat) (hj : j < 8) :
    stack e (e.cpu.regs.get .rsp + addr j) := by
  unfold stack stackLow
  rw [h.bound]
  change ((e.cpu.regs.get .rsp + addr j) - (e.cpu.regs.get .rsp + 8#64 - 8#64)).toNat < 8
  rw [BitVec.add_sub_cancel, BitVec.add_comm (e.cpu.regs.get .rsp), BitVec.add_sub_cancel]
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)] using hj

private theorem viewAccess {a : Args} {m : Memory} (he : Entry m a)
    {off : Nat} (hoff : off + 8 ≤ (extent a.preset)) {q : Val}
    (hq : q ∈ (DataAccess.mk false (addr (a.view + off)) 8).addresses) :
    spec.readable m a q := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
  have hj' : j < 8 := List.mem_range.mp hj
  have hin : off + j < (extent a.preset) := by
    change off + 8 ≤ (extent a.preset) at hoff
    change off + j < (extent a.preset)
    omega
  change Within a.view (extent a.preset) _
  simpa only [← BitVec.ofNat_add, Nat.add_assoc] using within_of_add he.viewFit hin


private def Bounded (a : Args) (xs : List (Nat × Nat)) :=
  ∀ x ∈ xs, x.1 + 8 ≤ extent a.preset

private theorem inBounds (a : Args) : Bounded a (tests a.preset) := by
  unfold Bounded
  cases a.preset <;> decide

private theorem allowed (e : Env) (m : Memory) (a : Args) (xs : List (Nat × Nat))
    (ok : Bounded a xs) (x : DataAccess) (hx : x ∈ reads e m a.view xs) :
    x = ⟨false,e.cpu.regs.get .rsp,8⟩ ∨
    ∃ d, d + 8 ≤ extent a.preset ∧ x = ⟨false,addr (a.view+d),8⟩ := by
  induction xs with
  | nil => exact Or.inl (List.mem_singleton.mp hx)
  | cons z xs ih =>
    obtain ⟨d,k⟩ := z
    rw [reads,List.mem_cons] at hx
    rcases hx with hx | hx
    · exact Or.inr ⟨d,ok (d,k) (by simp),hx⟩
    · split at hx
      · exact Or.inl (List.mem_singleton.mp hx)
      · exact ih (fun u hu => ok u (List.mem_cons_of_mem _ hu)) hx

private theorem dataAllowed {e : Env} {m : Memory} {a : Args} {obs : List (Cpu × Instr)}
    (him : Image e a.preset) (he : Entry m a) (hacc : accessList obs = accesses e m a)
    (write : Bool) (q : Val) (hq : q ∈ dataBytes e write obs) :
    if write then spec.writable m a q else spec.readable m a q := by
  unfold dataBytes at hq
  rw [hacc] at hq
  have outside := (List.mem_filter.mp hq).2
  obtain ⟨x, hx, hp⟩ := List.mem_flatMap.mp (List.mem_filter.mp hq).1
  have hwrite := beq_iff_eq.mp (List.mem_filter.mp hx).2
  have hraw := (List.mem_filter.mp hx).1
  clear hx hq

  rcases allowed e m a _ (inBounds a) x hraw with rfl | ⟨d,fit,rfl⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    have hstack := codeRetAddr e him j (List.mem_range.mp hj)
    simp [hstack] at outside
  · rw [← hwrite]; exact viewAccess he fit hp

private theorem stackExact {e : Env} {obs : List (Cpu × Instr)}
    (hsp : ∀ x ∈ obs, x.1.regs.get .rsp = e.cpu.regs.get .rsp) (hn : obs ≠ []) :
    stackUse e obs = 8 := by
  apply stackUse_eq_of_const e obs 8
  · intro x hx
    rw [hsp x hx, BitVec.add_comm, BitVec.add_sub_cancel]
    rfl
  · exact hn


private theorem pathSize (e : Env) (m : Memory) (v : Nat) (xs : List (Nat × Nat)) (i : Nat) :
    (path e m v i xs).length ≤ 3 * xs.length + 2 := by
  induction xs generalizing i with
  | nil => exact Nat.le_refl _
  | cons z xs ih =>
    obtain ⟨d,k⟩ := z
    rw [path]
    split
    · simp [stopLog]; omega
    · have := ih (i+16)
      simp only [List.length_cons]; omega

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a he ha
  obtain ⟨f,hr,hcl,hs,habi,mem,hacc,hc,hsp⟩ := execution e m a he ha
  refine ⟨⟨f,project e f (trace e m a),⟨trace e m a,hr,hcl,rfl⟩⟩,?_⟩
  intro f' run ⟨tr',hr',hcl',hrun⟩
  obtain ⟨rfl,rfl⟩ := closes_unique hr hcl hr' hcl'
  rw [hrun]
  have kept : f.mem.read = m := by rw [mem]; exact funext ha.2.memory
  refine ⟨{ result := ⟨hs,kept⟩
            writes := fun q hq => Or.inl (dataAllowed ha.1 he hacc true q hq)
            reads := fun q hq => Or.inl (dataAllowed ha.1 he hacc false q hq)
            unchanged := fun q _ _ _ => congrFun kept q
            rollback := fun _ _ h => h.elim
            noFailedEffects := fun _ => rfl
            calls := by change ∀ _, _ ∈ calls e _ → _; rw [hc]; simp
            effects := rfl
            stack := ?_
            steps := ?_ }, habi⟩
  · change stackUse e _ ≤ 8
    rw [stackExact hsp]; exact Nat.le_refl _
    cases htr : trace e m a with
    | nil => rw [htr] at hcl; contradiction
    | cons => simp [observe]
  · have b : 3 * (tests a.preset).length + 2 = stepBound m a := by
      unfold stepBound; cases a.preset <;> decide
    rw [← b]
    exact pathSize _ _ _ _ _

private theorem sameData {e₁ e₂ : Env} {l₁ l₂ : List (Cpu × Instr)}
    (hpub : SamePublic e₁ e₂) (hacc : accessList l₁ = accessList l₂) (w : Bool) :
    dataBytes e₁ w l₁ = dataBytes e₂ w l₂ := by
  obtain ⟨base, text, _, bound, _, sp, _⟩ := hpub
  unfold dataBytes
  rw [hacc]
  simp only [stack, stackLow, code, base, text, bound, sp]
  rfl


private theorem samePath {e₁ e₂ : Env} {m₁ m₂ : Memory} {a : Args}
    (he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (hm : ∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) :
    trace e₁ m₁ a = trace e₂ m₂ a ∧ accesses e₁ m₁ a = accesses e₂ m₂ a := by
  suffices h : ∀ xs, Bounded a xs → ∀ i,
      path e₁ m₁ a.view i xs = path e₂ m₂ a.view i xs ∧
      reads e₁ m₁ a.view xs = reads e₂ m₂ a.view xs from h _ (inBounds a) 0
  intro xs
  induction xs with
  | nil => intro _ i; simp [path,reads,stopLog,hp.1,hp.2.2.2.2.2.1]
  | cons x xs ih =>
    intro ok i
    obtain ⟨d,k⟩ := x
    have fit : d + 8 ≤ extent a.preset := ok (d,k) (by simp)
    have word : u64At m₁ (a.view+d) = u64At m₂ (a.view+d) := by
      apply GetMaxPayloadGasLimit.u64At_congr
      intro j hj
      apply hm _ _ (fun h => h)
      rw [Nat.add_assoc, show addr (a.view+(d+j)) = addr a.view + addr (d+j) from BitVec.ofNat_add ..]
      exact within_of_add he.viewFit (by omega : d+j < extent a.preset)
    have rest := ih (fun z hz => ok z (List.mem_cons_of_mem _ hz)) (i+16)
    simp only [path,reads,stopLog,word,rest.1,rest.2,hp.1,hp.2.2.2.2.2.1,and_self]

theorem publicTrace : spec.PublicTrace (machine) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ hpub hm hx₁ hx₂
  obtain ⟨q₁, hw₁, hcl₁, _, _, _, hacc₁, hc₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨q₂, hw₂, hcl₂, _, _, _, hacc₂, hc₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨l₁, hr₁, hclose₁, hp₁⟩ := hx₁
  obtain ⟨l₂, hr₂, hclose₂, hp₂⟩ := hx₂
  obtain ⟨rfl, rfl⟩ := closes_unique hw₁ hcl₁ hr₁ hclose₁
  obtain ⟨rfl, rfl⟩ := closes_unique hw₂ hcl₂ hr₂ hclose₂

  obtain ⟨ht,hd⟩ := samePath he₁ hpub hm
  have heq := hacc₁.trans (hd.trans hacc₂.symm)
  rw [hp₁, hp₂]
  exact ⟨sameData hpub heq false, sameData hpub heq true, hc₁.trans hc₂.symm, rfl,
    congrArg List.length ht⟩

def controlExecution (e : Env) (f : Cpu) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ l, Run e.fetch e.cpu l f ∧ closes 0 l = true ∧ pcs = l.map Prod.fst

abbrev ControlTrace : Prop := Lantern.Reference.BlockBodyOperationLimits.ControlTrace machine controlExecution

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
theorem nonVacuity : ∃ e m a, spec.entry m a ∧ (machine).admissible e m a := by
  let base : Val := 0x1000
  let args : Args := ⟨.mainnet, 0x20038⟩
  let mem : Mem := mkCodeMem base (imageBytes .mainnet)
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := (Regs.set default .rdi (addr args.view)).set .rsp 0x10008 }
  let e : Env := ⟨base, (imageBytes .mainnet).size, fetchAt (imageBytes .mainnet) (instrAt .mainnet) base, bytesLoaded (imageBytes .mainnet) base,
    True, fun _ => "", c, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 8, 0⟩
  have ent : Entry mem.read args := by
    constructor
    all_goals first | (unfold Fits; decide) | (unfold Apart; decide) | decide | (decide +kernel)
  have hload : bytesLoaded (imageBytes .mainnet) base mem := by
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
      subst i; decide
    · intro i hi
      have h : i = 0 := by change i < 1 at hi; omega
      subst i; rfl
    · intro p hp; have h := hstack p hp
      refine ⟨?_, ?_, ?_⟩
      · change ¬((p - 0x1000#64).toNat < (imageBytes .mainnet).size)
        rw [bodySize]; bv_omega
      · change ¬Within 0x20038 512 p; unfold Within; omega
      · exact fun h => h.elim
    · intro p hp
      exact False.elim hp

end Lantern.X86_64.lantern_verify_block_body_operation_limits
