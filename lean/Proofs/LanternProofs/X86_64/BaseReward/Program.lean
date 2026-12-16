import LanternReference.RewardCall
import LanternModels.X86_64.lantern_get_base_reward_per_incrementImage
import LanternProofs.X86_64.lantern_get_total_active_balance.Control
import LanternProofs.X86_64.lantern_integer_squareroot.Equal

namespace Lantern.Proofs.X86_64.BaseReward

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetBaseRewardPerIncrement
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem


def stepBound (m : Lantern.Reference.Memory) (a : Args) :=
  669 + lantern_get_total_active_balance.stepBound m a

abbrev balanceBytes := Lantern.Models.X86_64.lantern_get_base_reward_per_increment.bytes0
abbrev rootBytes := Lantern.Models.X86_64.lantern_integer_squareroot.bytes0

abbrev i0 : Instr := ⟨.bin .sub .q (.reg .rsp false) (.imm 40#64), 4⟩
abbrev i4 : Instr := ⟨.mov .q (.mem { base := some .rsp }) (.reg .rdx false), 4⟩
abbrev i8 : Instr := ⟨.lea .q .rdx { base := some .rsp, disp := 8#64 }, 5⟩
abbrev i13 (disp : Val) : Instr := ⟨.call (.rel disp), 5⟩
abbrev i18 : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
abbrev i21 : Instr := ⟨.jcc .ne 41#64, 2⟩
abbrev i23 : Instr := ⟨.lea .q .rdi { base := some .rsp, disp := 8#64 }, 5⟩
abbrev i28 : Instr := ⟨.lea .q .rsi { base := some .rsp, disp := 16#64 }, 5⟩
abbrev i33 (d : Val) : Instr := ⟨.call (.rel d), 5⟩
abbrev i38 : Instr := ⟨.mov .q (.reg .rax) (.imm 64000000000#64), 10⟩
abbrev i48 : Instr := ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩
abbrev i50 : Instr := ⟨.muldiv .div .q (.mem { base := some .rsp, disp := 16#64 }), 5⟩
abbrev i55 : Instr := ⟨.mov .q (.reg .rcx) (.mem { base := some .rsp }), 4⟩
abbrev i59 : Instr := ⟨.mov .q (.mem { base := some .rcx }) (.reg .rax false), 3⟩
abbrev i62 : Instr := ⟨.bin .xor .d (.reg .rax false) (.reg .rax false), 2⟩
abbrev i64 : Instr := ⟨.bin .add .q (.reg .rsp false) (.imm 40#64), 4⟩
abbrev i68 : Instr := ⟨.ret, 1⟩

def instrAt (disp root : Val) : Nat → Option Instr
  | 0 => some i0
  | 4 => some i4
  | 8 => some i8
  | 13 => some (i13 disp)
  | 18 => some i18
  | 21 => some i21
  | 23 => some i23
  | 28 => some i28
  | 33 => some (i33 root)
  | 38 => some i38
  | 48 => some i48
  | 50 => some i50
  | 55 => some i55
  | 59 => some i59
  | 62 => some i62
  | 64 => some i64
  | 68 => some i68
  | _ => none

def dispBytes (d : Val) : ByteArray :=
  ByteArray.mk #[UInt8.ofNat d.toNat, UInt8.ofNat (d.toNat >>> 8),
    UInt8.ofNat (d.toNat >>> 16), UInt8.ofNat (d.toNat >>> 24)]

def linkedBytes (disp root : Val) : ByteArray :=
  balanceBytes.extract 0 14 ++ dispBytes disp ++ balanceBytes.extract 18 34 ++
    dispBytes root ++ balanceBytes.extract 38 69

theorem linkedBytes_size (disp root : Val) : (linkedBytes disp root).size = 69 := by
  have sz (d : Val) : (dispBytes d).size = 4 := rfl
  simp only [linkedBytes, ByteArray.size_append, sz]
  decide +kernel

structure Site where
  callee : Val
  epoch : Val
  root : Val
  slot : Val
  preset : Preset

def disp (e : Contract.Env) (l : Site) := l.callee - (e.base + 18#64)
def rootDisp (e : Contract.Env) (l : Site) := l.root - (e.base + 38#64)

def rootEnv (e : Contract.Env) (l : Site) (s : Cpu) : Contract.Env :=
  { e with base := l.root, textSize := 71, entryOffset := 0, cpu := s, bound := 8, valid := True
           fetch := fetchAt rootBytes lantern_integer_squareroot.instrAt l.root
           loaded := bytesLoaded rootBytes l.root }

def child (e : Contract.Env) (l : Site) (s : Cpu) : Contract.Env :=
  let d1 := l.epoch - (l.callee + 33#64)
  let d3 := l.slot - (l.epoch + 9#64)
  { e with
    base := l.callee, textSize := 191, entryOffset := 0, cpu := s, bound := 120,
    valid := True
    fetch := lantern_get_total_active_balance.combinedFetch d1 d3 l.callee l.epoch l.slot l.preset
    loaded := fun mem =>
      bytesLoaded (lantern_get_total_active_balance.linkedBytes d1 l.preset) l.callee mem ∧
      bytesLoaded (lantern_get_total_active_balance.c1LinkedBytes d3) l.epoch mem ∧
      Lantern.X86_64.lantern_compute_epoch_at_slot.ImageLoaded l.slot (lantern_get_total_active_balance.c3Bytes l.preset) mem }

def fetch (e : Contract.Env) (l : Site) (s : Cpu) : Option Instr :=
  match fetchAt (linkedBytes (disp e l) (rootDisp e l)) (instrAt (disp e l) (rootDisp e l)) e.base s with
  | some i => some i
  | none => match (rootEnv e l e.cpu).fetch s with
    | some i => some i
    | none => (child e l e.cpu).fetch s

def images (l : Site) (p : Val) :=
  (p - l.callee).toNat < 191 ∨ (p - l.epoch).toNat < 9 ∨
    (p - l.slot).toNat < (lantern_get_total_active_balance.c3Bytes l.preset).size

structure Layout (e : Contract.Env) (a : Args) (l : Site) : Prop where
  preset : l.preset = a.preset
  text : e.textSize = 69
  rootReach : rootDisp e l = ((rootDisp e l).setWidth 32).signExtend 64
  rootName : e.calleeName l.root = "lantern_integer_squareroot"
  rootCanon : canonical l.root = true
  rootPerm : ∀ q, (q - l.root).toNat < 71 →
    e.authority.readable q ∧ e.authority.executable q ∧ ¬e.authority.writable q
  rootApart : ∀ p, (p - l.root).toNat < 71 → ¬code e p ∧ ¬images l p
  entry : e.entryOffset = 0
  bound : e.bound = 168
  valid : e.valid = True
  link : lantern_get_total_active_balance.LinkedAt (child e l e.cpu) l.preset l.epoch l.slot
  reach : disp e l = ((disp e l).setWidth 32).signExtend 64
  name : e.calleeName l.callee = "lantern_get_total_active_balance"
  canon : canonical l.callee = true
  perm : ∀ q, (q - l.callee).toNat < 191 →
    e.authority.readable q ∧ e.authority.executable q ∧ ¬e.authority.writable q
  disjoint : ∀ p, code e p → ¬images l p
  code : e.fetch = fetch e l
  loaded : e.loaded = (fun mem => bytesLoaded (linkedBytes (disp e l) (rootDisp e l)) e.base mem ∧
    (child e l e.cpu).loaded mem ∧ bytesLoaded rootBytes l.root mem)
  separate : ∀ p, argumentByte a p → ¬stack e p
  state : ∀ p, Within a.state a.stateBytes p → e.authority.readable p
  scratch : ∀ p, Within a.scratch a.scratchBytes p →
    e.authority.readable p ∧ e.authority.writable p

abbrev Valid (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args) :=
  Admissible (argsList a) (readable m a) (Within a.out 8) e m

theorem run_mono {f1 f2 : Cpu → Option Instr}
    (hagree : ∀ s i, f1 s = some i → f2 s = some i) :
    ∀ {a b : Cpu} {tr : List (Val × Instr)},
      Run f1 a tr b → Run f2 a tr b
  | _, _, _, .nil s => .nil s
  | _, _, _, .step hlive hf hrest => .step hlive (hagree _ _ hf) (run_mono hagree hrest)

theorem run_append {fetch : Cpu → Option Instr} {s m f : Cpu} {t1 t2 : List (Val × Instr)}
    (h1 : Run fetch s t1 m) (h2 : Run fetch m t2 f) : Run fetch s (t1 ++ t2) f := by
  induction h1 with
  | nil _ => exact h2
  | step hms hf _ ih => exact .step hms hf (ih h2)

theorem instrAt_lt {disp root : Val} {n : Nat} {i : Instr} (h : instrAt disp root n = some i) :
    n < (linkedBytes disp root).size := by
  by_cases hlt : n < 69
  · rw [linkedBytes_size]; exact hlt
  · exfalso
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.not_lt.mp hlt)
    simp [instrAt] at h

theorem u64At_eq_of_agree (m₁ m₂ : Lantern.Reference.Memory) (a : Nat)
    (h : ∀ j < 8, m₁ (addr (a + j)) = m₂ (addr (a + j))) :
    u64At m₁ a = u64At m₂ a := by
  have h0 := h 0 (by omega); have h1 := h 1 (by omega)
  have h2 := h 2 (by omega); have h3 := h 3 (by omega)
  have h4 := h 4 (by omega); have h5 := h 5 (by omega)
  have h6 := h 6 (by omega); have h7 := h 7 (by omega)
  simp only [u64At, readLE, byteAt, addr, Nat.add_zero] at h0 h1 h2 h3 h4 h5 h6 h7 ⊢
  simp only [Nat.add_assoc]
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

theorem readSize_q_of_agree (mem : Mem) (m : Lantern.Reference.Memory) (a : Nat)
    (hfit : Fits a 8) (h : ∀ j < 8, mem.read (addr (a + j)) = m (addr (a + j))) :
    mem.readSize .q (addr a) = BitVec.ofNat 64 (u64At m a) := by
  rw [readSize_q_eq_ofNat_u64At mem mem.read a (fun _ => rfl) hfit, u64At_eq_of_agree mem.read m a h]

theorem bytesLoaded_of_agree {bytes : ByteArray} {base : Val} {mem1 mem2 : Mem}
    (hload : bytesLoaded bytes base mem1)
    (h : ∀ k : Fin bytes.size, mem2.read (base + BitVec.ofNat 64 k.val) = mem1.read (base + BitVec.ofNat 64 k.val)) :
    bytesLoaded bytes base mem2 := by
  refine ⟨hload.1, fun k => ⟨(hload.2 k).1, (h k).trans (hload.2 k).2⟩⟩

theorem closes_prefix_noncall_nonret {p : Val × Instr} {tr : List (Val × Instr)}
    (hc : isCall p.2 = false) (hr : isReturn p.2 = false) :
    closes 0 (p :: tr) = closes 0 tr := by
  simp [closes, hc, hr]

theorem closes_call_compose {tPre tC tPost : List (Val × Instr)} {pCall : Val × Instr}
    (hpre : ∀ x ∈ tPre, isCall x.2 = false ∧ isReturn x.2 = false)
    (hcall : isCall pCall.2 = true)
    (hret : isReturn pCall.2 = false)
    (hclC : closes 0 tC = true)
    (hclPost : closes 0 tPost = true) :
    closes 0 (tPre ++ pCall :: (tC ++ tPost)) = true := by
  induction tPre with
  | nil =>
    simp only [List.nil_append, closes, hret, hcall, Bool.false_eq_true, ↓reduceIte]
    have hcomp : ∀ (d : Nat) (t1 t2 : List (Val × Instr)),
        closes d t1 = true → closes (d + 1) (t1 ++ t2) = closes 0 t2 := by
      intro d t1
      induction t1 generalizing d with
      | nil => intro _ h; simp [closes] at h
      | cons y ys ih =>
        intro t2 h
        by_cases hyr : isReturn y.2 = true
        · cases d with
          | zero =>
            simp only [closes, hyr, ↓reduceIte, List.isEmpty_iff] at h
            subst h
            simp [closes, hyr]
          | succ d' =>
            simp only [closes, hyr, ↓reduceIte] at h
            simp only [List.cons_append, closes, hyr, ↓reduceIte]
            exact ih d' t2 h
        · have hyrf : isReturn y.2 = false := Bool.eq_false_iff.mpr hyr
          by_cases hyc : isCall y.2 = true
          · simp only [closes, hyrf, Bool.false_eq_true, ↓reduceIte, hyc] at h
            simp only [List.cons_append, closes, hyrf, Bool.false_eq_true, ↓reduceIte, hyc]
            exact ih (d + 1) t2 h
          · have hycf : isCall y.2 = false := Bool.eq_false_iff.mpr hyc
            simp only [closes, hyrf, Bool.false_eq_true, ↓reduceIte, hycf] at h
            simp only [List.cons_append, closes, hyrf, Bool.false_eq_true, ↓reduceIte, hycf]
            exact ih d t2 h
    rw [hcomp 0 tC tPost hclC, hclPost]
  | cons x xs ih =>
    obtain ⟨hxc, hxr⟩ := hpre x (List.mem_cons_self ..)
    simp only [List.cons_append, closes, hxr, hxc, Bool.false_eq_true, ↓reduceIte]
    exact ih (fun y hy => hpre y (List.mem_cons_of_mem _ hy))

theorem val_sub_toNat_lt {a : Val} {n : Nat} (hge : n ≤ a.toNat) (hle : a.toNat ≤ 2 ^ 64 - 8) :
    (a - BitVec.ofNat 64 n).toNat = a.toNat - n := by
  have hn : n < 2 ^ 64 := by omega
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  have ha : a.toNat < 2 ^ 64 := a.isLt
  omega

theorem val_sub_add_off {a : Val} {n k : Nat} (hge : n ≤ a.toNat)
    (hle : a.toNat + 8 ≤ 2 ^ 64) (hk : k < n + 8) :
    (a - BitVec.ofNat 64 n + BitVec.ofNat 64 k).toNat = a.toNat - n + k := by
  have ha : a.toNat < 2 ^ 64 := a.isLt
  have hsub : (a - BitVec.ofNat 64 n).toNat = a.toNat - n := val_sub_toNat_lt hge (by omega)
  have hk' : k < 2 ^ 64 := by omega
  have hsum : a.toNat - n + k < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk', Nat.mod_eq_of_lt hsum]

theorem val_sub_48_aligned (rsp : Val) (hge : 160 ≤ rsp.toNat) (hal : rsp.toNat % 16 = 8) :
    (rsp - 48#64).toNat % 16 = 8 := by
  have hsub : (rsp - 48#64).toNat = rsp.toNat - 48 := val_sub_toNat_lt (by omega) (by omega)
  rw [hsub]; omega

theorem val_sub_48_stackFits (rsp : Val) (hge : 160 ≤ rsp.toNat) (hle : rsp.toNat + 8 ≤ 2 ^ 64) :
    120 ≤ (rsp - 48#64).toNat + 8 ∧ (rsp - 48#64).toNat + 8 ≤ 2 ^ 64 := by
  have hsub : (rsp - 48#64).toNat = rsp.toNat - 48 := val_sub_toNat_lt (by omega) (by omega)
  rw [hsub]; omega

theorem readSize_eq_of_agree {m₁ m₂ : Mem} {p : Val}
    (h : ∀ j < 8, m₁.read (p + BitVec.ofNat 64 j) = m₂.read (p + BitVec.ofNat 64 j)) :
    m₁.readSize .q p = m₂.readSize .q p := by
  have hN : ∀ n ≤ 8, ∀ off, (∀ j < n, m₁.read (p + BitVec.ofNat 64 (off + j)) =
      m₂.read (p + BitVec.ofNat 64 (off + j))) →
      m₁.readN (p + BitVec.ofNat 64 off) n = m₂.readN (p + BitVec.ofNat 64 off) n := by
    intro n
    induction n with
    | zero => intro _ _ _; rfl
    | succ n ih =>
      intro hn off hsub
      have h0 := hsub 0 (by omega)
      simp only [Nat.add_zero] at h0
      have had : p + BitVec.ofNat 64 off + (1 : Val) = p + BitVec.ofNat 64 (off + 1) := by
        rw [BitVec.add_assoc, show (1 : Val) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      have hrest := ih (by omega) (off + 1) (fun j hj => by
        have hstep := hsub (j + 1) (by omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using hstep)
      simp only [Mem.readN, h0]
      rw [had, hrest]
  have h0 : p + BitVec.ofNat 64 0 = p := by simp
  simpa [Mem.readSize, Size.bytes, h0] using hN 8 (Nat.le_refl 8) 0 (by simpa using h)

theorem u64At_eq_readSize_q_toNat (mem : Mem) (a : Nat) (hfit : Fits a 8) :
    (mem.readSize .q (addr a)).toNat = u64At mem.read a :=
  readSize_q_u64At mem mem.read a (fun _ => rfl) hfit

theorem readSize_q_writeN_self (mem : Mem) (p : Val) (v : Val) (hfit : Fits p.toNat 8) :
    (mem.writeN p v 8).readSize .q p = v := by
  have hp : p = addr p.toNat := by simp [addr, BitVec.ofNat_toNat]
  rw [hp, readSize_q_eq_ofNat_u64At _ _ p.toNat (fun _ => rfl) hfit]
  change BitVec.ofNat 64 (readLE (mem.writeN (addr p.toNat) v 8).read p.toNat 8) = _
  rw [readLE_write8 mem p.toNat v hfit]; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt v.isLt]

theorem writeN_q_unchanged (mem : Mem) (p v : Val) (hfit : Fits p.toNat 8)
    (q : Val) (hq : ¬Within p.toNat 8 q) :
    (mem.writeN p v 8).read q = mem.read q := by
  have hp : p = addr p.toNat := by apply BitVec.eq_of_toNat_eq; simp [addr]
  rw [hp]
  exact writeSize_q_unchanged mem p.toNat v hfit q hq

theorem foldl_max_le {α : Type} (f : α → Nat) (l : List α) (acc bound : Nat)
    (hacc : acc ≤ bound) (hl : ∀ x ∈ l, f x ≤ bound) :
    l.foldl (fun a x => max a (f x)) acc ≤ bound := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact ih _ (Nat.max_le.mpr ⟨hacc, hl x (List.mem_cons_self ..)⟩)
      (fun y hy => hl y (List.mem_cons_of_mem _ hy))

theorem step_sub_rsp (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i0 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rsp = s.regs.get .rsp - 40#64 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have htr : Value.trunc .q 40#64 = 40#64 := by decide
  have heq : X86.step i0 s =
      ((s.setFlags (Flags.sub .q (s.getReg .q .rsp) 40#64 s.flags)).setReg .q .rsp
        (Value.trunc .q (s.getReg .q .rsp - 40#64))).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Flags.subResult, htr]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same, getReg_q, trunc_q]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

theorem step_add_rsp (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i64 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rsp = s.regs.get .rsp + 40#64 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have htr : Value.trunc .q 40#64 = 40#64 := by decide
  have heq : X86.step i64 s =
      ((s.setFlags (Flags.add .q (s.getReg .q .rsp) 40#64 s.flags)).setReg .q .rsp
        (Value.trunc .q (s.getReg .q .rsp + 40#64))).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Flags.addResult, htr]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same, getReg_q, trunc_q]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

theorem step_mov_store_rsp_disp (s : Cpu) (disp : Val) (src : GPR) (len : Nat) (hlive : s.ms = none) :
    let s' := X86.step ⟨.mov .q (.mem { base := some .rsp, disp := disp }) (.reg src false), len⟩ s
    s'.ms = none ∧
    s'.mem = s.mem.writeN (s.regs.get .rsp + disp) (s.regs.get src) 8 ∧
    s'.rip = s.rip + BitVec.ofNat 64 len ∧ s'.flags.df = s.flags.df ∧ s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.mov .q (.mem { base := some .rsp, disp := disp }) (.reg src false), len⟩ s =
      (s.writeMem .q (s.regs.get .rsp + disp) (s.regs.get src)).setRip (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Ea.addr, Ea.offset, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg]
  rw [heq]
  exact ⟨hlive, rfl, rfl, rfl, rfl⟩

theorem step_lea_rdx_rsp8 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i8 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 5#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rdx = s.regs.get .rsp + 8#64 ∧
    (∀ g, g ≠ .rdx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i8 s =
      (s.setReg .q .rdx (s.regs.get .rsp + 8#64)).setRip (s.rip + 5#64) := by
    simp [X86.step, hstop, Ea.offset, Cpu.setReg]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

theorem step_lea_rdi_rsp8 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i23 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 5#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rdi = s.regs.get .rsp + 8#64 ∧
    (∀ g, g ≠ .rdi → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i23 s =
      (s.setReg .q .rdi (s.regs.get .rsp + 8#64)).setRip (s.rip + 5#64) := by
    simp [X86.step, hstop, Ea.offset, Cpu.setReg]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

theorem step_lea_rsi_rsp16 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i28 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 5#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rsi = s.regs.get .rsp + 16#64 ∧
    (∀ g, g ≠ .rsi → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i28 s =
      (s.setReg .q .rsi (s.regs.get .rsp + 16#64)).setRip (s.rip + 5#64) := by
    simp [X86.step, hstop, Ea.offset, Cpu.setReg]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

theorem step_call_rel (s : Cpu) (disp : Val) (hlive : s.ms = none)
    (hcanon : canonical (s.rip + 5#64 + disp) = true) :
    let s' := X86.step (i13 disp) s
    s'.ms = none ∧
    s'.mem = s.mem.writeN (s.regs.get .rsp - 8#64) (s.rip + 5#64) 8 ∧
    s'.rip = s.rip + 5#64 + disp ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rsp = s.regs.get .rsp - 8#64 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step (i13 disp) s =
      ((s.writeMem .q (s.regs.get .rsp - 8#64) (s.rip + 5#64)).setReg .q .rsp
        (s.regs.get .rsp - 8#64)).setRip (s.rip + 5#64 + disp) := by
    simp [X86.step, hstop, Cpu.push, Size.bytes, hcanon]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

theorem step_mov_load_rsp (s : Cpu) (dst : GPR) (disp : Val) (len : Nat) (hlive : s.ms = none) :
    let s' := X86.step ⟨.mov .q (.reg dst false) (.mem { base := some .rsp, disp := disp }), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get dst = s.mem.readSize .q (s.regs.get .rsp + disp) ∧
    (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.mov .q (.reg dst false) (.mem { base := some .rsp, disp := disp }), len⟩ s =
      (s.setReg .q dst (s.mem.readSize .q (s.regs.get .rsp + disp))).setRip
        (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Ea.addr, Ea.offset, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

theorem step_mov_load_rsi (s : Cpu) (disp : Val) (dst : GPR) (len : Nat) (hlive : s.ms = none) :
    let s' := X86.step ⟨.mov .q (.reg dst false) (.mem { base := some .rsi, disp := disp }), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get dst = s.mem.readSize .q (s.regs.get .rsi + disp) ∧
    (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.mov .q (.reg dst false) (.mem { base := some .rsi, disp := disp }), len⟩ s =
      (s.setReg .q dst (s.mem.readSize .q (s.regs.get .rsi + disp))).setRip
        (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Ea.addr, Ea.offset, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

theorem step_mov_store_rcx (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i59 s
    s'.ms = none ∧
    s'.mem = s.mem.writeN (s.regs.get .rcx) (s.regs.get .rax) 8 ∧
    s'.rip = s.rip + 3#64 ∧ s'.flags.df = s.flags.df ∧ s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i59 s =
      (s.writeMem .q (s.regs.get .rcx) (s.regs.get .rax)).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Ea.addr, Ea.offset, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg]
  rw [heq]
  exact ⟨hlive, rfl, rfl, rfl, rfl⟩

theorem step_xor_eax (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i62 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 2#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rax = 0#64 ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstep := step_xor_reg_reg .d .rax .rax (s := s) (len := 2) (by simp [Live, hlive])
  rw [hstep]
  have hres : Value.writeView .d (s.regs.get .rax) (Value.trunc .d (s.getReg .d .rax ^^^ s.getReg .d .rax)) = 0#64 := by
    rw [BitVec.xor_self]; simp [Value.writeView, Value.trunc]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · change ((s.setFlags _).regs.set .rax (Value.writeView .d (s.regs.get .rax) _)).get .rax = 0#64
    rw [regs_set_same]; exact hres
  · intro g hg; simp [regs_set_ne _ _ _ hg.symm]

theorem step_ret_q (s : Cpu) (hlive : s.ms = none)
    (hcanon : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    let s' := X86.step i68 s
    s'.ms = none ∧ s'.mem = s.mem ∧
    s'.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rsp = s.regs.get .rsp + 8#64 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i68 s =
      ((s.setReg .q .rsp (s.regs.get .rsp + 8#64)).setRip
        (s.mem.readSize .q (s.regs.get .rsp))) := by
    simp [X86.step, hstop, hcanon, Cpu.readMem, Cpu.setRip]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

theorem c_step_mov_reg_reg_q (s : Cpu) (r r' : GPR) (len : Nat) (hlive : s.ms = none) :
    X86.step ⟨.mov .q (.reg r) (.reg r'), len⟩ s =
      { s with
        regs := s.regs.set r (s.regs.get r'),
        rip := s.rip + BitVec.ofNat 64 len } := by
  have h := step_mov_reg_reg .q r r' (s := s) (len := len) (by simp [Live, hlive])
  simpa [Value.writeView_q, getReg_q] using h

theorem c_step_xor_d_self (s : Cpu) (r : GPR) (len : Nat) (hlive : s.ms = none) :
    let s' := X86.step ⟨.bin .xor .d (.reg r) (.reg r), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get r = 0#64 ∧
    (∀ g, g ≠ r → s'.regs.get g = s.regs.get g) := by
  have hstep := step_xor_reg_reg .d r r (s := s) (len := len) (by simp [Live, hlive])
  rw [hstep]
  have hres : Value.writeView .d (s.regs.get r) (Value.trunc .d (s.getReg .d r ^^^ s.getReg .d r)) = 0#64 := by
    rw [BitVec.xor_self]; simp [Value.writeView, Value.trunc]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · change ((s.setFlags _).regs.set r (Value.writeView .d (s.regs.get r) _)).get r = 0#64
    rw [regs_set_same]; exact hres
  · intro g hg; simp [regs_set_ne _ _ _ hg.symm]

theorem c_step_test_self (s : Cpu) (r : GPR) (len : Nat) (hlive : s.ms = none) :
    let s' := X86.step ⟨.bin .test .q (.reg r) (.reg r), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    Cc.eval .e s'.flags = decide ((s.regs.get r).toNat = 0) ∧
    s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.bin .test .q (.reg r) (.reg r), len⟩ s =
      let res := Value.trunc .q (s.getReg .q r &&& s.getReg .q r)
      (s.undefBit.2.setFlags (Flags.logic .q res s.undefBit.1 s.undefBit.2.flags)).setRip
        (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, rfl⟩
  simp only [Cpu.setRip_flags, Cpu.setFlags_flags, Cc.eval, Flags.logic, Flags.fromResult,
    Value.isZero, getReg_q, trunc_q, BitVec.and_self]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  exact ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq h⟩

theorem c_step_jcc (s : Cpu) (cc : Cc) (disp : Val) (len : Nat) (hlive : s.ms = none)
    (hcanon : canonical (if Cc.eval cc s.flags then s.rip + BitVec.ofNat 64 len + disp
        else s.rip + BitVec.ofNat 64 len) = true) :
    let s' := X86.step ⟨.jcc cc disp, len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧
    s'.rip = (if Cc.eval cc s.flags then s.rip + BitVec.ofNat 64 len + disp else s.rip + BitVec.ofNat 64 len) ∧
    s'.flags.df = s.flags.df ∧ s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  by_cases hcc : Cc.eval cc s.flags = true
  · simp only [hcc, ite_true] at hcanon ⊢
    have heq : X86.step ⟨.jcc cc disp, len⟩ s = s.setRip (s.rip + BitVec.ofNat 64 len + disp) := by
      simp [X86.step, hstop, hcc, Cpu.setRipChecked, hcanon, Cpu.setRip]
    rw [heq]; exact ⟨hlive, rfl, rfl, rfl, rfl⟩
  · have hccf : Cc.eval cc s.flags = false := Bool.eq_false_iff.mpr hcc
    simp only [hccf, Bool.false_eq_true, ite_false]
    have heq : X86.step ⟨.jcc cc disp, len⟩ s = s.setRip (s.rip + BitVec.ofNat 64 len) := by
      simp [X86.step, hstop, hccf, Cpu.setRip]
    rw [heq]; exact ⟨hlive, rfl, rfl, rfl, rfl⟩

theorem c_step_div_mem (s : Cpu) (ea : Ea) (hlive : s.ms = none)
    (hlock : ea.lock = false) (hrdx : s.regs.get .rdx = 0#64)
    (hdiv_nz : s.mem.readSize .q (Ea.addr ea s (s.rip + 5#64)) ≠ 0#64) :
    let s' := X86.step ⟨.muldiv .div .q (.mem ea), 5⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 5#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rax = BitVec.ofNat 64 ((s.regs.get .rax).toNat /
      (s.mem.readSize .q (Ea.addr ea s (s.rip + 5#64))).toNat) ∧
    (∀ g, g ≠ .rax → g ≠ .rdx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have hhi : s.mdHi .q = 0#64 := by simp [Cpu.mdHi, getReg_q, hrdx]
  have ha : s.readOperand .q (s.rip + 5#64) (.mem ea) =
      s.mem.readSize .q (Ea.addr ea s (s.rip + 5#64)) := by
    simp [Cpu.readOperand, Cpu.readMem]
  have hcnz : (s.mem.readSize .q (Ea.addr ea s (s.rip + 5#64))).toNat ≠ 0 := by
    intro h0; apply hdiv_nz; apply BitVec.eq_of_toNat_eq; simpa using h0
  have hdiv : Value.divPairU .q (s.mdHi .q) (s.getReg .q .rax)
      (s.readOperand .q (s.rip + 5#64) (.mem ea)) =
      some (BitVec.ofNat 64 ((s.regs.get .rax).toNat /
          (s.mem.readSize .q (Ea.addr ea s (s.rip + 5#64))).toNat),
        BitVec.ofNat 64 ((s.regs.get .rax).toNat %
          (s.mem.readSize .q (Ea.addr ea s (s.rip + 5#64))).toNat)) := by
    rw [hhi, ha]; unfold Value.divPairU Value.dividendU
    rw [uval_q, uval_q, uval_q, getReg_q]
    have h0 : (0#64 : Val).toNat = 0 := rfl
    have hbits : Size.q.bits = 64 := rfl
    rw [h0, hbits]
    have hge : ¬ ((s.regs.get .rax).toNat /
        (s.mem.readSize .q (Ea.addr ea s (s.rip + 5#64))).toNat ≥ 2 ^ 64) := by
      have ha_lt := (s.regs.get .rax).isLt
      have := Nat.div_le_self (s.regs.get .rax).toNat
        (s.mem.readSize .q (Ea.addr ea s (s.rip + 5#64))).toNat
      omega
    simp [hcnz, hge]
  have heq : X86.step ⟨.muldiv .div .q (.mem ea), 5⟩ s =
      (match Value.divPairU .q (s.mdHi .q) (s.getReg .q .rax)
          (s.readOperand .q (s.rip + 5#64) (.mem ea)) with
      | none => s.halt (.byDesign "div: #DE is the instruction's meaning at this divisor")
      | some (q, r) =>
          let (cfU, s1) := s.undefBit
          let (pfU, s2) := s1.undefBit
          let (afU, s3) := s2.undefBit
          let (zfU, s4) := s3.undefBit
          let (sfU, s5) := s4.undefBit
          let (ofU, s6) := s5.undefBit
          ((s6.setFlags (Flags.divFlags cfU pfU afU zfU sfU ofU s6.flags)).setMdPair
            .q q r).setRip (s.rip + 5#64)) := by
    simp [X86.step, hstop, Op.lockIllegal, hlock]; rfl
  rw [heq, hdiv]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Cpu.setRip_regs,Cpu.setMdPair,setReg_q_ne _ .rdx .rax _ (by decide),setReg_q_same]
  intro g hg1 hg2
  simp [Cpu.setRip_regs, Cpu.setMdPair, setReg_q_ne _ .rdx g _ hg2,
    setReg_q_ne _ .rax g _ hg1]

theorem c_step_cmov_b_q (s : Cpu) (dst src : GPR) (len : Nat) (hlive : s.ms = none) :
    let s' := X86.step ⟨.cmov .b .q dst (.reg src), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.cmov .b .q dst (.reg src), len⟩ s =
      (s.setReg .q dst (if Cc.eval .b s.flags then s.regs.get src else s.regs.get dst)).setRip
        (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, Cpu.readOperand, getReg_q]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_⟩
  intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

end Lantern.Proofs.X86_64.BaseReward
