import LanternReference.QuorumCall
import LanternModels.X86_64.lantern_get_builder_payment_quorum_thresholdImage
import LanternProofs.X86_64.lantern_get_total_active_balance.Control

namespace Lantern.Proofs.X86_64.BuilderPaymentQuorum

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.BuilderPaymentQuorum
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem


def stepBound (m : Lantern.Reference.Memory) (a : Args) :=
  34 + lantern_get_total_active_balance.stepBound m a

abbrev mainBytes := Lantern.Models.X86_64.lantern_get_builder_payment_quorum_threshold.bytes0
abbrev miniBytes := Lantern.Models.X86_64.lantern_get_builder_payment_quorum_threshold.bytes1

abbrev i0 : Instr := ⟨.push .q (.reg .rbx), 1⟩
abbrev i1 : Instr := ⟨.push .q (.reg .rbp), 1⟩
abbrev i2 : Instr := ⟨.push .q (.reg .r12), 2⟩
abbrev i4 : Instr := ⟨.push .q (.reg .r13), 2⟩
abbrev i6 : Instr := ⟨.push .q (.reg .r14), 2⟩
abbrev i8 : Instr := ⟨.push .q (.reg .r15), 2⟩
abbrev i10 : Instr := ⟨.bin .sub .q (.reg .rsp) (.imm 56), 4⟩
abbrev i14 : Instr := ⟨.mov .q (.reg .rbx) (.reg .rdx), 3⟩
abbrev i17 : Instr := ⟨.lea .q .rdx { base := some .rsp, disp := 32 }, 5⟩
abbrev i22 (disp : Val) : Instr := ⟨.call (.rel disp), 5⟩
abbrev i27 : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
abbrev i30 : Instr := ⟨.jcc .ne 35, 2⟩
abbrev i32 : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rsp, disp := 32 }), 5⟩
abbrev i37 (p : Preset) : Instr := ⟨.shift .shr .q (.reg .rax) (.imm8 (if p = .mainnet then 5 else 3)), 4⟩
abbrev i41 : Instr := ⟨.mov .d (.reg .rcx) (.imm 6), 5⟩
abbrev i46 : Instr := ⟨.muldiv .mul .q (.reg .rcx), 3⟩
abbrev i49 : Instr := ⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩
abbrev i52 : Instr := ⟨.jcc .ne 28, 2⟩
abbrev i54 : Instr := ⟨.mov .d (.reg .rcx) (.imm 10), 5⟩
abbrev i59 : Instr := ⟨.muldiv .div .q (.reg .rcx), 3⟩
abbrev i62 : Instr := ⟨.mov .q (.mem { base := some .rbx }) (.reg .rax), 3⟩
abbrev i65 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
abbrev i67 : Instr := ⟨.bin .add .q (.reg .rsp) (.imm 56), 4⟩
abbrev i71 : Instr := ⟨.pop .q (.reg .r15), 2⟩
abbrev i73 : Instr := ⟨.pop .q (.reg .r14), 2⟩
abbrev i75 : Instr := ⟨.pop .q (.reg .r13), 2⟩
abbrev i77 : Instr := ⟨.pop .q (.reg .r12), 2⟩
abbrev i79 : Instr := ⟨.pop .q (.reg .rbp), 1⟩
abbrev i80 : Instr := ⟨.pop .q (.reg .rbx), 1⟩
abbrev i81 : Instr := ⟨.ret, 1⟩
abbrev i82 : Instr := ⟨.mov .d (.reg .rax) (.imm 4), 5⟩

def instrAt (k : Preset) (disp : Val) : Nat → Option Instr
  | 0 => some (i0)
  | 1 => some (i1)
  | 2 => some (i2)
  | 4 => some (i4)
  | 6 => some (i6)
  | 8 => some (i8)
  | 10 => some (i10)
  | 14 => some (i14)
  | 17 => some (i17)
  | 22 => some (i22 disp)
  | 27 => some (i27)
  | 30 => some (i30)
  | 32 => some (i32)
  | 37 => some (i37 k)
  | 41 => some (i41)
  | 46 => some (i46)
  | 49 => some (i49)
  | 52 => some (i52)
  | 54 => some (i54)
  | 59 => some (i59)
  | 62 => some (i62)
  | 65 => some (i65)
  | 67 => some (i67)
  | 71 => some (i71)
  | 73 => some (i73)
  | 75 => some (i75)
  | 77 => some (i77)
  | 79 => some (i79)
  | 80 => some (i80)
  | 81 => some (i81)
  | 82 => some (i82)
  | 87 => some (i67)
  | 91 => some (i71)
  | 93 => some (i73)
  | 95 => some (i75)
  | 97 => some (i77)
  | 99 => some (i79)
  | 100 => some (i80)
  | 101 => some (i81)
  | _ => none

def linkedBytes (disp : Val) (k : Preset) : ByteArray :=
  let base := match k with | .mainnet => mainBytes | .minimal => miniBytes
  let b0 := UInt8.ofNat disp.toNat
  let b1 := UInt8.ofNat (disp.toNat >>> 8)
  let b2 := UInt8.ofNat (disp.toNat >>> 16)
  let b3 := UInt8.ofNat (disp.toNat >>> 24)
  base.extract 0 23 ++ ByteArray.mk #[b0, b1, b2, b3] ++ base.extract 27 102

theorem mainBytes_size : mainBytes.size = 102 := by decide +kernel
theorem miniBytes_size : miniBytes.size = 102 := by decide +kernel
theorem extract0_size : (mainBytes.extract 0 23).size = 23 ∧ (miniBytes.extract 0 23).size = 23 := by decide +kernel
theorem extract27_size : (mainBytes.extract 27 102).size = 75 ∧ (miniBytes.extract 27 102).size = 75 := by decide +kernel

theorem linkedBytes_size (disp : Val) (k : Preset) : (linkedBytes disp k).size = 102 := by
  have hmid : (ByteArray.mk #[UInt8.ofNat disp.toNat, UInt8.ofNat (disp.toNat >>> 8),
      UInt8.ofNat (disp.toNat >>> 16), UInt8.ofNat (disp.toNat >>> 24)]).size = 4 := rfl
  cases k <;> simp only [linkedBytes, ByteArray.size_append]
  · rw [extract0_size.1, extract27_size.1, hmid]
  · rw [extract0_size.2, extract27_size.2, hmid]

structure Site where
  callee : Val
  epoch : Val
  slot : Val
  preset : Preset

def disp (e : Contract.Env) (l : Site) := l.callee - (e.base + 27#64)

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

def fetch (k : Preset) (e : Contract.Env) (l : Site) (s : Cpu) : Option Instr :=
  match fetchAt (linkedBytes (disp e l) k) (instrAt k (disp e l)) e.base s with
  | some i => some i
  | none => (child e l e.cpu).fetch s

def images (l : Site) (p : Val) :=
  (p - l.callee).toNat < 191 ∨ (p - l.epoch).toNat < 9 ∨
    (p - l.slot).toNat < (lantern_get_total_active_balance.c3Bytes l.preset).size

structure Layout (k : Preset) (e : Contract.Env) (a : Args) (l : Site) : Prop where
  chosen : k = a.preset
  preset : l.preset = a.preset
  text : e.textSize = 102
  entry : e.entryOffset = 0
  bound : e.bound = 232
  valid : e.valid = True
  link : lantern_get_total_active_balance.LinkedAt (child e l e.cpu) l.preset l.epoch l.slot
  reach : disp e l = ((disp e l).setWidth 32).signExtend 64
  name : e.calleeName l.callee = "lantern_get_total_active_balance"
  canon : canonical l.callee = true
  perm : ∀ q, (q - l.callee).toNat < 191 →
    e.authority.readable q ∧ e.authority.executable q ∧ ¬e.authority.writable q
  disjoint : ∀ p, code e p → ¬images l p
  code : e.fetch = fetch k e l
  loaded : e.loaded = (fun mem => bytesLoaded (linkedBytes (disp e l) k) e.base mem ∧
    (child e l e.cpu).loaded mem)
  separate : ∀ p, argumentByte a p → ¬stack e p
  state : ∀ p, Within a.state a.stateBytes p → e.authority.readable p
  scratch : ∀ p, Within a.scratch a.scratchBytes p →
    e.authority.readable p ∧ e.authority.writable p

abbrev Valid (_k : Preset) (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args) :=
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

theorem instrAt_lt {k : Preset} {disp : Val} {n : Nat} {i : Instr} (h : instrAt k disp n = some i) :
    n < (linkedBytes disp k).size := by
  by_cases hlt : n < 102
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

theorem val_sub_112_aligned (rsp : Val) (hge : 224 ≤ rsp.toNat) (hal : rsp.toNat % 16 = 8) :
    (rsp - 112#64).toNat % 16 = 8 := by
  have hsub : (rsp - 112#64).toNat = rsp.toNat - 112 := val_sub_toNat_lt (by omega) (by omega)
  rw [hsub]; omega

theorem val_sub_112_stackFits (rsp : Val) (hge : 224 ≤ rsp.toNat) (hle : rsp.toNat + 8 ≤ 2 ^ 64) :
    120 ≤ (rsp - 112#64).toNat + 8 ∧ (rsp - 112#64).toNat + 8 ≤ 2 ^ 64 := by
  have hsub : (rsp - 112#64).toNat = rsp.toNat - 112 := val_sub_toNat_lt (by omega) (by omega)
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

end Lantern.Proofs.X86_64.BuilderPaymentQuorum
