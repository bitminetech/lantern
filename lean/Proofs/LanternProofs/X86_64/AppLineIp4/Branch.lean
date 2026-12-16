import LanternProofs.X86_64.AppLineIp4.Trace

namespace Lantern.X86_64.AppLineIp4

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.AppLineIp4 Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.X86_64.lantern_node_size (shift shlStep shrStep)

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

set_option maxHeartbeats 4000000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : Cpu} {i n k : Nat} {bs : List Byte}

theorem diffZero (x y : BitVec 64) : x - y = 0 ↔ x = y := by
  constructor
  · intro h
    exact (BitVec.sub_add_cancel x y).symm.trans ((congrArg (· + y) h).trans (BitVec.zero_add y))
  · rintro rfl;exact BitVec.sub_self x


theorem cmpEq (x y : Val) (f : Flags) :
    Cc.eval .e (Flags.sub .q x y f) = decide (x = y) := by
  simp [Cc.eval,Flags.sub,Flags.subResult,Flags.fromResult,diffZero,Value.trunc_q,Value.isZero]
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,decide_eq_true_eq];exact diffZero x y

theorem finalOctet (ha : admitted e m a) (h : LiveAt e 29 s)
    (x : Nat) (hx : x < 2^64) (val : s.regs.get .r9 = addr x)
    (j : Nat) (branchEq : j = if x = 4 then 41 else 35)
    (tail : Trail) (next : ∀ t, LiveAt e j t → t.mem = s.mem →
      t.regs = s.regs → Play e m a t tail) :
    Play e m a s (cons e 29 i29 [] (cons e 33 i33 [] (tail))) := by
  obtain ⟨b,hb⟩ : ∃ b, b = step i29 s := ⟨_,rfl⟩
  obtain ⟨B,regs,fl⟩ := cmp29 h.atPC hb
  have flag : Cc.eval .e b.flags = decide (x = 4) := by
    rw [fl,val]
    simp only [cmpEq,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hx] <;> rfl
  obtain ⟨c,hc⟩ : ∃ c, c = step i33 b := ⟨_,rfl⟩
  have live := h.next B
  obtain ⟨C,regs'⟩ := jump (i := 33) (j := 41) live.atPC live.code .e (6) hc
    (x = 4) flag (by decide) (by decide)
  rw [← branchEq] at C
  exact pre ha h enc29 hb rfl rfl rfl [] rfl _
    (pre ha live enc33 hc rfl rfl rfl [] rfl _ (next _ (live.next C)
      (C.memory.trans B.memory) (regs'.trans regs)))

theorem moreDigits (ha : admitted e m a) (h : LiveAt e 57 s)
    (x : Nat) (hx : x < 2^64) (val : s.regs.get .rax = addr x)
    (j : Nat) (branchEq : j = if x ≠ 0 then 41 else 62)
    (tail : Trail) (next : ∀ t, LiveAt e j t → t.mem = s.mem →
      t.regs = s.regs → Play e m a t tail) :
    Play e m a s (cons e 57 i57 [] (cons e 60 i60 [] (tail))) := by
  obtain ⟨b,hb⟩ : ∃ b, b = step i57 s := ⟨_,rfl⟩
  obtain ⟨B,regs,fl⟩ := step57 h.atPC hb
  have flag : Cc.eval .ne b.flags = decide (x ≠ 0) := by
    rw [fl,val]
    simp only [ne_eq,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hx] <;> rfl
  obtain ⟨c,hc⟩ : ∃ c, c = step i60 b := ⟨_,rfl⟩
  have live := h.next B
  obtain ⟨C,regs'⟩ := jump (i := 60) (j := 41) live.atPC live.code .ne (-21) hc
    (x ≠ 0) flag (by decide) (by decide)
  rw [← branchEq] at C
  exact pre ha h enc57 hb rfl rfl rfl [] rfl _
    (pre ha live enc60 hc rfl rfl rfl [] rfl _ (next _ (live.next C)
      (C.memory.trans B.memory) (regs'.trans regs)))

theorem full (ha : admitted e m a) (h : LiveAt e 62 s)
    (x : Nat) (hx : x < 2^64) (val : s.regs.get .r8 = addr x)
    (j : Nat) (branchEq : j = if 512 ≤ x then 95 else 71)
    (tail : Trail) (next : ∀ t, LiveAt e j t → t.mem = s.mem →
      t.regs = s.regs → Play e m a t tail) :
    Play e m a s (cons e 62 i62 [] (cons e 69 i69 [] (tail))) := by
  obtain ⟨b,hb⟩ : ∃ b, b = step i62 s := ⟨_,rfl⟩
  obtain ⟨B,regs,fl⟩ := cmp62 h.atPC hb
  have flag : Cc.eval .ae b.flags = decide (512 ≤ x) := by
    rw [fl,val]
    exact aboveEq x 512 hx (by decide) _
  obtain ⟨c,hc⟩ : ∃ c, c = step i69 b := ⟨_,rfl⟩
  have live := h.next B
  obtain ⟨C,regs'⟩ := jump (i := 69) (j := 95) live.atPC live.code .ae (24) hc
    (512 ≤ x) flag (by decide) (by decide)
  rw [← branchEq] at C
  exact pre ha h enc62 hb rfl rfl rfl [] rfl _
    (pre ha live enc69 hc rfl rfl rfl [] rfl _ (next _ (live.next C)
      (C.memory.trans B.memory) (regs'.trans regs)))

theorem moreBytes (ha : admitted e m a) (h : LiveAt e 84 s)
    (x : Nat) (hx : x < 2^64) (val : s.regs.get .r10 = addr x)
    (j : Nat) (branchEq : j = if x ≠ 0 then 62 else 89)
    (tail : Trail) (next : ∀ t, LiveAt e j t → t.mem = s.mem →
      t.regs = s.regs → Play e m a t tail) :
    Play e m a s (cons e 84 i84 [] (cons e 87 i87 [] (tail))) := by
  obtain ⟨b,hb⟩ : ∃ b, b = step i84 s := ⟨_,rfl⟩
  obtain ⟨B,regs,fl⟩ := step84 h.atPC hb
  have flag : Cc.eval .ne b.flags = decide (x ≠ 0) := by
    rw [fl,val]
    simp only [ne_eq,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hx] <;> rfl
  obtain ⟨c,hc⟩ : ∃ c, c = step i87 b := ⟨_,rfl⟩
  have live := h.next B
  obtain ⟨C,regs'⟩ := jump (i := 87) (j := 62) live.atPC live.code .ne (-27) hc
    (x ≠ 0) flag (by decide) (by decide)
  rw [← branchEq] at C
  exact pre ha h enc84 hb rfl rfl rfl [] rfl _
    (pre ha live enc87 hc rfl rfl rfl [] rfl _ (next _ (live.next C)
      (C.memory.trans B.memory) (regs'.trans regs)))

theorem nextOctet (ha : admitted e m a) (h : LiveAt e 89 s)
    (x : Nat) (hx : x < 2^64) (val : s.regs.get .r9 = addr x)
    (j : Nat) (branchEq : j = if x < 4 then 14 else 95)
    (tail : Trail) (next : ∀ t, LiveAt e j t → t.mem = s.mem →
      t.regs = s.regs → Play e m a t tail) :
    Play e m a s (cons e 89 i89 [] (cons e 93 i93 [] (tail))) := by
  obtain ⟨b,hb⟩ : ∃ b, b = step i89 s := ⟨_,rfl⟩
  obtain ⟨B,regs,fl⟩ := cmp89 h.atPC hb
  have flag : Cc.eval .b b.flags = decide (x < 4) := by
    rw [fl,val]
    exact below x 4 hx (by decide) _
  obtain ⟨c,hc⟩ : ∃ c, c = step i93 b := ⟨_,rfl⟩
  have live := h.next B
  obtain ⟨C,regs'⟩ := jump (i := 93) (j := 14) live.atPC live.code .b (-81) hc
    (x < 4) flag (by decide) (by decide)
  rw [← branchEq] at C
  exact pre ha h enc89 hb rfl rfl rfl [] rfl _
    (pre ha live enc93 hc rfl rfl rfl [] rfl _ (next _ (live.next C)
      (C.memory.trans B.memory) (regs'.trans regs)))


end Lantern.X86_64.AppLineIp4
