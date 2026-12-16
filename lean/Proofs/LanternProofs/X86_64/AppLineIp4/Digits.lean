import LanternProofs.X86_64.AppLineIp4.Publish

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

theorem round (ha : admitted e m a) (H : Core e a 41 i n s) (v : Nat) (hv : v < 256)
    (acc : List Byte) (val : s.regs.get .rax = addr v) (packed : s.regs.get .r10 = addr (pack acc))
    (original : Mem) (same : s.mem = original) (tail : Trail)
    (next : ∀ s, Core e a (if v/10 ≠ 0 then 41 else 62) i n s →
      s.regs.get .rax = addr (v/10) → s.regs.get .r10 = addr (pack (ascii v :: acc)) →
      s.mem = original → Play e m a s tail) :
    Play e m a s (cons e 41 i41 [] (cons e 43 i43 [] (cons e 46 i46 [] (cons e 50 i50 [] (cons e 54 i54 [] (cons e 57 i57 [] (cons e 60 i60 [] (tail)))))))) := by
  obtain ⟨s1,eq1⟩ : ∃ t, t = step i41 s := ⟨_,rfl⟩
  obtain ⟨B1,v1,r1⟩ := step41 H.pc.atPC eq1
  have h1 := H.pc.next B1
  have m1 := B1.memory
  refine pre ha H.pc enc41 eq1 rfl rfl rfl [] rfl _ ?_
  obtain ⟨s2,eq2⟩ : ∃ t, t = step i43 s1 := ⟨_,rfl⟩
  obtain ⟨B2,v2,rem,r2⟩ := divWrite h1.atPC eq2 (v := v) (by omega) ((r1 .rax (by decide)).trans val) v1 ((r1 .rcx (by decide)).trans H.ten)
  have h2 := h1.next B2
  have m2 := B2.memory
  refine pre ha h1 enc43 eq2 rfl rfl rfl [] rfl _ ?_
  obtain ⟨s3,eq3⟩ : ∃ t, t = step i46 s2 := ⟨_,rfl⟩
  obtain ⟨B3,v3,r3⟩ := step46 h2.atPC eq3
  have h3 := h2.next B3
  have m3 := B3.memory
  refine pre ha h2 enc46 eq3 rfl rfl rfl [] rfl _ ?_
  rw [show s2.regs.get .rdx = _ from rem,show (48 : Val) = addr 48 from rfl,← BitVec.ofNat_add] at v3
  obtain ⟨s4,eq4⟩ : ∃ t, t = step i50 s3 := ⟨_,rfl⟩
  obtain ⟨B4,v4,r4⟩ := step50 h3.atPC eq4
  have h4 := h3.next B4
  have m4 := B4.memory
  refine pre ha h3 enc50 eq4 rfl rfl rfl [] rfl _ ?_
  rw [show s3.regs.get .r10 = _ from ((r3 .r10 (by decide)).trans ((r2 .r10 (by decide) (by decide)).trans ((r1 .r10 (by decide)).trans packed)))] at v4
  obtain ⟨s5,eq5⟩ : ∃ t, t = step i54 s4 := ⟨_,rfl⟩
  obtain ⟨B5,v5,r5⟩ := step54 h4.atPC eq5
  have h5 := h4.next B5
  have m5 := B5.memory
  refine pre ha h4 enc54 eq5 rfl rfl rfl [] rfl _ ?_
  rw [show s4.regs.get .r10 = _ from v4,show s4.regs.get .rdx = _ from ((r4 .rdx (by decide)).trans v3),pushDigit] at v5
  refine moreDigits ha h5 (v/10) (by omega) ((r5 .rax (by decide)).trans ((r4 .rax (by decide)).trans ((r3 .rax (by decide)).trans v2)))  (if v/10 ≠ 0 then 41 else 62) (rfl) _ ?_
  intro s6 h6 m6 r6
  exact next s6 ⟨h6,
    ((congrArg (fun regs => regs.get .rdi) r6).trans ((r5 .rdi (by decide)).trans ((r4 .rdi (by decide)).trans ((r3 .rdi (by decide)).trans ((r2 .rdi (by decide) (by decide)).trans ((r1 .rdi (by decide)).trans H.ptr)))))),
    ((congrArg (fun regs => regs.get .rsi) r6).trans ((r5 .rsi (by decide)).trans ((r4 .rsi (by decide)).trans ((r3 .rsi (by decide)).trans ((r2 .rsi (by decide) (by decide)).trans ((r1 .rsi (by decide)).trans H.line)))))),
    ((congrArg (fun regs => regs.get .rcx) r6).trans ((r5 .rcx (by decide)).trans ((r4 .rcx (by decide)).trans ((r3 .rcx (by decide)).trans ((r2 .rcx (by decide) (by decide)).trans ((r1 .rcx (by decide)).trans H.ten)))))),
    ((congrArg (fun regs => regs.get .r8) r6).trans ((r5 .r8 (by decide)).trans ((r4 .r8 (by decide)).trans ((r3 .r8 (by decide)).trans ((r2 .r8 (by decide) (by decide)).trans ((r1 .r8 (by decide)).trans H.used)))))),
    ((congrArg (fun regs => regs.get .r9) r6).trans ((r5 .r9 (by decide)).trans ((r4 .r9 (by decide)).trans ((r3 .r9 (by decide)).trans ((r2 .r9 (by decide) (by decide)).trans ((r1 .r9 (by decide)).trans H.pos))))))⟩ ((congrArg (fun regs => regs.get .rax) r6).trans ((r5 .rax (by decide)).trans ((r4 .rax (by decide)).trans ((r3 .rax (by decide)).trans v2)))) ((congrArg (fun regs => regs.get .r10) r6).trans v5) ((m6.trans (m5.trans (m4.trans (m3.trans (m2.trans (m1.trans (Eq.refl s.mem))))))).trans same)


theorem divideAll (ha : admitted e m a) {s : Cpu} (H : Core e a 41 i n s) (v : Nat) (hv : v < 256)
    (acc : List Byte) (val : s.regs.get .rax = addr v) (packed : s.regs.get .r10 = addr (pack acc))
    (tail : Trail)
    (next : ∀ b, Core e a 62 i n b →
      b.regs.get .r10 = addr (pack (digits v ++ acc)) → b.mem = s.mem →
      Play e m a b tail) :
    Play e m a s (divLog e (digits v).length tail) := by
  have len := congrArg List.length (digitsDiv v)
  rw [List.length_append,List.length_singleton] at len
  rw [len,divLog]
  refine round ha H v hv acc val packed s.mem rfl _ ?_
  intro b hb quo bytes same
  by_cases eq : v/10 = 0
  · rw [ite_eq_right (fun h => h eq)] at hb
    rw [ite_eq_left eq]
    apply next _ hb _ same
    rw [digitsDiv,ite_eq_left eq];exact bytes
  · rw [ite_eq_left eq] at hb
    rw [ite_eq_right eq]
    refine divideAll ha hb (v/10) (by omega) (ascii v :: acc) quo bytes tail ?_
    intro c hc digitsOut mem
    apply next _ hc _ (mem.trans same)
    rw [digitsDiv v,ite_eq_right eq,List.append_assoc]
    exact digitsOut
termination_by v
decreasing_by omega

end Lantern.X86_64.AppLineIp4
