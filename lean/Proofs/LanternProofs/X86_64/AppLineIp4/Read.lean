import LanternProofs.X86_64.AppLineIp4.Send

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

theorem widenByte (x : Byte) : x.setWidth 64 = addr x.toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth,BitVec.toNat_ofNat]

theorem read14 (h : At e s 14 s.mem) {b : Cpu} (hb : b = step i14 s)
    (pr : Progress m a s.mem.read n bs) (he : Entry m a) (lt : i < 4)
    (ptr : s.regs.get .rdi = addr a.value) (idx : s.regs.get .r9 = addr i) :
    At e b 19 s.mem ∧ b.regs.get .rax = addr a.ip[i]!.toNat ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i14Step h.live,ptr,idx,← BitVec.ofNat_add,pr.readOctet he lt,widenByte]
  refine ⟨h.same (len := 5) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hg _ _ _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

theorem readPart (he : Entry m a) (ha : admitted e m a) (lt : i < 4) (H : Core e a 14 i n s)
    (pr : Progress m a s.mem.read n bs) (tail : Trail)
    (next : ∀ s, Core e a 41 (i+1) n s → s.regs.get .rax = addr a.ip[i]!.toNat →
      s.regs.get .r10 = addr (pack (sep i)) →
      Progress m a s.mem.read n bs → Play e m a s tail) :
    Play e m a s (beginLog e a i tail) := by
  unfold beginLog
  have obs : accessOf i14 s = [⟨false,addr (a.value + i),1⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i14,Ea.addr,Ea.offset,Scale.toVal,H.ptr,H.pos,← BitVec.ofNat_add]
  obtain ⟨s1,eq1⟩ : ∃ t, t = step i14 s := ⟨_,rfl⟩
  obtain ⟨B1,v1,r1⟩ := read14 H.pc.atPC eq1 pr he lt H.ptr H.pos
  have h1 := H.pc.next B1
  have m1 := B1.memory
  refine pre ha H.pc enc14 eq1 rfl rfl rfl [⟨false,addr (a.value + i),1⟩] obs _ ?_
  obtain ⟨s2,eq2⟩ : ∃ t, t = step i19 s1 := ⟨_,rfl⟩
  obtain ⟨B2,v2,r2⟩ := step19 h1.atPC eq2
  have h2 := h1.next B2
  have m2 := B2.memory
  refine pre ha h1 enc19 eq2 rfl rfl rfl [] rfl _ ?_
  rw [show s1.regs.get .r9 = _ from ((r1 .r9 (by decide)).trans H.pos),show (1 : Val) = addr 1 from rfl,← BitVec.ofNat_add] at v2
  obtain ⟨s3,eq3⟩ : ∃ t, t = step i23 s2 := ⟨_,rfl⟩
  obtain ⟨B3,v3,r3⟩ := step23 h2.atPC eq3
  have h3 := h2.next B3
  have m3 := B3.memory
  refine pre ha h2 enc23 eq3 rfl rfl rfl [] rfl _ ?_
  by_cases last : i+1 = 4
  · rw [ite_eq_left last]
    refine finalOctet ha h3 (i+1) (by omega) ((r3 .r9 (by decide)).trans v2)  41 (by simp [last]) _ ?_
    intro s4 h4 m4 r4
    refine next s4 ⟨h4,
      ((congrArg (fun regs => regs.get .rdi) r4).trans ((r3 .rdi (by decide)).trans ((r2 .rdi (by decide)).trans ((r1 .rdi (by decide)).trans H.ptr)))),
      ((congrArg (fun regs => regs.get .rsi) r4).trans ((r3 .rsi (by decide)).trans ((r2 .rsi (by decide)).trans ((r1 .rsi (by decide)).trans H.line)))),
      ((congrArg (fun regs => regs.get .rcx) r4).trans ((r3 .rcx (by decide)).trans ((r2 .rcx (by decide)).trans ((r1 .rcx (by decide)).trans H.ten)))),
      ((congrArg (fun regs => regs.get .r8) r4).trans ((r3 .r8 (by decide)).trans ((r2 .r8 (by decide)).trans ((r1 .r8 (by decide)).trans H.used)))),
      ((congrArg (fun regs => regs.get .r9) r4).trans ((r3 .r9 (by decide)).trans v2))⟩ ((congrArg (fun regs => regs.get .rax) r4).trans ((r3 .rax (by decide)).trans ((r2 .rax (by decide)).trans v1))) ?_ ?_
    · rw [sep,ite_eq_left last];exact ((congrArg (fun regs => regs.get .r10) r4).trans v3)
    · rw [(m4.trans (m3.trans (m2.trans (m1.trans (Eq.refl s.mem)))))];exact pr
  · rw [ite_eq_right last]
    refine finalOctet ha h3 (i+1) (by omega) ((r3 .r9 (by decide)).trans v2)  35 (by simp [last]) _ ?_
    intro s4 h4 m4 r4
    obtain ⟨s5,eq5⟩ : ∃ t, t = step i35 s4 := ⟨_,rfl⟩
    obtain ⟨B5,v5,r5⟩ := step35 h4.atPC eq5
    have h5 := h4.next B5
    have m5 := B5.memory
    refine pre ha h4 enc35 eq5 rfl rfl rfl [] rfl _ ?_
    refine next s5 ⟨h5,
      ((r5 .rdi (by decide)).trans ((congrArg (fun regs => regs.get .rdi) r4).trans ((r3 .rdi (by decide)).trans ((r2 .rdi (by decide)).trans ((r1 .rdi (by decide)).trans H.ptr))))),
      ((r5 .rsi (by decide)).trans ((congrArg (fun regs => regs.get .rsi) r4).trans ((r3 .rsi (by decide)).trans ((r2 .rsi (by decide)).trans ((r1 .rsi (by decide)).trans H.line))))),
      ((r5 .rcx (by decide)).trans ((congrArg (fun regs => regs.get .rcx) r4).trans ((r3 .rcx (by decide)).trans ((r2 .rcx (by decide)).trans ((r1 .rcx (by decide)).trans H.ten))))),
      ((r5 .r8 (by decide)).trans ((congrArg (fun regs => regs.get .r8) r4).trans ((r3 .r8 (by decide)).trans ((r2 .r8 (by decide)).trans ((r1 .r8 (by decide)).trans H.used))))),
      ((r5 .r9 (by decide)).trans ((congrArg (fun regs => regs.get .r9) r4).trans ((r3 .r9 (by decide)).trans v2)))⟩ ((r5 .rax (by decide)).trans ((congrArg (fun regs => regs.get .rax) r4).trans ((r3 .rax (by decide)).trans ((r2 .rax (by decide)).trans v1)))) ?_ ?_
    · rw [sep,ite_eq_right last];exact v5
    · rw [(m5.trans (m4.trans (m3.trans (m2.trans (m1.trans (Eq.refl s.mem))))))];exact pr

end Lantern.X86_64.AppLineIp4
