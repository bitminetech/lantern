import LanternProofs.X86_64.AppLineIp4.ByteStore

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

theorem writeOne (he : Entry m a) (ha : admitted e m a) (H : Core e a 71 i n s)
    (x : Byte) (xs : List Byte) (len : (x::xs).length ≤ 4)
    (hi : n < count a) (pr : Progress m a s.mem.read n (x::bs))
    (val : s.regs.get .r10 = addr (pack (x::xs))) (tail : Trail)
    (next : ∀ s, Core e a (if pack xs ≠ 0 then 62 else 89) i (n+1) s → s.regs.get .r10 = addr (pack xs) →
      Progress m a s.mem.read (n+1) bs → Play e m a s tail) :
    Play e m a s (cons e 71 i71 [⟨true,addr (dst a+n),1⟩] (cons e 76 i76 [] (cons e 80 i80 [] (cons e 84 i84 [] (cons e 87 i87 [] (tail)))))) := by
  refine storeByte he ha H.pc x xs hi pr ?_ val _ ?_
  · rw [H.line,H.used,show 8#64 = addr 8 from rfl,← BitVec.ofNat_add,← BitVec.ofNat_add,show a.line+(a.used+n)+8 = dst a+n by unfold dst;omega]
  intro s1 h1 r1 done
  obtain ⟨s2,eq2⟩ : ∃ t, t = step i76 s1 := ⟨_,rfl⟩
  obtain ⟨B2,v2,r2⟩ := step76 h1.atPC eq2
  have h2 := h1.next B2
  have m2 := B2.memory
  refine pre ha h1 enc76 eq2 rfl rfl rfl [] rfl _ ?_
  rw [show s1.regs.get .r8 = _ from ((congrArg (fun regs => regs.get .r8) r1).trans H.used),show (1 : Val) = addr 1 from rfl,← BitVec.ofNat_add] at v2
  obtain ⟨s3,eq3⟩ : ∃ t, t = step i80 s2 := ⟨_,rfl⟩
  obtain ⟨B3,v3,r3⟩ := step80 h2.atPC eq3
  have h3 := h2.next B3
  have m3 := B3.memory
  refine pre ha h2 enc80 eq3 rfl rfl rfl [] rfl _ ?_
  rw [show s2.regs.get .r10 = _ from ((r2 .r10 (by decide)).trans ((congrArg (fun regs => regs.get .r10) r1).trans val)),shiftPack _ len] at v3
  refine moreBytes ha h3 (pack xs) (packSmall (by simp at len;omega)) v3  (if pack xs ≠ 0 then 62 else 89) (rfl) _ ?_
  intro s4 h4 m4 r4
  refine next s4 ⟨h4,
    ((congrArg (fun regs => regs.get .rdi) r4).trans ((r3 .rdi (by decide)).trans ((r2 .rdi (by decide)).trans ((congrArg (fun regs => regs.get .rdi) r1).trans H.ptr)))),
    ((congrArg (fun regs => regs.get .rsi) r4).trans ((r3 .rsi (by decide)).trans ((r2 .rsi (by decide)).trans ((congrArg (fun regs => regs.get .rsi) r1).trans H.line)))),
    ((congrArg (fun regs => regs.get .rcx) r4).trans ((r3 .rcx (by decide)).trans ((r2 .rcx (by decide)).trans ((congrArg (fun regs => regs.get .rcx) r1).trans H.ten)))),
    ((congrArg (fun regs => regs.get .r8) r4).trans ((r3 .r8 (by decide)).trans v2)),
    ((congrArg (fun regs => regs.get .r9) r4).trans ((r3 .r9 (by decide)).trans ((r2 .r9 (by decide)).trans ((congrArg (fun regs => regs.get .r9) r1).trans H.pos))))⟩ ((congrArg (fun regs => regs.get .r10) r4).trans v3) ?_
  rw [(m4.trans (m3.trans (m2.trans (Eq.refl s1.mem))))]
  exact done

end Lantern.X86_64.AppLineIp4
