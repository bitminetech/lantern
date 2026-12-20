import LanternProofs.AttestationScore.Backend
import LanternProofs.X86_64.AttestationScore.Frame
namespace Lantern.X86_64.AttestationScore

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.AttestationScore Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 14000000
set_option maxRecDepth 8192

open Lantern.Proofs.X86_64.lantern_node_eth1_check
  (slot sp retAddr push pop subSp addSp moveSp pushState popState pushStep popStep subStep addStep
    savedWords frameMemory frameWord frameReturnWord stackHeight addrSlot writeOutside)

variable {e : Env} {m : Memory} {a : Args} {s b : Cpu} {i : Nat}

open Lantern.Proofs.X86_64.lantern_node_eth1_check
  (putRegSame putRegOther setRegSame setRegOther setSp put returned retStep retInst)

theorem blockCarry (ha : admitted e m a) (_he : Entry m a) :
    ∀ {s i n w}, i+n+1 = a.validators → ¬ subtotal w + balance m a i < cap → (backend e m a).carry i n w s →
    ∃ t, (backend e m a).nextV i n (w+balance m a i) t ∧ (backend e m a).segment s t (ticksCarry .x86_64) := by
  intro s266 i n w hi hc hs
  obtain ⟨h266,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,arg10,arg11,arg12,mem⟩ := hs

  have over : ¬ w + balance m a i < cap := by
    have := Nat.mod_le w cap
    unfold subtotal at hc
    omega
  have mark : addr (packed (n+1) w) ||| addr 1 = addr (packed (n+1) (w+balance m a i)) := by
    rw [← BitVec.ofNat_or]
    apply congrArg addr
    unfold packed
    rw [ite_eq_right over]
    have bit (v : Nat) : (v ||| 1) % 2 = 1 := Nat.or_mod_two_eq_one.mpr (Or.inr rfl)
    have high (v : Nat) : (v ||| 1) / 2 = v / 2 := by rw [Nat.or_div_two];simp
    let k := if w < cap then 0 else 1
    have small : k ≤ 1 := by unfold k;split <;> omega
    have parity := bit ((n+1)*2+k)
    have top := high ((n+1)*2+k)
    unfold k at parity top
    omega
  obtain ⟨s270,E266⟩ : ∃ t, t = step i266 s266 := ⟨_,rfl⟩
  have p266 := atom ha h266 (op:=i266) rfl (by change 270 ≤ 306;decide) E266 rfl rfl rfl .none rfl
  obtain ⟨T266,U266,k266⟩ := i266Write h266.atPc E266
  obtain ⟨h270,m266⟩ := h266.same T266
  have v266 : s270.regs.get .r10 = addr (packed (n+1) (w+balance m a i)) := by rw [U266,arg5,show (1 : Val) = addr 1 from rfl,mark] <;> rfl
  exact ⟨s270,⟨h270,
      ((k266 .rsi (by decide)).trans arg0),
      ((k266 .rdx (by decide)).trans arg1),
      ((k266 .rcx (by decide)).trans arg2),
      ((k266 .r8 (by decide)).trans arg3),
      ((k266 .r9 (by decide)).trans arg4),
      v266,
      ((k266 .r11 (by decide)).trans arg6),
      ((k266 .rbx (by decide)).trans arg7),
      ((k266 .rbp (by decide)).trans arg8),
      ((k266 .r12 (by decide)).trans arg9),
      ((k266 .r13 (by decide)).trans arg10),
      ((k266 .r14 (by decide)).trans arg11),
      ((k266 .r15 (by decide)).trans arg12),
      ((congrArg Mem.read m266).trans mem)⟩,
    p266⟩

end Lantern.X86_64.AttestationScore
