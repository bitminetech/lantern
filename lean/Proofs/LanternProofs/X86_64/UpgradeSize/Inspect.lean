import LanternProofs.X86_64.UpgradeSize.Byte
namespace Lantern.X86_64.UpgradeSize

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.UpgradeSize Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Lantern.Proofs.X86_64.lantern_node_eth1_check
  (slot sp retAddr push pop subSp addSp moveSp pushState popState pushStep popStep subStep addStep
    savedWords frameMemory frameWord frameReturnWord stackHeight addrSlot writeOutside)

variable {e : Env} {m : Memory} {a : Args} {s b : Cpu} {i : Nat}

open Lantern.Proofs.X86_64.lantern_node_eth1_check
  (putRegSame putRegOther setRegSame setRegOther setSp put returned retStep retInst)

def charge (e : Env) (m : Lantern.Reference.Memory) (a : Args) (pos i n : Nat) (s : Cpu) : Prop :=
    Ready e a (if a.other = 0 then 228 else 191) s ∧
    s.regs.get .rdx = addr a.size ∧
    s.regs.get .r8 = addr pos ∧
    s.regs.get .rsi = addr (a.item i) ∧
    s.regs.get .r10 = addr n ∧
    (a.other ≠ 0 → s.regs.get .rdi = addr (a.pay i)) ∧
    (a.other ≠ 0 → s.regs.get .r11 = addr a.threshold) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m

def inspected (e : Env) (m : Lantern.Reference.Memory) (a : Args) (pos i n : Nat) (s : Cpu) :=
  if a.queued i then charge e m a pos i n s else (backend e m a).advanceAt pos i n s

theorem boundedCount (he : Entry m a) {i n : Nat} (h : i+(n+1) = a.count) :
    n+1 < cap := by
  have ne : a.field ≠ 0 := by intro eq;have := he.source.empty eq;omega
  have q : a.count < cap := he.source.length ne ▸ SaturatingSub.u64At_lt m _
  omega

theorem actBound (he : Entry m a) {i : Nat} (hz : a.other ≠ 0) (lt : i < a.count) :
    (a.record i).activation < cap :=
  he.source.activation hz i lt ▸ SaturatingSub.u64At_lt m _

theorem amountBound (he : Entry m a) {i : Nat} (hz : a.other ≠ 0) (lt : i < a.count) :
    (a.record i).balance < cap :=
  he.source.balance hz i lt ▸ SaturatingSub.u64At_lt m _

theorem thresholdBound (a : Args) : a.threshold < cap := by
  unfold Args.threshold
  split
  · exact UInt64.toNat_lt _
  · decide

theorem activeEq (x : Nat) (lt : x < cap) :
    addr x = 18446744073709551615 ↔ x = 18446744073709551615 := by
  constructor
  · intro h;have := addrNat lt;rw [h] at this;exact this.symm
  · intro h;rw [h];rfl

theorem byteNe (x v : BitVec 8) :
    x.zeroExtend 64 ≠ v.zeroExtend 64 ↔ x ≠ v := by
  constructor
  · intro h e;exact h (congrArg _ e)
  · intro h eq;apply h
    have := congrArg (fun s : BitVec 64 => s.setWidth 8) eq
    simpa [BitVec.zeroExtend] using this

theorem subNeWord (x y : BitVec 64) : x-y ≠ 0 ↔ x ≠ y := by bv_omega

end Lantern.X86_64.UpgradeSize
