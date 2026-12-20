import LanternProofs.BoostApplies.Frame
import LanternProofs.X86_64.BoostApplies.Support
namespace Lantern.X86_64.BoostApplies

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.BoostApplies Lantern.Contract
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

def backend (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Backend Cpu where
  mem := fun s => s.mem.read
  segment := Prefix e m a
  chain := fun x y => x.join y
  start s :=
    Ready e a 0 s ∧
    s.regs.get .rdi = addr (a.store) ∧
    s.regs.get .rsi = addr (a.parent) ∧
    s.regs.get .rdx = addr (a.scores) ∧
    s.regs.get .rcx = addr (a.out) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  vtest i n w s :=
    Ready e a 21 s ∧
    s.regs.get .rdi = addr (a.store) ∧
    s.regs.get .rsi = addr (a.parent) ∧
    s.regs.get .rdx = addr (a.scores) ∧
    s.regs.get .rcx = addr (a.out) ∧
    s.regs.get .r8 = addr (w) ∧
    s.regs.get .r9 = addr (member a i) ∧
    s.regs.get .r10 = addr (n) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  select i n w s :=
    Ready e a 26 s ∧
    s.regs.get .rdi = addr (a.store) ∧
    s.regs.get .rsi = addr (a.parent) ∧
    s.regs.get .rdx = addr (a.scores) ∧
    s.regs.get .rcx = addr (a.out) ∧
    s.regs.get .r8 = addr (w) ∧
    s.regs.get .r9 = addr (member a i) ∧
    s.regs.get .r10 = addr (n+1) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  present i n w s :=
    Ready e a 44 s ∧
    s.regs.get .rdi = addr (a.store) ∧
    s.regs.get .rsi = addr (a.parent) ∧
    s.regs.get .rdx = addr (a.scores) ∧
    s.regs.get .rcx = addr (a.out) ∧
    s.regs.get .r8 = addr (w) ∧
    s.regs.get .r9 = addr (member a i) ∧
    s.regs.get .r10 = addr (n+1) ∧
    s.regs.get .rax = addr (Lantern.Reference.BoostApplies.flags m a i) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  addWeight i n w s :=
    Ready e a 50 s ∧
    s.regs.get .rdi = addr (a.store) ∧
    s.regs.get .rsi = addr (a.parent) ∧
    s.regs.get .rdx = addr (a.scores) ∧
    s.regs.get .rcx = addr (a.out) ∧
    s.regs.get .r8 = addr (w) ∧
    s.regs.get .r9 = addr (member a i) ∧
    s.regs.get .r10 = addr (n+1) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  nextV i n w s :=
    Ready e a 59 s ∧
    s.regs.get .rdi = addr (a.store) ∧
    s.regs.get .rsi = addr (a.parent) ∧
    s.regs.get .rdx = addr (a.scores) ∧
    s.regs.get .rcx = addr (a.out) ∧
    s.regs.get .r8 = addr (w) ∧
    s.regs.get .r9 = addr (member a i) ∧
    s.regs.get .r10 = addr (n+1) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  thresholdTest w s :=
    Ready e a 69 s ∧
    s.regs.get .rdi = addr (a.store) ∧
    s.regs.get .rsi = addr (a.parent) ∧
    s.regs.get .rdx = addr (a.scores) ∧
    s.regs.get .rcx = addr (a.out) ∧
    s.regs.get .r8 = addr (w) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  weak s :=
    Ready e a 77 s ∧
    s.regs.get .rdi = addr (a.store) ∧
    s.regs.get .rsi = addr (a.parent) ∧
    s.regs.get .rcx = addr (a.out) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  btest i n s :=
    Ready e a 102 s ∧
    s.regs.get .rsi = addr (a.parent) ∧
    s.regs.get .rdx = addr (slot m a.parent) ∧
    s.regs.get .rcx = addr (a.out) ∧
    s.regs.get .r8 = addr (proposer m a.parent) ∧
    s.regs.get .r9 = addr (node a i) ∧
    s.regs.get .r10 = addr (n) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  parentTest i n s :=
    Ready e a 107 s ∧
    s.regs.get .rsi = addr (a.parent) ∧
    s.regs.get .rdx = addr (slot m a.parent) ∧
    s.regs.get .rcx = addr (a.out) ∧
    s.regs.get .r8 = addr (proposer m a.parent) ∧
    s.regs.get .r9 = addr (node a i) ∧
    s.regs.get .r10 = addr (n+1) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  timeTest i n s :=
    Ready e a 112 s ∧
    s.regs.get .rsi = addr (a.parent) ∧
    s.regs.get .rdx = addr (slot m a.parent) ∧
    s.regs.get .rcx = addr (a.out) ∧
    s.regs.get .r8 = addr (proposer m a.parent) ∧
    s.regs.get .r9 = addr (node a i) ∧
    s.regs.get .r10 = addr (n+1) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  authorTest i n s :=
    Ready e a 125 s ∧
    s.regs.get .rsi = addr (a.parent) ∧
    s.regs.get .rdx = addr (slot m a.parent) ∧
    s.regs.get .rcx = addr (a.out) ∧
    s.regs.get .r8 = addr (proposer m a.parent) ∧
    s.regs.get .r9 = addr (node a i) ∧
    s.regs.get .r10 = addr (n+1) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  slotTest i n s :=
    Ready e a 134 s ∧
    s.regs.get .rsi = addr (a.parent) ∧
    s.regs.get .rdx = addr (slot m a.parent) ∧
    s.regs.get .rcx = addr (a.out) ∧
    s.regs.get .r8 = addr (proposer m a.parent) ∧
    s.regs.get .r9 = addr (node a i) ∧
    s.regs.get .r10 = addr (n+1) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  nextB i n s :=
    Ready e a 143 s ∧
    s.regs.get .rsi = addr (a.parent) ∧
    s.regs.get .rdx = addr (slot m a.parent) ∧
    s.regs.get .rcx = addr (a.out) ∧
    s.regs.get .r8 = addr (proposer m a.parent) ∧
    s.regs.get .r9 = addr (node a i) ∧
    s.regs.get .r10 = addr (n+1) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  allow s :=
    Ready e a 156 s ∧
    s.regs.get .rcx = addr (a.out) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  deny s :=
    Ready e a 167 s ∧
    s.regs.get .rcx = addr (a.out) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  overflow s :=
    Ready e a 173 s ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  invalid s :=
    Ready e a 179 s ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  done n s :=
    Ready e a (match n with | .applyBoost => 166 | .suppress => 172 | .overflow => 178 | .invalidIndex => 184) s ∧
    s.regs.get .rax = addr n.status ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15

theorem below (x y : Nat) (hx : x < cap) (hy : y < cap) (f : Flags) :
    Cc.eval .b (Flags.sub .q (addr x) (addr y) f) = decide (x < y) := by
  rw [ccBelow]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,decide_eq_true_eq,BitVec.lt_def,addrNat hx,addrNat hy]

end Lantern.X86_64.BoostApplies
