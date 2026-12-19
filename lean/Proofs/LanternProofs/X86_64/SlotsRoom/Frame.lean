import LanternProofs.SlotsRoom
import LanternProofs.X86_64.SlotsRoom.Support
namespace Lantern.X86_64.SlotsRoom

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.SlotsRoom Lantern.Contract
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
    s.regs.get .rdi = addr (a.state) ∧
    s.regs.get .rsi = addr (a.slot) ∧
    s.regs.get .rdx = addr (a.scratch) ∧
    s.regs.get .rcx = addr (a.extra) ∧
    s.regs.get .r8 = addr (a.out) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  floorOk s :=
    Ready e a 22 s ∧
    s.regs.get .rdi = addr (a.state) ∧
    s.regs.get .r8 = addr (a.out) ∧
    s.regs.get .r10 = addr (a.table) ∧
    s.regs.get .r9 = addr (a.available) ∧
    s.regs.get .rsi = addr (a.slot) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  crossed s :=
    Ready e a 52 s ∧
    s.regs.get .rdi = addr (a.state) ∧
    s.regs.get .r8 = addr (a.out) ∧
    s.regs.get .r10 = addr (a.table) ∧
    s.regs.get .r9 = addr (a.available) ∧
    s.regs.get .r11 = addr (a.epochs) ∧
    s.regs.get .rsi = addr (a.target) ∧
    s.regs.get .rdx = addr (a.now) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  row h steps s :=
    Ready e a 73 s ∧
    s.regs.get .rdi = addr (a.state) ∧
    s.regs.get .r8 = addr (a.out) ∧
    s.regs.get .r10 = addr (a.table+h) ∧
    s.regs.get .r9 = addr (a.available) ∧
    s.regs.get .r11 = addr (a.epochs) ∧
    s.regs.get .rsi = addr (steps) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  atLimit h steps z s :=
    Ready e a 81 s ∧
    s.regs.get .rdi = addr (a.state) ∧
    s.regs.get .r8 = addr (a.out) ∧
    s.regs.get .r10 = addr (a.table+h) ∧
    s.regs.get .r9 = addr (a.available) ∧
    s.regs.get .r11 = addr (a.epochs) ∧
    s.regs.get .rsi = addr (steps) ∧
    s.regs.get .rcx = addr (z.row.field) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  atEnd h steps z s :=
    Ready e a 94 s ∧
    s.regs.get .rdi = addr (a.state) ∧
    s.regs.get .r8 = addr (a.out) ∧
    s.regs.get .r10 = addr (a.table+h) ∧
    s.regs.get .r9 = addr (a.available) ∧
    s.regs.get .r11 = addr (a.epochs) ∧
    s.regs.get .rsi = addr (steps) ∧
    s.regs.get .rcx = addr (z.row.field) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  atUsed h steps z s :=
    Ready e a 104 s ∧
    s.regs.get .rdi = addr (a.state) ∧
    s.regs.get .r8 = addr (a.out) ∧
    s.regs.get .r10 = addr (a.table+h) ∧
    s.regs.get .r9 = addr (a.available) ∧
    s.regs.get .r11 = addr (a.epochs) ∧
    s.regs.get .rsi = addr (steps) ∧
    s.regs.get .rcx = addr (z.row.field) ∧
    s.regs.get .rax = addr (z.last) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  atNeed h steps z s :=
    Ready e a 128 s ∧
    s.regs.get .rdi = addr (a.state) ∧
    s.regs.get .r8 = addr (a.out) ∧
    s.regs.get .r10 = addr (a.table+h) ∧
    s.regs.get .r9 = addr (a.available) ∧
    s.regs.get .r11 = addr (a.epochs) ∧
    s.regs.get .rsi = addr (steps) ∧
    s.regs.get .rax = addr (z.free) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  onward h s :=
    Ready e a 141 s ∧
    s.regs.get .rdi = addr (a.state) ∧
    s.regs.get .r8 = addr (a.out) ∧
    s.regs.get .r10 = addr (a.table+h) ∧
    s.regs.get .r9 = addr (a.available) ∧
    s.regs.get .r11 = addr (a.epochs) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  atTrailer h s :=
    Ready e a 150 s ∧
    s.regs.get .rdi = addr (a.state) ∧
    s.regs.get .r8 = addr (a.out) ∧
    s.regs.get .r10 = addr (a.table+h) ∧
    s.regs.get .r9 = addr (a.available) ∧
    s.regs.get .r11 = addr (a.epochs) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  scratchAt h s :=
    Ready e a 171 s ∧
    s.regs.get .rdi = addr (a.state) ∧
    s.regs.get .r8 = addr (a.out) ∧
    s.regs.get .r10 = addr (a.table+h) ∧
    s.regs.get .r9 = addr (a.available) ∧
    s.regs.get .r11 = addr (a.epochs) ∧
    s.regs.get .rax = addr (a.projected) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  epochAt h s :=
    Ready e a 191 s ∧
    s.regs.get .rdi = addr (a.state) ∧
    s.regs.get .r10 = addr (a.table+h) ∧
    s.regs.get .r11 = addr (a.epochs) ∧
    s.regs.get .r8 = addr (a.out) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  pendingAt h s :=
    Ready e a 196 s ∧
    s.regs.get .rdi = addr (a.state) ∧
    s.regs.get .r10 = addr (a.table+h) ∧
    s.regs.get .r11 = addr (a.epochs) ∧
    s.regs.get .r8 = addr (a.out) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  pending s :=
    Ready e a 205 s ∧
    s.regs.get .rdi = addr (a.state) ∧
    s.regs.get .rcx = addr (a.prev) ∧
    s.regs.get .r11 = addr (a.epochs) ∧
    s.regs.get .r8 = addr (a.out) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  scanning p n left s :=
    Ready e a 228 s ∧
    s.regs.get .r8 = addr (a.out) ∧
    s.regs.get .r11 = addr (a.epochs) ∧
    s.regs.get .rsi = addr (p) ∧
    s.regs.get .rax = addr (n) ∧
    s.regs.get .r9 = addr (left) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  probe p n left s :=
    Ready e a 233 s ∧
    s.regs.get .r8 = addr (a.out) ∧
    s.regs.get .r11 = addr (a.epochs) ∧
    s.regs.get .rsi = addr (p) ∧
    s.regs.get .rax = addr (n) ∧
    s.regs.get .r9 = addr (left) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  advance p n left amount s :=
    Ready e a 241 s ∧
    s.regs.get .r8 = addr (a.out) ∧
    s.regs.get .r11 = addr (a.epochs) ∧
    s.regs.get .rsi = addr (p) ∧
    s.regs.get .rax = addr (n+1) ∧
    s.regs.get .r9 = addr (left) ∧
    s.regs.get .rcx = addr (amount) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  publishAt s :=
    Ready e a 253 s ∧
    s.regs.get .r8 = addr (a.out) ∧
    s.regs.get .r11 = addr (a.epochs) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  failed s :=
    Ready e a 259 s ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  done n s :=
    Ready e a (if n = 0 then 258 else 264) s ∧
    s.regs.get .rax = addr n ∧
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

end Lantern.X86_64.SlotsRoom
