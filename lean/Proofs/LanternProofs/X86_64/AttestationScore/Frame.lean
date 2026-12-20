import LanternProofs.AttestationScore.Frame
import LanternProofs.X86_64.AttestationScore.Support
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

def backend (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Backend Cpu where
  mem := fun s => s.mem.read
  segment := Prefix e m a
  chain := fun x y => x.join y
  start s :=
    Ready e a 0 s ∧
    s.regs.get .rdi = addr (a.store) ∧
    s.regs.get .rsi = addr (a.query) ∧
    s.regs.get .rdx = addr (a.out) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  initRows s :=
    Ready e a 20 s ∧
    s.regs.get .rdi = addr (a.store) ∧
    s.regs.get .rsi = addr (a.query) ∧
    s.regs.get .rdx = addr (a.out) ∧
    s.regs.get .r8 = addr (base a) ∧
    s.regs.get .r9 = addr (targetSlot m a) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  initSum s :=
    Ready e a 40 s ∧
    s.regs.get .rsi = addr (a.query) ∧
    s.regs.get .rdx = addr (a.out) ∧
    s.regs.get .rcx = addr (member a 0) ∧
    s.regs.get .r8 = addr (base a) ∧
    s.regs.get .r9 = addr (targetSlot m a) ∧
    s.regs.get .r10 = addr (packed a.validators 0) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  vtest i n w s :=
    Ready e a 46 s ∧
    s.regs.get .rsi = addr (a.query) ∧
    s.regs.get .rdx = addr (a.out) ∧
    s.regs.get .rcx = addr (member a i) ∧
    s.regs.get .r8 = addr (base a) ∧
    s.regs.get .r9 = addr (targetSlot m a) ∧
    s.regs.get .r10 = addr (packed n w) ∧
    s.regs.get .r11 = addr (subtotal w) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  select i n w s :=
    Ready e a 56 s ∧
    s.regs.get .rsi = addr (a.query) ∧
    s.regs.get .rdx = addr (a.out) ∧
    s.regs.get .rcx = addr (member a i) ∧
    s.regs.get .r8 = addr (base a) ∧
    s.regs.get .r9 = addr (targetSlot m a) ∧
    s.regs.get .r10 = addr (packed (n+1) w) ∧
    s.regs.get .r11 = addr (subtotal w) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  latestTest i n w s :=
    Ready e a 74 s ∧
    s.regs.get .rsi = addr (a.query) ∧
    s.regs.get .rdx = addr (a.out) ∧
    s.regs.get .rcx = addr (member a i) ∧
    s.regs.get .r8 = addr (base a) ∧
    s.regs.get .r9 = addr (targetSlot m a) ∧
    s.regs.get .r10 = addr (packed (n+1) w) ∧
    s.regs.get .r11 = addr (subtotal w) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  modeTest i n w j s :=
    Ready e a 88 s ∧
    s.regs.get .rsi = addr (a.query) ∧
    s.regs.get .rdx = addr (a.out) ∧
    s.regs.get .rcx = addr (member a i) ∧
    s.regs.get .r8 = addr (base a) ∧
    s.regs.get .r9 = addr (targetSlot m a) ∧
    s.regs.get .r10 = addr (packed (n+1) w) ∧
    s.regs.get .r11 = addr (subtotal w) ∧
    s.regs.get .rax = addr (j) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  parentTest i n w j s :=
    Ready e a 108 s ∧
    s.regs.get .rsi = addr (a.query) ∧
    s.regs.get .rdx = addr (a.out) ∧
    s.regs.get .rcx = addr (member a i) ∧
    s.regs.get .r8 = addr (base a) ∧
    s.regs.get .r9 = addr (targetSlot m a) ∧
    s.regs.get .r10 = addr (packed (n+1) w) ∧
    s.regs.get .r11 = addr (subtotal w) ∧
    s.regs.get .rax = addr (node a j) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  parentStatus i n w j y s :=
    Ready e a 121 s ∧
    s.regs.get .rsi = addr (a.query) ∧
    s.regs.get .rdx = addr (a.out) ∧
    s.regs.get .rcx = addr (member a i) ∧
    s.regs.get .r8 = addr (base a) ∧
    s.regs.get .r9 = addr (targetSlot m a) ∧
    s.regs.get .r10 = addr (packed (n+1) w) ∧
    s.regs.get .r11 = addr (subtotal w) ∧
    s.regs.get .rax = addr (node a j) ∧
    s.regs.get .rdi = addr (y) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  slotTest i n w j s :=
    Ready e a 144 s ∧
    s.regs.get .rsi = addr (a.query) ∧
    s.regs.get .rdx = addr (a.out) ∧
    s.regs.get .rcx = addr (member a i) ∧
    s.regs.get .r8 = addr (base a) ∧
    s.regs.get .r9 = addr (targetSlot m a) ∧
    s.regs.get .r10 = addr (packed (n+1) w) ∧
    s.regs.get .r11 = addr (subtotal w) ∧
    s.regs.get .rax = addr (node a j) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  bitTest i n w j s :=
    Ready e a 153 s ∧
    s.regs.get .rsi = addr (a.query) ∧
    s.regs.get .rdx = addr (a.out) ∧
    s.regs.get .rcx = addr (member a i) ∧
    s.regs.get .r8 = addr (base a) ∧
    s.regs.get .r9 = addr (targetSlot m a) ∧
    s.regs.get .r10 = addr (packed (n+1) w) ∧
    s.regs.get .r11 = addr (subtotal w) ∧
    s.regs.get .rax = addr (node a j) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  fullTest i n w j s :=
    Ready e a 167 s ∧
    s.regs.get .rsi = addr (a.query) ∧
    s.regs.get .rdx = addr (a.out) ∧
    s.regs.get .rcx = addr (member a i) ∧
    s.regs.get .r8 = addr (base a) ∧
    s.regs.get .r9 = addr (targetSlot m a) ∧
    s.regs.get .r10 = addr (packed (n+1) w) ∧
    s.regs.get .r11 = addr (subtotal w) ∧
    s.regs.get .rax = addr (node a j) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  setFull i n w j s :=
    Ready e a 180 s ∧
    s.regs.get .rsi = addr (a.query) ∧
    s.regs.get .rdx = addr (a.out) ∧
    s.regs.get .rcx = addr (member a i) ∧
    s.regs.get .r8 = addr (base a) ∧
    s.regs.get .r9 = addr (targetSlot m a) ∧
    s.regs.get .r10 = addr (packed (n+1) w) ∧
    s.regs.get .r11 = addr (subtotal w) ∧
    s.regs.get .rax = addr (node a j) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  setEmpty i n w j s :=
    Ready e a 187 s ∧
    s.regs.get .rsi = addr (a.query) ∧
    s.regs.get .rdx = addr (a.out) ∧
    s.regs.get .rcx = addr (member a i) ∧
    s.regs.get .r8 = addr (base a) ∧
    s.regs.get .r9 = addr (targetSlot m a) ∧
    s.regs.get .r10 = addr (packed (n+1) w) ∧
    s.regs.get .r11 = addr (subtotal w) ∧
    s.regs.get .rax = addr (node a j) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  setPending i n w j s :=
    Ready e a 194 s ∧
    s.regs.get .rsi = addr (a.query) ∧
    s.regs.get .rdx = addr (a.out) ∧
    s.regs.get .rcx = addr (member a i) ∧
    s.regs.get .r8 = addr (base a) ∧
    s.regs.get .r9 = addr (targetSlot m a) ∧
    s.regs.get .r10 = addr (packed (n+1) w) ∧
    s.regs.get .r11 = addr (subtotal w) ∧
    s.regs.get .rax = addr (node a j) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  walkTest i n w j p s :=
    Ready e a 199 s ∧
    s.regs.get .rsi = addr (a.query) ∧
    s.regs.get .rdx = addr (a.out) ∧
    s.regs.get .rcx = addr (member a i) ∧
    s.regs.get .r8 = addr (base a) ∧
    s.regs.get .r9 = addr (targetSlot m a) ∧
    s.regs.get .r10 = addr (packed (n+1) w) ∧
    s.regs.get .r11 = addr (subtotal w) ∧
    s.regs.get .rax = addr (node a j) ∧
    s.regs.get .rdi = addr (p) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  stepUp i n w j s :=
    Ready e a 205 s ∧
    s.regs.get .rsi = addr (a.query) ∧
    s.regs.get .rdx = addr (a.out) ∧
    s.regs.get .rcx = addr (member a i) ∧
    s.regs.get .r8 = addr (base a) ∧
    s.regs.get .r9 = addr (targetSlot m a) ∧
    s.regs.get .r10 = addr (packed (n+1) w) ∧
    s.regs.get .r11 = addr (subtotal w) ∧
    s.regs.get .rax = addr (node a j) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  follow i n w j p s :=
    Ready e a 222 s ∧
    s.regs.get .rsi = addr (a.query) ∧
    s.regs.get .rdx = addr (a.out) ∧
    s.regs.get .rcx = addr (member a i) ∧
    s.regs.get .r8 = addr (base a) ∧
    s.regs.get .r9 = addr (targetSlot m a) ∧
    s.regs.get .r10 = addr (packed (n+1) w) ∧
    s.regs.get .r11 = addr (subtotal w) ∧
    s.regs.get .rax = addr (j) ∧
    s.regs.get .rdi = addr (p) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  sameRoot i n w j p s :=
    Ready e a 234 s ∧
    s.regs.get .rsi = addr (a.query) ∧
    s.regs.get .rdx = addr (a.out) ∧
    s.regs.get .rcx = addr (member a i) ∧
    s.regs.get .r8 = addr (base a) ∧
    s.regs.get .r9 = addr (targetSlot m a) ∧
    s.regs.get .r10 = addr (packed (n+1) w) ∧
    s.regs.get .r11 = addr (subtotal w) ∧
    s.regs.get .rax = addr (node a j) ∧
    s.regs.get .rdi = addr (p) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  pendingTest i n w p s :=
    Ready e a 242 s ∧
    s.regs.get .rsi = addr (a.query) ∧
    s.regs.get .rdx = addr (a.out) ∧
    s.regs.get .rcx = addr (member a i) ∧
    s.regs.get .r8 = addr (base a) ∧
    s.regs.get .r9 = addr (targetSlot m a) ∧
    s.regs.get .r10 = addr (packed (n+1) w) ∧
    s.regs.get .r11 = addr (subtotal w) ∧
    s.regs.get .rdi = addr (p) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  matchStatus i n w p s :=
    Ready e a 252 s ∧
    s.regs.get .rsi = addr (a.query) ∧
    s.regs.get .rdx = addr (a.out) ∧
    s.regs.get .rcx = addr (member a i) ∧
    s.regs.get .r8 = addr (base a) ∧
    s.regs.get .r9 = addr (targetSlot m a) ∧
    s.regs.get .r10 = addr (packed (n+1) w) ∧
    s.regs.get .r11 = addr (subtotal w) ∧
    s.regs.get .rax = addr (selector m a) ∧
    s.regs.get .rdi = addr (p) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  addWeight i n w s :=
    Ready e a 257 s ∧
    s.regs.get .rsi = addr (a.query) ∧
    s.regs.get .rdx = addr (a.out) ∧
    s.regs.get .rcx = addr (member a i) ∧
    s.regs.get .r8 = addr (base a) ∧
    s.regs.get .r9 = addr (targetSlot m a) ∧
    s.regs.get .r10 = addr (packed (n+1) w) ∧
    s.regs.get .r11 = addr (subtotal w) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  carry i n w s :=
    Ready e a 266 s ∧
    s.regs.get .rsi = addr (a.query) ∧
    s.regs.get .rdx = addr (a.out) ∧
    s.regs.get .rcx = addr (member a i) ∧
    s.regs.get .r8 = addr (base a) ∧
    s.regs.get .r9 = addr (targetSlot m a) ∧
    s.regs.get .r10 = addr (packed (n+1) w) ∧
    s.regs.get .r11 = addr (subtotal (w + balance m a i)) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  nextV i n w s :=
    Ready e a 270 s ∧
    s.regs.get .rsi = addr (a.query) ∧
    s.regs.get .rdx = addr (a.out) ∧
    s.regs.get .rcx = addr (member a i) ∧
    s.regs.get .r8 = addr (base a) ∧
    s.regs.get .r9 = addr (targetSlot m a) ∧
    s.regs.get .r10 = addr (packed (n+1) w) ∧
    s.regs.get .r11 = addr (subtotal w) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  finalTest w s :=
    Ready e a 283 s ∧
    s.regs.get .rdx = addr (a.out) ∧
    s.regs.get .r10 = addr (packed 0 w) ∧
    s.regs.get .r11 = addr (subtotal w) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  publish w s :=
    Ready e a 288 s ∧
    s.regs.get .rdx = addr (a.out) ∧
    s.regs.get .r11 = addr (w) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  overflow s :=
    Ready e a 294 s ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  unknown s :=
    Ready e a 300 s ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  done n s :=
    Ready e a (match n with | .ok _ => 293 | .overflow => 299 | .unknown => 305) s ∧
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

end Lantern.X86_64.AttestationScore
