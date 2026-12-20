import LanternProofs.BlockRoom.Frame
import LanternProofs.X86_64.BlockRoom.Support
namespace Lantern.X86_64.BlockRoom

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.BlockRoom Lantern.Contract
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
    s.regs.get .rsi = addr (a.body) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  vote s :=
    Ready e a 7 s ∧
    s.regs.get .rdi = addr (a.state) ∧
    s.regs.get .rsi = addr (a.body) ∧
    s.regs.get .r10 = addr (a.table) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  legacy s :=
    Ready e a 64 s ∧
    s.regs.get .rdi = addr (a.state) ∧
    s.regs.get .rsi = addr (a.body) ∧
    s.regs.get .r10 = addr (a.table) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  registry s :=
    Ready e a 83 s ∧
    s.regs.get .rdi = addr (a.state) ∧
    s.regs.get .rsi = addr (a.body) ∧
    s.regs.get .r10 = addr (a.table) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  balances s :=
    Ready e a 138 s ∧
    s.regs.get .rdi = addr (a.state) ∧
    s.regs.get .rsi = addr (a.body) ∧
    s.regs.get .r10 = addr (a.table) ∧
    s.regs.get .r11 = addr (a.extra) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  phase s :=
    Ready e a 186 s ∧
    s.regs.get .rdi = addr (a.state) ∧
    s.regs.get .rsi = addr (a.body) ∧
    s.regs.get .r10 = addr (a.table) ∧
    s.regs.get .r11 = addr (a.extra) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  previousFlags s :=
    Ready e a 199 s ∧
    s.regs.get .rdi = addr (a.state) ∧
    s.regs.get .rsi = addr (a.body) ∧
    s.regs.get .r10 = addr (a.table) ∧
    s.regs.get .r11 = addr (a.extra) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  currentFlags s :=
    Ready e a 238 s ∧
    s.regs.get .rdi = addr (a.state) ∧
    s.regs.get .rsi = addr (a.body) ∧
    s.regs.get .r10 = addr (a.table) ∧
    s.regs.get .r11 = addr (a.extra) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  inactivity s :=
    Ready e a 277 s ∧
    s.regs.get .rdi = addr (a.state) ∧
    s.regs.get .rsi = addr (a.body) ∧
    s.regs.get .r10 = addr (a.table) ∧
    s.regs.get .r11 = addr (a.extra) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  execution s :=
    Ready e a 325 s ∧
    s.regs.get .rdi = addr (a.state) ∧
    s.regs.get .rsi = addr (a.body) ∧
    s.regs.get .r10 = addr (a.table) ∧
    s.regs.get .r11 = addr (a.extra) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  deposits s :=
    Ready e a 338 s ∧
    s.regs.get .rdi = addr (a.state) ∧
    s.regs.get .rsi = addr (a.body) ∧
    s.regs.get .r10 = addr (a.table) ∧
    s.regs.get .r11 = addr (a.extra) ∧
    s.regs.get .r8 = addr (a.field 56) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  withdrawals s :=
    Ready e a 413 s ∧
    s.regs.get .rdi = addr (a.state) ∧
    s.regs.get .rsi = addr (a.body) ∧
    s.regs.get .r10 = addr (a.table) ∧
    s.regs.get .r8 = addr (a.query) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  consolidations s :=
    Ready e a 469 s ∧
    s.regs.get .rdi = addr (a.state) ∧
    s.regs.get .rsi = addr (a.body) ∧
    s.regs.get .r10 = addr (a.table) ∧
    s.regs.get .r8 = addr (a.query) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  builders s :=
    Ready e a 525 s ∧
    s.regs.get .rdi = addr (a.state) ∧
    s.regs.get .rsi = addr (a.body) ∧
    s.regs.get .r10 = addr (a.table) ∧
    s.regs.get .r8 = addr (a.query) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  builderRows s :=
    Ready e a 538 s ∧
    s.regs.get .rdi = addr (a.state) ∧
    s.regs.get .rsi = addr (a.body) ∧
    s.regs.get .r10 = addr (a.table) ∧
    s.regs.get .r8 = addr (a.query) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  payments s :=
    Ready e a 594 s ∧
    s.regs.get .rdi = addr (a.state) ∧
    s.regs.get .rsi = addr (a.body) ∧
    s.regs.get .r10 = addr (a.table) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  bid s :=
    Ready e a 652 s ∧
    s.regs.get .rdi = addr (a.state) ∧
    s.regs.get .rsi = addr (a.body) ∧
    s.regs.get .r10 = addr (a.table) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  attStart s :=
    Ready e a 737 s ∧
    s.regs.get .rdi = addr (a.state) ∧
    s.regs.get .rsi = addr (a.body) ∧
    s.regs.get .r10 = addr (a.table) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  payload s :=
    Ready e a 707 s ∧
    s.regs.get .rdi = addr (a.state) ∧
    s.regs.get .r10 = addr (a.table) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  finish s :=
    Ready e a 735 s ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  succeed s :=
    Ready e a 856 s ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  failed s :=
    Ready e a 862 s ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  oldTest p n left s :=
    Ready e a 783 s ∧
    s.regs.get .rdi = addr (a.state) ∧
    s.regs.get .r10 = addr (a.table) ∧
    s.regs.get .r11 = addr (a.attBytes) ∧
    s.regs.get .rax = addr (p) ∧
    s.regs.get .r9 = addr (n) ∧
    s.regs.get .rdx = addr (left) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  oldItem p n left s :=
    Ready e a 788 s ∧
    s.regs.get .rdi = addr (a.state) ∧
    s.regs.get .r10 = addr (a.table) ∧
    s.regs.get .r11 = addr (a.attBytes) ∧
    s.regs.get .rax = addr (p) ∧
    s.regs.get .r9 = addr (n+1) ∧
    s.regs.get .rdx = addr (left) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  oldEnough left s :=
    Ready e a 803 s ∧
    s.regs.get .rdi = addr (a.state) ∧
    s.regs.get .r10 = addr (a.table) ∧
    s.regs.get .r11 = addr (a.attBytes) ∧
    s.regs.get .rdx = addr (left) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  newTest p n left s :=
    Ready e a 831 s ∧
    s.regs.get .r11 = addr (a.attBytes) ∧
    s.regs.get .rax = addr (p) ∧
    s.regs.get .r9 = addr (n) ∧
    s.regs.get .rdx = addr (left) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  newItem p n left s :=
    Ready e a 836 s ∧
    s.regs.get .r11 = addr (a.attBytes) ∧
    s.regs.get .rax = addr (p) ∧
    s.regs.get .r9 = addr (n+1) ∧
    s.regs.get .rdx = addr (left) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  newEnough left s :=
    Ready e a 851 s ∧
    s.regs.get .r11 = addr (a.attBytes) ∧
    s.regs.get .rdx = addr (left) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  curStart s :=
    Ready e a 808 s ∧
    s.regs.get .rdi = addr (a.state) ∧
    s.regs.get .r10 = addr (a.table) ∧
    s.regs.get .r11 = addr (a.attBytes) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  done n s :=
    Ready e a (if n = 0 then 861 else 867) s ∧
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

end Lantern.X86_64.BlockRoom
