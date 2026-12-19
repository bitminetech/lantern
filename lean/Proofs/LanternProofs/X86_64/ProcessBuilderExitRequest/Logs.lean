import LanternProofs.ProcessBuilderExitRequest.Stored
import LanternProofs.X86_64.ProcessBuilderExitRequest.Init
import LanternProofs.X86_64.ProcessBuilderExitRequest.Search
import LanternProofs.X86_64.ProcessBuilderExitRequest.BeginKey
import LanternProofs.X86_64.ProcessBuilderExitRequest.KeyAt
import LanternProofs.X86_64.ProcessBuilderExitRequest.KeyNext
import LanternProofs.X86_64.ProcessBuilderExitRequest.Hit
import LanternProofs.X86_64.ProcessBuilderExitRequest.Advance
import LanternProofs.X86_64.ProcessBuilderExitRequest.CheckDeposit
import LanternProofs.X86_64.ProcessBuilderExitRequest.CheckExit
import LanternProofs.X86_64.ProcessBuilderExitRequest.BeginAddress
import LanternProofs.X86_64.ProcessBuilderExitRequest.AddressAt
import LanternProofs.X86_64.ProcessBuilderExitRequest.AddressNext
import LanternProofs.X86_64.ProcessBuilderExitRequest.BeginQueue
import LanternProofs.X86_64.ProcessBuilderExitRequest.Queue
import LanternProofs.X86_64.ProcessBuilderExitRequest.Owner
import LanternProofs.X86_64.ProcessBuilderExitRequest.Credit
import LanternProofs.X86_64.ProcessBuilderExitRequest.Bump
import LanternProofs.X86_64.ProcessBuilderExitRequest.BeginPay
import LanternProofs.X86_64.ProcessBuilderExitRequest.PayOwner
import LanternProofs.X86_64.ProcessBuilderExitRequest.PayCredit
import LanternProofs.X86_64.ProcessBuilderExitRequest.PayBump
import LanternProofs.X86_64.ProcessBuilderExitRequest.Balance
import LanternProofs.X86_64.ProcessBuilderExitRequest.EpochAt
import LanternProofs.X86_64.ProcessBuilderExitRequest.Write
import LanternProofs.X86_64.ProcessBuilderExitRequest.Valid
import LanternProofs.X86_64.ProcessBuilderExitRequest.Invalid
namespace Lantern.Proofs.X86_64.ProcessBuilderExitRequest

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ProcessBuilderExitRequest
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ProcessBuilderExitRequest
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


variable {path : Tape} {pos acc : Nat}

def blockLog (e : Env) (a : Args) : Block → Log
  | .init => initLog e a
  | .search idx => searchLog e a idx
  | .beginKey idx => beginkeyLog e a idx
  | .keyAt idx k => keyatLog e a idx k
  | .keyNext idx k => keynextLog e a idx k
  | .hit idx => hitLog e a idx
  | .advance idx => advanceLog e a idx
  | .checkDeposit idx => checkdepositLog e a idx
  | .checkExit idx => checkexitLog e a idx
  | .beginAddress idx => beginaddressLog e a idx
  | .addressAt idx k => addressatLog e a idx k
  | .addressNext idx k => addressnextLog e a idx k
  | .beginQueue idx => beginqueueLog e a idx
  | .queue idx pos acc => queueLog e a idx pos acc
  | .owner false idx pos acc => ownerLog e a idx pos acc
  | .credit false idx pos acc => creditLog e a idx pos acc
  | .bump false idx pos acc => bumpLog e a idx pos acc
  | .beginPay idx acc => beginpayLog e a idx acc
  | .owner true idx pos acc => payownerLog e a idx pos acc
  | .credit true idx pos acc => paycreditLog e a idx pos acc
  | .bump true idx pos acc => paybumpLog e a idx pos acc
  | .balance idx acc => balanceLog e a idx acc
  | .epochAt idx => epochatLog e a idx
  | .write idx => writeLog e a idx ++ validLog e a
  | .valid => validLog e a
  | .invalid => invalidLog e a
  | .done _ => []

def eventsLog (e : Env) (a : Args) (path : Tape) := path.flatMap (blockLog e a)

def blockData (e : Env) (a : Args) : Block → List DataAccess
  | .init => initData e a
  | .search idx => searchData e a idx
  | .beginKey idx => beginkeyData e a idx
  | .keyAt idx k => keyatData e a idx k
  | .keyNext idx k => keynextData e a idx k
  | .hit idx => hitData e a idx
  | .advance idx => advanceData e a idx
  | .checkDeposit idx => checkdepositData e a idx
  | .checkExit idx => checkexitData e a idx
  | .beginAddress idx => beginaddressData e a idx
  | .addressAt idx k => addressatData e a idx k
  | .addressNext idx k => addressnextData e a idx k
  | .beginQueue idx => beginqueueData e a idx
  | .queue idx pos acc => queueData e a idx pos acc
  | .owner false idx pos acc => ownerData e a idx pos acc
  | .credit false idx pos acc => creditData e a idx pos acc
  | .bump false idx pos acc => bumpData e a idx pos acc
  | .beginPay idx acc => beginpayData e a idx acc
  | .owner true idx pos acc => payownerData e a idx pos acc
  | .credit true idx pos acc => paycreditData e a idx pos acc
  | .bump true idx pos acc => paybumpData e a idx pos acc
  | .balance idx acc => balanceData e a idx acc
  | .epochAt idx => epochatData e a idx
  | .write idx => writeData e a idx ++ validData e a
  | .valid => validData e a
  | .invalid => invalidData e a
  | .done _ => []

def eventsData (e : Env) (a : Args) (path : Tape) := path.flatMap (blockData e a)

def returnAt : Outcome → Nat
  | .overflow => 245
  | _ => 234

theorem blockBound (e : Env) (a : Args) (x : Block) : (blockLog e a x).length ≤ 9 := by
  cases x <;> first | exact of_decide_eq_true rfl | (rename_i pay _ _ _;cases pay <;> exact of_decide_eq_true rfl)

theorem eventBound (e : Env) (a : Args) (l : Tape) : (eventsLog e a l).length ≤ 9*l.length := by
  induction l with
  | nil => simp [eventsLog]
  | cons x l ih =>
    change (blockLog e a x ++ eventsLog e a l).length ≤ _
    rw [List.length_append,List.length_cons]
    have := blockBound e a x
    omega

def Here (e : Env) (m : Reference.Memory) (a : Args) (s : Cpu) : Block → Prop
  | .init =>
      Ready e a s 0 ∧
      s.mem.read = m ∧
      s.regs.get .rdi = addr (a.state) ∧
      s.regs.get .rsi = addr (a.request) ∧
      s.regs.get .rdx = addr (a.config) ∧
      s.regs.get .r8 = addr (a.out)
  | .search idx =>
      Ready e a s 20 ∧
      s.mem.read = m ∧
      s.regs.get .rdi = addr (a.state) ∧
      s.regs.get .rsi = addr (a.request) ∧
      s.regs.get .rdx = addr (a.config) ∧
      s.regs.get .rcx = addr (a.size - idx) ∧
      s.regs.get .r8 = addr (a.out) ∧
      s.regs.get .r9 = addr (record a idx) ∧
      s.regs.get .r10 = addr (idx)
  | .beginKey idx =>
      Ready e a s 29 ∧
      s.mem.read = m ∧
      s.regs.get .rdi = addr (a.state) ∧
      s.regs.get .rsi = addr (a.request) ∧
      s.regs.get .rdx = addr (a.config) ∧
      s.regs.get .rcx = addr (a.size - idx) ∧
      s.regs.get .r8 = addr (a.out) ∧
      s.regs.get .r9 = addr (record a idx) ∧
      s.regs.get .r10 = addr (idx)
  | .keyAt idx k =>
      Ready e a s 32 ∧
      s.mem.read = m ∧
      s.regs.get .rdi = addr (a.state) ∧
      s.regs.get .rsi = addr (a.request) ∧
      s.regs.get .rdx = addr (a.config) ∧
      s.regs.get .rcx = addr (a.size - idx) ∧
      s.regs.get .r8 = addr (a.out) ∧
      s.regs.get .r9 = addr (record a idx) ∧
      s.regs.get .r10 = addr (idx) ∧
      s.regs.get .r11 = addr (k)
  | .keyNext idx k =>
      Ready e a s 43 ∧
      s.mem.read = m ∧
      s.regs.get .rdi = addr (a.state) ∧
      s.regs.get .rsi = addr (a.request) ∧
      s.regs.get .rdx = addr (a.config) ∧
      s.regs.get .rcx = addr (a.size - idx) ∧
      s.regs.get .r8 = addr (a.out) ∧
      s.regs.get .r9 = addr (record a idx) ∧
      s.regs.get .r10 = addr (idx) ∧
      s.regs.get .r11 = addr (k)
  | .hit idx =>
      Ready e a s 53 ∧
      s.mem.read = m ∧
      s.regs.get .rdi = addr (a.state) ∧
      s.regs.get .rsi = addr (a.request) ∧
      s.regs.get .rdx = addr (a.config) ∧
      s.regs.get .rcx = addr (a.size - idx) ∧
      s.regs.get .r8 = addr (a.out) ∧
      s.regs.get .r9 = addr (record a idx) ∧
      s.regs.get .r10 = addr (idx)
  | .advance idx =>
      Ready e a s 55 ∧
      s.mem.read = m ∧
      s.regs.get .rdi = addr (a.state) ∧
      s.regs.get .rsi = addr (a.request) ∧
      s.regs.get .rdx = addr (a.config) ∧
      s.regs.get .rcx = addr (a.size - idx) ∧
      s.regs.get .r8 = addr (a.out) ∧
      s.regs.get .r9 = addr (record a idx) ∧
      s.regs.get .r10 = addr (idx)
  | .checkDeposit idx =>
      Ready e a s 69 ∧
      s.mem.read = m ∧
      s.regs.get .rdi = addr (a.state) ∧
      s.regs.get .rsi = addr (a.request) ∧
      s.regs.get .rdx = addr (a.config) ∧
      s.regs.get .r8 = addr (a.out) ∧
      s.regs.get .r9 = addr (record a idx) ∧
      s.regs.get .r10 = addr (idx)
  | .checkExit idx =>
      Ready e a s 86 ∧
      s.mem.read = m ∧
      s.regs.get .rdi = addr (a.state) ∧
      s.regs.get .rsi = addr (a.request) ∧
      s.regs.get .rdx = addr (a.config) ∧
      s.regs.get .r8 = addr (a.out) ∧
      s.regs.get .r9 = addr (record a idx) ∧
      s.regs.get .r10 = addr (idx)
  | .beginAddress idx =>
      Ready e a s 97 ∧
      s.mem.read = m ∧
      s.regs.get .rdi = addr (a.state) ∧
      s.regs.get .rsi = addr (a.request) ∧
      s.regs.get .rdx = addr (a.config) ∧
      s.regs.get .r8 = addr (a.out) ∧
      s.regs.get .r9 = addr (record a idx) ∧
      s.regs.get .r10 = addr (idx)
  | .addressAt idx k =>
      Ready e a s 100 ∧
      s.mem.read = m ∧
      s.regs.get .rdi = addr (a.state) ∧
      s.regs.get .rsi = addr (a.request) ∧
      s.regs.get .rdx = addr (a.config) ∧
      s.regs.get .r8 = addr (a.out) ∧
      s.regs.get .r9 = addr (record a idx) ∧
      s.regs.get .r10 = addr (idx) ∧
      s.regs.get .r11 = addr (k)
  | .addressNext idx k =>
      Ready e a s 112 ∧
      s.mem.read = m ∧
      s.regs.get .rdi = addr (a.state) ∧
      s.regs.get .rsi = addr (a.request) ∧
      s.regs.get .rdx = addr (a.config) ∧
      s.regs.get .r8 = addr (a.out) ∧
      s.regs.get .r9 = addr (record a idx) ∧
      s.regs.get .r10 = addr (idx) ∧
      s.regs.get .r11 = addr (k)
  | .beginQueue idx =>
      Ready e a s 122 ∧
      s.mem.read = m ∧
      s.regs.get .rdi = addr (a.state) ∧
      s.regs.get .rdx = addr (a.config) ∧
      s.regs.get .r8 = addr (a.out) ∧
      s.regs.get .r9 = addr (record a idx) ∧
      s.regs.get .r10 = addr (idx)
  | .queue idx pos acc =>
      Ready e a s 142 ∧
      s.mem.read = m ∧
      s.regs.get .rdi = addr (a.state) ∧
      s.regs.get .rsi = addr (a.state+a.start+40*pos) ∧
      s.regs.get .rdx = addr (a.config) ∧
      s.regs.get .rcx = addr (a.count-pos) ∧
      s.regs.get .r8 = addr (a.out) ∧
      s.regs.get .r9 = addr (record a idx) ∧
      s.regs.get .r10 = addr (idx) ∧
      s.regs.get .r11 = addr (acc)
  | .owner false idx pos acc =>
      Ready e a s 147 ∧
      s.mem.read = m ∧
      s.regs.get .rdi = addr (a.state) ∧
      s.regs.get .rsi = addr (a.state+a.start+40*pos) ∧
      s.regs.get .rdx = addr (a.config) ∧
      s.regs.get .rcx = addr (a.count-pos) ∧
      s.regs.get .r8 = addr (a.out) ∧
      s.regs.get .r9 = addr (record a idx) ∧
      s.regs.get .r10 = addr (idx) ∧
      s.regs.get .r11 = addr (acc)
  | .credit false idx pos acc =>
      Ready e a s 153 ∧
      s.mem.read = m ∧
      s.regs.get .rdi = addr (a.state) ∧
      s.regs.get .rsi = addr (a.state+a.start+40*pos) ∧
      s.regs.get .rdx = addr (a.config) ∧
      s.regs.get .rcx = addr (a.count-pos) ∧
      s.regs.get .r8 = addr (a.out) ∧
      s.regs.get .r9 = addr (record a idx) ∧
      s.regs.get .r10 = addr (idx) ∧
      s.regs.get .r11 = addr (acc)
  | .bump false idx pos acc =>
      Ready e a s 159 ∧
      s.mem.read = m ∧
      s.regs.get .rdi = addr (a.state) ∧
      s.regs.get .rsi = addr (a.state+a.start+40*pos) ∧
      s.regs.get .rdx = addr (a.config) ∧
      s.regs.get .rcx = addr (a.count-pos) ∧
      s.regs.get .r8 = addr (a.out) ∧
      s.regs.get .r9 = addr (record a idx) ∧
      s.regs.get .r10 = addr (idx) ∧
      s.regs.get .r11 = addr (acc)
  | .beginPay idx acc =>
      Ready e a s 169 ∧
      s.mem.read = m ∧
      s.regs.get .rdi = addr (a.state) ∧
      s.regs.get .rdx = addr (a.config) ∧
      s.regs.get .r8 = addr (a.out) ∧
      s.regs.get .r9 = addr (record a idx) ∧
      s.regs.get .r10 = addr (idx) ∧
      s.regs.get .r11 = addr (acc)
  | .owner true idx pos acc =>
      Ready e a s 181 ∧
      s.mem.read = m ∧
      s.regs.get .rdi = addr (a.state) ∧
      s.regs.get .rsi = addr (payBase a+56*pos) ∧
      s.regs.get .rdx = addr (a.config) ∧
      s.regs.get .rcx = addr (length a-pos) ∧
      s.regs.get .r8 = addr (a.out) ∧
      s.regs.get .r9 = addr (record a idx) ∧
      s.regs.get .r10 = addr (idx) ∧
      s.regs.get .r11 = addr (acc)
  | .credit true idx pos acc =>
      Ready e a s 187 ∧
      s.mem.read = m ∧
      s.regs.get .rdi = addr (a.state) ∧
      s.regs.get .rsi = addr (payBase a+56*pos) ∧
      s.regs.get .rdx = addr (a.config) ∧
      s.regs.get .rcx = addr (length a-pos) ∧
      s.regs.get .r8 = addr (a.out) ∧
      s.regs.get .r9 = addr (record a idx) ∧
      s.regs.get .r10 = addr (idx) ∧
      s.regs.get .r11 = addr (acc)
  | .bump true idx pos acc =>
      Ready e a s 193 ∧
      s.mem.read = m ∧
      s.regs.get .rdi = addr (a.state) ∧
      s.regs.get .rsi = addr (payBase a+56*pos) ∧
      s.regs.get .rdx = addr (a.config) ∧
      s.regs.get .rcx = addr (length a-pos) ∧
      s.regs.get .r8 = addr (a.out) ∧
      s.regs.get .r9 = addr (record a idx) ∧
      s.regs.get .r10 = addr (idx) ∧
      s.regs.get .r11 = addr (acc)
  | .balance idx acc =>
      Ready e a s 203 ∧
      s.mem.read = m ∧
      s.regs.get .rdi = addr (a.state) ∧
      s.regs.get .rdx = addr (a.config) ∧
      s.regs.get .r8 = addr (a.out) ∧
      s.regs.get .r9 = addr (record a idx) ∧
      s.regs.get .r11 = addr (acc)
  | .epochAt idx =>
      Ready e a s 208 ∧
      s.mem.read = m ∧
      s.regs.get .rdi = addr (a.state) ∧
      s.regs.get .rdx = addr (a.config) ∧
      s.regs.get .r8 = addr (a.out) ∧
      s.regs.get .r9 = addr (record a idx)
  | .write idx =>
      Ready e a s 225 ∧
      s.mem.read = m ∧
      s.regs.get .r8 = addr (a.out) ∧
      s.regs.get .r9 = addr (record a idx) ∧
      s.regs.get .rax = addr (deadline a)
  | .valid =>
      Ready e a s 229 ∧
      s.mem.read = m ∧
      s.regs.get .r8 = addr (a.out)
  | .invalid =>
      Ready e a s 235 ∧
      s.mem.read = m ∧
      s.regs.get .r8 = addr (a.out)
  | .done o =>
      Ready e a s (returnAt o) ∧
      Unchanged m a s.mem.read ∧
      s.regs.get .rax = addr 0 ∧
      Stored a m s.mem.read o

end Lantern.Proofs.X86_64.ProcessBuilderExitRequest
