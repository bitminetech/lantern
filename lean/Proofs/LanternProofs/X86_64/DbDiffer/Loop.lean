import LanternProofs.X86_64.DbDiffer.Round

namespace Lantern.X86_64.DbDiffer

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.DbDiffer Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.X86_64.lantern_node_size (shift shlStep shrStep)

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s : Cpu}

def scan (e : Env) (a : Args) : Nat → Nat → Log
  | _,0 => resultLog e
  | i,n+1 => roundLog e a i (scan e a (i+1) n)

def items (e : Env) (a : Args) : Nat → Nat → List DataAccess
  | _,0 => exitData e a
  | i,n+1 => roundData a i (items e a (i+1) n)

theorem loop (he : Entry m a) (ha : admitted e m a) (n i : Nat) (rem : i+n = a.stop)
    (v : BitVec 64) (good : Good m a i v)
    (h : At e s (if i < a.stop then 36 else 67) e.cpu.mem)
    (state : s.regs.get .rsi = addr a.state)
    (base : s.regs.get .rdi = addr a.base)
    (common : s.regs.get .r8 = addr a.common)
    (size : s.regs.get .r9 = addr a.size)
    (ix : s.regs.get .rdx = addr (i))
    (lim : s.regs.get .r10 = addr (a.start+8))
    (acc : s.regs.get .rax = v) :
    Runs e a s (ref m a) (scan e a i n) (items e a i n) := by
  induction n generalizing s i v with
  | zero =>
    have eq : i = a.stop := by omega
    subst i
    rw [ite_eq_right (Nat.lt_irrefl _)] at h
    exact publishFlag he ha h v acc good.finish
  | succ n ih =>
    have hi : i < a.stop := by omega
    rw [ite_eq_left hi] at h
    rw [scan,items]
    refine round he ha i hi v h state base common size ix lim acc _ _ ?_
    intro t ht st b cm sz index tail value
    exact ih (i+1) (by omega) _ (good.step hi) ht st b cm sz index tail value

end Lantern.X86_64.DbDiffer
