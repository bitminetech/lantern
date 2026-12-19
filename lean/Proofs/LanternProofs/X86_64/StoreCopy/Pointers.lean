import LanternProofs.StoreResizeSchedule
import LanternProofs.X86_64.StoreCopy.Logs

namespace Lantern.Proofs.X86_64.StoreCopy

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.StoreCopy
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.StoreCopy
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.StoreSize (nodeStride)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}

variable {path : Tape}

def endOf : Site → Nat
  | .fixed => 117
  | .nodes => 173
  | .votes => 205

structure Pointers (s : Cpu) (q : Lantern.Proofs.StoreCopy.Region) (n : Nat) : Prop where
  src : s.regs.get .rsi = addr (q.src+n)
  dst : s.regs.get .rdi = addr (q.dst+n)
  len : s.regs.get .rcx = addr (q.len-n)

structure Keeps (s t : Cpu) : Prop where
  zr8 : t.regs.get .r8 = s.regs.get .r8
  zr9 : t.regs.get .r9 = s.regs.get .r9
  zr10 : t.regs.get .r10 = s.regs.get .r10
  zr11 : t.regs.get .r11 = s.regs.get .r11

theorem Keeps.refl : Keeps s s := ⟨rfl,rfl,rfl,rfl⟩

theorem Keeps.trans (x : Keeps s t) {f : Cpu} (y : Keeps t f) : Keeps s f :=
  ⟨y.zr8.trans x.zr8,
   y.zr9.trans x.zr9,
   y.zr10.trans x.zr10,
   y.zr11.trans x.zr11⟩

end Lantern.Proofs.X86_64.StoreCopy
