import LanternProofs.RISCV64.AppLineIp4.Ops

noncomputable section

namespace Lantern.Proofs.RISCV64.AppLineIp4

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.AppLineIp4
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option linter.unusedSimpArgs false
set_option maxRecDepth 110000
set_option maxHeartbeats 1800000

open lantern_store_size (cStatus returnInst retireStatus retireReturn evenMask)
open lantern_store_size (bytePermissions shift loadRoom br addi retireLoad retireAddi retireSrl)
open lantern_store_size (retireSll retireBne retireBltu retireAdd alu)

set_option maxHeartbeats 4000000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {u : SailMachine} {s : CPU} {i n k : Nat} {bs : List Byte}

abbrev Trail := List Event
abbrev Play := Runs

theorem applyStep (h : Ready e k u s) (ins : instruction)
    (even : k%2 = 0) (lim : k+4 ≤ 116) (wide : isRVC (half k) = false)
    (dec : Dec32 u k ins) (rt : Retired e.canRead u s 4 ins) (nr : isRetIns ins = false)
    (dst : Reg) (val : Addr)
    (small : dst = 5 ∨ dst = 6 ∨ dst = 7 ∨ dst = 10 ∨ dst = 28 ∨ dst = 29 ∨ dst = 13 ∨ dst = 16 ∨ dst = 12 ∨ dst = 30 ∨ dst = 31)
    (cpu : cpuStep s ins = cpuPut (cpuAdvance s 4) dst val) (d : List DataAccess)
    (obs : accesses s ins = d) (tail : Trail)
    (next : ∀ w t, Ready e (k+4) w t → t.mem = s.mem → t.reg dst = val →
      (∀ r, r ≠ dst → t.reg r = s.reg r) → Play e m a w t tail) :
    Play e m a u s (⟨pcAt e k,e.cpu.reg 2,d,none⟩::tail) := by
  obtain ⟨w,frag,rdy⟩ := setReg h even lim ins wide dec rt nr dst val small cpu
    (ev := ⟨pcAt e k,e.cpu.reg 2,d,none⟩) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,obs,rfl⟩)
  have nz : dst ≠ 0 := by rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  exact frag.pre (next _ _ rdy (by rw [cpuPut_mem];rfl) (putSelf _ _ _ _ nz) (fun r => putOther _ _ _ r _))

structure Core (e : Env) (a : Args) (k i n : Nat) (u : SailMachine)  (s : CPU) : Prop where
  pc : Ready e k u s
  ptr : s.reg 10 = addr a.value
  line : s.reg 11 = addr a.line
  ten : s.reg 6 = addr 10
  used : s.reg 7 = addr (a.used+n)
  pos : s.reg 28 = addr i
  four : s.reg 12 = addr 4
  limit : s.reg 13 = addr 512

def lastLog (e : Env) (a : Args) : Trail :=
  [⟨pcAt e 104,e.cpu.reg 2,[⟨true,addr a.line,8⟩],none⟩,quiet e 108,quiet e 112]

def divLog (e : Env) : Nat → Trail → Trail
  | 0,tail => tail
  | k+1,tail => quiet e 44 :: quiet e 48 :: quiet e 52 :: quiet e 56 :: quiet e 60 :: quiet e 64 :: quiet e 68 :: quiet e 72 :: divLog e k tail

def sendLog (e : Env) (a : Args) : Nat → Nat → Trail → Trail
  | _,0,tail => quiet e 100 :: tail
  | n,k+1,tail =>
      quiet e 76 :: (if a.used+n < 512 then quiet e 80 :: ⟨pcAt e 84,e.cpu.reg 2,[⟨true,addr (dst a+n),1⟩],none⟩ :: quiet e 88 :: quiet e 92 :: quiet e 96 :: sendLog e a (n+1) k tail else lastLog e a)

def beginLog (e : Env) (a : Args) (i : Nat) (tail : Trail) : Trail :=
  quiet e 20 :: ⟨pcAt e 24,e.cpu.reg 2,[⟨false,addr (a.value + i),1⟩],none⟩ :: quiet e 28 :: quiet e 32 :: quiet e 36 :: (if i+1 = 4 then tail else quiet e 40 :: tail)

def groupLog (e : Env) (a : Args) : Nat → Nat → Nat → Trail
  | _,_,0 => lastLog e a
  | i,n,k+1 =>
      beginLog e a i (divLog e (digits a.ip[i]!.toNat).length
        (sendLog e a n (part a.ip i).length (groupLog e a (i+1) (n+(part a.ip i).length) k)))

def trace (e : Env) (a : Args) : Trail :=
  ⟨pcAt e 0,e.cpu.reg 2,[⟨false,addr a.line,8⟩],none⟩ :: quiet e 4 :: quiet e 8 :: quiet e 12 :: quiet e 16 :: groupLog e a 0 0 4

end Lantern.Proofs.RISCV64.AppLineIp4
