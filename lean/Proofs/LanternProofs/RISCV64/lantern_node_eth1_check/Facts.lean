import LanternProofs.RISCV64.lantern_node_eth1_check.Steps
import LanternReference.SaturatingSub

namespace Lantern.Proofs.RISCV64.lantern_node_eth1_check

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodeEth1Check
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

structure Match (e : Env) (a : Args) : Prop where
  size : e.textBytes = fetchBytes a.preset a.fork
  entryOffset : e.entryOffset = 0
  view : e.view = StateAgrees e.canRead e.sail e.cpu
  board : e.board = ScalarBoard e.sail
  placed : e.placed = CodePlaced a.preset a.fork e.base e.cpu.mem
  imageRead : e.imageRead = (∀ q, Within e.base.toNat (fetchBytes a.preset a.fork) q → e.canRead q 1 = true)
  permittedRAM : ∀ q, e.canRead q 1 = true → RAMWindow q 1
  execRun : e.execRun = SailWalk e.canRead

def admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  Match e a ∧ Admissible (argsList a) 96 (readable m a) (writable m a) e m

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := Final
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ SystemRegistersAgree e.sail f.sail
  samePublic := SamePublic

theorem textLeFetch (p : Preset) (f : Fork) : textBytes p f ≤ fetchBytes p f := by
  unfold textBytes fetchBytes
  omega

theorem outputWordAllowed {a : Args} {m : Lantern.Reference.Memory} (he : Entry m a)
    {j k : Nat} (hj : j ≤ 8) (hk : k < 8) : writable m a (addr (a.out + j) + addr k) := by
  exact addr_within_sub he.outFits (off := j) (by unfold outBytes; omega) hk

theorem subFits {a n i len : Nat} (ha : Fits a n) (h : i + len ≤ n) : Fits (a + i) len := by
  unfold Fits at *
  omega

theorem outputFits {a : Args} {m : Lantern.Reference.Memory} (he : Entry m a) {j : Nat}
    (hj : j ≤ 8) : Fits (a.out + j) 8 := subFits he.outFits (by unfold outBytes; omega)

theorem ramOfWord (a : Nat) (hf : Fits a 8) (h : ∀ j < 8, RAMWindow (addr a + addr j) 1) :
    RAMWindow (addr a) 8 := by
  have lo := h 0 (by decide)
  have hi := h 7 (by decide)
  have hh : (addr a + addr 7).toNat = (addr a).toNat + 7 := by
    unfold Fits at hf
    rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, ?_⟩
  · simpa only [BitVec.add_zero] using lo.1
  · have hhi := hi.2
    rw [hh] at hhi
    omega

theorem addrAligned {base : Nat} (hf : Fits base 8) (ha : base % 8 = 0) : (addr base).toNat % 8 = 0 := by
  unfold Fits at hf
  change (BitVec.ofNat 64 base).toNat % 8 = 0
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : base < 2^64)]
  exact ha

theorem putOther (s : CPU) (bytes : Nat) (dst r : Reg) (v : Addr) (h : r ≠ dst) :
    (cpuPut (cpuAdvance s bytes) dst v).reg r = s.reg r := by
  rw [cpuPut_reg]
  by_cases hr : r = 0#5
  · subst r
    rfl
  · simp [hr, h]

theorem putSelf (s : CPU) (bytes : Nat) (dst : Reg) (v : Addr) (h : dst ≠ 0#5) :
    (cpuPut (cpuAdvance s bytes) dst v).reg dst = v := by
  rw [cpuPut_reg]
  simp [h]

theorem addrAdvance {s : CPU} {base : Addr} {i : Nat} (h : s.pc = base + addr i) (n : Nat) :
    (cpuAdvance s n).pc = base + addr (i + n) := by
  change s.pc + addr n = base + addr (i + n)
  rw [h, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem readImage {e : Env} {a : Args} {m : Lantern.Reference.Memory} (h : admitted e m a) :
    ∀ q, Within e.base.toNat (fetchBytes a.preset a.fork) q → e.canRead q 1 = true :=
  h.1.imageRead ▸ h.2.imageRead
