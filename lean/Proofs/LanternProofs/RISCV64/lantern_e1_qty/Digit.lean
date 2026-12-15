import LanternProofs.E1QtyStores
import LanternProofs.RISCV64.lantern_e1_qty.Setup

namespace Lantern.Proofs.RISCV64.lantern_e1_qty

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.E1Qty Lantern.Models
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.RISCV64.lantern_node_pending (addi)

set_option maxRecDepth 20000
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false

variable {e : Env} {ref : Lantern.Reference.Memory} {a : Args} {b : SailMachine} {s : CPU}

open Lantern.Proofs.E1Qty


open EthLib.Base.ByteOrder

def ascii (x : Lantern.Reference.Address) := (if x.toNat < 10 then x else x+39) + 48
def nibble (v : Nat) := addr v &&& 15

theorem encode (v : Nat) (hv : v < 2^64) : ascii (nibble v) = addr (digit v) := by
  have low : nibble v = addr (v%16) := by
    change addr v &&& (15#64) = _
    rw [← BitVec.toNat_inj,BitVec.toNat_and,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hv,Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    change v &&& 15 = v % 16
    exact Nat.and_two_pow_sub_one_eq_mod v 4
  rw [ascii,low,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),digit]
  split <;> simp only [BitVec.ofNat_add] <;> rfl

def digitHigh (e : Env) (a : Args) (k : Nat) (v : Lantern.Reference.Address) :=
  [quietEvent e 5] ++ (if v.toNat < 10 then [] else [quietEvent e 6]) ++
    [quietEvent e 7,byteEvent e 8 (port a k)]

theorem emitHigh (he : Entry ref a) (ha : admitted e ref a) (ps : At e b s 5)
    {k : Nat} {v : Lantern.Reference.Address} {code : Nat} (hk : k ≤ 17) (enc : ascii v = addr code)
    (value : get s 6 = v) (out : get s 28 = addr (port a k))
    (_fr : Framed ref a s.mem) (ten : get s 29 = 10) :
    ∃ n t, At e n t 9 ∧
      get t 5 = get s 5 ∧ get t 7 = get s 7 ∧ get t 28 = get s 28 ∧ get t 29 = get s 29 ∧
      ByteStore s.mem t.mem (port a k) (UInt8.ofNat code) ∧
      Fragment e b s n t (digitHigh e a k v) := by
  have ok := retireBltu _ _ ps.core.agrees ps.core.board 6 29 8 (evenTarget (i := ⟨5,by decide⟩) ps (by decide))
  by_cases small : v.toNat < 10
  · let q := {s with pc := pcAt e 7}
    have ev : cpuStep s (atIns 5) = q := by
      change branchCpu s (p := (get s 6).toNat < (get s 29).toNat) 8 = _
      unfold branchCpu
      rw [value,ten,ite_eq_left (show  (v.toNat < (10:Addr).toNat) from small),displace (s := s) (i := 5) (j := 7) ps.pc ((8:BitVec 13).signExtend 64) (by decide)]
    obtain ⟨bq,pq,w1⟩ := liftJump (i := ⟨5,by decide⟩) ps ok rfl rfl ev
    let g := aluCpu q 6 (get q 6+48)
    obtain ⟨brg,pg,w3⟩ := addImm (i := ⟨7,by decide⟩) pq 6 6 48 rfl (by decide) (get q 6+48) rfl
    have val : get g 6 = ascii v := by
      change get s 6+48 = _
      rw [value,ascii,ite_eq_left small]
    obtain ⟨bh,h,ph,regs,st,w4⟩ := saveByte (i := ⟨8,by decide⟩) he ha pg 6 rfl  hk out (val.trans enc)
    rw [digitHigh,ite_eq_left small]
    have all := fragmentAppend (fragmentAppend (w1) w3) w4
    exact ⟨bh,h,ph,regs 5,regs 7,regs 28,regs 29,st,all⟩
  · let q := {s with pc := pcAt e 6}
    have ev : cpuStep s (atIns 5) = q := by
      change branchCpu s (p := (get s 6).toNat < (get s 29).toNat) 8 = _
      unfold branchCpu
      rw [value,ten,ite_eq_right (show ¬(v.toNat < (10:Addr).toNat) from small),increment (s := s) (i := 5) ps.pc]
    obtain ⟨bq,pq,w1⟩ := liftJump (i := ⟨5,by decide⟩) ps ok rfl rfl ev
    let y := aluCpu q 6 (get q 6+39)
    obtain ⟨bry,py,w2⟩ := addImm (i := ⟨6,by decide⟩) pq 6 6 39 rfl (by decide) (get q 6+39) rfl
    let g := aluCpu y 6 (get y 6+48)
    obtain ⟨brg,pg,w3⟩ := addImm (i := ⟨7,by decide⟩) py 6 6 48 rfl (by decide) (get y 6+48) rfl
    have val : get g 6 = ascii v := by
      change get s 6+39+48 = _
      rw [value,ascii,ite_eq_right small]
    obtain ⟨bh,h,ph,regs,st,w4⟩ := saveByte (i := ⟨8,by decide⟩) he ha pg 6 rfl  hk out (val.trans enc)
    rw [digitHigh,ite_eq_right small]
    have all := fragmentAppend (fragmentAppend (fragmentAppend (w1) w2) w3) w4
    exact ⟨bh,h,ph,regs 5,regs 7,regs 28,regs 29,st,all⟩

end Lantern.Proofs.RISCV64.lantern_e1_qty
