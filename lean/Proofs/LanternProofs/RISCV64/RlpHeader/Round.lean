import LanternProofs.RlpHeaderStores
import LanternProofs.RISCV64.RlpHeader.Steps

namespace Lantern.Proofs.RISCV64.RlpHeader

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.RlpHeader Lantern.Models
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.RISCV64.lantern_node_pending (addi)

set_option maxRecDepth 20000
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false

variable {forward : Bool}


variable {e : Env} {ref : Lantern.Reference.Memory} {a : Args} {b : SailMachine} {s : CPU}

open Lantern.Proofs.RlpHeader


open EthLib.Base.ByteOrder

def roundEvents (e : Env) (a : Args) (j : Nat) :=
  [byteEvent e 9 (port a j),quietEvent e 10,quietEvent e 11,quietEvent e 12,quietEvent e 13,quietEvent e 14]

theorem oneRound (he : Entry ref a) (ha : admitted forward e ref a)
    (pos : At forward e b s 9) {j v b0 : Nat} (hj : j < 8) (hv : v < 2^64)
    (val : get s 5 = addr v) (tag0 : get s 6 = addr b0)
    (count : get s 7 = addr (cursor forward j)) (ptr : get s 28 = addr (port a j))
    (_fr : Framed ref a s.mem) :
    ∃ n t, At forward e n t (if v/256 = 0 then 15 else 9) ∧
      get t 5 = addr (v/256) ∧ get t 6 = addr (b0+1) ∧
      get t 7 = addr (cursor forward (j+1)) ∧ get t 28 = addr (port a (j+1)) ∧
      ByteStore s.mem t.mem (port a j) (UInt8.ofNat v) ∧
      Fragment e b s n t (roundEvents e a j) := by
  have hz : addr (v/256) = 0 ↔ v/256 = 0 := by
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rfl
  have plus : addr b0 + 1 = addr (b0+1) := (BitVec.ofNat_add ..).symm
  obtain ⟨b10,s10,p10,regs,st,w9⟩ := saveByte (i := ⟨9,by decide⟩) he ha pos 5 rfl (by omega) ptr val
  let s11 := aluCpu s10 28 (addr (port a (j+1)))
  obtain ⟨b11,p11,w10⟩ := addImm (i := ⟨10,by decide⟩) p10 28 28 4095 rfl (by decide)
    (addr (port a (j+1))) (by
      rw [regs,ptr,← portNext a hj,BitVec.sub_eq_add_neg];rfl)
  let s12 := aluCpu s11 7 (addr (cursor forward (j+1)))
  have c : get s11 7 = addr (cursor forward j) := by
    rw [show get s11 7 = get s10 7 from rfl,regs,count]
  obtain ⟨b12,p12,w11⟩ := addImm (i := ⟨11,by decide⟩) p11 7 7 (if forward then 1 else 4095) rfl
    (by decide) (addr (cursor forward (j+1))) (by
      rw [c,← cursorNext forward hj]
      cases forward
      · change _ = addr (cursor false j)-1
        rw [BitVec.sub_eq_add_neg];rfl
      · rfl)
  let s13 := aluCpu s12 6 (addr (b0+1))
  obtain ⟨b13,p13,w12⟩ := addImm (i := ⟨12,by decide⟩) p12 6 6 1 rfl (by decide)
    (addr (b0+1)) (by rw [show get s12 6 = get s10 6 from rfl,regs,tag0];exact plus)
  let s14 := aluCpu s13 5 (addr (v/256))
  obtain ⟨b14,p14,w13⟩ := liftALU (i := ⟨13,by decide⟩) p13
    (retireSrl _ _ p13.core.agrees p13.core.board 5 5 8) rfl rfl 5 (addr (v/256)) (by decide) (by
      change aluCpu s13 5 (get s13 5 >>> (8:Nat)) = _
      rw [show get s13 5 = get s10 5 from rfl,regs,val,shiftOctet hv])
  have branchOk := retireBne _ _ p14.core.agrees p14.core.board 5 0 8172 (by decide)
    (Even (i := ⟨14,by decide⟩) p14)
  have sem : cpuStep s14 (atIns forward 14) =
      {s14 with pc := pcAt e (if v/256 = 0 then 15 else 9)} := by
    change {s14 with pc := if addr (v/256) ≠ 0 then s14.pc + (8172#13).signExtend 64
      else (cpuAdvance s14 4).pc} = _
    have back : s14.pc + (8172#13).signExtend 64 = pcAt e 9 := displace p14.pc _ (by decide)
    have ahead : (cpuAdvance s14 4).pc = pcAt e 15 := increment p14.pc
    by_cases h : v/256 = 0 <;> simp only [back,ahead,ne_eq,hz,h,ite_true,ite_false,not_true_eq_false,not_false_eq_true,show addr 0 = 0 from rfl,not_true]
  obtain ⟨n,p15,w14⟩ := liftJump (i := ⟨14,by decide⟩) p14 branchOk rfl rfl sem
  exact ⟨n,_,p15,rfl,rfl,rfl,rfl,st,
    fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (w9) w10) w11) w12) w13) w14⟩

end Lantern.Proofs.RISCV64.RlpHeader
