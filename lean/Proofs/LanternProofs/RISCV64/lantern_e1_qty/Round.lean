import LanternProofs.E1QtyStores
import LanternProofs.RISCV64.lantern_e1_qty.Digit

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

def roundEvents (e : Env) (a : Args) (j v : Nat) :=
  [quietEvent e 4] ++ digitHigh e a j (nibble v) ++
    [quietEvent e 9,quietEvent e 10,quietEvent e 11,quietEvent e 12]

theorem oneRound (he : Entry ref a) (ha : admitted e ref a)
    (pos : At e b s 4) {j v : Nat} (hj : j < 16) (hv : v < 2^64)
    (val : get s 5 = addr v) (count : get s 7 = addr (cursor j))
    (ptr : get s 28 = addr (port a j)) (ten : get s 29 = 10)
    (fr : Framed ref a s.mem) :
    ∃ n t, At e n t (if v/16 = 0 then 13 else 4) ∧
      get t 5 = addr (v/16) ∧ get t 7 = addr (cursor (j+1)) ∧
      get t 28 = addr (port a (j+1)) ∧ get t 29 = 10 ∧
      ByteStore s.mem t.mem (port a j) (UInt8.ofNat (digit v)) ∧
      Fragment e b s n t (roundEvents e a j v) := by
  have hz : addr (v/16) = 0 ↔ v/16 = 0 := by
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];rfl
  let u := aluCpu s 6 (get s 5 &&& 15)
  obtain ⟨bu,pu,wm⟩ := liftALU (i := ⟨4,by decide⟩) pos
    (retireAndi _ _ pos.core.agrees pos.core.board 6 5 15) rfl rfl 6 (get s 5 &&& 15) (by decide) rfl
  have part : get u 6 = nibble v := by
    change get s 5 &&& 15 = _
    rw [val];rfl
  obtain ⟨b9,s9,p9,src,cur,out,tn,st,w⟩ :=
    emitHigh (k := j) he ha pu (by omega) (encode v hv) part ptr fr ten
  have addr9 : get s9 28 = addr (port a j) := out.trans ptr
  have count9 : get s9 7 = addr (cursor j) := cur.trans count
  have val9 : get s9 5 = addr v := src.trans val
  let s10 := aluCpu s9 28 (addr (port a (j+1)))
  obtain ⟨b10,p10,w9⟩ := addImm (i := ⟨9,by decide⟩) p9 28 28 4095 rfl (by decide)
    (addr (port a (j+1))) (by
      rw [addr9,← portNext a (by omega),BitVec.sub_eq_add_neg];rfl)
  let s11 := aluCpu s10 7 (addr (cursor (j+1)))
  have c : get s10 7 = addr (cursor j) := by
    rw [show get s10 7 = get s9 7 from rfl,count9]
  obtain ⟨b11,p11,w10⟩ := addImm (i := ⟨10,by decide⟩) p10 7 7 1 rfl
    (by decide) (addr (cursor (j+1))) (by
      rw [c,← cursorNext j]
      rfl)
  let s12 := aluCpu s11 5 (addr (v/16))
  obtain ⟨b12,p12,w11⟩ := liftALU (i := ⟨11,by decide⟩) p11
    (retireSrl _ _ p11.core.agrees p11.core.board 5 5 4) rfl rfl 5 (addr (v/16)) (by decide) (by
      change aluCpu s11 5 (get s11 5 >>> (4:Nat)) = _
      rw [show get s11 5 = get s9 5 from rfl,val9,shiftOctet hv])
  have branchOk := retireBne _ _ p12.core.agrees p12.core.board 5 0 8160 (by decide)
    (Even (i := ⟨12,by decide⟩) p12)
  have sem : cpuStep s12 (atIns 12) =
      {s12 with pc := pcAt e (if v/16 = 0 then 13 else 4)} := by
    change {s12 with pc := if addr (v/16) ≠ 0 then s12.pc + (8160#13).signExtend 64
      else (cpuAdvance s12 4).pc} = _
    have back : s12.pc + (8160#13).signExtend 64 = pcAt e 4 := displace p12.pc _ (by decide)
    have ahead : (cpuAdvance s12 4).pc = pcAt e 13 := increment p12.pc
    by_cases h : v/16 = 0 <;> simp only [back,ahead,ne_eq,hz,h,ite_true,ite_false,not_true_eq_false,not_false_eq_true,show addr 0 = 0 from rfl,not_true]
  obtain ⟨n,p13,w12⟩ := liftJump (i := ⟨12,by decide⟩) p12 branchOk rfl rfl sem
  have all := fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (wm) w) w9) w10) w11) w12
  exact ⟨n,_,p13,rfl,rfl,rfl,tn.trans ten,st,by
    simpa only [roundEvents,List.append_assoc,List.cons_append,List.nil_append] using all⟩

end Lantern.Proofs.RISCV64.lantern_e1_qty
