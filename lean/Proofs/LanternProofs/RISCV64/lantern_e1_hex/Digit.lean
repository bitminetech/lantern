import LanternProofs.E1HexStores
import LanternProofs.RISCV64.lantern_e1_hex.Read

namespace Lantern.Proofs.RISCV64.lantern_e1_hex

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.E1Hex Lantern.Models
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.RISCV64.lantern_node_pending (addi)

set_option maxRecDepth 20000
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false

variable {e : Env} {ref : Lantern.Reference.Memory} {a : Args} {b : SailMachine} {s : CPU}

open Lantern.Proofs.E1Hex


open EthLib.Base.ByteOrder

def digitHigh (e : Env) (a : Args) (k : Nat) (v : Lantern.Reference.Address) :=
  [quietEvent e 7] ++ (if v.toNat < 10 then [] else [quietEvent e 8]) ++
    [quietEvent e 9,byteEvent e 10 (a.out+k),quietEvent e 11]

theorem emitHigh (he : Entry ref a) (ha : admitted e ref a) (ps : At e b s 7)
    {k : Nat} {v : Lantern.Reference.Address} (hk : k < 2*a.count)
    (value : get s 6 = v) (out : get s 28 = addr (a.out+k))
    (fr : Framed ref a s.mem) (ten : get s 7 = 10) :
    ∃ n t, At e n t 12 ∧ get t 28 = addr (a.out+(k+1)) ∧
      get t 5 = get s 5 ∧ get t 29 = get s 29 ∧ get t 30 = get s 30 ∧ get t 7 = get s 7 ∧
      ByteStore s.mem t.mem (a.out+k) (ascii v) ∧
      Framed ref a t.mem ∧ Fragment e b s n t (digitHigh e a k v) := by
  have plus : addr (a.out+k)+1 = addr (a.out+(k+1)) := by
    rw [← Nat.add_assoc]; exact (BitVec.ofNat_add ..).symm
  have ok := retireBltu _ _ ps.core.agrees ps.core.board 6 7 8 (evenTarget (i := ⟨7,by decide⟩) ps (by decide))
  by_cases small : v.toNat < 10
  · let q := {s with pc := pcAt e 9}
    have ev : cpuStep s (atIns 7) = q := by
      change branchCpu s (p := (get s 6).toNat < (get s 7).toNat) 8 = _
      unfold branchCpu
      rw [value,ten,ite_eq_left (show  (v.toNat < (10:Addr).toNat) from small),displace (s := s) (i := 7) (j := 9) ps.pc ((8:BitVec 13).signExtend 64) (by decide)]
    obtain ⟨bq,pq,w1⟩ := liftJump (i := ⟨7,by decide⟩) ps ok rfl rfl ev
    let g := aluCpu q 6 (get q 6+48)
    obtain ⟨brg,pg,w3⟩ := addImm (i := ⟨9,by decide⟩) pq 6 6 48 rfl (by decide) (get q 6+48) rfl
    have val : get g 6 = ascii v := by
      change get s 6+48 = _
      rw [value,ascii,ite_eq_left small]
    obtain ⟨bh,h,ph,regs,st,w4⟩ := saveByte (i := ⟨10,by decide⟩) he ha pg 6 rfl  hk out val
    let t := aluCpu h 28 (get h 28+1)
    obtain ⟨brt,pt,w5⟩ := addImm (i := ⟨11,by decide⟩) ph 28 28 1 rfl (by decide) (get h 28+1) rfl
    have ptr : get t 28 = addr (a.out+(k+1)) := by
      change get h 28+1 = _
      rw [regs,show get g 28 = get s 28 from rfl,out,plus]
    rw [digitHigh,ite_eq_left small]
    have all := fragmentAppend (fragmentAppend (fragmentAppend (w1) w3) w4) w5
    exact ⟨brt,t,pt,ptr,regs 5,regs 29,regs 30,regs 7,st,st.frame he hk fr,all⟩
  · let q := {s with pc := pcAt e 8}
    have ev : cpuStep s (atIns 7) = q := by
      change branchCpu s (p := (get s 6).toNat < (get s 7).toNat) 8 = _
      unfold branchCpu
      rw [value,ten,ite_eq_right (show ¬(v.toNat < (10:Addr).toNat) from small),increment (s := s) (i := 7) ps.pc]
    obtain ⟨bq,pq,w1⟩ := liftJump (i := ⟨7,by decide⟩) ps ok rfl rfl ev
    let y := aluCpu q 6 (get q 6+39)
    obtain ⟨bry,py,w2⟩ := addImm (i := ⟨8,by decide⟩) pq 6 6 39 rfl (by decide) (get q 6+39) rfl
    let g := aluCpu y 6 (get y 6+48)
    obtain ⟨brg,pg,w3⟩ := addImm (i := ⟨9,by decide⟩) py 6 6 48 rfl (by decide) (get y 6+48) rfl
    have val : get g 6 = ascii v := by
      change get s 6+39+48 = _
      rw [value,ascii,ite_eq_right small]
    obtain ⟨bh,h,ph,regs,st,w4⟩ := saveByte (i := ⟨10,by decide⟩) he ha pg 6 rfl  hk out val
    let t := aluCpu h 28 (get h 28+1)
    obtain ⟨brt,pt,w5⟩ := addImm (i := ⟨11,by decide⟩) ph 28 28 1 rfl (by decide) (get h 28+1) rfl
    have ptr : get t 28 = addr (a.out+(k+1)) := by
      change get h 28+1 = _
      rw [regs,show get g 28 = get s 28 from rfl,out,plus]
    rw [digitHigh,ite_eq_right small]
    have all := fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (w1) w2) w3) w4) w5
    exact ⟨brt,t,pt,ptr,regs 5,regs 29,regs 30,regs 7,st,st.frame he hk fr,all⟩

def digitLow (e : Env) (a : Args) (k : Nat) (v : Lantern.Reference.Address) :=
  [quietEvent e 13] ++ (if v.toNat < 10 then [] else [quietEvent e 14]) ++
    [quietEvent e 15,byteEvent e 16 (a.out+k),quietEvent e 17]

theorem emitLow (he : Entry ref a) (ha : admitted e ref a) (ps : At e b s 13)
    {k : Nat} {v : Lantern.Reference.Address} (hk : k < 2*a.count)
    (value : get s 6 = v) (out : get s 28 = addr (a.out+k))
    (fr : Framed ref a s.mem) (ten : get s 7 = 10) :
    ∃ n t, At e n t 18 ∧ get t 28 = addr (a.out+(k+1)) ∧
      get t 5 = get s 5 ∧ get t 29 = get s 29 ∧ get t 30 = get s 30 ∧ get t 7 = get s 7 ∧
      ByteStore s.mem t.mem (a.out+k) (ascii v) ∧
      Framed ref a t.mem ∧ Fragment e b s n t (digitLow e a k v) := by
  have plus : addr (a.out+k)+1 = addr (a.out+(k+1)) := by
    rw [← Nat.add_assoc]; exact (BitVec.ofNat_add ..).symm
  have ok := retireBltu _ _ ps.core.agrees ps.core.board 6 7 8 (evenTarget (i := ⟨13,by decide⟩) ps (by decide))
  by_cases small : v.toNat < 10
  · let q := {s with pc := pcAt e 15}
    have ev : cpuStep s (atIns 13) = q := by
      change branchCpu s (p := (get s 6).toNat < (get s 7).toNat) 8 = _
      unfold branchCpu
      rw [value,ten,ite_eq_left (show  (v.toNat < (10:Addr).toNat) from small),displace (s := s) (i := 13) (j := 15) ps.pc ((8:BitVec 13).signExtend 64) (by decide)]
    obtain ⟨bq,pq,w1⟩ := liftJump (i := ⟨13,by decide⟩) ps ok rfl rfl ev
    let g := aluCpu q 6 (get q 6+48)
    obtain ⟨brg,pg,w3⟩ := addImm (i := ⟨15,by decide⟩) pq 6 6 48 rfl (by decide) (get q 6+48) rfl
    have val : get g 6 = ascii v := by
      change get s 6+48 = _
      rw [value,ascii,ite_eq_left small]
    obtain ⟨bh,h,ph,regs,st,w4⟩ := saveByte (i := ⟨16,by decide⟩) he ha pg 6 rfl  hk out val
    let t := aluCpu h 28 (get h 28+1)
    obtain ⟨brt,pt,w5⟩ := addImm (i := ⟨17,by decide⟩) ph 28 28 1 rfl (by decide) (get h 28+1) rfl
    have ptr : get t 28 = addr (a.out+(k+1)) := by
      change get h 28+1 = _
      rw [regs,show get g 28 = get s 28 from rfl,out,plus]
    rw [digitLow,ite_eq_left small]
    have all := fragmentAppend (fragmentAppend (fragmentAppend (w1) w3) w4) w5
    exact ⟨brt,t,pt,ptr,regs 5,regs 29,regs 30,regs 7,st,st.frame he hk fr,all⟩
  · let q := {s with pc := pcAt e 14}
    have ev : cpuStep s (atIns 13) = q := by
      change branchCpu s (p := (get s 6).toNat < (get s 7).toNat) 8 = _
      unfold branchCpu
      rw [value,ten,ite_eq_right (show ¬(v.toNat < (10:Addr).toNat) from small),increment (s := s) (i := 13) ps.pc]
    obtain ⟨bq,pq,w1⟩ := liftJump (i := ⟨13,by decide⟩) ps ok rfl rfl ev
    let y := aluCpu q 6 (get q 6+39)
    obtain ⟨bry,py,w2⟩ := addImm (i := ⟨14,by decide⟩) pq 6 6 39 rfl (by decide) (get q 6+39) rfl
    let g := aluCpu y 6 (get y 6+48)
    obtain ⟨brg,pg,w3⟩ := addImm (i := ⟨15,by decide⟩) py 6 6 48 rfl (by decide) (get y 6+48) rfl
    have val : get g 6 = ascii v := by
      change get s 6+39+48 = _
      rw [value,ascii,ite_eq_right small]
    obtain ⟨bh,h,ph,regs,st,w4⟩ := saveByte (i := ⟨16,by decide⟩) he ha pg 6 rfl  hk out val
    let t := aluCpu h 28 (get h 28+1)
    obtain ⟨brt,pt,w5⟩ := addImm (i := ⟨17,by decide⟩) ph 28 28 1 rfl (by decide) (get h 28+1) rfl
    have ptr : get t 28 = addr (a.out+(k+1)) := by
      change get h 28+1 = _
      rw [regs,show get g 28 = get s 28 from rfl,out,plus]
    rw [digitLow,ite_eq_right small]
    have all := fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (w1) w2) w3) w4) w5
    exact ⟨brt,t,pt,ptr,regs 5,regs 29,regs 30,regs 7,st,st.frame he hk fr,all⟩

end Lantern.Proofs.RISCV64.lantern_e1_hex
