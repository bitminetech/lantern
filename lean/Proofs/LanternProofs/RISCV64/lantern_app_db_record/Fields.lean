import LanternProofs.AppDbRecordStores
import LanternProofs.RISCV64.lantern_app_db_record.Length

namespace Lantern.Proofs.RISCV64.lantern_app_db_record

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.AppDbRecord Lantern.Models
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.RISCV64.lantern_node_pending (addi)

set_option maxRecDepth 20000
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false

variable {e : Env} {ref : Lantern.Reference.Memory} {a : Args} {b : SailMachine} {s : CPU}

open Lantern.Proofs.AppDbRecord


def checkEvents (e : Env) (a : Args) :=
  [readEvent e 9 (a.base+56),readEvent e 10 (a.base+64),quietEvent e 11,quietEvent e 12,quietEvent e 13,quietEvent e 14,quietEvent e 15]

def hitEvents (e : Env) :=
  [quietEvent e 16]

theorem inspectFields (he : Entry ref a) (ha : admitted e ref a) (ok : a.stop ≤ a.bytes)
    {sz part n : Nat} (szEq : u64At ref (a.base+56) = sz) (partEq : u64At ref (a.base+64) = part)
    (ps : At e b s 9) (same : s.mem = e.cpu.mem)
    (base : get s 10 = addr a.base) (count : get s 28 = addr n) :
    ∃ bt t, At e bt t
      (if (addr sz - addr n - 24) ||| (addr part - 24) = 0 then 16 else 17) ∧
      t.mem = e.cpu.mem ∧ get t 30 = get s 30 ∧ get t 5 = get s 5 ∧
      Fragment e b s bt t (checkEvents e a) := by
  let s9 := s
  have p9 := ps
  let v := (addr sz - addr n - 24) ||| (addr part - 24)
  let s10 := aluCpu s9 6 (addr sz)
  obtain ⟨b10,p10,w9⟩ := loadWord ha (i := ⟨9,by decide⟩) p9 same (recordWindow ha ok) (baseAligned he) base
    6 56 56 rfl (by decide) (by decide) (by decide) (recordFit he ok (by decide))
    (fun _ hj => readRecord he ok (d := 56) (by decide) hj) (by decide)
  rw [szEq] at p10 w9
  have p10 : At e b10 s10 10 := p10
  let s11 := aluCpu s10 7 (addr part)
  obtain ⟨b11,p11,w10⟩ := loadWord ha (i := ⟨10,by decide⟩) p10 same (recordWindow ha ok) (baseAligned he) base
    7 64 64 rfl (by decide) (by decide) (by decide) (recordFit he ok (by decide))
    (fun _ hj => readRecord he ok (d := 64) (by decide) hj) (by decide)
  rw [partEq] at p11 w10
  have p11 : At e b11 s11 11 := p11
  let s12 := aluCpu s11 6 (get s11 6 - get s11 28)
  obtain ⟨b12,p12,w11⟩ := liftALU (i := ⟨11,by decide⟩) p11
    (retireSub _ _ p11.core.agrees p11.core.board 6 6 28) rfl rfl 6 (get s11 6 - get s11 28) (by decide) rfl
  have p12 : At e b12 s12 12 := p12
  let s13 := aluCpu s12 6 (get s12 6 + (4072#12).signExtend 64)
  obtain ⟨b13,p13,w12⟩ := addImm (i := ⟨12,by decide⟩) p12 6 6 4072 rfl (by decide) (get s12 6 + (4072#12).signExtend 64) rfl
  have p13 : At e b13 s13 13 := p13
  let s14 := aluCpu s13 7 (get s13 7 + (4072#12).signExtend 64)
  obtain ⟨b14,p14,w13⟩ := addImm (i := ⟨13,by decide⟩) p13 7 7 4072 rfl (by decide) (get s13 7 + (4072#12).signExtend 64) rfl
  have p14 : At e b14 s14 14 := p14
  let s15 := aluCpu s14 6 (get s14 6 ||| get s14 7)
  obtain ⟨b15,p15,w14⟩ := liftALU (i := ⟨14,by decide⟩) p14
    (retireOr _ _ p14.core.agrees p14.core.board 6 6 7) rfl rfl 6 (get s14 6 ||| get s14 7) (by decide) rfl
  have p15 : At e b15 s15 15 := p15
  have test : get s15 6 = v := by
    have sub (x : Addr) : x + (4072#12).signExtend 64 = x - 24 := by
      rw [show (4072#12).signExtend 64 = -(24#64) by decide];bv_omega
    simp (disch := decide) only [s15,s14,s13,s12,s11,s10,s9,getAluSame,getAluOther,count,sub,v]
  have br := retireBne _ _ p15.core.agrees p15.core.board 6 0 8 (by decide) (Even (i := ⟨15,by decide⟩) p15)
  let t := {s15 with pc := pcAt e (if v = 0 then 16 else 17)}
  have sem : cpuStep s15 (atIns 15) = t := by
    change {s15 with pc := if get s15 6 ≠ 0 then s15.pc + (8#13).signExtend 64
      else (cpuAdvance s15 4).pc} = _
    have skip : s15.pc + (8#13).signExtend 64 = pcAt e 17 := displace p15.pc _ (by decide)
    have inc : (cpuAdvance s15 4).pc = pcAt e 16 := increment p15.pc
    rw [test,skip,inc]
    by_cases h : v = 0 <;> simp only [t,ne_eq,h,ite_true,ite_false,not_false_eq_true,not_true_eq_false]
  obtain ⟨bt,pt,w15⟩ := liftJump (i := ⟨15,by decide⟩) p15 br rfl rfl sem
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w9 w10) w11) w12) w13) w14) w15)
  refine ⟨bt,t,pt,same,?_,?_,all⟩
  · change get s15 30 = _
    simp (disch := decide) only [s15,s14,s13,s12,s11,s10,s9,getAluOther]
  · change get s15 5 = _
    simp (disch := decide) only [s15,s14,s13,s12,s11,s10,s9,getAluOther]

theorem found {a : Args} (ps : At e b s 16) (off : get s 5 = addr a.offset) :
    ∃ bt t, At e bt t 17 ∧ t.mem = s.mem ∧ get t 30 = addr (a.offset+56) ∧
      Fragment e b s bt t (hitEvents e) := by
  let s16 := s
  have p16 := ps
  let s17 := aluCpu s16 30 (get s16 5 + 56)
  obtain ⟨b17,p17,w16⟩ := addImm (i := ⟨16,by decide⟩) p16 30 5 56 rfl (by decide) (get s16 5 + 56) rfl
  have p17 : At e b17 s17 17 := p17
  have all := w16
  refine ⟨b17,s17,p17,rfl,?_,all⟩
  change get s 5 + 56 = _
  rw [off];exact (BitVec.ofNat_add ..).symm

end Lantern.Proofs.RISCV64.lantern_app_db_record
