import LanternProofs.AppDbRecordStores
import LanternProofs.RISCV64.lantern_app_db_record.Bounds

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


def lengthEvents (e : Env) (a : Args) :=
  [quietEvent e 5,quietEvent e 6,readEvent e 7 (a.base+72),quietEvent e 8]

theorem inspectLengthAt (he : Entry ref a) (ha : admitted e ref a) (ok : a.stop ≤ a.bytes)
    {n : Nat} (val : u64At ref (a.base+72) = n)
    (ps : At e b s 5) (same : s.mem = e.cpu.mem) (off : get s 5 = addr a.offset)
    (bytes : get s 6 = addr a.bytes) (stop : get s 7 = addr a.stop)
    (seg : get s 11 = addr a.segment) :
    ∃ bt t, At e bt t (if a.room < n then 17 else 9) ∧ t.mem = e.cpu.mem ∧
      get t 30 = get s 30 ∧ get t 5 = addr a.offset ∧ get t 10 = addr a.base ∧
      get t 28 = addr (n) ∧
      Fragment e b s bt t (lengthEvents e a) := by
  let s5 := s
  have p5 := ps
  let s6 := aluCpu s5 6 (get s5 6 - get s5 7)
  obtain ⟨b6,p6,w5⟩ := liftALU (i := ⟨5,by decide⟩) p5
    (retireSub _ _ p5.core.agrees p5.core.board 6 6 7) rfl rfl 6 (get s5 6 - get s5 7) (by decide) rfl
  have p6 : At e b6 s6 6 := p6
  let s7 := aluCpu s6 10 (get s6 11 + get s6 5)
  obtain ⟨b7,p7,w6⟩ := liftALU (i := ⟨6,by decide⟩) p6
    (retireAdd _ _ p6.core.agrees p6.core.board 10 11 5) rfl rfl 10 (get s6 11 + get s6 5) (by decide) rfl
  have p7 : At e b7 s7 7 := p7
  have base : get s7 10 = addr a.base := by
    simp (disch := decide) only [s7,s6,s5,getAluSame,getAluOther]
    rw [seg,off];exact (BitVec.ofNat_add ..).symm
  let s8 := aluCpu s7 28 (addr n)
  obtain ⟨b8,p8,w7⟩ := loadWord ha (i := ⟨7,by decide⟩) p7 same (recordWindow ha ok) (baseAligned he) base
    28 72 72 rfl (by decide) (by decide) (by decide) (recordFit he ok (by decide))
    (fun _ hj => readRecord he ok (d := 72) (by decide) hj) (by decide)
  rw [val] at p8 w7
  have p8 : At e b8 s8 8 := p8
  have left : get s8 6 = addr a.room := by
    simp (disch := decide) only [s8,s7,s6,s5,getAluSame,getAluOther]
    rw [bytes,stop]
    have sum : addr a.room + addr a.stop = addr a.bytes := by
      rw [← show addr (a.room+a.stop) = addr a.room + addr a.stop from BitVec.ofNat_add ..,
        show a.room+a.stop = a.bytes from Nat.sub_add_cancel ok]
    rw [← sum,BitVec.add_sub_cancel]
  have right : get s8 28 = addr (n) := rfl
  have lim : a.room < 2^64 := by have := sizeLt he;unfold Args.room;omega
  have payloadLt : n < 2^64 := by rw [← val];exact DbSize.u64At_lt _ _
  have castL : (addr (a.room)).toNat = a.room := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (lim)]
  have castR : (addr (n)).toNat = n := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (payloadLt)]
  have br := retireBltu _ _ p8.core.agrees p8.core.board 6 28 36
    (evenTarget (i := ⟨8,by decide⟩) p8 (by decide))
  let t := {s8 with pc := pcAt e (if a.room < n then 17 else 9)}
  have sem : cpuStep s8 (atIns 8) = t := by
    change branchCpu s8 (p := (get s8 6).toNat < (get s8 28).toNat) 36 = _
    unfold branchCpu
    have skip : s8.pc + (36 : BitVec 13).signExtend 64 = pcAt e 17 := displace p8.pc _ (by decide)
    have inc : (cpuAdvance s8 4).pc = pcAt e 9 := increment p8.pc
    simp only [left,right,castL,castR,skip,inc]
    unfold t;split <;> rfl
  obtain ⟨bt,pt,w8⟩ := liftJump (i := ⟨8,by decide⟩) p8 br rfl rfl sem
  have all := (fragmentAppend (fragmentAppend (fragmentAppend w5 w6) w7) w8)
  refine ⟨bt,t,pt,same,?_,?_,?_,?_ ,all⟩
  · change get s8 30 = _
    simp (disch := decide) only [s8,s7,s6,s5,getAluOther]
  · change get s8 5 = _
    simp (disch := decide) only [s8,s7,s6,s5,getAluOther,off]
  · change get s8 10 = _
    simpa (disch := decide) only [s8,getAluOther] using base
  · exact right

end Lantern.Proofs.RISCV64.lantern_app_db_record
