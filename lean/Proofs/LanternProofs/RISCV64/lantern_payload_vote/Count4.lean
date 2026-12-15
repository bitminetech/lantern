import LanternProofs.RISCV64.lantern_payload_vote.Group4

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_payload_vote

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.PayloadVote Lantern.Models
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.StoreSlotDivision (Word)
open Lantern.Proofs.RISCV64.lantern_node_pending (addi)

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

open Lantern.Proofs.PayloadVote

set_option maxHeartbeats 5000000

def count4Trace (e : Env) (a : Args) :=
  [quietEvent e 137,
   quietEvent e 138,
   readEvent e 139 (a.view+16),
   quietEvent e 140,
   quietEvent e 141,
   quietEvent e 142,
   quietEvent e 143,
   quietEvent e 144,
   readEvent e 145 (a.view+24),
   quietEvent e 146,
   quietEvent e 147,
   quietEvent e 148,
   quietEvent e 149]

theorem doCount4 {e : Env} {ref : Lantern.Reference.Memory} {a : Args}
    (he : Entry ref a) (ha : admitted e ref a) {b137 : SailMachine} {s137 : CPU}
    (p137 : At a.preset e b137 s137 137)
    (hb : get s137 28 = nibbles (matching ref a 4))
    (hi : get s137 6 = accumulate ref a 4) :
    ∃ b t, At a.preset e b t 150 ∧
      get t 6 = accumulate ref a 5 ∧
      Fragment e b137 s137 b t (count4Trace e a) := by
  let s138 := aluCpu s137 29 (get s137 28)
  obtain ⟨b138,p138,w137⟩ := liftALU (i := ⟨137,by decide⟩) p137
    (retireAddi _ _ p137.core.agrees p137.core.board 29 28 0) rfl rfl 29 _ (by decide)
    (show cpuStep s137 (atIns a.preset 137) = s138 from by change aluCpu s137 29 (get s137 28+0#64) = s138;rw [BitVec.add_zero])
  have p138 : At a.preset e b138 s138 138 := p138
  let s139 := aluCpu s138 29 (get s138 29 >>> 4)
  obtain ⟨b139,p139,w138⟩ := liftALU (i := ⟨138,by decide⟩) p138
    (retireSrl _ _ p138.core.agrees p138.core.board 29 29 4) rfl rfl 29 _ (by decide)
    (show cpuStep s138 (atIns a.preset 138) = s139 from rfl)
  have p139 : At a.preset e b139 s139 139 := p139
  let s140 := aluCpu s139 31 (addr (u64At ref (a.view+16)))
  obtain ⟨b140,p140,w139⟩ := loadWord he ha (i := ⟨139,by decide⟩) p139 31 16 16 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 16) (by decide) hj) (by decide)
  have p140 : At a.preset e b140 s140 140 := p140
  let s141 := aluCpu s140 29 (get s140 29 &&& get s140 31)
  obtain ⟨b141,p141,w140⟩ := liftALU (i := ⟨140,by decide⟩) p140
    (retireAnd _ _ p140.core.agrees p140.core.board 29 29 31) rfl rfl 29 _ (by decide)
    (show cpuStep s140 (atIns a.preset 140) = s141 from rfl)
  have p141 : At a.preset e b141 s141 141 := p141
  let s142 := aluCpu s141 28 (get s141 28 &&& get s141 31)
  obtain ⟨b142,p142,w141⟩ := liftALU (i := ⟨141,by decide⟩) p141
    (retireAnd _ _ p141.core.agrees p141.core.board 28 28 31) rfl rfl 28 _ (by decide)
    (show cpuStep s141 (atIns a.preset 141) = s142 from rfl)
  have p142 : At a.preset e b142 s142 142 := p142
  let s143 := aluCpu s142 28 (get s142 28 + get s142 29)
  obtain ⟨b143,p143,w142⟩ := liftALU (i := ⟨142,by decide⟩) p142
    (retireAdd _ _ p142.core.agrees p142.core.board 28 28 29) rfl rfl 28 _ (by decide)
    (show cpuStep s142 (atIns a.preset 142) = s143 from rfl)
  have p143 : At a.preset e b143 s143 143 := p143
  let s144 := aluCpu s143 29 (get s143 28)
  obtain ⟨b144,p144,w143⟩ := liftALU (i := ⟨143,by decide⟩) p143
    (retireAddi _ _ p143.core.agrees p143.core.board 29 28 0) rfl rfl 29 _ (by decide)
    (show cpuStep s143 (atIns a.preset 143) = s144 from by change aluCpu s143 29 (get s143 28+0#64) = s144;rw [BitVec.add_zero])
  have p144 : At a.preset e b144 s144 144 := p144
  let s145 := aluCpu s144 29 (get s144 29 >>> 8)
  obtain ⟨b145,p145,w144⟩ := liftALU (i := ⟨144,by decide⟩) p144
    (retireSrl _ _ p144.core.agrees p144.core.board 29 29 8) rfl rfl 29 _ (by decide)
    (show cpuStep s144 (atIns a.preset 144) = s145 from rfl)
  have p145 : At a.preset e b145 s145 145 := p145
  let s146 := aluCpu s145 31 (addr (u64At ref (a.view+24)))
  obtain ⟨b146,p146,w145⟩ := loadWord he ha (i := ⟨145,by decide⟩) p145 31 24 24 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 24) (by decide) hj) (by decide)
  have p146 : At a.preset e b146 s146 146 := p146
  let s147 := aluCpu s146 29 (get s146 29 &&& get s146 31)
  obtain ⟨b147,p147,w146⟩ := liftALU (i := ⟨146,by decide⟩) p146
    (retireAnd _ _ p146.core.agrees p146.core.board 29 29 31) rfl rfl 29 _ (by decide)
    (show cpuStep s146 (atIns a.preset 146) = s147 from rfl)
  have p147 : At a.preset e b147 s147 147 := p147
  let s148 := aluCpu s147 28 (get s147 28 &&& get s147 31)
  obtain ⟨b148,p148,w147⟩ := liftALU (i := ⟨147,by decide⟩) p147
    (retireAnd _ _ p147.core.agrees p147.core.board 28 28 31) rfl rfl 28 _ (by decide)
    (show cpuStep s147 (atIns a.preset 147) = s148 from rfl)
  have p148 : At a.preset e b148 s148 148 := p148
  let s149 := aluCpu s148 28 (get s148 28 + get s148 29)
  obtain ⟨b149,p149,w148⟩ := liftALU (i := ⟨148,by decide⟩) p148
    (retireAdd _ _ p148.core.agrees p148.core.board 28 28 29) rfl rfl 28 _ (by decide)
    (show cpuStep s148 (atIns a.preset 148) = s149 from rfl)
  have p149 : At a.preset e b149 s149 149 := p149
  let s150 := aluCpu s149 6 (get s149 6 + get s149 28)
  obtain ⟨b150,p150,w149⟩ := liftALU (i := ⟨149,by decide⟩) p149
    (retireAdd _ _ p149.core.agrees p149.core.board 6 6 28) rfl rfl 6 _ (by decide)
    (show cpuStep s149 (atIns a.preset 149) = s150 from rfl)
  have p150 : At a.preset e b150 s150 150 := p150
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w137 w138) w139) w140) w141) w142) w143) w144) w145) w146) w147) w148) w149)
  refine ⟨b150,s150,p150,?_,all⟩
  · skip
    rw [accumulate]
    have m4 := he.mask4
    rw [field,SeenSize.ethRead_eq] at m4
    have m8 := he.mask8
    rw [field,SeenSize.ethRead_eq] at m8
    simp (config := {decide := true}) only [getAluSame,getAluOther,s138,s139,s140,s141,s142,s143,s144,s145,s146,s147,s148,s149,s150,hb,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,packed,octets,merge,mask4,mask8,m4,m8] <;> rfl

end Lantern.Proofs.RISCV64.lantern_payload_vote
