import LanternProofs.RISCV64.lantern_payload_vote.Group2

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

def count2Trace (e : Env) (a : Args) :=
  [quietEvent e 77,
   quietEvent e 78,
   readEvent e 79 (a.view+16),
   quietEvent e 80,
   quietEvent e 81,
   quietEvent e 82,
   quietEvent e 83,
   quietEvent e 84,
   readEvent e 85 (a.view+24),
   quietEvent e 86,
   quietEvent e 87,
   quietEvent e 88,
   quietEvent e 89]

theorem doCount2 {e : Env} {ref : Lantern.Reference.Memory} {a : Args}
    (he : Entry ref a) (ha : admitted e ref a) {b77 : SailMachine} {s77 : CPU}
    (p77 : At a.preset e b77 s77 77)
    (hb : get s77 28 = nibbles (matching ref a 2))
    (hi : get s77 6 = accumulate ref a 2) :
    ∃ b t, At a.preset e b t 90 ∧
      get t 6 = accumulate ref a 3 ∧
      Fragment e b77 s77 b t (count2Trace e a) := by
  let s78 := aluCpu s77 29 (get s77 28)
  obtain ⟨b78,p78,w77⟩ := liftALU (i := ⟨77,by decide⟩) p77
    (retireAddi _ _ p77.core.agrees p77.core.board 29 28 0) rfl rfl 29 _ (by decide)
    (show cpuStep s77 (atIns a.preset 77) = s78 from by change aluCpu s77 29 (get s77 28+0#64) = s78;rw [BitVec.add_zero])
  have p78 : At a.preset e b78 s78 78 := p78
  let s79 := aluCpu s78 29 (get s78 29 >>> 4)
  obtain ⟨b79,p79,w78⟩ := liftALU (i := ⟨78,by decide⟩) p78
    (retireSrl _ _ p78.core.agrees p78.core.board 29 29 4) rfl rfl 29 _ (by decide)
    (show cpuStep s78 (atIns a.preset 78) = s79 from rfl)
  have p79 : At a.preset e b79 s79 79 := p79
  let s80 := aluCpu s79 31 (addr (u64At ref (a.view+16)))
  obtain ⟨b80,p80,w79⟩ := loadWord he ha (i := ⟨79,by decide⟩) p79 31 16 16 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 16) (by decide) hj) (by decide)
  have p80 : At a.preset e b80 s80 80 := p80
  let s81 := aluCpu s80 29 (get s80 29 &&& get s80 31)
  obtain ⟨b81,p81,w80⟩ := liftALU (i := ⟨80,by decide⟩) p80
    (retireAnd _ _ p80.core.agrees p80.core.board 29 29 31) rfl rfl 29 _ (by decide)
    (show cpuStep s80 (atIns a.preset 80) = s81 from rfl)
  have p81 : At a.preset e b81 s81 81 := p81
  let s82 := aluCpu s81 28 (get s81 28 &&& get s81 31)
  obtain ⟨b82,p82,w81⟩ := liftALU (i := ⟨81,by decide⟩) p81
    (retireAnd _ _ p81.core.agrees p81.core.board 28 28 31) rfl rfl 28 _ (by decide)
    (show cpuStep s81 (atIns a.preset 81) = s82 from rfl)
  have p82 : At a.preset e b82 s82 82 := p82
  let s83 := aluCpu s82 28 (get s82 28 + get s82 29)
  obtain ⟨b83,p83,w82⟩ := liftALU (i := ⟨82,by decide⟩) p82
    (retireAdd _ _ p82.core.agrees p82.core.board 28 28 29) rfl rfl 28 _ (by decide)
    (show cpuStep s82 (atIns a.preset 82) = s83 from rfl)
  have p83 : At a.preset e b83 s83 83 := p83
  let s84 := aluCpu s83 29 (get s83 28)
  obtain ⟨b84,p84,w83⟩ := liftALU (i := ⟨83,by decide⟩) p83
    (retireAddi _ _ p83.core.agrees p83.core.board 29 28 0) rfl rfl 29 _ (by decide)
    (show cpuStep s83 (atIns a.preset 83) = s84 from by change aluCpu s83 29 (get s83 28+0#64) = s84;rw [BitVec.add_zero])
  have p84 : At a.preset e b84 s84 84 := p84
  let s85 := aluCpu s84 29 (get s84 29 >>> 8)
  obtain ⟨b85,p85,w84⟩ := liftALU (i := ⟨84,by decide⟩) p84
    (retireSrl _ _ p84.core.agrees p84.core.board 29 29 8) rfl rfl 29 _ (by decide)
    (show cpuStep s84 (atIns a.preset 84) = s85 from rfl)
  have p85 : At a.preset e b85 s85 85 := p85
  let s86 := aluCpu s85 31 (addr (u64At ref (a.view+24)))
  obtain ⟨b86,p86,w85⟩ := loadWord he ha (i := ⟨85,by decide⟩) p85 31 24 24 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 24) (by decide) hj) (by decide)
  have p86 : At a.preset e b86 s86 86 := p86
  let s87 := aluCpu s86 29 (get s86 29 &&& get s86 31)
  obtain ⟨b87,p87,w86⟩ := liftALU (i := ⟨86,by decide⟩) p86
    (retireAnd _ _ p86.core.agrees p86.core.board 29 29 31) rfl rfl 29 _ (by decide)
    (show cpuStep s86 (atIns a.preset 86) = s87 from rfl)
  have p87 : At a.preset e b87 s87 87 := p87
  let s88 := aluCpu s87 28 (get s87 28 &&& get s87 31)
  obtain ⟨b88,p88,w87⟩ := liftALU (i := ⟨87,by decide⟩) p87
    (retireAnd _ _ p87.core.agrees p87.core.board 28 28 31) rfl rfl 28 _ (by decide)
    (show cpuStep s87 (atIns a.preset 87) = s88 from rfl)
  have p88 : At a.preset e b88 s88 88 := p88
  let s89 := aluCpu s88 28 (get s88 28 + get s88 29)
  obtain ⟨b89,p89,w88⟩ := liftALU (i := ⟨88,by decide⟩) p88
    (retireAdd _ _ p88.core.agrees p88.core.board 28 28 29) rfl rfl 28 _ (by decide)
    (show cpuStep s88 (atIns a.preset 88) = s89 from rfl)
  have p89 : At a.preset e b89 s89 89 := p89
  let s90 := aluCpu s89 6 (get s89 6 + get s89 28)
  obtain ⟨b90,p90,w89⟩ := liftALU (i := ⟨89,by decide⟩) p89
    (retireAdd _ _ p89.core.agrees p89.core.board 6 6 28) rfl rfl 6 _ (by decide)
    (show cpuStep s89 (atIns a.preset 89) = s90 from rfl)
  have p90 : At a.preset e b90 s90 90 := p90
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w77 w78) w79) w80) w81) w82) w83) w84) w85) w86) w87) w88) w89)
  refine ⟨b90,s90,p90,?_,all⟩
  · skip
    rw [accumulate]
    have m4 := he.mask4
    rw [field,SeenSize.ethRead_eq] at m4
    have m8 := he.mask8
    rw [field,SeenSize.ethRead_eq] at m8
    simp (config := {decide := true}) only [getAluSame,getAluOther,s78,s79,s80,s81,s82,s83,s84,s85,s86,s87,s88,s89,s90,hb,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,packed,octets,merge,mask4,mask8,m4,m8] <;> rfl

end Lantern.Proofs.RISCV64.lantern_payload_vote
