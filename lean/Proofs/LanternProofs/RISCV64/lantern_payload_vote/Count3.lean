import LanternProofs.RISCV64.lantern_payload_vote.Group3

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

def count3Trace (e : Env) (a : Args) :=
  [quietEvent e 107,
   quietEvent e 108,
   readEvent e 109 (a.view+16),
   quietEvent e 110,
   quietEvent e 111,
   quietEvent e 112,
   quietEvent e 113,
   quietEvent e 114,
   readEvent e 115 (a.view+24),
   quietEvent e 116,
   quietEvent e 117,
   quietEvent e 118,
   quietEvent e 119]

theorem doCount3 {e : Env} {ref : Lantern.Reference.Memory} {a : Args}
    (he : Entry ref a) (ha : admitted e ref a) {b107 : SailMachine} {s107 : CPU}
    (p107 : At a.preset e b107 s107 107)
    (hb : get s107 28 = nibbles (matching ref a 3))
    (hi : get s107 6 = accumulate ref a 3) :
    ∃ b t, At a.preset e b t 120 ∧
      get t 6 = accumulate ref a 4 ∧
      Fragment e b107 s107 b t (count3Trace e a) := by
  let s108 := aluCpu s107 29 (get s107 28)
  obtain ⟨b108,p108,w107⟩ := liftALU (i := ⟨107,by decide⟩) p107
    (retireAddi _ _ p107.core.agrees p107.core.board 29 28 0) rfl rfl 29 _ (by decide)
    (show cpuStep s107 (atIns a.preset 107) = s108 from by change aluCpu s107 29 (get s107 28+0#64) = s108;rw [BitVec.add_zero])
  have p108 : At a.preset e b108 s108 108 := p108
  let s109 := aluCpu s108 29 (get s108 29 >>> 4)
  obtain ⟨b109,p109,w108⟩ := liftALU (i := ⟨108,by decide⟩) p108
    (retireSrl _ _ p108.core.agrees p108.core.board 29 29 4) rfl rfl 29 _ (by decide)
    (show cpuStep s108 (atIns a.preset 108) = s109 from rfl)
  have p109 : At a.preset e b109 s109 109 := p109
  let s110 := aluCpu s109 31 (addr (u64At ref (a.view+16)))
  obtain ⟨b110,p110,w109⟩ := loadWord he ha (i := ⟨109,by decide⟩) p109 31 16 16 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 16) (by decide) hj) (by decide)
  have p110 : At a.preset e b110 s110 110 := p110
  let s111 := aluCpu s110 29 (get s110 29 &&& get s110 31)
  obtain ⟨b111,p111,w110⟩ := liftALU (i := ⟨110,by decide⟩) p110
    (retireAnd _ _ p110.core.agrees p110.core.board 29 29 31) rfl rfl 29 _ (by decide)
    (show cpuStep s110 (atIns a.preset 110) = s111 from rfl)
  have p111 : At a.preset e b111 s111 111 := p111
  let s112 := aluCpu s111 28 (get s111 28 &&& get s111 31)
  obtain ⟨b112,p112,w111⟩ := liftALU (i := ⟨111,by decide⟩) p111
    (retireAnd _ _ p111.core.agrees p111.core.board 28 28 31) rfl rfl 28 _ (by decide)
    (show cpuStep s111 (atIns a.preset 111) = s112 from rfl)
  have p112 : At a.preset e b112 s112 112 := p112
  let s113 := aluCpu s112 28 (get s112 28 + get s112 29)
  obtain ⟨b113,p113,w112⟩ := liftALU (i := ⟨112,by decide⟩) p112
    (retireAdd _ _ p112.core.agrees p112.core.board 28 28 29) rfl rfl 28 _ (by decide)
    (show cpuStep s112 (atIns a.preset 112) = s113 from rfl)
  have p113 : At a.preset e b113 s113 113 := p113
  let s114 := aluCpu s113 29 (get s113 28)
  obtain ⟨b114,p114,w113⟩ := liftALU (i := ⟨113,by decide⟩) p113
    (retireAddi _ _ p113.core.agrees p113.core.board 29 28 0) rfl rfl 29 _ (by decide)
    (show cpuStep s113 (atIns a.preset 113) = s114 from by change aluCpu s113 29 (get s113 28+0#64) = s114;rw [BitVec.add_zero])
  have p114 : At a.preset e b114 s114 114 := p114
  let s115 := aluCpu s114 29 (get s114 29 >>> 8)
  obtain ⟨b115,p115,w114⟩ := liftALU (i := ⟨114,by decide⟩) p114
    (retireSrl _ _ p114.core.agrees p114.core.board 29 29 8) rfl rfl 29 _ (by decide)
    (show cpuStep s114 (atIns a.preset 114) = s115 from rfl)
  have p115 : At a.preset e b115 s115 115 := p115
  let s116 := aluCpu s115 31 (addr (u64At ref (a.view+24)))
  obtain ⟨b116,p116,w115⟩ := loadWord he ha (i := ⟨115,by decide⟩) p115 31 24 24 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 24) (by decide) hj) (by decide)
  have p116 : At a.preset e b116 s116 116 := p116
  let s117 := aluCpu s116 29 (get s116 29 &&& get s116 31)
  obtain ⟨b117,p117,w116⟩ := liftALU (i := ⟨116,by decide⟩) p116
    (retireAnd _ _ p116.core.agrees p116.core.board 29 29 31) rfl rfl 29 _ (by decide)
    (show cpuStep s116 (atIns a.preset 116) = s117 from rfl)
  have p117 : At a.preset e b117 s117 117 := p117
  let s118 := aluCpu s117 28 (get s117 28 &&& get s117 31)
  obtain ⟨b118,p118,w117⟩ := liftALU (i := ⟨117,by decide⟩) p117
    (retireAnd _ _ p117.core.agrees p117.core.board 28 28 31) rfl rfl 28 _ (by decide)
    (show cpuStep s117 (atIns a.preset 117) = s118 from rfl)
  have p118 : At a.preset e b118 s118 118 := p118
  let s119 := aluCpu s118 28 (get s118 28 + get s118 29)
  obtain ⟨b119,p119,w118⟩ := liftALU (i := ⟨118,by decide⟩) p118
    (retireAdd _ _ p118.core.agrees p118.core.board 28 28 29) rfl rfl 28 _ (by decide)
    (show cpuStep s118 (atIns a.preset 118) = s119 from rfl)
  have p119 : At a.preset e b119 s119 119 := p119
  let s120 := aluCpu s119 6 (get s119 6 + get s119 28)
  obtain ⟨b120,p120,w119⟩ := liftALU (i := ⟨119,by decide⟩) p119
    (retireAdd _ _ p119.core.agrees p119.core.board 6 6 28) rfl rfl 6 _ (by decide)
    (show cpuStep s119 (atIns a.preset 119) = s120 from rfl)
  have p120 : At a.preset e b120 s120 120 := p120
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w107 w108) w109) w110) w111) w112) w113) w114) w115) w116) w117) w118) w119)
  refine ⟨b120,s120,p120,?_,all⟩
  · skip
    rw [accumulate]
    have m4 := he.mask4
    rw [field,SeenSize.ethRead_eq] at m4
    have m8 := he.mask8
    rw [field,SeenSize.ethRead_eq] at m8
    simp (config := {decide := true}) only [getAluSame,getAluOther,s108,s109,s110,s111,s112,s113,s114,s115,s116,s117,s118,s119,s120,hb,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,packed,octets,merge,mask4,mask8,m4,m8] <;> rfl

end Lantern.Proofs.RISCV64.lantern_payload_vote
