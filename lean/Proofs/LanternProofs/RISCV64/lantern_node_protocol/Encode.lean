import LanternProofs.RISCV64.lantern_node_protocol.Method

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_node_protocol

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodeProtocol Lantern.Models
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.StoreSlotDivision (Word)
open Lantern.Proofs.RISCV64.lantern_node_pending (addi)

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

open Lantern.Proofs.NodeProtocol

def encodeTrace (e : Env) :=
  [quietEvent e 33,
   quietEvent e 34,
   quietEvent e 35,
   quietEvent e 36,
   quietEvent e 37,
   quietEvent e 38,
   quietEvent e 39,
   quietEvent e 40,
   quietEvent e 41,
   quietEvent e 42,
   quietEvent e 43]

theorem doEncode {e : Env} {ref : Lantern.Reference.Memory} {a : Args}
    {b33 : SailMachine} {s33 : CPU}
    (p33 : At a.preset e b33 s33 33)
    (hw : get s33 31 = validMask (addr (key ref a)))
    (hu : get s33 29 = selected (addr (key ref a)) <<< 1)
    (hb : get s33 28 = methodWord (addr (key ref a))) :
    ∃ b t, At a.preset e b t 44 ∧
      get t 28 = addr (resultWord ref a) ∧
      get t 7 = addr (resultSize ref a) ∧
      Fragment e b33 s33 b t (encodeTrace e) := by
  let s34 := aluCpu s33 30 (577)
  obtain ⟨b34,p34,w33⟩ := liftALU (i := ⟨33,by decide⟩) p33
    (retireAddi _ _ p33.core.agrees p33.core.board 30 0 577) rfl rfl 30 _ (by decide)
    (show cpuStep s33 (atIns a.preset 33) = s34 from rfl)
  have p34 : At a.preset e b34 s34 34 := p34
  let s35 := aluCpu s34 30 (get s34 30 <<< 12)
  obtain ⟨b35,p35,w34⟩ := liftALU (i := ⟨34,by decide⟩) p34
    (retireSll _ _ p34.core.agrees p34.core.board 30 30 12) rfl rfl 30 _ (by decide)
    (show cpuStep s34 (atIns a.preset 34) = s35 from rfl)
  have p35 : At a.preset e b35 s35 35 := p35
  let s36 := aluCpu s35 30 (get s35 30 + 127)
  obtain ⟨b36,p36,w35⟩ := liftALU (i := ⟨35,by decide⟩) p35
    (retireAddi _ _ p35.core.agrees p35.core.board 30 30 127) rfl rfl 30 _ (by decide)
    (show cpuStep s35 (atIns a.preset 35) = s36 from rfl)
  have p36 : At a.preset e b36 s36 36 := p36
  let s37 := aluCpu s36 30 (get s36 30 + 127)
  obtain ⟨b37,p37,w36⟩ := liftALU (i := ⟨36,by decide⟩) p36
    (retireAddi _ _ p36.core.agrees p36.core.board 30 30 127) rfl rfl 30 _ (by decide)
    (show cpuStep s36 (atIns a.preset 36) = s37 from rfl)
  have p37 : At a.preset e b37 s37 37 := p37
  let s38 := aluCpu s37 30 (get s37 30 + 6)
  obtain ⟨b38,p38,w37⟩ := liftALU (i := ⟨37,by decide⟩) p37
    (retireAddi _ _ p37.core.agrees p37.core.board 30 30 6) rfl rfl 30 _ (by decide)
    (show cpuStep s37 (atIns a.preset 37) = s38 from rfl)
  have p38 : At a.preset e b38 s38 38 := p38
  let s39 := aluCpu s38 30 (get s38 30 >>> ((get s38 29).toNat % 64))
  obtain ⟨b39,p39,w38⟩ := liftALU (i := ⟨38,by decide⟩) p38
    (retireRight _ _ p38.core.agrees p38.core.board 30 30 29) rfl rfl 30 _ (by decide)
    (show cpuStep s38 (atIns a.preset 38) = s39 from rfl)
  have p39 : At a.preset e b39 s39 39 := p39
  let s40 := aluCpu s39 29 (3)
  obtain ⟨b40,p40,w39⟩ := liftALU (i := ⟨39,by decide⟩) p39
    (retireAddi _ _ p39.core.agrees p39.core.board 29 0 3) rfl rfl 29 _ (by decide)
    (show cpuStep s39 (atIns a.preset 39) = s40 from rfl)
  have p40 : At a.preset e b40 s40 40 := p40
  let s41 := aluCpu s40 30 (get s40 30 &&& get s40 29)
  obtain ⟨b41,p41,w40⟩ := liftALU (i := ⟨40,by decide⟩) p40
    (retireAnd _ _ p40.core.agrees p40.core.board 30 30 29) rfl rfl 30 _ (by decide)
    (show cpuStep s40 (atIns a.preset 40) = s41 from rfl)
  have p41 : At a.preset e b41 s41 41 := p41
  let s42 := aluCpu s41 30 (get s41 30 + 1)
  obtain ⟨b42,p42,w41⟩ := liftALU (i := ⟨41,by decide⟩) p41
    (retireAddi _ _ p41.core.agrees p41.core.board 30 30 1) rfl rfl 30 _ (by decide)
    (show cpuStep s41 (atIns a.preset 41) = s42 from rfl)
  have p42 : At a.preset e b42 s42 42 := p42
  let s43 := aluCpu s42 30 (get s42 30 &&& get s42 31)
  obtain ⟨b43,p43,w42⟩ := liftALU (i := ⟨42,by decide⟩) p42
    (retireAnd _ _ p42.core.agrees p42.core.board 30 30 31) rfl rfl 30 _ (by decide)
    (show cpuStep s42 (atIns a.preset 42) = s43 from rfl)
  have p43 : At a.preset e b43 s43 43 := p43
  let s44 := aluCpu s43 7 (get s43 30)
  obtain ⟨b44,p44,w43⟩ := liftALU (i := ⟨43,by decide⟩) p43
    (retireAddi _ _ p43.core.agrees p43.core.board 7 30 0) rfl rfl 7 _ (by decide)
    (show cpuStep s43 (atIns a.preset 43) = s44 from by change aluCpu s43 7 (get s43 30+0#64) = s44;rw [BitVec.add_zero])
  have p44 : At a.preset e b44 s44 44 := p44
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w33 w34) w35) w36) w37) w38) w39) w40) w41) w42) w43)
  refine ⟨b44,s44,p44,?_,?_,all⟩
  · rw [show addr (resultWord ref a) = methodWord (addr (key ref a)) from (Lantern.Proofs.NodeProtocol.decode (key ref a) (DbSize.u64At_lt _ _)).1.symm]
    simp (config := {decide := true}) only [getAluSame,getAluOther,s34,s35,s36,s37,s38,s39,s40,s41,s42,s43,s44,hw,hu,hb] <;> rfl
  · rw [show addr (resultSize ref a) = versionWord (addr (key ref a)) from (Lantern.Proofs.NodeProtocol.decode (key ref a) (DbSize.u64At_lt _ _)).2.1.symm]
    simp (config := {decide := true}) only [getAluSame,getAluOther,s34,s35,s36,s37,s38,s39,s40,s41,s42,s43,s44,hw,hu,hb] <;> rfl

end Lantern.Proofs.RISCV64.lantern_node_protocol
