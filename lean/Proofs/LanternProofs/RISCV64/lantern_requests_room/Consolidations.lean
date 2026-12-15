import LanternProofs.RISCV64.lantern_requests_room.Withdrawals

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_requests_room

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.RequestsRoom Lantern.Models
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.StoreSlotDivision (Word)
open Lantern.Proofs.RISCV64.lantern_node_pending (addi)

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

open Lantern.Proofs.RequestsRoom

set_option maxHeartbeats 4000000

def consolidationsTrace (e : Env) (a : Args) :=
  [readEvent e 30 (a.view+32),
   readEvent e 31 (a.view+48),
   quietEvent e 32,
   quietEvent e 33,
   readEvent e 34 (a.view+40),
   readEvent e 35 (a.view+96),
   quietEvent e 36,
   quietEvent e 37,
   quietEvent e 38,
   quietEvent e 39]

theorem doConsolidations {e : Env} {ref : Lantern.Reference.Memory} {a : Args}
    (he : Entry ref a) (ha : admitted e ref a) {b30 : SailMachine} {s30 : CPU}
    (p30 : At a.preset e b30 s30 30)
    (hi : get s30 6 = test2 ref a) :
    ∃ b t, At a.preset e b t 40 ∧
      get t 6 = test3 ref a ∧
      Fragment e b30 s30 b t (consolidationsTrace e a) := by
  let s31 := aluCpu s30 29 (addr (u64At ref (a.view+32)))
  obtain ⟨b31,p31,w30⟩ := loadWord he ha (i := ⟨30,by decide⟩) p30 29 32 32 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 32) (by decide) hj) (by decide)
  have p31 : At a.preset e b31 s31 31 := p31
  let s32 := aluCpu s31 28 (addr (u64At ref (a.view+48)))
  obtain ⟨b32,p32,w31⟩ := loadWord he ha (i := ⟨31,by decide⟩) p31 28 48 48 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 48) (by decide) hj) (by decide)
  have p32 : At a.preset e b32 s32 32 := p32
  let s33 := aluCpu s32 28 (get s32 28 - get s32 29)
  obtain ⟨b33,p33,w32⟩ := liftALU (i := ⟨32,by decide⟩) p32
    (retireSub _ _ p32.core.agrees p32.core.board 28 28 29) rfl rfl 28 _ (by decide)
    (show cpuStep s32 (atIns a.preset 32) = s33 from rfl)
  have p33 : At a.preset e b33 s33 33 := p33
  let s34 := aluCpu s33 28 (get s33 28 >>> 3)
  obtain ⟨b34,p34,w33⟩ := liftALU (i := ⟨33,by decide⟩) p33
    (retireSrl _ _ p33.core.agrees p33.core.board 28 28 3) rfl rfl 28 _ (by decide)
    (show cpuStep s33 (atIns a.preset 33) = s34 from rfl)
  have p34 : At a.preset e b34 s34 34 := p34
  let s35 := aluCpu s34 30 (addr (u64At ref (a.view+40)))
  obtain ⟨b35,p35,w34⟩ := loadWord he ha (i := ⟨34,by decide⟩) p34 30 40 40 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 40) (by decide) hj) (by decide)
  have p35 : At a.preset e b35 s35 35 := p35
  let s36 := aluCpu s35 29 (addr (u64At ref (a.view+96)))
  obtain ⟨b36,p36,w35⟩ := loadWord he ha (i := ⟨35,by decide⟩) p35 29 96 96 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 96) (by decide) hj) (by decide)
  have p36 : At a.preset e b36 s36 36 := p36
  let s37 := aluCpu s36 30 (get s36 30 + get s36 29)
  obtain ⟨b37,p37,w36⟩ := liftALU (i := ⟨36,by decide⟩) p36
    (retireAdd _ _ p36.core.agrees p36.core.board 30 30 29) rfl rfl 30 _ (by decide)
    (show cpuStep s36 (atIns a.preset 36) = s37 from rfl)
  have p37 : At a.preset e b37 s37 37 := p37
  let s38 := aluCpu s37 30 (get s37 30 <<< 1)
  obtain ⟨b38,p38,w37⟩ := liftALU (i := ⟨37,by decide⟩) p37
    (retireSll _ _ p37.core.agrees p37.core.board 30 30 1) rfl rfl 30 _ (by decide)
    (show cpuStep s37 (atIns a.preset 37) = s38 from rfl)
  have p38 : At a.preset e b38 s38 38 := p38
  let s39 := aluCpu s38 28 (get s38 28 - get s38 30)
  obtain ⟨b39,p39,w38⟩ := liftALU (i := ⟨38,by decide⟩) p38
    (retireSub _ _ p38.core.agrees p38.core.board 28 28 30) rfl rfl 28 _ (by decide)
    (show cpuStep s38 (atIns a.preset 38) = s39 from rfl)
  have p39 : At a.preset e b39 s39 39 := p39
  let s40 := aluCpu s39 6 (get s39 6 ||| get s39 28)
  obtain ⟨b40,p40,w39⟩ := liftALU (i := ⟨39,by decide⟩) p39
    (retireOr _ _ p39.core.agrees p39.core.board 6 6 28) rfl rfl 6 _ (by decide)
    (show cpuStep s39 (atIns a.preset 39) = s40 from rfl)
  have p40 : At a.preset e b40 s40 40 := p40
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w30 w31) w32) w33) w34) w35) w36) w37) w38) w39)
  refine ⟨b40,s40,p40,?_,all⟩
  · skip
    simp (config := {decide := true}) only [getAluSame,getAluOther,s31,s32,s33,s34,s35,s36,s37,s38,s39,s40,hi,test3,difference,field,SeenSize.ethRead_eq,scale,BitVec.ofNat_add,BitVec.add_assoc] <;> rfl

end Lantern.Proofs.RISCV64.lantern_requests_room
