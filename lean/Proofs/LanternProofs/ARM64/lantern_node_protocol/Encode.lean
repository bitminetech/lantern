import LanternProofs.ARM64.lantern_node_protocol.Method

namespace Lantern.Proofs.ARM64.lantern_node_protocol

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.NodeProtocol Lantern.Models
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 4096
set_option maxHeartbeats 9000000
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

theorem doEncode {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {s33 : State}
    (p33 : At e s33 33)
    (hw : get s33 15 = validMask (addr (key m a)))
    (hu : get s33 13 = selected (addr (key m a)) <<< 1)
    (hb : get s33 12 = methodWord (addr (key m a))) :
    ∃ t, At e t 44 ∧
      get t 12 = addr (resultWord m a) ∧
      get t 11 = addr (resultSize m a) ∧
      Fragment e s33 t (encodeTrace e) := by
  let s34 := (put s33 14 (577)).advancePC
  have p34 : At e s34 34 := (p33.write (d := 14) (by decide) _).next
  have w33 := quietStep (i := ⟨33,by decide⟩) ha p33.frame p33.pc rfl rfl
    (show eval a.preset e.prog 33 s33 = s34 from movZStep _ _ 14 577) ⟨rfl,rfl⟩
  let s35 := (put s34 14 (get s34 14 <<< 12)).advancePC
  have p35 : At e s35 35 := (p34.write (d := 14) (by decide) _).next
  have w34 := quietStep (i := ⟨34,by decide⟩) ha p34.frame p34.pc rfl rfl
    (show eval a.preset e.prog 34 s34 = s35 from rfl) ⟨rfl,rfl⟩
  let s36 := (put s35 14 (get s35 14 + 127)).advancePC
  have p36 : At e s36 36 := (p35.write (d := 14) (by decide) _).next
  have w35 := quietStep (i := ⟨35,by decide⟩) ha p35.frame p35.pc rfl rfl
    (show eval a.preset e.prog 35 s35 = s36 from increase _ _ 14 127) ⟨rfl,rfl⟩
  let s37 := (put s36 14 (get s36 14 + 127)).advancePC
  have p37 : At e s37 37 := (p36.write (d := 14) (by decide) _).next
  have w36 := quietStep (i := ⟨36,by decide⟩) ha p36.frame p36.pc rfl rfl
    (show eval a.preset e.prog 36 s36 = s37 from increase _ _ 14 127) ⟨rfl,rfl⟩
  let s38 := (put s37 14 (get s37 14 + 6)).advancePC
  have p38 : At e s38 38 := (p37.write (d := 14) (by decide) _).next
  have w37 := quietStep (i := ⟨37,by decide⟩) ha p37.frame p37.pc rfl rfl
    (show eval a.preset e.prog 37 s37 = s38 from increase _ _ 14 6) ⟨rfl,rfl⟩
  let s39 := (put s38 14 (get s38 14 >>> ((get s38 13).toNat % 64))).advancePC
  have p39 : At e s39 39 := (p38.write (d := 14) (by decide) _).next
  have w38 := quietStep (i := ⟨38,by decide⟩) ha p38.frame p38.pc rfl rfl
    (show eval a.preset e.prog 38 s38 = s39 from rfl) ⟨rfl,rfl⟩
  let s40 := (put s39 13 (3)).advancePC
  have p40 : At e s40 40 := (p39.write (d := 13) (by decide) _).next
  have w39 := quietStep (i := ⟨39,by decide⟩) ha p39.frame p39.pc rfl rfl
    (show eval a.preset e.prog 39 s39 = s40 from movZStep _ _ 13 3) ⟨rfl,rfl⟩
  let s41 := (put s40 14 (get s40 14 &&& get s40 13)).advancePC
  have p41 : At e s41 41 := (p40.write (d := 14) (by decide) _).next
  have w40 := quietStep (i := ⟨40,by decide⟩) ha p40.frame p40.pc rfl rfl
    (show eval a.preset e.prog 40 s40 = s41 from regAnd _ _ 14 13) ⟨rfl,rfl⟩
  let s42 := (put s41 14 (get s41 14 + 1)).advancePC
  have p42 : At e s42 42 := (p41.write (d := 14) (by decide) _).next
  have w41 := quietStep (i := ⟨41,by decide⟩) ha p41.frame p41.pc rfl rfl
    (show eval a.preset e.prog 41 s41 = s42 from increase _ _ 14 1) ⟨rfl,rfl⟩
  let s43 := (put s42 14 (get s42 14 &&& get s42 15)).advancePC
  have p43 : At e s43 43 := (p42.write (d := 14) (by decide) _).next
  have w42 := quietStep (i := ⟨42,by decide⟩) ha p42.frame p42.pc rfl rfl
    (show eval a.preset e.prog 42 s42 = s43 from regAnd _ _ 14 15) ⟨rfl,rfl⟩
  let s44 := (put s43 11 (get s43 14)).advancePC
  have p44 : At e s44 44 := (p43.write (d := 11) (by decide) _).next
  have w43 := quietStep (i := ⟨43,by decide⟩) ha p43.frame p43.pc rfl rfl
    (show eval a.preset e.prog 43 s43 = s44 from regCopy _ _ 11 14) ⟨rfl,rfl⟩
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w33 w34) w35) w36) w37) w38) w39) w40) w41) w42) w43)
  refine ⟨s44,p44,?_,?_,all⟩
  · rw [show addr (resultWord m a) = methodWord (addr (key m a)) from (Lantern.Proofs.NodeProtocol.decode (key m a) (DbSize.u64At_lt _ _)).1.symm]
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s34,s35,s36,s37,s38,s39,s40,s41,s42,s43,s44,hw,hu,hb] <;> rfl
  · rw [show addr (resultSize m a) = versionWord (addr (key m a)) from (Lantern.Proofs.NodeProtocol.decode (key m a) (DbSize.u64At_lt _ _)).2.1.symm]
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s34,s35,s36,s37,s38,s39,s40,s41,s42,s43,s44,hw,hu,hb] <;> rfl

end Lantern.Proofs.ARM64.lantern_node_protocol
