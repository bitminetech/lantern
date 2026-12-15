import LanternProofs.ARM64.lantern_node_protocol.Steps

namespace Lantern.Proofs.ARM64.lantern_node_protocol

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.NodeProtocol Lantern.Models
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 4096
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.NodeProtocol

def selectTrace (e : Env) (a : Args) :=
  [readEvent e 0 (a.view+0),
   quietEvent e 1,
   quietEvent e 2,
   quietEvent e 3,
   quietEvent e 4,
   quietEvent e 5,
   quietEvent e 6,
   quietEvent e 7,
   quietEvent e 8,
   quietEvent e 9]

theorem doSelect {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a)  :
    ∃ t, At e t 10 ∧
      get t 10 = selected (addr (key m a)) ∧
      get t 15 = validMask (addr (key m a)) ∧
      get t 12 = selected (addr (key m a)) + 1 ∧
      Fragment e e.state t (selectTrace e a) := by
  let s0 := e.state
  have p0 : At e s0 0 := ⟨CoreFrame.refl _, by
    change e.state.pc = e.base + addr 0
    simpa only [ha.1.offset] using ha.2.pc⟩
  let s1 := (put s0 10 (addr (u64At m (a.view+0)))).advancePC
  have p1 : At e s1 1 := (p0.write (d := 10) (by decide) _).next
  have w0 := readWordStep (i := ⟨0,by decide⟩) ha p0 (reg := 10) (off := 0) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s2 := (put s1 15 (21)).advancePC
  have p2 : At e s2 2 := (p1.write (d := 15) (by decide) _).next
  have w1 := quietStep (i := ⟨1,by decide⟩) ha p1.frame p1.pc rfl rfl
    (show eval a.preset e.prog 1 s1 = s2 from movZStep _ _ 15 21) ⟨rfl,rfl⟩
  let s3 := (put s2 15 (get s2 15 - get s2 10)).advancePC
  have p3 : At e s3 3 := (p2.write (d := 15) (by decide) _).next
  have w2 := quietStep (i := ⟨2,by decide⟩) ha p2.frame p2.pc rfl rfl
    (show eval a.preset e.prog 2 s2 = s3 from subRegStep ..) ⟨rfl,rfl⟩
  let s4 := (put s3 15 (get s3 15 ||| get s3 10)).advancePC
  have p4 : At e s4 4 := (p3.write (d := 15) (by decide) _).next
  have w3 := quietStep (i := ⟨3,by decide⟩) ha p3.frame p3.pc rfl rfl
    (show eval a.preset e.prog 3 s3 = s4 from regOr _ _ 15 10) ⟨rfl,rfl⟩
  let s5 := (put s4 15 (get s4 15 >>> 63)).advancePC
  have p5 : At e s5 5 := (p4.write (d := 15) (by decide) _).next
  have w4 := quietStep (i := ⟨4,by decide⟩) ha p4.frame p4.pc rfl rfl
    (show eval a.preset e.prog 4 s4 = s5 from rfl) ⟨rfl,rfl⟩
  let s6 := (put s5 13 (1)).advancePC
  have p6 : At e s6 6 := (p5.write (d := 13) (by decide) _).next
  have w5 := quietStep (i := ⟨5,by decide⟩) ha p5.frame p5.pc rfl rfl
    (show eval a.preset e.prog 5 s5 = s6 from movZStep _ _ 13 1) ⟨rfl,rfl⟩
  let s7 := (put s6 15 (get s6 15 - get s6 13)).advancePC
  have p7 : At e s7 7 := (p6.write (d := 15) (by decide) _).next
  have w6 := quietStep (i := ⟨6,by decide⟩) ha p6.frame p6.pc rfl rfl
    (show eval a.preset e.prog 6 s6 = s7 from subRegStep ..) ⟨rfl,rfl⟩
  let s8 := (put s7 10 (get s7 10 &&& get s7 15)).advancePC
  have p8 : At e s8 8 := (p7.write (d := 10) (by decide) _).next
  have w7 := quietStep (i := ⟨7,by decide⟩) ha p7.frame p7.pc rfl rfl
    (show eval a.preset e.prog 7 s7 = s8 from regAnd _ _ 10 15) ⟨rfl,rfl⟩
  let s9 := (put s8 12 (get s8 10)).advancePC
  have p9 : At e s9 9 := (p8.write (d := 12) (by decide) _).next
  have w8 := quietStep (i := ⟨8,by decide⟩) ha p8.frame p8.pc rfl rfl
    (show eval a.preset e.prog 8 s8 = s9 from regCopy _ _ 12 10) ⟨rfl,rfl⟩
  let s10 := (put s9 12 (get s9 12 + 1)).advancePC
  have p10 : At e s10 10 := (p9.write (d := 12) (by decide) _).next
  have w9 := quietStep (i := ⟨9,by decide⟩) ha p9.frame p9.pc rfl rfl
    (show eval a.preset e.prog 9 s9 = s10 from increase _ _ 12 1) ⟨rfl,rfl⟩
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w0 w1) w2) w3) w4) w5) w6) w7) w8) w9)
  refine ⟨s10,p10,?_,?_,?_,all⟩
  · skip
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10] <;> rfl
  · skip
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10] <;> rfl
  · skip
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10] <;> rfl

end Lantern.Proofs.ARM64.lantern_node_protocol
