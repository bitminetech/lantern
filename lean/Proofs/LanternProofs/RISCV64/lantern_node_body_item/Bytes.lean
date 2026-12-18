import LanternProofs.NodeBodyItemStores
import LanternProofs.RISCV64.lantern_node_body_item.Body

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_node_body_item

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodeBodyItem Lantern.Models
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.StoreSlotDivision
open Lantern.Proofs.RISCV64.lantern_node_pending (addi)

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

open Lantern.Proofs.NodeBodyItem
variable {e : Env} {ref : Lantern.Reference.Memory} {a : Args} {b : SailMachine} {s : CPU}

private theorem addrPlusR (x y : Nat) : addr x + addr y = addr (x+y) := (BitVec.ofNat_add ..).symm

theorem collect12 (he : Entry ref a) (ha : admitted e ref a)
    (p12 : At a.preset e b s 12) (off : Nat)
    (ptr : get s 28 + addr 80 = addr (a.view+off)) (fit : off+4 ≤ size ref a) :
    ∃ b' t, At a.preset e b' t 22 ∧ get t 7 = addr (offset ref (a.view+off)) ∧
      (∀ r : Reg, r ≠ 7 → r ≠ 31 → get t r = get s r) ∧
      Fragment e b s b' t
      ([smallRead e 12 (a.view+(off+0)) 1, smallRead e 13 (a.view+(off+1)) 1, quietEvent e 14,
   quietEvent e 15, smallRead e 16 (a.view+(off+2)) 1, quietEvent e 17,
   quietEvent e 18, smallRead e 19 (a.view+(off+3)) 1, quietEvent e 20,
   quietEvent e 21]) := by
  let s12 := s
  let s13 := aluCpu s12 7 ((ref (addr (a.view+(off+0)))).zeroExtend 64)
  have loc12 : s12.reg 28 + (80 : BitVec 12).signExtend 64 = addr (a.view+(off+0)) := by
    change get s12 28 + addr (80+0) = _
    rw [show get s12 28 = get s 28 by simp (config := {decide := true}) only [s12,getAluOther,getAluSame,getBranch,wordZero]]
    rw [← addrPlusR, ← BitVec.add_assoc,ptr,addrPlusR,Nat.add_assoc]
  obtain ⟨b13,p13,w12⟩ := read1Step he ha (i := ⟨12,by decide⟩) p12 7 (off+0) 80
    rfl loc12 (by omega) (by omega) (fun _ hj => inView he (by omega) (by omega) hj) (by decide)
  have p13 : At a.preset e b13 s13 13 := p13
  let s14 := aluCpu s13 31 ((ref (addr (a.view+(off+1)))).zeroExtend 64)
  have loc13 : s13.reg 28 + (81 : BitVec 12).signExtend 64 = addr (a.view+(off+1)) := by
    change get s13 28 + addr (80+1) = _
    rw [show get s13 28 = get s 28 by simp (config := {decide := true}) only [s13,s12,getAluOther,getAluSame,getBranch,wordZero]]
    rw [← addrPlusR, ← BitVec.add_assoc,ptr,addrPlusR,Nat.add_assoc]
  obtain ⟨b14,p14,w13⟩ := read1Step he ha (i := ⟨13,by decide⟩) p13 31 (off+1) 81
    rfl loc13 (by omega) (by omega) (fun _ hj => inView he (by omega) (by omega) hj) (by decide)
  have p14 : At a.preset e b14 s14 14 := p14
  let s15 := aluCpu s14 31 (get s14 31 <<< (8:Nat))
  obtain ⟨b15,p15,w14⟩ := liftALU (i := ⟨14,by decide⟩) p14
    (retireSll _ _ p14.core.agrees p14.core.board 31 31 8) rfl rfl 31 _ (by decide)
    (show cpuStep s14 (atIns a.preset 14) = s15 from rfl)
  have p15 : At a.preset e b15 s15 15 := p15
  let s16 := aluCpu s15 7 (get s15 7 ||| get s15 31)
  obtain ⟨b16,p16,w15⟩ := liftALU (i := ⟨15,by decide⟩) p15
    (retireOr _ _ p15.core.agrees p15.core.board 7 7 31) rfl rfl 7 _ (by decide)
    (show cpuStep s15 (atIns a.preset 15) = s16 from rfl)
  have p16 : At a.preset e b16 s16 16 := p16
  let s17 := aluCpu s16 31 ((ref (addr (a.view+(off+2)))).zeroExtend 64)
  have loc16 : s16.reg 28 + (82 : BitVec 12).signExtend 64 = addr (a.view+(off+2)) := by
    change get s16 28 + addr (80+2) = _
    rw [show get s16 28 = get s 28 by simp (config := {decide := true}) only [s16,s15,s14,s13,s12,getAluOther,getAluSame,getBranch,wordZero]]
    rw [← addrPlusR, ← BitVec.add_assoc,ptr,addrPlusR,Nat.add_assoc]
  obtain ⟨b17,p17,w16⟩ := read1Step he ha (i := ⟨16,by decide⟩) p16 31 (off+2) 82
    rfl loc16 (by omega) (by omega) (fun _ hj => inView he (by omega) (by omega) hj) (by decide)
  have p17 : At a.preset e b17 s17 17 := p17
  let s18 := aluCpu s17 31 (get s17 31 <<< (16:Nat))
  obtain ⟨b18,p18,w17⟩ := liftALU (i := ⟨17,by decide⟩) p17
    (retireSll _ _ p17.core.agrees p17.core.board 31 31 16) rfl rfl 31 _ (by decide)
    (show cpuStep s17 (atIns a.preset 17) = s18 from rfl)
  have p18 : At a.preset e b18 s18 18 := p18
  let s19 := aluCpu s18 7 (get s18 7 ||| get s18 31)
  obtain ⟨b19,p19,w18⟩ := liftALU (i := ⟨18,by decide⟩) p18
    (retireOr _ _ p18.core.agrees p18.core.board 7 7 31) rfl rfl 7 _ (by decide)
    (show cpuStep s18 (atIns a.preset 18) = s19 from rfl)
  have p19 : At a.preset e b19 s19 19 := p19
  let s20 := aluCpu s19 31 ((ref (addr (a.view+(off+3)))).zeroExtend 64)
  have loc19 : s19.reg 28 + (83 : BitVec 12).signExtend 64 = addr (a.view+(off+3)) := by
    change get s19 28 + addr (80+3) = _
    rw [show get s19 28 = get s 28 by simp (config := {decide := true}) only [s19,s18,s17,s16,s15,s14,s13,s12,getAluOther,getAluSame,getBranch,wordZero]]
    rw [← addrPlusR, ← BitVec.add_assoc,ptr,addrPlusR,Nat.add_assoc]
  obtain ⟨b20,p20,w19⟩ := read1Step he ha (i := ⟨19,by decide⟩) p19 31 (off+3) 83
    rfl loc19 (by omega) (by omega) (fun _ hj => inView he (by omega) (by omega) hj) (by decide)
  have p20 : At a.preset e b20 s20 20 := p20
  let s21 := aluCpu s20 31 (get s20 31 <<< (24:Nat))
  obtain ⟨b21,p21,w20⟩ := liftALU (i := ⟨20,by decide⟩) p20
    (retireSll _ _ p20.core.agrees p20.core.board 31 31 24) rfl rfl 31 _ (by decide)
    (show cpuStep s20 (atIns a.preset 20) = s21 from rfl)
  have p21 : At a.preset e b21 s21 21 := p21
  let s22 := aluCpu s21 7 (get s21 7 ||| get s21 31)
  obtain ⟨b22,p22,w21⟩ := liftALU (i := ⟨21,by decide⟩) p21
    (retireOr _ _ p21.core.agrees p21.core.board 7 7 31) rfl rfl 7 _ (by decide)
    (show cpuStep s21 (atIns a.preset 21) = s22 from rfl)
  have p22 : At a.preset e b22 s22 22 := p22
  refine ⟨_,s22,p22,?_,?_,?_⟩
  · simp (config := {decide := true}) only [s22,s21,s20,s19,s18,s17,s16,s15,s14,s13,getAluOther,getAluSame,getBranch,wordZero]
    have fit4 : Fits (a.view+off) 4 := by have := he.viewFits;unfold Fits at *;omega
    rw [packOffset,← offsetEq ref _ fit4]
    unfold read32Mem
    rw [show (1#64) = addr 1 from rfl,show (2#64) = addr 2 from rfl,show (3#64) = addr 3 from rfl,
      addrPlusR,addrPlusR,addrPlusR]
    simp only [Nat.add_assoc,Nat.add_zero]
    rfl
  · intro r hr ht
    simp (config := {decide := true}) only [s22,s21,s20,s19,s18,s17,s16,s15,s14,s13,s12,getAluOther,getAluSame,getBranch,wordZero,getAluOther _ _ _ _ hr,getAluOther _ _ _ _ ht]
  · exact (fragmentAppend w12 (fragmentAppend w13 (fragmentAppend w14 (fragmentAppend w15 (fragmentAppend w16 (fragmentAppend w17 (fragmentAppend w18 (fragmentAppend w19 (fragmentAppend w20 w21)))))))))

theorem collect30 (he : Entry ref a) (ha : admitted e ref a)
    (p30 : At a.preset e b s 30) (off : Nat)
    (ptr : get s 28 + addr 204 = addr (a.view+off)) (fit : off+4 ≤ size ref a) :
    ∃ b' t, At a.preset e b' t 40 ∧ get t 30 = addr (offset ref (a.view+off)) ∧
      (∀ r : Reg, r ≠ 30 → r ≠ 31 → get t r = get s r) ∧
      Fragment e b s b' t
      ([smallRead e 30 (a.view+(off+0)) 1, smallRead e 31 (a.view+(off+1)) 1, quietEvent e 32,
   quietEvent e 33, smallRead e 34 (a.view+(off+2)) 1, quietEvent e 35,
   quietEvent e 36, smallRead e 37 (a.view+(off+3)) 1, quietEvent e 38,
   quietEvent e 39]) := by
  let s30 := s
  let s31 := aluCpu s30 30 ((ref (addr (a.view+(off+0)))).zeroExtend 64)
  have loc30 : s30.reg 28 + (204 : BitVec 12).signExtend 64 = addr (a.view+(off+0)) := by
    change get s30 28 + addr (204+0) = _
    rw [show get s30 28 = get s 28 by simp (config := {decide := true}) only [s30,getAluOther,getAluSame,getBranch,wordZero]]
    rw [← addrPlusR, ← BitVec.add_assoc,ptr,addrPlusR,Nat.add_assoc]
  obtain ⟨b31,p31,w30⟩ := read1Step he ha (i := ⟨30,by decide⟩) p30 30 (off+0) 204
    rfl loc30 (by omega) (by omega) (fun _ hj => inView he (by omega) (by omega) hj) (by decide)
  have p31 : At a.preset e b31 s31 31 := p31
  let s32 := aluCpu s31 31 ((ref (addr (a.view+(off+1)))).zeroExtend 64)
  have loc31 : s31.reg 28 + (205 : BitVec 12).signExtend 64 = addr (a.view+(off+1)) := by
    change get s31 28 + addr (204+1) = _
    rw [show get s31 28 = get s 28 by simp (config := {decide := true}) only [s31,s30,getAluOther,getAluSame,getBranch,wordZero]]
    rw [← addrPlusR, ← BitVec.add_assoc,ptr,addrPlusR,Nat.add_assoc]
  obtain ⟨b32,p32,w31⟩ := read1Step he ha (i := ⟨31,by decide⟩) p31 31 (off+1) 205
    rfl loc31 (by omega) (by omega) (fun _ hj => inView he (by omega) (by omega) hj) (by decide)
  have p32 : At a.preset e b32 s32 32 := p32
  let s33 := aluCpu s32 31 (get s32 31 <<< (8:Nat))
  obtain ⟨b33,p33,w32⟩ := liftALU (i := ⟨32,by decide⟩) p32
    (retireSll _ _ p32.core.agrees p32.core.board 31 31 8) rfl rfl 31 _ (by decide)
    (show cpuStep s32 (atIns a.preset 32) = s33 from rfl)
  have p33 : At a.preset e b33 s33 33 := p33
  let s34 := aluCpu s33 30 (get s33 30 ||| get s33 31)
  obtain ⟨b34,p34,w33⟩ := liftALU (i := ⟨33,by decide⟩) p33
    (retireOr _ _ p33.core.agrees p33.core.board 30 30 31) rfl rfl 30 _ (by decide)
    (show cpuStep s33 (atIns a.preset 33) = s34 from rfl)
  have p34 : At a.preset e b34 s34 34 := p34
  let s35 := aluCpu s34 31 ((ref (addr (a.view+(off+2)))).zeroExtend 64)
  have loc34 : s34.reg 28 + (206 : BitVec 12).signExtend 64 = addr (a.view+(off+2)) := by
    change get s34 28 + addr (204+2) = _
    rw [show get s34 28 = get s 28 by simp (config := {decide := true}) only [s34,s33,s32,s31,s30,getAluOther,getAluSame,getBranch,wordZero]]
    rw [← addrPlusR, ← BitVec.add_assoc,ptr,addrPlusR,Nat.add_assoc]
  obtain ⟨b35,p35,w34⟩ := read1Step he ha (i := ⟨34,by decide⟩) p34 31 (off+2) 206
    rfl loc34 (by omega) (by omega) (fun _ hj => inView he (by omega) (by omega) hj) (by decide)
  have p35 : At a.preset e b35 s35 35 := p35
  let s36 := aluCpu s35 31 (get s35 31 <<< (16:Nat))
  obtain ⟨b36,p36,w35⟩ := liftALU (i := ⟨35,by decide⟩) p35
    (retireSll _ _ p35.core.agrees p35.core.board 31 31 16) rfl rfl 31 _ (by decide)
    (show cpuStep s35 (atIns a.preset 35) = s36 from rfl)
  have p36 : At a.preset e b36 s36 36 := p36
  let s37 := aluCpu s36 30 (get s36 30 ||| get s36 31)
  obtain ⟨b37,p37,w36⟩ := liftALU (i := ⟨36,by decide⟩) p36
    (retireOr _ _ p36.core.agrees p36.core.board 30 30 31) rfl rfl 30 _ (by decide)
    (show cpuStep s36 (atIns a.preset 36) = s37 from rfl)
  have p37 : At a.preset e b37 s37 37 := p37
  let s38 := aluCpu s37 31 ((ref (addr (a.view+(off+3)))).zeroExtend 64)
  have loc37 : s37.reg 28 + (207 : BitVec 12).signExtend 64 = addr (a.view+(off+3)) := by
    change get s37 28 + addr (204+3) = _
    rw [show get s37 28 = get s 28 by simp (config := {decide := true}) only [s37,s36,s35,s34,s33,s32,s31,s30,getAluOther,getAluSame,getBranch,wordZero]]
    rw [← addrPlusR, ← BitVec.add_assoc,ptr,addrPlusR,Nat.add_assoc]
  obtain ⟨b38,p38,w37⟩ := read1Step he ha (i := ⟨37,by decide⟩) p37 31 (off+3) 207
    rfl loc37 (by omega) (by omega) (fun _ hj => inView he (by omega) (by omega) hj) (by decide)
  have p38 : At a.preset e b38 s38 38 := p38
  let s39 := aluCpu s38 31 (get s38 31 <<< (24:Nat))
  obtain ⟨b39,p39,w38⟩ := liftALU (i := ⟨38,by decide⟩) p38
    (retireSll _ _ p38.core.agrees p38.core.board 31 31 24) rfl rfl 31 _ (by decide)
    (show cpuStep s38 (atIns a.preset 38) = s39 from rfl)
  have p39 : At a.preset e b39 s39 39 := p39
  let s40 := aluCpu s39 30 (get s39 30 ||| get s39 31)
  obtain ⟨b40,p40,w39⟩ := liftALU (i := ⟨39,by decide⟩) p39
    (retireOr _ _ p39.core.agrees p39.core.board 30 30 31) rfl rfl 30 _ (by decide)
    (show cpuStep s39 (atIns a.preset 39) = s40 from rfl)
  have p40 : At a.preset e b40 s40 40 := p40
  refine ⟨_,s40,p40,?_,?_,?_⟩
  · simp (config := {decide := true}) only [s40,s39,s38,s37,s36,s35,s34,s33,s32,s31,getAluOther,getAluSame,getBranch,wordZero]
    have fit4 : Fits (a.view+off) 4 := by have := he.viewFits;unfold Fits at *;omega
    rw [packOffset,← offsetEq ref _ fit4]
    unfold read32Mem
    rw [show (1#64) = addr 1 from rfl,show (2#64) = addr 2 from rfl,show (3#64) = addr 3 from rfl,
      addrPlusR,addrPlusR,addrPlusR]
    simp only [Nat.add_assoc,Nat.add_zero]
    rfl
  · intro r hr ht
    simp (config := {decide := true}) only [s40,s39,s38,s37,s36,s35,s34,s33,s32,s31,s30,getAluOther,getAluSame,getBranch,wordZero,getAluOther _ _ _ _ hr,getAluOther _ _ _ _ ht]
  · exact (fragmentAppend w30 (fragmentAppend w31 (fragmentAppend w32 (fragmentAppend w33 (fragmentAppend w34 (fragmentAppend w35 (fragmentAppend w36 (fragmentAppend w37 (fragmentAppend w38 w39)))))))))

theorem collect40 (he : Entry ref a) (ha : admitted e ref a)
    (p40 : At a.preset e b s 40) (off : Nat)
    (ptr : get s 28 + addr 208 = addr (a.view+off)) (fit : off+4 ≤ size ref a) :
    ∃ b' t, At a.preset e b' t 50 ∧ get t 7 = addr (offset ref (a.view+off)) ∧
      (∀ r : Reg, r ≠ 7 → r ≠ 31 → get t r = get s r) ∧
      Fragment e b s b' t
      ([smallRead e 40 (a.view+(off+0)) 1, smallRead e 41 (a.view+(off+1)) 1, quietEvent e 42,
   quietEvent e 43, smallRead e 44 (a.view+(off+2)) 1, quietEvent e 45,
   quietEvent e 46, smallRead e 47 (a.view+(off+3)) 1, quietEvent e 48,
   quietEvent e 49]) := by
  let s40 := s
  let s41 := aluCpu s40 7 ((ref (addr (a.view+(off+0)))).zeroExtend 64)
  have loc40 : s40.reg 28 + (208 : BitVec 12).signExtend 64 = addr (a.view+(off+0)) := by
    change get s40 28 + addr (208+0) = _
    rw [show get s40 28 = get s 28 by simp (config := {decide := true}) only [s40,getAluOther,getAluSame,getBranch,wordZero]]
    rw [← addrPlusR, ← BitVec.add_assoc,ptr,addrPlusR,Nat.add_assoc]
  obtain ⟨b41,p41,w40⟩ := read1Step he ha (i := ⟨40,by decide⟩) p40 7 (off+0) 208
    rfl loc40 (by omega) (by omega) (fun _ hj => inView he (by omega) (by omega) hj) (by decide)
  have p41 : At a.preset e b41 s41 41 := p41
  let s42 := aluCpu s41 31 ((ref (addr (a.view+(off+1)))).zeroExtend 64)
  have loc41 : s41.reg 28 + (209 : BitVec 12).signExtend 64 = addr (a.view+(off+1)) := by
    change get s41 28 + addr (208+1) = _
    rw [show get s41 28 = get s 28 by simp (config := {decide := true}) only [s41,s40,getAluOther,getAluSame,getBranch,wordZero]]
    rw [← addrPlusR, ← BitVec.add_assoc,ptr,addrPlusR,Nat.add_assoc]
  obtain ⟨b42,p42,w41⟩ := read1Step he ha (i := ⟨41,by decide⟩) p41 31 (off+1) 209
    rfl loc41 (by omega) (by omega) (fun _ hj => inView he (by omega) (by omega) hj) (by decide)
  have p42 : At a.preset e b42 s42 42 := p42
  let s43 := aluCpu s42 31 (get s42 31 <<< (8:Nat))
  obtain ⟨b43,p43,w42⟩ := liftALU (i := ⟨42,by decide⟩) p42
    (retireSll _ _ p42.core.agrees p42.core.board 31 31 8) rfl rfl 31 _ (by decide)
    (show cpuStep s42 (atIns a.preset 42) = s43 from rfl)
  have p43 : At a.preset e b43 s43 43 := p43
  let s44 := aluCpu s43 7 (get s43 7 ||| get s43 31)
  obtain ⟨b44,p44,w43⟩ := liftALU (i := ⟨43,by decide⟩) p43
    (retireOr _ _ p43.core.agrees p43.core.board 7 7 31) rfl rfl 7 _ (by decide)
    (show cpuStep s43 (atIns a.preset 43) = s44 from rfl)
  have p44 : At a.preset e b44 s44 44 := p44
  let s45 := aluCpu s44 31 ((ref (addr (a.view+(off+2)))).zeroExtend 64)
  have loc44 : s44.reg 28 + (210 : BitVec 12).signExtend 64 = addr (a.view+(off+2)) := by
    change get s44 28 + addr (208+2) = _
    rw [show get s44 28 = get s 28 by simp (config := {decide := true}) only [s44,s43,s42,s41,s40,getAluOther,getAluSame,getBranch,wordZero]]
    rw [← addrPlusR, ← BitVec.add_assoc,ptr,addrPlusR,Nat.add_assoc]
  obtain ⟨b45,p45,w44⟩ := read1Step he ha (i := ⟨44,by decide⟩) p44 31 (off+2) 210
    rfl loc44 (by omega) (by omega) (fun _ hj => inView he (by omega) (by omega) hj) (by decide)
  have p45 : At a.preset e b45 s45 45 := p45
  let s46 := aluCpu s45 31 (get s45 31 <<< (16:Nat))
  obtain ⟨b46,p46,w45⟩ := liftALU (i := ⟨45,by decide⟩) p45
    (retireSll _ _ p45.core.agrees p45.core.board 31 31 16) rfl rfl 31 _ (by decide)
    (show cpuStep s45 (atIns a.preset 45) = s46 from rfl)
  have p46 : At a.preset e b46 s46 46 := p46
  let s47 := aluCpu s46 7 (get s46 7 ||| get s46 31)
  obtain ⟨b47,p47,w46⟩ := liftALU (i := ⟨46,by decide⟩) p46
    (retireOr _ _ p46.core.agrees p46.core.board 7 7 31) rfl rfl 7 _ (by decide)
    (show cpuStep s46 (atIns a.preset 46) = s47 from rfl)
  have p47 : At a.preset e b47 s47 47 := p47
  let s48 := aluCpu s47 31 ((ref (addr (a.view+(off+3)))).zeroExtend 64)
  have loc47 : s47.reg 28 + (211 : BitVec 12).signExtend 64 = addr (a.view+(off+3)) := by
    change get s47 28 + addr (208+3) = _
    rw [show get s47 28 = get s 28 by simp (config := {decide := true}) only [s47,s46,s45,s44,s43,s42,s41,s40,getAluOther,getAluSame,getBranch,wordZero]]
    rw [← addrPlusR, ← BitVec.add_assoc,ptr,addrPlusR,Nat.add_assoc]
  obtain ⟨b48,p48,w47⟩ := read1Step he ha (i := ⟨47,by decide⟩) p47 31 (off+3) 211
    rfl loc47 (by omega) (by omega) (fun _ hj => inView he (by omega) (by omega) hj) (by decide)
  have p48 : At a.preset e b48 s48 48 := p48
  let s49 := aluCpu s48 31 (get s48 31 <<< (24:Nat))
  obtain ⟨b49,p49,w48⟩ := liftALU (i := ⟨48,by decide⟩) p48
    (retireSll _ _ p48.core.agrees p48.core.board 31 31 24) rfl rfl 31 _ (by decide)
    (show cpuStep s48 (atIns a.preset 48) = s49 from rfl)
  have p49 : At a.preset e b49 s49 49 := p49
  let s50 := aluCpu s49 7 (get s49 7 ||| get s49 31)
  obtain ⟨b50,p50,w49⟩ := liftALU (i := ⟨49,by decide⟩) p49
    (retireOr _ _ p49.core.agrees p49.core.board 7 7 31) rfl rfl 7 _ (by decide)
    (show cpuStep s49 (atIns a.preset 49) = s50 from rfl)
  have p50 : At a.preset e b50 s50 50 := p50
  refine ⟨_,s50,p50,?_,?_,?_⟩
  · simp (config := {decide := true}) only [s50,s49,s48,s47,s46,s45,s44,s43,s42,s41,getAluOther,getAluSame,getBranch,wordZero]
    have fit4 : Fits (a.view+off) 4 := by have := he.viewFits;unfold Fits at *;omega
    rw [packOffset,← offsetEq ref _ fit4]
    unfold read32Mem
    rw [show (1#64) = addr 1 from rfl,show (2#64) = addr 2 from rfl,show (3#64) = addr 3 from rfl,
      addrPlusR,addrPlusR,addrPlusR]
    simp only [Nat.add_assoc,Nat.add_zero]
    rfl
  · intro r hr ht
    simp (config := {decide := true}) only [s50,s49,s48,s47,s46,s45,s44,s43,s42,s41,s40,getAluOther,getAluSame,getBranch,wordZero,getAluOther _ _ _ _ hr,getAluOther _ _ _ _ ht]
  · exact (fragmentAppend w40 (fragmentAppend w41 (fragmentAppend w42 (fragmentAppend w43 (fragmentAppend w44 (fragmentAppend w45 (fragmentAppend w46 (fragmentAppend w47 (fragmentAppend w48 w49)))))))))

theorem collect58 (he : Entry ref a) (ha : admitted e ref a)
    (p58 : At a.preset e b s 58) (off : Nat)
    (ptr : get s 28 + addr 0 = addr (a.view+off)) (fit : off+4 ≤ size ref a) :
    ∃ b' t, At a.preset e b' t 68 ∧ get t 7 = addr (offset ref (a.view+off)) ∧
      (∀ r : Reg, r ≠ 7 → r ≠ 31 → get t r = get s r) ∧
      Fragment e b s b' t
      ([smallRead e 58 (a.view+(off+0)) 1, smallRead e 59 (a.view+(off+1)) 1, quietEvent e 60,
   quietEvent e 61, smallRead e 62 (a.view+(off+2)) 1, quietEvent e 63,
   quietEvent e 64, smallRead e 65 (a.view+(off+3)) 1, quietEvent e 66,
   quietEvent e 67]) := by
  let s58 := s
  let s59 := aluCpu s58 7 ((ref (addr (a.view+(off+0)))).zeroExtend 64)
  have loc58 : s58.reg 28 + (0 : BitVec 12).signExtend 64 = addr (a.view+(off+0)) := by
    change get s58 28 + addr (0+0) = _
    rw [show get s58 28 = get s 28 by simp (config := {decide := true}) only [s58,getAluOther,getAluSame,getBranch,wordZero]]
    rw [← addrPlusR, ← BitVec.add_assoc,ptr,addrPlusR,Nat.add_assoc]
  obtain ⟨b59,p59,w58⟩ := read1Step he ha (i := ⟨58,by decide⟩) p58 7 (off+0) 0
    rfl loc58 (by omega) (by omega) (fun _ hj => inView he (by omega) (by omega) hj) (by decide)
  have p59 : At a.preset e b59 s59 59 := p59
  let s60 := aluCpu s59 31 ((ref (addr (a.view+(off+1)))).zeroExtend 64)
  have loc59 : s59.reg 28 + (1 : BitVec 12).signExtend 64 = addr (a.view+(off+1)) := by
    change get s59 28 + addr (0+1) = _
    rw [show get s59 28 = get s 28 by simp (config := {decide := true}) only [s59,s58,getAluOther,getAluSame,getBranch,wordZero]]
    rw [← addrPlusR, ← BitVec.add_assoc,ptr,addrPlusR,Nat.add_assoc]
  obtain ⟨b60,p60,w59⟩ := read1Step he ha (i := ⟨59,by decide⟩) p59 31 (off+1) 1
    rfl loc59 (by omega) (by omega) (fun _ hj => inView he (by omega) (by omega) hj) (by decide)
  have p60 : At a.preset e b60 s60 60 := p60
  let s61 := aluCpu s60 31 (get s60 31 <<< (8:Nat))
  obtain ⟨b61,p61,w60⟩ := liftALU (i := ⟨60,by decide⟩) p60
    (retireSll _ _ p60.core.agrees p60.core.board 31 31 8) rfl rfl 31 _ (by decide)
    (show cpuStep s60 (atIns a.preset 60) = s61 from rfl)
  have p61 : At a.preset e b61 s61 61 := p61
  let s62 := aluCpu s61 7 (get s61 7 ||| get s61 31)
  obtain ⟨b62,p62,w61⟩ := liftALU (i := ⟨61,by decide⟩) p61
    (retireOr _ _ p61.core.agrees p61.core.board 7 7 31) rfl rfl 7 _ (by decide)
    (show cpuStep s61 (atIns a.preset 61) = s62 from rfl)
  have p62 : At a.preset e b62 s62 62 := p62
  let s63 := aluCpu s62 31 ((ref (addr (a.view+(off+2)))).zeroExtend 64)
  have loc62 : s62.reg 28 + (2 : BitVec 12).signExtend 64 = addr (a.view+(off+2)) := by
    change get s62 28 + addr (0+2) = _
    rw [show get s62 28 = get s 28 by simp (config := {decide := true}) only [s62,s61,s60,s59,s58,getAluOther,getAluSame,getBranch,wordZero]]
    rw [← addrPlusR, ← BitVec.add_assoc,ptr,addrPlusR,Nat.add_assoc]
  obtain ⟨b63,p63,w62⟩ := read1Step he ha (i := ⟨62,by decide⟩) p62 31 (off+2) 2
    rfl loc62 (by omega) (by omega) (fun _ hj => inView he (by omega) (by omega) hj) (by decide)
  have p63 : At a.preset e b63 s63 63 := p63
  let s64 := aluCpu s63 31 (get s63 31 <<< (16:Nat))
  obtain ⟨b64,p64,w63⟩ := liftALU (i := ⟨63,by decide⟩) p63
    (retireSll _ _ p63.core.agrees p63.core.board 31 31 16) rfl rfl 31 _ (by decide)
    (show cpuStep s63 (atIns a.preset 63) = s64 from rfl)
  have p64 : At a.preset e b64 s64 64 := p64
  let s65 := aluCpu s64 7 (get s64 7 ||| get s64 31)
  obtain ⟨b65,p65,w64⟩ := liftALU (i := ⟨64,by decide⟩) p64
    (retireOr _ _ p64.core.agrees p64.core.board 7 7 31) rfl rfl 7 _ (by decide)
    (show cpuStep s64 (atIns a.preset 64) = s65 from rfl)
  have p65 : At a.preset e b65 s65 65 := p65
  let s66 := aluCpu s65 31 ((ref (addr (a.view+(off+3)))).zeroExtend 64)
  have loc65 : s65.reg 28 + (3 : BitVec 12).signExtend 64 = addr (a.view+(off+3)) := by
    change get s65 28 + addr (0+3) = _
    rw [show get s65 28 = get s 28 by simp (config := {decide := true}) only [s65,s64,s63,s62,s61,s60,s59,s58,getAluOther,getAluSame,getBranch,wordZero]]
    rw [← addrPlusR, ← BitVec.add_assoc,ptr,addrPlusR,Nat.add_assoc]
  obtain ⟨b66,p66,w65⟩ := read1Step he ha (i := ⟨65,by decide⟩) p65 31 (off+3) 3
    rfl loc65 (by omega) (by omega) (fun _ hj => inView he (by omega) (by omega) hj) (by decide)
  have p66 : At a.preset e b66 s66 66 := p66
  let s67 := aluCpu s66 31 (get s66 31 <<< (24:Nat))
  obtain ⟨b67,p67,w66⟩ := liftALU (i := ⟨66,by decide⟩) p66
    (retireSll _ _ p66.core.agrees p66.core.board 31 31 24) rfl rfl 31 _ (by decide)
    (show cpuStep s66 (atIns a.preset 66) = s67 from rfl)
  have p67 : At a.preset e b67 s67 67 := p67
  let s68 := aluCpu s67 7 (get s67 7 ||| get s67 31)
  obtain ⟨b68,p68,w67⟩ := liftALU (i := ⟨67,by decide⟩) p67
    (retireOr _ _ p67.core.agrees p67.core.board 7 7 31) rfl rfl 7 _ (by decide)
    (show cpuStep s67 (atIns a.preset 67) = s68 from rfl)
  have p68 : At a.preset e b68 s68 68 := p68
  refine ⟨_,s68,p68,?_,?_,?_⟩
  · simp (config := {decide := true}) only [s68,s67,s66,s65,s64,s63,s62,s61,s60,s59,getAluOther,getAluSame,getBranch,wordZero]
    have fit4 : Fits (a.view+off) 4 := by have := he.viewFits;unfold Fits at *;omega
    rw [packOffset,← offsetEq ref _ fit4]
    unfold read32Mem
    rw [show (1#64) = addr 1 from rfl,show (2#64) = addr 2 from rfl,show (3#64) = addr 3 from rfl,
      addrPlusR,addrPlusR,addrPlusR]
    simp only [Nat.add_assoc,Nat.add_zero]
    rfl
  · intro r hr ht
    simp (config := {decide := true}) only [s68,s67,s66,s65,s64,s63,s62,s61,s60,s59,s58,getAluOther,getAluSame,getBranch,wordZero,getAluOther _ _ _ _ hr,getAluOther _ _ _ _ ht]
  · exact (fragmentAppend w58 (fragmentAppend w59 (fragmentAppend w60 (fragmentAppend w61 (fragmentAppend w62 (fragmentAppend w63 (fragmentAppend w64 (fragmentAppend w65 (fragmentAppend w66 w67)))))))))

theorem collect77 (he : Entry ref a) (ha : admitted e ref a)
    (p77 : At a.preset e b s 77) (off : Nat)
    (ptr : get s 28 + addr 0 = addr (a.view+off)) (fit : off+4 ≤ size ref a) :
    ∃ b' t, At a.preset e b' t 87 ∧ get t 7 = addr (offset ref (a.view+off)) ∧
      (∀ r : Reg, r ≠ 7 → r ≠ 31 → get t r = get s r) ∧
      Fragment e b s b' t
      ([smallRead e 77 (a.view+(off+0)) 1, smallRead e 78 (a.view+(off+1)) 1, quietEvent e 79,
   quietEvent e 80, smallRead e 81 (a.view+(off+2)) 1, quietEvent e 82,
   quietEvent e 83, smallRead e 84 (a.view+(off+3)) 1, quietEvent e 85,
   quietEvent e 86]) := by
  let s77 := s
  let s78 := aluCpu s77 7 ((ref (addr (a.view+(off+0)))).zeroExtend 64)
  have loc77 : s77.reg 28 + (0 : BitVec 12).signExtend 64 = addr (a.view+(off+0)) := by
    change get s77 28 + addr (0+0) = _
    rw [show get s77 28 = get s 28 by simp (config := {decide := true}) only [s77,getAluOther,getAluSame,getBranch,wordZero]]
    rw [← addrPlusR, ← BitVec.add_assoc,ptr,addrPlusR,Nat.add_assoc]
  obtain ⟨b78,p78,w77⟩ := read1Step he ha (i := ⟨77,by decide⟩) p77 7 (off+0) 0
    rfl loc77 (by omega) (by omega) (fun _ hj => inView he (by omega) (by omega) hj) (by decide)
  have p78 : At a.preset e b78 s78 78 := p78
  let s79 := aluCpu s78 31 ((ref (addr (a.view+(off+1)))).zeroExtend 64)
  have loc78 : s78.reg 28 + (1 : BitVec 12).signExtend 64 = addr (a.view+(off+1)) := by
    change get s78 28 + addr (0+1) = _
    rw [show get s78 28 = get s 28 by simp (config := {decide := true}) only [s78,s77,getAluOther,getAluSame,getBranch,wordZero]]
    rw [← addrPlusR, ← BitVec.add_assoc,ptr,addrPlusR,Nat.add_assoc]
  obtain ⟨b79,p79,w78⟩ := read1Step he ha (i := ⟨78,by decide⟩) p78 31 (off+1) 1
    rfl loc78 (by omega) (by omega) (fun _ hj => inView he (by omega) (by omega) hj) (by decide)
  have p79 : At a.preset e b79 s79 79 := p79
  let s80 := aluCpu s79 31 (get s79 31 <<< (8:Nat))
  obtain ⟨b80,p80,w79⟩ := liftALU (i := ⟨79,by decide⟩) p79
    (retireSll _ _ p79.core.agrees p79.core.board 31 31 8) rfl rfl 31 _ (by decide)
    (show cpuStep s79 (atIns a.preset 79) = s80 from rfl)
  have p80 : At a.preset e b80 s80 80 := p80
  let s81 := aluCpu s80 7 (get s80 7 ||| get s80 31)
  obtain ⟨b81,p81,w80⟩ := liftALU (i := ⟨80,by decide⟩) p80
    (retireOr _ _ p80.core.agrees p80.core.board 7 7 31) rfl rfl 7 _ (by decide)
    (show cpuStep s80 (atIns a.preset 80) = s81 from rfl)
  have p81 : At a.preset e b81 s81 81 := p81
  let s82 := aluCpu s81 31 ((ref (addr (a.view+(off+2)))).zeroExtend 64)
  have loc81 : s81.reg 28 + (2 : BitVec 12).signExtend 64 = addr (a.view+(off+2)) := by
    change get s81 28 + addr (0+2) = _
    rw [show get s81 28 = get s 28 by simp (config := {decide := true}) only [s81,s80,s79,s78,s77,getAluOther,getAluSame,getBranch,wordZero]]
    rw [← addrPlusR, ← BitVec.add_assoc,ptr,addrPlusR,Nat.add_assoc]
  obtain ⟨b82,p82,w81⟩ := read1Step he ha (i := ⟨81,by decide⟩) p81 31 (off+2) 2
    rfl loc81 (by omega) (by omega) (fun _ hj => inView he (by omega) (by omega) hj) (by decide)
  have p82 : At a.preset e b82 s82 82 := p82
  let s83 := aluCpu s82 31 (get s82 31 <<< (16:Nat))
  obtain ⟨b83,p83,w82⟩ := liftALU (i := ⟨82,by decide⟩) p82
    (retireSll _ _ p82.core.agrees p82.core.board 31 31 16) rfl rfl 31 _ (by decide)
    (show cpuStep s82 (atIns a.preset 82) = s83 from rfl)
  have p83 : At a.preset e b83 s83 83 := p83
  let s84 := aluCpu s83 7 (get s83 7 ||| get s83 31)
  obtain ⟨b84,p84,w83⟩ := liftALU (i := ⟨83,by decide⟩) p83
    (retireOr _ _ p83.core.agrees p83.core.board 7 7 31) rfl rfl 7 _ (by decide)
    (show cpuStep s83 (atIns a.preset 83) = s84 from rfl)
  have p84 : At a.preset e b84 s84 84 := p84
  let s85 := aluCpu s84 31 ((ref (addr (a.view+(off+3)))).zeroExtend 64)
  have loc84 : s84.reg 28 + (3 : BitVec 12).signExtend 64 = addr (a.view+(off+3)) := by
    change get s84 28 + addr (0+3) = _
    rw [show get s84 28 = get s 28 by simp (config := {decide := true}) only [s84,s83,s82,s81,s80,s79,s78,s77,getAluOther,getAluSame,getBranch,wordZero]]
    rw [← addrPlusR, ← BitVec.add_assoc,ptr,addrPlusR,Nat.add_assoc]
  obtain ⟨b85,p85,w84⟩ := read1Step he ha (i := ⟨84,by decide⟩) p84 31 (off+3) 3
    rfl loc84 (by omega) (by omega) (fun _ hj => inView he (by omega) (by omega) hj) (by decide)
  have p85 : At a.preset e b85 s85 85 := p85
  let s86 := aluCpu s85 31 (get s85 31 <<< (24:Nat))
  obtain ⟨b86,p86,w85⟩ := liftALU (i := ⟨85,by decide⟩) p85
    (retireSll _ _ p85.core.agrees p85.core.board 31 31 24) rfl rfl 31 _ (by decide)
    (show cpuStep s85 (atIns a.preset 85) = s86 from rfl)
  have p86 : At a.preset e b86 s86 86 := p86
  let s87 := aluCpu s86 7 (get s86 7 ||| get s86 31)
  obtain ⟨b87,p87,w86⟩ := liftALU (i := ⟨86,by decide⟩) p86
    (retireOr _ _ p86.core.agrees p86.core.board 7 7 31) rfl rfl 7 _ (by decide)
    (show cpuStep s86 (atIns a.preset 86) = s87 from rfl)
  have p87 : At a.preset e b87 s87 87 := p87
  refine ⟨_,s87,p87,?_,?_,?_⟩
  · simp (config := {decide := true}) only [s87,s86,s85,s84,s83,s82,s81,s80,s79,s78,getAluOther,getAluSame,getBranch,wordZero]
    have fit4 : Fits (a.view+off) 4 := by have := he.viewFits;unfold Fits at *;omega
    rw [packOffset,← offsetEq ref _ fit4]
    unfold read32Mem
    rw [show (1#64) = addr 1 from rfl,show (2#64) = addr 2 from rfl,show (3#64) = addr 3 from rfl,
      addrPlusR,addrPlusR,addrPlusR]
    simp only [Nat.add_assoc,Nat.add_zero]
    rfl
  · intro r hr ht
    simp (config := {decide := true}) only [s87,s86,s85,s84,s83,s82,s81,s80,s79,s78,s77,getAluOther,getAluSame,getBranch,wordZero,getAluOther _ _ _ _ hr,getAluOther _ _ _ _ ht]
  · exact (fragmentAppend w77 (fragmentAppend w78 (fragmentAppend w79 (fragmentAppend w80 (fragmentAppend w81 (fragmentAppend w82 (fragmentAppend w83 (fragmentAppend w84 (fragmentAppend w85 w86)))))))))

theorem collect90 (he : Entry ref a) (ha : admitted e ref a)
    (p90 : At a.preset e b s 90) (off : Nat)
    (ptr : get s 28 + addr 4 = addr (a.view+off)) (fit : off+4 ≤ size ref a) :
    ∃ b' t, At a.preset e b' t 100 ∧ get t 13 = addr (offset ref (a.view+off)) ∧
      (∀ r : Reg, r ≠ 13 → r ≠ 31 → get t r = get s r) ∧
      Fragment e b s b' t
      ([smallRead e 90 (a.view+(off+0)) 1, smallRead e 91 (a.view+(off+1)) 1, quietEvent e 92,
   quietEvent e 93, smallRead e 94 (a.view+(off+2)) 1, quietEvent e 95,
   quietEvent e 96, smallRead e 97 (a.view+(off+3)) 1, quietEvent e 98,
   quietEvent e 99]) := by
  let s90 := s
  let s91 := aluCpu s90 13 ((ref (addr (a.view+(off+0)))).zeroExtend 64)
  have loc90 : s90.reg 28 + (4 : BitVec 12).signExtend 64 = addr (a.view+(off+0)) := by
    change get s90 28 + addr (4+0) = _
    rw [show get s90 28 = get s 28 by simp (config := {decide := true}) only [s90,getAluOther,getAluSame,getBranch,wordZero]]
    rw [← addrPlusR, ← BitVec.add_assoc,ptr,addrPlusR,Nat.add_assoc]
  obtain ⟨b91,p91,w90⟩ := read1Step he ha (i := ⟨90,by decide⟩) p90 13 (off+0) 4
    rfl loc90 (by omega) (by omega) (fun _ hj => inView he (by omega) (by omega) hj) (by decide)
  have p91 : At a.preset e b91 s91 91 := p91
  let s92 := aluCpu s91 31 ((ref (addr (a.view+(off+1)))).zeroExtend 64)
  have loc91 : s91.reg 28 + (5 : BitVec 12).signExtend 64 = addr (a.view+(off+1)) := by
    change get s91 28 + addr (4+1) = _
    rw [show get s91 28 = get s 28 by simp (config := {decide := true}) only [s91,s90,getAluOther,getAluSame,getBranch,wordZero]]
    rw [← addrPlusR, ← BitVec.add_assoc,ptr,addrPlusR,Nat.add_assoc]
  obtain ⟨b92,p92,w91⟩ := read1Step he ha (i := ⟨91,by decide⟩) p91 31 (off+1) 5
    rfl loc91 (by omega) (by omega) (fun _ hj => inView he (by omega) (by omega) hj) (by decide)
  have p92 : At a.preset e b92 s92 92 := p92
  let s93 := aluCpu s92 31 (get s92 31 <<< (8:Nat))
  obtain ⟨b93,p93,w92⟩ := liftALU (i := ⟨92,by decide⟩) p92
    (retireSll _ _ p92.core.agrees p92.core.board 31 31 8) rfl rfl 31 _ (by decide)
    (show cpuStep s92 (atIns a.preset 92) = s93 from rfl)
  have p93 : At a.preset e b93 s93 93 := p93
  let s94 := aluCpu s93 13 (get s93 13 ||| get s93 31)
  obtain ⟨b94,p94,w93⟩ := liftALU (i := ⟨93,by decide⟩) p93
    (retireOr _ _ p93.core.agrees p93.core.board 13 13 31) rfl rfl 13 _ (by decide)
    (show cpuStep s93 (atIns a.preset 93) = s94 from rfl)
  have p94 : At a.preset e b94 s94 94 := p94
  let s95 := aluCpu s94 31 ((ref (addr (a.view+(off+2)))).zeroExtend 64)
  have loc94 : s94.reg 28 + (6 : BitVec 12).signExtend 64 = addr (a.view+(off+2)) := by
    change get s94 28 + addr (4+2) = _
    rw [show get s94 28 = get s 28 by simp (config := {decide := true}) only [s94,s93,s92,s91,s90,getAluOther,getAluSame,getBranch,wordZero]]
    rw [← addrPlusR, ← BitVec.add_assoc,ptr,addrPlusR,Nat.add_assoc]
  obtain ⟨b95,p95,w94⟩ := read1Step he ha (i := ⟨94,by decide⟩) p94 31 (off+2) 6
    rfl loc94 (by omega) (by omega) (fun _ hj => inView he (by omega) (by omega) hj) (by decide)
  have p95 : At a.preset e b95 s95 95 := p95
  let s96 := aluCpu s95 31 (get s95 31 <<< (16:Nat))
  obtain ⟨b96,p96,w95⟩ := liftALU (i := ⟨95,by decide⟩) p95
    (retireSll _ _ p95.core.agrees p95.core.board 31 31 16) rfl rfl 31 _ (by decide)
    (show cpuStep s95 (atIns a.preset 95) = s96 from rfl)
  have p96 : At a.preset e b96 s96 96 := p96
  let s97 := aluCpu s96 13 (get s96 13 ||| get s96 31)
  obtain ⟨b97,p97,w96⟩ := liftALU (i := ⟨96,by decide⟩) p96
    (retireOr _ _ p96.core.agrees p96.core.board 13 13 31) rfl rfl 13 _ (by decide)
    (show cpuStep s96 (atIns a.preset 96) = s97 from rfl)
  have p97 : At a.preset e b97 s97 97 := p97
  let s98 := aluCpu s97 31 ((ref (addr (a.view+(off+3)))).zeroExtend 64)
  have loc97 : s97.reg 28 + (7 : BitVec 12).signExtend 64 = addr (a.view+(off+3)) := by
    change get s97 28 + addr (4+3) = _
    rw [show get s97 28 = get s 28 by simp (config := {decide := true}) only [s97,s96,s95,s94,s93,s92,s91,s90,getAluOther,getAluSame,getBranch,wordZero]]
    rw [← addrPlusR, ← BitVec.add_assoc,ptr,addrPlusR,Nat.add_assoc]
  obtain ⟨b98,p98,w97⟩ := read1Step he ha (i := ⟨97,by decide⟩) p97 31 (off+3) 7
    rfl loc97 (by omega) (by omega) (fun _ hj => inView he (by omega) (by omega) hj) (by decide)
  have p98 : At a.preset e b98 s98 98 := p98
  let s99 := aluCpu s98 31 (get s98 31 <<< (24:Nat))
  obtain ⟨b99,p99,w98⟩ := liftALU (i := ⟨98,by decide⟩) p98
    (retireSll _ _ p98.core.agrees p98.core.board 31 31 24) rfl rfl 31 _ (by decide)
    (show cpuStep s98 (atIns a.preset 98) = s99 from rfl)
  have p99 : At a.preset e b99 s99 99 := p99
  let s100 := aluCpu s99 13 (get s99 13 ||| get s99 31)
  obtain ⟨b100,p100,w99⟩ := liftALU (i := ⟨99,by decide⟩) p99
    (retireOr _ _ p99.core.agrees p99.core.board 13 13 31) rfl rfl 13 _ (by decide)
    (show cpuStep s99 (atIns a.preset 99) = s100 from rfl)
  have p100 : At a.preset e b100 s100 100 := p100
  refine ⟨_,s100,p100,?_,?_,?_⟩
  · simp (config := {decide := true}) only [s100,s99,s98,s97,s96,s95,s94,s93,s92,s91,getAluOther,getAluSame,getBranch,wordZero]
    have fit4 : Fits (a.view+off) 4 := by have := he.viewFits;unfold Fits at *;omega
    rw [packOffset,← offsetEq ref _ fit4]
    unfold read32Mem
    rw [show (1#64) = addr 1 from rfl,show (2#64) = addr 2 from rfl,show (3#64) = addr 3 from rfl,
      addrPlusR,addrPlusR,addrPlusR]
    simp only [Nat.add_assoc,Nat.add_zero]
    rfl
  · intro r hr ht
    simp (config := {decide := true}) only [s100,s99,s98,s97,s96,s95,s94,s93,s92,s91,s90,getAluOther,getAluSame,getBranch,wordZero,getAluOther _ _ _ _ hr,getAluOther _ _ _ _ ht]
  · exact (fragmentAppend w90 (fragmentAppend w91 (fragmentAppend w92 (fragmentAppend w93 (fragmentAppend w94 (fragmentAppend w95 (fragmentAppend w96 (fragmentAppend w97 (fragmentAppend w98 w99)))))))))

end Lantern.Proofs.RISCV64.lantern_node_body_item
