import LanternProofs.RISCV64.BeaconStateCopy.Walk8
import LanternProofs.RISCV64.BeaconStateCopy.Walk1
import LanternProofs.StateRelocationChunk
import LanternProofs.RISCV64.BeaconStateCopy.Walk32

noncomputable section
namespace Lantern.Proofs.RISCV64.BeaconStateCopy

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.BeaconStateCopy
open Lantern.Reference.StateCopySize (Cursor Scan Part tableBytes cap addrPlus addrMinus addrMul addrNat leftShift rightShift notZero)
open Lantern.Reference.StateCopySize (byteIn)
open Lantern.Reference.StateCopySize (rounded limitTest sumOver allottedLt spaceEq spaceLt)
open Lantern.Proofs.BeaconStateCopy
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)



open Lantern.Proofs.StoreCopy (Moved)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {src dst len idx off : Nat}

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n h pos x y : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {z : Part} {rs : List Part}

private theorem branchEven {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have h0 : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
    simp [h]
  simp [Sail.BitVec.access, h0]



theorem gate32 (_ha : admitted e m a) (he : Entry m a) (v : Transfer a src dst len)
    (h : Live e m a 168 u s) (pt : Pointers s src dst len idx)  :
    ∃ v t, Live e m a 172 v t ∧ Segment e u s v t (([(168,Touch.none)]).map (observe e)) ∧
      t.mem = s.mem ∧ Kept s t ∧ Pointers t src dst len idx ∧ t.reg 14 = addr 32 := by
  have lt := v.small he
  obtain ⟨u172,s172,h172,p168,v168,k168,m168⟩ := writeReg h (by decide) (by decide) (addi 14 0 32) (tailWide (by decide) (by decide)) (decode168 _ _ h.ready.board)
    (lantern_store_size.retireAddi _ _ h.ready.agree h.ready.board _ _ _) rfl 14 (by decide) (addr 32) (rfl) rfl
  exact ⟨_,_,h172,p168,m168,⟨((k168 10 (by decide)).trans rfl),
        ((k168 11 (by decide)).trans rfl),
        ((k168 12 (by decide)).trans rfl),
        ((k168 13 (by decide)).trans rfl),
        ((k168 5 (by decide)).trans rfl),
        ((k168 7 (by decide)).trans rfl)⟩,⟨((k168 15 (by decide)).trans pt.srcReg),
        ((k168 16 (by decide)).trans pt.dstReg),
        ((k168 17 (by decide)).trans pt.count)⟩,v168⟩

theorem gate8 (_ha : admitted e m a) (he : Entry m a) (v : Transfer a src dst len)
    (h : Live e m a 172 u s) (pt : Pointers s src dst len idx) (small : len - idx < 32) (old : s.reg 14 = addr 32) :
    ∃ v t, Live e m a 228 v t ∧ Segment e u s v t (([(172,Touch.none),(224,Touch.none)]).map (observe e)) ∧
      t.mem = s.mem ∧ Kept s t ∧ Pointers t src dst len idx ∧ t.reg 14 = addr 8 := by
  have lt := v.small he
  obtain ⟨u224,s224,h224,p172,k172,m172⟩ := jumpStep h (by decide) (by decide) (br 17 14 52 .BLTU) (tailWide (by decide) (by decide)) (decode172 _ _ h.ready.board)
    (lantern_store_size.retireBltu _ _ h.ready.agree h.ready.board 17 14 (52) (by apply addrEven; change (s.pc + addr 52).toNat%2 = 0;rw [h.ready.pc,BitVec.add_assoc,addrPlus,pcNat h.ready.code (by decide)];have := h.ready.code.aligned;omega)) 224 rfl (by
      change (if decide ((s.reg 17).toNat < (s.reg 14).toNat) then ({s with pc := s.pc + (52 : Addr)} : CPU) else cpuAdvance s 4) = _
      simp only [decide_eq_true (show (s.reg 17).toNat < (s.reg 14).toNat by rw [pt.count,old,addrNat (show len - idx < 2^64 by omega),addrNat (by decide : 32 < 2^64)];omega),ite_true,ite_false,Bool.false_eq_true]
      rw [h.ready.pc,BitVec.add_assoc];rfl) rfl
  obtain ⟨u228,s228,h228,p224,v224,k224,m224⟩ := writeReg h224 (by decide) (by decide) (addi 14 0 8) (tailWide (by decide) (by decide)) (decode224 _ _ h224.ready.board)
    (lantern_store_size.retireAddi _ _ h224.ready.agree h224.ready.board _ _ _) rfl 14 (by decide) (addr 8) (rfl) rfl
  exact ⟨_,_,h228,(p172.join p224),(m224.trans m172),⟨((k224 10 (by decide)).trans ((k172 10).trans rfl)),
        ((k224 11 (by decide)).trans ((k172 11).trans rfl)),
        ((k224 12 (by decide)).trans ((k172 12).trans rfl)),
        ((k224 13 (by decide)).trans ((k172 13).trans rfl)),
        ((k224 5 (by decide)).trans ((k172 5).trans rfl)),
        ((k224 7 (by decide)).trans ((k172 7).trans rfl))⟩,⟨((k224 15 (by decide)).trans ((k172 15).trans pt.srcReg)),
        ((k224 16 (by decide)).trans ((k172 16).trans pt.dstReg)),
        ((k224 17 (by decide)).trans ((k172 17).trans pt.count))⟩,v224⟩

theorem gate1 (_ha : admitted e m a) (he : Entry m a) (v : Transfer a src dst len)
    (h : Live e m a 228 u s) (pt : Pointers s src dst len idx) (small : len - idx < 8) (old : s.reg 14 = addr 8) :
    ∃ v t, Live e m a (if idx+1 ≤ len then 260 else 284) v t ∧ Segment e u s v t (([(228,Touch.none),(256,Touch.none)]).map (observe e)) ∧
      t.mem = s.mem ∧ Kept s t ∧ Pointers t src dst len idx := by
  have lt := v.small he
  obtain ⟨u256,s256,h256,p228,k228,m228⟩ := jumpStep h (by decide) (by decide) (br 17 14 28 .BLTU) (tailWide (by decide) (by decide)) (decode228 _ _ h.ready.board)
    (lantern_store_size.retireBltu _ _ h.ready.agree h.ready.board 17 14 (28) (by apply addrEven; change (s.pc + addr 28).toNat%2 = 0;rw [h.ready.pc,BitVec.add_assoc,addrPlus,pcNat h.ready.code (by decide)];have := h.ready.code.aligned;omega)) 256 rfl (by
      change (if decide ((s.reg 17).toNat < (s.reg 14).toNat) then ({s with pc := s.pc + (28 : Addr)} : CPU) else cpuAdvance s 4) = _
      simp only [decide_eq_true (show (s.reg 17).toNat < (s.reg 14).toNat by rw [pt.count,old,addrNat (show len - idx < 2^64 by omega),addrNat (by decide : 8 < 2^64)];omega),ite_true,ite_false,Bool.false_eq_true]
      rw [h.ready.pc,BitVec.add_assoc];rfl) rfl
  have remaining : s256.reg 17 = s256.reg 0 ↔ ¬idx+1 ≤ len := by
    rw [((k228 17).trans pt.count),show s256.reg 0 = (0 : Addr) from rfl]
    constructor
    · intro eq hit;exact notZero (by omega) (by omega) eq
    · intro miss;rw [show len - idx = 0 by omega];rfl
  by_cases yes : idx+1 ≤ len
  · rw [ite_eq_left yes]
    obtain ⟨u260,s260,h260,p256,k256,m256⟩ := jumpStep h256 (by decide) (by decide) (br 17 0 28 .BEQ) (tailWide (by decide) (by decide)) (decode256 _ _ h256.ready.board)
      (ProduceInSlashing.retireBeq _ _ h256.ready.agree h256.ready.board 17 0 (28) (by decide) (h256.ready.even (by decide) (by decide))) 260 rfl (by
        change (if decide (s256.reg 17 = s256.reg 0) then ({s256 with pc := s256.pc + (28 : Addr)} : CPU) else cpuAdvance s256 4) = _
        simp only [decide_eq_false ((not_congr remaining).mpr (fun h => h yes)),ite_true,ite_false,Bool.false_eq_true]
        have nxt : s256.pc + 4#64 = e.base + addr 260 := advanceAt h256.ready.pc 4
        unfold cpuAdvance;rw [nxt]) rfl
    exact ⟨_,_,h260,(p228.join p256),(m256.trans m228),⟨((k256 10).trans ((k228 10).trans rfl)),
          ((k256 11).trans ((k228 11).trans rfl)),
          ((k256 12).trans ((k228 12).trans rfl)),
          ((k256 13).trans ((k228 13).trans rfl)),
          ((k256 5).trans ((k228 5).trans rfl)),
          ((k256 7).trans ((k228 7).trans rfl))⟩,⟨((k256 15).trans ((k228 15).trans pt.srcReg)),
          ((k256 16).trans ((k228 16).trans pt.dstReg)),
          ((k256 17).trans ((k228 17).trans pt.count))⟩⟩
  · rw [ite_eq_right yes]
    obtain ⟨u284,s284,h284,p256,k256,m256⟩ := jumpStep h256 (by decide) (by decide) (br 17 0 28 .BEQ) (tailWide (by decide) (by decide)) (decode256 _ _ h256.ready.board)
      (ProduceInSlashing.retireBeq _ _ h256.ready.agree h256.ready.board 17 0 (28) (by decide) (h256.ready.even (by decide) (by decide))) 284 rfl (by
        change (if decide (s256.reg 17 = s256.reg 0) then ({s256 with pc := s256.pc + (28 : Addr)} : CPU) else cpuAdvance s256 4) = _
        simp only [decide_eq_true (remaining.mpr yes),ite_true,ite_false,Bool.false_eq_true]
        rw [h256.ready.pc,BitVec.add_assoc];rfl) rfl
    exact ⟨_,_,h284,(p228.join p256),(m256.trans m228),⟨((k256 10).trans ((k228 10).trans rfl)),
          ((k256 11).trans ((k228 11).trans rfl)),
          ((k256 12).trans ((k228 12).trans rfl)),
          ((k256 13).trans ((k228 13).trans rfl)),
          ((k256 5).trans ((k228 5).trans rfl)),
          ((k256 7).trans ((k228 7).trans rfl))⟩,⟨((k256 15).trans ((k228 15).trans pt.srcReg)),
          ((k256 16).trans ((k228 16).trans pt.dstReg)),
          ((k256 17).trans ((k228 17).trans pt.count))⟩⟩

theorem runCopy {tag : Nat} (ha : admitted e m a) (he : Entry m a) (v : Transfer a src dst len)
    (h : Live e m a 168 u s) (pt : Pointers s src dst len 0)
    (flag : s.reg 7 = addr tag) (small : tag < cap) :
    ∃ v t, Live e m a (if tag = 0 then 44 else 288) v t ∧ Segment e u s v t ((copyLoop .riscv64 src dst len).map (observe e)) ∧
      Moved s.mem t.mem src dst len ∧ Kept s t := by
  obtain ⟨ua,sa,ha1,pa,ma,ka,ra,wa⟩ := gate32 ha he v h pt
  obtain ⟨ub,sb,hb,pb,mb,kb,rb,wb⟩ := walk32 (n:=len/32) ha he v
    (by omega) (by omega) (by decide) ha1 ra wa
  obtain ⟨uc,sc,hc,pc,mc,kc,rc,wc⟩ := gate8 ha he v hb rb (by omega) wb
  obtain ⟨ud,sd,hd,pd,md,kd,rd,wd⟩ := walk8 (n:=len%32/8) ha he v
    (by omega) (by omega) (by omega) hc rc wc
  obtain ⟨ue,se,he1,pe,me,ke,re⟩ := gate1 ha he v hd rd (by omega) wd
  obtain ⟨uf,sf,hf,pf,mf,kf,rf⟩ := walk1 (n:=len%8) ha he v
    (by omega) (by omega) he1 re
  rw [ma] at mb
  rw [mc] at md
  rw [me] at mf
  have mv := v.join he (i:=0) (n:=len/32*32) (k:=len%32/8*8) (by omega) mb md
  rw [Nat.add_assoc 0] at mf
  have all := v.join he (i:=0) (n:=len/32*32+len%32/8*8) (k:=len%8*1) (by omega) mv mf
  rw [show len/32*32+len%32/8*8+len%8*1 = len by omega] at all
  simp only [copyLoop,chunk,show (Isa.riscv64 = Isa.arm64) = False by decide,↓reduceIte,List.map_append,Nat.zero_add] at *
  have kept := ((((ka.trans kb).trans kc).trans kd).trans ke).trans kf
  have zero : sf.reg 7 = sf.reg 0 ↔ tag = 0 := by
    rw [kept.r7,flag,show sf.reg 0 = (0 : Addr) from rfl]
    constructor
    · intro eq
      by_cases zero : tag = 0
      · exact zero
      · exact (notZero (Nat.pos_of_ne_zero zero) small eq).elim
    · intro eq;rw [eq];rfl
  by_cases z : tag = 0
  · rw [ite_eq_left z]
    obtain ⟨u44,s44,h44,p284,k284,m284⟩ := jumpStep hf (by decide) (by decide) (br 7 0 (-240) .BEQ) (tailWide (by decide) (by decide)) (decode284 _ _ hf.ready.board)
      (ProduceInSlashing.retireBeq _ _ hf.ready.agree hf.ready.board 7 0 (-240) (by decide) (hf.ready.even (by decide) (by decide))) 44 rfl (by
        change (if decide (sf.reg 7 = sf.reg 0) then ({sf with pc := sf.pc + (-240 : Addr)} : CPU) else cpuAdvance sf 4) = _
        simp only [decide_eq_true (zero.mpr z),ite_true,ite_false,Bool.false_eq_true]
        rw [hf.ready.pc,BitVec.add_assoc];rfl) rfl
    exact ⟨_,_,h44,(((((pa.join pb).join pc).join pd).join pe).join pf).join p284,by rw [m284];exact all,⟨((k284 10).trans kept.r10),
          ((k284 11).trans kept.r11),
          ((k284 12).trans kept.r12),
          ((k284 13).trans kept.r13),
          ((k284 5).trans kept.r5),
          ((k284 7).trans kept.r7)⟩⟩
  · rw [ite_eq_right z]
    obtain ⟨u288,s288,h288,p284,k284,m284⟩ := jumpStep hf (by decide) (by decide) (br 7 0 (-240) .BEQ) (tailWide (by decide) (by decide)) (decode284 _ _ hf.ready.board)
      (ProduceInSlashing.retireBeq _ _ hf.ready.agree hf.ready.board 7 0 (-240) (by decide) (hf.ready.even (by decide) (by decide))) 288 rfl (by
        change (if decide (sf.reg 7 = sf.reg 0) then ({sf with pc := sf.pc + (-240 : Addr)} : CPU) else cpuAdvance sf 4) = _
        simp only [decide_eq_false ((not_congr zero).mpr z),ite_true,ite_false,Bool.false_eq_true]
        have nxt : sf.pc + 4#64 = e.base + addr 288 := advanceAt hf.ready.pc 4
        unfold cpuAdvance;rw [nxt]) rfl
    exact ⟨_,_,h288,(((((pa.join pb).join pc).join pd).join pe).join pf).join p284,by rw [m284];exact all,⟨((k284 10).trans kept.r10),
          ((k284 11).trans kept.r11),
          ((k284 12).trans kept.r12),
          ((k284 13).trans kept.r13),
          ((k284 5).trans kept.r5),
          ((k284 7).trans kept.r7)⟩⟩

end Lantern.Proofs.RISCV64.BeaconStateCopy
