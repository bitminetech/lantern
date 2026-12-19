import LanternProofs.StateRelocationChunk
import LanternProofs.RISCV64.BeaconStateCopy.Byte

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


theorem wideMove (ha : admitted e m a) (he : Entry m a) (v : Transfer a src dst len)
    (hi : idx+32 ≤ len) (al : idx%8 = 0)
    (h : Live e m a 176 u s) (rs : s.reg 15 = addr (src + idx)) (rd : s.reg 16 = addr (dst + idx)) :
    ∃ v t, Live e m a 208 v t ∧ Segment e u s v t [
rwEvent e 176 false (src+(idx+0)),
      rwEvent e 180 false (src+(idx+8)),
      rwEvent e 184 false (src+(idx+16)),
      rwEvent e 188 false (src+(idx+24)),
      rwEvent e 192 true (dst+(idx+0)),
      rwEvent e 196 true (dst+(idx+8)),
      rwEvent e 200 true (dst+(idx+16)),
      rwEvent e 204 true (dst+(idx+24))] ∧
      Moved s.mem t.mem (src + idx) (dst + idx) 32 ∧
      ∀ j : Reg, j ≠ 28 → j ≠ 29 → j ≠ 30 → j ≠ 31 → t.reg j = s.reg j := by
  have h176 := h
  have mv0 := Moved.empty s.mem (src + idx) (dst + idx)
  have sa := v.sourceAligned
  have da := v.destAligned
  have st : Stable m a s.mem := h.memory
  have span176 := source (p:=src+(idx+0)) (n:=8) v he (by omega) (by omega)
  have loc176 : s.reg 15 + (0 : BitVec 12).signExtend 64 = addr (src+(idx+0)) := by
    rw [rs];exact plusAddr _ 0 _ (Nat.add_assoc ..)
  obtain ⟨u180,s180,h180,p176,v176,k176,m176⟩ := loadInputSpan ha he h176
    (by decide) (by decide) 28 15 0 (by decide) (tailWide (by decide) (by decide))
    (decode176 _ _ h176.ready.board) span176 (by omega) loc176 _ (st.read he span176.fits span176.inside).symm
  have b180 : s180.mem = s.mem := by rw [m176]
  have span180 := source (p:=src+(idx+8)) (n:=8) v he (by omega) (by omega)
  have loc180 : s180.reg 15 + (8 : BitVec 12).signExtend 64 = addr (src+(idx+8)) := by
    rw [k176 15 (by decide),rs];exact plusAddr _ 8 _ (Nat.add_assoc ..)
  obtain ⟨u184,s184,h184,p180,v180,k180,m180⟩ := loadInputSpan ha he h180
    (by decide) (by decide) 29 15 8 (by decide) (tailWide (by decide) (by decide))
    (decode180 _ _ h180.ready.board) span180 (by omega) loc180 _ (st.read he span180.fits span180.inside).symm
  have b184 : s184.mem = s.mem := by rw [m180,b180]
  have span184 := source (p:=src+(idx+16)) (n:=8) v he (by omega) (by omega)
  have loc184 : s184.reg 15 + (16 : BitVec 12).signExtend 64 = addr (src+(idx+16)) := by
    rw [k180 15 (by decide),k176 15 (by decide),rs];exact plusAddr _ 16 _ (Nat.add_assoc ..)
  obtain ⟨u188,s188,h188,p184,v184,k184,m184⟩ := loadInputSpan ha he h184
    (by decide) (by decide) 30 15 16 (by decide) (tailWide (by decide) (by decide))
    (decode184 _ _ h184.ready.board) span184 (by omega) loc184 _ (st.read he span184.fits span184.inside).symm
  have b188 : s188.mem = s.mem := by rw [m184,b184]
  have span188 := source (p:=src+(idx+24)) (n:=8) v he (by omega) (by omega)
  have loc188 : s188.reg 15 + (24 : BitVec 12).signExtend 64 = addr (src+(idx+24)) := by
    rw [k184 15 (by decide),k180 15 (by decide),k176 15 (by decide),rs];exact plusAddr _ 24 _ (Nat.add_assoc ..)
  obtain ⟨u192,s192,h192,p188,v188,k188,m188⟩ := loadInputSpan ha he h188
    (by decide) (by decide) 31 15 24 (by decide) (tailWide (by decide) (by decide))
    (decode188 _ _ h188.ready.board) span188 (by omega) loc188 _ (st.read he span188.fits span188.inside).symm
  have b192 : s192.mem = s.mem := by rw [m188,b188]
  have span192 := dest (p:=dst+(idx+0)) (n:=8) v he (by omega) (by omega)
  have loc192 : s192.reg 16 + (0 : BitVec 12).signExtend 64 = addr (dst+(idx+0)) := by
    rw [k188 16 (by decide),k184 16 (by decide),k180 16 (by decide),k176 16 (by decide),rd];exact plusAddr _ 0 _ (Nat.add_assoc ..)
  have val192 : s192.reg 28 = addr (u64At s.mem (src+(idx+0))) := by
    rw [k188 28 (by decide),k184 28 (by decide),k180 28 (by decide),v176]
  obtain ⟨u196,s196,h196,p192,k192,wr192⟩ := storeData ha h192
    (by decide) (by decide) 28 16 0 (tailWide (by decide) (by decide)) (decode192 _ _ h192.ready.board)
    span192 (by omega) loc192 _ (SaturatingSub.u64At_lt ..) val192
  rw [b192] at wr192
  have mv8 := wordMore he v (i:=idx) (n:=0) (by omega) mv0 wr192
  have span196 := dest (p:=dst+(idx+8)) (n:=8) v he (by omega) (by omega)
  have loc196 : s196.reg 16 + (8 : BitVec 12).signExtend 64 = addr (dst+(idx+8)) := by
    rw [k192 16 ,k188 16 (by decide),k184 16 (by decide),k180 16 (by decide),k176 16 (by decide),rd];exact plusAddr _ 8 _ (Nat.add_assoc ..)
  have val196 : s196.reg 29 = addr (u64At s.mem (src+(idx+8))) := by
    rw [k192 29 ,k188 29 (by decide),k184 29 (by decide),v180]
  obtain ⟨u200,s200,h200,p196,k196,wr196⟩ := storeData ha h196
    (by decide) (by decide) 29 16 8 (tailWide (by decide) (by decide)) (decode196 _ _ h196.ready.board)
    span196 (by omega) loc196 _ (SaturatingSub.u64At_lt ..) val196
  have mv16 := wordMore he v (i:=idx) (n:=8) (by omega) mv8 wr196
  have span200 := dest (p:=dst+(idx+16)) (n:=8) v he (by omega) (by omega)
  have loc200 : s200.reg 16 + (16 : BitVec 12).signExtend 64 = addr (dst+(idx+16)) := by
    rw [k196 16 ,k192 16 ,k188 16 (by decide),k184 16 (by decide),k180 16 (by decide),k176 16 (by decide),rd];exact plusAddr _ 16 _ (Nat.add_assoc ..)
  have val200 : s200.reg 30 = addr (u64At s.mem (src+(idx+16))) := by
    rw [k196 30 ,k192 30 ,k188 30 (by decide),v184]
  obtain ⟨u204,s204,h204,p200,k200,wr200⟩ := storeData ha h200
    (by decide) (by decide) 30 16 16 (tailWide (by decide) (by decide)) (decode200 _ _ h200.ready.board)
    span200 (by omega) loc200 _ (SaturatingSub.u64At_lt ..) val200
  have mv24 := wordMore he v (i:=idx) (n:=16) (by omega) mv16 wr200
  have span204 := dest (p:=dst+(idx+24)) (n:=8) v he (by omega) (by omega)
  have loc204 : s204.reg 16 + (24 : BitVec 12).signExtend 64 = addr (dst+(idx+24)) := by
    rw [k200 16 ,k196 16 ,k192 16 ,k188 16 (by decide),k184 16 (by decide),k180 16 (by decide),k176 16 (by decide),rd];exact plusAddr _ 24 _ (Nat.add_assoc ..)
  have val204 : s204.reg 31 = addr (u64At s.mem (src+(idx+24))) := by
    rw [k200 31 ,k196 31 ,k192 31 ,v188]
  obtain ⟨u208,s208,h208,p204,k204,wr204⟩ := storeData ha h204
    (by decide) (by decide) 31 16 24 (tailWide (by decide) (by decide)) (decode204 _ _ h204.ready.board)
    span204 (by omega) loc204 _ (SaturatingSub.u64At_lt ..) val204
  have mv32 := wordMore he v (i:=idx) (n:=24) (by omega) mv24 wr204
  refine ⟨_,_,h208,(p176.join (p180.join (p184.join (p188.join (p192.join (p196.join (p200.join p204))))))),mv32,?_⟩
  intro j a0 a1 a2 a3
  rw [k204 j,k200 j,k196 j,k192 j,k188 j a3,k184 j a2,k180 j a1,k176 j a0]

end Lantern.Proofs.RISCV64.BeaconStateCopy
