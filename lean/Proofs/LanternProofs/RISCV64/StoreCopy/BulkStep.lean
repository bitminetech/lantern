import LanternProofs.StoreResizeChunk
import LanternProofs.RISCV64.StoreCopy.Gate
import LanternProofs.StoreResizeSchedule
import LanternProofs.RISCV64.StoreCopy.Pairs

noncomputable section
namespace Lantern.Proofs.RISCV64.StoreCopy

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.StoreCopy
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.StoreCopy

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.StoreSize (nodeStride)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}

variable {path : Tape}

variable {site : Site}

theorem runBulk (ha : admitted e m a) (he : Entry m a)
    (vld : Valid a (region a site)) (hi : idx+32 ≤ (region a site).len) (al : idx%8 = 0)
    (h : Ready e a.preset (baseOf site+4) u s) (keep : Held e s)
    (ptr : Pointers s (region a site) idx) :
    ∃ v t, Ready e a.preset (front site ((region a site).len-(idx+32))) v t ∧
      Segment e u s v t (bulkLog e a site idx) ∧
      Moved s.mem t.mem ((region a site).src + idx) ((region a site).dst + idx) 32 ∧ Held e t ∧
      Keeps s t ∧ Pointers t (region a site) (idx+32) := by
  let q := region a site
  have small : (region a site).len-(idx+32) < 2^64 := by have := (vld.fits he).2.2;omega
  obtain ⟨u36,s36,h36,path,mv,k36,r0⟩ := transfer ha he vld hi al h keep ptr
  obtain ⟨u40,s40,h40,p36,z36⟩ := writeReg h36 (by cases site <;> decide) (by cases site <;> decide)
    (addi 11 11 32) (by generalize a.preset = pr;cases site <;> cases pr <;> decide) (by
      cases site
      · exact decode128 a.preset _ h36.board
      · exact decode244 a.preset _ h36.board
      · exact decode348 a.preset _ h36.board
      )
    (lantern_store_size.retireAddi _ _ h36.agree h36.board 11 11 32) rfl 11 (by decide)
    (s36.reg 11 + (32 : BitVec 12).signExtend 64) rfl rfl (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h36.pc,h36.sp,rfl,rfl⟩)
  have k40 := k36.put z36 (by unfold Guard;decide)
  have m36 := z36.mem
  have x36 : s40.reg 11 = addr (q.src+(idx+32)) := by
    rw [z36.value,r0 11 (by decide) (by decide) (by decide) (by decide),ptr.src];exact plusAddr _ 32 _ (Nat.add_assoc ..)
  obtain ⟨u44,s44,h44,p40,z40⟩ := writeReg h40 (by cases site <;> decide) (by cases site <;> decide)
    (addi 17 17 32) (by generalize a.preset = pr;cases site <;> cases pr <;> decide) (by
      cases site
      · exact decode132 a.preset _ h40.board
      · exact decode248 a.preset _ h40.board
      · exact decode352 a.preset _ h40.board
      )
    (lantern_store_size.retireAddi _ _ h40.agree h40.board 17 17 32) rfl 17 (by decide)
    (s40.reg 17 + (32 : BitVec 12).signExtend 64) rfl rfl (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h40.pc,h40.sp,rfl,rfl⟩)
  have k44 := k40.put z40 (by unfold Guard;decide)
  have m40 := z40.mem
  have x40 : s44.reg 17 = addr (q.dst+(idx+32)) := by
    rw [z40.value,z36.other 17 (by decide),r0 17 (by decide) (by decide) (by decide) (by decide),ptr.dst];exact plusAddr _ 32 _ (Nat.add_assoc ..)
  obtain ⟨u48,s48,h48,p44,z44⟩ := writeReg h44 (by cases site <;> decide) (by cases site <;> decide)
    (addi 13 13 4064) (by generalize a.preset = pr;cases site <;> cases pr <;> decide) (by
      cases site
      · exact decode136 a.preset _ h44.board
      · exact decode252 a.preset _ h44.board
      · exact decode356 a.preset _ h44.board
      )
    (lantern_store_size.retireAddi _ _ h44.agree h44.board 13 13 4064) rfl 13 (by decide)
    (s44.reg 13 + (4064 : BitVec 12).signExtend 64) rfl rfl (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h44.pc,h44.sp,rfl,rfl⟩)
  have k48 := k44.put z44 (by unfold Guard;decide)
  have m44 := z44.mem
  have x44 : s48.reg 13 = addr (q.len-(idx+32)) := by
    rw [z44.value,z40.other 13 (by decide),z36.other 13 (by decide),r0 13 (by decide) (by decide) (by decide) (by decide),ptr.len];rw [← decWidth hi,BitVec.sub_eq_add_neg];rfl
  have test : (s48.reg 30).toNat ≤ (s48.reg 13).toNat ↔ 32 ≤ q.len-(idx+32) := by
    rw [x44,addrVal small,z44.other 30 (by decide),z40.other 30 (by decide),z36.other 30 (by decide),r0 30 (by decide) (by decide) (by decide) (by decide),ptr.width];rfl
  have br : ∃ v t, Ready e a.preset (if 32 ≤ q.len-(idx+32) then baseOf site+4 else baseOf site+52) v t ∧
      Segment e u48 s48 v t [quiet e (baseOf site+48)] ∧
      t.mem = s48.mem ∧ ∀ d, t.reg d = s48.reg d := by
    cases site
    · exact jump140 h48 _ test
    · exact jump256 h48 _ test
    · exact jump360 h48 _ test
  obtain ⟨v,t,hend,p48,m48,r48⟩ := br
  have finish : Ready e a.preset (front site ((region a site).len-(idx+32))) v t := by
    simp only [← Nat.not_lt,ite_not] at hend
    exact hend
  refine ⟨v,t,finish,path.join (p36.join (p40.join (p44.join (p48)))),by rw [m48,m44,m40,m36];exact mv,fun d hd ne => (r48 _).trans (k48 d hd ne),
    ⟨by rw [r48 10,z44.other 10 (by decide),z40.other 10 (by decide),z36.other 10 (by decide),r0 10 (by decide) (by decide) (by decide) (by decide)],
      by rw [r48 12,z44.other 12 (by decide),z40.other 12 (by decide),z36.other 12 (by decide),r0 12 (by decide) (by decide) (by decide) (by decide)],
      by rw [r48 15,z44.other 15 (by decide),z40.other 15 (by decide),z36.other 15 (by decide),r0 15 (by decide) (by decide) (by decide) (by decide)],
      by rw [r48 16,z44.other 16 (by decide),z40.other 16 (by decide),z36.other 16 (by decide),r0 16 (by decide) (by decide) (by decide) (by decide)],
      by rw [r48 5,z44.other 5 (by decide),z40.other 5 (by decide),z36.other 5 (by decide),r0 5 (by decide) (by decide) (by decide) (by decide)],
      by rw [r48 30,z44.other 30 (by decide),z40.other 30 (by decide),z36.other 30 (by decide),r0 30 (by decide) (by decide) (by decide) (by decide)]⟩,
    ⟨by rw [r48 11,z44.other 11 (by decide),z40.other 11 (by decide),x36],
      by rw [r48 17,z44.other 17 (by decide),x40],
      by rw [r48 13,x44],by rw [r48 30,z44.other 30 (by decide),z40.other 30 (by decide),z36.other 30 (by decide),r0 30 (by decide) (by decide) (by decide) (by decide)];exact ptr.width⟩⟩

end Lantern.Proofs.RISCV64.StoreCopy
