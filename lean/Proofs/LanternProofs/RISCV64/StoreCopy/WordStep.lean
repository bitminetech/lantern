import LanternProofs.StoreResizeChunk
import LanternProofs.RISCV64.StoreCopy.Gate
import LanternProofs.StoreResizeSchedule
import LanternProofs.RISCV64.StoreCopy.SingleWord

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

theorem runWord (ha : admitted e m a) (he : Entry m a)
    (vld : Valid a (region a site)) (hi : idx+8 ≤ (region a site).len) (al : idx%8 = 0) (nw : site ≠ .votes)
    (h : Ready e a.preset (baseOf site+56) u s) (keep : Held e s)
    (ptr : Pointers s (region a site) idx) :
    ∃ v t, Ready e a.preset (rear site ((region a site).len-(idx+8))) v t ∧
      Segment e u s v t (wordLog e a site idx) ∧
      Moved s.mem t.mem ((region a site).src + idx) ((region a site).dst + idx) 8 ∧ Held e t ∧
      Keeps s t ∧ Pointers t (region a site) (idx+8) := by
  let q := region a site
  have small : (region a site).len-(idx+8) < 2^64 := by have := (vld.fits he).2.2;omega
  obtain ⟨u64,s64,h64,path,mv,k64,r0⟩ := singleWord ha he vld hi al nw h keep ptr
  obtain ⟨u68,s68,h68,p64,z64⟩ := writeReg h64 (by cases site <;> decide) (by cases site <;> decide)
    (addi 11 11 8) (by generalize a.preset = pr;cases site <;> cases pr <;> first | contradiction | decide) (by
      cases site
      · exact decode156 a.preset _ h64.board
      · exact decode272 a.preset _ h64.board
      · contradiction
      )
    (lantern_store_size.retireAddi _ _ h64.agree h64.board 11 11 8) rfl 11 (by decide)
    (s64.reg 11 + (8 : BitVec 12).signExtend 64) rfl rfl (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h64.pc,h64.sp,rfl,rfl⟩)
  have k68 := k64.put z64 (by unfold Guard;decide)
  have m64 := z64.mem
  have x64 : s68.reg 11 = addr (q.src+(idx+8)) := by
    rw [z64.value,r0 11 (by decide) (by decide) (by decide) (by decide),ptr.src];exact plusAddr _ 8 _ (Nat.add_assoc ..)
  obtain ⟨u72,s72,h72,p68,z68⟩ := writeReg h68 (by cases site <;> decide) (by cases site <;> decide)
    (addi 17 17 8) (by generalize a.preset = pr;cases site <;> cases pr <;> first | contradiction | decide) (by
      cases site
      · exact decode160 a.preset _ h68.board
      · exact decode276 a.preset _ h68.board
      · contradiction
      )
    (lantern_store_size.retireAddi _ _ h68.agree h68.board 17 17 8) rfl 17 (by decide)
    (s68.reg 17 + (8 : BitVec 12).signExtend 64) rfl rfl (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h68.pc,h68.sp,rfl,rfl⟩)
  have k72 := k68.put z68 (by unfold Guard;decide)
  have m68 := z68.mem
  have x68 : s72.reg 17 = addr (q.dst+(idx+8)) := by
    rw [z68.value,z64.other 17 (by decide),r0 17 (by decide) (by decide) (by decide) (by decide),ptr.dst];exact plusAddr _ 8 _ (Nat.add_assoc ..)
  obtain ⟨u76,s76,h76,p72,z72⟩ := writeReg h72 (by cases site <;> decide) (by cases site <;> decide)
    (addi 13 13 4088) (by generalize a.preset = pr;cases site <;> cases pr <;> first | contradiction | decide) (by
      cases site
      · exact decode164 a.preset _ h72.board
      · exact decode280 a.preset _ h72.board
      · contradiction
      )
    (lantern_store_size.retireAddi _ _ h72.agree h72.board 13 13 4088) rfl 13 (by decide)
    (s72.reg 13 + (4088 : BitVec 12).signExtend 64) rfl rfl (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h72.pc,h72.sp,rfl,rfl⟩)
  have k76 := k72.put z72 (by unfold Guard;decide)
  have m72 := z72.mem
  have x72 : s76.reg 13 = addr (q.len-(idx+8)) := by
    rw [z72.value,z68.other 13 (by decide),z64.other 13 (by decide),r0 13 (by decide) (by decide) (by decide) (by decide),ptr.len];rw [← decWidth hi,BitVec.sub_eq_add_neg];rfl
  have test : s76.reg 13 ≠ s76.reg 0 ↔ q.len-(idx+8) ≠ 0 := by
    rw [x72,show s76.reg 0 = 0 from rfl];exact not_congr (addrZero small)
  have br : ∃ v t, Ready e a.preset (if q.len-(idx+8) ≠ 0 then baseOf site+56 else endOf site) v t ∧
      Segment e u76 s76 v t [quiet e (baseOf site+76)] ∧
      t.mem = s76.mem ∧ ∀ d, t.reg d = s76.reg d := by
    cases site
    · exact jump168 h76 _ test
    · exact jump284 h76 _ test
    · contradiction
  obtain ⟨v,t,hend,p76,m76,r76⟩ := br
  have finish : Ready e a.preset (rear site ((region a site).len-(idx+8))) v t := by
    simp only [ite_not] at hend
    exact hend
  refine ⟨v,t,finish,by rw [wordLog,ite_eq_right nw];exact path.join (p64.join (p68.join (p72.join (p76)))),by rw [m76,m72,m68,m64];exact mv,fun d hd ne => (r76 _).trans (k76 d hd ne),
    ⟨by rw [r76 10,z72.other 10 (by decide),z68.other 10 (by decide),z64.other 10 (by decide),r0 10 (by decide) (by decide) (by decide) (by decide)],
      by rw [r76 12,z72.other 12 (by decide),z68.other 12 (by decide),z64.other 12 (by decide),r0 12 (by decide) (by decide) (by decide) (by decide)],
      by rw [r76 15,z72.other 15 (by decide),z68.other 15 (by decide),z64.other 15 (by decide),r0 15 (by decide) (by decide) (by decide) (by decide)],
      by rw [r76 16,z72.other 16 (by decide),z68.other 16 (by decide),z64.other 16 (by decide),r0 16 (by decide) (by decide) (by decide) (by decide)],
      by rw [r76 5,z72.other 5 (by decide),z68.other 5 (by decide),z64.other 5 (by decide),r0 5 (by decide) (by decide) (by decide) (by decide)],
      by rw [r76 30,z72.other 30 (by decide),z68.other 30 (by decide),z64.other 30 (by decide),r0 30 (by decide) (by decide) (by decide) (by decide)]⟩,
    ⟨by rw [r76 11,z72.other 11 (by decide),z68.other 11 (by decide),x64],
      by rw [r76 17,z72.other 17 (by decide),x68],
      by rw [r76 13,x72],by rw [r76 30,z72.other 30 (by decide),z68.other 30 (by decide),z64.other 30 (by decide),r0 30 (by decide) (by decide) (by decide) (by decide)];exact ptr.width⟩⟩

end Lantern.Proofs.RISCV64.StoreCopy
