import LanternProofs.StoreResizeChunk
import LanternProofs.StoreResizeSchedule
import LanternProofs.RISCV64.StoreCopy.Pointers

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

theorem singleWord (ha : admitted e m a) (he : Entry m a) (valid : Valid a (region a site))
    (hi : idx+8 ≤ (region a site).len) (al : idx%8 = 0) (nw : site ≠ .votes)
    (h : Ready e a.preset (baseOf site+56) u s) (keep : Held e s)
    (ptr : Pointers s (region a site) idx) :
    ∃ v t, Ready e a.preset (baseOf site+64) v t ∧ Segment e u s v t [
rwEvent e (baseOf site+56) false ((region a site).src + idx) 8,
      rwEvent e (baseOf site+60) true ((region a site).dst + idx) 8] ∧
      Moved s.mem t.mem ((region a site).src + idx) ((region a site).dst + idx) 8 ∧
      Held e t ∧ ∀ j : Reg, j ≠ 6 → j ≠ 7 → j ≠ 28 → j ≠ 29 → t.reg j = s.reg j := by
  let q := region a site
  have h56 := h
  have k56 := keep
  have mv0 := Moved.empty s.mem (q.src + idx) (q.dst + idx)
  have span56 := valid.input he (i:=idx+0) (by omega) (by omega)
  have loc56 : s.reg 11 + (0 : BitVec 12).signExtend 64 = addr (q.src+(idx+0)) := by
    rw [ptr.src];exact plusAddr _ 0 _ (Nat.add_assoc ..)
  obtain ⟨u60,s60,h60,p56,z56⟩ := load8 h56 (by cases site <;> decide) (by cases site <;> decide)
    6 (by decide) 11 0 (by generalize a.preset = pr;cases site <;> cases pr <;> first | contradiction | decide) (by
      cases site
      · exact decode148 a.preset _ h56.board
      · exact decode264 a.preset _ h56.board
      · contradiction
      ) (q.src+(idx+0)) span56.fit span56.aligned
    (fun p hp => by rw [← ha.1.read];exact ha.2.readPerm p (span56.rd p hp)) loc56
  have k60 := k56.put z56 (by unfold Guard;decide)
  have b60 : s60.mem = s.mem := by rw [z56.mem]
  have span60 := valid.sink he (i:=idx+0) (by omega) (by omega)
  have loc60 : s60.reg 17 + (0 : BitVec 12).signExtend 64 = addr (q.dst+(idx+0)) := by
    rw [z56.other 17 (by decide),ptr.dst];exact plusAddr _ 0 _ (Nat.add_assoc ..)
  have val60 : s60.reg 6 = addr (u64At s.mem (q.src+(idx+0))) := by
    rw [z56.value]
    rfl
  obtain ⟨u64,s64,h64,p60,r60,wr60⟩ := storeOutput ha h60
    (by cases site <;> decide) (by cases site <;> decide)
    6 17 0 (by generalize a.preset = pr;cases site <;> cases pr <;> first | contradiction | decide) (by
      cases site
      · exact decode152 a.preset _ h60.board
      · exact decode268 a.preset _ h60.board
      · contradiction
      ) span60.fit span60.aligned loc60
    span60.wr val60 (StoreSize.u64At_lt ..)
  have k64 : Held e s64 := fun d hd ne => (r60 _).trans (k60 d hd ne)
  rw [b60] at wr60
  have mv8 := wordMore he valid (i:=idx) (n:=0) (by omega) mv0 wr60
  refine ⟨_,_,h64,p56.join (p60),mv8,k64,?_⟩
  intro j a0 a1 a2 a3
  rw [r60 j,z56.other j a0]

end Lantern.Proofs.RISCV64.StoreCopy
