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

theorem transfer (ha : admitted e m a) (he : Entry m a) (valid : Valid a (region a site))
    (hi : idx+32 ≤ (region a site).len) (al : idx%8 = 0)
    (h : Ready e a.preset (baseOf site+4) u s) (keep : Held e s)
    (ptr : Pointers s (region a site) idx) :
    ∃ v t, Ready e a.preset (baseOf site+36) v t ∧ Segment e u s v t [
rwEvent e (baseOf site+4) false ((region a site).src + idx) 8,
      rwEvent e (baseOf site+8) false ((region a site).src+(idx+8)) 8,
      rwEvent e (baseOf site+12) false ((region a site).src+(idx+16)) 8,
      rwEvent e (baseOf site+16) false ((region a site).src+(idx+24)) 8,
      rwEvent e (baseOf site+20) true ((region a site).dst + idx) 8,
      rwEvent e (baseOf site+24) true ((region a site).dst+(idx+8)) 8,
      rwEvent e (baseOf site+28) true ((region a site).dst+(idx+16)) 8,
      rwEvent e (baseOf site+32) true ((region a site).dst+(idx+24)) 8] ∧
      Moved s.mem t.mem ((region a site).src + idx) ((region a site).dst + idx) 32 ∧
      Held e t ∧ ∀ j : Reg, j ≠ 6 → j ≠ 7 → j ≠ 28 → j ≠ 29 → t.reg j = s.reg j := by
  let q := region a site
  have h4 := h
  have k4 := keep
  have mv0 := Moved.empty s.mem (q.src + idx) (q.dst + idx)
  have span4 := valid.input he (i:=idx+0) (by omega) (by omega)
  have loc4 : s.reg 11 + (0 : BitVec 12).signExtend 64 = addr (q.src+(idx+0)) := by
    rw [ptr.src];exact plusAddr _ 0 _ (Nat.add_assoc ..)
  obtain ⟨u8,s8,h8,p4,z4⟩ := load8 h4 (by cases site <;> decide) (by cases site <;> decide)
    6 (by decide) 11 0 (by generalize a.preset = pr;cases site <;> cases pr <;> decide) (by
      cases site
      · exact decode96 a.preset _ h4.board
      · exact decode212 a.preset _ h4.board
      · exact decode316 a.preset _ h4.board
      ) (q.src+(idx+0)) span4.fit span4.aligned
    (fun p hp => by rw [← ha.1.read];exact ha.2.readPerm p (span4.rd p hp)) loc4
  have k8 := k4.put z4 (by unfold Guard;decide)
  have b8 : s8.mem = s.mem := by rw [z4.mem]
  have span8 := valid.input he (i:=idx+8) (by omega) (by omega)
  have loc8 : s8.reg 11 + (8 : BitVec 12).signExtend 64 = addr (q.src+(idx+8)) := by
    rw [z4.other 11 (by decide),ptr.src];exact plusAddr _ 8 _ (Nat.add_assoc ..)
  obtain ⟨u12,s12,h12,p8,z8⟩ := load8 h8 (by cases site <;> decide) (by cases site <;> decide)
    7 (by decide) 11 8 (by generalize a.preset = pr;cases site <;> cases pr <;> decide) (by
      cases site
      · exact decode100 a.preset _ h8.board
      · exact decode216 a.preset _ h8.board
      · exact decode320 a.preset _ h8.board
      ) (q.src+(idx+8)) span8.fit span8.aligned
    (fun p hp => by rw [← ha.1.read];exact ha.2.readPerm p (span8.rd p hp)) loc8
  have k12 := k8.put z8 (by unfold Guard;decide)
  have b12 : s12.mem = s.mem := by rw [z8.mem,b8]
  have span12 := valid.input he (i:=idx+16) (by omega) (by omega)
  have loc12 : s12.reg 11 + (16 : BitVec 12).signExtend 64 = addr (q.src+(idx+16)) := by
    rw [z8.other 11 (by decide),z4.other 11 (by decide),ptr.src];exact plusAddr _ 16 _ (Nat.add_assoc ..)
  obtain ⟨u16,s16,h16,p12,z12⟩ := load8 h12 (by cases site <;> decide) (by cases site <;> decide)
    28 (by decide) 11 16 (by generalize a.preset = pr;cases site <;> cases pr <;> decide) (by
      cases site
      · exact decode104 a.preset _ h12.board
      · exact decode220 a.preset _ h12.board
      · exact decode324 a.preset _ h12.board
      ) (q.src+(idx+16)) span12.fit span12.aligned
    (fun p hp => by rw [← ha.1.read];exact ha.2.readPerm p (span12.rd p hp)) loc12
  have k16 := k12.put z12 (by unfold Guard;decide)
  have b16 : s16.mem = s.mem := by rw [z12.mem,b12]
  have span16 := valid.input he (i:=idx+24) (by omega) (by omega)
  have loc16 : s16.reg 11 + (24 : BitVec 12).signExtend 64 = addr (q.src+(idx+24)) := by
    rw [z12.other 11 (by decide),z8.other 11 (by decide),z4.other 11 (by decide),ptr.src];exact plusAddr _ 24 _ (Nat.add_assoc ..)
  obtain ⟨u20,s20,h20,p16,z16⟩ := load8 h16 (by cases site <;> decide) (by cases site <;> decide)
    29 (by decide) 11 24 (by generalize a.preset = pr;cases site <;> cases pr <;> decide) (by
      cases site
      · exact decode108 a.preset _ h16.board
      · exact decode224 a.preset _ h16.board
      · exact decode328 a.preset _ h16.board
      ) (q.src+(idx+24)) span16.fit span16.aligned
    (fun p hp => by rw [← ha.1.read];exact ha.2.readPerm p (span16.rd p hp)) loc16
  have k20 := k16.put z16 (by unfold Guard;decide)
  have b20 : s20.mem = s.mem := by rw [z16.mem,b16]
  have span20 := valid.sink he (i:=idx+0) (by omega) (by omega)
  have loc20 : s20.reg 17 + (0 : BitVec 12).signExtend 64 = addr (q.dst+(idx+0)) := by
    rw [z16.other 17 (by decide),z12.other 17 (by decide),z8.other 17 (by decide),z4.other 17 (by decide),ptr.dst];exact plusAddr _ 0 _ (Nat.add_assoc ..)
  have val20 : s20.reg 6 = addr (u64At s.mem (q.src+(idx+0))) := by
    rw [z16.other 6 (by decide),z12.other 6 (by decide),z8.other 6 (by decide),z4.value]
    rfl
  obtain ⟨u24,s24,h24,p20,r20,wr20⟩ := storeOutput ha h20
    (by cases site <;> decide) (by cases site <;> decide)
    6 17 0 (by generalize a.preset = pr;cases site <;> cases pr <;> decide) (by
      cases site
      · exact decode112 a.preset _ h20.board
      · exact decode228 a.preset _ h20.board
      · exact decode332 a.preset _ h20.board
      ) span20.fit span20.aligned loc20
    span20.wr val20 (StoreSize.u64At_lt ..)
  have k24 : Held e s24 := fun d hd ne => (r20 _).trans (k20 d hd ne)
  rw [b20] at wr20
  have mv8 := wordMore he valid (i:=idx) (n:=0) (by omega) mv0 wr20
  have span24 := valid.sink he (i:=idx+8) (by omega) (by omega)
  have loc24 : s24.reg 17 + (8 : BitVec 12).signExtend 64 = addr (q.dst+(idx+8)) := by
    rw [r20 17,z16.other 17 (by decide),z12.other 17 (by decide),z8.other 17 (by decide),z4.other 17 (by decide),ptr.dst];exact plusAddr _ 8 _ (Nat.add_assoc ..)
  have val24 : s24.reg 7 = addr (u64At s.mem (q.src+(idx+8))) := by
    rw [r20 7,z16.other 7 (by decide),z12.other 7 (by decide),z8.value,b8]
    rfl
  obtain ⟨u28,s28,h28,p24,r24,wr24⟩ := storeOutput ha h24
    (by cases site <;> decide) (by cases site <;> decide)
    7 17 8 (by generalize a.preset = pr;cases site <;> cases pr <;> decide) (by
      cases site
      · exact decode116 a.preset _ h24.board
      · exact decode232 a.preset _ h24.board
      · exact decode336 a.preset _ h24.board
      ) span24.fit span24.aligned loc24
    span24.wr val24 (StoreSize.u64At_lt ..)
  have k28 : Held e s28 := fun d hd ne => (r24 _).trans (k24 d hd ne)
  have mv16 := wordMore he valid (i:=idx) (n:=8) (by omega) mv8 wr24
  have span28 := valid.sink he (i:=idx+16) (by omega) (by omega)
  have loc28 : s28.reg 17 + (16 : BitVec 12).signExtend 64 = addr (q.dst+(idx+16)) := by
    rw [r24 17,r20 17,z16.other 17 (by decide),z12.other 17 (by decide),z8.other 17 (by decide),z4.other 17 (by decide),ptr.dst];exact plusAddr _ 16 _ (Nat.add_assoc ..)
  have val28 : s28.reg 28 = addr (u64At s.mem (q.src+(idx+16))) := by
    rw [r24 28,r20 28,z16.other 28 (by decide),z12.value,b12]
    rfl
  obtain ⟨u32,s32,h32,p28,r28,wr28⟩ := storeOutput ha h28
    (by cases site <;> decide) (by cases site <;> decide)
    28 17 16 (by generalize a.preset = pr;cases site <;> cases pr <;> decide) (by
      cases site
      · exact decode120 a.preset _ h28.board
      · exact decode236 a.preset _ h28.board
      · exact decode340 a.preset _ h28.board
      ) span28.fit span28.aligned loc28
    span28.wr val28 (StoreSize.u64At_lt ..)
  have k32 : Held e s32 := fun d hd ne => (r28 _).trans (k28 d hd ne)
  have mv24 := wordMore he valid (i:=idx) (n:=16) (by omega) mv16 wr28
  have span32 := valid.sink he (i:=idx+24) (by omega) (by omega)
  have loc32 : s32.reg 17 + (24 : BitVec 12).signExtend 64 = addr (q.dst+(idx+24)) := by
    rw [r28 17,r24 17,r20 17,z16.other 17 (by decide),z12.other 17 (by decide),z8.other 17 (by decide),z4.other 17 (by decide),ptr.dst];exact plusAddr _ 24 _ (Nat.add_assoc ..)
  have val32 : s32.reg 29 = addr (u64At s.mem (q.src+(idx+24))) := by
    rw [r28 29,r24 29,r20 29,z16.value,b16]
    rfl
  obtain ⟨u36,s36,h36,p32,r32,wr32⟩ := storeOutput ha h32
    (by cases site <;> decide) (by cases site <;> decide)
    29 17 24 (by generalize a.preset = pr;cases site <;> cases pr <;> decide) (by
      cases site
      · exact decode124 a.preset _ h32.board
      · exact decode240 a.preset _ h32.board
      · exact decode344 a.preset _ h32.board
      ) span32.fit span32.aligned loc32
    span32.wr val32 (StoreSize.u64At_lt ..)
  have k36 : Held e s36 := fun d hd ne => (r32 _).trans (k32 d hd ne)
  have mv32 := wordMore he valid (i:=idx) (n:=24) (by omega) mv24 wr32
  refine ⟨_,_,h36,p4.join (p8.join (p12.join (p16.join (p20.join (p24.join (p28.join (p32))))))),mv32,k36,?_⟩
  intro j a0 a1 a2 a3
  rw [r32 j,r28 j,r24 j,r20 j,z16.other j a3,z12.other j a2,z8.other j a1,z4.other j a0]

end Lantern.Proofs.RISCV64.StoreCopy
