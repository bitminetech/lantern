import LanternProofs.RlpUint256Stores
import LanternProofs.RISCV64.lantern_rlp_uint256.Route

namespace Lantern.Proofs.RISCV64.lantern_rlp_uint256

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.RlpUint256 Lantern.Models
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.RISCV64.lantern_node_pending (addi)

set_option maxRecDepth 20000
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false

variable {e : Env} {ref : Lantern.Reference.Memory} {a : Args} {b : SailMachine} {s : CPU}

open Lantern.Proofs.RlpUint256


open EthLib.Base.ByteOrder

def initialEvents (e : Env) (a : Args) (v : Nat) :=
  [quietEvent e 0,quietEvent e 1,quietEvent e 2,quietEvent e 3,quietEvent e 4] ++
    scanEvents e a v 31 ++ routeEvents e v ++ if v < 128 then [] else [quietEvent e 15]

theorem setup (he : Entry ref a) (ha : admitted e ref a) :
    ∃ n t, At e n t (if value ref a < 128 then 24 else 16) ∧
      (¬ value ref a < 128 → get t 29 = addr a.view ∧ get t 30 = addr (digits (value ref a))) ∧
      get t 6 = addr (if value ref a < 128 then lowTag (value ref a) else 128) ∧
      get t 7 = addr (cursor 0) ∧ get t 28 = addr (port a 0) ∧
      Framed ref a t.mem ∧ Fragment e e.sail e.cpu n t (initialEvents e a (value ref a)) := by
  let s0 := e.cpu
  have p0 : At e e.sail s0 0 := ⟨initialCore ha, by
    change e.cpu.pc = e.base + addr 0
    simpa only [ha.1.entryOffset] using ha.2.1.pc⟩
  have ptr : get s0 10 = addr a.view := ha.2.1.argRegs 0 (by simp [argsList,RlpHeader.argsList])
  have out : get s0 11 = addr a.out := ha.2.1.argRegs 1 (by simp [argsList,RlpHeader.argsList])
  let s1 := aluCpu s0 6 (addr 128)
  obtain ⟨b1,p1,w0⟩ := addImm (i := ⟨0,by decide⟩) p0 6 0 128 rfl (by decide) (addr 128) rfl
  let s2 := aluCpu s1 7 (addr 1)
  obtain ⟨b2,p2,w1⟩ := addImm (i := ⟨1,by decide⟩) p1 7 0 1 rfl (by decide) (addr 1) rfl
  let s3 := aluCpu s2 28 (addr (port a 0))
  obtain ⟨b3,p3,w2⟩ := addImm (i := ⟨2,by decide⟩) p2 28 11 47 rfl (by decide) (addr (port a 0)) (by change get s0 11 + _ = _;rw [out];exact (BitVec.ofNat_add ..).symm)
  let s4 := aluCpu s3 29 (addr (a.view+31))
  obtain ⟨b4,p4,w3⟩ := addImm (i := ⟨3,by decide⟩) p3 29 10 31 rfl (by decide) (addr (a.view+31)) (by change get s0 10 + _ = _;rw [ptr];exact (BitVec.ofNat_add ..).symm)
  let s5 := aluCpu s4 30 (addr 32)
  obtain ⟨b5,p5,w4⟩ := addImm (i := ⟨4,by decide⟩) p4 30 0 32 rfl (by decide) (addr 32) rfl
  have in0 : get s5 29 = addr (a.view+31) := rfl
  have out0 : get s5 28 = addr (port a 0) := rfl
  have base0 : get s5 10 = addr a.view := ptr
  have first := fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (w0) w1) w2) w3) w4
  obtain ⟨b6,t,P,D,L,A,T,C,O,F,W⟩ :=
    scan he ha _ rfl 31 (by decide) (valueLt ref a) p5 in0 rfl base0 rfl rfl out0
      (fun q _ => ha.2.1.memory q)
  obtain ⟨n,u,ready,len,base,tag0,count,ptr,fr,walk⟩ := route ha _ P D L A T C O F
  have all := fragmentAppend (fragmentAppend (first) W) walk
  unfold initialEvents
  by_cases h : value ref a < 128
  · rw [ite_eq_left h] at ready
    rw [ite_eq_left h,ite_eq_left h,ite_eq_left h,List.append_nil]
    rw [ite_eq_left h] at tag0
    exact ⟨n,u,ready,fun hn => (hn h).elim,tag0,count,ptr,fr,all⟩
  · rw [ite_eq_right h] at ready tag0
    rw [ite_eq_right h,ite_eq_right h,ite_eq_right h]
    have eq : width (value ref a) = digits (value ref a) := by
      rw [digits,ite_eq_right h,width]
      split
      · exact (byteLength_eq_of_bounds (k := 0) (by omega) (by omega)).symm
      · rfl
    rw [eq] at len
    obtain ⟨last,p,w⟩ := addImm (i := ⟨15,by decide⟩) ready 29 10 0 rfl (by decide)
      (addr a.view) (by rw [base];exact BitVec.add_zero _)
    exact ⟨last,_,p,fun _ => ⟨rfl,len⟩,tag0,count,ptr,fr,fragmentAppend all w⟩

end Lantern.Proofs.RISCV64.lantern_rlp_uint256
