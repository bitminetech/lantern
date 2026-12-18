import LanternProofs.X86_64.ConsolidationUpdate.Ready
import LanternProofs.X86_64.ConsolidationUpdate.Scalar0

namespace Lantern.Proofs.X86_64.ConsolidationUpdate

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ChurnUpdate
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ChurnUpdate
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


def Saved (e : Env) (b : Memory) :=
  u64At b (low e+8) = (e.cpu.regs.get .rdi).toNat ∧
  u64At b (low e+16) = (e.cpu.regs.get .rsi).toNat ∧
  u64At b (low e+24) = (e.cpu.regs.get .r8).toNat ∧
  u64At b (low e+32) = (e.cpu.regs.get .r9).toNat

theorem Saved.keep {u v : Memory} (h : Saved e u) (ha : admitted e m a)
    (same : ∀ q, Within (low e+8) 32 q → v q = u q) : Saved e v := by
  have keep (i : Nat) (lo : 8 ≤ i) (hi : i ≤ 32) : u64At v (low e+i) = u64At u (low e+i) :=
    wordEq (lowFit ha (by omega)) (fun _ hp => same _ (by unfold Within at *;omega))
  exact ⟨(keep 8 (by decide) (by decide)).trans h.1,(keep 16 (by decide) (by decide)).trans h.2.1,
    (keep 24 (by decide) (by decide)).trans h.2.2.1,(keep 32 (by decide) (by decide)).trans h.2.2.2⟩

def prep (e : Env) := [entry e 0 i0, entry e 4 i4, entry e 8 i8, entry e 13 i13, entry e 18 i18, entry e 23 i23, entry e 26 i26, entry e 29 i29]
def prepData (e : Env) := [wr (low e+8) 8,wr (low e+16) 8,wr (low e+24) 8,wr (low e+32) 8]

structure Prepared (e : Env) (m : Memory) (a : Args) (s : Cpu) : Prop where
  ready : Ready e a s 34
  seg : Segment e e.cpu s (prep e) (prepData e)
  original : Original e m s.mem.read
  saved : Saved e s.mem.read
  state : s.regs.get .rdi = addr a.state
  cfg : s.regs.get .rsi = addr a.config
  scratch : s.regs.get .rdx = addr a.scratch
  tmp : s.regs.get .rcx = addr (tmp e)

theorem prepare (ha : admitted e m a) : ∃ s, Prepared e m a s := by
  let s0 := e.cpu
  have h0 : Ready e a s0 0 := Ready.init ha
  generalize st0 : step i0 s0 = s4
  obtain ⟨pc0,l0,df0,m0,x0,r0⟩ := exec0 h0.live st0.symm
  have p0 := single ha h0 i0 rfl (by decide) (by decide) st0.symm (xs:=[]) rfl
  have h4 : Ready e a s4 4 := h0.move pc0 l0 df0 m0 .rsp (by simp [sysvCalleeSaved]) r0 (by rw [x0,h0.slot];change e.cpu.regs.get .rsp - 56#64 = addr (low e+8);rw [lowAddr ha,addr,addr,BitVec.ofNat_add];bv_omega)
  have o4 : Original e m s4.mem.read := by rw [m0];exact fun q _ => ha.2.1.memory q
  generalize st4 : step i4 s4 = s8
  obtain ⟨pc4,l4,df4,m4,r4⟩ := exec4 h4.live st4.symm
  have loc4 : s4.regs.get .rsp = addr (low e+8) := by exact h4.slot
  rw [loc4] at m4
  have p4 := single ha h4 i4 rfl (by decide) (by decide) st4.symm (xs:=[wr (low e+8) 8]) (by simp [accessOf,dataAccesses,operandAccess,i4,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc4)
  rw [r0 .rdi (by decide)] at m4
  obtain ⟨fr4,z4⟩ := stored (k:=8) ha h4.frame _ (by decide) m4
  have h8 : Ready e a s8 8 := h4.store pc4 l4 df4 r4 fr4 rfl
  have o8 : Original e m s8.mem.read :=
    fun q ns => (z4.frame q (fun hw => ns (localByte ha (by decide) hw))).trans (o4 q ns)
  generalize st8 : step i8 s8 = s13
  obtain ⟨pc8,l8,df8,m8,r8⟩ := exec8 h8.live st8.symm
  have loc8 : s8.regs.get .rsp + 8 = addr (low e+16) := by rw [h8.slot];simp [sp,addr,BitVec.ofNat_add,BitVec.add_assoc]
  rw [loc8] at m8
  have p8 := single ha h8 i8 rfl (by decide) (by decide) st8.symm (xs:=[wr (low e+16) 8]) (by simp [accessOf,dataAccesses,operandAccess,i8,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc8)
  rw [r4,r0 .rsi (by decide)] at m8
  obtain ⟨fr8,z8⟩ := stored (k:=16) ha h8.frame _ (by decide) m8
  have h13 : Ready e a s13 13 := h8.store pc8 l8 df8 r8 fr8 rfl
  have o13 : Original e m s13.mem.read :=
    fun q ns => (z8.frame q (fun hw => ns (localByte ha (by decide) hw))).trans (o8 q ns)
  generalize st13 : step i13 s13 = s18
  obtain ⟨pc13,l13,df13,m13,r13⟩ := exec13 h13.live st13.symm
  have loc13 : s13.regs.get .rsp + 16 = addr (low e+24) := by rw [h13.slot];simp [sp,addr,BitVec.ofNat_add,BitVec.add_assoc]
  rw [loc13] at m13
  have p13 := single ha h13 i13 rfl (by decide) (by decide) st13.symm (xs:=[wr (low e+24) 8]) (by simp [accessOf,dataAccesses,operandAccess,i13,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc13)
  rw [r8,r4,r0 .r8 (by decide)] at m13
  obtain ⟨fr13,z13⟩ := stored (k:=24) ha h13.frame _ (by decide) m13
  have h18 : Ready e a s18 18 := h13.store pc13 l13 df13 r13 fr13 rfl
  have o18 : Original e m s18.mem.read :=
    fun q ns => (z13.frame q (fun hw => ns (localByte ha (by decide) hw))).trans (o13 q ns)
  generalize st18 : step i18 s18 = s23
  obtain ⟨pc18,l18,df18,m18,r18⟩ := exec18 h18.live st18.symm
  have loc18 : s18.regs.get .rsp + 24 = addr (low e+32) := by rw [h18.slot];simp [sp,addr,BitVec.ofNat_add,BitVec.add_assoc]
  rw [loc18] at m18
  have p18 := single ha h18 i18 rfl (by decide) (by decide) st18.symm (xs:=[wr (low e+32) 8]) (by simp [accessOf,dataAccesses,operandAccess,i18,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc18)
  rw [r13,r8,r4,r0 .r9 (by decide)] at m18
  obtain ⟨fr18,z18⟩ := stored (k:=32) ha h18.frame _ (by decide) m18
  have h23 : Ready e a s23 23 := h18.store pc18 l18 df18 r18 fr18 rfl
  have o23 : Original e m s23.mem.read :=
    fun q ns => (z18.frame q (fun hw => ns (localByte ha (by decide) hw))).trans (o18 q ns)
  generalize st23 : step i23 s23 = s26
  obtain ⟨pc23,l23,df23,m23,x23,r23⟩ := exec23 h23.live st23.symm
  have p23 := single ha h23 i23 rfl (by decide) (by decide) st23.symm (xs:=[]) rfl
  have h26 : Ready e a s26 26 := h23.move pc23 l23 df23 m23 .rsi (by simp [sysvCalleeSaved]) r23 (by rw [r23 _ (by decide)];exact h23.slot)
  generalize st26 : step i26 s26 = s29
  obtain ⟨pc26,l26,df26,m26,x26,r26⟩ := exec26 h26.live st26.symm
  have p26 := single ha h26 i26 rfl (by decide) (by decide) st26.symm (xs:=[]) rfl
  have h29 : Ready e a s29 29 := h26.move pc26 l26 df26 m26 .rdx (by simp [sysvCalleeSaved]) r26 (by rw [r26 _ (by decide)];exact h26.slot)
  generalize st29 : step i29 s29 = s34
  obtain ⟨pc29,l29,df29,m29,x29,r29⟩ := exec29 h29.live st29.symm
  have p29 := single ha h29 i29 rfl (by decide) (by decide) st29.symm (xs:=[]) rfl
  have h34 : Ready e a s34 34 := h29.move pc29 l29 df29 m29 .rcx (by simp [sysvCalleeSaved]) r29 (by rw [r29 _ (by decide)];exact h29.slot)
  refine ⟨s34,h34,(((((((p0.join p4).join p8).join p13).join p18).join p23).join p26).join p29),by rw [m29,m26,m23];exact o23,?_,?_,?_,?_,?_⟩
  · rw [m29,m26,m23]
    refine ⟨?_,?_,?_,z18.value⟩
    · refine Eq.trans (wordEq (lowFit ha (i:=8) (by decide)) ?_) (show u64At s8.mem.read _ = _ from z4.value)
      intro q hq
      rw [z18.frame q (by unfold Within at *;omega),z13.frame q (by unfold Within at *;omega),z8.frame q (by unfold Within at *;omega)]
    · refine Eq.trans (wordEq (lowFit ha (i:=16) (by decide)) ?_) (show u64At s13.mem.read _ = _ from z8.value)
      intro q hq
      rw [z18.frame q (by unfold Within at *;omega),z13.frame q (by unfold Within at *;omega)]
    · refine Eq.trans (wordEq (lowFit ha (i:=24) (by decide)) ?_) (show u64At s18.mem.read _ = _ from z13.value)
      intro q hq
      rw [z18.frame q (by unfold Within at *;omega)]
  · rw [r29 .rdi (by decide),r26 .rdi (by decide),r23 .rdi (by decide),r18,r13,r8,r4,r0 .rdi (by decide)]
    exact ha.2.1.argValues 0 (by change 0 < 6;decide)
  · rw [r29 .rsi (by decide),r26 .rsi (by decide),x23,r18,r13,r8,r4,r0 .rdx (by decide)]
    exact ha.2.1.argValues 2 (by change 2 < 6;decide)
  · rw [r29 .rdx (by decide),x26,r23 .rcx (by decide),r18,r13,r8,r4,r0 .rcx (by decide)]
    exact ha.2.1.argValues 3 (by change 3 < 6;decide)
  · rw [x29,h29.slot]
    change addr (low e+8) + 32#64 = addr (low e+40)
    rw [addr,addr,BitVec.ofNat_add,BitVec.ofNat_add,BitVec.add_assoc];rfl

end Lantern.Proofs.X86_64.ConsolidationUpdate
