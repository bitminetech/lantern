import LanternProofs.X86_64.DbDiffer.Choose

namespace Lantern.X86_64.DbDiffer

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.DbDiffer Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.X86_64.lantern_node_size (shift shlStep shrStep)

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s : Cpu}

theorem shifted (x : Nat) : addr x <<< 3 = addr (x*8) := by
  unfold addr
  rw [BitVec.shiftLeft_eq_mul_twoPow,BitVec.ofNat_mul]
  rfl

def trace (e : Env) (_m : Memory) (a : Args) :=
  (e.base+0,i0) :: (e.base+3,i3) :: (e.base+7,i7) :: (e.base+11,i11) :: (e.base+15,i15) :: chooseLog e a

def accesses (e : Env) (_m : Memory) (a : Args) :=
  DataAccess.mk false (addr a.range) 8 :: ⟨false,addr (a.range+8),8⟩ ::
    ⟨false,addr (a.range+16),8⟩ :: chooseData e a

theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Runs e a e.cpu (ref m a) (trace e m a) (accesses e m a) := by
  let s := e.cpu
  have h : At e s 0 e.cpu.mem :=
    ⟨ha.2.live, by rw [← ha.1.offset]; exact ha.2.pc, rfl, fun _ _ => rfl, ha.2.direction, rfl⟩
  have base : s.regs.get .rdi = addr a.base := ha.2.argValues 0 (by simp [argsList])
  have state : s.regs.get .rsi = addr a.state := ha.2.argValues 1 (by simp [argsList])
  have rangeArg : s.regs.get .rdx = addr a.range := ha.2.argValues 2 (by simp [argsList])
  have fits0 : Fits (a.range) 8 := by have hf := he.rangeFit;unfold Fits at hf ⊢;omega
  refine putStep ha h i0 rfl (by decide) rfl rfl rfl .r8 (addr (u64At m (a.range))) [⟨false,addr (a.range),8⟩] ?_ _ _ ?_
  · intro t ht
    rw [ht,op0 h.live]
    refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_,?_⟩
    · intro z hz
      cases z <;> first | rfl | simp at hz
    · change s.mem.readSize .q (s.regs.get .rdx) = _
      rw [rangeArg,h.memory,readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory fits0]
    · intro z hz
      cases z <;> first | rfl | contradiction
    · simp [accessOf,dataAccesses,operandAccess,i0,Ea.addr,Ea.offset,Scale.toVal,rangeArg]
  intro s1 h1 val1 keep1
  change s1.regs.get .r8 = addr (u64At m a.range) at val1
  rw [he.commonEq] at val1
  have fits3 : Fits (a.range+8) 8 := by have hf := he.rangeFit;unfold Fits at hf ⊢;omega
  have ptr1 : s1.regs.get .rdx + 8#64 = addr (a.range+8) := by
    rw [show s1.regs.get .rdx = _ from ((keep1 .rdx (by decide)).trans rangeArg),← show addr 8 = 8#64 from rfl,← BitVec.ofNat_add]
  refine putStep ha h1 i3 rfl (by decide) rfl rfl rfl .r9 (addr (u64At m (a.range+8))) [⟨false,addr (a.range+8),8⟩] ?_ _ _ ?_
  · intro t ht
    rw [ht,op3 h1.live]
    refine ⟨h1.same (len := 4) h1.live rfl rfl ?_ rfl rfl,?_,?_,?_⟩
    · intro z hz
      cases z <;> first | rfl | simp at hz
    · change s1.mem.readSize .q (s1.regs.get .rdx + 8#64) = _
      rw [ptr1,h1.memory,readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory fits3]
    · intro z hz
      cases z <;> first | rfl | contradiction
    · simp [accessOf,dataAccesses,operandAccess,i3,Ea.addr,Ea.offset,Scale.toVal,ptr1]
  intro s2 h2 val2 keep2
  rw [he.sizeEq] at val2
  have fits7 : Fits (a.range+16) 8 := by have hf := he.rangeFit;unfold Fits at hf ⊢;omega
  have ptr2 : s2.regs.get .rdx + 16#64 = addr (a.range+16) := by
    rw [show s2.regs.get .rdx = _ from ((keep2 .rdx (by decide)).trans ((keep1 .rdx (by decide)).trans rangeArg)),← show addr 16 = 16#64 from rfl,← BitVec.ofNat_add]
  refine putStep ha h2 i7 rfl (by decide) rfl rfl rfl .rdx (addr (u64At m (a.range+16))) [⟨false,addr (a.range+16),8⟩] ?_ _ _ ?_
  · intro t ht
    rw [ht,op7 h2.live]
    refine ⟨h2.same (len := 4) h2.live rfl rfl ?_ rfl rfl,?_,?_,?_⟩
    · intro z hz
      cases z <;> first | rfl | simp at hz
    · change s2.mem.readSize .q (s2.regs.get .rdx + 16#64) = _
      rw [ptr2,h2.memory,readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory fits7]
    · intro z hz
      cases z <;> first | rfl | contradiction
    · simp [accessOf,dataAccesses,operandAccess,i7,Ea.addr,Ea.offset,Scale.toVal,ptr2]
  intro s3 h3 val3 keep3
  rw [he.wordEq] at val3
  refine putStep ha h3 i11 rfl (by decide) rfl rfl rfl .rdx (addr a.start) [] ?_ _ _ ?_
  · intro t ht
    rw [ht,shlStep s3 .rdx 3 3 h3.live rfl (by decide)]
    refine ⟨h3.same (len := 4) h3.live rfl rfl ?_ rfl rfl,?_,?_,?_⟩
    · intro z hz
      cases z <;> first | rfl | simp at hz
    · change s3.regs.get .rdx <<< 3 = _
      rw [val3,shifted];rfl
    · intro z hz
      cases z <;> first | rfl | contradiction
    · rfl
  intro s4 h4 val4 keep4
  refine putStep ha h4 i15 rfl (by decide) rfl rfl rfl .r10 (addr (a.start+8)) [] ?_ _ _ ?_
  · intro t ht
    rw [ht,op15 h4.live]
    refine ⟨h4.same (len := 4) h4.live rfl rfl ?_ rfl rfl,?_,?_,?_⟩
    · intro z hz
      cases z <;> first | rfl | simp at hz
    · change s4.regs.get .rdx + 8#64 = _
      rw [val4,show 8#64 = addr 8 from rfl,← BitVec.ofNat_add]
    · intro z hz
      cases z <;> first | rfl | contradiction
    · rfl
  intro s5 h5 val5 keep5
  exact choose he ha h5
    ((keep5 .rsi (by decide)).trans ((keep4 .rsi (by decide)).trans ((keep3 .rsi (by decide)).trans ((keep2 .rsi (by decide)).trans ((keep1 .rsi (by decide)).trans state)))))
    ((keep5 .rdi (by decide)).trans ((keep4 .rdi (by decide)).trans ((keep3 .rdi (by decide)).trans ((keep2 .rdi (by decide)).trans ((keep1 .rdi (by decide)).trans base)))))
    ((keep5 .r8 (by decide)).trans ((keep4 .r8 (by decide)).trans ((keep3 .r8 (by decide)).trans ((keep2 .r8 (by decide)).trans val1))))
    ((keep5 .r9 (by decide)).trans ((keep4 .r9 (by decide)).trans ((keep3 .r9 (by decide)).trans val2)))
    ((keep5 .rdx (by decide)).trans val4)
    val5

end Lantern.X86_64.DbDiffer
