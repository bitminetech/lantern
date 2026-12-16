import LanternProofs.X86_64.DbDiffer.Merge

namespace Lantern.X86_64.DbDiffer

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.DbDiffer Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.X86_64.lantern_node_size (shift shlStep shrStep)

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s : Cpu}

def roundLog (e : Env) (a : Args) (i : Nat) (log : Log) :=
  (e.base+36,i36) :: (e.base+41,i41) :: (e.base+44,i44) ::
  (if i < a.common then (e.base+46,i46) :: (mergeLog e a i log) else (mergeLog e a i log))

def roundData (a : Args) (i : Nat) (data : List DataAccess) :=
  DataAccess.mk false (addr (a.state + i)) 1 ::
    (if i < a.common then ⟨false,addr (a.base + i),1⟩ :: data else data)

theorem round (he : Entry m a) (ha : admitted e m a) (i : Nat) (hi : i < a.stop) (v : BitVec 64)
    (h : At e s 36 e.cpu.mem)
    (state : s.regs.get .rsi = addr a.state)
    (base : s.regs.get .rdi = addr a.base)
    (common : s.regs.get .r8 = addr a.common)
    (size : s.regs.get .r9 = addr a.size)
    (ix : s.regs.get .rdx = addr (i))
    (lim : s.regs.get .r10 = addr (a.start+8))
    (acc : s.regs.get .rax = v)
    (log : Log) (data : List DataAccess)
    (next : ∀ t, At e t (if i+1 < a.stop then 36 else 67) e.cpu.mem →
      t.regs.get .rsi = addr a.state →
      t.regs.get .rdi = addr a.base →
      t.regs.get .r8 = addr a.common →
      t.regs.get .r9 = addr a.size →
      t.regs.get .rdx = addr (i+1) →
      t.regs.get .r10 = addr (a.start+8) →
      t.regs.get .rax = v ||| delta m a i →
      Runs e a t (ref m a) log data) :
    Runs e a s (ref m a) (roundLog e a i log) (roundData a i data) := by
  have bounds := he.bounds
  have ptr0 : s.regs.get .rsi + s.regs.get .rdx = addr (a.state + i) := by
    rw [show s.regs.get .rsi = _ from state,show s.regs.get .rdx = _ from ix,← BitVec.ofNat_add]
  refine putStep ha h i36 rfl (by decide) rfl rfl rfl .r11 ((m (addr (a.state + i))).zeroExtend 64) [⟨false,addr (a.state + i),1⟩] ?_ _ _ ?_
  · intro t ht
    rw [ht,i36Step h.live]
    refine ⟨h.same (len := 5) h.live rfl rfl ?_ rfl rfl,?_,?_,?_⟩
    · intro z hz
      cases z <;> first | rfl | simp at hz
    · change (s.mem.read (s.regs.get .rsi + s.regs.get .rdx)).setWidth 64 = _
      rw [ptr0,h.memory,ha.2.memory]
    · intro z hz
      cases z <;> first | rfl | contradiction
    · simp [accessOf,dataAccesses,operandAccess,i36,Ea.addr,Ea.offset,Scale.toVal,ptr0]
  intro s1 h1 val1 keep1
  by_cases inBase : i < a.common
  · simp only [inBase,ite_true,ite_false,dite_true,dite_false]
    refine cmpBranch ha h1 i41 rfl (by decide) rfl rfl rfl rfl (i) (a.common) ?_
      .ae (4) 50 (46) (by decide) rfl rfl (by decide) ?_ _ _ ?_
    · rw [op41 h1.live,show s1.regs.get .rdx = _ from ((keep1 .rdx (by decide)).trans ix),show s1.regs.get .r8 = _ from ((keep1 .r8 (by decide)).trans common)] <;> rfl
    · rw [aboveEq _ _ (by omega) (by omega)]
      simp only [decide_eq_true_eq] <;>
        split <;> first | rfl | omega
    intro s2 h2 same2
    have ptr2 : s2.regs.get .rdi + s2.regs.get .rdx = addr (a.base + i) := by
      rw [show s2.regs.get .rdi = _ from ((congrArg (fun z => z.get .rdi) same2).trans ((keep1 .rdi (by decide)).trans base)),show s2.regs.get .rdx = _ from ((congrArg (fun z => z.get .rdx) same2).trans ((keep1 .rdx (by decide)).trans ix)),← BitVec.ofNat_add]
    refine putStep ha h2 i46 rfl (by decide) rfl rfl rfl .r11 (delta m a i) [⟨false,addr (a.base + i),1⟩] ?_ _ _ ?_
    · intro t ht
      rw [ht,op46 h2.live]
      refine ⟨h2.same (len := 4) h2.live rfl rfl ?_ rfl rfl,?_,?_,?_⟩
      · intro z hz
        cases z <;> first | rfl | simp at hz
      · change Value.writeView .b (s2.regs.get .r11) (Value.trunc .b
          (Value.trunc .b (s2.regs.get .r11) ^^^ s2.mem.readSize .b (s2.regs.get .rdi + s2.regs.get .rdx))) = _
        rw [readByte,ptr2,h2.memory,ha.2.memory,show s2.regs.get .r11 = _ from ((congrArg (fun z => z.get .r11) same2).trans val1),lowXor,delta,ite_eq_left inBase]
      · intro z hz
        cases z <;> first | rfl | contradiction
      · simp [accessOf,dataAccesses,operandAccess,i46,Ea.addr,Ea.offset,Scale.toVal,ptr2]
    intro s3 h3 val3 keep3
    exact merge he ha i hi v h3
      ((keep3 .rsi (by decide)).trans ((congrArg (fun z => z.get .rsi) same2).trans ((keep1 .rsi (by decide)).trans state)))
      ((keep3 .rdi (by decide)).trans ((congrArg (fun z => z.get .rdi) same2).trans ((keep1 .rdi (by decide)).trans base)))
      ((keep3 .r8 (by decide)).trans ((congrArg (fun z => z.get .r8) same2).trans ((keep1 .r8 (by decide)).trans common)))
      ((keep3 .r9 (by decide)).trans ((congrArg (fun z => z.get .r9) same2).trans ((keep1 .r9 (by decide)).trans size)))
      ((keep3 .rdx (by decide)).trans ((congrArg (fun z => z.get .rdx) same2).trans ((keep1 .rdx (by decide)).trans ix)))
      ((keep3 .r10 (by decide)).trans ((congrArg (fun z => z.get .r10) same2).trans ((keep1 .r10 (by decide)).trans lim)))
      ((keep3 .rax (by decide)).trans ((congrArg (fun z => z.get .rax) same2).trans ((keep1 .rax (by decide)).trans acc)))
      val3 log data next
  · simp only [inBase,ite_true,ite_false,dite_true,dite_false]
    refine cmpBranch ha h1 i41 rfl (by decide) rfl rfl rfl rfl (i) (a.common) ?_
      .ae (4) 50 (50) (by decide) rfl rfl (by decide) ?_ _ _ ?_
    · rw [op41 h1.live,show s1.regs.get .rdx = _ from ((keep1 .rdx (by decide)).trans ix),show s1.regs.get .r8 = _ from ((keep1 .r8 (by decide)).trans common)] <;> rfl
    · rw [aboveEq _ _ (by omega) (by omega)]
      simp only [decide_eq_true_eq] <;>
        split <;> first | rfl | omega
    intro s2 h2 same2
    have padded : s2.regs.get .r11 = delta m a i := by
      rw [show s2.regs.get .r11 = _ from ((congrArg (fun z => z.get .r11) same2).trans val1),delta,ite_eq_right inBase]
      exact BitVec.xor_zero.symm
    exact merge he ha i hi v h2
      ((congrArg (fun z => z.get .rsi) same2).trans ((keep1 .rsi (by decide)).trans state))
      ((congrArg (fun z => z.get .rdi) same2).trans ((keep1 .rdi (by decide)).trans base))
      ((congrArg (fun z => z.get .r8) same2).trans ((keep1 .r8 (by decide)).trans common))
      ((congrArg (fun z => z.get .r9) same2).trans ((keep1 .r9 (by decide)).trans size))
      ((congrArg (fun z => z.get .rdx) same2).trans ((keep1 .rdx (by decide)).trans ix))
      ((congrArg (fun z => z.get .r10) same2).trans ((keep1 .r10 (by decide)).trans lim))
      ((congrArg (fun z => z.get .rax) same2).trans ((keep1 .rax (by decide)).trans acc))
      padded log data next

end Lantern.X86_64.DbDiffer
