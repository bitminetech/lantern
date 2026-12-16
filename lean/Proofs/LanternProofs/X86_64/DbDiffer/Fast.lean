import LanternProofs.X86_64.DbDiffer.Publish

namespace Lantern.X86_64.DbDiffer

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.DbDiffer Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.X86_64.lantern_node_size (shift shlStep shrStep)

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s : Cpu}

def fastLog (e : Env) := (e.base+24,i24)::(e.base+28,i28)::(e.base+32,i32)::resultLog e
def fastData (e : Env) (a : Args) :=
  DataAccess.mk false (addr (a.state+a.start)) 8 :: ⟨false,addr (a.base+a.start),8⟩ :: exitData e a

theorem fast (he : Entry m a) (ha : admitted e m a) (hf : a.start+8 ≤ a.common)
    (h : At e s 24 e.cpu.mem) (ix : s.regs.get .rdx = addr a.start) :
    Runs e a s (ref m a) (fastLog e) (fastData e a) := by
  have := he.shorter
  have state : s.regs.get .rsi = addr a.state := (h.regs .rsi (by simp)).trans (ha.2.argValues 1 (by simp [argsList]))
  have base : s.regs.get .rdi = addr a.base := (h.regs .rdi (by simp)).trans (ha.2.argValues 0 (by simp [argsList]))
  have fits24 : Fits (a.state+a.start) 8 := by have hf := he.stateFit;unfold Fits at hf ⊢;omega
  have ptr0 : s.regs.get .rsi + s.regs.get .rdx = addr (a.state+a.start) := by
    rw [show s.regs.get .rsi = _ from state,show s.regs.get .rdx = _ from ix,← BitVec.ofNat_add]
  refine putStep ha h i24 rfl (by decide) rfl rfl rfl .rax (addr (u64At m (a.state+a.start))) [⟨false,addr (a.state+a.start),8⟩] ?_ _ _ ?_
  · intro t ht
    rw [ht,op24 h.live]
    refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_,?_⟩
    · intro z hz
      cases z <;> first | rfl | simp at hz
    · change s.mem.readSize .q (s.regs.get .rsi + s.regs.get .rdx) = _
      rw [ptr0,h.memory,readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory fits24]
    · intro z hz
      cases z <;> first | rfl | contradiction
    · simp [accessOf,dataAccesses,operandAccess,i24,Ea.addr,Ea.offset,Scale.toVal,ptr0]
  intro s1 h1 val1 keep1
  have fits28 : Fits (a.base+a.start) 8 := by have hf := he.baseFit;unfold Fits at hf ⊢;omega
  have ptr1 : s1.regs.get .rdi + s1.regs.get .rdx = addr (a.base+a.start) := by
    rw [show s1.regs.get .rdi = _ from ((keep1 .rdi (by decide)).trans base),show s1.regs.get .rdx = _ from ((keep1 .rdx (by decide)).trans ix),← BitVec.ofNat_add]
  refine putStep ha h1 i28 rfl (by decide) rfl rfl rfl .rax (addr (u64At m (a.state+a.start)) ^^^ addr (u64At m (a.base+a.start))) [⟨false,addr (a.base+a.start),8⟩] ?_ _ _ ?_
  · intro t ht
    rw [ht,op28 h1.live]
    refine ⟨h1.same (len := 4) h1.live rfl rfl ?_ rfl rfl,?_,?_,?_⟩
    · intro z hz
      cases z <;> first | rfl | simp at hz
    · change s1.regs.get .rax ^^^ s1.mem.readSize .q (s1.regs.get .rdi + s1.regs.get .rdx) = _
      rw [ptr1,h1.memory,readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory fits28,show s1.regs.get .rax = _ from val1]
    · intro z hz
      cases z <;> first | rfl | contradiction
    · simp [accessOf,dataAccesses,operandAccess,i28,Ea.addr,Ea.offset,Scale.toVal,ptr1]
  intro s2 h2 val2 keep2
  obtain ⟨b,hb⟩ : ∃ b, b = step i32 s2 := ⟨_,rfl⟩
  obtain ⟨B,regs⟩ := back ha h2 hb
  have last := publishFlag he ha B _ (by rw [regs];exact val2) (full he hf)
  exact prepend ha h2 (loaded ha h2) rfl (by decide) hb rfl rfl rfl (items := []) rfl last

end Lantern.X86_64.DbDiffer
