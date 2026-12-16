import LanternProofs.X86_64.DbDiffer.Fast

namespace Lantern.X86_64.DbDiffer

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.DbDiffer Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.X86_64.lantern_node_size (shift shlStep shrStep)

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s : Cpu}

def mergeLog (e : Env) (a : Args) (i : Nat) (log : Log) :=
  (e.base+50,i50) :: (e.base+53,i53) :: (e.base+57,i57) :: (e.base+60,i60) ::
  (if i+1 < a.size then (e.base+62,i62) :: (e.base+65,i65) :: log else log)

theorem merge (he : Entry m a) (ha : admitted e m a) (i : Nat) (hi : i < a.stop) (v : BitVec 64)
    (h : At e s 50 e.cpu.mem)
    (state : s.regs.get .rsi = addr a.state)
    (base : s.regs.get .rdi = addr a.base)
    (common : s.regs.get .r8 = addr a.common)
    (size : s.regs.get .r9 = addr a.size)
    (ix : s.regs.get .rdx = addr (i))
    (lim : s.regs.get .r10 = addr (a.start+8))
    (acc : s.regs.get .rax = v) (byte : s.regs.get .r11 = delta m a i)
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
    Runs e a s (ref m a) (mergeLog e a i log) data := by
  have bounds := he.bounds
  have stop : a.stop = min a.size (a.start+8) := rfl
  refine putStep ha h i50 rfl (by decide) rfl rfl rfl .rax (v ||| delta m a i) [] ?_ _ _ ?_
  · intro t ht
    rw [ht,op50 h.live]
    refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_,?_⟩
    · intro z hz
      cases z <;> first | rfl | simp at hz
    · change s.regs.get .rax ||| s.regs.get .r11 = _
      rw [acc,byte]
    · intro z hz
      cases z <;> first | rfl | contradiction
    · rfl
  intro s1 h1 val1 keep1
  refine putStep ha h1 i53 rfl (by decide) rfl rfl rfl .rdx (addr (i+1)) [] ?_ _ _ ?_
  · intro t ht
    rw [ht,op53 h1.live]
    refine ⟨h1.same (len := 4) h1.live rfl rfl ?_ rfl rfl,?_,?_,?_⟩
    · intro z hz
      cases z <;> first | rfl | simp at hz
    · change s1.regs.get .rdx + 1 = _
      rw [show s1.regs.get .rdx = _ from ((keep1 .rdx (by decide)).trans ix)]
      exact (BitVec.ofNat_add ..).symm
    · intro z hz
      cases z <;> first | rfl | contradiction
    · rfl
  intro s2 h2 val2 keep2
  by_cases more : i+1 < a.size
  · rw [ite_eq_left more]
    refine cmpBranch ha h2 i57 rfl (by decide) rfl rfl rfl rfl (i+1) (a.size) ?_
      .ae (5) 67 (62) (by decide) rfl rfl (by decide) ?_ _ _ ?_
    · rw [op57 h2.live,show s2.regs.get .rdx = _ from val2,show s2.regs.get .r9 = _ from ((keep2 .r9 (by decide)).trans ((keep1 .r9 (by decide)).trans size))] <;> rfl
    · rw [aboveEq _ _ (by omega) (by omega)]
      simp only [decide_eq_true_eq] <;>
        split <;> first | rfl | omega
    intro s3 h3 same3
    have dest : (if i+1 < a.stop then 36 else 67) = (if i+1 < a.start+8 then 36 else 67) := by split <;> split <;> omega
    rw [dest] at next
    refine cmpBranch ha h3 i62 rfl (by decide) rfl rfl rfl rfl (i+1) (a.start+8) ?_
      .b (-31) 36 (if i+1 < a.start+8 then 36 else 67) (by decide) rfl rfl (by decide) ?_ _ _ ?_
    · rw [op62 h3.live,show s3.regs.get .rdx = _ from ((congrArg (fun z => z.get .rdx) same3).trans val2),show s3.regs.get .r10 = _ from ((congrArg (fun z => z.get .r10) same3).trans ((keep2 .r10 (by decide)).trans ((keep1 .r10 (by decide)).trans lim)))] <;> rfl
    · rw [below _ _ (by omega) (by omega)]
      simp only [decide_eq_true_eq] <;>
        split <;> first | rfl | omega
    intro s4 h4 same4
    exact next  _ h4
      ((congrArg (fun z => z.get .rsi) same4).trans ((congrArg (fun z => z.get .rsi) same3).trans ((keep2 .rsi (by decide)).trans ((keep1 .rsi (by decide)).trans state))))
      ((congrArg (fun z => z.get .rdi) same4).trans ((congrArg (fun z => z.get .rdi) same3).trans ((keep2 .rdi (by decide)).trans ((keep1 .rdi (by decide)).trans base))))
      ((congrArg (fun z => z.get .r8) same4).trans ((congrArg (fun z => z.get .r8) same3).trans ((keep2 .r8 (by decide)).trans ((keep1 .r8 (by decide)).trans common))))
      ((congrArg (fun z => z.get .r9) same4).trans ((congrArg (fun z => z.get .r9) same3).trans ((keep2 .r9 (by decide)).trans ((keep1 .r9 (by decide)).trans size))))
      ((congrArg (fun z => z.get .rdx) same4).trans ((congrArg (fun z => z.get .rdx) same3).trans val2))
      ((congrArg (fun z => z.get .r10) same4).trans ((congrArg (fun z => z.get .r10) same3).trans ((keep2 .r10 (by decide)).trans ((keep1 .r10 (by decide)).trans lim))))
      ((congrArg (fun z => z.get .rax) same4).trans ((congrArg (fun z => z.get .rax) same3).trans ((keep2 .rax (by decide)).trans val1)))
  · rw [ite_eq_right more]
    refine cmpBranch ha h2 i57 rfl (by decide) rfl rfl rfl rfl (i+1) (a.size) ?_
      .ae (5) 67 (67) (by decide) rfl rfl (by decide) ?_ _ _ ?_
    · rw [op57 h2.live,show s2.regs.get .rdx = _ from val2,show s2.regs.get .r9 = _ from ((keep2 .r9 (by decide)).trans ((keep1 .r9 (by decide)).trans size))] <;> rfl
    · rw [aboveEq _ _ (by omega) (by omega)]
      simp only [decide_eq_true_eq] <;>
        split <;> first | rfl | omega
    intro s3 h3 same3
    rw [ite_eq_right (by omega : ¬i+1 < a.stop)] at next
    exact next  _ h3
      ((congrArg (fun z => z.get .rsi) same3).trans ((keep2 .rsi (by decide)).trans ((keep1 .rsi (by decide)).trans state)))
      ((congrArg (fun z => z.get .rdi) same3).trans ((keep2 .rdi (by decide)).trans ((keep1 .rdi (by decide)).trans base)))
      ((congrArg (fun z => z.get .r8) same3).trans ((keep2 .r8 (by decide)).trans ((keep1 .r8 (by decide)).trans common)))
      ((congrArg (fun z => z.get .r9) same3).trans ((keep2 .r9 (by decide)).trans ((keep1 .r9 (by decide)).trans size)))
      ((congrArg (fun z => z.get .rdx) same3).trans val2)
      ((congrArg (fun z => z.get .r10) same3).trans ((keep2 .r10 (by decide)).trans ((keep1 .r10 (by decide)).trans lim)))
      ((congrArg (fun z => z.get .rax) same3).trans ((keep2 .rax (by decide)).trans val1))

end Lantern.X86_64.DbDiffer
