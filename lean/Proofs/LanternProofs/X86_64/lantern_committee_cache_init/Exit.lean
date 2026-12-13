import LanternProofs.X86_64.lantern_committee_cache_init.Success
import LanternProofs.X86_64.lantern_committee_cache_size.Replay

namespace Lantern.Proofs.X86_64.lantern_committee_cache_init

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.CommitteeCacheInit
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers
open lantern_committee_cache_size (put next stepAdd stepZero stepReturn returnSlotIsStack)

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def exitPath (e : Env) (a : Args) (ok : Bool) :=
  offsets a.preset e.base (if ok then [98, 100, 104] else [100, 104])

private theorem readN_congr (m m' : Mem) (base : Val) (n : Nat)
    (h : ∀ j < n, m.read (base + addr j) = m'.read (base + addr j)) :
    m.readN base n = m'.readN base n := by
  induction n generalizing base with
  | zero => rfl
  | succ n ih =>
    simp only [Mem.readN]
    have hh : m.read base = m'.read base := by simpa using h 0 (by omega)
    rw [hh, ih (base + 1)]
    intro j hj
    rw [BitVec.add_assoc, ← show addr 1 = (1 : Val) by rfl, ← BitVec.ofNat_add]
    exact h (1 + j) (by omega)

private theorem sameReturnAddress (e : Env) (m : Memory) (a : Args) (mem : Mem)
    (ha : admitted e m a)
    (hm : ∀ p, ¬writable m a p → mem.read p = e.cpu.mem.read p) :
    mem.readSize .q (e.cpu.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
  apply readN_congr
  intro j hj
  exact hm _ (ha.2.stackApart _ (returnSlotIsStack e ha.1.2.2.2.1 (by simpa using hj))).2.2

def savedCpu (e : Env) : Cpu := put e.cpu .rsp (savedSp e)

structure ExitReplay (e : Env) (a : Args) (s : Cpu) (ok : Bool) where
  out : Cpu
  ran : Run e.fetch s (exitPath e a ok) out
  abi : Returned e out ∧ out.mxcsr = e.cpu.mxcsr ∧ out.fsBase = e.cpu.fsBase ∧ out.gsBase = e.cpu.gsBase
  status : out.regs.get .rax = if ok then 0 else s.regs.get .rax
  mem : out.mem = s.mem
  accesses : accessList (observations s (exitPath e a ok)) = [⟨false, e.cpu.regs.get .rsp, 8⟩]
  stack : ∀ obs ∈ observations s (exitPath e a ok),
    obs.1.regs.get .rsp = e.cpu.regs.get .rsp ∨ obs.1.regs.get .rsp = savedSp e

private theorem returnFailure (e : Env) (m : Memory) (a : Args) (s : Cpu)
    (ha : admitted e m a) (hframe : FramePreserved (savedCpu e) s)
    (hpc : s.rip = e.base + addr 100) (hl : bytesLoaded (presetBytes a.preset) e.base s.mem)
    (hm : ∀ p, ¬writable m a p → s.mem.read p = e.cpu.mem.read p) :
    Nonempty (ExitReplay e a s false) := by
  have hlive : Live s := hframe.live.trans ha.2.live
  have hsp : s.regs.get .rsp + 24 = e.cpu.regs.get .rsp := by
    rw [hframe.sp]
    change e.cpu.regs.get .rsp - 24 + 24 = _
    exact BitVec.sub_add_cancel _ _
  let s1 := next { put s .rsp (e.cpu.regs.get .rsp) with
    flags := Flags.add .q (s.regs.get .rsp) 24 s.flags } 4
  let final := { put s1 .rsp (e.cpu.regs.get .rsp + 8) with
    rip := e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) }
  have h01 : step addSp s = s1 := by
    rw [stepAdd s .rsp 24 4 hlive, hsp]
    rfl
  have hp1 : s1.rip = e.base + addr 104 := by
    change s.rip + 4 = _
    rw [hpc, BitVec.add_assoc]
    rfl
  have hrd : s1.mem.readSize .q (s1.regs.get .rsp) =
      e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := sameReturnAddress e m a s.mem ha hm
  have h12 : step returnInst s1 = final := by
    rw [stepReturn s1 hlive (by rw [hrd]; exact ha.2.returnCanonical), hrd]
    rfl
  refine ⟨⟨final, ?_, ?_, rfl, rfl, ?_, ?_⟩⟩
  · change Run e.fetch s [(e.base + addr 100, addSp), (e.base + addr 104, returnInst)] final
    exact runAt ha.1 hlive hl hpc rfl (by decide) h01
      (runAt ha.1 hlive hl hp1 rfl (by decide) h12 (.nil _))
  · refine ⟨⟨rfl, rfl, ?_, hframe.direction.trans ha.2.direction⟩, hframe.mxcsr, hframe.fs, hframe.gs⟩
    intro g hg
    have h := hframe.regs g hg
    simp [sysvCalleeSaved] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> exact h
  · change accessList (observe s [addSp, returnInst]) = _
    simp [observe, h01, accessList, accessOf, dataAccesses, operandAccess, s1, next, put]
  · intro obs ho
    change obs ∈ observe s [addSp, returnInst] at ho
    simp only [observe, h01, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · exact Or.inr hframe.sp
    · exact Or.inl rfl

theorem returnReplay (e : Env) (m : Memory) (a : Args) (s : Cpu) (ok : Bool)
    (ha : admitted e m a) (hframe : FramePreserved (savedCpu e) s)
    (hpc : s.rip = e.base + addr (if ok then 98 else 100))
    (hl : bytesLoaded (presetBytes a.preset) e.base s.mem)
    (hm : ∀ p, ¬writable m a p → s.mem.read p = e.cpu.mem.read p) :
    Nonempty (ExitReplay e a s ok) := by
  cases ok
  · exact returnFailure e m a s ha hframe hpc hl hm
  · let u := next { put s .rax 0 with
      flags := Flags.logic .d 0 (s.oracle.bits s.oracle.cursor) s.flags
      oracle := { s.oracle with cursor := s.oracle.cursor + 1 } } 2
    have hlive : Live s := hframe.live.trans ha.2.live
    have hstep : step success s = u := stepZero s hlive
    have hpc1 : u.rip = e.base + addr 100 := by
      change s.rip + 2 = _
      rw [hpc, BitVec.add_assoc]
      rfl
    have hfu : FramePreserved s u := by
      refine ⟨rfl, rfl, ?_, rfl, rfl, rfl, rfl⟩
      intro g hg
      simp [sysvCalleeSaved] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    obtain ⟨tail⟩ := returnFailure e m a u ha (hframe.trans hfu) hpc1 hl hm
    refine ⟨⟨tail.out, ?_, tail.abi, tail.status, tail.mem, ?_, ?_⟩⟩
    · change Run e.fetch s ((e.base + addr 98, success) :: exitPath e a false) tail.out
      exact runAt ha.1 hlive hl hpc rfl (by decide) hstep tail.ran
    · change accessList ((s, success) :: observe (step success s) ((exitPath e a false).map Prod.snd)) = _
      rw [hstep]
      exact tail.accesses
    · intro obs ho
      change obs ∈ (s, success) :: observe (step success s) ((exitPath e a false).map Prod.snd) at ho
      rw [hstep] at ho
      rcases List.mem_cons.mp ho with rfl | h
      · exact Or.inr hframe.sp
      · exact tail.stack obs h

end Lantern.Proofs.X86_64.lantern_committee_cache_init
