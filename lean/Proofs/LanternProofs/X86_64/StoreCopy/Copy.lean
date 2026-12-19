import LanternProofs.StoreResizeSchedule
import LanternProofs.X86_64.StoreCopy.Pointers

namespace Lantern.Proofs.X86_64.StoreCopy

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.StoreCopy
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.StoreCopy
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.StoreSize (nodeStride)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}

variable {path : Tape}
private theorem step_i115_iter (s : Cpu) (live : s.ms = none)
    (nz : s.regs.get .rcx ≠ 0) (df : s.flags.df = false) :
    X86.step i115 s =
      { s with
        regs := ((s.regs.set .rsi (s.regs.get .rsi + 1#64)).set .rdi (s.regs.get .rdi + 1#64)).set .rcx
          (s.regs.get .rcx - 1#64)
        mem := s.mem.writeSize .b (s.regs.get .rdi) (s.mem.readSize .b (s.regs.get .rsi)) } := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, live]
  have nz' : (s.regs.get .rcx == 0#64) = false := beq_false_of_ne nz
  simp (config := {decide := true}) [X86.step, hstop, nz',
    stringIter, RepPrefix.terminates, df, Cpu.readMem, Cpu.writeMem, Cpu.setReg, Cpu.setRip,
    Value.writeView, Size.bytes]

private theorem step_i115_done (s : Cpu) (live : s.ms = none) (z : s.regs.get .rcx = 0) :
    X86.step i115 s = { s with rip := s.rip + 2#64 } := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, live]
  have z' : (s.regs.get .rcx == 0#64) = true := beq_iff_eq.mpr z
  simp (config := {decide := true}) [X86.step, hstop, z', Cpu.setRip]

private theorem write_b_read_same (mem : Mem) (a : Val) (v : BitVec 8) :
    (mem.writeSize .b a (v.zeroExtend 64)).read a = v := by
  simp only [Mem.writeSize, Mem.writeN, Size.bytes, Mem.read_write_same]
  apply BitVec.eq_of_toNat_eq
  simp

private theorem write_b_read_ne (mem : Mem) (a p v : Val) (hne : p ≠ a) :
    (mem.writeSize .b a v).read p = mem.read p := by
  simp only [Mem.writeSize, Mem.writeN, Size.bytes]
  exact Mem.read_write_ne mem a p (v.setWidth 8) hne


variable {site : Site}

theorem decoded (a : Args) (site : Site) : instrAt a.preset (baseOf site) = some i115 := by
  cases site <;> rfl

theorem byteStep (ha : admitted e m a) (he : Entry m a) (v : Valid a (region a site))
    (hi : idx < (region a site).len)
    (h : Ready e a s (baseOf site)) (pt : Pointers s (region a site) idx) :
    ∃ t, Ready e a t (baseOf site) ∧ Segment e s t (bulkLog e a site idx) (bulkData e a site idx) ∧
      Moved s.mem.read t.mem.read ((region a site).src+idx) ((region a site).dst+idx) 1 ∧
      Keeps s t ∧ Pointers t (region a site) (idx+1) := by
  let q := region a site
  have pos : s.regs.get .rcx ≠ 0#64 := by
    have := (v.fits he).2.2
    rw [pt.len,Ne,addrZero (by omega)];omega
  let t := step i115 s
  have cpu := step_i115_iter s h.live pos h.df
  have seg : Segment e s t (bulkLog e a site idx) (bulkData e a site idx) := by
    apply single ha h i115 (decoded ..) (by cases site <;> decide) (by decide) rfl
    simp [accessOf,dataAccesses,pt.src,pt.dst,Size.bytes,iff_false_intro pos,bulkData,rd,wr]
  have data : t.mem = s.mem.writeSize .b (addr (q.dst+idx))
      ((s.mem.read (addr (q.src+idx))).zeroExtend 64) := by
    dsimp only [t]
    rw [cpu,pt.src,pt.dst]
    simp [Mem.readSize,Mem.readN,Size.bytes,q,BitVec.zeroExtend]
  have mv : Moved s.mem.read t.mem.read (q.src+idx) (q.dst+idx) 1 := by
    rw [data]
    refine ⟨?_,?_⟩
    · intro l hl
      obtain rfl : l = 0 := by omega
      exact write_b_read_same _ _ _
    · intro p hp
      apply write_b_read_ne
      intro ep
      apply hp
      rw [ep]
      exact AddBuilderToRegistry.atByte (v.destRange he hi).1 (i:=0) (by decide)
  have keep (g : GPR) (x : .rcx ≠ g) (y : .rdi ≠ g) (z : .rsi ≠ g) :
      t.regs.get g = s.regs.get g := by
    dsimp only [t]
    rw [cpu]
    simp only [regs_set_ne _ .rcx g x,regs_set_ne _ .rdi g y,regs_set_ne _ .rsi g z]
  refine ⟨t,⟨?_,?_,?_,?_,?_,?_⟩,seg,mv,⟨keep _ (by decide) (by decide) (by decide),
    keep _ (by decide) (by decide) (by decide),keep _ (by decide) (by decide) (by decide),
    keep _ (by decide) (by decide) (by decide)⟩,⟨?_,?_,?_⟩⟩
  · dsimp only [t];rw [cpu];exact h.pc
  · dsimp only [t];rw [cpu];exact h.live
  · exact (keep _ (by decide) (by decide) (by decide)).trans h.slot
  · intro g hg
    exact (keep g (by rintro rfl;contradiction) (by rintro rfl;contradiction)
      (by rintro rfl;contradiction)).trans (h.kept _ hg)
  · dsimp only [t];rw [cpu];exact h.df
  · exact fun p hp => (mv.frame p (fun z => hp ((v.destRange he hi).2 p z))).trans (h.frame p hp)
  · dsimp only [t]; rw [cpu]
    simp only [regs_set_ne _ .rcx .rsi (by decide),regs_set_ne _ .rdi .rsi (by decide),
      regs_set_same,pt.src]
    exact plusAddr _ 1 _ (by omega)
  · dsimp only [t];rw [cpu]
    simp only [regs_set_ne _ .rcx .rdi (by decide),regs_set_same,pt.dst]
    exact plusAddr _ 1 _ (by omega)
  · dsimp only [t];rw [cpu]
    simp only [regs_set_same,pt.len]
    exact decLeft hi

theorem bytes (ha : admitted e m a) (he : Entry m a) (v : Valid a (region a site))
    (fuel : idx+n = (region a site).len)
    (h : Ready e a s (baseOf site)) (pt : Pointers s (region a site) idx) :
    ∃ t, Ready e a t (endOf site) ∧
      Segment e s t (eventsLog e a (chunks 1 site n idx ++ [.tail site]))
        (eventsData e a (chunks 1 site n idx ++ [.tail site])) ∧
      Moved s.mem.read t.mem.read ((region a site).src+idx) ((region a site).dst+idx) n ∧
      Keeps s t ∧ Pointers t (region a site) (region a site).len := by
  induction n generalizing idx s with
  | zero =>
    rw [Nat.add_zero] at fuel
    subst idx
    have zero : s.regs.get .rcx = 0#64 := by rw [pt.len,Nat.sub_self]
    let t := step i115 s
    have cpu : t = _ := step_i115_done s h.live zero
    have pc : t.rip = origin e + addr (endOf site) := by
      rw [cpu];change s.rip + 2#64 = _
      rw [h.pc,BitVec.add_assoc]
      cases site <;> rfl
    have seg := single ha h i115 (decoded ..) (by cases site <;> decide) (by decide)
      (t:=t) rfl (xs:=[]) (by simp [accessOf,dataAccesses,zero])
    refine ⟨t,?_,seg,?_,?_,?_⟩ <;> rw [cpu]
    · exact ⟨cpu ▸ pc,h.live,h.slot,h.kept,h.df,h.frame⟩
    · exact Moved.empty ..
    · exact ⟨rfl,rfl,rfl,rfl⟩
    · exact ⟨pt.src,pt.dst,pt.len⟩
  | succ n ih =>
    obtain ⟨u,h1,p1,m1,k1,g1⟩ := byteStep ha he v (by omega) h pt
    obtain ⟨t,h2,p2,m2,k2,g2⟩ := ih (idx:=idx+1) (by omega) h1 g1
    have ⟨sf,df,_⟩ := v.fits he
    have sep := v.sep he
    rw [← Nat.add_assoc,← Nat.add_assoc] at m2
    have mv := m1.append m2 (by unfold Fits at *;omega) (by unfold Fits at *;omega)
      (by unfold Apart at *;omega)
    rw [Nat.add_comm 1] at mv
    exact ⟨t,h2,p1.join p2,mv,k1.trans k2,g2⟩

theorem runCopy (ha : admitted e m a) (he : Entry m a) (en : sufficient a) (site : Site)
    (h : Ready e a s (baseOf site))
    (ptrs : Pointers s (region a site) 0) :
    ∃ t, Ready e a t (endOf site) ∧
      Segment e s t (eventsLog e a (copyPath 1 a site)) (eventsData e a (copyPath 1 a site)) ∧
      Moved s.mem.read t.mem.read (region a site).src (region a site).dst (region a site).len ∧
      Keeps s t ∧
      Pointers t (region a site) (region a site).len := by

  simp only [copyPath,Nat.div_one,Nat.mod_one,Nat.zero_div,finishWords]
  exact bytes ha he (validRegion he en site) (Nat.zero_add _) h ptrs

end Lantern.Proofs.X86_64.StoreCopy
