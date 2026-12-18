import LanternProofs.X86_64.ForkDataRoot.Scalar
import LanternProofs.X86_64.ForkDataRoot.Steps

namespace Lantern.X86_64.ForkDataRoot

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ForkDataRoot
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.X86_64.lantern_sha256_at (shaOffset shaAddress callDisp linkedBytes)
open Lantern.Proofs.X86_64.CryptoCall (fetchWithSha)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}

theorem Ready.move (h : Ready e a s i) (pc : t.rip = s.rip + addr n) (live : t.ms = none)
    (fp : platform t = platform s) (df : t.flags.df = s.flags.df)
    (mem : t.mem = s.mem) (r : GPR) (chg : r = .rax ∨ r = .rdi ∨ r = .rsi ∨ r = .rdx)
    (regs : ∀ g, g ≠ r → t.regs.get g = s.regs.get g) : Ready e a t (i+n) := by
  refine ⟨?_,live,?_,fp.trans h.fp,df.trans h.df,?_,?_⟩
  · rw [pc,h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  · exact (regs _ (by rcases chg with rfl | rfl | rfl | rfl <;> decide)).trans h.sp
  · intro g h0 h1 h2 h3
    exact (regs _ (by rcases chg with rfl | rfl | rfl | rfl <;> assumption)).trans (h.regs _ h0 h1 h2 h3)
  · rw [mem];exact h.frame

theorem Ready.store (h : Ready e a s i) (pc : t.rip = s.rip + addr n) (live : t.ms = none)
    (fp : platform t = platform s) (df : t.flags.df = s.flags.df) (regs : t.regs = s.regs)
    (frame : ∀ q, ¬Writable a q → t.mem.read q = e.cpu.mem.read q) : Ready e a t (i+n) := by
  refine ⟨?_,live,?_,fp.trans h.fp,df.trans h.df,?_,frame⟩
  · rw [pc,h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  · rw [regs];exact h.sp
  · rw [regs];exact h.regs

structure Inputs (a : Args) (s : Cpu) : Prop where
  version : s.regs.get .rdi = addr a.version
  genesis : s.regs.get .rsi = addr a.genesis
  work : s.regs.get .rdx = addr a.work

theorem Inputs.next (h : Inputs a s)
    (same : ∀ g, g ≠ .rax → t.regs.get g = s.regs.get g) : Inputs a t :=
  ⟨(same _ (by decide)).trans h.version,(same _ (by decide)).trans h.genesis,
    (same _ (by decide)).trans h.work⟩

theorem Inputs.write (h : Inputs a s) (same : t.regs = s.regs) : Inputs a t :=
  h.next (fun _ _ => by rw [same])

def testLog (e : Env) : Log := [entry e 0 i0,entry e 7 i7]
def testAcc (a : Args) := [rd a.work 8]

theorem test (he : Entry m a) (ha : admitted e m a) :
    ∃ t, Ready e a t (if required ≤ a.capacity then 9 else 85) ∧
      Segment e e.cpu t (testLog e) (testAcc a) ∧ Inputs a t ∧ t.mem = e.cpu.mem := by
  have h := Ready.init ha
  have args : Inputs a e.cpu :=
    ⟨ha.2.1.argValues 0 (by simp [argsList]),ha.2.1.argValues 1 (by simp [argsList]),
      ha.2.1.argValues 2 (by simp [argsList])⟩
  generalize hs : step i0 e.cpu = u
  obtain ⟨pc,live,fp,df,mem,regs,flags⟩ := exec0 h.live hs.symm
  have pre := single ha h i0 rfl (by decide) ⟨rfl,rfl⟩ hs.symm (xs := testAcc a)
    (by simp [accessOf,dataAccesses,operandAccess,i0,Ea.addr,Ea.offset,args.work,testAcc,rd,Size.bytes])
  have g : Ready e a u 7 := h.move pc live fp df mem .rax (by decide) (fun _ _ => by rw [regs])
  have fit : Fits a.work 8 := by
    have w := he.workFit;have b := he.header;unfold Fits at *;omega
  have val := readSize_q_eq_ofNat_u64At e.cpu.mem m a.work ha.2.1.memory fit
  rw [he.count] at val
  have flag : Cc.eval .b u.flags = decide (a.capacity < required) := by
    rw [flags,args.work,val]
    simp only [Cc.eval,Flags.sub,Flags.subCF,uval_q,BitVec.lt_def,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (he.count ▸ u64At_lt m a.work)]
    rfl
  have jump : u.rip + addr 2 + 76 = origin e + addr 85 := by rw [g.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : u.rip + addr 2 = origin e + addr 9 := by rw [g.pc,BitVec.add_assoc];rfl
  have can : canonical (u.rip + addr 2 + 76) = true := by
    rw [jump]
    exact ((initial ha).1.2 ⟨85,by decide⟩).1
  generalize ht : step i7 u = v
  have path := single ha g i7 rfl (by decide) ⟨rfl,rfl⟩ ht.symm (xs := []) rfl
  have eq : v = {u with rip := origin e + addr (if required ≤ a.capacity then 9 else 85)} := by
    rw [← ht,i7,step_jcc .b _ g.live (fun _ => can),flag]
    change u.setRip (if decide (a.capacity < required) then u.rip + addr 2 + 76 else u.rip + addr 2) = _
    rw [jump,fall]
    by_cases ok : required ≤ a.capacity
    · simp [ok,Nat.not_lt.mpr ok];rfl
    · simp [ok,Nat.lt_of_not_ge ok];rfl
  refine ⟨v,?_,pre.join path,?_,?_⟩
  · rw [eq]
    exact ⟨rfl,g.live,g.sp,g.fp,g.df,g.regs,g.frame⟩
  · exact args.write (show v.regs = e.cpu.regs by rw [eq];exact regs)
  · rw [eq];exact mem

end Lantern.X86_64.ForkDataRoot
