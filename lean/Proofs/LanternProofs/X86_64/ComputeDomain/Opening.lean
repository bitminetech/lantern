import LanternProofs.X86_64.ComputeDomain.Steps

namespace Lantern.X86_64.ComputeDomain

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ComputeDomain
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.X86_64.lantern_sha256_at (shaOffset shaAddress callDisp linkedBytes)
open Lantern.Proofs.X86_64.CryptoCall (fetchWithSha)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}

open Lantern.Reference.ForkDataRoot (Wrote)
theorem Ready.move (h : Ready e a s i) (pc : t.rip = s.rip + addr n) (live : t.ms = none)
    (fp : platform t = platform s) (df : t.flags.df = s.flags.df)
    (mem : t.mem = s.mem) (r : GPR) (chg : r ∉ sysvCalleeSaved)
    (regs : ∀ g, g ≠ r → t.regs.get g = s.regs.get g)
    (slot : t.regs.get .rsp = sp e (i+n)) : Ready e a t (i+n) := by
  refine ⟨?_,live,slot,fp.trans h.fp,df.trans h.df,?_,?_⟩
  · rw [pc,h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  · intro g hg
    exact (regs _ (by intro eq;exact chg (eq ▸ hg))).trans (h.regs g hg)
  · unfold Frame;rw [mem];exact h.frame

theorem Ready.store (h : Ready e a s i) (pc : t.rip = s.rip + addr n) (live : t.ms = none)
    (fp : platform t = platform s) (df : t.flags.df = s.flags.df) (regs : t.regs = s.regs)
    (frame : Frame e a t) (slot : sp e i = sp e (i+n)) : Ready e a t (i+n) := by
  refine ⟨?_,live,?_,fp.trans h.fp,df.trans h.df,?_,frame⟩
  · rw [pc,h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  · rw [regs];exact h.slot.trans slot
  · unfold held;rw [regs];exact h.regs

theorem stored (ha : admitted e m a) (frame : Frame e a s) (v : Val)
    (hi : k+8 ≤ 64) (mem : t.mem = s.mem.writeSize .q (addr (low e+k)) v) :
    Frame e a t ∧ Wrote s.mem.read t.mem.read (low e+k) 8 v.toNat := by
  unfold Frame
  rw [mem]
  have fit := lowFit ha (by omega : k+8 ≤ 72)
  have same := writeSize_q_unchanged s.mem _ v fit
  exact ⟨fun q nw ns => (same q (fun z => ns (localByte ha hi z))).trans (frame q nw ns),
    readLE_write8 s.mem _ _ fit,same⟩

theorem wordEq {b c : Memory} (fit : Fits p 8) (same : ∀ q, Within p 8 q → b q = c q) :
    u64At b p = u64At c p :=
  GetMaxPayloadGasLimit.readLE_congr (fun _ hj => same _ (inside fit hj))

structure Saved (e : Env) (a : Args) (b : Memory) : Prop where
  kind : u64At b (low e+8) = a.kind
  out : u64At b (low e+16) = a.out

def setup (e : Env) := [entry e 0 i0,entry e 4 i4,entry e 8 i8]
def savedAcc (e : Env) := [wr (low e+8) 8,wr (low e+16) 8]

theorem opening (ha : admitted e m a) :
    ∃ t, Ready e a t 13 ∧ Segment e e.cpu t (setup e) (savedAcc e) ∧
      Saved e a t.mem.read ∧ (∀ q, ¬stack e q → t.mem.read q = e.cpu.mem.read q) ∧ ∀ g, g ≠ .rsp → t.regs.get g = e.cpu.regs.get g := by
  have h := Ready.init ha
  let u := step i0 e.cpu
  obtain ⟨pc,l,fp,df,mem,rsp,regs⟩ := exec0 h.live (show u = _ from rfl)
  have p0 := single ha h i0 rfl (by decide) (by decide) (show u = _ from rfl) (xs := []) rfl
  have slot : u.regs.get .rsp = addr (low e+8) := by
    rw [rsp,lowAddr ha,addr,addr,BitVec.ofNat_add];bv_omega
  have h4 := h.move pc l fp df mem .rsp (by simp [sysvCalleeSaved]) regs slot
  let v := step i4 u
  obtain ⟨pc4,l4,fp4,df4,m4,r4⟩ := exec4 h4.live (show v = _ from rfl)
  have p4 := single ha h4 i4 rfl (by decide) (by decide) (show v = _ from rfl)
    (xs := [wr (low e+8) 8]) (by
      simp [accessOf,dataAccesses,operandAccess,i4,Ea.addr,Ea.offset,slot,wr,Size.bytes])
  rw [slot,regs _ (by decide)] at m4
  obtain ⟨fr4,z4⟩ := stored (k := 8) ha h4.frame _ (by decide) m4
  have h8 := h4.store pc4 l4 fp4 df4 r4 fr4 rfl
  let t := step i8 v
  obtain ⟨pc8,l8,fp8,df8,m8,r8⟩ := exec8 h8.live (show t = _ from rfl)
  have loc : v.regs.get .rsp + 8 = addr (low e+16) := by
    rw [r4,slot];exact (BitVec.ofNat_add _ 8).symm
  have p8 := single ha h8 i8 rfl (by decide) (by decide) (show t = _ from rfl)
    (xs := [wr (low e+16) 8]) (by simp [accessOf,dataAccesses,operandAccess,i8,Ea.addr,Ea.offset,wr,Size.bytes];exact loc)
  rw [loc,r4,regs _ (by decide)] at m8
  obtain ⟨fr8,z8⟩ := stored (k := 16) ha h8.frame _ (by decide) m8
  have h13 := h8.store pc8 l8 fp8 df8 r8 fr8 rfl
  refine ⟨_,h13,(p0.join p4).join p8,⟨?_,?_⟩,?_,?_⟩
  · have eq : u64At t.mem.read (low e+8) = u64At v.mem.read (low e+8) :=
      wordEq (lowFit ha (by decide : 8+8 ≤ 72)) (fun q z => z8.frame q (by unfold Within at *;omega))
    refine eq.trans (z4.value.trans ?_)
    rw [show e.cpu.regs.get .rdi = addr a.kind from ha.2.1.argValues 0 (by simp [argsList]),
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt (ha.2.1.argFit _ (by simp [argsList]))]
  · refine z8.value.trans ?_
    rw [show e.cpu.regs.get .r8 = addr a.out from ha.2.1.argValues 4 (by simp [argsList]),
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt (ha.2.1.argFit _ (by simp [argsList]))]
  · intro q ns
    rw [z8.frame q (fun z => ns (inStack ha (localByte ha (by decide : 16+8 ≤ 64) z))),
        z4.frame q (fun z => ns (inStack ha (localByte ha (by decide : 8+8 ≤ 64) z))),mem]
  · rw [r8,r4];exact regs

end Lantern.X86_64.ComputeDomain
