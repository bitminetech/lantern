import LanternProofs.X86_64.MerkleBranch.Steps

namespace Lantern.X86_64.MerkleBranch

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.MerkleBranch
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
    (mem : t.mem = s.mem) (r : GPR)
    (_regs : ∀ g, g ≠ r → t.regs.get g = s.regs.get g)
    (slot : t.regs.get .rsp = sp e (i+n)) : Ready e a t (i+n) := by
  refine ⟨?_,live,slot,fp.trans h.fp,df.trans h.df,?_⟩
  · rw [pc,h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  · unfold Frame;rw [mem];exact h.frame

theorem Ready.store (h : Ready e a s i) (pc : t.rip = s.rip + addr n) (live : t.ms = none)
    (fp : platform t = platform s) (df : t.flags.df = s.flags.df) (regs : t.regs = s.regs)
    (frame : Frame e a t) (slot : sp e i = sp e (i+n)) : Ready e a t (i+n) := by
  refine ⟨?_,live,?_,fp.trans h.fp,df.trans h.df,frame⟩
  · rw [pc,h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  · rw [regs];exact h.slot.trans slot
theorem stored (ha : admitted e m a) (frame : Frame e a s) (v : Val)
    (hi : k+8 ≤ 224) (mem : t.mem = s.mem.writeSize .q (addr (low e+k)) v) :
    Frame e a t ∧ Wrote s.mem.read t.mem.read (low e+k) 8 v.toNat := by
  unfold Frame
  rw [mem]
  have fit := lowFit ha (by omega : k+8 ≤ 232)
  have same := writeSize_q_unchanged s.mem _ v fit
  exact ⟨fun q nw ns => (same q (fun z => ns (localByte ha hi z))).trans (frame q nw ns),
    readLE_write8 s.mem _ _ fit,same⟩

theorem wordEq {b c : Memory} (fit : Fits p 8) (same : ∀ q, Within p 8 q → b q = c q) :
    u64At b p = u64At c p :=
  GetMaxPayloadGasLimit.readLE_congr (fun _ hj => same _ (Reference.MerkleBranch.inside fit hj))

def Original (e : Env) (m b : Memory) :=
  ∀ q, ¬localArea e q → b q = m q

theorem Original.input (ha : admitted e m a) {b : Memory} (h : Original e m b)
    (fit : Fits p 8) (rd : ∀ q, Within p 8 q → Readable a q) : u64At b p = u64At m p :=
  wordEq fit fun q hq => h q fun sk => (ha.2.1.stackApart q (inStack ha sk)).2.1 (rd q hq)

theorem Original.root (ha : admitted e m a) {b : Memory} (h : Original e m b)
    (fit : Fits p 32) (rd : ∀ q, Within p 32 q → Readable a q) : rootAt b p = rootAt m p :=
  rootExt fun _ hi => congrArg UInt8.ofBitVec (h _ fun sk =>
    (ha.2.1.stackApart _ (inStack ha sk)).2.1 (rd _ (Reference.MerkleBranch.inside fit hi)))

def savedReg (j : Nat) : GPR := match j with
  | 0 => .rbx
  | 1 => .rbp
  | 2 => .r12
  | 3 => .r13
  | 4 => .r14
  | _ => .r15

def Saved (e : Env) (m : Memory) (n : Nat := 6) :=
  ∀ j < n, u64At m (low e + (216-8*j)) = (e.cpu.regs.get (savedReg j)).toNat

theorem Saved.keep (ha : admitted e m a) {b f : Memory} (h : Saved e b)
    (same : ∀ q, Within (low e+176) 48 q → f q = b q) : Saved e f := by
  intro j hj
  exact (wordEq (lowFit ha (by omega)) (fun q hq => same q (by unfold Within at *;omega))).trans (h j hj)

theorem Saved.more (ha : admitted e m a) {b f : Memory} (h : Saved e b n) (hn : n < 6)
    (w : Wrote b f (low e+(216-8*n)) 8 (e.cpu.regs.get (savedReg n)).toNat) : Saved e f (n+1) := by
  intro j hj
  by_cases eq : j = n
  · subst j;exact w.value
  · have before : j < n := by omega
    exact (wordEq (lowFit ha (by omega)) (fun q hq => w.frame q (by unfold Within at *;omega))).trans
      (h j before)

theorem Ready.push (h : Ready e a s i) (pc : t.rip = s.rip + addr n) (live : t.ms = none)
    (fp : platform t = platform s) (df : t.flags.df = s.flags.df)
    (slot : t.regs.get .rsp = sp e (i+n)) (frame : Frame e a t) : Ready e a t (i+n) :=
  ⟨by rw [pc,h.pc,BitVec.add_assoc,← BitVec.ofNat_add],live,slot,fp.trans h.fp,df.trans h.df,frame⟩

end Lantern.X86_64.MerkleBranch
