import LanternProofs.X86_64.BuilderPaymentQuorum.Steps
import LanternProofs.X86_64.CheckpointBlock.Scale


namespace Lantern.Proofs.X86_64.CheckpointBlock

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.CheckpointBlock
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem


open Lantern.Reference.Ancestor (Args argsList Shape Readable Writable)
open Lantern.Reference.GetAncestor (Slots loc word byte address location)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

open Lantern.Reference.Ancestor (index target)
open BuilderPaymentQuorum (Clean Saved run_mono run_append bytesLoaded_of_agree offset_lt)
open Lantern.X86_64.Ancestor (floatingState)
variable {g : Bool} {e : Contract.Env} {m : Memory} {a : Args} {c : Val}
  {s t f : Cpu} {xs : List (Nat × Val)}

def bp (g : Bool) (e : Contract.Env) := low g e + addr 8

theorem atTop (e : Contract.Env) (g : Bool) :
    (e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp).toNat ≤ depth g := by
  generalize e.cpu.regs.get .rsp = x
  rw [show x + 8 - x = 8#64 by bv_omega]
  cases g <;> decide

theorem atFrame (e : Contract.Env) (g : Bool) :
    (e.cpu.regs.get .rsp + 8 - bp g e).toNat ≤ depth g := by
  unfold bp low addr
  generalize e.cpu.regs.get .rsp = x
  cases g <;> simp [depth] <;> bv_omega

theorem oldStack (e : Contract.Env) (g : Bool) :
    bp g e + addr (depth g-16) = e.cpu.regs.get .rsp := by
  unfold bp low addr
  cases g <;> simp [depth] <;> bv_omega

theorem lowAdd (g : Bool) (e : Contract.Env) (d : Nat) :
    bp g e + addr d = low g e + addr (8+d) := by
  rw [bp,BitVec.add_assoc,← BitVec.ofNat_add]

theorem inputLoad (h : Layout g e a c) (v : Valid e m a) {mem : Mem} (f : Frame g e m mem xs)
    {base : Nat} (hf : Fits base 8) (r : ∀ q, Within base 8 q → Readable a q) :
    mem.readSize .q (addr base) = addr (u64At m base) :=
  BuilderPaymentQuorum.readSize_q_of_agree mem m base hf
    fun _ hj => f.inputs h v _ (r _ (byte hf (Nat.le_refl _) (Nat.le_refl _) hj))

def preLog (g : Bool) (e : Contract.Env) (c : Val) : Log :=
  if g then [(e.base + addr 0,t0),
    (e.base + addr 4,t4),
    (e.base + addr 7,t7),
    (e.base + addr 10,t10),
    (e.base + addr 14,t14),
    (e.base + addr 16,t16),
    (e.base + addr 20,t20),
    (e.base + addr 24,t24),
    (e.base + addr 27,t27 (disp true e c))] else
    [(e.base + addr 0,f0),
    (e.base + addr 4,f4),
    (e.base + addr 7,f7),
    (e.base + addr 10,f10),
    (e.base + addr 14,f14),
    (e.base + addr 16,f16),
    (e.base + addr 20,f20),
    (e.base + addr 24,f24),
    (e.base + addr 27,f27 (disp false e c))]
def preData (g : Bool) (e : Contract.Env) (a : Args) : List DataAccess :=
  [⟨false,addr a.slot,8⟩,⟨true,low g e + addr 8,8⟩,⟨true,low g e + addr 0,8⟩]

structure Pre (g : Bool) (e : Contract.Env) (m : Memory) (a : Args) (c : Val) (s : Cpu) : Prop where
  live : s.ms = none
  pc : s.rip = c
  sp : s.regs.get .rsp = low g e
  df : s.flags.df = false
  fp : floatingState s = floatingState e.cpu
  save : Saved e s
  store : s.regs.get .rdi = addr a.store
  node : s.regs.get .rsi = addr (inner a (tmp g e)).node
  slot : s.regs.get .rdx = addr (inner a (tmp g e)).slot
  out : s.regs.get .rcx = addr (inner a (tmp g e)).out
  cells : Frame g e m s.mem (packed g e m a)
  chunk : Chunk g e e.cpu s (preLog g e c) (preData g e a) ["lantern_ancestor"]

theorem saveOther {r : GPR} (ex : r ∉ sysvCalleeSaved) (save : Saved e s)
    (same : ∀ j, j ≠ r → t.regs.get j = s.regs.get j) : Saved e t :=
  fun j hj => (same j (by rintro rfl; contradiction)).trans (save j hj)

end Lantern.Proofs.X86_64.CheckpointBlock
