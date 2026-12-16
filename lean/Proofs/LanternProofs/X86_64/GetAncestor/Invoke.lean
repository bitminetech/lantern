import LanternProofs.X86_64.BuilderPaymentQuorum.Steps
import LanternProofs.X86_64.GetAncestor.Enter


namespace Lantern.Proofs.X86_64.GetAncestor

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetAncestor
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem


open Lantern.Reference.Ancestor (Args argsList Shape)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

open Lantern.Reference.Ancestor (index target)
open BuilderPaymentQuorum (Clean Saved run_mono run_append bytesLoaded_of_agree offset_lt)
open Lantern.X86_64.Ancestor (floatingState)
variable {g : Bool} {e : Contract.Env} {m : Memory} {a : Args} {c : Val}
  {s t f : Cpu} {xs : List (Nat × Val)}


abbrev linkEnv (e : Contract.Env) (a : Args) (c : Val) (s : Cpu) := child e c a s
abbrev subLog (g : Bool) (e : Contract.Env) (a : Args) (c : Val) (s : Cpu) :=
  Lantern.X86_64.Ancestor.trace (child e c a s) s.mem.read (inner a (tmp g e))
abbrev subData (g : Bool) (e : Contract.Env) (a : Args) (c : Val) (s : Cpu) :=
  Lantern.X86_64.Ancestor.accesses (child e c a s) s.mem.read (inner a (tmp g e))

def caller (e : Contract.Env) := e.cpu.regs.get .rsp

theorem topLoc (g : Bool) (e : Contract.Env) : low g e + addr (depth g - 8) = caller e := by
  unfold low caller;bv_omega

theorem upper (h : Layout g e a c) (v : Valid e m a)
    {p : Val} (w : Within (low g e).toNat (depth g) p)
    (hi : (low g e).toNat + 48 ≤ p.toNat ∨ g = true) :
    ¬Within (inner a (tmp g e)).out 16 p := by
  intro q
  apply (v.stackApart _ (lowStack h v w)).2.2
  apply outSpan _ q
  intro ng wt
  have eq : g = false := by simp [h.chosen,ng]
  simp only [tmp,loc,Within,eq,Bool.false_eq_true,or_false] at hi wt
  omega

theorem atByte {d j : Nat} (h : Layout g e a c) (v : Valid e m a)
    (hd : d+8 ≤ depth g) (hj : j < 8) :
    (low g e + addr d + addr j).toNat = (low g e).toNat+d+j := by
  have hf := lowFit h v
  rw [← address (low g e) d,addr,addr,← BitVec.ofNat_add,BitVec.toNat_ofNat]
  unfold Fits at hf
  unfold loc
  exact Nat.mod_eq_of_lt (by omega)

theorem outer (h : Layout g e a c) (v : Valid e m a) (pre : Pre g e m a c s)
    (post : Ancestor.Post s.mem.read (inner a (tmp g e)) (t.regs.get .rax).toNat t.mem.read) :
    t.mem.readSize .q (caller e) = e.cpu.mem.readSize .q (caller e) := by
  apply BuilderPaymentQuorum.readSize_eq_of_agree
  intro j hj
  rw [← topLoc g e]
  have hd : depth g - 8 + 8 ≤ depth g := by cases g <;> decide
  have eq := atByte h v hd hj
  refine (post.2 _ (upper h v ?_ ?_)).trans (pre.cells.outer _ ?_)
  · unfold Within;change (_ ≤ (low g e + addr (depth g - 8) + addr j).toNat ∧ _)
    unfold addr at *;omega
  · unfold addr at *;cases g <;> simp [depth] at * <;> omega
  · unfold addr at *;have : 8 ≤ depth g := by cases g <;> decide
    omega

theorem savedOut (h : Layout false e a c) (v : Valid e m a) (pre : Pre false e m a c s)
    (post : Ancestor.Post s.mem.read (inner a (tmp false e)) (t.regs.get .rax).toNat t.mem.read) :
    t.mem.readSize .q (low false e + addr 48) = addr a.out := by
  refine Eq.trans (BuilderPaymentQuorum.readSize_eq_of_agree (m₂ := s.mem) ?_)
    (slotRead (lowFit h v) (by decide) pre.cells.saved (by simp [packed]))
  intro j hj
  have eq := atByte (d := 48) h v (by decide) hj
  exact post.2 _ (upper h v (by simp only [Within,depth,addr,Bool.false_eq_true,↓reduceIte] at *;omega)
    (.inl (by unfold addr at *;omega)))

theorem atLow (e : Contract.Env) (g : Bool) :
    (e.cpu.regs.get .rsp + 8 - low g e).toNat ≤ depth g := by
  unfold low addr
  generalize e.cpu.regs.get .rsp = x
  cases g <;> simp [depth] <;> bv_omega

structure Resume (g : Bool) (e : Contract.Env) (m : Memory) (a : Args) (s t : Cpu) : Prop where
  live : t.ms = none
  pc : t.rip = e.base + addr (resume g)
  sp : t.regs.get .rsp = bp g e
  df : t.flags.df = false
  fp : floatingState t = floatingState e.cpu
  save : Saved e t
  ret : t.mem.readSize .q (caller e) = e.cpu.mem.readSize .q (caller e)
  frame : ∀ p, ¬Writable a p → ¬stack e p → t.mem.read p = m p
  post : Ancestor.Post s.mem.read (inner a (tmp g e)) (t.regs.get .rax).toNat t.mem.read

theorem invoke (h : Layout g e a c) (v : Valid e m a) (he : Entry m a) (pre : Pre g e m a c s) :
    ∃ t, Resume g e m a s t ∧ Chunk g e s t (subLog g e a c s) (subData g e a c s) [] ∧
      closes 0 (subLog g e a c s) = true := by
  have ent := (prepared h.chosen h v he pre.cells).2
  obtain ⟨t,run,closed,post,⟨⟨ret,fp⟩,live⟩,dat,call,stk⟩ :=
    Lantern.X86_64.Ancestor.execution _ _ _ ent (enter h v he pre)
  refine ⟨t,⟨live,?_,?_,ret.2.2.2,fp.trans pre.fp,
    fun r hr => (ret.2.2.1 r hr).trans (pre.save r hr),outer h v pre post,
    parentFrame h.chosen h v pre.cells post.2,post⟩,
    ⟨run_mono (subFetch h s) run,dat,call,?_⟩,closed⟩
  · have eq : t.rip = s.mem.readSize .q (s.regs.get .rsp) := ret.1
    have ra := slotRead (d := 0) (val := e.base + addr (resume g))
      (lowFit h v) (by cases g <;> decide) pre.cells.saved (by cases g <;> simp [packed,saved])
    simp [addr] at ra
    rw [eq,pre.sp,ra]
  · have eq : t.regs.get .rsp = s.regs.get .rsp + 8 := ret.2.1
    rw [eq,pre.sp];rfl
  · intro x hx
    have eq : x.1.regs.get .rsp = s.regs.get .rsp := stk x hx
    rw [eq,pre.sp];exact atLow e g

end Lantern.Proofs.X86_64.GetAncestor
