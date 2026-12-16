import LanternProofs.X86_64.SidecarFulu.Scalar
import LanternReference.AncestorCall
import LanternProofs.X86_64.BuilderPaymentQuorum.Chunk
import LanternProofs.X86_64.SidecarFulu.Enter


namespace Lantern.Proofs.X86_64.SidecarFulu

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.VerifyDataColumnSidecar
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem


open Lantern.Reference.GetAncestor (Slots loc word byte address location)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000


open BuilderPaymentQuorum (Clean Saved run_mono run_append bytesLoaded_of_agree offset_lt)
variable {g : Bool} {e : Contract.Env} {m : Memory} {a : Args} {c : Val}
  {s t f : Cpu} {xs : List (Nat × Val)}

theorem atLow (e : Contract.Env) (g : Bool) :
    (e.cpu.regs.get .rsp + 8 - low g e).toNat ≤ depth g := by
  unfold low addr
  generalize e.cpu.regs.get .rsp = x
  cases g <;> simp [depth] <;> bv_omega


open Lantern.Proofs.X86_64.lantern_get_blob_parameters (runTrace loopReads filtAddr)
open GetBlobParameters (blobScheduleCount blobScheduleCountOffset)

def restored (m : Memory) (a : Args) : List (Nat × Val) := (24,addr (limit m a)) :: saved a

structure Ready (g : Bool) (e : Contract.Env) (m : Memory) (a : Args) (s : Cpu) (i : Nat)
    (xs : List (Nat × Val)) (k : Nat) : Prop where
  live : s.ms = none
  pc : s.rip = e.base + addr i
  sp : s.regs.get .rsp = bp g e
  df : s.flags.df = false
  keep : fp s = fp e.cpu
  save : Saved e s
  cells : Frame g e a m s.mem xs
  held : HoldsU64 s.mem.read a.out k

noncomputable def access (g : Bool) (e : Contract.Env) (a : Args) (n : Memory) :=
  visible e (addr (a.source+blobScheduleCountOffset)) ++
    loopReads n (inputs g e a) e (blobScheduleCount n a.source)

structure Observed (g : Bool) (e : Contract.Env) (m : Memory) (a : Args) (c : Val)
    (tr : Trace) (rd : List Val) : Prop where
  closed : closes 0 tr = true
  bound : tr.length ≤ 266
  log : ∃ s : Cpu, SameSchedule m s.mem.read a.source ∧ u64At s.mem.read (tmp g e) = epoch m a ∧
    tr = runTrace s.mem.read (inputs g e a) (child e c a s) ∧ rd = access g e a s.mem.read

theorem putBack (h : Layout g e a c) (v : Valid e m a) (pre : Pre g e m a c s)
    (lim : HoldsU64 t.mem.read (tmp g e+16) (limit m a))
    (unch : ∀ p, ¬Within (tmp g e+8) 16 p → t.mem.read p = s.mem.read p) :
    Frame g e a m t.mem (restored m a) := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · change u64At t.mem.read (loc (low g e) 24) = (addr (limit m a)).toNat
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (limit_lt m a)]
      exact lim.2
    have bounds : 32 ≤ x.1 ∧ x.1 + 8 ≤ depth g := by
      simp [saved] at hx
      rcases hx with rfl|rfl <;> simp [depth]
    refine Eq.trans ?_ (pre.cells.saved x (by simp [pending,hx]))
    have fit := (location (lowFit h v) bounds.2).2
    apply u64_same (off := 0) fit _ (by decide)
    intro p hp
    apply unch
    unfold Within tmp loc at *
    omega
  · intro p hp lt
    refine (unch _ ?_).trans (pre.cells.outer _ hp lt)
    change _ + 72 ≤ _ at hp
    unfold Within tmp loc;omega
  · intro p hp no
    refine (unch _ ?_).trans (pre.cells.outside _ hp no)
    intro w
    apply hp
    apply withinTmp h v
    unfold Within at *;omega

theorem invoke (h : Layout g e a c) (v : Valid e m a) (he : Entry m a)
    (hf : a.era = .fulu) (pre : Pre g e m a c s) :
    ∃ t tr rd, Ready g e m a t 63 (restored m a) 0 ∧
      Chunk e e s t tr rd [] [] ∧ Observed g e m a c tr rd := by
  obtain ⟨sc,ep,ent⟩ := prepared h v he hf pre
  obtain ⟨t,run,closed,ok,fst,snd,unch,stk,⟨ret,live⟩,rd,wr,call⟩ :=
    Lantern.Proofs.X86_64.lantern_get_blob_parameters.evalIn (child e c a s) e
      (fun p hp => (nestedStack h v pre.sp p hp).1) s.mem.read (inputs g e a) ent
      ⟨rfl,rfl,rfl,rfl,rfl⟩ (enter h v he hf pre) rfl
  have lim := scheduledResult hf sc ep ent ok fst snd
  have bound := Lantern.Proofs.X86_64.lantern_get_blob_parameters.runTrace_length s.mem.read
    (inputs g e a) (child e c a s) ent.2.2.2.2.2.2.2.2.1
  refine ⟨t,_,access g e a s.mem.read,⟨live,?_,?_,ret.2.2.2,(childFP _ _ _ run).trans pre.keep,
    fun r hr => (ret.2.2.1 r hr).trans (pre.save r hr),putBack h v pre lim unch,
    holdStack h v he _ pre.cleared ?_⟩,
    ⟨run_mono (subFetch h s) run,?_,?_,call,?_⟩,closed,bound,s,sc,ep,rfl,rfl⟩
  · have eq : t.rip = s.mem.readSize .q (s.regs.get .rsp) := ret.1
    have ra := slotRead (d := 0) (val := e.base + addr (resume g))
      (lowFit h v) (by cases g <;> decide) pre.cells.saved (by cases g <;> simp [pending])
    simp [addr] at ra
    rw [eq,pre.sp,ra];rfl
  · have eq : t.regs.get .rsp = s.regs.get .rsp + 8 := ret.2.1
    rw [eq,pre.sp];rfl

  · intro p hp
    apply unch
    intro w
    apply hp
    apply withinTmp h v
    change Within (tmp g e+8) 16 p at w
    unfold Within at *;omega
  · change dataBytes e false (observe s _) = _
    erw [rd]
    change visible e (addr (tmp g e)) ++ _ ++ _ = _
    rw [tmp,address,masked h v 8 (by change 16 ≤ 72;decide),List.nil_append]
    rfl
  · change dataBytes e true (observe s _) = _
    erw [wr]
    change visible e (addr (tmp g e+8)) ++ visible e (addr (tmp g e+8+8)) = []
    have h16 : tmp g e+8 = loc (low g e) 16 := rfl
    have h24 : tmp g e+8+8 = loc (low g e) 24 := rfl
    rw [h24,h16,address,address,masked h v 16 (by change 24 ≤ 72;decide),
      masked h v 24 (by change 32 ≤ 72;decide)]
    rfl
  · intro x hx
    have eq : x.1.regs.get .rsp = s.regs.get .rsp := stk x hx
    rw [eq,pre.sp];exact atLow e g

end Lantern.Proofs.X86_64.SidecarFulu
