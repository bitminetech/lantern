import LanternReference.AncestorCall
import LanternProofs.X86_64.BuilderPaymentQuorum.Chunk
import LanternProofs.X86_64.SidecarFulu.Memory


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


abbrev inputs (g : Bool) (e : Contract.Env) (a : Args) := params a (tmp g e)
structure Pre (g : Bool) (e : Contract.Env) (m : Memory) (a : Args) (c : Val) (s : Cpu) : Prop where
  live : s.ms = none
  pc : s.rip = c
  sp : s.regs.get .rsp = low g e
  df : s.flags.df = false
  keep : fp s = fp e.cpu
  save : Saved e s
  cells : Frame g e a m s.mem (pending g e m a)
  cleared : HoldsU64 s.mem.read a.out 0
  arg0 : s.regs.get .rdi = addr (tmp g e)
  arg1 : s.regs.get .rsi = addr a.source
  arg2 : s.regs.get .rdx = addr (tmp g e+8)

theorem prepared (h : Layout g e a c) (v : Valid e m a) (he : Entry m a) (hf : a.era = .fulu)
    (pre : Pre g e m a c s) :
    SameSchedule m s.mem.read a.source ∧ u64At s.mem.read (tmp g e) = epoch m a ∧
      GetBlobParameters.entry s.mem.read (inputs g e a) := by
  have sc : SameSchedule m s.mem.read a.source := by
    apply schedule he hf
    intro p hp
    rw [← sourceSize hf] at hp
    exact (pre.cells.read v he _ (.inr hp)).symm
  refine ⟨sc,?_,?_⟩
  · have eq := pre.cells.saved (8,addr (epoch m a)) (by simp [pending])
    have lt : epoch m a < 2^64 := ComputeEpochAtSlot.ref_lt a.preset (slot m a) (GetBlobParameters.u64At_lt _ _)
    change u64At s.mem.read (tmp g e) = (addr (epoch m a)).toNat at eq
    rw [eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt lt]
  have fit := lowFit h v
  change Fits _ 72 at fit
  have buf : Fits (tmp g e) 24 := by unfold Fits tmp loc at *;omega
  have src := he.sourceFit
  rw [sourceSize hf] at src
  refine VerifyDataColumnSidecar.enter he hf sc ?_ buf
    (BuilderPaymentQuorum.apart_of_not_both_within buf src (by decide) (by decide) ?_)
  · have al := lowAligned h v
    unfold tmp loc;omega
  · intro p hp hs
    rw [← sourceSize hf] at hs
    exact (v.stackApart p (withinTmp h v hp)).2.1 (.inr hs)
theorem nestedStack (h : Layout g e a c) (v : Valid e m a) (sp : s.regs.get .rsp = low g e)
    (p : Val) (hp : stack (child e c a s) p) :
    stack e p ∧ Within (low g e).toNat 8 p := by
  have eq : stackLow (child e c a s) = low g e := by
    change s.regs.get .rsp + 8 - 8#64 = _
    rw [sp];bv_omega
  unfold stack at hp
  rw [eq,BitVec.toNat_sub] at hp
  change _ < 8 at hp
  have fit := lowFit h v
  have big : 8 ≤ depth g := by cases g <;> decide
  unfold Fits at fit
  have r : Within (low g e).toNat 8 p := by unfold Within;omega
  exact ⟨lowStack h v (by unfold Within at *;omega),r⟩


theorem enter (h : Layout g e a c) (v : Valid e m a) (he : Entry m a) (hf : a.era = .fulu)
    (pre : Pre g e m a c s) :
    Admissible (GetBlobParameters.argsList (inputs g e a))
      (GetBlobParameters.readable s.mem.read (inputs g e a))
      (GetBlobParameters.writable s.mem.read (inputs g e a)) (child e c a s) s.mem.read := by
  have ent := (prepared h v he hf pre).2.2
  have sub := nestedStack h v pre.sp
  have perm : ∀ x, code (child e c a s) x →
      e.authority.readable x ∧ e.authority.executable x ∧ ¬e.authority.writable x := by
    intro x hx

    exact h.perm x hx
  have write : ∀ p, Within (tmp g e+8) 16 p →
      e.authority.readable p ∧ e.authority.writable p := by
    intro p hp
    exact v.stackPerm _ (withinTmp h v (by unfold Within at *;omega))
  refine {
    valid := trivial
    loaded := ?_
    live := pre.live
    pc := by simp [child,pre.pc]
    memory := fun _ => rfl
    argCount := by change 3 ≤ 6;decide
    argFit := ?_
    argValues := ?_
    direction := pre.df
    aligned := by change (s.regs.get .rsp).toNat % 16 = 8;rw [pre.sp];exact lowAligned h v
    stackFits := ?_
    returnCanonical := ?_
    stackApart := ?_
    dataApart := fun p hp pc => (perm _ pc).2.2 (write p hp).2
    codePerm := fun p hp => ⟨(perm p hp).1,(perm p hp).2.1⟩
    stackPerm := fun p hp => v.stackPerm p (sub p hp).1
    readPerm := ?_
    writePerm := write }

  · have hl := v.loaded
    rw [h.loaded] at hl
    apply bytesLoaded_of_agree hl.2
    intro i
    have pc : code (child e c a s) (c + addr i.val) := offset_lt (n := 77) (by decide) i.isLt
    exact (pre.cells.outside _ (fun st => (perm _ pc).2.2 (v.stackPerm _ st).2)
      (fun ho => (perm _ pc).2.2 (v.writePerm _ ho).2)).trans (v.memory _).symm
  · intro x hx
    simp only [GetBlobParameters.argsList,List.mem_cons,List.not_mem_nil,or_false] at hx
    have efit := ent.2.1
    have cfit := ent.2.2.2.1
    have ofit := ent.2.2.2.2.2.1
    unfold Fits GetBlobParameters.configSize at *
    rcases hx with rfl|rfl|rfl <;> omega
  · intro i hi
    change i < 3 at hi
    match i with
    | 0 => exact pre.arg0
    | 1 => exact pre.arg1
    | 2 => exact pre.arg2
    | n+3 => omega
  · change 8 ≤ (s.regs.get .rsp).toNat + 8 ∧ (s.regs.get .rsp).toNat + 8 ≤ 2^64
    rw [pre.sp]
    have fit := lowFit h v
    have : 8 ≤ depth g := by cases g <;> decide
    unfold Fits at fit
    omega
  · change canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
    have ret := slotRead (d := 0) (val := e.base + addr (resume g))
      (lowFit h v) (by cases g <;> decide) pre.cells.saved (by cases g <;> simp [pending])
    simp [addr] at ret
    rw [pre.sp,ret]
    exact bytesLoaded_canonical_at (loadParent h v (mem := e.cpu.mem) (fun _ _ => rfl)) (resume g)
      (by rw [linkedSize];cases g <;> decide)
  · intro x hx
    obtain ⟨hs,w⟩ := sub _ hx
    refine ⟨fun pc => (perm _ pc).2.2 (v.stackPerm _ hs).2,fun r => ?_,fun wr => ?_⟩

    · rcases r with ep | src
      · change Within (tmp g e) 8 x at ep
        unfold Within tmp loc at *;omega
      · change Within a.source GetBlobParameters.configSize x at src
        rw [← sourceSize hf] at src
        exact (v.stackApart _ hs).2.1 (.inr src)
    · change Within (tmp g e+8) 16 x at wr
      unfold Within tmp loc at *;omega
  · intro x hx
    rcases hx with ep|src
    · change Within (tmp g e) 8 x at ep
      exact (v.stackPerm _ (withinTmp h v (by unfold Within at *;omega))).1
    change Within a.source GetBlobParameters.configSize x at src
    rw [← sourceSize hf] at src
    exact v.readPerm _ (.inr src)

end Lantern.Proofs.X86_64.SidecarFulu
