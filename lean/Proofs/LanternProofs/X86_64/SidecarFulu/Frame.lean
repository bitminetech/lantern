import LanternReference.AncestorCall
import LanternProofs.X86_64.BuilderPaymentQuorum.Chunk
import LanternProofs.X86_64.SidecarFulu.Program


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
def low (g : Bool) (e : Contract.Env) := e.cpu.regs.get .rsp - addr (depth g - 8)
def tmp (g : Bool) (e : Contract.Env) := loc (low g e) 8

variable {g : Bool} {e : Contract.Env} {m : Lantern.Reference.Memory} {a : Args}
    {c : Val} {mem : Mem} {xs : List (Nat × Lantern.Reference.Address)}

theorem lowNat (h : Layout g e a c) (v : Valid e m a) :
    (low g e).toNat = (e.cpu.regs.get .rsp).toNat - (depth g - 8) := by
  have hr := v.stackFits
  rw [h.bound] at hr
  cases g <;> simp only [low,depth,ite_true,Bool.false_eq_true,↓reduceIte,addr] at * <;> bv_omega

theorem lowFit (h : Layout g e a c) (v : Valid e m a) : Fits (low g e).toNat (depth g) := by
  have hr := v.stackFits
  rw [h.bound] at hr
  unfold Fits
  rw [lowNat h v]
  cases g <;> simp [depth] at * <;> omega

theorem lowAligned (h : Layout g e a c) (v : Valid e m a) : (low g e).toNat % 16 = 8 := by
  have hr := v.stackFits
  have ha := v.aligned
  rw [h.bound] at hr
  rw [lowNat h v]
  cases g <;> simp [depth] at * <;> omega

theorem lowStack (h : Layout g e a c) (_v : Valid e m a) {q : Lantern.Reference.Address}
    (w : Within (low g e).toNat (depth g) q) : stack e q := by
  have eq : stackLow e = low g e := by
    unfold stackLow low addr; rw [h.bound]
    cases g <;> simp [depth] <;> bv_omega
  unfold stack
  rw [eq,h.bound,BitVec.toNat_sub_of_le w.1]
  unfold Within at w
  omega

theorem cellIn (h : Layout g e a c) (v : Valid e m a) (d : Nat) (hd : d+8 ≤ depth g) (j : Nat) (hj : j < 8) :
    stack e (low g e + addr d + addr j) := by
  apply lowStack h v
  rw [← address (low g e) d]
  unfold addr
  rw [← BitVec.ofNat_add]
  apply byte (lowFit h v) _ _ hj <;> unfold loc <;> omega

structure Frame (g : Bool) (e : Contract.Env) (a : Args) (m : Lantern.Reference.Memory)
    (mem : Mem) (xs : List (Nat × Lantern.Reference.Address)) : Prop where
  saved : Slots (low g e) mem.read xs
  outer : ∀ q : Val, (low g e).toNat + depth g ≤ q.toNat + 8 → q.toNat < (low g e).toNat + depth g → mem.read q = e.cpu.mem.read q
  outside : ∀ q, ¬stack e q → ¬Within a.out 8 q → mem.read q = m q

theorem Frame.start (_h : Layout g e a c) (v : Valid e m a) : Frame g e a m e.cpu.mem [] :=
  ⟨by intro x hx; contradiction,fun _ _ _ => rfl,fun q _ _ => v.memory q⟩

theorem Frame.write (h : Layout g e a c) (v : Valid e m a) (f : Frame g e a m mem xs)
    (d : Nat) (space : d+16 ≤ depth g) (val : Val)
    (sep : ∀ x ∈ xs, x.1+8 ≤ depth g ∧ (x.1+8 ≤ d ∨ d+8 ≤ x.1)) :
    Frame g e a m (mem.writeN (low g e + addr d) val 8) ((d,val)::xs) := by
  have hd : d+8 ≤ depth g := by omega
  have hf := lowFit h v
  have fit := (location hf hd).2
  rw [← address]
  have w : Ancestor.Write mem.read (loc (low g e) d) val.toNat
      (mem.writeN (addr (loc (low g e) d)) val 8).read :=
    ⟨⟨val.isLt,readLE_write8 _ _ _ fit⟩,writeSize_q_unchanged _ _ _ fit⟩
  refine ⟨f.saved.cons hf hd sep w,?_,?_⟩
  · intro q hq hi
    exact (w.frame _ (by unfold Within loc;omega)).trans (f.outer _ hq hi)
  intro q hq no
  refine (w.frame q (fun hw => hq (lowStack h v ?_))).trans (f.outside q hq no)
  unfold Within loc at *
  omega


theorem Frame.clean (v : Valid e m a) (f : Frame g e a m mem xs) : Clean e mem := by
  intro p hp
  exact (f.outside p (fun hs => (v.stackApart p hs).1 hp)
    (fun ho => v.dataApart p ho hp)).trans (v.memory p).symm

abbrev rsp (e : Contract.Env) := e.cpu.regs.get .rsp
abbrev caller := rsp
abbrev fp := Lantern.X86_64.SidecarGloas.floatingState
theorem loadParent (h : Layout g e a c) (v : Valid e m a) {mem : Mem} (cl : Clean e mem) :
    bytesLoaded (linkedBytes g (disp g e c)) e.base mem := by
  have hl := v.loaded
  rw [h.loaded] at hl
  apply bytesLoaded_of_agree hl.1
  intro j
  apply cl
  unfold code
  rw [h.text]
  apply offset_lt (by cases g <;> decide)
  rw [← linkedSize g (disp g e c)]
  exact j.isLt

variable {s t f : Cpu}

theorem atPC (h : Layout g e a c) (v : Valid e m a) (cl : Clean e s.mem)
    (off : Nat) (i : Instr) (pc : s.rip = e.base + addr off)
    (ins : instrAt g (disp g e c) off = some i) (fit : off + i.len ≤ len g) : e.fetch s = some i := by
  have bound : len g < 2^64 := by cases g <;> decide
  have got := fetchAt_of_loaded _ _ _ _ off _ (loadParent h v cl) pc ins
    (by rw [linkedSize]; exact fit) (by omega)
  rw [h.code]
  unfold fetch
  dsimp only
  rw [got]

theorem fetchInside {b : ByteArray} {i : Instr} {base : Val} {ins : Nat → Option Instr}
    (last : ins b.size = none) (hit : fetchAt b ins base t = some i) :
    (t.rip - base).toNat < b.size := by
  unfold fetchAt at hit
  dsimp only at hit
  split at hit
  next j hj =>
    split at hit
    next ok =>
      apply Classical.byContradiction; intro na
      have eq : (t.rip - base).toNat = b.size := by omega
      rw [eq,last] at hj
      contradiction
    next => contradiction
  next => contradiction

theorem subFetch (h : Layout g e a c) (s t : Cpu) (i : Instr)
    (hit : (child e c a s).fetch t = some i) : e.fetch t = some i := by
  have inside : (t.rip - c).toNat < 77 := by
    rw [← show lantern_get_blob_parameters.bytes0.size = 77 from rfl]
    exact fetchInside (ins := lantern_get_blob_parameters.instrAt)
      (by rfl) hit
  rw [h.code]
  unfold fetch
  dsimp only
  split
  next j hj =>
    have root := fetchInside (by rw [linkedSize]; cases g <;> rfl) hj
    rw [linkedSize] at root
    exact (h.disjoint _ (by unfold code;rw [h.text];exact root) inside).elim
  next => exact hit

end Lantern.Proofs.X86_64.SidecarFulu
