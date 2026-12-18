import LanternProofs.X86_64.ConsolidationUpdate.Steps

namespace Lantern.Proofs.X86_64.ConsolidationUpdate

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ChurnUpdate
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ChurnUpdate
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}

open Lantern.Reference.ForkDataRoot (Wrote)
theorem Ready.move (h : Ready e a s i) (pc : t.rip = s.rip + addr n) (live : t.ms = none)
    (df : t.flags.df = s.flags.df)
    (mem : t.mem = s.mem) (r : GPR) (hr : r ∉ sysvCalleeSaved)
    (regs : ∀ g, g ≠ r → t.regs.get g = s.regs.get g)
    (slot : t.regs.get .rsp = sp e (i+n)) : Ready e a t (i+n) := by
  refine ⟨?_,live,slot,h.kept.update r hr regs,df.trans h.df,?_⟩
  · rw [pc,h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  · unfold Frame;rw [mem];exact h.frame

theorem Ready.store (h : Ready e a s i) (pc : t.rip = s.rip + addr n) (live : t.ms = none)
    (df : t.flags.df = s.flags.df) (regs : t.regs = s.regs)
    (frame : Frame e a t) (slot : sp e i = sp e (i+n)) : Ready e a t (i+n) := by
  refine ⟨?_,live,?_,fun g hg => by rw [regs];exact h.kept g hg,df.trans h.df,frame⟩
  · rw [pc,h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  · rw [regs];exact h.slot.trans slot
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
  copy64 fit same

def Original (e : Env) (m b : Memory) :=
  ∀ q, ¬localArea e q → b q = m q

theorem Original.input (ha : admitted e m a) {b : Memory} (h : Original e m b)
    (fit : Fits p 8) (rd : ∀ q, Within p 8 q → readable a q) : u64At b p = u64At m p :=
  wordEq fit fun q hq => h q fun sk => (ha.2.1.stackApart q (inStack ha sk)).2.1 (rd q hq)

theorem closePrefix (l r : List (Val × Instr))
    (hl : ∀ p ∈ l, isReturn p.2 = false ∧ isCall p.2 = false) (hr : closes 0 r = true) :
    closes 0 (l ++ r) = true := by
  induction l with
  | nil => exact hr
  | cons hd tl ih =>
    have hhd := hl hd (by simp)
    simp [closes, hhd.1, hhd.2]
    exact ih (fun p hp => hl p (by simp [hp]))


variable {l : Log} {xs : List DataAccess}

theorem Segment.close (h : Segment e s t l xs) {r : Log} (c : closes 0 r = true) :
    closes 0 (l++r) = true :=
  closePrefix l r (fun p hp => (h.flat p hp).symm) c

theorem Segment.silent (h : Segment e s t l xs) : calls e (obs s l) = [] := by
  apply calls_eq_nil_of_no_call
  intro x hx
  obtain ⟨p,hp,eq⟩ := List.mem_map.mp (observe_mem_snd hx)
  rw [← eq]
  exact (h.flat p hp).1


theorem branch43 (ha : admitted e m a) (h : Ready e a s 43) (flag : Prop) [Decidable flag]
    (test : Cc.eval .e s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 205 else 49) ∧
      Segment e s t [entry e 43 i43] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 6 + (156) = origin e + addr 205 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 6 = origin e + addr 49 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 6 + (156)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (initial ha) 205 (by rw [bodySize];decide)
  generalize ht : step i43 s = t
  have path := single ha h i43 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 205 else 49)} := by
    rw [← ht,i43,step_jcc .e _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .e s.flags then s.rip + addr 6 + (156) else s.rip + addr 6) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch57 (ha : admitted e m a) (h : Ready e a s 57) (flag : Prop) [Decidable flag]
    (test : Cc.eval .ne s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 196 else 63) ∧
      Segment e s t [entry e 57 i57] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 6 + (133) = origin e + addr 196 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 6 = origin e + addr 63 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 6 + (133)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (initial ha) 196 (by rw [bodySize];decide)
  generalize ht : step i57 s = t
  have path := single ha h i57 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 196 else 63)} := by
    rw [← ht,i57,step_jcc .ne _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .ne s.flags then s.rip + addr 6 + (133) else s.rip + addr 6) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch120 (ha : admitted e m a) (h : Ready e a s 120) (flag : Prop) [Decidable flag]
    (test : Cc.eval .be s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 162 else 122) ∧
      Segment e s t [entry e 120 i120] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (40) = origin e + addr 162 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 2 = origin e + addr 122 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 2 + (40)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (initial ha) 162 (by rw [bodySize];decide)
  generalize ht : step i120 s = t
  have path := single ha h i120 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 162 else 122)} := by
    rw [← ht,i120,step_jcc .be _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .be s.flags then s.rip + addr 2 + (40) else s.rip + addr 2) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch125 (ha : admitted e m a) (h : Ready e a s 125) (flag : Prop) [Decidable flag]
    (test : Cc.eval .e s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 196 else 127) ∧
      Segment e s t [entry e 125 i125] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (69) = origin e + addr 196 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 2 = origin e + addr 127 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 2 + (69)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (initial ha) 196 (by rw [bodySize];decide)
  generalize ht : step i125 s = t
  have path := single ha h i125 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 196 else 127)} := by
    rw [← ht,i125,step_jcc .e _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .e s.flags then s.rip + addr 2 + (69) else s.rip + addr 2) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch147 (ha : admitted e m a) (h : Ready e a s 147) (flag : Prop) [Decidable flag]
    (test : Cc.eval .b s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 196 else 149) ∧
      Segment e s t [entry e 147 i147] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (47) = origin e + addr 196 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 2 = origin e + addr 149 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 2 + (47)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (initial ha) 196 (by rw [bodySize];decide)
  generalize ht : step i147 s = t
  have path := single ha h i147 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 196 else 149)} := by
    rw [← ht,i147,step_jcc .b _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .b s.flags then s.rip + addr 2 + (47) else s.rip + addr 2) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch155 (ha : admitted e m a) (h : Ready e a s 155) (flag : Prop) [Decidable flag]
    (test : Cc.eval .ne s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 196 else 157) ∧
      Segment e s t [entry e 155 i155] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (39) = origin e + addr 196 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 2 = origin e + addr 157 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 2 + (39)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (initial ha) 196 (by rw [bodySize];decide)
  generalize ht : step i155 s = t
  have path := single ha h i155 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 196 else 157)} := by
    rw [← ht,i155,step_jcc .ne _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .ne s.flags then s.rip + addr 2 + (39) else s.rip + addr 2) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch160 (ha : admitted e m a) (h : Ready e a s 160) (flag : Prop) [Decidable flag]
    (test : Cc.eval .b s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 196 else 162) ∧
      Segment e s t [entry e 160 i160] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (34) = origin e + addr 196 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 2 = origin e + addr 162 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 2 + (34)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (initial ha) 196 (by rw [bodySize];decide)
  generalize ht : step i160 s = t
  have path := single ha h i160 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 196 else 162)} := by
    rw [← ht,i160,step_jcc .b _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .b s.flags then s.rip + addr 2 + (34) else s.rip + addr 2) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot


end Lantern.Proofs.X86_64.ConsolidationUpdate
