import LanternProofs.X86_64.ActivationChurn.Frame

namespace Lantern.Proofs.X86_64.ActivationChurn

open X86
open Lantern.Proofs.X86_64.BalanceChurn (readSize_eq_of_agree run_append writeN_q_unchanged)
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ActivationChurn
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem


variable {k : Kind} {e d viewer : Contract.Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : Cpu}


abbrev Trace := List (Val × Instr)
abbrev obs (s : Cpu) (tr : Trace) := observe s (tr.map Prod.snd)
def visible (e : Contract.Env) (b : Val) :=
  ((List.range 8).map fun j => b + BitVec.ofNat 64 j).filter
    fun p => !decide (stack e p) && !decide (code e p)

theorem masked (h : Layout k e a l) (v : Valid k e m a)
    (inc : ∀ p, stack e p → stack viewer p) (j : Nat) (hj : j ≤ 208) :
    visible viewer (rsp e - BitVec.ofNat 64 j) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro p hp
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
  simp [inc _ (slotIn h v j hj _ (slotByte h v j hj i (List.mem_range.mp hi)))]

def bounded (e : Contract.Env) (xs : List (Cpu × Instr)) :=
  ∀ x ∈ xs, (rsp e + 8 - x.1.regs.get .rsp).toNat ≤ 216

structure Chunk (e viewer : Contract.Env) (s f : Cpu) (tr : Trace)
    (reads writes : List Val) (names : List String) : Prop where
  run : Run e.fetch s tr f
  readsEq : dataBytes viewer false (obs s tr) = reads
  writesEq : dataBytes viewer true (obs s tr) = writes
  callsEq : calls e (obs s tr) = names
  bound : bounded e (obs s tr)

theorem Chunk.join {xs ys : Trace} {r w r' w' : List Val} {c c' : List String}
    (p : Chunk e viewer s t xs r w c) (q : Chunk e viewer t f ys r' w' c') :
    Chunk e viewer s f (xs ++ ys) (r ++ r') (w ++ w') (c ++ c') := by
  have eq : obs s (xs ++ ys) = obs s xs ++ obs t ys := by
    unfold obs
    rw [List.map_append,observe_append,run_foldl_eq p.run]
  refine ⟨run_append p.run q.run,?_,?_,?_,?_⟩
  · rw [eq,dataBytes_append,p.readsEq,q.readsEq]
  · rw [eq,dataBytes_append,p.writesEq,q.writesEq]
  · rw [eq,calls_append,p.callsEq,q.callsEq]
  · rw [eq]
    intro y hy
    exact (List.mem_append.mp hy).elim (p.bound y) (q.bound y)

theorem single {off : Nat} {i : Instr} (h : Layout k e a l) (v : Valid k e m a)
    (cl : Clean e s.mem) (pc : s.rip = e.base + BitVec.ofNat 64 off)
    (ins : instrAt k (disp e l) off = some i) (fit : off + i.len ≤ 66)
    (live : s.ms = none) (next : f = X86.step i s)
    (bound : (rsp e + 8 - s.regs.get .rsp).toNat ≤ 216)
    (r w : List Val) (c : List String)
    (hr : dataBytes viewer false [(s,i)] = r)
    (hw : dataBytes viewer true [(s,i)] = w)
    (hc : calls e [(s,i)] = c) :
    Chunk e viewer s f [(e.base + BitVec.ofNat 64 off,i)] r w c := by
  refine ⟨?_,hr,hw,hc,?_⟩
  · rw [← pc,next]
    exact .step live (atPC h v cl off i pc ins fit) (.nil _)
  · change bounded e [(s,i)]
    intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact bound

theorem depth40 (sp : s.regs.get .rsp = rsp e - 40#64) :
    (rsp e + 8 - s.regs.get .rsp).toNat ≤ 216 := by
  rw [sp, show rsp e + 8 - (rsp e - 40#64) = 48#64 by bv_omega]
  decide

theorem depth0 (sp : s.regs.get .rsp = rsp e) :
    (rsp e + 8 - s.regs.get .rsp).toNat ≤ 216 := by
  rw [sp, show rsp e + 8 - rsp e = 8#64 by bv_omega]
  decide

def Outside (e : Contract.Env) (mem : Mem) :=
  ∀ p, ¬stack e p → mem.read p = e.cpu.mem.read p

theorem store (h : Layout k e a l) (v : Valid k e m a) {mem : Mem} (out : Outside e mem)
    (j : Nat) (hj : j ≤ 208) (w : Val) :
    Outside e (mem.writeN (rsp e - BitVec.ofNat 64 j) w 8) := by
  intro p hp
  rw [writeN_q_unchanged _ _ _ (slotFits h v j hj) p (fun q => hp (slotIn h v j hj p q))]
  exact out p hp

theorem other (h : Layout k e a l) (v : Valid k e m a) (mem : Mem)
    (j b : Nat) (hj : j ≤ 208) (hb : b ≤ 208) (apart : j + 8 ≤ b ∨ b + 8 ≤ j) (w : Val) :
    (mem.writeN (rsp e - BitVec.ofNat 64 j) w 8).readSize .q (rsp e - BitVec.ofNat 64 b) =
      mem.readSize .q (rsp e - BitVec.ofNat 64 b) := by
  apply readSize_eq_of_agree
  intro i hi
  apply writeN_q_unchanged _ _ _ (slotFits h v j hj)
  have hp := slotByte h v b hb i hi
  have := room h v
  change ¬Within (slot e j) 8 _
  rw [slotNat h v b hb] at hp
  rw [slotNat h v j hj]
  unfold Within at *
  omega

def Saved (e : Contract.Env) (s : Cpu) := ∀ g ∈ sysvCalleeSaved, s.regs.get g = e.cpu.regs.get g

theorem keep {r : GPR} (ex : r ∉ sysvCalleeSaved) (save : Saved e s)
    (same : ∀ g, g ≠ r → t.regs.get g = s.regs.get g) : Saved e t :=
  fun g hg => (same g (by rintro rfl; contradiction)).trans (save g hg)

end Lantern.Proofs.X86_64.ActivationChurn
