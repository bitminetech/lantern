import LanternProofs.X86_64.SeenAddBlock.Frame

namespace Lantern.Proofs.X86_64.SeenAddBlock

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.SeenAddBlock
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

set_option linter.unusedSimpArgs false
open BaseReward (rsp slot bytesLoaded_of_agree val_sub_toNat_lt run_append run_mono
  readSize_eq_of_agree readSize_q_writeN_self writeN_q_unchanged Trace obs visible Outside Saved keep
  visibleOne step_mov_store_rsp_disp step_call_rel rootBytes images)
variable {e d viewer : Contract.Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : Cpu}

def opAccess (i : Instr) (s : Cpu) : List DataAccess :=
  let nr := s.rip + BitVec.ofNat 64 i.len
  match i.op with
  | .vload _ _ ea => [⟨false, ea.addr s nr, 16⟩]
  | .vstore _ ea _ => [⟨true, ea.addr s nr, 16⟩]
  | _ => Contract.accessOf i s

def bytesOf (e : Contract.Env) (write : Bool) (xs : List (Cpu × Instr)) :=
  ((((xs.flatMap fun x => opAccess x.2 x.1).filter (·.write == write)).flatMap DataAccess.addresses).filter
    fun p => !(decide (stack e p)) && !(decide (Contract.code e p)))

theorem bytesOf_append (e : Contract.Env) (write : Bool) (xs ys : List (Cpu × Instr)) :
    bytesOf e write (xs ++ ys) = bytesOf e write xs ++ bytesOf e write ys := by
  simp only [bytesOf,List.flatMap_append,List.filter_append]

theorem masked (h : Layout e a l) (v : Valid e m a)
    (incl : ∀ p, stack e p → stack viewer p) (j : Nat) (hj : j ≤ 112) :
    visible viewer (rsp e - BitVec.ofNat 64 j) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro p hp
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
  simp [incl _ (slotIn h v j hj _ (slotByte h v j hj i (List.mem_range.mp hi)))]

def bounded (e : Contract.Env) (xs : List (Cpu × Instr)) :=
  ∀ x ∈ xs, (rsp e + 8 - x.1.regs.get .rsp).toNat ≤ e.bound

structure Chunk (e viewer : Contract.Env) (s f : Cpu) (tr : Trace)
    (reads writes : List Val) (names : List String) : Prop where
  run : Run e.fetch s tr f
  readsEq : bytesOf viewer false (obs s tr) = reads
  writesEq : bytesOf viewer true (obs s tr) = writes
  callsEq : calls e (obs s tr) = names
  bound : bounded e (obs s tr)

theorem Chunk.join {xs ys : Trace} {r w r' w' : List Val} {c c' : List String}
    (p : Chunk e viewer s t xs r w c) (q : Chunk e viewer t f ys r' w' c') :
    Chunk e viewer s f (xs ++ ys) (r ++ r') (w ++ w') (c ++ c') := by
  have eq : obs s (xs ++ ys) = obs s xs ++ obs t ys := by
    unfold obs
    rw [List.map_append,observe_append,run_foldl_eq p.run]
  refine ⟨run_append p.run q.run,?_,?_,?_,?_⟩
  · rw [eq,bytesOf_append,p.readsEq,q.readsEq]
  · rw [eq,bytesOf_append,p.writesEq,q.writesEq]
  · rw [eq,calls_append,p.callsEq,q.callsEq]
  · rw [eq]
    intro y hy
    exact (List.mem_append.mp hy).elim (p.bound y) (q.bound y)

theorem single {off : Nat} {i : Instr} (h : Layout e a l) (v : Valid e m a)
    (cl : Clean e s.mem) (pc : s.rip = e.base + BitVec.ofNat 64 off)
    (ins : instrAt (disp e l) off = some i) (fit : off + i.len ≤ 245)
    (live : s.ms = none) (next : f = X86.step i s)
    (bound : (rsp e + 8 - s.regs.get .rsp).toNat ≤ e.bound)
    (r w : List Val) (c : List String)
    (hr : bytesOf viewer false [(s,i)] = r)
    (hw : bytesOf viewer true [(s,i)] = w)
    (hc : calls e [(s,i)] = c) :
    Chunk e viewer s f [(e.base + BitVec.ofNat 64 off,i)] r w c := by
  refine ⟨?_,hr,hw,hc,?_⟩
  · rw [← pc,next]
    exact .step live (atPC h v cl off i pc ins fit) (.nil _)
  · change bounded e [(s,i)]
    intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact bound


theorem depthLocal (h : Layout e a l) (sp : s.regs.get .rsp = frame e) :
    (rsp e + 8 - s.regs.get .rsp).toNat ≤ e.bound := by
  rw [sp,h.bound,frame,show rsp e + 8 - (rsp e - 104#64) = 104#64 + 8 by bv_omega]
  decide

theorem depth0 (h : Layout e a l) (sp : s.regs.get .rsp = rsp e) :
    (rsp e + 8 - s.regs.get .rsp).toNat ≤ e.bound := by
  rw [sp,h.bound,show rsp e + 8 - rsp e = 8#64 by bv_omega]
  decide

theorem store (h : Layout e a l) (v : Valid e m a) {mem : Mem} (out : Outside e mem)
    (j : Nat) (hj : j ≤ 112) (w : Val) :
    Outside e (mem.writeN (rsp e - BitVec.ofNat 64 j) w 8) := by
  intro p hp
  rw [writeN_q_unchanged _ _ _ (slotFits h v j hj) p (fun q => hp (slotIn h v j hj p q))]
  exact out p hp

theorem other (h : Layout e a l) (v : Valid e m a) (mem : Mem)
    (j b : Nat) (hj : j ≤ 112) (hb : b ≤ 112) (apart : j + 8 ≤ b ∨ b + 8 ≤ j) (w : Val) :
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

end Lantern.Proofs.X86_64.SeenAddBlock
