import LanternProofs.ARM64.ProduceSlashed.Loop

namespace Lantern.ARM64.ProduceSlashed

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ProduceSlashed
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_node_eth1_check
  (value putValue putOther putPC putMemPC pcNext putMemValue putSameMem stackBase low wordCanRead wordCanWrite
   read64_eq_of_read8_eq read64_write64 r movz saveFirst setFp savePair loadPair loadFirst iRet saves restores put putMem moveZero retStep
   step_stp_sp_pre step_stp_sp_off step_ldp_sp_off step_ldp_sp_post step_add_imm_zero)
open Lantern.Proofs.ARM64.lantern_app_store_slot (event immOp regOp)

set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State} {i p : Nat}
  {z : Record} {rs : List Record}

def finalEvents (e : Env) (a : Args) := [rwEvent e 37 true a.out,quiet e 38]

def events (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  (saveEvents e ++ initEvents e a) ++
    (trace e m a a.records a.draft ++ (finalEvents e a ++ restoreEvents e a))

theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) :
    ∃ t, DWalk e.prog e.mkEvent 0 e.state t (events e m a) ∧ machine.returned e t ∧
      value t 0 = 0 ∧ PublishedMem e m a (ref a) t.mem := by
  obtain ⟨u,hu,cu,wu⟩ := start ha he
  obtain ⟨s,h,ptr,res,ws⟩ := scan ha he (Cursor.startAt he) hu cu
  let val := addr (ref a)
  let b := s.mem.write64 (addr a.out) val
  let t := putMem s b
  let v := put t 0 0
  have perm : s.mem.canWrite (value s 22) 8 = true := by
    rw [ptr]
    apply wordCanWrite _ _ _ h.memory.ok.perm
    intro j hj
    exact (ha.2.writePerm _ (addr_within_sub he.outFit (by decide : 0+8 ≤ 8) hj)).2
  have w37 : Prefix e s t [rwEvent e 37 true a.out] := by
    refine stepAt ha.1 h.live h.memory.ok.loaded h.pc (by decide)
      (show instructions[37]! = .str .X64 (r 9) (.Offset (r 22) 0) from rfl) rfl rfl ?_ ?_
    · change Event.mk s.pc s.sp [⟨true,value s 22+0#64,8⟩] none = _
      rw [h.pc,h.sp,ptr,BitVec.add_zero];rfl
    · rw [storeStep _ _ perm]
      change putMem s (s.mem.write64 (value s 22) (value s 9)) = _
      rw [ptr,res];rfl
  have ok := h.memory.store ha he val
  have ht : Ready e m a t 38 := ⟨pcNext h.pc,h.live,h.sp,h.fp,h.x18,ok⟩
  have w38 : Prefix e t v [quiet e 38] :=
    stepAt ha.1 ht.live ht.memory.ok.loaded ht.pc (by decide)
      (show instructions[38]! = movz 0 0 from rfl) rfl rfl
      (Event.mk.injEq .. |>.mpr ⟨ht.pc,ht.sp,rfl,rfl⟩) (moveZero _ _ _ 0)
  have hv := ht.write 0 0 (by decide) (by decide)
  have ex : LeaveCursor e m a (ref a) v 39 := by
    refine ⟨hv.pc,hv.live,hv.sp,hv.fp,?_,putValue t 0 0 (by decide),ok.ok,ok.frame,ok.saved,?_⟩
    · intro k lo hi last
      have eq : k = 18 := by omega
      subst k;exact hv.x18
    · have small : ref a < 2^64 := by unfold ref;cases search a.key a.draft <;> decide
      exact ⟨small,(readLE_write64 s.mem a.out val he.outFit).trans (Nat.mod_eq_of_lt small)⟩
  obtain ⟨_,f,done,walk⟩ := leave ha ex
  have w := wu.append (ws.append (w37.append w38))
  unfold Prefix at w
  refine ⟨f,?_,done.preserved,done.status,done.memory⟩
  simpa only [events,finalEvents,List.append_assoc,List.cons_append,List.nil_append] using w walk

end Lantern.ARM64.ProduceSlashed
