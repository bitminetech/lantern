import LanternProofs.X86_64.StateCacheInit.Fill
namespace Lantern.X86_64.StateCacheInit

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.StateCacheInit Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Lantern.Proofs.X86_64.lantern_node_eth1_check
  (slot sp retAddr push pop subSp addSp moveSp pushState popState pushStep popStep subStep addStep
    savedWords frameMemory frameWord frameReturnWord stackHeight writeOutside)

variable {e : Env} {m : Memory} {a : Args} {s b : Cpu} {i : Nat}

open Lantern.Proofs.X86_64.BalanceChurn
  (bytesLoaded_of_agree readSize_q_writeN_self run_mono step_call_rel run_append closes_call_compose)

def trace (e : Env) (a : Args) :=
  start e a ++ callPath e a false (checkLog e ++
    if a.room < a.need then (e.base+addr 92,i21)::leave22 e
    else putLog e a ++ callPath e a true (leave19 e))

def accesses (e : Env) (a : Args) :=
  saves e ++ callData e a false (checkData e a ++
    if a.room < a.need then [⟨false,sp e,8⟩]
    else putData a ++ callData e a true [⟨false,sp e,8⟩])

def names (a : Args) := "lantern_sr_layout" :: if a.room < a.need then [] else ["lantern_sr_layout"]

theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.cpu (trace e a) (accesses e a) (names a) := by
  obtain ⟨s,h,memory,fr,save,idx,ptr,slot,zero,beginning⟩ := beginPath ha
  obtain ⟨t,ht,ft,keep,res,call⟩ := invoke ha he false (by simp [Ready]) h fr idx ptr slot zero
  obtain ⟨b,hb,path⟩ := check ha he memory ht ft (fun g hg => (keep g hg).trans (save g hg)) res
  unfold trace accesses names
  by_cases small : a.room < a.need
  · simp only [ite_eq_left small]
    exact beginning (call (path (reject ha he hb small)))
  · simp only [ite_eq_right small]
    exact beginning (call (path (finish ha he hb (Nat.le_of_not_lt small))))

open Lantern.Reference.SrLayout (Grant pathSafe)

private def Safe (e : Env) (a : Args) (x : DataAccess) : Prop :=
  ∀ j < x.bytes, ¬stack e (x.address + addr j) →
    if x.write then Writable a (x.address + addr j) else Readable a (x.address + addr j)

private theorem stackSafe (ha : admitted e m a) {n : Nat} (hn : n ≤ 136) (w : Bool) :
    Safe e a ⟨w,slot e n,8⟩ :=
  fun j hj g => (g (addrSlot e n j ha.1.bound hn hj)).elim

private theorem nestedSafe (ha : admitted e m a) (he : Entry m a) {k : Bool} (ok : Ready a k)
    {x : DataAccess} (h : x ∈ calleeData e a k) : Safe e a x := by
  have ent := child he (tempOK ha) ok (b:=m) (fun _ _ => rfl)
  rw [calleeData,SrLayout.accesses,List.mem_append,List.mem_append] at h
  rcases h with st | pathM | st
  · obtain ⟨n,hn,rfl⟩ := List.mem_map.mp st
    simp at hn
    intro j hj g
    exact (g (childStack ha viewSp (Lantern.Proofs.X86_64.lantern_node_eth1_check.addrSlot
      (view e) n j rfl (by omega) hj)).1).elim
  · obtain ⟨⟨i,t⟩,hr,mem⟩ := List.mem_flatMap.mp pathM
    have safe := (pathSafe .x86_64 ent).1 _ hr
    cases t with
    | none => cases mem
    | read p =>
      cases List.mem_singleton.mp mem
      exact fun _ hj _ => Or.inl (Grant.byte (show Grant (plan e a k) false p from safe) hj)
    | write p =>
      cases List.mem_singleton.mp mem
      intro j hj g
      have hw : Lantern.Reference.SrLayout.Writable (a.plan (temp e) k) _ :=
        Grant.byte (show Grant (plan e a k) true p from safe) hj
      rcases writePlan ok hw with z|z
      · exact (g (slotStack ha (n:=24) (by decide) z)).elim
      · exact z.2
  · obtain ⟨n,hn,rfl⟩ := List.mem_map.mp st
    simp at hn
    intro j hj g
    exact (g (childStack ha viewSp (Lantern.Proofs.X86_64.lantern_node_eth1_check.addrSlot
      (view e) n j rfl (by omega) hj)).1).elim

private theorem accessSafe (ha : admitted e m a) (he : Entry m a)
    {x : DataAccess} (h : x ∈ accesses e a) : Safe e a x := by
  have ret : Safe e a ⟨false,sp e,8⟩ := by simpa [slot] using stackSafe ha (n:=0) (by decide) false
  rw [accesses,List.mem_append,callData,List.mem_cons,List.mem_append,List.mem_append] at h
  rcases h with h | rfl | h | h | h
  · simp only [saves,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl <;> exact stackSafe ha (by decide) _
  · exact stackSafe ha (by decide) _
  · exact nestedSafe ha he (by simp [Ready]) h
  · simp only [checkData,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact stackSafe ha (by decide) _
    · exact stackSafe ha (by decide) _
    · exact stackSafe ha (by decide) _
    intro j hj _
    apply Or.inr
    rw [← BitVec.ofNat_add]
    exact Lantern.Reference.SrLayout.byteIn (show Fits a.cache 8 from he.input.sizeFit) hj
  split at h
  · exact (List.mem_singleton.mp h).symm ▸ ret
  next enough =>
    have ok : a.need ≤ a.room := by omega
    have mx := needBounds a
    have fit := he.roomFit
    unfold Fits at fit
    simp only [putData,callData,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with (rfl|rfl|rfl)|rfl|h|rfl
    · exact fun _ hj _ => Or.inl (he.input.countWord.byte hj)
    · intro j hj _
      change j < 8 at hj
      change Within a.cache a.room (addr (a.cache+8)+addr j)
      unfold Within
      rw [← BitVec.ofNat_add,Lantern.Reference.SrLayout.addrNat (by omega)]
      omega
    · intro j hj _
      change j < 8 at hj
      change Within a.cache a.room (addr (a.cache+16)+addr j)
      unfold Within
      rw [← BitVec.ofNat_add,Lantern.Reference.SrLayout.addrNat (by omega)]
      omega
    · exact stackSafe ha (by decide) _
    · exact nestedSafe ha he (fun _ => ok) h
    · exact ret

theorem dataAllowed {obs : List (Cpu × Instr)}
    (ha : admitted e m a) (he : Entry m a) (hacc : accessList obs = accesses e a)
    (write : Bool) (q : Val) (hq : q ∈ dataBytes e write obs) :
    if write then Writable a q else Readable a q := by
  unfold dataBytes at hq
  rw [hacc] at hq
  have outside := (List.mem_filter.mp hq).2
  obtain ⟨x, hx, hp⟩ := List.mem_flatMap.mp (List.mem_filter.mp hq).1
  have hwrite := beq_iff_eq.mp (List.mem_filter.mp hx).2
  rw [← hwrite]
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
  have hj' := List.mem_range.mp hj
  have member := (List.mem_filter.mp hx).1
  have st : ¬stack e (x.address + addr j) := by
    intro hv
    simp [hv] at outside
  exact accessSafe ha he member j hj' st

end Lantern.X86_64.StateCacheInit
