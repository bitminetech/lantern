import LanternProofs.X86_64.ProduceSlashed.Loop
namespace Lantern.X86_64.ProduceSlashed

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ProduceSlashed Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Lantern.Proofs.X86_64.lantern_node_eth1_check
  (slot sp retAddr push pop subSp addSp moveSp pushState popState pushStep popStep subStep addStep
    savedWords frameMemory frameWord frameReturnWord stackHeight writeOutside)

variable {e : Env} {m : Memory} {a : Args} {s b : Cpu} {i : Nat}

variable {p : Nat} {z : Record} {rs : List Record} {mem : Mem}

def Good (e : Env) (a : Args) (d : DataAccess) :=
  ∀ q ∈ d.addresses, stack e q ∨ Within a.out 8 q ∨ (d.write = false ∧ Readable a q)

def Safe (e : Env) (a : Args) (l : Path) :=
  (∀ d ∈ l.data, Good e a d) ∧ ∀ name ∈ l.names, name = "lantern_produce_in_slashing"

theorem safeApp {l r : Path} : Safe e a (l.join r) ↔ Safe e a l ∧ Safe e a r := by
  simp [Safe,Path.join]
  grind

theorem goodOut (he : Entry m a) (w : Bool) : Good e a ⟨w,addr a.out,8⟩ := by
  intro q hq
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  exact .inr (.inl (within_of_add he.outFit (List.mem_range.mp hj)))

theorem goodIn (sp : Span a p 8) : Good e a ⟨false,addr p,8⟩ := by
  intro q hq
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  exact .inr (.inr ⟨rfl,sp.add (List.mem_range.mp hj)⟩)

theorem goodSlot (ha : admitted e m a) (w : Bool) (n : Nat) (hn : n ≤ 96) :
    Good e a ⟨w,slot e n,8⟩ := by
  intro q hq
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  exact .inl (addrSlot e n j ha.1.bound hn (List.mem_range.mp hj))

theorem safeAtt (ha : admitted e m a) (he : Entry m a) (cur : Cursor m a p (z::rs)) (hk : z.kind = 6) :
    Safe e a (attPath e m a p z) := by
  have ent := (cur.invoke he (Input.initial ..) hk).1
  let c := child a p z
  refine ⟨?_,by simp [attPath]⟩
  intro x hx
  simp only [attPath,callData,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | hx | rfl
  · exact goodSlot ha _ _ (by decide)
  · rcases ProduceInSlashing.allowed (view e) m c ent x hx with rfl | rfl | rfl | ⟨d,n,hd,rfl⟩
    · rw [viewSp];exact goodSlot ha _ _ (by decide)
    · exact goodOut he _
    · exact goodIn he.index
    · intro q hq
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
      have lt : j < n := List.mem_range.mp hj
      have fit : c.record + Lantern.Reference.ProduceInSlashing.extent c ≤ 2^64 := ent.recordFit
      refine .inr (.inr ⟨rfl,cur.covers he hk (.inr ?_)⟩)
      change Within c.record (Lantern.Reference.ProduceInSlashing.extent c) (addr (c.record+d) + addr j)
      rw [← BitVec.ofNat_add]
      simp only [Within,addr,BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
  · exact goodOut he _

theorem safeTest (ha : admitted e m a) (he : Entry m a) (cur : Cursor m a p (z::rs)) :
    Safe e a (testPath e m a p z) ∧
      (testPath e m a p z).ops.length ≤ 64 + (if z.kind = 6 then 10*(z.first.length+z.second.length) else 0) := by
  have start : Safe e a (firstPath e p) := by simpa [Safe,firstPath] using goodIn (e := e) (cur.kind he)
  have next : Safe e a (secondPath e) := by simp [Safe,secondPath]
  unfold testPath
  rw [safeApp]
  by_cases hk : z.kind = 5
  · rw [ite_eq_left hk]
    refine ⟨⟨start,?_⟩,?_⟩
    · simp [Safe,propPath,goodIn (cur.proposer he hk),goodIn he.index]
    · unfold propPath
      split <;> simp only [Path.join,firstPath,List.length_append,List.length_cons,List.length_nil] <;> omega
  rw [ite_eq_right hk]
  by_cases six : z.kind = 6
  · rw [ite_eq_left six,ite_eq_left six,safeApp]
    refine ⟨⟨start,next,safeAtt ha he cur six⟩,?_⟩
    have bound : (calleeLog e m a p z).length ≤ 7*(z.first.length + z.second.length)+36 :=
      ProduceInSlashing.lengthBound (view e) m _ (cur.invoke he (Input.initial ..) six).1
    simp only [Path.join,firstPath,secondPath,attPath,callPath,List.length_append,List.length_cons,List.length_nil]
    omega
  rw [ite_eq_right six,ite_eq_right six]
  exact ⟨⟨start,next⟩,by change 7 ≤ 64+0;decide⟩

theorem safeScan (ha : admitted e m a) (he : Entry m a) (cur : Cursor m a p rs) :
    Safe e a (trace e m a p rs) ∧ (trace e m a p rs).ops.length ≤ 4 + cost rs := by
  induction rs generalizing p with
  | nil => simp [trace,Safe,zeroPath,cost]
  | cons z rs ih =>
    obtain ⟨safe,steps⟩ := safeTest ha he cur
    obtain ⟨next,tail⟩ := ih cur.next
    have more : Safe e a (advancePath e p) := by
      simpa [Safe,advancePath] using goodIn (e := e) (cur.size he)
    rw [trace,cost,safeApp]
    split
    · refine ⟨⟨safe,by simp [Safe,onePath]⟩,?_⟩
      simp only [Path.join,onePath,List.length_append,List.length_cons,List.length_nil];omega
    · rw [safeApp]
      refine ⟨⟨safe,more,next⟩,?_⟩
      simp only [Path.join,advancePath,List.length_append,List.length_cons,List.length_nil];omega

theorem safety (ha : admitted e m a) (he : Entry m a) :
    Safe e a (allPath e m a) ∧ (allPath e m a).ops.length ≤ budget a := by
  obtain ⟨safe,steps⟩ := safeScan ha he (Cursor.startAt he)
  rw [allPath,safeApp,safeApp]
  refine ⟨⟨?_,safe,?_⟩,?_⟩
  · simp [Safe,initPath,pushData,goodIn he.length]
    repeat (first | exact goodSlot ha _ _ (by decide) | constructor)
  · simp [Safe,finishPath,goodOut he]
    repeat (first | exact goodSlot ha _ _ (by decide) | constructor)
    simpa [slot] using goodSlot ha false 0 (by decide)
  · simp only [Path.join,initPath,finishPath,List.length_append,List.length_cons,List.length_nil,budget];omega

end Lantern.X86_64.ProduceSlashed
