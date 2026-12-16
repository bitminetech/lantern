import LanternReference.AncestorCall
import LanternProofs.X86_64.BuilderPaymentQuorum.Chunk
import LanternProofs.X86_64.SidecarFulu.Safety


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

structure Instance extends Contract.Env where
  link : Val

def machine : Lantern.Contract.Machine Args where
  Env := Instance
  Final := Cpu
  admissible p m a := ∃ g, Layout g p.toEnv a p.link ∧ Valid p.toEnv m a
  stack p := stack p.toEnv
  exec p := Exec p.toEnv
  returned p f := Returned p.toEnv f ∧ floatingState f = floatingState p.toEnv.cpu
  samePublic p q := SamePublic p.toEnv q.toEnv ∧ p.link = q.link

theorem equal : contract.Equal .x86_64 stepBound machine := by
  intro p m a he ha
  obtain ⟨g,h,v⟩ := ha

  obtain ⟨r,rd,ob,t,ok,chunk⟩ := execution h v he.2 he.1
  obtain ⟨cl,len⟩ := closesTrace ob
  generalize trace g p.toEnv a p.link r (outcome m a) = l at chunk cl len
  refine ⟨⟨t,project p.toEnv t l,l,chunk.run,cl,rfl⟩,?_⟩
  intro f run ex
  obtain ⟨tr,hw,hc,rfl⟩ := ex
  obtain ⟨rfl,rfl⟩ := closes_unique hw hc chunk.run cl

  refine ⟨⟨⟨ok.ok,?_⟩,?_,?_,fun q hq _ ns => ok.frame q ns hq,fun _ _ z => z.elim,
    fun _ => rfl,?_,?_,len,rfl⟩,ok.ret,ok.keep⟩
  · change HoldsU64 _ a.out (ref m a).toNat
    rw [result_fulu he.2 he.1]
    exact ok.held
  · intro q hq
    apply Or.inl
    change q ∈ dataBytes p.toEnv true (obs p.toEnv.cpu tr) at hq
    rw [chunk.writesEq] at hq
    exact safeOut he.2 hq
  · intro q hq
    apply Or.inl
    change q ∈ dataBytes p.toEnv false (obs p.toEnv.cpu tr) at hq
    rw [chunk.readsEq] at hq
    exact safeIn he.2 he.1 ob hq
  · intro name mem
    change name ∈ calls p.toEnv (obs p.toEnv.cpu tr) at mem
    rw [chunk.callsEq] at mem
    unfold names at mem
    split at mem
    · contradiction
    · exact mem
  · have eq : depth g = contract.stackBound .x86_64 m a := by
      rfl
    exact Nat.le_trans (BuilderPaymentQuorum.foldl_max_le
      (fun x : Cpu × Instr => (p.toEnv.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat)
      _ 0 (depth g) (Nat.zero_le _) chunk.bound) (Nat.le_of_eq eq)

end Lantern.Proofs.X86_64.SidecarFulu
