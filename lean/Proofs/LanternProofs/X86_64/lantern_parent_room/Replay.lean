import LanternProofs.ParentRoomMath
import LanternProofs.X86_64.lantern_parent_room.Pending

namespace Lantern.Proofs.X86_64.lantern_parent_room

open X86 Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ParentRoom Lantern.Models
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 4096
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false


open Lantern.Proofs.ParentRoom
variable {e : Env} {m : Memory} {a : Args} {s : Cpu}

def Framed (m : Memory) (a : Args) (after : Memory) :=
  ∀ q, ¬writable m a q → after q = m q

def stemRows (_ : Memory) (_ : Args) := depositsTrace ++ withdrawalsTrace ++ consolidationsTrace ++ buildersTrace ++ pendingTrace
def stemAccess (_ : Memory) (a : Args) := depositsAccess a ++ withdrawalsAccess a ++ consolidationsAccess a ++ buildersAccess a ++ pendingAccess a

theorem prepare (he : Entry m a) (ha : admitted e m a) :
    ∃ t, At e t 220 ∧ get t .rax = addr (Lantern.Reference.ParentRoom.ref m a) ∧
      Fragment a.preset e e.cpu t (stemRows m a) (stemAccess m a) := by
  obtain ⟨_,p0,v0,w0⟩ := doDeposits he ha
  obtain ⟨_,p1,v1,w1⟩ := doWithdrawals he ha p0 v0
  obtain ⟨_,p2,v2,w2⟩ := doConsolidations he ha p1 v1
  obtain ⟨_,p3,v3,w3⟩ := doBuilders he ha p2 v2
  obtain ⟨_,p4,v4,w4⟩ := doPending he ha p3 v3
  exact ⟨_,p4,v4,((((w0.append w1).append w2).append w3).append w4)⟩

def fullPath (e : Env) (m : Memory) (a : Args) :=
  path a.preset e (stemRows m a) ++ [(e.base+addr 220,retInst)]

def writes (_ : Args) : List DataAccess := []
def returnRead (e : Env) : DataAccess := ⟨false, get e.cpu .rsp, 8⟩

private structure Prefix (e : Env) (s : Cpu) (tr : List (Val × Instr)) (acs : List DataAccess) : Prop where
  walked : Run e.fetch e.cpu tr s
  accesses : accessList (observe e.cpu (tr.map Prod.snd)) = acs
  stack : ∀ event ∈ observe e.cpu (tr.map Prod.snd), event.1.regs.get .rsp = e.cpu.regs.get .rsp

private theorem advance {e : Env} {s t : Cpu} {tr : List (Val × Instr)}
    {acs ac : List DataAccess} {off : Nat} {i : Instr}
    {p : Preset} (hm : Match e p) (past : Prefix e s tr acs)
    (loaded : bytesLoaded (bytes p) e.base s.mem) (pc : s.rip = e.base + addr off)
    (instruction : instrAt p off = some i) (fits : off + i.len ≤ 221)
    (live : Live s) (stepped : step i s = t) (access : accessOf i s = ac)
    (sp : s.regs.get .rsp = e.cpu.regs.get .rsp) :
    Prefix e t (tr ++ [(e.base + addr off, i)]) (acs ++ ac) := by
  have single : Run e.fetch s [(e.base + addr off, i)] t := by
    rw [← pc, ← stepped]
    exact .step live (fetch hm loaded pc instruction fits) (.nil _)
  have observed : observe e.cpu ((tr ++ [(e.base + addr off, i)]).map Prod.snd) =
      observe e.cpu (tr.map Prod.snd) ++ [(s, i)] := by
    rw [List.map_append, observe_append, run_foldl_eq past.walked]
    rfl
  refine ⟨past.walked.append single, ?_, ?_⟩
  · rw [observed]
    simpa [accessList, List.flatMap_append, access] using past.accesses
  · intro event h
    rw [observed, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · exact past.stack _ h
    · exact sp

theorem returnSlotStack {e : Env} {p : Preset} (h : Match e p) {j : Nat} (hj : j < 8) :
    stack e (e.cpu.regs.get .rsp + addr j) := by
  unfold stack stackLow
  rw [h.bound]
  change (e.cpu.regs.get .rsp + addr j - (e.cpu.regs.get .rsp + 8 - 8)).toNat < 8
  rw [BitVec.add_sub_cancel, BitVec.add_comm, BitVec.add_sub_cancel,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact hj

def returnAddress (e : Env) : Val := e.cpu.mem.readSize .q (e.cpu.regs.get .rsp)

private theorem closesFromQuiet (xs tail : List (Val × Instr))
    (h : ∀ row ∈ xs, isReturn row.2 = false ∧ isCall row.2 = false) :
    closes 0 (xs ++ tail) = closes 0 tail := by
  induction xs with
  | nil => rfl
  | cons head xs ih =>
    have control := h head List.mem_cons_self
    rw [List.cons_append, closes, control.1, control.2]
    exact ih (fun row hr => h row (List.mem_cons_of_mem _ hr))

structure Completed (e : Env) (m : Memory) (a : Args) where
  beforeReturn : Cpu
  final : Cpu
  walked : Run e.fetch e.cpu (fullPath e m a) final
  closes : Lantern.Proofs.X86_64.Contract.closes 0 (fullPath e m a) = true
  noCall : ∀ row ∈ fullPath e m a, isCall row.2 = false
  rawAccesses : accessList (observe e.cpu ((fullPath e m a).map Prod.snd)) =
    stemAccess m a ++ writes a ++ [returnRead e]
  stackAtStep : ∀ obs ∈ observe e.cpu ((fullPath e m a).map Prod.snd), get obs.1 .rsp = get e.cpu .rsp
  stackBeforeReturn : get beforeReturn .rsp = get e.cpu .rsp
  returnSlot : beforeReturn.mem.readSize .q (get beforeReturn .rsp) = returnAddress e

  outcome : result m a (get final .rax).toNat final.mem.read
  frame : Framed m a final.mem.read
  abi : machine.returned e final

theorem execute (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Nonempty (Completed e m a) := by
  obtain ⟨before,pos,ep,pre⟩ := prepare he ha
  have P := pos.frame
  have statusPath : Prefix e before (path a.preset e (stemRows m a)) (stemAccess m a) :=
    ⟨pre.walk,pre.access,pre.sp⟩
  have beforeSP : get before .rsp = get e.cpu .rsp := P.regs _ (Or.inr (Or.inl rfl))
  have changed : bytesLoaded (bytes a.preset) e.base before.mem := by rw [P.memory];exact ha.1.loaded ▸ ha.2.loaded
  have statusPC := pos.pc
  have slotUnchanged : before.mem.readSize .q (get before .rsp) = returnAddress e := by
    rw [beforeSP,P.memory]
    rfl
  let final := {put before .rsp (get before .rsp + 8) with rip := returnAddress e}
  have last : step retInst before = final :=
    returnStep before (show Live before from P.live) (returnAddress e) slotUnchanged ha.2.returnCanonical
  have eventLast : accessOf retInst before = [returnRead e] := by
    change [DataAccess.mk false (get before .rsp) 8] = _
    rw [beforeSP]
    rfl
  have total := advance ha.1 statusPath changed statusPC (show instrAt a.preset 220 = some retInst from rfl)
    (by decide) (show Live before from P.live) last eventLast beforeSP

  have done : Prefix e final (fullPath e m a) (stemAccess m a ++ writes a ++ [returnRead e]) := by
    simpa only [fullPath,writes,List.append_nil] using total
  have status : (get final .rax).toNat = ref m a := by
    change (get (put before .rsp (get before .rsp+8)) .rax).toNat = _
    rw [readPutOther _ _ _ _ (by decide),ep]
    unfold ref
    split <;> rfl
  have mem : final.mem.read = m := by
    change before.mem.read = m
    rw [P.memory]
    exact funext ha.2.memory
  have closed : closes 0 (fullPath e m a) = true := by
    rw [fullPath, closesFromQuiet _ _ pre.control]
    rfl
  have noCall : ∀ row ∈ fullPath e m a, isCall row.2 = false := by
    intro row mem
    rcases List.mem_append.mp mem with h | h
    · exact (pre.control _ h).2
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      subst row; rfl
  refine ⟨⟨before, final, done.walked, closed, noCall, done.accesses, done.stack, beforeSP, slotUnchanged, ⟨status,mem⟩,fun q _ => congrFun mem q,
    ⟨⟨rfl, ?_, ?_, P.direction.trans ha.2.direction⟩, P.float⟩⟩⟩
  · change get (put before .rsp (get before .rsp+8)) .rsp = _
    rw [readPutSame, beforeSP]
  · intro g hg
    have different : g ≠ .rsp := by
      intro eq
      simp [eq, sysvCalleeSaved] at hg
    change get (put before .rsp (get before .rsp+8)) g = _
    rw [readPutOther _ _ _ _ different]
    exact P.regs _ (Or.inr (Or.inr (Or.inr hg)))

end Lantern.Proofs.X86_64.lantern_parent_room
