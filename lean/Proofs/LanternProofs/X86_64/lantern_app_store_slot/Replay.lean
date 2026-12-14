import LanternProofs.X86_64.lantern_app_store_slot.Body

namespace Lantern.Proofs.X86_64.lantern_app_store_slot

open X86 Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.AppStoreSlot
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def fullPath (e : Env) (m : Memory) (a : Args) := path e (bodyRows m a ++ [67, 70, 72])
def writes (a : Args) : List DataAccess := [⟨true, addr a.out, 8⟩]
def returnRead (e : Env) : DataAccess := ⟨false, get e.cpu .rsp, 8⟩

private structure Prefix (e : Env) (s : Cpu) (tr : List (Val × Instr)) (acs : List DataAccess) : Prop where
  walked : Run e.fetch e.cpu tr s
  accesses : accessList (observe e.cpu (tr.map Prod.snd)) = acs
  stack : ∀ event ∈ observe e.cpu (tr.map Prod.snd), event.1.regs.get .rsp = e.cpu.regs.get .rsp

private theorem advance {e : Env} {s t : Cpu} {tr : List (Val × Instr)}
    {acs ac : List DataAccess} {off : Nat} {i : Instr}
    (hm : Match e) (past : Prefix e s tr acs)
    (loaded : bytesLoaded bytes e.base s.mem) (pc : s.rip = e.base + addr off)
    (instruction : instrAt off = some i) (fits : off + i.len ≤ bytes.size)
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

theorem returnSlotStack {e : Env} (h : Match e) {j : Nat} (hj : j < 8) :
    stack e (e.cpu.regs.get .rsp + addr j) := by
  unfold stack stackLow
  rw [h.bound]
  change (e.cpu.regs.get .rsp + addr j - (e.cpu.regs.get .rsp + 8 - 8)).toNat < 8
  rw [BitVec.add_sub_cancel, BitVec.add_comm, BitVec.add_sub_cancel,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact hj

private theorem readN_congr (m m' : Mem) (p : Val) (n : Nat)
    (h : ∀ j < n, m.read (p + addr j) = m'.read (p + addr j)) :
    m.readN p n = m'.readN p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    simp only [Mem.readN]
    have hp : m.read p = m'.read p := by simpa using h 0 (by omega)
    rw [hp, ih (p + 1)]
    intro j hj
    rw [BitVec.add_assoc, ← show addr 1 = (1 : Val) by rfl, ← BitVec.ofNat_add]
    exact h (1 + j) (by omega)

private theorem storeLoaded {e : Env} {m : Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a)
    (h : bytesLoaded bytes e.base e.cpu.mem) (v : Val) :
    bytesLoaded bytes e.base (e.cpu.mem.writeSize .q (addr a.out) v) := by
  refine ⟨h.1, fun k => ⟨(h.2 k).1, ?_⟩⟩
  rw [writeSize_q_unchanged _ _ _ he.outFits]
  · exact (h.2 k).2
  · intro bad
    apply ha.2.dataApart _ bad
    unfold code
    rw [ha.1.text]
    have hi := k.isLt
    simp only [BitVec.add_comm e.base, BitVec.add_sub_cancel]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by change k.val < 73 at hi; omega)]
    exact hi

def returnAddress (e : Env) : Val := e.cpu.mem.readSize .q (e.cpu.regs.get .rsp)

private theorem storeKeepsReturn {e : Env} {m : Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a) (v : Val) :
    (e.cpu.mem.writeSize .q (addr a.out) v).readSize .q (e.cpu.regs.get .rsp) = returnAddress e := by
  apply readN_congr
  intro k hk
  apply writeSize_q_unchanged _ _ _ he.outFits
  exact (ha.2.stackApart _ (returnSlotStack ha.1 hk)).2.2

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
    bodyAccess m a ++ writes a ++ [returnRead e]
  stackAtStep : ∀ obs ∈ observe e.cpu ((fullPath e m a).map Prod.snd), get obs.1 .rsp = get e.cpu .rsp
  stackBeforeReturn : get beforeReturn .rsp = get e.cpu .rsp
  returnSlot : beforeReturn.mem.readSize .q (get beforeReturn .rsp) = returnAddress e
  after : final.mem = e.cpu.mem.writeSize .q (addr a.out) (addr (slot m a))
  status : get final .rax = 0
  abi : machine.returned e final

theorem execute (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Nonempty (Completed e m a) := by
  obtain ⟨s, pos, value, part⟩ := executeBody e m a he ha
  have period : Prefix e s (path e (bodyRows m a)) (bodyAccess m a) :=
    ⟨part.walk, part.access, part.sp⟩
  have ready : bytesLoaded bytes e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
  have changed := storeLoaded ha he ready (addr (slot m a))
  have ptr : get s .rsi = addr a.out := (pos.frame.regs _ (Or.inl rfl)).trans (ha.2.argValues 1 (by simp [argsList]))
  have sp : get s .rsp = get e.cpu .rsp := pos.frame.regs _ (Or.inr (Or.inl rfl))
  let stored := next {s with mem := e.cpu.mem.writeSize .q (addr a.out) (addr (slot m a))} 3
  have first : step publish s = stored := by
    rw [publishStep _ pos.frame.live, pos.frame.memory, ptr, value]
  have observed : accessOf publish s = writes a := by
    simp only [accessOf, dataAccesses, publish, operandAccess, Ea.addr, Ea.offset, BitVec.add_zero, Option.getD_some,
      List.append_nil, List.nil_append, Bool.false_eq_true, ite_false,
      show (0 : Word) = 0#64 by rfl, BitVec.add_zero]
    exact congrArg (fun p => [DataAccess.mk true p 8]) ptr
  have storePath := advance ha.1 period (pos.frame.memory.symm ▸ ready) pos.pc
    (show instrAt 67 = some publish from rfl) (by decide) pos.frame.live first observed sp
  have storePC : stored.rip = e.base + addr 70 := nextRip pos.pc 3
  let before := xorZero stored .rax
  have statusStep : step (zero .rax) stored = before := zeroStep _ _ pos.frame.live
  have statusPath := advance ha.1 storePath changed storePC
    (show instrAt 70 = some (zero .rax) from rfl) (by decide) pos.frame.live statusStep
    (show accessOf (zero .rax) stored = [] from rfl) sp
  have statusPC : before.rip = e.base + addr 72 := nextRip storePC 2
  have beforeSP : get before .rsp = get e.cpu .rsp := sp
  have slotUnchanged : before.mem.readSize .q (get before .rsp) = returnAddress e := by
    change (e.cpu.mem.writeSize .q (addr a.out) (addr (slot m a))).readSize .q (get s .rsp) = _
    rw [sp]
    exact storeKeepsReturn ha he _
  let final := {put before .rsp (get before .rsp + 8) with rip := returnAddress e}
  have last : step retInst before = final :=
    returnStep before (show Live before from pos.frame.live) (returnAddress e) slotUnchanged ha.2.returnCanonical
  have eventLast : accessOf retInst before = [returnRead e] := by
    change [DataAccess.mk false (get before .rsp) 8] = _
    rw [beforeSP]
    rfl
  have total := advance ha.1 statusPath changed statusPC (show instrAt 72 = some retInst from rfl)
    (by decide) (show Live before from pos.frame.live) last eventLast beforeSP
  have done : Prefix e final (fullPath e m a) (bodyAccess m a ++ writes a ++ [returnRead e]) := by
    simpa only [fullPath, path, List.map_append, List.map_cons, List.map_nil, List.append_nil, List.append_assoc,
      List.singleton_append, List.cons_append, List.nil_append, show (instrAt 67).getD retInst = publish from rfl,
      show (instrAt 70).getD retInst = zero .rax from rfl,
      show (instrAt 72).getD retInst = retInst from rfl] using total
  have zeroStatus : get final .rax = 0 := by
    change get (put before .rsp (get before .rsp+8)) .rax = 0
    rw [readPutOther _ _ _ _ (by decide)]
    exact (show get (put stored .rax 0) .rax = 0 from readPutSame stored .rax 0)
  have splitPath : fullPath e m a = path e (bodyRows m a) ++ path e [67,70,72] := by
    simp [fullPath, path]
  have closed : closes 0 (fullPath e m a) = true := by
    rw [splitPath, closesFromQuiet _ _ part.control]
    rfl
  have noCall : ∀ row ∈ fullPath e m a, isCall row.2 = false := by
    rw [splitPath]
    intro row mem
    rcases List.mem_append.mp mem with h | h
    · exact (part.control _ h).2
    · simp only [path, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl <;> rfl
  refine ⟨⟨before, final, done.walked, closed, noCall, done.accesses, done.stack, beforeSP, slotUnchanged, rfl, zeroStatus,
    ⟨⟨rfl, ?_, ?_, pos.frame.direction.trans ha.2.direction⟩, pos.frame.float⟩⟩⟩
  · change get (put before .rsp (get before .rsp+8)) .rsp = _
    rw [readPutSame, beforeSP]
  · intro g hg
    have different : g ≠ .rsp := by
      intro eq
      simp [eq, sysvCalleeSaved] at hg
    have differentStatus : g ≠ .rax := by
      intro eq
      simp [eq, sysvCalleeSaved] at hg
    change get (put before .rsp (get before .rsp+8)) g = _
    rw [readPutOther _ _ _ _ different]
    change get (put stored .rax 0) g = _
    rw [readPutOther _ _ _ _ differentStatus]
    exact pos.frame.regs _ (Or.inr (Or.inr hg))

end Lantern.Proofs.X86_64.lantern_app_store_slot
