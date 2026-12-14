import LanternProofs.X86_64.lantern_node_pending.Points

namespace Lantern.Proofs.X86_64.lantern_node_pending

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NodePending
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 4096
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

def tested (f : Fork) (k : Kind) : List Encoded := [compareEntry k, branchEntry f k]

def scan (f : Fork) (n : Nat) : List Kind → List Encoded
  | [] => []
  | k :: ks => tested f k ++ (if n = k.number then [] else scan f n ks)

def scanTarget (f : Fork) (n : Nat) (ks : List Kind) : Nat :=
  match ks.find? (fun k => n == k.number) with
  | some k => caseOffset f k
  | none => absentOffset f

def locate (e : Env) (ins : List Encoded) : List (Val × Instr) :=
  ins.map fun i => (e.base + addr i.offset, i.instr)

def kindReads (a : Args) : List DataAccess :=
  if active a.fork then [⟨false, addr a.kind, 8⟩] else []

def prefixOps (m : Memory) (a : Args) : List Encoded :=
  if active a.fork then kindEntry :: scan a.fork (u64At m a.kind) (kinds a.fork) else []

def routeOffset (m : Memory) (a : Args) : Nat :=
  match selected m a with
  | none => absentOffset a.fork
  | some k => caseOffset a.fork k

theorem findKind (f : Fork) (n : Nat) :
    (kinds f).find? (fun k => n == k.number) = select f n := by
  by_cases h : 4 < n
  · rw [select_above f n h]
    have h0 : n ≠ 0 := by omega
    have h1 : n ≠ 1 := by omega
    have h2 : n ≠ 2 := by omega
    have h3 : n ≠ 3 := by omega
    have h4 : n ≠ 4 := by omega
    cases f <;> simp [kinds, available, Kind.since, forkToEthLib, Kind.number, h0, h1, h2, h3, h4]
  · have h' : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
    rcases h' with rfl | rfl | rfl | rfl | rfl <;> cases f <;> decide

theorem inactiveSelected (f : Fork) (n : Nat) (h : active f = false) : select f n = none := by
  rw [← findKind]
  have empty : kinds f = [] := by cases f <;> (first | contradiction | decide)
  rw [empty]
  rfl

inductive Chain (f : Fork) : Nat → List Kind → Prop
  | done : Chain f (absentOffset f) []
  | more (k : Kind) (ks : List Kind) (hk : available f k = true)
      (tail : Chain f (branchOffset k.number + 2) ks) :
      Chain f (compareOffset k.number) (k :: ks)

theorem realChain (f : Fork) (h : active f = true) : Chain f 3 (kinds f) := by
  cases f <;> try contradiction
  · exact .more .deposits _ rfl (.more .partialWithdrawals _ rfl (.more .consolidations _ rfl .done))
  · exact .more .deposits _ rfl (.more .partialWithdrawals _ rfl (.more .consolidations _ rfl .done))
  · exact .more .deposits _ rfl (.more .partialWithdrawals _ rfl (.more .consolidations _ rfl
      (.more .builderPayments _ rfl (.more .builderWithdrawals _ rfl .done))))

theorem kindReg (ha : admitted e m a) : e.cpu.regs.get .rsi = addr a.kind :=
  ha.2.argValues 1 (by change 1 < 3; decide)

theorem stateReg (ha : admitted e m a) : e.cpu.regs.get .rdi = addr a.state :=
  ha.2.argValues 0 (by change 0 < 3; decide)

theorem outReg (ha : admitted e m a) : e.cpu.regs.get .rdx = addr a.out :=
  ha.2.argValues 2 (by change 2 < 3; decide)

private theorem readKindStep (s : Cpu) (h : Live s) :
    step kindLoad s = put s .rsi (s.mem.readSize .q (s.regs.get .rsi)) 3 := by
  have hs : s.stopped = false := by simp [Cpu.stopped, h]
  simp [step, hs, kindLoad, put, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Ea.addr, Ea.offset]

private theorem readKindAccess (s : Cpu) :
    accessOf kindLoad s = [⟨false, s.regs.get .rsi, 8⟩] := by
  simp [accessOf, kindLoad, dataAccesses, operandAccess, Ea.addr, Ea.offset]

structure ScanPoint (e : Env) (m : Memory) (a : Args) (off : Nat)
    (tr : List (Val × Instr)) (acs : List DataAccess) where
  pt : Point e a off tr acs
  kind : pt.state.regs.get .rsi = addr (u64At m a.kind)
  mem : pt.state.mem = e.cpu.mem

def startDispatch (he : Entry m a) (ha : admitted e m a) (activeFork : active a.fork = true) :
    ScanPoint e m a 3 (locate e [kindEntry]) (kindReads a) := by
  let p := enter ha
  have source : p.state.regs.get .rsi = addr a.kind := kindReg ha
  have read : p.state.mem.readSize .q (addr a.kind) = addr (u64At m a.kind) :=
    readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory he.kindFits
  have hs : step kindLoad p.state = put p.state .rsi (addr (u64At m a.kind)) kindLoad.len := by
    rw [readKindStep _ p.frame.live, source, read]
    rfl
  have hd : accessOf kindLoad p.state = kindReads a := by
    rw [readKindAccess, source]
    simp [kindReads, activeFork]
  exact ⟨putPoint ha.1 p kindLoad (kindAt a.preset a.fork activeFork) .rsi _
    (Or.inr (Or.inr (Or.inl rfl))) hs hd, putSame _ _ _ _, rfl⟩

theorem fallThrough {e : Env} {m : Memory} {a : Args} {off : Nat} {ks : List Kind}
    (h : Match e a) (chain : Chain a.fork off ks) {tr : List (Val × Instr)} {d : List DataAccess}
    (p : ScanPoint e m a off tr d) :
    Nonempty (ScanPoint e m a (scanTarget a.fork (u64At m a.kind) ks)
      (tr ++ locate e (scan a.fork (u64At m a.kind) ks)) d) := by
  induction chain generalizing tr with
  | done =>
    simpa [scanTarget, scan, locate] using (show Nonempty (ScanPoint e m a _ tr d) from ⟨p⟩)
  | @more k rest hk tail ih =>
    let c := cmpPoint h p.pt hk
    have zf : c.state.flags.zf = (u64At m a.kind == k.number) := by
      change (compareState p.pt.state k.number).flags.zf = _
      rw [compareZF, p.kind]
      have hn := u64At_lt m a.kind
      have hkfit : k.number < 2 ^ 64 := by cases k <;> decide
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq]
      constructor
      · intro he
        have eq := congrArg BitVec.toNat he
        simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hkfit] using eq
      · intro eq
        rw [eq]
    by_cases hknum : u64At m a.kind = k.number
    · let b := branchPoint h c hk true (by simpa [hknum, beq_eq_false_iff_ne] using zf)
      have branch : b.state.regs.get .rsi = addr (u64At m a.kind) := by
        change (compareState p.pt.state k.number).regs.get .rsi = _
        cases k <;> exact p.kind
      have mem : b.state.mem = e.cpu.mem := by
        change (compareState p.pt.state k.number).mem = _
        cases k <;> exact p.mem
      have next : Nonempty (ScanPoint e m a (caseOffset a.fork k) _ d) := ⟨⟨b, branch, mem⟩⟩
      simpa [scanTarget, scan, locate, tested, hknum, compareEntry, branchEntry,
        List.append_assoc] using next
    · have notMatch : (u64At m a.kind == k.number) = false := by
        cases b : (u64At m a.kind == k.number)
        · rfl
        · exact (hknum (beq_iff_eq.mp b)).elim
      let b := branchPoint h c hk false (zf.trans notMatch)
      have branch : b.state.regs.get .rsi = addr (u64At m a.kind) := by
        change (compareState p.pt.state k.number).regs.get .rsi = _
        cases k <;> exact p.kind
      have mem : b.state.mem = e.cpu.mem := by
        change (compareState p.pt.state k.number).mem = _
        cases k <;> exact p.mem
      have next := ih ⟨b, branch, mem⟩
      simpa [scanTarget, scan, locate, tested, hknum, notMatch, compareEntry, branchEntry,
        List.append_assoc, List.map_append] using next

structure Dispatch (e : Env) (m : Memory) (a : Args) where
  pt : Point e a (routeOffset m a) (locate e (prefixOps m a)) (kindReads a)
  memory : pt.state.mem = e.cpu.mem

theorem dispatch (he : Entry m a) (ha : admitted e m a) : Nonempty (Dispatch e m a) := by
  cases bit : active a.fork with
  | false =>
    have hn : selected m a = none := inactiveSelected a.fork _ bit
    have hoff : absentOffset a.fork = 0 := by simp [absentOffset, bit]
    have eq : 0 = routeOffset m a := by simp [routeOffset, hn, hoff]
    exact ⟨⟨(enter ha).reindex eq (by simp [prefixOps, bit, locate])
      (by simp [kindReads, bit]), rfl⟩⟩
  | true =>
    obtain ⟨p⟩ := fallThrough ha.1 (realChain a.fork bit) (startDispatch he ha bit)
    have eq : scanTarget a.fork (u64At m a.kind) (kinds a.fork) = routeOffset m a := by
      unfold scanTarget routeOffset selected
      rw [findKind]
      cases select a.fork (u64At m a.kind) <;> rfl
    have tr : locate e [kindEntry] ++ locate e (scan a.fork (u64At m a.kind) (kinds a.fork)) =
      locate e (prefixOps m a) := by
      simp [prefixOps, locate, bit, List.map_append]
    exact ⟨⟨p.pt.reindex eq tr rfl, p.mem⟩⟩

end Lantern.Proofs.X86_64.lantern_node_pending
