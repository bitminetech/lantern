import LanternProofs.RISCV64.lantern_node_pending.Layout

namespace Lantern.Proofs.RISCV64.lantern_node_pending

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodePending
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

def kindAccess (a : Args) : List DataAccess := [⟨false, addr a.kind, 8⟩]

def scans (e : Env) (n : Nat) : List Kind → List Event
  | [] => []
  | k :: tail => [row e (testOffset k), row e (testOffset k + 2)] ++
      if n = k.number then [] else scans e n tail

def prefixEvents (e : Env) (m : Lantern.Reference.Memory) (a : Args) : List Event :=
  if active a.fork then [row e 0 (kindAccess a), row e 2] ++
    (if u64At m a.kind = 0 then [] else scans e (u64At m a.kind) ((kinds a.fork).drop 1))
  else []

def scanTarget (p : Preset) (f : Fork) (n : Nat) (ks : List Kind) : Nat :=
  match ks.find? (fun k => n == k.number) with
  | none => absentOffset f
  | some k => caseOffset p f k

def route (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  match selected m a with
  | none => absentOffset a.fork
  | some k => caseOffset a.preset a.fork k

structure Dispatch (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (tr : List Event) where
  pt : Point e a i tr
  mem : pt.atPC.cpu.mem = e.cpu.mem
  stateArg : pt.atPC.cpu.reg 10 = addr a.state

structure Tested (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (tr : List Event)
    extends Dispatch e m a i tr where
  kind : pt.atPC.cpu.reg 11 = addr (u64At m a.kind)

def Dispatch.reindex (p : Dispatch e m a i tr) (hi : i = j) (ht : tr = tr') :
    Dispatch e m a j tr' := hi ▸ ht ▸ p

def Tested.reindex (p : Tested e m a i tr) (hi : i = j) (ht : tr = tr') :
    Tested e m a j tr' := hi ▸ ht ▸ p

theorem readValue (ha : admitted e m a) {n : Nat} (fit : Fits n 8) :
    read64Mem e.cpu.mem (addr n) = addr (u64At m n) := by
  apply BitVec.eq_of_toNat_eq
  have hm : e.cpu.mem = m := funext ha.2.memory
  rw [hm, read64Mem_eq_u64At _ _ fit, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Lantern.Reference.SaturatingSub.u64At_lt _ _)]

theorem wordTest (m : Lantern.Reference.Memory) (a : Args) (k : Kind) :
    addr (u64At m a.kind) = addr k.number ↔ u64At m a.kind = k.number := by
  have hn := Lantern.Reference.SaturatingSub.u64At_lt m a.kind
  have hk : k.number < 2 ^ 64 := by cases k <;> decide
  constructor
  · intro h
    have hh := congrArg BitVec.toNat h
    simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hk] using hh
  · intro h
    rw [h]

theorem loadKind (ha : admitted e m a) (he : Entry m a) (h : active a.fork = true)
    (p : Point e a 0 []) (hc : p.atPC.cpu = e.cpu) :
    Nonempty (Tested e m a 2 [row e 0 (kindAccess a)]) := by
  have arg₁ : p.atPC.cpu.reg 11 = addr a.kind := by rw [hc]; exact ha.2.argRegs 1 (by change 1 < 3; decide)
  have arg₀ : p.atPC.cpu.reg 10 = addr a.state := by rw [hc]; exact ha.2.argRegs 0 (by change 0 < 3; decide)
  obtain ⟨fits, code⟩ := kindAt a.preset a.fork h
  obtain ⟨ram, aligned, perm⟩ := readKind he ha
  have retired := step_kind a.preset a.fork p.atPC.sail p.atPC.cpu e.base 0 fits (by decide) code
    p.atPC.board p.atPC.agrees p.atPC.code (readImage ha) p.atPC.pc
    (arg₁.symm ▸ ram) (arg₁.symm ▸ aligned) (arg₁.symm ▸ perm)
  have cv : read64Mem p.atPC.cpu.mem (p.atPC.cpu.reg 11) = addr (u64At m a.kind) := by
    rw [arg₁, hc]
    exact readValue ha he.kindFits
  obtain ⟨q, hq⟩ := p.put kindLoad rfl retired
    (by change cpuPut (cpuAdvance p.atPC.cpu 2) 11 (read64Mem p.atPC.cpu.mem (p.atPC.cpu.reg 11)) = _;
        rw [cv]) (by decide : clobbered 11)
    (by change [(⟨false, p.atPC.cpu.reg 11, 8⟩ : DataAccess)] = kindAccess a; rw [arg₁]; rfl)
  have mem : q.atPC.cpu.mem = e.cpu.mem := by rw [hq, cpuPut_mem, cpuAdvance_mem, hc]
  have state : q.atPC.cpu.reg 10 = addr a.state := by
    rw [hq, putOther _ _ _ _ _ (by decide), arg₀]
  have kind : q.atPC.cpu.reg 11 = addr (u64At m a.kind) := by
    rw [hq, putSelf _ _ _ _ (by decide)]
  exact ⟨⟨⟨q, mem, state⟩, kind⟩⟩

theorem zeroTest (ha : admitted e m a) (h : active a.fork = true) (p : Tested e m a 2 tr) :
    Nonempty (Tested e m a
      (if u64At m a.kind = 0 then caseOffset a.preset a.fork .deposits else 4)
      (tr ++ [row e 2])) := by
  let j := caseOffset a.preset a.fork .deposits
  let d := BitVec.ofNat 8 ((j - 2) / 2)
  obtain ⟨code, disp, even⟩ := zeroAt a.preset a.fork h
  have he : (((d +++ 0#1).signExtend 13).signExtend 64).toNat % 2 = 0 := by rw [disp]; exact even
  have retired := step_zero a.preset a.fork p.pt.atPC.sail p.pt.atPC.cpu e.base 2
    code.size code.aligned _ rfl code.short d (code.decode _ p.pt.atPC.board) he
    p.pt.atPC.board p.pt.atPC.agrees p.pt.atPC.code (readImage ha) p.pt.atPC.pc
  have hx (p : Preset) (f : Fork) :
      ((BitVec.ofNat 8 ((caseOffset p f .deposits - 2) / 2) +++ 0#1).signExtend 64) =
        addr (caseOffset p f .deposits - 2) := by cases p <;> cases f <;> decide
  have hd : (d +++ 0#1).signExtend 64 = addr (j - 2) := hx a.preset a.fork
  have yes := pcForward p.pt (j := j) (forwardBranch a.preset a.fork .deposits h)
  have no := addrAdvance p.pt.atPC.pc 2
  have hk : p.pt.atPC.cpu.reg 11 = 0 ↔ u64At m a.kind = 0 := by
    rw [p.kind]; exact wordTest m a .deposits
  have shape : cpuStep p.pt.atPC.cpu (zeroBranch d) =
      {p.pt.atPC.cpu with pc := e.base + addr (if u64At m a.kind = 0 then j else 4)} := by
    change {p.pt.atPC.cpu with pc := if p.pt.atPC.cpu.reg 11 = 0
      then p.pt.atPC.cpu.pc + (d +++ 0#1).signExtend 64 else (cpuAdvance p.pt.atPC.cpu 2).pc} = _
    simp only [hk, hd, yes, no]
    split <;> rfl
  obtain ⟨q, hq⟩ := p.pt.jumpTo (zeroBranch d) rfl retired shape rfl
  exact ⟨⟨⟨q, by rw [hq]; exact p.mem, by rw [hq]; exact p.stateArg⟩,
    by rw [hq]; exact p.kind⟩⟩

theorem compareTest (ha : admitted e m a) (h : available a.fork k = true) (nz : k ≠ .deposits)
    (p : Tested e m a (testOffset k) tr) :
    Nonempty (Tested e m a (if u64At m a.kind = k.number then caseOffset a.preset a.fork k else testOffset k + 6)
      (tr ++ [row e (testOffset k), row e (testOffset k + 2)])) := by
  let i := testOffset k
  let j := caseOffset a.preset a.fork k
  let d := BitVec.ofNat 13 (j - (i + 2))
  obtain ⟨cmp, code, disp, even⟩ := testAt a.preset a.fork k h nz
  obtain ⟨q, hq⟩ := liAt ha p.pt cmp (by decide : clobbered 5)
  have k1 : q.atPC.cpu.reg 11 = addr (u64At m a.kind) := by
    rw [hq, putOther _ _ _ _ _ (by decide), p.kind]
  have k2 : q.atPC.cpu.reg 5 = addr k.number := by
    rw [hq, putSelf _ _ _ _ (by decide)]
    cases k <;> decide
  have ret := step_equal a.preset a.fork q.atPC.sail q.atPC.cpu e.base (i + 2)
    code.size code.aligned _ rfl code.full d (code.decode _ q.atPC.board) even
    q.atPC.board q.atPC.agrees q.atPC.code (readImage ha) q.atPC.pc
  have dd : d.signExtend 64 = addr (j - (i + 2)) := disp
  have yes : q.atPC.cpu.pc + addr (j - (i + 2)) = e.base + addr j :=
    pcForward q (j := j) (forwardBranch a.preset a.fork k h)
  have no := addrAdvance q.atPC.pc 4
  have shape : cpuStep q.atPC.cpu (equalBranch d) =
      {q.atPC.cpu with pc := e.base + addr (if u64At m a.kind = k.number then j else i + 6)} := by
    change {q.atPC.cpu with pc := if q.atPC.cpu.reg 11 = q.atPC.cpu.reg 5
      then q.atPC.cpu.pc + d.signExtend 64 else (cpuAdvance q.atPC.cpu 4).pc} = _
    simp only [k1, k2, wordTest, dd, yes, no, Nat.add_assoc]
    split <;> rfl
  obtain ⟨r, hr⟩ := q.jumpTo (equalBranch d) rfl ret shape rfl
  let s : Point e a _ (tr ++ [row e i, row e (i + 2)]) :=
    r.reindex rfl (by simp only [i, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append])
  have mem : s.atPC.cpu.mem = e.cpu.mem := by
    rw [Point.reindexCPU, hr, hq, cpuPut_mem, cpuAdvance_mem]
    exact p.mem
  have state : s.atPC.cpu.reg 10 = addr a.state := by
    rw [Point.reindexCPU, hr]
    change q.atPC.cpu.reg 10 = _
    rw [hq, putOther _ _ _ _ _ (by decide)]
    exact p.stateArg
  have kind : s.atPC.cpu.reg 11 = addr (u64At m a.kind) := by
    rw [Point.reindexCPU, hr]
    exact k1
  exact ⟨⟨⟨s, mem, state⟩, kind⟩⟩

inductive Chain (f : Fork) : Nat → List Kind → Prop
  | done : Chain f (absentOffset f) []
  | more (k : Kind) (ks : List Kind) (hk : available f k = true) (nz : k ≠ .deposits)
      (tail : Chain f (testOffset k + 6) ks) : Chain f (testOffset k) (k :: ks)

theorem realChain (f : Fork) (h : active f = true) : Chain f 4 ((kinds f).drop 1) := by
  cases f <;> try contradiction
  · exact .more .partialWithdrawals _ rfl (by decide) (.more .consolidations _ rfl (by decide) .done)
  · exact .more .partialWithdrawals _ rfl (by decide) (.more .consolidations _ rfl (by decide) .done)
  · exact .more .partialWithdrawals _ rfl (by decide) (.more .consolidations _ rfl (by decide)
      (.more .builderPayments _ rfl (by decide) (.more .builderWithdrawals _ rfl (by decide) .done)))

theorem runChain (ha : admitted e m a) (chain : Chain a.fork i ks) (p : Tested e m a i tr) :
    Nonempty (Tested e m a (scanTarget a.preset a.fork (u64At m a.kind) ks)
      (tr ++ scans e (u64At m a.kind) ks)) := by
  induction chain generalizing tr with
  | done => simpa only [scanTarget, scans, List.find?_nil, List.append_nil] using (show Nonempty (Tested e m a _ tr) from ⟨p⟩)
  | @more k tail hav hn chain ih =>
    obtain ⟨q⟩ := compareTest ha hav hn p
    by_cases h : u64At m a.kind = k.number
    · exact ⟨q.reindex (by simp [scanTarget, h]) (by simp only [scans, h, ite_true, List.append_nil])⟩
    · have w : (u64At m a.kind == k.number) = false := beq_false_of_ne h
      obtain ⟨r⟩ := ih (q.reindex (by simp only [h, ite_false]) rfl)
      exact ⟨r.reindex (by simp only [scanTarget, List.find?_cons, w, Bool.false_eq_true, ite_false])
        (by simp only [scans, h, ite_false, List.append_assoc])⟩

theorem absentInactive (f : Fork) (h : active f = false) :
    kinds f = [] ∧ absentOffset f = 0 := by
  cases f <;> (first | contradiction | decide)

theorem activeFirst (f : Fork) (h : active f = true) :
    kinds f = .deposits :: (kinds f).drop 1 := by
  cases f <;> (first | contradiction | decide)

theorem dispatch (ha : admitted e m a) (he : Entry m a) :
    Nonempty (Dispatch e m a (route m a) (prefixEvents e m a)) := by
  obtain ⟨p, hp⟩ := start ha
  cases h : active a.fork
  · obtain ⟨k0, off0⟩ := absentInactive a.fork h
    have sn : selected m a = none := by rw [selected, ← findKind, k0]; rfl
    have sa : p.atPC.cpu.reg 10 = addr a.state := by rw [hp]; exact ha.2.argRegs 0 (by change 0 < 3; decide)
    let q : Dispatch e m a 0 [] := ⟨p, congrArg CPU.mem hp, sa⟩
    exact ⟨q.reindex (by simp only [route, sn, off0]) (by simp only [prefixEvents, h, Bool.false_eq_true, ite_false])⟩
  · obtain ⟨q⟩ := loadKind ha he h p hp
    obtain ⟨r⟩ := zeroTest ha h q
    by_cases hz : u64At m a.kind = 0
    · have sn : selected m a = some .deposits := by
        rw [selected, hz]
        change (if active a.fork then _ else _) = _
        simp only [h, ite_true]
      exact ⟨r.toDispatch.reindex (by simp only [hz, ite_true, route, sn])
        (by simp only [prefixEvents, h, ite_true, hz, List.append_nil, List.singleton_append])⟩
    · have hs : ((kinds a.fork).drop 1).find? (fun k => u64At m a.kind == k.number) = selected m a := by
        rw [selected, ← findKind]
        symm
        calc
          _ = (.deposits :: (kinds a.fork).drop 1).find? _ := congrArg (List.find? _) (activeFirst a.fork h)
          _ = _ := by simp only [List.find?_cons, Kind.number, beq_false_of_ne hz, Bool.false_eq_true, ite_false]
      obtain ⟨s⟩ := runChain ha (realChain a.fork h) (r.reindex (by simp only [hz, ite_false]) rfl)
      exact ⟨s.toDispatch.reindex (by simp only [scanTarget, route, hs])
        (by simp only [prefixEvents, h, ite_true, hz, ite_false, List.singleton_append])⟩

end Lantern.Proofs.RISCV64.lantern_node_pending
