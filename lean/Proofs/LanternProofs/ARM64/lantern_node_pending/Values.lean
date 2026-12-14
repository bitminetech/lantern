import LanternProofs.ARM64.lantern_node_pending.Body

namespace Lantern.Proofs.ARM64.lantern_node_pending

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.NodePending
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def templateEvents (e : Env) (a : Args) (k : Kind) : List Event :=
  let i := restIndex a.preset a.fork k
  fieldEvents e a.preset a.fork k ++
    if k = .builderPayments then [atIndex e i [], atIndex e (i + 1) [], atIndex e (i + 2) []]
    else [atIndex e i []] ++ if noJump a.fork k then [] else [atIndex e (i + 1) []]

def descEvents (e : Env) (a : Args) (k : Kind) : List Event :=
  let index := descIndex a.preset a.fork
  let ref := a.state + field a.preset a.fork k
  [atIndex e index [], atIndex e (index + 1) [⟨false, addr ref, 8⟩],
    atIndex e (index + 2) [⟨false, addr (ref + 8), 8⟩]]

structure Values (e : Env) (m : Lantern.Reference.Memory) (a : Args) (k : Kind) (tr : List Event) where
  pt : Point e (storeIndex a.preset a.fork) tr
  offset : value pt.state 9 = addr (viewOffset m a k)
  count : value pt.state 10 = addr (viewCount m a k)
  strideReg : value pt.state 11 = addr (stride k)
  mem : pt.state.mem = e.state.mem

def payments (ha : admitted e m a) (h : available a.fork .builderPayments = true)
    (p : Point e (caseIndex a.preset a.fork .builderPayments) tr) (hm : p.state.mem = e.state.mem) :
    Values e m a .builderPayments (tr ++ templateEvents e a .builderPayments) := by
  let k : Kind := .builderPayments
  let f := enterField ha.1 p h hm
  obtain ⟨cat, cfit⟩ := countAt a.preset a.fork h
  let c := immPoint ha.1 f.pt 10 (paymentCount a.preset) (by decide) (by decide) (by decide) cfit cat
  have sat : At a.preset a.fork (restIndex a.preset a.fork k + 1) (immediate 11 (stride k)) :=
    strideAt a.preset a.fork k h
  let s := immPoint ha.1 c 11 (stride k) (by decide) (by decide) (by decide) (strideFits k) sat
  obtain ⟨jumpAt, forward⟩ := payJump a.preset a.fork h
  let j := jumpPoint ha.1 s forward jumpAt
  have off : value j.state 9 = addr (viewOffset m a k) := by
    change value (put (put f.pt.state 10 _) 11 _) 9 = _
    rw [putOther _ _ _ _ (by decide) (by decide) (by decide), putOther _ _ _ _ (by decide) (by decide) (by decide)]
    exact f.fieldReg
  have cnt : value j.state 10 = addr (viewCount m a k) := by
    change value (put c.state 11 _) 10 = _
    rw [putOther _ _ _ _ (by decide) (by decide) (by decide)]
    exact putValue f.pt.state 10 _ (by decide)
  refine ⟨j.reindex rfl ?_, off, cnt, putValue c.state 11 _ (by decide), f.mem⟩
  simp [templateEvents, k, restIndex, List.append_assoc]

structure Descriptor (e : Env) (a : Args) (k : Kind) (tr : List Event) where
  pt : Point e (descIndex a.preset a.fork) tr
  fieldReg : value pt.state 9 = addr (field a.preset a.fork k)
  strideReg : value pt.state 11 = addr (stride k)
  mem : pt.state.mem = e.state.mem

def enterDescriptor (ha : Match e a) (h : available a.fork k = true) (hne : k ≠ .builderPayments)
    (p : Point e (caseIndex a.preset a.fork k) tr) (hm : p.state.mem = e.state.mem) :
    Descriptor e a k (tr ++ templateEvents e a k) := by
  let f := enterField ha p h hm
  have sa : At a.preset a.fork (restIndex a.preset a.fork k) (immediate 11 (stride k)) := by
    simpa only [hne, ite_false, Nat.add_zero] using strideAt a.preset a.fork k h
  let s := immPoint ha f.pt 11 (stride k) (by decide) (by decide) (by decide) (strideFits k) sa
  have fld : value s.state 9 = addr (field a.preset a.fork k) :=
    (putOther _ 11 9 _ (by decide) (by decide) (by decide)).trans f.fieldReg
  have str : value s.state 11 = addr (stride k) := putValue f.pt.state 11 _ (by decide)
  by_cases hj : noJump a.fork k
  · refine ⟨s.reindex (descFall _ _ _ h hj) ?_, fld, str, f.mem⟩
    simp [templateEvents, hne, hj, restIndex, List.append_assoc]
  · obtain ⟨jAt, forward⟩ := descJump a.preset a.fork k h hne hj
    let j := jumpPoint ha s forward jAt
    refine ⟨j.reindex rfl ?_, fld, str, f.mem⟩
    simp [templateEvents, hne, hj, restIndex, List.append_assoc]

theorem descriptorAt (p : Preset) (f : Fork) (h : active f = true) :
    let i := descIndex p f
    At p f i addAddr ∧ At p f (i + 1) (loadAt 16 9 0#64) ∧ At p f (i + 2) (loadAt 16 10 8#64) := by
  cases p <;> cases f <;> (first | contradiction | decide)

theorem activeOfAvailable (f : Fork) (k : Kind) (h : available f k = true) :
    active f = true := by cases f <;> cases k <;> (first | contradiction | decide)

def loadDescriptor (ha : admitted e m a) (he : Entry m a) (h : available a.fork k = true)
    (hne : k ≠ .builderPayments) (p : Descriptor e a k tr) :
    Values e m a k (tr ++ descEvents e a k) := by
  let ref := a.state + field a.preset a.fork k
  obtain ⟨aa, oa, ca⟩ := descriptorAt a.preset a.fork (activeOfAvailable _ _ h)
  have addPC : e.prog.evalInst addAddr p.pt.state = put p.pt.state 16 (addr ref) := by
    rw [addStep]
    change put p.pt.state 16 (value p.pt.state 0 + value p.pt.state 9) = _
    rw [p.pt.stateArg, argState ha, p.fieldReg, ← BitVec.ofNat_add]
  let b := p.pt.putReg (acc := []) ha.1 aa.1 aa.2 rfl rfl rfl rfl addPC (by decide) (by decide) (by decide)
  have addrReg : value b.state 16 = addr ref := putValue p.pt.state 16 _ (by decide)
  have readPerm (off : Nat) (ho : off ≤ 8) : e.state.mem.canRead (addr (ref + off)) 8 = true := by
    apply canRead8_of_canRead1
    intro i hi
    exact ha.2.readPerm _ (readsAllow he h hne ho hi)
  have adr₀ : value b.state 16 + 0#64 = addr ref := by simp [addrReg]
  have perm₀ : b.state.mem.canRead (value b.state 16 + 0#64) 8 = true := by
    rw [adr₀, show b.state.mem = e.state.mem from p.mem]
    exact readPerm 0 (by decide)
  have read₀ := readStep e.prog b.state 16 9 0#64 perm₀
  have value₀ : b.state.mem.read64 (addr ref) = addr (viewOffset m a k) := by
    rw [show b.state.mem = e.state.mem from p.mem, readValue e.state m ref ha.2.memory]
    simp [viewOffset, hne, ref]
  have read₀' : e.prog.evalInst (loadAt 16 9 0#64) b.state = put b.state 9 (addr (viewOffset m a k)) := by
    simpa only [adr₀, value₀] using read₀
  have ac₀ : dataAccesses (loadAt 16 9 0#64) b.state = [⟨false, addr ref, 8⟩] := by
    change [(⟨false, value b.state 16 + 0#64, 8⟩ : DataAccess)] = _
    rw [adr₀]
  let c := b.putReg ha.1 oa.1 oa.2 rfl rfl ac₀ rfl read₀' (by decide) (by decide) (by decide)
  have adr₁ : value c.state 16 + 8#64 = addr (ref + 8) := by
    change value (put b.state 9 _) 16 + 8#64 = _
    rw [putOther _ _ _ _ (by decide) (by decide) (by decide), addrReg,
      ← show addr 8 = (8#64 : BitVec 64) from rfl, ← BitVec.ofNat_add]
  have perm₁ : c.state.mem.canRead (value c.state 16 + 8#64) 8 = true := by
    rw [adr₁, show c.state.mem = e.state.mem from p.mem]
    exact readPerm 8 (by decide)
  have read₁ := readStep e.prog c.state 16 10 8#64 perm₁
  have value₁ : c.state.mem.read64 (addr (ref + 8)) = addr (viewCount m a k) := by
    rw [show c.state.mem = e.state.mem from p.mem, readValue e.state m (ref + 8) ha.2.memory]
    simp [viewCount, hne, ref]
  have read₁' : e.prog.evalInst (loadAt 16 10 8#64) c.state = put c.state 10 (addr (viewCount m a k)) := by
    simpa only [adr₁, value₁] using read₁
  have ac₁ : dataAccesses (loadAt 16 10 8#64) c.state = [⟨false, addr (ref + 8), 8⟩] := by
    change [(⟨false, value c.state 16 + 8#64, 8⟩ : DataAccess)] = _
    rw [adr₁]
  let d := c.putReg ha.1 ca.1 ca.2 rfl rfl ac₁ rfl read₁' (by decide) (by decide) (by decide)
  have off : value d.state 9 = addr (viewOffset m a k) :=
    (putOther _ 10 9 _ (by decide) (by decide) (by decide)).trans (putValue b.state 9 _ (by decide))
  have str : value d.state 11 = addr (stride k) := by
    change value (put (put (put p.pt.state 16 _) 9 _) 10 _) 11 = _
    rw [putOther _ _ _ _ (by decide) (by decide) (by decide), putOther _ _ _ _ (by decide) (by decide) (by decide),
      putOther _ _ _ _ (by decide) (by decide) (by decide), p.strideReg]
  refine ⟨d.reindex rfl ?_, off, putValue c.state 10 _ (by decide), str, p.mem⟩
  simp [descEvents, ref, List.append_assoc]

end Lantern.Proofs.ARM64.lantern_node_pending
