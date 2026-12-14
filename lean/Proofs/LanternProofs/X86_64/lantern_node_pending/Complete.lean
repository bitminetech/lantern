import LanternProofs.X86_64.lantern_node_pending.Replay

namespace Lantern.Proofs.X86_64.lantern_node_pending

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NodePending
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 4096
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

structure Complete (e : Env) (m : Memory) (a : Args) where
  preReturn : Cpu
  walked : Prefix e (returned preReturn (returnAddress e)) (path e m a) (accesses e m a)
  abi : machine.returned e (returned preReturn (returnAddress e))
  beforeRet : returnFacts e preReturn
  output : result m a (preReturn.regs.get .rax).toNat preReturn.mem.read
  unchanged : ∀ p, ¬Within a.out outBytes p → preReturn.mem.read p = m p

def Complete.final (c : Complete e m a) : Cpu := returned c.preReturn (returnAddress e)

@[simp] theorem returnedMem (s : Cpu) (pc : Val) : (returned s pc).mem = s.mem := rfl

def outputMem (mem : Mem) (m : Memory) (a : Args) (k : Kind) : Mem :=
  (((mem.writeSize .q (addr a.out) (addr (viewOffset m a k))).writeSize .q
    (addr (a.out + 8)) (addr (viewCount m a k))).writeSize .q (addr (a.out + 16)) (addr (stride k)))

theorem viewFits (m : Memory) (a : Args) (k : Kind) :
    viewOffset m a k < 2 ^ 64 ∧ viewCount m a k < 2 ^ 64 := by
  by_cases h : k = .builderPayments
  · subst k
    change paymentsOffset a.preset < 2 ^ 64 ∧ paymentCount a.preset < 2 ^ 64
    cases a.preset <;> decide
  · simp only [viewOffset, viewCount, h, ite_false]
    exact ⟨u64At_lt _ _, u64At_lt _ _⟩

theorem outputFrame (ha : admitted e m a) (he : Entry m a) (k : Kind) (p : Val)
    (outside : ¬Within a.out outBytes p) : (outputMem e.cpu.mem m a k).read p = m p := by
  unfold outputMem
  rw [storeOutside he _ 16 (by decide) _ _ outside, storeOutside he _ 8 (by decide) _ _ outside,
    ← show a.out + 0 = a.out by omega, storeOutside he _ 0 (by decide) _ _ outside, ha.2.memory]

theorem outputResult (ha : admitted e m a) (he : Entry m a) (hk : selected m a = some k) :
    result m a 0 (outputMem e.cpu.mem m a k).read := by
  have hframe := outputFrame ha he k
  obtain ⟨hOffset, hCount⟩ := viewFits m a k
  have hStride : stride k < 2 ^ 64 := by have := strideFits k; omega
  have hw := writtenWords he e.cpu.mem (addr (viewOffset m a k)) (addr (viewCount m a k))
    (addr (stride k))
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hOffset, Nat.mod_eq_of_lt hCount,
    Nat.mod_eq_of_lt hStride] at hw
  refine ⟨frameFromOutput he hframe, kindPreserved he hframe, ?_⟩
  simp only [hk]
  exact ⟨rfl, hw⟩

theorem absentExecution (_he : Entry m a) (ha : admitted e m a) (d : Dispatch e m a)
    (hn : selected m a = none) : Nonempty (Complete e m a) := by
  let p := d.pt.reindex (off' := absentOffset a.fork) (by simp [routeOffset, hn]) rfl rfl
  obtain ⟨moveA, retA⟩ := absentAt a.preset a.fork
  let q := immPoint ha.1 p .rax noStateAnswer (Or.inl rfl) (by decide) moveA
  have r := completeRet ha q retA
  have hwalk : Prefix e (returned q.state (returnAddress e)) (path e m a) (accesses e m a) := by
    simpa [path, accesses, hn, locate, absentEntries, moveEntry, List.append_assoc] using r.exec
  have fm : ∀ x, q.state.mem.read x = m x := by
    intro x
    change d.pt.state.mem.read x = _
    rw [d.memory, ha.2.memory]
  have code : (q.state.regs.get .rax).toNat = noStateAnswer := by
    change ((put d.pt.state .rax (addr noStateAnswer) 5).regs.get .rax).toNat = _
    rw [putSame]
    decide
  exact ⟨⟨q.state, hwalk, r.abi, q.frame.saved, ⟨fun i _ => fm _, fun i _ => fm _,
    by simp only [hn]; exact ⟨code, fun i _ => fm _⟩⟩, fun x _ => fm x⟩⟩

theorem successExecution (he : Entry m a) (ha : admitted e m a) (d : Dispatch e m a)
    (hk : selected m a = some k) : Nonempty (Complete e m a) := by
  have activeKind : available a.fork k = true := (select_some hk).2
  let p := d.pt.reindex (off' := caseOffset a.fork k) (by simp [routeOffset, hk]) rfl rfl
  let tr := locate e (prefixOps m a ++ caseEntries a.preset a.fork k ++
    (if k = .builderPayments then [] else descEntries a.fork))
  have val : Nonempty (Values e m a k tr (kindReads a ++ descriptorReads a k)) := by
    by_cases bit : k = .builderPayments
    · subst k
      let v := paymentValues ha activeKind p d.memory
      exact ⟨⟨v.point.reindex rfl (by simp [tr, locate, List.map_append]) rfl,
        v.offset, v.count, v.strideReg, v.memory⟩⟩
    · let desc := reachDescriptor ha activeKind bit p d.memory
      let v := readDescriptor ha he activeKind bit desc
      exact ⟨⟨v.point.reindex rfl (by simp [tr, locate, bit, List.map_append]) rfl,
        v.offset, v.count, v.strideReg, v.memory⟩⟩
  obtain ⟨v⟩ := val
  obtain ⟨a0, a8, a16, aok, aret⟩ := storesAt a.preset a.fork (activeOfAvailable _ _ activeKind)
  let s := storePoint he ha v.point .rax 0 3 (by decide) _ v.offset a0
  let t := storePoint he ha s .rcx 8 4 (by decide) _ (show s.state.regs.get .rcx = _ from v.count) a8
  let u := storePoint he ha t .rsi 16 4 (by decide) _ (show t.state.regs.get .rsi = _ from v.strideReg) a16
  let q := okPoint ha.1 u aok
  have r := completeRet ha q aret
  have walk : Prefix e (returned q.state (returnAddress e)) (path e m a) (accesses e m a) := by
    simpa only [path, hk, tr, bodyOps, storeEntries, locate, accesses, writes, List.map_append,
      List.map_cons, List.map_nil, Nat.add_zero, List.append_assoc, List.cons_append, List.nil_append]
      using r.exec
  have hm : q.state.mem = outputMem e.cpu.mem m a k := by
    change outputMem v.point.state.mem m a k = _
    rw [v.memory]
  have code : (q.state.regs.get .rax).toNat = 0 := congrArg BitVec.toNat (okResult u.state)
  exact ⟨⟨q.state, walk, r.abi, q.frame.saved, by rw [hm, code]; exact outputResult ha he hk,
    fun x hx => hm.symm ▸ outputFrame ha he k x hx⟩⟩

theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Nonempty (Complete e m a) := by
  obtain ⟨d⟩ := dispatch he ha
  cases h : selected m a with
  | none => exact absentExecution he ha d h
  | some k => exact successExecution he ha d h

end Lantern.Proofs.X86_64.lantern_node_pending
