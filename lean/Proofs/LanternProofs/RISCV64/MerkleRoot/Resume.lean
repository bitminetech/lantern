import LanternProofs.RISCV64.MerkleRoot.Admissible

noncomputable section
namespace Lantern.Proofs.RISCV64.MerkleRoot

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.MerkleRoot
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open lantern_sha256_at.Steps (shaOffset CodeLoaded)
open lantern_sha256_at (shaAddress)

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args}
variable {idx cur : Nat} {value : Reference.MerkleRoot.Root}
theorem endAgree {base sha : Addr} {len : Nat} {l : List Event}
    (walk : lantern_sha256_at.SailWalk base sha len u s v t l) : StateAgrees ramWindowPred v t := by
  induction walk with
  | last _ _ _ _ ag => exact ag
  | step _ _ _ _ _ _ ih => exact ih
  | callSha _ _ _ _ _ ih => exact ih

structure Resume (e : Env) (m : Reference.Memory) (a : Args) (u : SailMachine) (s : CPU)
    (p idx n : Nat) (value : Reference.MerkleRoot.Root) : Prop where
  ready : Ready e 216 u s
  held : Held e s
  saved : Saved e s.mem
  original : Original e m s.mem
  branch : s.reg 9 = addr p
  depth : s.reg 18 = addr n
  index : s.reg 19 = addr idx
  root : s.reg 20 = addr (a.z p)
  out : s.reg 21 = addr a.out
  length : rootAt s.mem (low e+128) = countBytes a.position
  digest : rootAt s.mem (low e+96) = combine m a p idx n value

theorem hashStep (ha : admitted e m a) (prep : Prepared e m a u s p idx n value) :
    ∃ v t f l, HashRun e v t f l ∧ Resume e m a f.sail f.cpu p idx n value ∧
      Segment e u s f.sail f.cpu (setupEvents e ++ l) := by
  obtain ⟨v,t,h,cpu,mem,keep⟩ := setup ha prep.ready
  have pairOK := prep.pair
  rw [← mem] at pairOK
  have entry := pairEntry (bufferFit ha) (by have := lowAligned ha;omega) pairOK
  have orig : Original e m t.mem := mem.symm ▸ prep.original
  obtain ⟨f,l,hash⟩ := h.run ha orig entry
  have g := hash.result
  have same (q : Addr) (ns : ¬stack e q) : f.cpu.mem q = m q :=
    (g.unchanged q (fun hw => ns (inLocal ha (pairWrite (b := t.mem) hw)))
      (fun no => no.elim) (fun hs => ns (childStack ha h.sp hs).1)).trans (orig q ns)
  have save : Saved e f.cpu.mem := by
    apply prep.saved.keep ha (by decide)
    intro q hq
    rw [← mem]
    refine g.unchanged q ?_ (fun no => no.elim) ?_
    · intro hw
      have := pairWrite (b := t.mem) hw
      unfold Within at *;omega
    · intro hs
      apply (childStack ha h.sp hs).2
      unfold Within at *;omega
  have size : rootAt f.cpu.mem (low e+128) = countBytes a.position := by
    refine (preserveRoot (localFit ha (by decide : 128+32 ≤ 256)) ?_).trans prep.length
    intro q hq
    rw [← mem]
    exact g.unchanged q (fun hw => by
      have := pairWrite (b := t.mem) hw
      unfold Within at *;omega) (fun no => no.elim)
      (fun hs => (childStack ha h.sp hs).2 (by unfold Within at *;omega))
  have code : Placed ramWindowPred (start e) f.cpu.mem := by
    have old := (ha.1.code.mp ha.2.imageRead).2
    refine ⟨old.window,old.aligned,fun j hj => ?_,old.mapped⟩
    have im : image e (start e + addr j) := by
      rw [start,BitVec.add_assoc,← BitVec.ofNat_add]
      apply lantern_sha256_at.callerOffsetWithin e (ha.1.placed.mp ha.2.placed)
      have := ha.1.space
      unfold shaOffset lantern_sha256_at.Linked.shaDelta at this
      omega
    exact (same _ (fun hs => (ha.2.stackApart _ hs).1 im)).trans
      ((ha.2.memory _).symm.trans (old.loaded j hj))
  obtain ⟨⟨pc,regs⟩,_,sys⟩ := hash.ret
  have held : Held e f.cpu := by
    intro j hj
    refine Eq.trans ?_ ((keep j (.inl hj)).trans (prep.held j hj))
    rcases hj with rfl|rfl|rfl|rfl
    · exact regs 3 (by decide)
    · exact regs 4 (by decide)
    · exact regs 8 (by decide)
    · exact regs 27 (by decide)
  refine ⟨v,t,f,l,hash,⟨⟨⟨code,endAgree hash.path,h.live.board.of_system sys⟩,pc.trans h.ra,
    (regs 2 (by decide)).trans h.sp⟩,held,save,same,
    (regs 9 (by decide)).trans ((keep 9 (by decide)).trans prep.branch),
    (regs 18 (by decide)).trans ((keep 18 (by decide)).trans prep.depth),
    (regs 19 (by decide)).trans ((keep 19 (by decide)).trans prep.index),
    (regs 20 (by decide)).trans ((keep 20 (by decide)).trans prep.root),
    (regs 21 (by decide)).trans ((keep 21 (by decide)).trans prep.out),size,
    Reference.MerkleRoot.pairResult pairOK (f := f.cpu.mem) (u := (f.cpu.reg 10).toNat) g.result⟩,
    ?_,cpu.2.trans sys⟩
  intro mf sf tail after
  rw [List.append_assoc]
  exact cpu.1 (.call h.pc hash.path after)

theorem HashRun.same {e' : Env} {t' : CPU} {v' : SailMachine} {f f' : Final} {l l' : List Event}
    (h : HashRun e v t f l) (h' : HashRun e' v' t' f' l')
    (pub : SamePublic e e') : l = l' := by
  have lo : low e = low e' := congrArg (fun x : BitVec 64 => x.toNat - 256) pub.2.2.2.2.2.2.1
  have env := h'.env
  rw [← lo] at env
  exact lantern_sha256_at.eventsAtSameAddresses (f := f) (f' := f') h.env env pub.1 pub.2.1
    (h.call.sp.trans ((congrArg addr lo).trans h'.call.sp.symm)) h.path h'.path

end Lantern.Proofs.RISCV64.MerkleRoot
