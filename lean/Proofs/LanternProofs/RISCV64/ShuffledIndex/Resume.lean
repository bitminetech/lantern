import LanternProofs.RISCV64.ShuffledIndex.Frame

noncomputable section
namespace Lantern.Proofs.RISCV64.ShuffledIndex

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ShuffledIndex
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.RISCV64.lantern_sha256_short (shaOffset CodeLoaded shaAddress)

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


theorem endAgree {base sha : Addr} {len : Nat} {l : List Event}
    (walk : Lantern.RISCV64.lantern_sha256_short.SailWalk len base sha u s v t l) : StateAgrees ramWindowPred v t := by
  induction walk with
  | last _ _ _ ag => exact ag
  | step _ _ _ _ _ ih => exact ih
  | callSha _ _ _ _ ih => exact ih

variable {x : Nat} {f : Final} {l : List Event}
theorem HashRun.resume (ha : admitted e m a) (prep : Round e m a u s i x j)
    (keep : Same s t) (mem : t.mem = s.mem) (hash : HashRun e a n v t f l) :
    Round e m a f.sail f.cpu (back n) x j ∧ Same s f.cpu ∧ Segment e v t f.sail f.cpu l := by
  have h := hash.call
  have orig : Original e m t.mem := mem.symm ▸ prep.original
  have g := hash.result
  have same (q : Addr) (ns : ¬stack e q) : f.cpu.mem q = m q :=
    (g.unchanged q (fun hw => ns (localByte ha (i := 40) (n := 32) (by decide) (hashWrite (m := t.mem) hw)))
      (fun no => no.elim) (fun hs => ns (childStack ha h.sp hs).1)).trans (orig q ns)
  have code : Placed a.preset ramWindowPred (start e) f.cpu.mem := by
    have old := (ha.1.code.mp ha.2.imageRead).2
    refine ⟨old.window,old.aligned,fun j hj => ?_,old.mapped⟩
    have im : image e (start e + addr j) := by
      rw [start,BitVec.add_assoc,← BitVec.ofNat_add]
      apply lantern_sha256_at.callerOffsetWithin e (ha.1.placed.mp ha.2.placed)
      have := ha.1.space
      unfold shaOffset Lantern.RISCV64.lantern_sha256_short.shaImageSize at this
      omega
    exact (same _ (fun hs => (ha.2.stackApart _ hs).1 im)).trans
      ((ha.2.memory _).symm.trans (old.loaded j hj))

  obtain ⟨pc,regs⟩ := hash.ret
  have held : Same s f.cpu := by
    intro d hd
    refine Eq.trans ?_ (keep d hd)
    rcases hd with (rfl|rfl|rfl|rfl)|rfl|rfl|rfl|rfl|rfl|rfl
    · exact regs 3 (by decide)
    · exact regs 4 (by decide)
    · exact regs 8 (by decide)
    · exact regs 27 (by decide)
    · exact regs 9 (by decide)
    · exact regs 18 (by decide)
    · exact regs 19 (by decide)
    · exact regs 20 (by decide)
    · exact regs 21 (by decide)
    · exact regs 22 (by decide)

  have ready : Ready e a.preset (back n) f.sail f.cpu :=
    ⟨⟨code,endAgree hash.path,h.live.board.of_system hash.sys⟩,pc.trans h.ra,
    by rw [show atSP e (back n) = addr (low e) by unfold back;split <;> rfl]
       exact (regs 2 (by decide)).trans h.sp⟩
  refine ⟨prep.rebuild ha ready held same ?_,held,⟨?_,hash.sys⟩⟩
  · intro q hq
    rw [← mem]
    refine g.unchanged q ?_ (fun no => no.elim) ?_
    · intro hw
      have := hashWrite (m := t.mem) (d := low e) hw
      unfold Within at *;omega
    · intro hs
      apply (childStack ha h.sp hs).2
      unfold Within at *;omega
  · intro mf sf tail after
    exact .call h.pc hash.sys hash.path after

theorem HashRun.same {e' : Env} {t' : CPU} {v' : SailMachine} {f' : Final} {l' : List Event}
    (h : HashRun e a n v t f l) (h' : HashRun e' a n v' t' f' l')
    (pub : e.base = e'.base ∧ e.textBytes = e'.textBytes ∧ e.cpu.reg 2 = e'.cpu.reg 2) : l = l' := by
  have lo : low e = low e' := congrArg (fun x : BitVec 64 => x.toNat - 176) pub.2.2
  have adm := h'.adm
  have ent := h'.entry
  have len := h'.len
  rw [← lo] at adm ent len
  exact Lantern.RISCV64.lantern_sha256_short.pairedEvents_atLength (f₁ := f) (f₂ := f') h.entry ent h.adm adm pub.1 pub.2.1
    (h.call.sp.trans ((congrArg addr lo).trans h'.call.sp.symm)) (h.len.trans len.symm) h.path h'.path

end Lantern.Proofs.RISCV64.ShuffledIndex
