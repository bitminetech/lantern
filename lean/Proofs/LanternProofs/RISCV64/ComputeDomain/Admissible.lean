import LanternProofs.RISCV64.ComputeDomain.Pre

noncomputable section
namespace Lantern.Proofs.RISCV64.ComputeDomain

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ComputeDomain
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
theorem Call.prepared (ha : admitted e m a) (h : Call e m a v t) :
    Prepared a m t.mem (dst e) := by
  refine ⟨localFit ha (i := 16) (by decide),?_,?_,?_⟩
  · have := lowAligned ha;unfold dst;omega
  · exact fun q hq => (ha.2.stackApart q (inDst ha hq)).2.1
  · exact fun q hr => h.mem q (fun hs => (ha.2.stackApart q hs).2.1 hr)


theorem Call.admissible (ha : admitted e m a) (h : Call e m a v t) :
    ForkDataRoot.admitted (sub e v t) t.mem (fork a (dst e)) := by
  have pl := ha.1.placed.mp ha.2.placed
  obtain ⟨base,child,_⟩ := ha.1.code.mp ha.2.imageRead
  have same (q : Addr) (im : image e q) : t.mem q = e.cpu.mem q :=
    (h.mem q (fun sk => (ha.2.stackApart q sk).1 im)).trans (ha.2.memory q).symm
  have ld := lantern_sha256_at.sameImage (e := e) (mem' := t.mem) pl base same
  have place : ForkDataRoot.Placed ramWindowPred (ForkDataRoot.start e) t.mem := by
    refine ⟨child.window,child.aligned,fun j hj => ?_,child.mapped⟩
    refine (same _ ?_).trans (child.loaded j hj)
    rw [ForkDataRoot.start,BitVec.add_assoc,← BitVec.ofNat_add]
    apply lantern_sha256_at.callerOffsetWithin e pl
    have := ha.1.space
    unfold shaOffset lantern_sha256_at.Linked.shaDelta at this
    omega
  have fx : ForkDataRoot.fixed (sub e v t) :=
    ⟨rfl,show 192 ≤ shaOffset e.textBytes from le_trans (by decide) ha.1.space,ha.1.aligned,
      ha.1.disp,ha.1.base,rfl,rfl,rfl,ha.1.placed,rfl,ha.1.read,ha.1.write,rfl⟩
  have incl (q : Addr) (hq : stack (sub e v t) q) := childStack ha h.sp hq
  have lowLt := lowFit ha
  unfold Fits at lowLt
  refine ⟨fx,h.live.board,h.live.agree,ha.2.placed,⟨ld,place⟩,fun _ => rfl,h.pc,
    show 4 ≤ 8 by decide,?_,?_,?_,rfl,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    have ih : i < 4 := hi
    match i with
    | 0 => exact h.version
    | 1 => exact h.genesis
    | 2 => exact h.work
    | 3 => exact h.out
    | _+4 => omega
  · intro x hx
    change x ∈ [a.version,a.genesis,a.work,dst e] at hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl
    all_goals first | (unfold dst;omega) | exact ha.2.argFit _ (by simp [argsList])
  · change (t.reg 2).toNat % 16 = 0
    rw [h.sp,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : low e < 2^64)]
    exact lowAligned ha
  · have := ha.2.stackRAM
    simp only [sub,h.sp,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : low e < 2^64)]
    unfold low
    omega
  · change (t.reg 1).toNat % 2 = 0
    rw [h.ra,pcNat h.live.code (by decide)]
    have := h.live.code.aligned
    omega
  · intro q hq
    obtain ⟨sk,sep⟩ := incl q hq
    obtain ⟨im,rd,wr⟩ := ha.2.stackApart q sk
    refine ⟨im,fun hr => rd (readFork _ _ hr),fun hw => (writeFork _ _ hw).elim wr (fun z => sep ?_)⟩
    unfold Within dst at *
    omega
  · intro q hw
    exact (writeFork _ _ hw).elim (ha.2.dataApart q) (fun hd => (ha.2.stackApart q (inDst ha hd)).1)
  · exact fun q hq => ha.2.stackPerm q (incl q hq).1
  · exact fun q hr => ha.2.readPerm q (readFork _ _ hr)
  · exact fun q hw => (writeFork _ _ hw).elim (ha.2.writePerm q) (fun hd => ha.2.stackPerm q (inDst ha hd))

theorem Call.samePublic {e' : Env} {n : Reference.Memory} {t' : CPU} {v' : SailMachine}
    (h : Call e m a v t) (h' : Call e' n a v' t') (pub : SamePublic e e') :
    SamePublic (sub e v t) (sub e' v' t') := by
  obtain ⟨base,text,_,_,_,_,sp,regs⟩ := pub
  have eq : low e = low e' := by rw [low,low,sp]
  refine ⟨base,text,rfl,rfl,?_,?_,?_,?_⟩
  · change t.pc = t'.pc
    rw [h.pc,h'.pc,ForkDataRoot.start,ForkDataRoot.start,base]
  · change t.reg 1 = t'.reg 1
    rw [h.ra,h'.ra,start,start,base]
  · change t.reg 2 = t'.reg 2
    rw [h.sp,h'.sp,eq]
  intro j hj
  change t.reg _ = t'.reg _
  have reg := regs j hj
  simp only [lp64dArgRegs,List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h.version.trans h'.version.symm
  · exact h.genesis.trans h'.genesis.symm
  · exact h.work.trans h'.work.symm
  · exact h.out.trans ((congrArg (fun k => addr (k+16)) eq).trans h'.out.symm)
  all_goals exact (h.args _ (by decide) (by decide)).trans (reg.trans (h'.args _ (by decide) (by decide)).symm)

end Lantern.Proofs.RISCV64.ComputeDomain
