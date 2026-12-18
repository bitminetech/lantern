import LanternProofs.RISCV64.ForkDataRoot.Prepare

noncomputable section
namespace Lantern.Proofs.RISCV64.ForkDataRoot

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ForkDataRoot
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
theorem Transfer.admissible (he : Entry m a) (ha : admitted e m a) (space : required ≤ a.capacity)
    (h : Transfer e m a v t) :
    Lantern.RISCV64.lantern_sr_hash.machine.admissible (tailEnv e v t) t.mem (pair a) := by
  have pl := ha.1.placed.mp ha.2.placed
  have ld := lantern_sha256_at.sameImage (e := e) (mem' := t.mem) pl (ha.1.code.mp ha.2.imageRead).1
    (fun q hq => (h.memory q (fun hw => ha.2.dataApart q
      (Mutable.wr (a := a) (p := a.work+32) (n := 72) (by unfold Mutable;omega) space q hw) hq)).trans
      (ha.2.memory q).symm)
  have fx : lantern_sha256_at.fixEnv (tailEnv e v t) :=
    ⟨rfl,ha.1.aligned,ha.1.disp,ha.1.base,ha.1.names,rfl,rfl,ha.1.placed,rfl,ha.1.read,ha.1.write,rfl⟩
  have same (q : Reference.Address) : stack (tailEnv e v t) q ↔ stack e q := by
    simp only [stack,tailEnv,h.sp]
  have sep (q : Reference.Address) (hq : stack (tailEnv e v t) q) := ha.2.stackApart q ((same q).mp hq)
  refine ⟨Lantern.RISCV64.lantern_sr_hash.bodyChecked,fx,h.board,h.agree,ha.2.placed,ld,
    fun _ => rfl,?_,show 4 ≤ 8 by decide,?_,?_,?_,ha.2.stackBound,?_,?_,?_,?_,?_,?_,?_⟩
  · change t.pc = e.base + 0#64
    rw [h.pc,BitVec.add_zero]
  · intro i hi
    have ih : i < 4 := hi
    match i with
    | 0 => exact h.first
    | 1 => exact h.count
    | 2 => exact h.header
    | 3 => exact (h.held 13 (by decide)).trans (ha.2.argRegs 3 (by simp [argsList]))
    | _+4 => omega
  · intro x hx
    have w := he.workFit
    have o := he.outFit
    unfold Fits at *
    unfold required at space
    change x ∈ [a.work+32,a.work+96,a.work+8,a.out] at hx
    simp at hx
    omega
  · exact h.sp.symm ▸ ha.2.spAligned
  · change 0x80000000 + 496 ≤ (t.reg 2).toNat ∧ (t.reg 2).toNat ≤ 0x100000000
    rw [h.sp]
    exact ha.2.stackRAM
  · change (t.reg 1).toNat % 2 = 0
    rw [h.held 1 (by decide)]
    exact ha.2.raEven
  · intro q hq
    exact ⟨(sep q hq).1,fun hr => (sep q hq).2.1 (tailRead (b := t.mem) space q hr),
      fun hw => (sep q hq).2.2 (tailWrite (b := t.mem) space q hw)⟩
  · exact fun q hw => ha.2.dataApart q (tailWrite (b := t.mem) space q hw)
  · exact fun q hq => ha.2.stackPerm _ ((same q).mp hq)
  · exact fun q hr => ha.2.readPerm q (tailRead (b := t.mem) space q hr)
  · exact fun q hw => ha.2.writePerm q (tailWrite (b := t.mem) space q hw)

abbrev TailRun (e : Env) (v : SailMachine) (t : CPU) (f : Final) (l : List Event) :=
  lantern_sha256_at.SailWalk e.base (shaAddress e) e.textBytes v t f.sail f.cpu l

theorem Transfer.path (h : Transfer e m a v t) {f : Final} {l : List Event} (w : TailRun e v t f l) :
    Run e f ((fullTicks a).map (observe e) ++ l) := h.segment.1 (.tail h.pc w)

theorem Transfer.tail (he : Entry m a) (ha : admitted e m a) (space : required ≤ a.capacity)
    (h : Transfer e m a v t) :
    ∃ f l, TailRun e v t f l ∧
      SrHash.spec.Guarantees .riscv64 Lantern.RISCV64.lantern_sr_hash.stepBound
        (stack (tailEnv e v t)) t.mem (pair a) (project (tailEnv e v t) f.cpu l) ∧
      machine.returned e f := by
  obtain ⟨⟨f,run,l,w,rfl⟩,all⟩ := Lantern.RISCV64.lantern_sr_hash.equal (tailEnv e v t)
    t.mem (pair a) (tailEntry he space h.payload) (h.admissible he ha space)
  obtain ⟨g,⟨⟨pc,saved⟩,ra,sys⟩⟩ := all f _ ⟨l,w,rfl⟩
  have held := h.held 1 (by decide)
  exact ⟨f,l,w,g,⟨pc.trans held,fun r hr => (saved r hr).trans (h.held _ (preserved r hr))⟩,
    ra.trans held,h.segment.2.trans sys⟩

theorem Transfer.samePublic {e' : Env} {n : Reference.Memory} {t' : CPU} {v' : SailMachine}
    (h : Transfer e m a v t) (h' : Transfer e' n a v' t') (pub : SamePublic e e') :
    SamePublic (tailEnv e v t) (tailEnv e' v' t') := by
  obtain ⟨base,text,_,bound,_,ra,sp,regs⟩ := pub
  refine ⟨base,text,rfl,bound,h.pc.trans (base.trans h'.pc.symm),
    (h.held 1 (by decide)).trans (ra.trans (h'.held 1 (by decide)).symm),
    h.sp.trans (sp.trans h'.sp.symm),?_⟩
  intro j hj
  change t.reg _ = t'.reg _
  have reg := regs j hj
  simp only [lp64dArgRegs,List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h.first.trans h'.first.symm
  · exact h.count.trans h'.count.symm
  · exact h.header.trans h'.header.symm
  all_goals exact (h.held _ (by decide)).trans (reg.trans (h'.held _ (by decide)).symm)

theorem Transfer.ready (he : Entry m a) (ha : admitted e m a) (space : required ≤ a.capacity)
    (h : Transfer e m a v t) : lantern_sha256_at.RunEnv (tailEnv e v t) t.mem (pair a) := by
  have adm := h.admissible he ha space
  exact ⟨adm.2.1,adm.2.2,(tailEntry he space h.payload).1⟩

end Lantern.Proofs.RISCV64.ForkDataRoot
