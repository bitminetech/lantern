import LanternProofs.RISCV64.ProduceSlashed.Nested

noncomputable section
namespace Lantern.Proofs.RISCV64.ProduceSlashed

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProduceSlashed
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)

open lantern_store_size (accesses)

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {z : Record} {rs : List Record}

theorem invoke (ha : admitted e m a) (he : Entry m a) (cur : Cursor m a p (z::rs))
    (hk : z.kind = 6) (h : Live e a 120 u s) (c : Core s a p (z::rs))
    (ra : s.reg 1 = e.base + addr 116) (idx : s.reg 10 = addr a.index)
    (ptr : s.reg 11 = addr p) (out : s.reg 12 = addr a.out) :
    ∃ v t, Live e a 124 v t ∧ Core t a p (z::rs) ∧
      read64Mem t.mem (addr a.out) = addr (hit a.key z).toNat ∧
      Segment e u s v t (callEvent e :: nestedLog e m a p z) := by
  have loc : s.reg 1 + (124#12).signExtend 64 = target e := by
    rw [ra,BitVec.add_assoc];rfl
  have even : (target e).toNat %2 = 0 := by have := ha.1.inner.aligned;omega
  have rt : Retired e.canRead u s 4 enterCall :=
    lantern_zero_deltas.retireCall u s h.ready.agree h.ready.board (124#12) (by rw [loc];exact even)
  obtain ⟨v,rt,bd,ag,sys⟩ := rt
  have step := step32 h.ready.agree h.ready.board h.ready.code 120 (by decide) (by decide)
    h.ready.pc enterCall (by decide) (decode120 u h.ready.board) rt
  let b := {cpuPut (cpuAdvance s 4) 1 (e.base + addr 124) with pc := target e}
  have eq : cpuStep s enterCall = b := by
    change ({cpuPut (cpuAdvance s 4) 1 (s.pc+4#64) with
      pc := Sail.BitVec.update (s.reg 1 + (124#12).signExtend 64) 0 0#1} : CPU) = _
    rw [loc,lantern_zero_deltas.sail_update_even _ even,h.ready.pc,BitVec.add_assoc];rfl
  rw [eq] at ag
  have same (k : Reg) (hk : k ≠ 1) : b.reg k = s.reg k :=
    putOther s 4 1 k (e.base + addr 124) hk
  have sp := (same 2 (by decide)).trans h.held.sp
  have held : Held e b :=
    ⟨sp,(same 3 (by decide)).trans h.held.gp,(same 4 (by decide)).trans h.held.tp,
      (same 8 (by decide)).trans h.held.fp,(same 27 (by decide)).trans h.held.last⟩
  have mem : b.mem = s.mem := cpuPut_mem ..
  have memory : MemoryOK e a b.mem := mem.symm ▸ h.memory
  have input := memory.input ha he
  obtain ⟨ent,result⟩ := cur.invoke he input hk
  have ret : b.reg 1 = e.base + addr 124 := putSelf s 4 1 _ (by decide)
  have valid := childValid ha he cur hk memory held ag bd rfl ret
    ((same 10 (by decide)).trans idx) ((same 11 (by decide)).trans ptr)
    ((same 12 (by decide)).trans out)
  let sub := nested e v b
  let d := child a p z
  obtain ⟨run⟩ := ProduceInSlashing.replay sub b.mem d valid ent
  let f := run.final
  have log : ProduceInSlashing.footprint sub b.mem d = nestedLog e m a p z :=
    ProduceInSlashing.sameLogAt ent rfl (sp.trans (viewSp e).symm)
      (fun q hq _ => input.read q (cur.covers he hk hq))
  have walk : ProduceInSlashing.SailWalk e.canRead v b f.sail f.cpu (nestedLog e m a p z) := log ▸ run.walk
  have ok : MemoryOK e a f.cpu.mem := memory.modify ha run.frame
  have returned : Returned sub f := run.returnAbi.1
  have keep (k : Nat) (hk : k ∈ lp64dPreservedRegs) (ne : BitVec.ofNat 5 k ≠ 1) :
      f.cpu.reg (BitVec.ofNat 5 k) = s.reg (BitVec.ofNat 5 k) := (returned.2 k hk).trans (same _ ne)
  have held' : Held e f.cpu := ⟨(keep 2 (by decide) (by decide)).trans h.held.sp,
    (keep 3 (by decide) (by decide)).trans h.held.gp,(keep 4 (by decide) (by decide)).trans h.held.tp,
    (keep 8 (by decide) (by decide)).trans h.held.fp,(keep 27 (by decide) (by decide)).trans h.held.last⟩
  refine ⟨f.sail,f.cpu,⟨⟨returned.1.trans ret,clean ha ok.outside,run.agreesEnd,run.boardEnd⟩,held',ok⟩,
    ⟨(keep 9 (by decide) (by decide)).trans c.idx,(keep 18 (by decide) (by decide)).trans c.ptr,
      (keep 19 (by decide) (by decide)).trans c.rem,(keep 20 (by decide) (by decide)).trans c.out⟩,?_,
    ?_,sys.trans run.returnAbi.2⟩
  · have val : u64At f.cpu.mem a.out = Lantern.Reference.ProduceInSlashing.ref b.mem d := run.written.2.2
    rw [read64Mem_eq_ofNat_u64At _ _ he.outFit,val]
    exact congrArg addr result
  · intro mf sf tail rest
    have ev : stepEvent false s enterCall = callEvent e := by
      change Event.mk s.pc (s.reg 2) [] (some (cpuStep s enterCall).pc) = _
      rw [eq,h.ready.pc,h.held.sp];rfl
    rw [List.cons_append,← ev]
    exact .step (Or.inr rfl) step eq.symm ag (leafWalk walk rest)

end Lantern.Proofs.RISCV64.ProduceSlashed
