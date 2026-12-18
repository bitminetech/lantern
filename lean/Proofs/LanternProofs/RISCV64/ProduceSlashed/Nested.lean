import LanternProofs.RISCV64.ProduceSlashed.Live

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

def nested (e : Env) (u : SailMachine) (s : CPU) : Env :=
  {e with sail := u, cpu := s, base := target e, textBytes := 136, entryOffset := 0, bound := 0,
          view := StateAgrees e.canRead u s, board := ScalarBoard u,
          placed := ProduceInSlashing.Placed e.canRead (target e) s.mem,
          imageRead := ∀ q, innerCode e q → e.canRead q 1 = true,
          execRun := ProduceInSlashing.SailWalk e.canRead}

def view (e : Env) := nested e e.sail (cpuPut e.cpu 2 (low e))
theorem viewSp (e : Env) : (view e).cpu.reg 2 = low e := by
  change (cpuPut e.cpu 2 (low e)).reg 2 = _
  rw [cpuPut_reg];rfl

def nestedLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) (p : Nat) (z : Record) :=
  ProduceInSlashing.footprint (view e) m (child a p z)

def callEvent (e : Env) : Event := ⟨e.base+addr 120,low e,[],some (target e)⟩

theorem lowRange (ha : admitted e m a) : RAMWindow (low e) 96 ∧ (low e).toNat%16 = 0 := by
  have fit : 0x80000000 + 96 ≤ (e.cpu.reg 2#5).toNat ∧ (e.cpu.reg 2#5).toNat ≤ 0x100000000 := ha.2.1.stackRAM
  have al : (e.cpu.reg 2#5).toNat % 16 = 0 := ha.2.1.spAligned
  unfold RAMWindow low bottom top
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : (e.cpu.reg 2#5).toNat - 96 < 2^64)]
  omega

theorem innerLoaded (ha : admitted e m a) (mem : MemoryOK e a b) :
    ProduceInSlashing.Placed e.canRead (target e) b := by
  have old := ha.1.inner
  refine ⟨old.window,old.aligned,fun j hj => ?_,old.mapped⟩
  have code : innerCode e (target e + addr j) := by
    unfold innerCode Within
    rw [ProduceInSlashing.pcNat old hj];omega
  have sep := ha.2.2.1 _ code
  exact (mem.outside _ sep.1 sep.2).trans (old.loaded j hj)

theorem childValid (ha : admitted e m a) (he : Entry m a) (cur : Cursor m a p (z::rs))
    (hk : z.kind = 6) (mem : MemoryOK e a s.mem) (held : Held e s)
    (ag : StateAgrees e.canRead u s) (bd : ScalarBoard u)
    (pc : s.pc = target e) (ra : s.reg 1 = e.base + addr 124)
    (idx : s.reg 10 = addr a.index) (ptr : s.reg 11 = addr p) (out : s.reg 12 = addr a.out) :
    ProduceInSlashing.admitted (nested e u s) s.mem (child a p z) := by
  have ent := (cur.invoke he (mem.input ha he) hk).1
  have low := lowRange ha
  have no (q : Addr) (hs : stack (nested e u s) q) : False := by
    change (s.reg 2).toNat - 0 ≤ q.toNat ∧ q.toNat < (s.reg 2).toNat at hs;omega
  have hf : Fits p (Lantern.Reference.ProduceInSlashing.extent (child a p z)) := ent.recordFit
  have start := cur.start
  have room := cur.room
  have cap := he.recordsFit
  have size := (cur.head.attester hk).1
  have win := ha.2.2.2.2.2.1
  unfold Fits at hf cap
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,ha.1.readableRAM,rfl⟩,
    ⟨bd,ag,innerLoaded ha mem,ha.1.inner.mapped,fun _ => rfl,?_,by change 3 ≤ 8;decide,?_,?_,
      ?_,rfl,?_,?_,fun q hs => (no q hs).elim,?_,fun q hs => (no q hs).elim,?_,ha.2.1.writePerm⟩,
    ha.2.2.2.1,?_,ha.2.2.2.2.2.2⟩
  · change s.pc = target e + 0#64;rw [pc,BitVec.add_zero]
  · intro j hj
    change j < 3 at hj
    match j with
    | 0 => exact idx
    | 1 => exact ptr
    | 2 => exact out
  · intro n hn
    simp only [Lantern.Reference.ProduceInSlashing.argsList,child,List.mem_cons,List.not_mem_nil,or_false] at hn
    have lo := he.indexFit
    have hi := he.outFit
    unfold Fits at lo hi
    omega
  · change (s.reg 2).toNat %16 = 0;rw [held.sp];exact low.2
  · change 0x80000000+0 ≤ (s.reg 2).toNat ∧ (s.reg 2).toNat ≤ 0x100000000
    rw [held.sp];have := low.1;unfold RAMWindow at this;omega
  · have placed : Placed e.canRead e.base e.cpu.mem := ha.1.placed ▸ ha.2.1.placed
    change (s.reg 1).toNat%2 = 0
    rw [ra,pcNat placed (by decide)]
    have := placed.aligned;omega
  · exact fun q hw hi => (ha.2.2.1 q hi).2 hw
  · exact fun q hr => ha.2.1.readPerm q (cur.covers he hk hr)
  · change RAMWindow (addr p) (16+Lantern.Reference.ProduceInSlashing.total (child a p z))
    change z.size = Lantern.Reference.ProduceInSlashing.total (child a p z) at size
    unfold RAMWindow at win ⊢
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : p < 2^64)]
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : a.records < 2^64)] at win
    omega

end Lantern.Proofs.RISCV64.ProduceSlashed
