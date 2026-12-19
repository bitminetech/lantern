import LanternProofs.RISCV64.lantern_node_layout.Program
import LanternProofs.RISCV64.BeaconStateCopy.Steps

noncomputable section
namespace Lantern.Proofs.RISCV64.BeaconStateCopy

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.BeaconStateCopy
open Lantern.Reference.StateCopySize (Cursor Scan Part tableBytes cap addrPlus addrMinus addrMul addrNat leftShift rightShift notZero)
open Lantern.Reference.StateCopySize (byteIn)
open Lantern.Proofs.BeaconStateCopy
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)



variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n h pos x y : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {z : Part} {rs : List Part}

theorem retireUpper (m : SailMachine) (s : CPU) (h : StateAgrees canRead m s)
    (b : ScalarBoard m) (imm : BitVec 20) :
    Retired canRead m s 4 (tablePC imm) :=
  lantern_validator_room.retireGpr h b 4 _ 13 _ (run_UTYPE_AUIPC _ s (h.regs.next _) 13 imm)

theorem storeData (ha : admitted e m a) (h : Live e m a i u s)
    (even : i%2 = 0) (lim : i+4 ≤ 400) (d base : Reg) (off : BitVec 12)
    (wide : isRVC (half (reloc e.base a) i) = false) (dec : Dec32 (reloc e.base a) u i (publish d base off))
    (g : Grant a true p 8) (aligned : p % 8 = 0) (loc : s.reg base + off.signExtend 64 = addr p)
    (n : Nat) (small : n < 2^64) (val : s.reg d = addr n) :
    ∃ v t, Live e m a (i+4) v t ∧ Segment e u s v t [rwEvent e i true p] ∧
      (∀ k, t.reg k = s.reg k) ∧ ForkDataRoot.Wrote s.mem t.mem p 8 n := by
  have win := ramOfWord _ g.fits (fun j hj => ha.1.readableRAM _ (ha.2.1.writePerm _ (g.inside _ (by rw [← BitVec.ofNat_add];exact byteIn g.fits hj))).1)
  have rt : Retired e.canRead u s 4 (publish d base off) :=
    lantern_validator_room.retire_store_8 u s h.ready.agree h.ready.board 4 d base off
      (loc.symm ▸ win) (loc.symm ▸ addrAligned g.fits aligned)
  let t := {cpuAdvance s 4 with mem := store64Mem s.mem (addr p) (addr n)}
  have eq : cpuStep s (publish d base off) = t := by
    change {cpuAdvance s 4 with mem := store64Mem s.mem (s.reg base + off.signExtend 64) (s.reg d)} = _
    rw [loc,val]
  have same (q : Addr) (hw : ¬Within p 8 q) : t.mem q = s.mem q :=
    store64Mem_outside _ _ _ g.fits _ hw
  have outside (q : Addr) (hw : ¬Writable a q) : t.mem q = m q :=
    (same q (fun hq => hw (g.inside q hq))).trans (h.memory q hw)
  have code : Placed (reloc e.base a) e.canRead e.base t.mem := by
    have old := h.ready.code
    refine ⟨old.window,old.aligned,fun j hj => ?_,old.mapped⟩
    have q : image e (e.base+addr j) := by
      unfold image Within
      rw [ha.1.size,pcNat old hj];omega
    exact (same _ (fun hw => ha.2.1.dataApart _ (g.inside _ hw) q)).trans (old.loaded j hj)
  obtain ⟨v,hv,w⟩ := execute h.ready even lim _ wide dec rt rfl eq (advanceAt h.ready.pc 4)
    code (ev := rwEvent e i true p)
    (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,congrArg (fun q => [DataAccess.mk true q 8]) loc,rfl⟩)
  exact ⟨_,_,⟨hv,h.held,outside⟩,w,fun _ => rfl,
    ⟨(u64At_store64Mem _ _ _ g.fits).trans (addrNat small),same⟩⟩

theorem lowMul (x y : Addr) :
    mult_to_bits_half (l := 64) .Signed .Signed x y .Low = x*y := by
  rw [lantern_node_layout.mult_signed_low]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul,BitVec.toNat_ofNat,Nat.mod_mod]

def data : Touch → List DataAccess
  | .none => []
  | .read p => [⟨false,addr p,8⟩]
  | .write p => [⟨true,addr p,8⟩]
  | .byte wr p => [⟨wr,addr p,1⟩]
  | .pair wr p => [⟨wr,addr p,16⟩,⟨wr,addr (p+16),16⟩]
  | .repeatMove src dst n => [⟨false,addr src,n⟩,⟨true,addr dst,n⟩]

def observe (e : Env) (x : Tick) : Event := row e x.1 (low e) (data x.2)
def Prefix (e : Env) (s t : Final) (xs : List Tick) :=
  Segment e s.sail s.cpu t.sail t.cpu (xs.map (observe e))

theorem Prefix.join {s t r : Final} {xs ys : List Tick} (x : Prefix e s t xs) (y : Prefix e t r ys) :
    Prefix e s r (xs++ys) := by
  rw [Prefix,List.map_append]
  exact Segment.join x y

end Lantern.Proofs.RISCV64.BeaconStateCopy
