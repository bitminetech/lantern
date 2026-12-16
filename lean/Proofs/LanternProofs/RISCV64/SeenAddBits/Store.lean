import LanternProofs.RISCV64.SeenAddBits.Byte

noncomputable section
namespace Lantern.Proofs.RISCV64.SeenAddBits

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.SeenAddBits
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br mulOp mulhuOp)
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {canRead : Addr → Nat → Bool} {p : Preset}

open lantern_store_size (retireReturn evenMask retireSll retireSrl retireAddi)
open lantern_initialize_beacon_state_from_eth1_size (mulLowExact)
variable {e : Env} {u v : SailMachine} {s t : CPU} {i j k n : Nat}
  {m : Lantern.Reference.Memory} {a : Args} {h : Addr}

set_option maxHeartbeats 1600000

theorem storeByte (he : Entry m a) (ha : admitted e m a) (hi : i < 256)
    (h : Ready e a.preset 120 u s) (eq : s.reg 29 + (64#12).signExtend 64 = addr (dest m a+64 + i))
    (c : Filled m a s.mem i) (val : (s.reg 28).setWidth 8 = payload m a i) :
    let post := writeMem1 s.mem (addr (dest m a+64 + i)) ((s.reg 28).setWidth 8)
    let t := {cpuAdvance s 4 with mem := post}
    ∃ v, Fragment e u s v t (wb e 120 (dest m a+64 + i)) ∧ Ready e a.preset 124 v t ∧
      Filled m a t.mem (i+1) := by
  intro post t
  let imm := 64#12
  have hw := he.byteOut hi
  have ram : RAMWindow (s.reg 29 + imm.signExtend 64) 1 :=
    eq.symm ▸ ha.1.readableRAM _ (ha.2.1.writePerm _ hw).1
  obtain ⟨w,rw',bw,aw,sys'⟩ := retireByte u s h.agree h.board 29 28 imm ram
  have st : Retired e.canRead u s 4 i120 := ⟨w,rw',bw,aw,sys'⟩
  have cpu : cpuStep s i120 = t := by
    change {cpuAdvance s 4 with mem := writeMem1 s.mem (s.reg 29 + imm.signExtend 64) ((s.reg 28).setWidth 8)} = _
    rw [eq]
  have frame : ∀ q, q ≠ addr (dest m a+64 + i) → post q = s.mem q :=
    fun q hn => by simp [post,writeMem1,hn,Ne.symm hn]
  have code : Placed a.preset e.canRead e.base post := by
    refine ⟨h.code.window,h.code.aligned,?_,h.code.mapped⟩
    intro z hz
    have im : image e (e.base + addr z) := by
      have := len a.preset
      have no := h.code.window.noWrap
      unfold image Within
      rw [ha.1.size,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : z < 2^64),
        Nat.mod_eq_of_lt (by omega)]
      omega
    exact (frame _ (fun heq => ha.2.1.dataApart _ (heq.symm ▸ hw) im)).trans (h.code.loaded z hz)
  obtain ⟨v,frag,rdy⟩ := exec32 h (by decide) (by cases a.preset <;> decide) _ (by cases a.preset <;> decide) (decode120 _ _ h.board) st rfl cpu (ev := wb e 120 (dest m a+64 + i))
    (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun x => [DataAccess.mk true x 1]) eq,rfl⟩) (j := 124)
    (advanceAt (s := s) h.pc 4) code h.saved
  exact ⟨v,frag,rdy,c.extend he hi (by simp [t,post,writeMem1];exact val) frame⟩

end Lantern.Proofs.RISCV64.SeenAddBits
