import LanternProofs.RlpHeaderStores
import LanternProofs.RISCV64.RlpHeader.Loop

namespace Lantern.Proofs.RISCV64.RlpHeader

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.RlpHeader Lantern.Models
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.RISCV64.lantern_node_pending (addi)

set_option maxRecDepth 20000
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false

variable {forward : Bool}


variable {e : Env} {ref : Lantern.Reference.Memory} {a : Args} {b : SailMachine} {s : CPU}

open Lantern.Proofs.RlpHeader


def byteEvent (e : Env) (i p : Nat) : Event := ⟨pcAt e i,get e.cpu 2,[⟨true,addr p,1⟩],none⟩

theorem saveByte (he : Entry ref a) (ha : admitted forward e ref a) {i : Fin 19}
    (pos : At forward e b s i.val) (src : Reg) (op : atIns forward i.val = storeByte src)
    {j v : Nat} (le : j ≤ 8) (ptr : get s 28 = addr (port a j)) (val : get s src = addr v) :
    ∃ n t, At forward e n t (i.val+1) ∧ (∀ k, get t k = get s k) ∧
      ByteStore s.mem t.mem (port a j) (UInt8.ofNat v) ∧
      Fragment e b s n t [byteEvent e i.val (port a j)] := by
  have loc : s.reg 28 + (0#12).signExtend 64 = addr (port a j) := by
    change get s 28 + 0#64 = _
    rw [BitVec.add_zero,ptr]
  have win : RAMWindow (s.reg 28 + (0#12).signExtend 64) 1 := by
    rw [loc,port,show addr (a.out+(23-j)) = addr a.out + addr (23-j) from BitVec.ofNat_add ..]
    exact ha.2.2.2.offset (by omega)
  have retired : Retired e.canRead b s 4 (atIns forward i.val) := by
    rw [op];exact retireByte b s pos.core.agrees pos.core.board 28 src 0 win
  obtain ⟨n,run,board,ag,sys⟩ := retired
  let x := (UInt8.ofNat v).toBitVec
  let t := {cpuAdvance s 4 with mem := writeMem1 s.mem (addr (port a j)) x}
  have sem : cpuStep s (atIns forward i.val) = t := by
    rw [op]
    change {cpuAdvance s 4 with mem := writeMem1 s.mem (s.reg 28 + (0#12).signExtend 64) ((get s src).setWidth 8)} = _
    rw [loc,val]
    have eq : (addr v).setWidth 8 = x := by
      change (BitVec.ofNat 64 v).setWidth 8 = BitVec.ofNat 8 v
      rw [← BitVec.toNat_inj,BitVec.toNat_setWidth,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
        Nat.mod_mod_of_dvd _ (by decide : 2^8 ∣ 2^64)]
    rw [eq]
  rw [sem] at ag
  have st : ByteStore s.mem t.mem (port a j) (UInt8.ofNat v) :=
    ⟨by simp [t,x,writeMem1],fun q h => by simp [t,writeMem1,h]⟩
  have placed : Placed forward e.canRead e.base t.mem := by
    refine ⟨pos.core.placed.window,pos.core.placed.aligned,?_,pos.core.placed.mapped⟩
    intro d hd
    have hi : image e (e.base + addr d) := by
      unfold image Within
      rw [pcNat pos.core.placed hd,ha.1.size];omega
    apply Eq.trans _ (pos.core.placed.loaded d hd)
    apply st.outside
    intro eq
    exact ha.2.1.dataApart _ (inPort he le) (eq ▸ hi)
  refine ⟨n,t,⟨⟨board,ag,pos.core.sys.trans sys,placed,pos.core.keptReg⟩,increment pos.pc⟩,
    fun _ => rfl,st,fragmentStep pos run (by rw [op];rfl) sem.symm ag ?_⟩
  refine Event.mk.injEq .. |>.mpr ⟨pos.pc,pos.core.keptReg _ (by decide),?_,rfl⟩
  rw [op]
  change [DataAccess.mk true (s.reg 28 + (0#12).signExtend 64) 1] = _
  rw [loc]

theorem addImm {i : Fin 19} (pos : At forward e b s i.val) (rd rs : Reg) (v : BitVec 12)
    (op : atIns forward i.val = addi rd rs v) (dead : ¬kept rd) (value : Addr)
    (eq : get s rs + v.signExtend 64 = value) :
    ∃ n, At forward e n (aluCpu s rd value) (i.val+1) ∧
      Fragment e b s n (aluCpu s rd value) [quietEvent e i.val] := by
  refine liftALU pos (by rw [op];exact retireAddi _ _ pos.core.agrees pos.core.board ..)
    (by rw [op];rfl) (by rw [op];rfl) rd value dead ?_
  rw [op,← eq];rfl


end Lantern.Proofs.RISCV64.RlpHeader
