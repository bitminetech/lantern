import LanternProofs.RlpUint256Stores
import LanternProofs.ARM64.lantern_rlp_uint256.Steps

namespace Lantern.Proofs.ARM64.lantern_rlp_uint256

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.RlpUint256 Lantern.Models
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.RlpUint256
variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State}


open EthLib.Base.ByteOrder

abbrev octet (dst base : Nat) : Instr :=
  .ldr .W32 .B8 false (r dst) (.Offset (r base) 0)

private theorem loadOctet (p : Program) (s : State) (dst base : Nat)
    (hc : s.mem.canRead (get s base) 1 = true) :
    p.evalInst (octet dst base) s =
      (put s dst ((s.mem.read8 (get s base)).zeroExtend 64)).advancePC := by
  change s.mem.canRead (s.readReg64 (.gpr (BitVec.ofNat 5 base))) 1 = true at hc
  simp [Program.evalInst,execInstWithSvc,execLdr,checkAddrSPAligned,checkRegSPAligned,
    evalAddrMode,AddrMode.baseReg,MemWidth.bytes,Memory.readSized,argReg,hc,State.writeReg]
  rfl


theorem takeByte (he : Entry m a) (ha : admitted e m a) {i : Fin 30} (pos : At e s i.val)
    (op : instrs[i.val]! = readByteInst) {j : Nat} (hj : j < 32)
    (ptr : get s 13 = addr (a.view+j)) (fr : Framed m a s.mem.read8) :
    let t := (put s 9 (addr (digit (value m a) j))).advancePC
    At e t (i.val+1) ∧ Fragment e s t [readEvent e i.val (a.view+j)] := by
  intro t
  have can : s.mem.canRead (get s 13) 1 = true := by
    rw [ptr];exact pos.frame.read _ (ha.2.readPerm _ (readByte he hj))
  have sem : eval e.prog i.val s = t := by
    unfold eval
    rw [op]
    change e.prog.evalInst (octet 9 13) s = _
    rw [loadOctet _ _ _ _ can,ptr,sourceByte he fr hj]
  refine ⟨(pos.write (d := 9) (by decide) _).next,
    fragmentStep ha.1 pos.frame.code (pos.frame.running.trans ha.2.running) pos.pc
      (by rw [op];rfl) (by rw [op];rfl) sem ?_⟩
  rw [op]
  refine Event.mk.injEq .. |>.mpr ⟨pos.pc,pos.frame.stack,?_,rfl⟩
  change [DataAccess.mk false (get s 13 + 0#64) 1] = _
  rw [BitVec.add_zero,ptr]

end Lantern.Proofs.ARM64.lantern_rlp_uint256
