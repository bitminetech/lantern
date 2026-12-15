import LanternProofs.RlpHeaderStores
import LanternProofs.X86_64.RlpHeader.Loop

namespace Lantern.Proofs.X86_64.RlpHeader

open X86 Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.RlpHeader Lantern.Models
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 4096
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false

variable {forward : Bool}


open Lantern.Proofs.RlpHeader
variable {e : Env} {m : Memory} {a : Args} {s : Cpu}

def shifted (s : Cpu) : Cpu :=
  let v := get s .rax >>> (8 : Nat)
  next {put s .rax v with
    flags := Flags.shiftFlags .shr .q (get s .rax) v 8
      (s.oracle.bits s.oracle.cursor) (s.oracle.bits (s.oracle.cursor+1))
      (s.oracle.bits (s.oracle.cursor+2)) s.flags
    oracle := {s.oracle with cursor := s.oracle.cursor+3}} 4

theorem scaleStep (s : Cpu) (h : Live s) : step shrink s = shifted s := by
  rw [step_shift_reg_nonzero _ _ _ _ h (by decide)]
  simp [shifted,get,getReg_q,Value.writeView,trunc_q,show Flags.shiftCount .q 8#8 = 8 by decide]

theorem At.scale {i : Nat} (p : At e s i) : At e (shifted s) (i+4) :=
  (((p.write (d := .rax) (by simp [kept,sysvCalleeSaved]) (get s .rax >>> (8:Nat))).flags
    (f := Flags.shiftFlags .shr .q (get s .rax) (get s .rax >>> (8:Nat)) 8
      (s.oracle.bits s.oracle.cursor) (s.oracle.bits (s.oracle.cursor+1))
      (s.oracle.bits (s.oracle.cursor+2)) s.flags) rfl).oracle
        {s.oracle with cursor := s.oracle.cursor+3}).next 4

theorem getShift (s : Cpu) (g : GPR) :
    get (shifted s) g = get (put s .rax (get s .rax >>> (8:Nat))) g := rfl

theorem subImmStep (s : Cpu) (d : GPR) (k : Word) (h : Live s) :
    step (binImm .sub d k) s = subResult s d k 4 := by
  rw [step_sub_reg_imm _ _ _ h, getReg_q]
  simp [subResult, Flags.subResult, Value.writeView]

theorem addImmStep (s : Cpu) (d : GPR) (k : Word) (h : Live s) :
    step (binImm .add d k) s = addResult s d k 4 := by
  simp [step, Cpu.stopped, h, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip, getReg_q, trunc_q,
    Value.writeView, Flags.addResult,addResult]

theorem nonzero (s : Cpu) :
    Cc.ne.eval (shifted s).flags = !((get s .rax >>> (8 : Nat)) == 0) := by
  change (!(Value.isZero .q (get s .rax >>> (8:Nat)))) = _
  simp [Value.isZero,trunc_q]

theorem storeByteStep (s : Cpu) (r : GPR) (h : Live s) :
    step (storeByte r) s = next {s with mem := s.mem.writeSize .b (get s .rcx) (get s r)} 2 := by
  rw [storeByte,step_mov_mem_reg .b _ r h rfl]
  simp [Ea.addr,Ea.offset,Cpu.getReg,Value.trunc,Mem.writeSize,Size.bytes,Mem.writeN,
    show Size.b.mask.setWidth 8 = BitVec.allOnes 8 by decide,BitVec.and_allOnes,get]
  rw [show 255#8 = BitVec.allOnes 8 by decide,BitVec.and_allOnes]

def byteAccess (p : Nat) : DataAccess := ⟨true,addr p,1⟩

theorem saveByte (he : Entry m a) (ha : admitted forward e m a) {i : Nat}
    (pos : At e s i) (src : GPR) (op : instrAt forward i = some (storeByte src))
    (fits : i+2 ≤ 63) {j v : Nat} (le : j ≤ 8) (ptr : get s .rcx = addr (port a j))
    (val : get s src = addr v) (fr : Framed m a s.mem.read) :
    ∃ t, At e t (i+2) ∧ (∀ k, get t k = get s k) ∧
      ByteStore s.mem.read t.mem.read (port a j) (UInt8.ofNat v) ∧
      Fragment forward e s t [i] [byteAccess (port a j)] := by
  let t := next {s with mem := s.mem.writeSize .b (addr (port a j)) (addr v)} 2
  have sem : step (storeByte src) s = t := by rw [storeByteStep _ _ pos.frame.live,ptr,val]
  have st : ByteStore s.mem.read t.mem.read (port a j) (UInt8.ofNat v) := by
    refine ⟨?_,fun q h => ?_⟩
    · simp [t,next,Mem.writeSize,Mem.writeN,Size.bytes,Mem.read_write_same]
      <;> rfl
    · simp [t,next,Mem.writeSize,Mem.writeN,Size.bytes,Mem.read_write_ne _ _ _ _ h]
  have fm : Framed m a t.mem.read := fun q hq =>
    (st.outside q (fun eq => hq (eq.symm ▸ inPort he le))).trans (fr q hq)
  refine ⟨t,⟨⟨?_,pos.frame.live,pos.frame.float,pos.frame.regs,pos.frame.direction⟩,
    nextRip pos.pc 2⟩,fun _ => rfl,st,single ha pos op fits sem ?_ ⟨rfl,rfl⟩⟩
  · rw [ha.1.loaded];exact afterStore ha fm
  · simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, Size.bytes,byteAccess,← ptr,get]


end Lantern.Proofs.X86_64.RlpHeader
