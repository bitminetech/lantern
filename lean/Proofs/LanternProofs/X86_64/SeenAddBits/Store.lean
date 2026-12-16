import LanternProofs.X86_64.SeenAddBits.Byte

namespace Lantern.X86_64.SeenAddBits

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.SeenAddBits Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {e : Env} {s t : Cpu} {m : Memory} {a : Args} {j i k n : Nat} {h : Lantern.Reference.Address}

theorem storeByte (he : Entry m a) (ha : admitted e m a) (hi : i < 256)
    (b : Cursor e m a i s 112) (val : (s.regs.get .rax).setWidth 8 = payload m a i) :
    ∃ t, At e t 117 t.mem ∧ bytesLoaded (imageBytes a.preset) e.base t.mem ∧
      Filled m a t.mem.read (i+1) ∧ t.regs = s.regs ∧
      Path e m a s t [(e.base+addr 112,op112)] [⟨true,addr (dest m a+64+i),1⟩] := by
  have H := b.live
  let p := dest m a+64+i
  have loc : s.regs.get .r9 + s.regs.get .r10 + 64 = addr p := by
    rw [b.ptr,b.num,BitVec.add_assoc,BitVec.add_comm (addr i),← BitVec.add_assoc]
    unfold p addr;rw [BitVec.ofNat_add,BitVec.ofNat_add];rfl
  have acc : accessOf op112 s = [⟨true,addr p,1⟩] := by
    rw [← loc];simp [accessOf,dataAccesses,operandAccess,op112,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 by rfl] <;> rfl
  obtain ⟨t,eq⟩ : ∃ t, t = step op112 s := ⟨_,rfl⟩
  have mem : t.mem = s.mem.writeSize .b (addr p) (s.getReg .b .rax) := by
    rw [eq,emitStep H.live,loc];rfl
  have rest : ∀ q, q ≠ addr p → t.mem.read q = s.mem.read q := by
    intro q ne;rw [mem];apply writeN_read_outside _ _ _ _ 1
    intro j hj;rw [show j = 0 by omega];simpa using ne
  have post := b.progress.extend (g := t.mem.read) he hi (by rw [mem,emitValue,val]) rest
  refine ⟨t,?_,⟨b.code.1,fun z => ⟨(b.code.2 z).1,?_⟩⟩,post,by rw [eq,emitStep H.live];rfl,
    fun _ _ run => prepend ha H b.code (enc112 _).1 (enc112 _).2 eq rfl rfl rfl acc run⟩
  · rw [eq,emitStep H.live]
    refine ⟨H.live,?_,rfl,H.regs,H.direction,H.fp⟩
    change s.rip + 5#64 = _
    rw [H.pc,BitVec.add_assoc,show (5#64) = addr 5 from rfl,← BitVec.ofNat_add]
  · have inCode : Lantern.Proofs.X86_64.Contract.code e (e.base + addr z.val) := by
      unfold Lantern.Proofs.X86_64.Contract.code
      rw [ha.1.size,BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by have : z.val < (imageBytes a.preset).size := z.isLt; have := bodySize a.preset;have := small a.preset;omega)]
      exact z.isLt
    rw [rest (e.base + addr z.val) (fun heq => ha.2.2.dataApart _ (by rw [heq];exact he.byteOut hi) inCode)]
    exact (b.code.2 z).2

end Lantern.X86_64.SeenAddBits
