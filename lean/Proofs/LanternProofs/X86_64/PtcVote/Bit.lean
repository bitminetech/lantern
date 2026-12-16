import LanternProofs.X86_64.PtcVote.Steps

namespace Lantern.X86_64.PtcVote

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.PtcVote Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {e : Env} {s t : Cpu} {m : Memory} {a : Args} {j i k : Nat}

def bitAddr (s : Cpu) (n : Nat) := s.regs.get .rdi + addr n + (s.regs.get .r10).sshiftRight 3
def edit (b : Bool) (x : Val) (n : Nat) : Val :=
  Value.trunc .b (if b then x ||| ((1 : Val) <<< n) else x &&& ~~~((1 : Val) <<< n))

theorem bitStep (b : Bool) (n : Nat) (h : s.ms = none)
    (can : canonical (bitAddr s n) = true) :
    let x := s.mem.readSize .b (bitAddr s n)
    let ix := (s.regs.get .r10).toNat % 8
    let t := s.undefBit.2.undefBit.2.undefBit.2.undefBit.2
    let f := {s.flags with
      cf := x.getLsbD ix, pf := s.undefBit.1,
      af := s.undefBit.2.undefBit.1, sf := s.undefBit.2.undefBit.2.undefBit.1,
      of := s.undefBit.2.undefBit.2.undefBit.2.undefBit.1}
    step (bitOp b n) s = ((t.setFlags f).writeMem .b (bitAddr s n) (edit b x ix)).setRip (s.rip+8) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  unfold bitAddr at *
  cases b <;> simp [X86.step,bitOp,hlive,Op.lockIllegal,getReg_q,Cpu.readMem,bitStringByte,
    Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,edit,show ∀ x, Value.sext .q x = x by intro x; simp [Value.sext,trunc_q,show ~~~(Size.q.mask) = 0 from rfl],can]
  all_goals rfl

theorem address (_he : Entry m a) (hi : i < size a)
    (node : s.regs.get .rdi = addr a.node) (ix : s.regs.get .r10 = addr i) :
    bitAddr s (disp a.preset k) = addr (loc a k i) := by
  have := sizes a
  have sh : (addr i).sshiftRight 3 = addr (i / 8) := by
    have eq : (addr i).toInt = (i : Int) := by
      rw [BitVec.toInt_eq_toNat_cond,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64)]
      split <;> omega
    rw [BitVec.sshiftRight_eq,eq]
    rw [Int.shiftRight_eq_div_pow]
    change BitVec.ofInt 64 (↑i / ↑(8 : Nat)) = _
    rw [← Int.natCast_ediv,BitVec.ofInt_natCast]
  rw [bitAddr,node,ix,sh,disp,sizeLimit,← BitVec.ofNat_add,← BitVec.ofNat_add,loc,base,span]
  simp only [Nat.add_assoc]

theorem bitWrite (he : Entry m a) (ha : admitted e m a) (hi : i < size a)
    (hk : k < 4) (h : At e s j s.mem)
    (code : bytesLoaded (imageBytes a.preset) e.base s.mem)
    (node : s.regs.get .rdi = addr a.node) (ix : s.regs.get .r10 = addr i)
    (b : Bool) (eq : t = step (bitOp b (disp a.preset k)) s) :
    At e t (j+8) t.mem ∧ bytesLoaded (imageBytes a.preset) e.base t.mem ∧
    t.regs = s.regs ∧ Changed a k i b s.mem.read t.mem.read ∧
    accessOf (bitOp b (disp a.preset k)) s =
      [⟨false,addr (loc a k i),1⟩,⟨true,addr (loc a k i),1⟩] := by
  have ptr := address (k := k) he hi node ix
  have ok := nodeField (field he hi hk).1
  have can := ha.2.1 _ ok
  have stepEq := bitStep b _ h.live (ptr.symm ▸ can)
  have val : Changed a k i b s.mem.read t.mem.read := by
    have bm : t.mem = s.mem.writeSize .b (addr (loc a k i))
        (edit b (s.mem.readSize .b (addr (loc a k i))) (i % 8)) := by
      have := sizes a
      rw [eq,stepEq,ptr,ix,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64)]
      rfl
    constructor
    · rw [bm]
      cases b <;> simp [Mem.writeSize,Mem.writeN,Mem.write,Mem.read,edit,Value.trunc,
        Mem.readSize,Mem.readN,Size.bytes,replace,mask,
        show Size.b.mask.setWidth 8 = BitVec.allOnes 8 from rfl]
      all_goals exact (show ∀ z : BitVec 8, z &&& 255#8 = z by decide) _
    · intro q ne;rw [bm];apply writeN_read_outside _ _ _ _ 1
      intro j hj;rw [show j = 0 by omega];simpa using ne
  refine ⟨?_,⟨code.1,fun z => ⟨(code.2 z).1,?_⟩⟩,?_,val,?_⟩
  · rw [eq,stepEq]
    refine ⟨h.live,?_,rfl,h.regs,h.direction,h.fp⟩
    change s.rip + 8#64 = _
    rw [h.pc,BitVec.add_assoc,show (8#64) = addr 8 from rfl,← BitVec.ofNat_add]
  · have inCode : Lantern.Proofs.X86_64.Contract.code e (e.base + addr z.val) := by
      unfold Lantern.Proofs.X86_64.Contract.code
      rw [ha.1.size,BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by have : z.val < (imageBytes a.preset).size := z.isLt; have := bodySize a.preset;have := small a.preset;omega)]
      exact z.isLt
    rw [val.frame _ (by intro hq; rw [hq] at inCode; exact ha.2.2.dataApart _ (.inl ok) inCode)]
    exact (code.2 z).2
  · rw [eq,stepEq];rfl
  · rw [← ptr]
    cases b <;> simp [accessOf,dataAccesses,bitOp,bitStringByte,bitAddr,Ea.addr,Ea.offset,
      getReg_q,show Scale.s1.toVal = 1 from rfl,
      show ∀ x, Value.sext .q x = x by intro x; simp [Value.sext,trunc_q,show ~~~(Size.q.mask) = 0 from rfl]]

end Lantern.X86_64.PtcVote
