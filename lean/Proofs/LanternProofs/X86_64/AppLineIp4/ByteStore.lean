import LanternProofs.X86_64.AppLineIp4.Digits

namespace Lantern.X86_64.AppLineIp4

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.AppLineIp4 Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.X86_64.lantern_node_size (shift shlStep shrStep)

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

set_option maxHeartbeats 4000000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : Cpu} {i n k : Nat} {bs : List Byte}

theorem storeByte (he : Entry m a) (ha : admitted e m a) (h : LiveAt e 71 s)
    (x : Byte) (xs : List Byte) (hi : n < count a) (pr : Progress m a s.mem.read n (x::bs))
    (loc : s.regs.get .rsi + s.regs.get .r8 + 8#64 = addr (dst a+n))
    (val : s.regs.get .r10 = addr (pack (x::xs))) (tail : Trail)
    (next : ∀ b, LiveAt e 76 b → b.regs = s.regs →
      Progress m a b.mem.read (n+1) bs → Play e m a b tail) :
    Play e m a s (cons e 71 i71 [⟨true,addr (dst a+n),1⟩] (tail)) := by
  have bd := bounds he
  have hw : Writable a (addr (dst a+n)) := .inr (inRange (by omega) hi)
  obtain ⟨b,hb⟩ : ∃ b, b = step i71 s := ⟨_,rfl⟩
  have B : At e b 76 b.mem := by
    rw [hb,i71Step h.atPC.live]
    exact ⟨h.atPC.live,by rw [Cpu.setRip_rip,h.atPC.pc,BitVec.add_assoc];rfl,rfl,
      h.atPC.regs,h.atPC.direction,h.atPC.fp⟩
  have bm : b.mem = s.mem.writeSize .b (addr (dst a+n)) (addr (pack (x::xs)) &&& Size.b.mask) := by
    rw [hb,i71Step h.atPC.live,loc]
    simp [Cpu.setRip,Cpu.writeMem,Cpu.getReg,Value.trunc,val]
  have mask : (addr (pack (x::xs)) &&& Size.b.mask).setWidth 8 = x := by
    apply Eq.trans _ (packByte x xs)
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth,BitVec.toNat_and,
      show Size.b.mask.toNat = 2^8-1 from rfl,Nat.and_two_pow_sub_one_eq_mod]
    omega
  have outside : ∀ q, q ≠ addr (dst a+n) → b.mem.read q = s.mem.read q := by
    intro q ne;rw [bm];apply writeN_read_outside _ _ _ _ 1
    intro i hi;rw [show i = 0 by omega];simpa using ne
  have done : Progress m a b.mem.read (n+1) bs := by
    apply pr.advance he hi _ outside
    rw [bm]
    simp [Mem.writeSize,Mem.writeN,Mem.write,Mem.read,mask]
  have code := h.code
  have img : bytesLoaded (imageBytes) e.base b.mem := by
    refine ⟨code.1,fun j => ⟨(code.2 j).1,?_⟩⟩
    have inCode : Lantern.Proofs.X86_64.Contract.code e (e.base + addr j.val) := by
      unfold Lantern.Proofs.X86_64.Contract.code
      rw [ha.1.size,BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by have : j.val < (imageBytes).size := j.isLt; have := bodySize;omega)]
      exact j.isLt
    rw [outside (e.base + addr j.val) (fun eq => ha.2.dataApart _ (by rw [eq];exact hw) inCode)]
    exact (code.2 j).2
  have obs : accessOf i71 s = [⟨true,addr (dst a+n),1⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i71,Ea.addr,Ea.offset,Scale.toVal,loc]
  exact pre ha h enc71 hb rfl rfl rfl _ obs tail (next b ⟨B,img⟩ (by rw [hb,i71Step h.atPC.live];rfl) done)

end Lantern.X86_64.AppLineIp4
