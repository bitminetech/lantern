import LanternProofs.X86_64.PtcVote.Scalar

namespace Lantern.X86_64.PtcVote

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.PtcVote Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {e : Env} {s t : Cpu} {m : Memory} {a : Args} {j i k n : Nat}

structure Values (m : Memory) (a : Args) (i n : Nat) (s : Cpu) : Prop where
  node : s.regs.get .rdi = addr a.node
  ptc : s.regs.get .rsi = addr a.ptc
  validator : s.regs.get .rdx = addr (key m a)
  present : s.regs.get .rcx = addr (present m a)
  available : s.regs.get .r8 = addr (available m a)
  record : s.regs.get .r9 = addr (record m a)
  ix : s.regs.get .r10 = addr i
  total : s.regs.get .rax = addr n
  out : s.regs.get .r11 = addr a.out

theorem Values.ofRegs (v : Values m a i n s) (eq : t.regs = s.regs) : Values m a i n t := by
  constructor <;> rw [eq]
  · exact v.node
  · exact v.ptc
  · exact v.validator
  · exact v.present
  · exact v.available
  · exact v.record
  · exact v.ix
  · exact v.total
  · exact v.out


structure Ready (e : Env) (m : Memory) (a : Args) (i n : Nat) (s : Cpu) (j : Nat)
    : Prop extends Values m a i n s where
  live : At e s j s.mem
  code : bytesLoaded (imageBytes a.preset) e.base s.mem

def Chain (e : Env) (m : Memory) (a : Args) (s t : Cpu) (l : Log) (acc : List DataAccess) : Prop :=
  ∀ l' acc', Runs e m a t l' acc' → Runs e m a s (l ++ l') (acc ++ acc')

def rwBit (a : Args) (k i : Nat) : List DataAccess :=
  [⟨false,addr (loc a k i),1⟩,⟨true,addr (loc a k i),1⟩]

theorem putBit (he : Entry m a) (ha : admitted e m a) (hi : i < size a) (hk : k < 4)
    (h : Ready e m a i n s j) (b : Bool)
    (ins : Enc a.preset j (bitOp b (disp a.preset k))) :
    ∃ t, Ready e m a i n t (j+8) ∧ Changed a k i b s.mem.read t.mem.read ∧
      Chain e m a s t [(e.base+addr j,bitOp b (disp a.preset k))] (rwBit a k i) := by
  obtain ⟨u,eq⟩ : ∃ u, u = step (bitOp b (disp a.preset k)) s := ⟨_,rfl⟩
  obtain ⟨ht,code,reg,val,acc⟩ := bitWrite he ha hi hk h.live h.code h.node h.ix b eq
  refine ⟨u,⟨h.toValues.ofRegs reg,ht,code⟩,val,?_⟩
  intro l xs tail
  exact prepend ha h.live h.code ins.1 ins.2 eq rfl rfl rfl acc tail

theorem compareMember (he : Entry m a) (hi : i < size a)
    (h : Ready e m a i n s (off a.preset 29)) (prog : Progress m a s.mem.read i)
    (eq : t = step op29 s) :
    At e t (off a.preset 33) s.mem ∧ t.regs = s.regs ∧
    Cc.eval .ne t.flags = decide (member m a i ≠ key m a) ∧
    accessOf op29 s = [⟨false,addr (a.ptc+i*8),8⟩] := by
  have pp : s.regs.get .rsi + s.regs.get .r10 * 8#64 = addr (a.ptc+i*8) := by
    rw [h.ptc,h.ix,← show addr 8 = 8#64 from rfl,← BitVec.ofNat_mul,← BitVec.ofNat_add]
  have hh : step op29 s =
      (s.setFlags (Flags.sub .q (s.mem.readSize .q (addr (a.ptc+i*8))) (s.regs.get .rdx) s.flags)).setRip (s.rip+4) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live.live]
    simp [X86.step,op29,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,pp] <;> rfl
  have v : s.mem.readSize .q (addr (a.ptc+i*8)) = addr (member m a i) := by
    rw [readSize_q_eq_ofNat_u64At s.mem s.mem.read _ (fun _ => rfl) (fitMember he hi)]
    exact congrArg addr (memberAt he hi (Progress.inputs he prog))
  rw [eq,hh,v,h.validator]
  refine ⟨?_,rfl,?_,?_⟩
  · exact h.live.same (len := 4) h.live.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl
  · simp only [Cpu.setRip,Cpu.setFlags,Cc.eval,Flags.sub,Flags.fromResult,Value.isZero,Flags.subResult,trunc_q]
    apply Bool.eq_iff_iff.mpr
    rw [Bool.not_eq_true',beq_eq_false_iff_ne,decide_eq_true_eq]
    have hz : addr (member m a i) - addr (key m a) = (0 : Val) ↔ member m a i = key m a := by
      rw [show ∀ x y : Val, x-y=0 ↔ x=y by intros;bv_omega,← BitVec.toNat_inj,
        BitVec.toNat_ofNat,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show member m a i < 2^64 from GetBalanceAfterWithdrawals.u64At_lt _ _),
        Nat.mod_eq_of_lt (show key m a < 2^64 from GetBalanceAfterWithdrawals.u64At_lt _ _)]
    exact not_congr hz
  · simp [accessOf,dataAccesses,operandAccess,op29,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,pp]

end Lantern.X86_64.PtcVote
