import LanternProofs.X86_64.AppendPendingDeposit.Steps

namespace Lantern.X86_64.AppendPendingDeposit

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.AppendPendingDeposit Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 5000000


set_option maxRecDepth 12000



variable {e : Env} {m : Memory} {a : Args} {s : Cpu}

def mark (e : Env) (a : Args) (off : Nat) (op : Instr) := (e.base+addr (cut (shape a)+off),op)

def copyLog (e : Env) (a : Args) (n : Nat) : Log :=
  List.replicate (n+1) (mark e a 41 copyByte) ++ [mark e a 43 zeroStatus,mark e a 45 returnInstr]

def copyAccess (e : Env) (a : Args) (j n : Nat) : List DataAccess :=
  match n with
  | 0 => [⟨false,e.cpu.regs.get .rsp,8⟩]
  | t+1 => ⟨false,addr (a.deposit+j),1⟩ :: ⟨true,addr (dst a+j),1⟩ :: copyAccess e a (j+1) t

theorem complete (ha : admitted e m a) (ok : sufficient a)
    (h : At e s (cut (shape a)+43) s.mem) (filled : Filled m a 192 s.mem.read) :
    Runs e m a s [mark e a 43 zeroStatus,mark e a 45 returnInstr] [⟨false,e.cpu.regs.get .rsp,8⟩] := by
  let t := step zeroStatus s
  obtain ⟨l,mem,pc,df,v,g⟩ := Lantern.Proofs.X86_64.lantern_app_fork.step_i34 s h.live
  have ht : At e t (cut (shape a)+45) s.mem := by
    refine ⟨l,?_,mem,?_,(g _ (by decide)).trans h.sp,df.trans h.direction,(zeroFP h.live).trans h.fp⟩
    · rw [show t.rip = _ from pc,h.pc,BitVec.add_assoc,← show addr 2 = 2#64 from rfl,← BitVec.ofNat_add]
    · intro r hr
      exact (g _ (by simp [sysvCalleeSaved] at hr;rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans (h.saved _ hr)
  have last := done ha _ (by cases shape a <;> rfl) (by unfold bodyLen;omega) t ht 0 v (filled.finish ok)
  exact prepend ha h (loaded ha filled.frame) (op := zeroStatus) (by cases shape a <;> rfl)
    (by change cut _+43+2 ≤ cut _+52;omega) rfl rfl rfl rfl (items := []) rfl last

theorem copy (ha : admitted e m a) (he : Entry m a) (ok : sufficient a)
    (n j : Nat) (total : j+n=192) (s : Cpu)
    (h : At e s (cut (shape a)+41) s.mem) (filled : Filled m a j s.mem.read)
    (cx : s.regs.get .rcx = addr n) (src : s.regs.get .rsi = addr (a.deposit+j))
    (dstReg : s.regs.get .rdi = addr (dst a+j)) :
    Runs e m a s (copyLog e a n) (copyAccess e a j n) := by
  induction n generalizing j s with
  | zero =>
    have z : s.regs.get .rcx = 0 := cx
    have stepEq := step_copyByte_done s h.live z
    let t := step copyByte s
    have ht : At e t (cut (shape a)+43) t.mem := by
      unfold t;rw [stepEq]
      refine ⟨h.live,?_,rfl,h.saved,h.sp,h.direction,h.fp⟩
      change s.rip + 2#64 = _
      rw [h.pc,BitVec.add_assoc,← show addr 2 = 2#64 from rfl,← BitVec.ofNat_add]
    have tail := complete ha ok ht (by unfold t;rw [stepEq];exact (show j=192 by omega) ▸ filled)
    have acc : accessOf copyByte s = [] := by simp [accessOf,dataAccesses,copyByte,z]
    exact prepend ha h (loaded ha filled.frame) (op := copyByte) (by cases shape a <;> rfl)
      (by change cut _+41+2 ≤ cut _+52;omega) rfl rfl rfl rfl acc tail
  | succ n ih =>
    have nz : s.regs.get .rcx ≠ 0 := by
      rw [cx];intro hz
      have ht := congrArg BitVec.toNat hz
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at ht
      simp at ht
    let t := step copyByte s
    have stepEq := step_copyByte_iter s h.live nz h.direction
    have ht : At e t (cut (shape a)+41) t.mem := by
      unfold t;rw [stepEq]
      refine ⟨h.live,h.pc,rfl,?_,?_,h.direction,h.fp⟩
      · intro g hg
        apply Eq.trans _ (h.saved g hg)
        simp [sysvCalleeSaved] at hg
        rcases hg with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [regs_set_ne]
      · apply Eq.trans _ h.sp
        simp [regs_set_ne]
    have read : s.mem.readSize .b (s.regs.get .rsi) = (m (addr (a.deposit+j))).zeroExtend 64 := by
      rw [src]
      simp only [Mem.readSize,Size.bytes,Mem.readN,filled.source he (by omega : j < 192)]
      simp [BitVec.zeroExtend]
    have next : Filled m a (j+1) t.mem.read := by
      unfold t;rw [stepEq,read,dstReg]
      apply filled.more he ok (by omega)
      · intro k hk
        have : k = 0 := by omega
        subst k;exact write_b_read_same _ _ _
      · intro p hp
        apply write_b_read_ne
        intro eq;apply hp;rw [eq]
        have fit := he.dstFit ok
        unfold Fits at fit
        unfold Within
        rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
        omega
    have tail : Runs e m a t (copyLog e a n) (copyAccess e a (j+1) n) := by
      apply ih (j+1) (by omega) t ht next
      · unfold t;rw [stepEq];simp only [regs_set_same,cx]
        change addr (n+1) - addr 1 = addr n
        unfold addr;rw [BitVec.ofNat_add,BitVec.add_sub_cancel]
      · unfold t;rw [stepEq];simp [regs_set_ne,regs_set_same,src,addr,BitVec.ofNat_add,BitVec.add_assoc]
      · unfold t;rw [stepEq];simp [regs_set_ne,regs_set_same,dstReg,addr,BitVec.ofNat_add,BitVec.add_assoc]
    have acc : accessOf copyByte s =
        [⟨false,addr (a.deposit+j),1⟩,⟨true,addr (dst a+j),1⟩] := by
      simp [accessOf,copyByte,dataAccesses,src,dstReg,Size.bytes,show (s.regs.get .rcx = 0#64) ↔ False from iff_false_intro nz]
    rw [copyLog,List.replicate_succ,List.cons_append]
    exact prepend ha h (loaded ha filled.frame) (op := copyByte) (by cases shape a <;> rfl)
      (by change cut _+41+2 ≤ cut _+52;omega) rfl rfl rfl rfl acc tail

end Lantern.X86_64.AppendPendingDeposit
