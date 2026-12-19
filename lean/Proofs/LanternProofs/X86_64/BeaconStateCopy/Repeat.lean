import LanternProofs.X86_64.BeaconStateCopy.Support
namespace Lantern.X86_64.BeaconStateCopy

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.BeaconStateCopy
open Lantern.Reference.StateCopySize (Cursor Scan Part tableBytes cap addrPlus addrMinus addrMul addrNat leftShift rightShift notZero)
open Lantern.Reference.StateCopySize (byteIn)
open Lantern.Reference.StateCopySize (rounded limitTest sumOver allottedLt spaceEq spaceLt)
open Lantern.Proofs.BeaconStateCopy Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Lantern.Proofs.X86_64.lantern_node_eth1_check
  (slot sp retAddr push pop subSp addSp moveSp pushState popState pushStep popStep subStep addStep
    savedWords frameMemory frameWord frameReturnWord stackHeight addrSlot writeOutside)

variable {e : Env} {m : Memory} {a : Args} {s b : Cpu} {i : Nat}

open Lantern.Proofs.X86_64.lantern_node_eth1_check
  (putRegSame putRegOther setRegSame setRegOther setSp put returned retStep retInst)

open Lantern.Proofs.StoreCopy (Moved)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {src dst len idx off : Nat}

private theorem step_i549_iter (s : Cpu) (live : s.ms = none)
    (nz : s.regs.get .rcx ≠ 0) (df : s.flags.df = false) :
    X86.step i549 s =
      { s with
        regs := ((s.regs.set .rsi (s.regs.get .rsi + 1#64)).set .rdi (s.regs.get .rdi + 1#64)).set .rcx
          (s.regs.get .rcx - 1#64)
        mem := s.mem.writeSize .b (s.regs.get .rdi) (s.mem.readSize .b (s.regs.get .rsi)) } := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, live]
  have nz' : (s.regs.get .rcx == 0#64) = false := beq_false_of_ne nz
  simp (config := {decide := true}) [X86.step, hstop, nz',
    stringIter, RepPrefix.terminates, df, Cpu.readMem, Cpu.writeMem, Cpu.setReg, Cpu.setRip,
    Value.writeView, Size.bytes]

private theorem step_i549_done (s : Cpu) (live : s.ms = none) (z : s.regs.get .rcx = 0) :
    X86.step i549 s = { s with rip := s.rip + 2#64 } := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, live]
  have z' : (s.regs.get .rcx == 0#64) = true := beq_iff_eq.mpr z
  simp (config := {decide := true}) [X86.step, hstop, z', Cpu.setRip]

private theorem write_b_read_same (mem : Mem) (a : Val) (v : BitVec 8) :
    (mem.writeSize .b a (v.zeroExtend 64)).read a = v := by
  simp only [Mem.writeSize, Mem.writeN, Size.bytes, Mem.read_write_same]
  apply BitVec.eq_of_toNat_eq
  simp

private theorem write_b_read_ne (mem : Mem) (a p v : Val) (hne : p ≠ a) :
    (mem.writeSize .b a v).read p = mem.read p := by
  simp only [Mem.writeSize, Mem.writeN, Size.bytes]
  exact Mem.read_write_ne mem a p (v.setWidth 8) hne



structure Pointers (s : Cpu) (src dst len idx : Nat) : Prop where
  srcReg : s.regs.get .rsi = addr (src+idx)
  dstReg : s.regs.get .rdi = addr (dst+idx)
  count : s.regs.get .rcx = addr (len-idx)

def Kept (s t : Cpu) := ∀ g : GPR, .rcx ≠ g → .rdi ≠ g → .rsi ≠ g → t.regs.get g = s.regs.get g

theorem runByte (ha : admitted e m a) (he : Entry m a) (v : Transfer a src dst len)
    (code : instrAt (displacement e a) off = some i549) (room : off + 2 ≤ 278)
    (hi : idx < len) (h : Ready e a off s) (pt : Pointers s src dst len idx) :
    ∃ t, Ready e a off t ∧ Prefix e m a s t [(off,.repeatMove (src+idx) (dst+idx) 1)] ∧
      Moved s.mem.read t.mem.read (src+idx) (dst+idx) 1 ∧
      Kept s t ∧ Pointers t src dst len (idx+1) := by
  have g := dest (p:=dst+idx) (n:=1) v he (by omega) (by omega)
  have pos : s.regs.get .rcx ≠ 0#64 := by
    rw [pt.count]
    have := v.endPos
    have := v.dest
    have := capLt he
    apply notZero <;> unfold cap at * <;> omega
  let t := step i549 s
  have cpu := step_i549_iter s h.atPc.live pos (h.atPc.df.trans ha.2.direction)
  have seg := atom ha h code room (t:=t) rfl rfl rfl rfl (.repeatMove (src+idx) (dst+idx) 1)
    (by simp [accessOf,dataAccesses,pt.srcReg,pt.dstReg,Size.bytes,iff_false_intro pos,data])
  have data : t.mem = s.mem.writeSize .b (addr (dst+idx))
      ((s.mem.read (addr (src+idx))).zeroExtend 64) := by
    dsimp only [t]
    rw [cpu,pt.srcReg,pt.dstReg]
    simp [Mem.readSize,Mem.readN,Size.bytes,BitVec.zeroExtend]
  have mv : Moved s.mem.read t.mem.read (src+idx) (dst+idx) 1 := by
    rw [data]
    refine ⟨?_,?_⟩
    · intro l hl
      obtain rfl : l = 0 := by omega
      exact write_b_read_same _ _ _
    · intro p hp
      apply write_b_read_ne
      intro ep
      apply hp
      rw [ep]
      exact byteIn g.fits (i:=0) (by decide)
  have keep (g : GPR) (x : .rcx ≠ g) (y : .rdi ≠ g) (z : .rsi ≠ g) :
      t.regs.get g = s.regs.get g := by
    dsimp only [t]
    rw [cpu]
    simp only [regs_set_ne _ .rcx g x,regs_set_ne _ .rdi g y,regs_set_ne _ .rsi g z]

  refine ⟨t,⟨⟨?_,(keep _ (by decide) (by decide) (by decide)).trans h.atPc.sp,
    ?_,rfl,?_,?_⟩,⟨fun p hp => (mv.frame p (fun z => hp (g.inside p z))).trans
      (h.guard.outside p hp)⟩⟩,seg,mv,keep,⟨?_,?_,?_⟩⟩
  · dsimp only [t];rw [cpu];exact h.atPc.pc
  · dsimp only [t];rw [cpu];exact h.atPc.live
  · dsimp only [t];rw [cpu];exact h.atPc.fp
  · dsimp only [t];rw [cpu];exact h.atPc.df
  · dsimp only [t]; rw [cpu]
    simp only [regs_set_ne _ .rcx .rsi (by decide),regs_set_ne _ .rdi .rsi (by decide),
      regs_set_same,pt.srcReg]
    exact (addrPlus _ 1).trans (congrArg addr (Nat.add_assoc ..))
  · dsimp only [t];rw [cpu]
    simp only [regs_set_ne _ .rcx .rdi (by decide),regs_set_same,pt.dstReg]
    exact (addrPlus _ 1).trans (congrArg addr (Nat.add_assoc ..))
  · dsimp only [t];rw [cpu]
    simp only [regs_set_same,pt.count]
    exact (addrMinus (show 1 ≤ len-idx by omega)).trans (congrArg addr (by omega))

theorem runBytes {n : Nat} (ha : admitted e m a) (he : Entry m a) (v : Transfer a src dst len)
    (code : instrAt (displacement e a) off = some i549) (room : off + 2 ≤ 278)
    (fuel : idx+n = len) (h : Ready e a off s) (pt : Pointers s src dst len idx) :
    ∃ t, Ready e a (off+2) t ∧
      Prefix e m a s t (series (fun j => [(off,Touch.repeatMove (src+j) (dst+j) 1)]) 1 idx n ++ [(off,.none)]) ∧
      Moved s.mem.read t.mem.read (src+idx) (dst+idx) n ∧ Kept s t := by
  induction n generalizing idx s with
  | zero =>
    have zero : s.regs.get .rcx = 0#64 := by rw [pt.count,show len-idx = 0 by omega]
    let t := step i549 s
    have cpu : t = _ := step_i549_done s h.atPc.live zero
    have seg := atom ha h code room (t:=t) rfl rfl rfl rfl .none
      (by simp [accessOf,dataAccesses,zero,data])
    refine ⟨t,?_,seg,?_,?_⟩ <;> rw [cpu]
    · refine ⟨⟨?_,h.atPc.sp,h.atPc.live,rfl,h.atPc.fp,h.atPc.df⟩,h.guard⟩
      change s.rip + addr 2 = _
      rw [h.atPc.pc,BitVec.add_assoc,addrPlus]
    · exact Moved.empty ..
    · exact fun _ _ _ _ => rfl
  | succ n ih =>
    obtain ⟨u,h1,p1,m1,k1,g1⟩ := runByte ha he v code room (by omega) h pt
    obtain ⟨t,h2,p2,m2,k2⟩ := ih (idx:=idx+1) (by omega) h1 g1
    have ⟨sf,df,sep⟩ := v.fits he
    rw [← Nat.add_assoc,← Nat.add_assoc] at m2
    have mv := m1.append m2 (by unfold Fits at *;omega) (by unfold Fits at *;omega)
      (by unfold Apart at *;omega)
    rw [Nat.add_comm 1] at mv
    rw [series,List.append_assoc]
    exact ⟨t,h2,p1.join p2,mv,fun g x y z => (k2 g x y z).trans (k1 g x y z)⟩

end Lantern.X86_64.BeaconStateCopy
