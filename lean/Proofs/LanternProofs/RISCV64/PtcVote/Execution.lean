import LanternProofs.RISCV64.PtcVote.Loop

noncomputable section
namespace Lantern.Proofs.RISCV64.PtcVote

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.PtcVote
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br mulOp mulhuOp)
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {canRead : Addr → Nat → Bool} {p : Preset}


open lantern_store_size (retireReturn evenMask retireSll retireSrl retireAddi)
open Lantern.Reference.ProduceCopyBits (octetIndex bitIndex)
variable {e : Env} {u v : SailMachine} {s t : CPU} {i j k n : Nat}
  {m : Lantern.Reference.Memory} {a : Args}

set_option maxHeartbeats 1600000

theorem voteWord (he : Entry m a) (ha : admitted e m a) (hs : s.mem = m)
    (ptr : s.reg 12 = addr a.vote) (aln : n%8 = 0) (hn : n+8 ≤ 32) :
    s.reg 12 + addr n = addr (a.vote+n) ∧
    RAMWindow (s.reg 12 + addr n) 8 ∧ (s.reg 12 + addr n).toNat % 8 = 0 ∧
    canReadSpan e.canRead (s.reg 12 + addr n) 8 = true ∧
    read64Mem s.mem (s.reg 12 + addr n) = addr (u64At m (a.vote+n)) := by
  rw [ptr,← BitVec.ofNat_add]
  have fit := voteFit he hn
  refine ⟨rfl,?_,?_,?_,?_⟩
  · rw [BitVec.ofNat_add]
    exact ha.2.2.2.2.1.offset hn
  · have al := he.voteAligned
    unfold Fits at fit
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : a.vote+n < 2^64)]
    omega
  · exact bytePermissions (fun _ hj => ha.2.1.readPerm _ (.inl (.inr (cwWithin he.voteFit hn hj))))
  · rw [read64Mem_eq_ofNat_u64At s.mem _ fit,hs]

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  quiet e 0 :: readLog e 2 (a.vote+8) :: readLog e 4 (a.vote+16) :: readLog e 6 (a.vote+24) ::
    readLog e 8 (a.vote+0) :: quiet e 10 :: quiet e 12 :: loopLog e m a 0 (size a)

structure Replay (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  final : Final
  walk : SailWalk e.canRead e.sail e.cpu final.sail final.cpu (footprint e m a)
  returnAbi : Returned e final ∧ SystemRegistersAgree e.sail final.sail
  written : contract.result m a (final.cpu.reg 10).toNat final.cpu.mem
  frame : ∀ q, ¬contract.writable m a q → final.cpu.mem q = m q

theorem replay (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : admitted e m a) (he : Entry m a) : Nonempty (Replay e m a) := by
  have h := ha.2.1
  let s0 := e.cpu
  let u0 := e.sail
  have ag0 : StateAgrees e.canRead u0 s0 := by rw [← ha.1.view]; exact h.view
  have bd0 : ScalarBoard u0 := ha.1.board ▸ h.board
  have code : Placed a.preset e.canRead e.base e.cpu.mem := ha.1.placed ▸ h.placed
  have pc0 : s0.pc = pcAt e 0 := by rw [show s0.pc = _ from h.pc, ha.1.entryOffset]; rfl

  have H0 : Ready e a.preset 0 u0 s0 := ⟨pc0,code,fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl,ag0,bd0⟩
  have mem : s0.mem = m := funext h.memory
  have arg0 : s0.reg 10 = addr a.node := h.argRegs 0 (by simp [argsList])
  have arg1 : s0.reg 11 = addr a.ptc := h.argRegs 1 (by simp [argsList])


  have arg2 : s0.reg 12 = addr a.vote := h.argRegs 2 (by simp [argsList])
  have arg3 : s0.reg 13 = addr a.out := h.argRegs 3 (by simp [argsList])
  obtain ⟨u2,f0,H2⟩ := setShort (s := s0) H0 (by cases a.preset <;> decide)
    (by cases a.preset <;> decide) (i0) (by cases a.preset <;> decide) (decode0 _ _ H0.board)
    (retire0 _ _ H0.agree H0.board) rfl 17 (addr a.out) (by decide) (by
      change cpuPut (cpuAdvance s0 2) 17 (s0.reg 13) = _
      rw [arg3])
    (ev := quiet e 0) (Event.mk.injEq .. |>.mpr ⟨H0.pc,H0.sp,rfl,rfl⟩)
  let s2 := cpuPut (cpuAdvance s0 2) 17 (addr a.out)
  have argAt2 : s2.reg 12 = addr a.vote := by simp (config := {decide := true}) only [s2,arg2,putOther,putSelf]
  obtain ⟨ptr2,win2,al2,can2,val2⟩ := voteWord he ha (s := s2) mem argAt2
    (by decide : 8%8 = 0) (by decide)
  obtain ⟨u4,f2,H4⟩ := setShort (s := s2) H2 (by decide) (by cases a.preset <;> decide) i2
    (by cases a.preset <;> decide) (decode2 _ _ H2.board)
    (retire2 _ _ H2.agree H2.board win2 al2 can2) rfl 13 (addr (present m a)) (by decide) (by
      change cpuPut (cpuAdvance s2 2) 13 (read64Mem s2.mem (s2.reg 12 + addr 8)) = _
      rw [val2];rfl)
    (ev := readLog e 2 (a.vote+8)) (Event.mk.injEq .. |>.mpr
      ⟨H2.pc,H2.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr2,rfl⟩)
  let s4 := cpuPut (cpuAdvance s2 2) 13 (addr (present m a))
  have argAt4 : s4.reg 12 = addr a.vote := by simp (config := {decide := true}) only [s4,s2,arg2,putOther,putSelf]
  obtain ⟨ptr4,win4,al4,can4,val4⟩ := voteWord he ha (s := s4) mem argAt4
    (by decide : 16%8 = 0) (by decide)
  obtain ⟨u6,f4,H6⟩ := setShort (s := s4) H4 (by decide) (by cases a.preset <;> decide) i4
    (by cases a.preset <;> decide) (decode4 _ _ H4.board)
    (retire4 _ _ H4.agree H4.board win4 al4 can4) rfl 14 (addr (available m a)) (by decide) (by
      change cpuPut (cpuAdvance s4 2) 14 (read64Mem s4.mem (s4.reg 12 + addr 16)) = _
      rw [val4];rfl)
    (ev := readLog e 4 (a.vote+16)) (Event.mk.injEq .. |>.mpr
      ⟨H4.pc,H4.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr4,rfl⟩)
  let s6 := cpuPut (cpuAdvance s4 2) 14 (addr (available m a))
  have argAt6 : s6.reg 12 = addr a.vote := by simp (config := {decide := true}) only [s6,s4,s2,arg2,putOther,putSelf]
  obtain ⟨ptr6,win6,al6,can6,val6⟩ := voteWord he ha (s := s6) mem argAt6
    (by decide : 24%8 = 0) (by decide)
  obtain ⟨u8,f6,H8⟩ := setShort (s := s6) H6 (by decide) (by cases a.preset <;> decide) i6
    (by cases a.preset <;> decide) (decode6 _ _ H6.board)
    (retire6 _ _ H6.agree H6.board win6 al6 can6) rfl 15 (addr (record m a)) (by decide) (by
      change cpuPut (cpuAdvance s6 2) 15 (read64Mem s6.mem (s6.reg 12 + addr 24)) = _
      rw [val6];rfl)
    (ev := readLog e 6 (a.vote+24)) (Event.mk.injEq .. |>.mpr
      ⟨H6.pc,H6.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr6,rfl⟩)
  let s8 := cpuPut (cpuAdvance s6 2) 15 (addr (record m a))
  have argAt8 : s8.reg 12 = addr a.vote := by simp (config := {decide := true}) only [s8,s6,s4,s2,arg2,putOther,putSelf]
  obtain ⟨ptr8,win8,al8,can8,val8⟩ := voteWord he ha (s := s8) mem argAt8
    (by decide : 0%8 = 0) (by decide)
  obtain ⟨u10,f8,H10⟩ := setShort (s := s8) H8 (by decide) (by cases a.preset <;> decide) i8
    (by cases a.preset <;> decide) (decode8 _ _ H8.board)
    (retire8 _ _ H8.agree H8.board win8 al8 can8) rfl 12 (addr (key m a)) (by decide) (by
      change cpuPut (cpuAdvance s8 2) 12 (read64Mem s8.mem (s8.reg 12 + addr 0)) = _
      rw [val8];rfl)
    (ev := readLog e 8 (a.vote+0)) (Event.mk.injEq .. |>.mpr
      ⟨H8.pc,H8.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr8,rfl⟩)
  let s10 := cpuPut (cpuAdvance s8 2) 12 (addr (key m a))
  obtain ⟨u12,f10,H12⟩ := setShort (s := s10) H10 (by cases a.preset <;> decide)
    (by cases a.preset <;> decide) (i10) (by cases a.preset <;> decide) (decode10 _ _ H10.board)
    (retire10 _ _ H10.agree H10.board) rfl 5 (addr 0) (by decide) (rfl)
    (ev := quiet e 10) (Event.mk.injEq .. |>.mpr ⟨H10.pc,H10.sp,rfl,rfl⟩)
  let s12 := cpuPut (cpuAdvance s10 2) 5 (addr 0)
  obtain ⟨u14,f12,H14⟩ := setShort (s := s12) H12 (by cases a.preset <;> decide)
    (by cases a.preset <;> decide) (i12) (by cases a.preset <;> decide) (decode12 _ _ H12.board)
    (retire12 _ _ H12.agree H12.board) rfl 6 (addr 0) (by decide) (rfl)
    (ev := quiet e 12) (Event.mk.injEq .. |>.mpr ⟨H12.pc,H12.sp,rfl,rfl⟩)
  let s14 := cpuPut (cpuAdvance s12 2) 6 (addr 0)
  have row : Row e m a 0 (count m a 0) 14 u14 s14 := by
    rw [countZero]
    refine ⟨?_,H14,?_⟩
    · constructor <;> simp (config := {decide := true}) only [s14,s12,s10,s8,s6,s4,s2,arg0,arg1,putOther,putSelf]
    · change Progress m a s0.mem 0
      rw [mem];exact start _ _
  have run : Runs e m a u0 s0 (footprint e m a) :=
    f0.pre (f2.pre (f4.pre (f6.pre (f8.pre (f10.pre (f12.pre (loop he ha (size a) 0 row (Nat.zero_add _))))))))
  obtain ⟨out,walk,ret,sys,ok⟩ := run
  exact ⟨⟨out,walk,⟨ret,sys⟩,ok.1,ok.2⟩⟩

end Lantern.Proofs.RISCV64.PtcVote
