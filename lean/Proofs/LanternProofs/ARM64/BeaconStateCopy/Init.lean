import LanternProofs.ARM64.BeaconStateCopy.Tail
import LanternProofs.ARM64.BeaconStateCopy.Copy

namespace Lantern.ARM64.BeaconStateCopy

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.BeaconStateCopy
open Lantern.Reference.StateCopySize (Cursor Scan Part tableBytes cap addrPlus addrMinus addrMul addrNat leftShift rightShift notZero)
open Lantern.Reference.StateCopySize (byteIn)
open Lantern.Reference.StateCopySize (rounded limitTest sumOver allottedLt spaceEq spaceLt)
open Lantern.Proofs.BeaconStateCopy
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p h pos n x y : Nat} {z : Part} {rs : List Part}

private theorem memPC (s : State) (v : BitVec 64) : (s.setPC v).mem = s.mem := rfl

open Lantern.Proofs.StoreCopy (Moved)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {src dst len idx off : Nat}


theorem blockInit (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, (backend e m a).start s → ∃ b t, (backend e m a).row b 8 a.fixed t ∧ Stable m a b ∧
    (a.fixed ≤ a.capacity → Moved m b (a.state+8) (a.out+8) (a.fixed-8)) ∧
    (backend e m a).segment s t (opening a .arm64) := by
  intro s hs
  obtain ⟨s0,⟨h0,r0,r1,r2,r3,r4,mem⟩,p0⟩ := openTable ha he hs
  have hf0 : a.fixed < cap := he.layout.fixedEq ▸ SaturatingSub.u64At_lt m a.table
  obtain ⟨s20,h20,p16,v16,k16,m16⟩ := readAtSpan ha he h0 (by decide) 9 2 0 (by decide) rfl
    (header he) (by rw [r2];exact BitVec.add_zero _) a.capacity he.capacity
  by_cases fits : a.fixed ≤ a.capacity
  · rw [opening,ite_eq_left fits]
    let s24 := flags s20 (addr (a.capacity)) (addr (a.fixed))
    have h24 : Ready e m a 6 s24 := h20.flags _ _
    have p20 := one (t:=s24) ha h20 (by decide) (show (ops e a)[5]! = regOp .SUBS .xzr (r 9) (r 4) from rfl) rfl rfl
      (by rw [cmpStep,v16,((k16 4 (by decide) (by decide)).trans r4)] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h20.pc,h20.sp,rfl,rfl⟩)
    let s28 := s24.advancePC
    have h28 : Ready e m a 7 s28 := h24.inc
    have p24 := one (t:=s28) ha h24 (by decide) (show (ops e a)[6]! = .bCond .CC (24) from rfl) rfl rfl
      (by rw [branch _ _ _ _ false (show ConditionHolds .CC s24.pstate = false from (lowerCC (x:=a.capacity) (y:=a.fixed) (capLt he) (hf0)).trans (decide_eq_false (Nat.not_lt.mpr fits)))] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h24.pc,h24.sp,rfl,rfl⟩)
    have k24 : ∀ d, get s28 d = get s24 d := fun d => getPc s24 d _
    have m24 : s28.mem = s24.mem := memPC s24 _
    obtain ⟨s32,h32,p28,v28,k28,m28⟩ := register ha h28 (by decide) (show (ops e a)[7]! = movZ 8 0x0 from rfl) rfl rfl
      8 (by decide) (addr 0) (by exact movZStep ..) .none (Event.mk.injEq .. |>.mpr ⟨h28.pc,h28.sp,rfl,rfl⟩)
    obtain ⟨s36,h36,p32,v32,k32,m32⟩ := register ha h32 (by decide) (show (ops e a)[8]! = immOp .ADD 10 0 0x8 from rfl) rfl rfl
      10 (by decide) (addr (a.state+8)) (by rw [addImm,((k28 0 (by decide) (by decide)).trans ((k24 0).trans ((k16 0 (by decide) (by decide)).trans r0)))];exact congrArg (fun x => (put s32 10 x).advancePC) (addrPlus _ 8)) .none (Event.mk.injEq .. |>.mpr ⟨h32.pc,h32.sp,rfl,rfl⟩)
    obtain ⟨s40,h40,p36,v36,k36,m36⟩ := register ha h36 (by decide) (show (ops e a)[9]! = immOp .ADD 11 2 0x8 from rfl) rfl rfl
      11 (by decide) (addr (a.out+8)) (by rw [addImm,((k32 2 (by decide) (by decide)).trans ((k28 2 (by decide) (by decide)).trans ((k24 2).trans ((k16 2 (by decide) (by decide)).trans r2))))];exact congrArg (fun x => (put s36 11 x).advancePC) (addrPlus _ 8)) .none (Event.mk.injEq .. |>.mpr ⟨h36.pc,h36.sp,rfl,rfl⟩)
    obtain ⟨s44,h44,p40,v40,k40,m40⟩ := register ha h40 (by decide) (show (ops e a)[10]! = immOp .SUB 12 4 0x8 from rfl) rfl rfl
      12 (by decide) (addr (a.fixed-8)) (by rw [subImm,((k36 4 (by decide) (by decide)).trans ((k32 4 (by decide) (by decide)).trans ((k28 4 (by decide) (by decide)).trans ((k24 4).trans ((k16 4 (by decide) (by decide)).trans r4)))))];exact congrArg (fun x => (put s40 12 x).advancePC) (addrMinus (fixed a).1)) .none (Event.mk.injEq .. |>.mpr ⟨h40.pc,h40.sp,rfl,rfl⟩)
    let s172 := s44.setPC (s44.pc+(128))
    have h172 : Ready e m a 43 s172 := h44.hop (128) (j:=43) rfl
    have p44 := one (t:=s172) ha h44 (by decide) (show (ops e a)[11]! = .b (128) from rfl) rfl rfl
      (by simp [Program.evalInst,execInstWithSvc];rfl) .none (Event.mk.injEq .. |>.mpr ⟨h44.pc,h44.sp,rfl,rfl⟩)
    have k44 : ∀ d, get s172 d = get s44 d := fun d => getPc s44 d _
    have m44 : s172.mem = s44.mem := memPC s44 _
    obtain ⟨sf,hf,pf,mf,kf⟩ := runCopy ha he (moveFixed he fits) h172 ⟨((k44 10).trans ((k40 10 (by decide) (by decide)).trans ((k36 10 (by decide) (by decide)).trans v32))),
          ((k44 11).trans ((k40 11 (by decide) (by decide)).trans v36)),
          ((k44 12).trans v40)⟩ ((k44 8).trans ((k40 8 (by decide) (by decide)).trans ((k36 8 (by decide) (by decide)).trans ((k32 8 (by decide) (by decide)).trans v28)))) (by decide)
    rw [ite_eq_left rfl] at hf
    rw [(m44.trans (m40.trans (m36.trans (m32.trans (m28.trans (m24.trans m16)))))),mem] at mf
    exact ⟨_,sf,⟨hf,(kf.r0.trans ((k44 0).trans ((k40 0 (by decide) (by decide)).trans ((k36 0 (by decide) (by decide)).trans ((k32 0 (by decide) (by decide)).trans ((k28 0 (by decide) (by decide)).trans ((k24 0).trans ((k16 0 (by decide) (by decide)).trans r0)))))))),
          (kf.r1.trans ((k44 1).trans ((k40 1 (by decide) (by decide)).trans ((k36 1 (by decide) (by decide)).trans ((k32 1 (by decide) (by decide)).trans ((k28 1 (by decide) (by decide)).trans ((k24 1).trans ((k16 1 (by decide) (by decide)).trans r1)))))))),
          (kf.r2.trans ((k44 2).trans ((k40 2 (by decide) (by decide)).trans ((k36 2 (by decide) (by decide)).trans ((k32 2 (by decide) (by decide)).trans ((k28 2 (by decide) (by decide)).trans ((k24 2).trans ((k16 2 (by decide) (by decide)).trans r2)))))))),
          (kf.r3.trans ((k44 3).trans ((k40 3 (by decide) (by decide)).trans ((k36 3 (by decide) (by decide)).trans ((k32 3 (by decide) (by decide)).trans ((k28 3 (by decide) (by decide)).trans ((k24 3).trans ((k16 3 (by decide) (by decide)).trans r3)))))))),
          (kf.r4.trans ((k44 4).trans ((k40 4 (by decide) (by decide)).trans ((k36 4 (by decide) (by decide)).trans ((k32 4 (by decide) (by decide)).trans ((k28 4 (by decide) (by decide)).trans ((k24 4).trans ((k16 4 (by decide) (by decide)).trans r4)))))))),rfl⟩,
      Stable.move (fun _ _ => rfl) (moveFixed he fits) mf,fun _ => mf,p0.join (p16.join (p20.join (p24.join (p28.join (p32.join (p36.join (p40.join (p44.join pf))))))))⟩
  · rw [opening,ite_eq_right fits]
    let s24 := flags s20 (addr (a.capacity)) (addr (a.fixed))
    have h24 : Ready e m a 6 s24 := h20.flags _ _
    have p20 := one (t:=s24) ha h20 (by decide) (show (ops e a)[5]! = regOp .SUBS .xzr (r 9) (r 4) from rfl) rfl rfl
      (by rw [cmpStep,v16,((k16 4 (by decide) (by decide)).trans r4)] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h20.pc,h20.sp,rfl,rfl⟩)
    let s48 := s24.setPC (s24.pc+(24))
    have h48 : Ready e m a 12 s48 := h24.hop (24) (j:=12) rfl
    have p24 := one (t:=s48) ha h24 (by decide) (show (ops e a)[6]! = .bCond .CC (24) from rfl) rfl rfl
      (by rw [branch _ _ _ _ true (show ConditionHolds .CC s24.pstate = true from (lowerCC (x:=a.capacity) (y:=a.fixed) (capLt he) (hf0)).trans (decide_eq_true (Nat.lt_of_not_ge fits)))] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h24.pc,h24.sp,rfl,rfl⟩)
    have k24 : ∀ d, get s48 d = get s24 d := fun d => getPc s24 d _
    have m24 : s48.mem = s24.mem := memPC s24 _
    exact ⟨m,s48,⟨h48,((k24 0).trans ((k16 0 (by decide) (by decide)).trans r0)),
          ((k24 1).trans ((k16 1 (by decide) (by decide)).trans r1)),
          ((k24 2).trans ((k16 2 (by decide) (by decide)).trans r2)),
          ((k24 3).trans ((k16 3 (by decide) (by decide)).trans r3)),
          ((k24 4).trans ((k16 4 (by decide) (by decide)).trans r4)),((congrArg (fun c : Arm64.Memory => c.read8) (m24.trans m16)).trans mem)⟩,fun _ _ => rfl,
      fun ok => (fits ok).elim,p0.join (p16.join (p20.join p24))⟩

end Lantern.ARM64.BeaconStateCopy
