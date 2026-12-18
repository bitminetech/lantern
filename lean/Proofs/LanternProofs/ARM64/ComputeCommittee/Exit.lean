import LanternProofs.ComputeCommitteeBounds
import LanternProofs.ARM64.ComputeCommittee.Pop

namespace Lantern.ARM64.ComputeCommittee

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ComputeCommittee
open Lantern.Reference.ShuffledIndex (rounds roundBound prefixIndex prefixBound seedAt Seed inside rootExt)
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000

open Lantern.Proofs.ARM64.lantern_sha256_short
  (linkedWords linkedArr linkedWords_length shaAddress shaOffset mkEvent fixEnv)
variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

open Lantern.ARM64.ForkDataRoot (Stable platform field store)
open Lantern.Reference.ForkDataRoot (Wrote)


def Completed (e : Env) (m : Reference.Memory) (a : Args) (f : State) :=
  machine.returned e f ∧ result m a (get f 0).toNat f.mem.read8 ∧
    ∀ q, ¬Writable a q → ¬stack e q → f.mem.read8 q = m q


def exit0 (e : Env) := [ev e 54] ++ recover e
theorem close0 (l : Layout m a) (ha : admitted e m a) (h : Loop e m a s 54 (width m a)) :
    ∃ f, Walk e s f (exit0 e) ∧ Completed e m a f := by
  let s54 := s
  have h54 : Ready e 54 s54 := h.toReady
  obtain ⟨s55,h55,p54,x54,r54,m54⟩ := register ha h54 (by decide)
    (op := movZ 0 0) rfl rfl rfl 0 (by decide) (addr 0) (movZStep _ _ _ _) [] (Event.mk.injEq .. |>.mpr ⟨h54.pc,h54.sp,rfl,rfl⟩)
  have mem : s55.mem = s.mem := m54
  have rest : Restoring (addr 0) e s55 5 :=
    ⟨h55,by rw [mem];exact h.savedData,x54,by intros;omega⟩
  obtain ⟨f,run,ret,eq,val⟩ := returnAll ha rest
  have fm := eq.trans mem
  refine ⟨_,p54 run,ret,?_,?_⟩
  · rw [val,fm]
    exact success l h.list
  · rw [fm];exact h.frame

def exit4 (e : Env) := [ev e 62,ev e 63] ++ recover e
theorem close4 (he : Entry m a) (ha : admitted e m a) (h : Base e m a s 62) (err : Failure m a 4) :
    ∃ f, Walk e s f (exit4 e) ∧ Completed e m a f := by
  let s62 := s
  have h62 : Ready e 62 s62 := h.toReady
  obtain ⟨s63,h63,p62,x62,r62,m62⟩ := register ha h62 (by decide)
    (op := movZ 0 4) rfl rfl rfl 0 (by decide) (addr 4) (movZStep _ _ _ _) [] (Event.mk.injEq .. |>.mpr ⟨h62.pc,h62.sp,rfl,rfl⟩)
  obtain ⟨t,ht,w,mm,regs⟩ := goto63 ha h63
  have mem : t.mem = s.mem := mm.trans m62
  have x : get t 0 = addr 4 := (regs 0).trans x62
  have rest : Restoring (addr 4) e t 5 :=
    ⟨ht,by rw [mem];exact h.savedRegs,x,by intros;omega⟩
  obtain ⟨f,run,ret,eq,val⟩ := returnAll ha rest
  have fm := eq.trans mem
  refine ⟨_,p62 (w run),ret,?_,?_⟩
  · rw [val,fm]
    exact failure he err (fun q w => h.mem q (fun sk => (ha.2.stackApart q sk).2.2 w))
  · rw [fm];exact fun q _ ns => h.mem q ns

def exit5 (e : Env) := [ev e 64,ev e 65] ++ recover e
theorem close5 (he : Entry m a) (ha : admitted e m a) (h : Base e m a s 64) (err : Failure m a 5) :
    ∃ f, Walk e s f (exit5 e) ∧ Completed e m a f := by
  let s64 := s
  have h64 : Ready e 64 s64 := h.toReady
  obtain ⟨s65,h65,p64,x64,r64,m64⟩ := register ha h64 (by decide)
    (op := movZ 0 5) rfl rfl rfl 0 (by decide) (addr 5) (movZStep _ _ _ _) [] (Event.mk.injEq .. |>.mpr ⟨h64.pc,h64.sp,rfl,rfl⟩)
  obtain ⟨t,ht,w,mm,regs⟩ := goto65 ha h65
  have mem : t.mem = s.mem := mm.trans m64
  have x : get t 0 = addr 5 := (regs 0).trans x64
  have rest : Restoring (addr 5) e t 5 :=
    ⟨ht,by rw [mem];exact h.savedRegs,x,by intros;omega⟩
  obtain ⟨f,run,ret,eq,val⟩ := returnAll ha rest
  have fm := eq.trans mem
  refine ⟨_,p64 (w run),ret,?_,?_⟩
  · rw [val,fm]
    exact failure he err (fun q w => h.mem q (fun sk => (ha.2.stackApart q sk).2.2 w))
  · rw [fm];exact fun q _ ns => h.mem q ns

def exit1 (e : Env) := [ev e 66,ev e 67] ++ recover e
theorem close1 (he : Entry m a) (ha : admitted e m a) (h : Base e m a s 66) (err : Failure m a 1) :
    ∃ f, Walk e s f (exit1 e) ∧ Completed e m a f := by
  let s66 := s
  have h66 : Ready e 66 s66 := h.toReady
  obtain ⟨s67,h67,p66,x66,r66,m66⟩ := register ha h66 (by decide)
    (op := movZ 0 1) rfl rfl rfl 0 (by decide) (addr 1) (movZStep _ _ _ _) [] (Event.mk.injEq .. |>.mpr ⟨h66.pc,h66.sp,rfl,rfl⟩)
  obtain ⟨t,ht,w,mm,regs⟩ := goto67 ha h67
  have mem : t.mem = s.mem := mm.trans m66
  have x : get t 0 = addr 1 := (regs 0).trans x66
  have rest : Restoring (addr 1) e t 5 :=
    ⟨ht,by rw [mem];exact h.savedRegs,x,by intros;omega⟩
  obtain ⟨f,run,ret,eq,val⟩ := returnAll ha rest
  have fm := eq.trans mem
  refine ⟨_,p66 (w run),ret,?_,?_⟩
  · rw [val,fm]
    exact failure he err (fun q w => h.mem q (fun sk => (ha.2.stackApart q sk).2.2 w))
  · rw [fm];exact fun q _ ns => h.mem q ns

end Lantern.ARM64.ComputeCommittee
