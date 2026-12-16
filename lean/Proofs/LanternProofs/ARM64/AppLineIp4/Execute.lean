import LanternProofs.ARM64.AppLineIp4.Loop

namespace Lantern.ARM64.AppLineIp4

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.AppLineIp4
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep conditionZero conditionLo retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

open Lantern.Proofs.ARM64.lantern_node_size (lsl lsr lslStep lsrStep)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6144

set_option maxHeartbeats 4000000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State} {i n k : Nat} {bs : List Byte}

theorem setup (he : Entry m a) (ha : admitted e m a) (h : At e a s 0)
    (memory : s.mem.read8 = m) (src : get s 0 = addr a.value) (dst : get s 1 = addr a.line) :
    Play e m a s (trace e a) := by
  unfold trace
  have can : s.mem.canRead (get s 1 + addr 0) 8 = true := by
    rw [dst,show addr 0 = 0#64 from rfl,BitVec.add_zero]
    exact canRead8_of_canRead1 _ _ (fun _ hj => h.read _
      (.inr (cwWithin he.lineFit (by decide : 0+8 ≤ 520) hj)))
  have word : s.mem.read64 (addr a.line) = addr a.used := by
    apply BitVec.eq_of_toNat_eq
    rw [read64_toNat_eq_u64At _ _ (congrFun memory),BitVec.toNat_ofNat,he.usedEq,
      Nat.mod_eq_of_lt (by have := he.room;omega)]
  refine applyStep ha h (field 11 1 (addr 0)) (by decide) rfl rfl 11 (by decide) (addr a.used) (⟨pcAt e 0,e.state.sp,[⟨false,addr a.line,8⟩],none⟩) ?_
    (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,(congrArg (fun q => [DataAccess.mk false q 8]) ((BitVec.add_zero _).trans dst)),rfl⟩) _ ?_
  · rw [loadField _ _ _ _ _ can,show get s 1 + addr 0 = addr a.line from (BitVec.add_zero _).trans dst,word]
  intro s1 h1 m1 v1 r1
  refine applyStep ha h1 (movZ 10 10) (by decide) rfl rfl 10 (by decide) (addr 10) (quiet e 1) ?_
    (Event.mk.injEq .. |>.mpr ⟨h1.pc,h1.sp,rfl,rfl⟩) _ ?_
  · exact movZStep _ _ 10 10
  intro s2 h2 m2 v2 r2
  refine applyStep ha h2 (movZ 12 0) (by decide) rfl rfl 12 (by decide) (addr 0) (quiet e 2) ?_
    (Event.mk.injEq .. |>.mpr ⟨h2.pc,h2.sp,rfl,rfl⟩) _ ?_
  · exact movZStep _ _ 12 0
  intro s3 h3 m3 v3 r3
  refine groups he ha 4 0 0 rfl ⟨h3,
    ((r3 0 (by decide)).trans ((r2 0 (by decide)).trans ((r1 0 (by decide)).trans src))),
    ((r3 1 (by decide)).trans ((r2 1 (by decide)).trans ((r1 1 (by decide)).trans dst))),
    ((r3 10 (by decide)).trans v2),
    ((r3 11 (by decide)).trans ((r2 11 (by decide)).trans v1)),
    v3⟩ ?_
  rw [(m3.trans (m2.trans (m1.trans (Eq.refl s.mem)))),memory]
  exact start m a

theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a)
    (ha : admitted e m a) : Play e m a e.state (trace e a) := by
  let s0 := e.state
  have pc0 : s0.pc = pcAt e 0 := by simpa [s0,pcAt,ha.1.offset] using ha.2.pc
  have H0 : At e a s0 0 := ⟨pc0,ha.2.loaded,ha.2.running,rfl,rfl,fun _ _ _ => rfl,
    ha.2.readPerm,fun p hp => (ha.2.writePerm p hp).2⟩
  have src : get s0 0 = addr a.value := ha.2.argRegs 0 (by simp [argsList])
  have line : get s0 1 = addr a.line := ha.2.argRegs 1 (by simp [argsList])
  have mem : s0.mem.read8 = m := funext ha.2.memory
  exact setup he ha H0 mem src line

end Lantern.ARM64.AppLineIp4
