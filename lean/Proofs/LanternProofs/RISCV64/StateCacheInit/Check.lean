import LanternProofs.RISCV64.StateCacheInit.Ops
noncomputable section
namespace Lantern.Proofs.RISCV64.StateCacheInit

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.StateCacheInit
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)

open lantern_zero_deltas (csave crestore cimm cmove caddi wideAdd ret auipcInst jalrInst)
variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n : Nat}
  {m b : Lantern.Reference.Memory} {a : Args}
def checkLog (e : Env) (a : Args) := [rd e 28 (bottom e+0),rd e 30 (bottom e+8),
  rd e 32 a.cache,rd e 36 (bottom e+16),quiet e 38]

theorem check (ha : admitted e m a) (he : Entry m a) {s24 : CPU}
    (args : Inputs e m a s24) (h28 : Live e a 28 u s) (res : Holds e m a false s24 s) :
    ∃ v t, Live e a (if a.room < a.need then 82 else 42) v t ∧ Segment e u s v t (checkLog e a) ∧
      t.reg 10 = addr a.validators ∧ t.reg 11 = addr a.cache ∧ (∀ q, Writable a q → t.mem q = m q) := by
  obtain ⟨size,keep,saved⟩ := res
  obtain ⟨u30,s30,h30,w28,idx,k28,m28⟩ := loadSlot ha h28 (by decide) (by decide) 10 0
    (by decide) (width28 _) (decode28 _ _ h28.ready.board) 0 (by decide) (by decide) rfl _
    ((saved 0 (by decide)).trans args.idx)
  obtain ⟨u32,s32,h32,w30,ptr,k30,m30⟩ := loadSlot ha h30 (by decide) (by decide) 11 1
    (by decide) (width30 _) (decode30 _ _ h30.ready.board) 8 (by decide) (by decide) rfl (addr a.cache)
    (by rw [m28,saved 8 (by decide),args.cache])
  have fit : Fits a.cache 8 := he.input.sizeFit
  have al : a.cache%8 = 0 := he.input.sizeAligned
  have extent := he.extent
  have cache : Lantern.Reference.SrLayout.Preserves m s.mem a.cache a.room :=
    fun q g => (keep q g).trans (args.same q g)
  have win : RAMWindow (addr a.cache) 8 := by
    have h := ha.2.2.2.2.2
    unfold RAMWindow at *
    omega
  have can := bytePermissions (canRead:=e.canRead) (a:=addr a.cache) (n:=8)
    (fun _ hj => ha.2.1.readPerm _ (.inr (addr_within_sub fit (off:=0) (by decide) hj)))
  obtain ⟨u36,s36,h36,w32,room,k32,m32⟩ := loadWord h32 (by decide) (by decide) 11 0
    (width32 _) (decode32 _ _ h32.ready.board) (by rw [ptr];exact BitVec.add_zero _) win (addrAligned fit al) can
    (addr a.room) (by rw [m30,m28];exact readWord fit (((cache.sub (i:=a.cache) (j:=8) (by omega) (by omega)).word fit).trans he.roomEq.2))
  obtain ⟨u38,s38,h38,w36,need,k36,m36⟩ := loadSlot ha h36 (by decide) (by decide) 6 2
    (by decide) (width36 _) (decode36 _ _ h36.ready.board) 16 (by decide) (by decide) rfl (addr a.need)
    (by rw [m32,m30,m28];exact readWord (tempOK ha).fits size.2)
  have targetPc : s38.pc + (44#13).signExtend 64 = e.base+addr 82 := by
    rw [h38.ready.pc,BitVec.add_assoc];rfl
  have al : (s38.pc + (44#13).signExtend 64).toNat%2 = 0 := by
    rw [targetPc,pcNat h38.ready.code (by decide)]
    have := h38.ready.code.aligned;omega
  have ret := lantern_zero_deltas.retireCompare _ _ h38.ready.agree h38.ready.board 44 5 6 al
  let dest := if a.room < a.need then 82 else 42
  let t := {s38 with pc := e.base + addr dest}
  have eq : cpuStep s38 (br 5 6 44 .BLTU) = t := by
    change (if (s38.reg 5).toNat < (s38.reg 6).toNat then
      {s38 with pc := s38.pc + (44#13).signExtend 64} else cpuAdvance s38 4) = _
    rw [k36 _ (by decide),room,need,Lantern.Reference.SrLayout.addrNat he.roomEq.1,
      Lantern.Reference.SrLayout.addrNat size.1,targetPc]
    unfold t dest cpuAdvance
    rw [h38.ready.pc,BitVec.add_assoc]
    split <;> rfl
  obtain ⟨v,hv,w38⟩ := execute (ev:=quiet e 38) (j:=dest) h38.ready (by decide) (by decide) _
    (width38 _) (decode38 _ _ h38.ready.board) ret rfl rfl eq rfl h38.ready.code
    (Event.mk.injEq .. |>.mpr ⟨h38.ready.pc,h38.sp,rfl,rfl⟩)
  refine ⟨v,t,⟨hv,h38.sp,h38.held,h38.memory⟩,(((w28.join w30).join w32).join w36).join w38,
    ?_,?_,?_⟩
  · change s38.reg 10 = _
    rw [k36 _ (by decide),k32 _ (by decide),k30 _ (by decide),idx]
  · change s38.reg 11 = _
    rw [k36 _ (by decide),k32 _ (by decide),ptr]
  · change ∀ q, Writable a q → s38.mem q = m q
    rw [m36,m32,m30,m28];exact cache

end Lantern.Proofs.RISCV64.StateCacheInit
