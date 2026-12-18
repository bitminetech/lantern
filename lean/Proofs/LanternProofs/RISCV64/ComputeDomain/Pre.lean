import LanternProofs.RISCV64.ComputeDomain.Link
import LanternProofs.RISCV64.ComputeDomain.Decode1
import LanternProofs.RISCV64.ComputeDomain.Begin

noncomputable section
namespace Lantern.Proofs.RISCV64.ComputeDomain

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ComputeDomain
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open lantern_sha256_at.Steps (shaOffset CodeLoaded)
open lantern_sha256_at (shaAddress)

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args}
def linkEvent (e : Env) : Event :=
  ⟨start e + addr 36,addr (low e),[],some (ForkDataRoot.start e)⟩

def front (e : Env) := opening e ++ [quiet e 16,quiet e 20,quiet e 24,quiet e 28,quiet e 32,linkEvent e]

structure Call (e : Env) (m : Reference.Memory) (a : Args) (v : SailMachine) (s : CPU) : Prop where
  pc : s.pc = ForkDataRoot.start e
  sp : s.reg 2 = addr (low e)
  held : held e s
  saved : Saved e a s.mem
  mem : ∀ q, ¬stack e q → s.mem q = m q
  live : Live e v s
  version : s.reg 10 = addr a.version
  genesis : s.reg 11 = addr a.genesis
  work : s.reg 12 = addr a.work
  out : s.reg 13 = addr (dst e)
  ra : s.reg 1 = start e + addr 40
  args : ∀ d : Reg, 14 ≤ d → d ≤ 17 → s.reg d = e.cpu.reg d
  path : Segment e e.sail e.cpu v s (front e)

theorem before (ha : admitted e m a) : ∃ v t, Call e m a v t := by
  obtain ⟨u16,s16,h16,w,save,mem,keep⟩ := beginRun ha
  obtain ⟨u20,s20,h20,w16,r20⟩ := writeReg h16 (by decide) (by decide) _ (by decide)
    (decode16 _ h16.board) (lantern_store_size.retireAddi _ _ h16.agree h16.board 10 11 0) rfl
    10 (by decide) (s16.reg 11 + 0#64) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h16.pc,h16.sp,rfl,rfl⟩)
  obtain ⟨u24,s24,h24,w20,r24⟩ := writeReg h20 (by decide) (by decide) _ (by decide)
    (decode20 _ h20.board) (lantern_store_size.retireAddi _ _ h20.agree h20.board 11 12 0) rfl
    11 (by decide) (s20.reg 12 + 0#64) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h20.pc,h20.sp,rfl,rfl⟩)
  obtain ⟨u28,s28,h28,w24,r28⟩ := writeReg h24 (by decide) (by decide) _ (by decide)
    (decode24 _ h24.board) (lantern_store_size.retireAddi _ _ h24.agree h24.board 12 13 0) rfl
    12 (by decide) (s24.reg 13 + 0#64) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h24.pc,h24.sp,rfl,rfl⟩)
  obtain ⟨u32,s32,h32,w28,r32⟩ := writeReg h28 (by decide) (by decide) _ (by decide)
    (decode28 _ h28.board) (lantern_store_size.retireAddi _ _ h28.agree h28.board 13 2 16) rfl
    13 (by decide) (s28.reg 2 + 16#64) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h28.pc,h28.sp,rfl,rfl⟩)
  obtain ⟨u36,s36,h36,w32,r36⟩ := writeReg h32 (by decide) (by decide) _ (by decide)
    (decode32 _ h32.board) (highRetire h32) rfl
    1 (by decide) (s32.pc + 0#64) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h32.pc,h32.sp,rfl,rfl⟩)

  have dest : s36.reg 1 + (-160#12).signExtend 64 = ForkDataRoot.start e := by
    rw [r36.value,BitVec.add_zero,h32.pc,start,BitVec.add_assoc,BitVec.add_assoc];rfl
  have al : (s36.reg 1 + (-160#12).signExtend 64).toNat % 2 = 0 := by
    rw [dest]
    have := (ha.1.code.mp ha.2.imageRead).2.1.aligned
    omega
  have target := (lantern_store_size.evenMask _ al).trans dest
  let t := cpuPut {s36 with pc := ForkDataRoot.start e} 1 (start e + addr 40)
  have eq : effect s36 invoke = t := by
    change cpuPut {s36 with pc := (s36.reg 1 + (-160#12).signExtend 64) &&& ~~~1#64} 1 (cpuAdvance s36 4).pc = _
    rw [target,StateCopySize.advanceAt h36.pc 4]
  obtain ⟨v,live,w36⟩ := execute h36 (by decide) (by decide) _ (by decide) (decode36 _ h36.board)
    (jumpRetire h36 al) rfl eq (by unfold t;rw [cpuPut_mem];exact h36.code) (linkEvent e)
    (Event.mk.injEq .. |>.mpr ⟨h36.pc,h36.sp,rfl,congrArg some target⟩)
  have same (d : Reg) (hd : d ≠ 1) : t.reg d = s36.reg d :=
    by
      unfold t
      rw [cpuPut_reg,ite_eq_right hd]
      by_cases hz : d = 0
      · subst d;rfl
      · rw [ite_eq_right hz];rfl
  have mm : t.mem = s16.mem := by
    unfold t
    rw [cpuPut_mem];exact r36.mem.trans (r32.mem.trans (r28.mem.trans (r24.mem.trans r20.mem)))
  have other (d : Reg) (h1 : d ≠ 1) (h2 : d ≠ 2) (h10 : d ≠ 10) (h11 : d ≠ 11)
      (h12 : d ≠ 12) (h13 : d ≠ 13) : t.reg d = e.cpu.reg d := by
    rw [same _ h1,r36.other _ h1,r32.other _ h13,r28.other _ h12,r24.other _ h11,r20.other _ h10,keep _ h2]
  refine ⟨v,t,rfl,(same 2 (by decide)).trans h36.sp,?_,by rw [mm];exact save,
    by rw [mm];exact mem,live,?_,?_,?_,?_,rfl,?_,(((((w.join w16).join w20).join w24).join w28).join w32).join w36⟩
  · intro j hj ne
    obtain ⟨b,c,_,_,_,p,q,l,z⟩ := avoid j hj ne
    exact other _ b c p q l z
  · rw [same _ (by decide),r36.other _ (by decide),r32.other _ (by decide),r28.other _ (by decide),r24.other _ (by decide),r20.value,BitVec.add_zero,keep _ (by decide)]
    exact ha.2.argRegs 1 (by simp [argsList])
  · rw [same _ (by decide),r36.other _ (by decide),r32.other _ (by decide),r28.other _ (by decide),r24.value,BitVec.add_zero,r20.other _ (by decide),keep _ (by decide)]
    exact ha.2.argRegs 2 (by simp [argsList])
  · rw [same _ (by decide),r36.other _ (by decide),r32.other _ (by decide),r28.value,BitVec.add_zero,r24.other _ (by decide),r20.other _ (by decide),keep _ (by decide)]
    exact ha.2.argRegs 3 (by simp [argsList])

  · rw [same _ (by decide),r36.other _ (by decide),r32.value,h28.sp]
    exact (BitVec.ofNat_add (low e) 16).symm
  · intro d lo hi
    apply other <;> bv_omega

end Lantern.Proofs.RISCV64.ComputeDomain
