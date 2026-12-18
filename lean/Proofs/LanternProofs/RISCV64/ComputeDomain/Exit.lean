import LanternProofs.RISCV64.ComputeDomain.Decode3
import LanternProofs.RISCV64.ComputeDomain.Decode4
import LanternProofs.RISCV64.ComputeDomain.Resume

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
theorem branchStep (h : Ready e 40 u s) (flag : (s.reg 10 = 0 ∧ i = 44) ∨ (s.reg 10 = 1 ∧ i = 120)) :
    ∃ v t, Ready e i v t ∧ Segment e u s v t [quiet e 40] ∧ t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have rt : Retired u s (br 10 0 80 .BNE) := lantern_store_size.retireBne u s h.agree h.board
    10 0 80 (by decide) (by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega)
  let t := {s with pc := start e + addr i}
  have cpu : effect s (br 10 0 80 .BNE) = t := by
    change (if decide (s.reg 10 ≠ s.reg 0) then {s with pc := s.pc + (80#13).signExtend 64} else cpuAdvance s 4) = _
    rcases flag with ⟨hx,rfl⟩|⟨hx,rfl⟩
    · rw [hx,show s.reg 0 = 0 from rfl,ite_eq_right (by decide)]
      exact congrArg (fun p => {s with pc := p}) (StateCopySize.advanceAt h.pc 4)
    · rw [hx,show s.reg 0 = 0 from rfl,ite_eq_left (by decide),h.pc,BitVec.add_assoc];rfl
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by decide) (decode40 _ h.board) rt rfl cpu
    h.code (quiet e 40) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  rcases flag with ⟨_,rfl⟩|⟨_,rfl⟩ <;> exact h.sp

theorem restore (ha : admitted e m a) (h : Ready e i u s) (lo : 0 < i) (hi : i+4 < 128)
    (even : i%2 = 0) (d : Reg) (hd : d ≠ 0 ∧ d ≠ 2) (off : BitVec 12)
    (wide : isRVC (half i) = false) (dec : Dec32 u i (readAt d 2 off))
    (j : Nat) (lim : j+8 ≤ 64) (al : j%8 = 0) (offset : off.signExtend 64 = addr j)
    (x : Addr) (val : u64At s.mem (low e+j) = x.toNat) :
    ∃ v t, Ready e (i+4) v t ∧ Segment e u s v t [rwEvent e i false (low e+j) 8] ∧
      ForkDataRoot.Put s t d x := by
  have ptr : s.reg 2 + off.signExtend 64 = addr (low e+j) := by
    rw [h.sp,atSP,ite_eq_right (by omega),offset,← BitVec.ofNat_add]
  obtain ⟨v,t,l,w,r⟩ := load8 h even hi lo d hd 2 off wide dec _
    (localFit ha lim) (by have := lowAligned ha;omega) (fun q z => by
      rw [← ha.1.read];exact (ha.2.stackPerm q (localByte ha lim z)).1) ptr
  change ForkDataRoot.Put s t d (addr (u64At s.mem (low e+j))) at r
  rw [val,addr,BitVec.ofNat_toNat] at r
  exact ⟨v,t,l,w,r⟩

def back (e : Env) := [rwEvent e 120 false (low e+48) 8,quiet e 124,quiet e 128]

theorem finish (ha : admitted e m a) (h : Ready e 120 u s) (regs : held e s)
    (ra : u64At s.mem (low e+48) = (e.cpu.reg 1).toNat) :
    ∃ f : Final, Walk e.base (shaAddress e) e.textBytes u s f.sail f.cpu (back e) ∧
      Returned e f ∧ f.cpu.reg 1 = e.cpu.reg 1 ∧ f.cpu.mem = s.mem ∧ f.cpu.reg 10 = s.reg 10 := by
  obtain ⟨v,t,ht,w,r⟩ := restore ha h (by decide) (by decide) (by decide) 1 (by decide) 48
    (by decide) (decode120 _ h.board) 48 (by decide) (by decide) rfl (e.cpu.reg 1) ra
  obtain ⟨z,b,hb,w124,r128⟩ := writeReg ht (by decide) (by decide) _ (by decide)
    (decode124 _ ht.board) (lantern_store_size.retireAddi _ _ ht.agree ht.board 2 2 64) rfl
    2 (by decide) (t.reg 2 + 64#64) rfl (by
      change t.reg 2 + 64#64 = e.cpu.reg 2
      rw [show t.reg 2 = addr (low e) from ht.sp,← lowAddr ha,BitVec.add_assoc];exact BitVec.add_zero _)
    (ds := []) (Event.mk.injEq .. |>.mpr ⟨ht.pc,ht.sp,rfl,rfl⟩)
  have link := (r128.other 1 (by decide)).trans r.value
  have al : (b.reg 1).toNat % 2 = 0 := link.symm ▸ ha.2.raEven
  have rt : Retired z b return32 := StateCopySize.retireEnd _ _ hb.agree hb.board al
  obtain ⟨fin,ret,_,ag,sys⟩ := rt
  have step := step32 hb.agree hb.board hb.code 128 (by decide) (by decide) hb.pc _
    (by decide) (decode128 _ hb.board) ret
  have run : Walk e.base (shaAddress e) e.textBytes z b fin (effect b return32) [quiet e 128] := by
    have obs : quiet e 128 = observe b return32 := (Event.mk.injEq .. |>.mpr ⟨hb.pc,hb.sp,rfl,rfl⟩).symm
    rw [obs]
    exact .last (hb.away (by decide)) step rfl sys ag
  refine ⟨⟨fin,effect b return32⟩,(w.join w124).1 run,⟨(lantern_store_size.evenMask _ al).trans link,?_⟩,
    link,r128.mem.trans r.mem,(r128.other 10 (by decide)).trans (r.other _ (by decide))⟩
  intro j hj
  by_cases eq : j = 2
  · subst j;exact hb.sp
  have ne := avoid j hj eq
  exact (r128.other _ ne.2.1).trans ((r.other _ ne.1).trans (regs j hj eq))

end Lantern.Proofs.RISCV64.ComputeDomain
