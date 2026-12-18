import LanternProofs.RISCV64.ConsolidationUpdate.Sample

noncomputable section
namespace Lantern.Proofs.RISCV64.ConsolidationUpdate

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ChurnUpdate
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ChurnUpdate

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Mode}
private theorem innerPerm (p : Addr) (lo : 0x80000000 ≤ p.toNat)
    (hi : p.toNat < 0x800bfa00) : (lateEnv env sample site sail cpu).canRead p 1 = true ∧ ¬stack (lateEnv env sample site sail cpu) p ∧
      ¬image (lateEnv env sample site sail cpu) p ∧ ¬(lateEnv env sample site sail cpu).canWrite p 1 = true := by
  change cr p 1 = true ∧ ¬(0x90000000 - 176 ≤ p.toNat ∧ p.toNat < 0x90000000) ∧
    ¬Within 0x800bfa00 64 p ∧ ¬cw p 1 = true
  refine ⟨decide_eq_true (by unfold RAMWindow; omega),by omega,by unfold Within; omega,?_⟩
  intro h
  have : 0x81000000 ≤ p.toNat := (show RAMWindow p 1 ∧ 0x81000000 ≤ p.toNat from of_decide_eq_true h).2
  omega

private theorem innerPlacement (u : SailMachine) (c : CPU) :
    let d := lateEnv env sample site u c
    d.placed = (RAMWindow d.base 66 ∧ d.base.toNat % 4 = 0 ∧ Lantern.Proofs.RISCV64.GloasConsolidation.Loaded .minimal d Lantern.Proofs.RISCV64.GloasConsolidation.site c) := by
  intro d
  rfl

private theorem innerLayout : Lantern.Proofs.RISCV64.GloasConsolidation.Layout .minimal (lateEnv env sample site sail cpu) sample.toLimit Lantern.Proofs.RISCV64.GloasConsolidation.site := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_,rfl,fun _ hp => of_decide_eq_true hp,rfl,
    ?_,rfl,by decide,by decide,nestedActive,?_,by decide,by decide,rfl,rfl,by decide,by decide,?_,
    nestedEpoch,by decide,by decide,?_,nestedSlot,?_,by decide,by decide,?_,?_⟩
  · exact innerPlacement sail cpu
  · change ((0x800bfa00 : Addr) + 12#64 + (Lantern.Proofs.RISCV64.GloasConsolidation.site.hi.signExtend 64 <<< 12)) + Lantern.Proofs.RISCV64.GloasConsolidation.site.lo.signExtend 64 = Lantern.Proofs.RISCV64.GloasConsolidation.site.callee
    decide
  · intro p hp
    change Within 0x800bf6e0 228 p at hp
    unfold Within at hp
    exact innerPerm p (by omega) (by omega)
  · intro p hp
    change Within 0x800bf4b0 24 p at hp
    unfold Within at hp
    obtain ⟨r,s,i,w⟩ := innerPerm p (by omega) (by omega)
    exact ⟨r,s,by change ¬Within 0x800bf6e0 228 p; unfold Within; omega,w,i⟩
  · intro p hp
    change Within 0x800bf2f0 12 p at hp
    unfold Within at hp
    obtain ⟨r,s,i,w⟩ := innerPerm p (by omega) (by omega)
    exact ⟨r,s,by change ¬Within 0x800bf6e0 228 p; unfold Within; omega,
      by change ¬Within 0x800bf4b0 24 p; unfold Within; omega,w,i⟩
  · intro p hp
    change ¬(0x90000000 - 176 ≤ p.toNat ∧ p.toNat < 0x90000000)
    simp only [Lantern.Reference.BalanceChurn.argumentByte,Lantern.Reference.GetTotalActiveBalance.argumentByte,sample,Within,Lantern.Reference.BalanceChurn.configBytes] at hp
    omega
  · intro p hp
    change Within 0x81000000 0x3948 p at hp
    unfold Within at hp
    exact decide_eq_true (by unfold RAMWindow; omega)
  · intro p hp
    change Within 0x82000000 32 p at hp
    unfold Within at hp
    change cr p 1 = true ∧ cw p 1 = true
    exact ⟨decide_eq_true (by unfold RAMWindow; omega),decide_eq_true (by unfold RAMWindow; omega)⟩



theorem smallArg (p : Addr) (hp : argumentByte sample p) : p.toNat < 0x86000000 := by
  change ((Within 0x81000000 0x3948 p ∨ Within 0x82000000 32 p ∨ Within 0x83000000 8 p) ∨
    Within 0x81800000 1928 p) ∨ Within 0x84000000 8 p ∨ Within 0x85000000 8 p at hp
  unfold Within at hp;omega

theorem readRange (p : Addr) (hp : readable sample p) :
    0x81000000 ≤ p.toNat ∧ p.toNat < 0x86000000 := by
  change Within 0x81000000 0x3948 p ∨ Within 0x82000000 8 p ∨
    Within 0x81800000 1928 p ∨ Within 0x84000000 8 p at hp
  unfold Within at hp;omega

theorem writeRange (p : Addr) (hp : writable .consolidation sample p) :
    0x81000000 ≤ p.toNat ∧ p.toNat < 0x86000000 := by
  change Within (0x81000000 + 0x28b8) 16 p ∨ Within 0x83000000 8 p ∨ Within 0x85000000 8 p at hp
  unfold Within at hp;omega

private theorem loadAt (m : Reference.Memory) (b : Addr) (f : Nat → BitVec 8) (len : Nat)
    (h : ∀ i < len, m (b + BitVec.ofNat 64 i) = f i) :
    ∀ i < len, m (b + addr i) = f i := h

theorem wLayout : Layout env sample site := by
  refine ⟨rfl,by change RAMWindow 0x800bfa00 66;decide,
    by change (0x800bfa00 : Nat) % 4 = 0;decide,?_,?_,innerLayout,?_⟩
  · rw [show target env sample = site.target from rfl]
    change ∀ i < 64, env.cpu.mem (site.target + addr i) = Lantern.Proofs.RISCV64.GloasConsolidation.linkedByte .minimal Lantern.Proofs.RISCV64.GloasConsolidation.site.hi Lantern.Proofs.RISCV64.GloasConsolidation.site.lo i
    exact loadAt env.cpu.mem site.target (Lantern.Proofs.RISCV64.GloasConsolidation.linkedByte .minimal Lantern.Proofs.RISCV64.GloasConsolidation.site.hi Lantern.Proofs.RISCV64.GloasConsolidation.site.lo) 64 nestedOwn
  · intro p hp
    change Within 0x800bfa00 66 p at hp
    unfold Within at hp
    exact decide_eq_true (by unfold RAMWindow;omega)
  · intro p hp
    change ¬(0x90000000 - 288 ≤ p.toNat ∧ p.toNat < 0x90000000)
    have := smallArg p hp;omega

theorem nonVacuity : ∃ e m a, (spec .consolidation).entry m a ∧ machine.admissible e m a := by
  refine ⟨env,cells.data,sample,sampleEntry,⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,?_⟩,site,wLayout⟩
  refine {
    board := scalarStateInit_board cpu.pc cpu.reg cells.ram
    view := view
    placed := by change RAMWindow 0x800bf910 306;decide
    imageRead := ?_
    memory := fun _ => rfl
    pc := rfl
    argCount := by decide
    argRegs := ?_
    argFit := ?_
    spAligned := by change (0x90000000 : Nat) % 16 = 0; decide
    stackBound := rfl
    stackRAM := by change 0x80000000 + 288 ≤ 0x90000000 ∧ 0x90000000 ≤ 0x100000000; decide
    raEven := by change (0x80001000 : Nat) % 2 = 0;decide
    stackApart := ?_
    dataApart := ?_
    stackPerm := ?_
    readPerm := ?_
    writePerm := ?_ }
  · rw [show env.imageRead = Placed (mode sample) ramWindowPred env.base env.cpu.mem from rfl]
    refine ⟨by change RAMWindow 0x800bf910 236;decide,by change (0x800bf910 : Nat) % 4 = 0;decide,?_,?_⟩
    · change ∀ i < 236, env.cpu.mem (env.base + addr i) = linkedByte (mode sample) i
      exact loadAt env.cpu.mem env.base (linkedByte (mode sample)) 236 ownBytes
    intro p hp
    change Within 0x800bf910 236 p at hp
    unfold Within at hp
    exact decide_eq_true (by unfold RAMWindow; omega)
  · intro i hi
    change i < 6 at hi
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 => rfl
    | _ + 6 => omega
  · intro x hx
    simp only [argsList,Lantern.Reference.BalanceChurn.argsList,sample,List.mem_cons,List.not_mem_nil,or_false] at hx
    omega
  · intro p hp
    change 0x90000000 - 288 ≤ p.toNat ∧ p.toNat < 0x90000000 at hp
    refine ⟨?_,fun h => ?_,?_⟩
    · change ¬Within 0x800bf910 306 p; unfold Within; omega
    · have := readRange p h; omega
    · intro h;have := writeRange p h;omega
  · intro p hp
    have := writeRange p hp
    change ¬Within 0x800bf910 306 p
    unfold Within
    omega
  · intro p hp
    change 0x90000000 - 288 ≤ p.toNat ∧ p.toNat < 0x90000000 at hp
    change cr p 1 = true ∧ cw p 1 = true
    exact ⟨decide_eq_true (by unfold RAMWindow; omega),decide_eq_true (by unfold RAMWindow; omega)⟩
  · intro p hp
    have := readRange p hp
    exact decide_eq_true (by unfold RAMWindow; omega)
  · intro p hp
    have := writeRange p hp
    change cr p 1 = true ∧ cw p 1 = true
    exact ⟨decide_eq_true (by unfold RAMWindow; omega),decide_eq_true (by unfold RAMWindow; omega)⟩


end Lantern.Proofs.RISCV64.ConsolidationUpdate
