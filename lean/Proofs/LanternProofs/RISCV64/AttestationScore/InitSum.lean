import LanternProofs.AttestationScore.Backend
import LanternProofs.RISCV64.AttestationScore.Frame

noncomputable section
namespace Lantern.Proofs.RISCV64.AttestationScore

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.AttestationScore
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)

variable {e : Env} {s t : Final} {m : Lantern.Reference.Memory} {a : Args}

private def flags (e : Env) (m : Lantern.Reference.Memory) (a : Args) (s : Final) : Prop :=
    Live e m a 48 s.sail s.cpu ∧
    s.cpu.reg 11 = addr (a.query) ∧
    s.cpu.reg 12 = addr (a.out) ∧
    s.cpu.reg 13 = addr (member a 0) ∧
    s.cpu.reg 14 = addr (base a) ∧
    s.cpu.reg 15 = addr (targetSlot m a) ∧
    s.cpu.reg 16 = addr (packed a.validators 0) ∧
    s.cpu.reg 17 = addr (subtotal 0) ∧
    s.cpu.reg 5 = addr (stride a.preset) ∧
    s.cpu.reg 6 = addr (missing) ∧
    s.cpu.mem = m

private theorem setStride (b : CPU) (p : Preset) :
    cpuStep b (addi 5 0 (if p = .mainnet then 576 else 328)) =
    cpuPut (cpuAdvance b 4) 5 (addr (stride p)) := by cases p <;> rfl

private theorem setMissing (b : CPU) :
    cpuStep b (addi 6 0 4095) = cpuPut (cpuAdvance b 4) 6 (addr missing) := by
  change cpuPut (cpuAdvance b 4) 6 (b.reg 0 + (4095#12).signExtend 64) = cpuPut (cpuAdvance b 4) 6 (addr missing)
  rw [show b.reg 0 = (0 : Addr) from rfl, show (0 : Addr) + (4095#12).signExtend 64 = addr missing by decide]

private theorem firstSum ( _ha : admitted e m a) (_he : Entry m a) :
    ∀ {s}, (backend e m a).initSum s →
    ∃ t, flags e m a t ∧ (backend e m a).segment s t ([(36,.none),(40,.none),(44,.none)]) := by
  intro s   hs
  let s36 := s.cpu
  let u36 := s.sail
  obtain ⟨h36,arg0,arg1,arg2,arg3,arg4,arg5,mem⟩ := hs
  obtain ⟨u40,s40,h40,p36,v36,k36,m36⟩ := writeReg h36 (by decide) (by decide) (addi 17 0 0) (wide36 _) (decode36 _ _ h36.ready.board)
    (lantern_store_size.retireAddi _ _ h36.ready.agree h36.ready.board _ _ _) rfl 17 (by decide) (addr 0) (rfl) rfl
  obtain ⟨u44,s44,h44,p40,v40,k40,m40⟩ := writeReg h40 (by decide) (by decide) (addi 5 0 (if a.preset = .mainnet then 576 else 328)) (wide40 _) (decode40 _ _ h40.ready.board)
    (lantern_store_size.retireAddi _ _ h40.ready.agree h40.ready.board _ _ _) rfl 5 (by decide) (addr (stride a.preset)) (setStride s40 a.preset) rfl
  obtain ⟨u48,s48,h48,p44,v44,k44,m44⟩ := writeReg h44 (by decide) (by decide) (addi 6 0 4095) (wide44 _) (decode44 _ _ h44.ready.board)
    (lantern_store_size.retireAddi _ _ h44.ready.agree h44.ready.board _ _ _) rfl 6 (by decide) (addr missing) (setMissing s44) rfl
  exact ⟨⟨u48,s48⟩,⟨h48,
      ((k44 11 (by decide)).trans ((k40 11 (by decide)).trans ((k36 11 (by decide)).trans arg0))),
      ((k44 12 (by decide)).trans ((k40 12 (by decide)).trans ((k36 12 (by decide)).trans arg1))),
      ((k44 13 (by decide)).trans ((k40 13 (by decide)).trans ((k36 13 (by decide)).trans arg2))),
      ((k44 14 (by decide)).trans ((k40 14 (by decide)).trans ((k36 14 (by decide)).trans arg3))),
      ((k44 15 (by decide)).trans ((k40 15 (by decide)).trans ((k36 15 (by decide)).trans arg4))),
      ((k44 16 (by decide)).trans ((k40 16 (by decide)).trans ((k36 16 (by decide)).trans arg5))),
      ((k44 17 (by decide)).trans ((k40 17 (by decide)).trans v36)),
      ((k44 5 (by decide)).trans v40),
      v44,
      ((m44.trans (m40.trans m36))).trans mem⟩,
    (p36.join (p40.join p44))⟩

private theorem lastSum ( _ha : admitted e m a) (_he : Entry m a) :
    ∀ {s}, flags e m a s →
    ∃ t, (backend e m a).vtest 0 a.validators 0 t ∧ (backend e m a).segment s t ([(48,.none),(52,.none),(56,.none)]) := by
  intro s  hs
  let s48 := s.cpu
  let u48 := s.sail
  obtain ⟨h48,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,mem⟩ := hs
  obtain ⟨u52,s52,h52,p48,v48,k48,m48⟩ := writeReg h48 (by decide) (by decide) (addi 7 0 2) (wide48 _) (decode48 _ _ h48.ready.board)
    (lantern_store_size.retireAddi _ _ h48.ready.agree h48.ready.board _ _ _) rfl 7 (by decide) (addr 2) (rfl) rfl
  obtain ⟨u56,s56,h56,p52,v52,k52,m52⟩ := writeReg h52 (by decide) (by decide) (addi 28 0 1) (wide52 _) (decode52 _ _ h52.ready.board)
    (lantern_store_size.retireAddi _ _ h52.ready.agree h52.ready.board _ _ _) rfl 28 (by decide) (addr 1) (rfl) rfl
  obtain ⟨u60,s60,h60,p56,v56,k56,m56⟩ := writeReg h56 (by decide) (by decide) (addi 29 0 3) (wide56 _) (decode56 _ _ h56.ready.board)
    (lantern_store_size.retireAddi _ _ h56.ready.agree h56.ready.board _ _ _) rfl 29 (by decide) (addr 3) (rfl) rfl
  exact ⟨⟨u60,s60⟩,⟨h60,
      ((k56 11 (by decide)).trans ((k52 11 (by decide)).trans ((k48 11 (by decide)).trans arg0))),
      ((k56 12 (by decide)).trans ((k52 12 (by decide)).trans ((k48 12 (by decide)).trans arg1))),
      ((k56 13 (by decide)).trans ((k52 13 (by decide)).trans ((k48 13 (by decide)).trans arg2))),
      ((k56 14 (by decide)).trans ((k52 14 (by decide)).trans ((k48 14 (by decide)).trans arg3))),
      ((k56 15 (by decide)).trans ((k52 15 (by decide)).trans ((k48 15 (by decide)).trans arg4))),
      ((k56 16 (by decide)).trans ((k52 16 (by decide)).trans ((k48 16 (by decide)).trans arg5))),
      ((k56 17 (by decide)).trans ((k52 17 (by decide)).trans ((k48 17 (by decide)).trans arg6))),
      ((k56 5 (by decide)).trans ((k52 5 (by decide)).trans ((k48 5 (by decide)).trans arg7))),
      ((k56 6 (by decide)).trans ((k52 6 (by decide)).trans ((k48 6 (by decide)).trans arg8))),
      ((k56 7 (by decide)).trans ((k52 7 (by decide)).trans v48)),
      ((k56 28 (by decide)).trans v52),
      v56,
      ((m56.trans (m52.trans m48))).trans mem⟩,
    (p48.join (p52.join p56))⟩

theorem blockInitSum (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, (backend e m a).initSum s →
    ∃ t, (backend e m a).vtest 0 a.validators 0 t ∧ (backend e m a).segment s t (ticksInitSum .riscv64) := by
  intro s hs
  obtain ⟨v,hv,p⟩ := firstSum ha he hs
  obtain ⟨u,hu,q⟩ := lastSum ha he hv
  exact ⟨u,hu,p.join q⟩

end Lantern.Proofs.RISCV64.AttestationScore
