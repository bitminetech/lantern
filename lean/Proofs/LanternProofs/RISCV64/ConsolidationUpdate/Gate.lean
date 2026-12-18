import LanternProofs.RISCV64.ConsolidationUpdate.Resume
import LanternProofs.RISCV64.ConsolidationUpdate.Branch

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

theorem Base.carry (h : Base e m a i u s) (rd : Ready e (mode a) j v t) (mm : t.mem = s.mem)
    (held : Held e t) : Base e m a j v t :=
  ⟨rd,mm.symm ▸ h.original,held,mm.symm ▸ h.saved⟩

structure WithVerdict (e : Env) (m : Reference.Memory) (a : Args) (i : Nat) (u : SailMachine) (s : CPU) : Prop
    extends Base e m a i u s where
  verdict : s.reg 15 = addr a.verdict

def gateLog (e : Env) (m : Reference.Memory) (a : Args) :=
  [quiet e 44,quiet e 48] ++ if codeAt m a = Status.BUFFER_TOO_SMALL then [] else
    [rwEvent e 52 false (low e+24) 8,quiet e 56]

def Gate (e : Env) (m : Reference.Memory) (a : Args) (v : SailMachine) (t : CPU) :=
  if codeAt m a = Status.BUFFER_TOO_SMALL then Base e m a 224 v t ∧ (t.reg 10).toNat = Status.BUFFER_TOO_SMALL
  else if codeAt m a = Status.OK then
    WithVerdict e m a 60 v t ∧ HoldsU64 t.mem (tmp e) (x m a).rate
  else WithVerdict e m a 212 v t

theorem gate (ha : admitted e m a) (h : Resume e m a u s) :
    ∃ v t, Segment e u s v t (gateLog e m a) ∧ Gate e m a v t := by
  let s44 := s
  have h44 : Ready e (mode a) 44 u s44 := h.ready
  obtain ⟨u48,s48,h48,w44,z44⟩ := writeReg h44 (by decide) (by decide) (addi 5 0 1) (by generalize mode a = pr;rcases pr with ⟨pr,l⟩;cases pr <;> cases l <;> decide) (decode44 (mode a) _ h44.board)
    (lantern_store_size.retireAddi _ _ h44.agree h44.board 5 0 1) rfl 5 (by decide) ((1#64)) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h44.pc,h44.sp,rfl,rfl⟩)

  obtain ⟨u52,s52,h52,w48,m48,r48⟩ := jump48 h48 (codeAt m a = Status.BUFFER_TOO_SMALL) (by
    rw [z44.other _ (by decide),z44.value,← h.status]
    change s.reg 10 = 1#64 ↔ (s.reg 10).toNat = 1
    bv_omega)
  have mm : s52.mem = s.mem := m48.trans z44.mem
  have b := h.toBase.carry h52 mm ((h.held.put z44 (by unfold Guard;decide)).same r48)
  have status : (s52.reg 10).toNat = codeAt m a := by
    rw [r48,z44.other _ (by decide)];exact h.status
  unfold gateLog Gate
  by_cases small : codeAt m a = Status.BUFFER_TOO_SMALL
  · rw [ite_eq_left small] at b
    simp only [ite_eq_left small,List.append_nil]
    exact ⟨_,_,w44.join w48,b,status.trans small⟩
  rw [ite_eq_right small] at b h52
  simp only [ite_eq_right small]
  obtain ⟨u56,s56,h56,w52,z52⟩ := load8 h52 (by decide) (by decide) (by decide)
    15 (by decide) 2 24 (by generalize mode a = pr;rcases pr with ⟨pr,l⟩;cases pr <;> cases l <;> decide) (decode52 (mode a) _ h52.board) (low e+24) (localFit ha (by decide)) (by have := lowAligned ha;omega)
    (fun q hq => by rw [← ha.1.read];exact (ha.2.stackPerm q (localByte ha (by decide) hq)).1) (by rw [h52.sp];exact (BitVec.ofNat_add (low e) 24).symm)

  obtain ⟨v,t,ht,w56,m56,r56⟩ := jump56 h56 (codeAt m a ≠ Status.OK) (by
    rw [z52.other _ (by decide),← status]
    apply not_congr
    change s52.reg 10 = 0#64 ↔ (s52.reg 10).toNat = 0
    bv_omega)
  have mem := m56.trans (z52.mem.trans mm)
  have vd : t.reg 15 = addr a.verdict := by
    have sv : readLE s52.mem (low e+24) 8 = (e.cpu.reg 15).toNat := b.saved.2.2.2.2
    rw [r56,z52.value,sv,addr,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    exact ha.2.argRegs 5 (by change 5 < 6;decide)
  have base : WithVerdict e m a (if codeAt m a ≠ Status.OK then 212 else 60) v t :=
    ⟨h.toBase.carry ht mem ((b.held.put z52 (by unfold Guard;decide)).same r56),vd⟩
  refine ⟨_,_,(w44.join w48).join (w52.join w56),?_⟩
  split
  next ok =>
    rw [ite_eq_right (fun bad => bad ok)] at base
    exact ⟨base,mem.symm ▸ h.rate ok⟩
  next bad =>
    rw [ite_eq_left bad] at base
    exact base

end Lantern.Proofs.RISCV64.ConsolidationUpdate
