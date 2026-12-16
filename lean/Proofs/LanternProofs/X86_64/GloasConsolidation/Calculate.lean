import LanternProofs.X86_64.GloasConsolidation.Load

namespace Lantern.Proofs.X86_64.GloasConsolidation

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GloasConsolidation
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem


variable {k : Kind} {e d viewer : Contract.Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : Cpu}


def calcTrace (k : Kind) (e : Contract.Env) : Trace :=
  [(e.base + 42#64, i42 k)]

def extraReads (viewer : Contract.Env) (k : Kind) (a : Args) :=
  visible viewer (addr (a.config + divisorOffset k))

theorem compute (h : Layout k e a l) (v : Valid k e m a) (ent : Entry k m a) (r : Resume e m a t)
    (s42 : Cpu) (start : Ready e s42 42) (mem : s42.mem = t.mem)
    (cfg : s42.regs.get .rsi = addr a.config) (zero : s42.regs.get .rdx = 0#64)
    (total : (s42.regs.get .rax).toNat = Lantern.Reference.GetTotalActiveBalance.expectedTotalActiveBalance m a.toBalance) :
    ∃ u, Chunk e viewer s42 u (calcTrace k e) (extraReads viewer k a) [] [] ∧ Ready e u 49 ∧
      u.mem = t.mem ∧ (u.regs.get .rax).toNat = amount k m a := by
  have live42 := start.live
  have sp42 := start.sp
  have pc42 := start.ip
  have cl42 := start.clean
  have save42 := start.saved

  let ea : Ea := { base := some .rsi, disp := BitVec.ofNat 64 (divisorOffset k) }
  have ad : Ea.addr ea s42 (s42.rip + 7#64) = addr (a.config + divisorOffset k) := by
    simp [ea,Ea.addr,Ea.offset,cfg,addr,← BitVec.ofNat_add]
  have nz : s42.mem.readSize .q (Ea.addr ea s42 (s42.rip + 7#64)) ≠ 0#64 := by
    intro bad
    have vz := readConfig v ent r _ rfl
    rw [ad,mem] at bad
    rw [bad] at vz
    exact (Nat.ne_of_gt ent.positive) vz.symm
  obtain ⟨s49,eq42⟩ : ∃ t, t = X86.step (i42 k) s42 := ⟨_,rfl⟩
  have facts42 := quotient s42 ea live42 rfl zero nz
  try dsimp only at facts42
  have st42 := eq42.symm
  dsimp only [i42] at st42
  erw [st42] at facts42
  obtain ⟨live49,mem49,ip49,df49,val49,reg49⟩ := facts42
  have pc49 : s49.rip = e.base + 49#64 := by rw [ip49,pc42,BitVec.add_assoc] <;> rfl
  have sp49 : s49.regs.get .rsp = rsp e - 40#64 := by rw [reg49 _ (by decide) (by decide),sp42]
  have cl49 : Clean e s49.mem := mem49.symm ▸ cl42
  have save49 := keepPair save42 reg49
  have c42 := single (viewer := viewer) (off := 42) (i := (i42 k)) h v cl42 pc42 rfl (by change 42 + 7 ≤ 80; decide)
    live42 eq42 (depth40 sp42) (visible viewer (addr (a.config + divisorOffset k))) [] [] (by
      apply visibleOne
      rw [← ad]
      rfl) rfl rfl

  have amountEq : (s49.regs.get .rax).toNat = amount k m a := by
    rw [val49,ad,mem,readConfig v ent r _ rfl]
    have lt := Nat.lt_of_le_of_lt (Nat.div_le_self _ (u64At m (a.config + divisorOffset k)))
      (s42.regs.get .rax).isLt
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt lt,total]
    rfl

  refine ⟨s49,c42,⟨live49,pc49,sp49,?_,save49,cl49⟩,mem49.trans mem,amountEq⟩
  rw [df49,start.df]

end Lantern.Proofs.X86_64.GloasConsolidation
