import LanternProofs.X86_64.BaseReward.RootRun

namespace Lantern.Proofs.X86_64.BaseReward

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetBaseRewardPerIncrement
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem


variable {e d viewer : Contract.Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : Cpu}

theorem numeratorStep (s : Cpu) (hlive : s.ms = none) :
    let t := X86.step i38 s
    t.ms = none ∧ t.mem = s.mem ∧ t.rip = s.rip + 10#64 ∧ t.flags.df = s.flags.df ∧
    t.regs.get .rax = 64000000000#64 ∧ (∀ g, g ≠ .rax → t.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped,hlive]
  have eq : X86.step i38 s = (s.setReg .q .rax 64000000000#64).setRip (s.rip + 10#64) := by
    simp [X86.step,hstop,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.writeOperand]
    <;> rfl
  rw [eq]
  refine ⟨hlive,rfl,rfl,rfl,?_,?_⟩
  · rw [Cpu.setRip_regs,setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs,setReg_q_ne _ _ _ _ hg]

theorem keepPair (save : Saved e s)
    (same : ∀ g, g ≠ .rax → g ≠ .rdx → t.regs.get g = s.regs.get g) : Saved e t := by
  intro g hg
  have no : g ≠ .rax ∧ g ≠ .rdx := by
    constructor <;> rintro rfl <;> simp [sysvCalleeSaved] at hg
  exact (same g no.1 no.2).trans (save g hg)

def calcTrace (e : Contract.Env) : Trace :=
  [(e.base + 38#64,i38),(e.base + 48#64,i48),(e.base + 50#64,i50)]

theorem compute (h : Layout e a l) (v : Valid e m a)
    (incl : ∀ p, stack e p → stack viewer p) (r : RootDone e m a t) :
    ∃ u, Chunk e viewer t u (calcTrace e) [] [] [] ∧ Ready e u 55 ∧
      u.mem = t.mem ∧ (u.regs.get .rax).toNat = reward (total m a) := by
  let s38 := t
  have start := r.ready
  have live38 := start.live
  have cl38 := start.clean
  have pc38 := start.ip
  have sp38 := start.sp
  have save38 := start.saved
  obtain ⟨s48,eq38⟩ : ∃ t, t = X86.step i38 s38 := ⟨_,rfl⟩
  have facts38 := numeratorStep s38 live38
  try dsimp only at facts38
  have st38 := eq38.symm
  dsimp only [i38] at st38
  erw [st38] at facts38
  obtain ⟨live48,mem48,ip48,df48,val48,reg48⟩ := facts38
  have pc48 : s48.rip = e.base + 48#64 := by rw [ip48,pc38,BitVec.add_assoc] <;> rfl
  have sp48 : s48.regs.get .rsp = rsp e - 40#64 := by rw [reg48 _ (by decide),sp38]
  have cl48 : Clean e s48.mem := mem48.symm ▸ cl38
  have save48 := keep (r := .rax) (by simp [sysvCalleeSaved]) save38 reg48
  have c38 := single (viewer := viewer) (off := 38) (i := i38) h v cl38 pc38 rfl (by change 38 + 10 ≤ 69; decide)
    live38 eq38 (depth40 sp38) [] [] [] rfl rfl rfl
  obtain ⟨s50,eq48⟩ : ∃ t, t = X86.step i48 s48 := ⟨_,rfl⟩
  have facts48 := c_step_xor_d_self s48 .rdx 2 live48
  try dsimp only at facts48
  have st48 := eq48.symm
  dsimp only [i48] at st48
  erw [st48] at facts48
  obtain ⟨live50,mem50,ip50,df50,val50,reg50⟩ := facts48
  have pc50 : s50.rip = e.base + 50#64 := by rw [ip50,pc48,BitVec.add_assoc] <;> rfl
  have sp50 : s50.regs.get .rsp = rsp e - 40#64 := by rw [reg50 _ (by decide),sp48]
  have cl50 : Clean e s50.mem := mem50.symm ▸ cl48
  have save50 := keep (r := .rdx) (by simp [sysvCalleeSaved]) save48 reg50
  have c48 := single (viewer := viewer) (off := 48) (i := i48) h v cl48 pc48 rfl (by change 48 + 2 ≤ 69; decide)
    live48 eq48 (depth40 sp48) [] [] [] rfl rfl rfl
  let ea : Ea := { base := some .rsp, disp := 16#64 }
  have ad : Ea.addr ea s50 (s50.rip + 5#64) = rsp e - 24#64 := by
    simp [ea,Ea.addr,Ea.offset,sp50] <;> bv_omega
  have amount : (s50.mem.readSize .q (Ea.addr ea s50 (s50.rip + 5#64))).toNat = divisor m a := by
    rw [ad,mem50,mem48,r.root,BitVec.toNat_ofNat,Nat.mod_eq_of_lt r.upper]
  have nz : s50.mem.readSize .q (Ea.addr ea s50 (s50.rip + 5#64)) ≠ 0#64 := by
    intro bad
    rw [bad] at amount
    exact (Nat.ne_of_gt r.lower) amount.symm
  obtain ⟨s55,eq50⟩ : ∃ t, t = X86.step i50 s50 := ⟨_,rfl⟩
  have facts50 := c_step_div_mem s50 ea live50 rfl val50 nz
  try dsimp only at facts50
  have st50 := eq50.symm
  dsimp only [i50] at st50
  erw [st50] at facts50
  obtain ⟨live55,mem55,ip55,df55,val55,reg55⟩ := facts50
  have pc55 : s55.rip = e.base + 55#64 := by rw [ip55,pc50,BitVec.add_assoc] <;> rfl
  have sp55 : s55.regs.get .rsp = rsp e - 40#64 := by rw [reg55 _ (by decide) (by decide),sp50]
  have cl55 : Clean e s55.mem := mem55.symm ▸ cl50
  have save55 := keepPair save50 reg55
  have c50 := single (viewer := viewer) (off := 50) (i := i50) h v cl50 pc50 rfl (by change 50 + 5 ≤ 69; decide)
    live50 eq50 (depth40 sp50) [] [] [] (by
      rw [visibleOne (b := Ea.addr ea s50 (s50.rip + 5#64)) (by rfl),ad]
      exact masked h v incl 24 (by decide)) rfl rfl
  refine ⟨s55,(c38.join c48).join c50,⟨live55,pc55,sp55,?_,save55,cl55⟩,
    mem55.trans (mem50.trans mem48),?_⟩
  · rw [df55,df50,df48,start.df]
  · rw [val55,amount,reg50 _ (by decide),val48,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (BitVec.isLt _))]
    rfl

end Lantern.Proofs.X86_64.BaseReward
