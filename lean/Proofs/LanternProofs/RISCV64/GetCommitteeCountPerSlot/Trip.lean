import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.RISCV64.GetCommitteeCountPerSlot.Launch


noncomputable section
namespace Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)

open Lantern.RISCV64.lantern_get_seed (isRetInst)
variable {e : Setup} {a : Args} {m : Lantern.Reference.Memory}
  {s t r : CPU} {u v w : SailMachine} {i j p n : Nat}


set_option maxHeartbeats 9000000
attribute [local irreducible] count seed answer total stride

open Lantern.RISCV64.lantern_get_seed (signedDisplacement)


def Preserved (_e : Setup) (s f : CPU) :=
  ∀ k ∈ lp64dPreservedRegs, f.reg (BitVec.ofNat 5 k) = s.reg (BitVec.ofNat 5 k)

theorem preservedNe {k : Nat} (hk : k ∈ lp64dPreservedRegs) : BitVec.ofNat 5 k ≠ 1 := by
  have all : ∀ k ∈ lp64dPreservedRegs, BitVec.ofNat 5 k ≠ 1 := by decide
  exact all k hk

abbrev seedPC (e : Setup) := seedSite e.pr
def seedLog (e : Setup) (tr : List Event) := quiet e (seedPC e) :: branchEvent e (seedPC e) e.layout.seed :: tr

structure SeedVisit (e : Setup) (m : Lantern.Reference.Memory) (a : Args)
    (u₀ : SailMachine) (t : CPU) (v : SailMachine) (f : CPU) (tr : List Event) : Prop where
  before : Before (stack e.env) m t.mem
  receipt : SeedReceipt e a u₀ t v f tr
  link : t.reg 1 = start e + addr (seedPC e+8)
  input : u32At t.mem (area e+32) = 1

theorem runSeed (ha : Admitted e m a) (he : Entry m a)
    (h : Ready e (seedPC e) u s) (sp : s.reg 2 = addr (frame e))
    (before : Before (stack e.env) m s.mem)
    (a0 : s.reg 10 = addr (a.state))
    (a1 : s.reg 11 = addr (a.epoch))
    (a2 : s.reg 12 = addr (area e+32))
    (a3 : s.reg 13 = addr (area e))
    (domain : u32At s.mem (area e+32) = 1) :
    ∃ (u₀ : SailMachine) (t : CPU) (v : SailMachine) (f : CPU) (tr : List Event),
      Continuation e u s v f (seedLog e tr) ∧ Ready e (seedPC e+8) v f ∧
      Before (stack e.env) m f.mem ∧ Saved e s f ∧ Preserved e s f ∧
      SeedVisit e m a u₀ t v f tr ∧
      (((f.reg 10).toNat = 0 ∧ Digest m f.mem a (area e)) ∨
        ((f.reg 10).toNat = Status.INVALID_OVERFLOW ∧ seed m a = .error (.arith .overflow))) := by
  have target : start e + addr (seedPC e) + signedDisplacement (deltas e.layout e.pr).seed =
      e.layout.seed := by
    rw [ha.targets.seedRange]
    change start e + addr (seedPC e) + (e.layout.seed - (start e + addr (seedPC e))) = _
    bv_omega
  have words := linkedCalls e.pr (deltas e.layout e.pr)
  obtain ⟨u₀,t,c,pc,back,mem,regs,call⟩ := launch ha h
    (by unfold seedPC seedSite;cases e.pr <;> decide) (by unfold seedPC seedSite;cases e.pr <;> decide)
    sp before _ _ words.1 words.2.1 target (seedTarget _ _ ha.targets) ha.targets.seedEven
  have orig : Before (stack e.env) m t.mem := by rw [mem];exact before
  have inputs : Registers (seedEnv e.layout e.pr u₀ t).toEnv (GetSeed.argsList (seedArgs a (area e))) := by
    intro j hj
    change j < 4 at hj
    have values : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases values with rfl|rfl|rfl|rfl
    · exact (regs 10 (by decide)).trans a0
    · exact (regs 11 (by decide)).trans a1
    · exact (regs 12 (by decide)).trans a2
    · exact (regs 13 (by decide)).trans a3
  obtain ⟨v,f,tr,w,ready,final,saved,ret,recorded,res⟩ := invokeSeed ha he orig c pc back inputs
    (by rw [mem];exact domain)
  refine ⟨u₀,t,v,f,tr,?_,ready,final,?_,?_,⟨orig,recorded,back,(by rw [mem];exact domain)⟩,res⟩
  · exact Continuation.join call.1 w
  · unfold Saved at saved ⊢;rw [mem] at saved;exact saved
  · intro k hk
    exact (ret.2 k hk).trans (regs _ (preservedNe hk))

abbrev keyPC (e : Setup) := keySite e.pr
def keyLog (e : Setup) (tr : List Event) := quiet e (keyPC e) :: branchEvent e (keyPC e) e.layout.key :: tr

structure KeyVisit (e : Setup) (m : Lantern.Reference.Memory) (a : Args)
    (u₀ : SailMachine) (t : CPU) (v : SailMachine) (f : CPU) (tr : List Event) : Prop where
  before : Before (stack e.env) m t.mem
  receipt : KeyReceipt e m a u₀ t v f tr
  link : t.reg 1 = start e + addr (keyPC e+8)
  input : Digest m t.mem a (area e)

theorem runKey (ha : Admitted e m a) (he : Entry m a)
    (h : Ready e (keyPC e) u s) (sp : s.reg 2 = addr (frame e))
    (before : Before (stack e.env) m s.mem)
    (a0 : s.reg 10 = addr (a.state))
    (a1 : s.reg 11 = addr (a.epoch))
    (a2 : s.reg 12 = addr (area e))
    (d : Digest m s.mem a (area e)) :
    ∃ (u₀ : SailMachine) (t : CPU) (v : SailMachine) (f : CPU) (tr : List Event),
      Continuation e u s v f (keyLog e tr) ∧ Ready e (keyPC e+8) v f ∧
      Before (stack e.env) m f.mem ∧ Saved e s f ∧ Preserved e s f ∧
      KeyVisit e m a u₀ t v f tr ∧
      ((f.reg 10).toNat = 0 ∧ Key m f.mem a (area e)) := by
  have target : start e + addr (keyPC e) + signedDisplacement (deltas e.layout e.pr).key =
      e.layout.key := by
    rw [ha.targets.keyRange]
    change start e + addr (keyPC e) + (e.layout.key - (start e + addr (keyPC e))) = _
    bv_omega
  have words := linkedCalls e.pr (deltas e.layout e.pr)
  obtain ⟨u₀,t,c,pc,back,mem,regs,call⟩ := launch ha h
    (by unfold keyPC keySite;cases e.pr <;> decide) (by unfold keyPC keySite;cases e.pr <;> decide)
    sp before _ _ words.2.2.1 words.2.2.2.1 target (keyTarget _ _ ha.targets) ha.targets.keyEven
  have orig : Before (stack e.env) m t.mem := by rw [mem];exact before
  have inputs : Registers (keyEnv e.layout e.pr u₀ t) (CommitteeKey.argsList (keyArgs m a (area e))) := by
    intro j hj
    change j < 3 at hj
    have values : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases values with rfl|rfl|rfl
    · exact (regs 10 (by decide)).trans a0
    · exact (regs 11 (by decide)).trans a1
    · exact (regs 12 (by decide)).trans a2
  obtain ⟨v,f,tr,w,ready,final,saved,ret,recorded,res⟩ := invokeKey ha he orig c pc back inputs
    (by rw [mem];exact d)
  refine ⟨u₀,t,v,f,tr,?_,ready,final,?_,?_,⟨orig,recorded,back,(by rw [mem];exact d)⟩,res⟩
  · exact Continuation.join call.1 w
  · unfold Saved at saved ⊢;rw [mem] at saved;exact saved
  · intro k hk
    exact (ret.2 k hk).trans (regs _ (preservedNe hk))

abbrev findPC (e : Setup) := findSite e.pr
def findLog (e : Setup) (tr : List Event) := quiet e (findPC e) :: branchEvent e (findPC e) e.layout.find :: tr

structure FindVisit (e : Setup) (m : Lantern.Reference.Memory) (a : Args)
    (u₀ : SailMachine) (t : CPU) (v : SailMachine) (f : CPU) (tr : List Event) : Prop where
  before : Before (stack e.env) m t.mem
  receipt : FindReceipt e a u₀ t v f tr
  link : t.reg 1 = start e + addr (findPC e+8)
  input : Query m t.mem a (area e+96)

theorem runFind (ha : Admitted e m a) (he : Entry m a)
    (h : Ready e (findPC e) u s) (sp : s.reg 2 = addr (frame e))
    (before : Before (stack e.env) m s.mem)
    (a0 : s.reg 10 = addr (a.cache+24))
    (a1 : s.reg 11 = addr (area e+96))
    (a2 : s.reg 12 = addr (area e+224))
    (present : a.cache ≠ 0) (query : Query m s.mem a (area e+96))
    (pointer : u64At s.mem (area e+232) = a.cache+24) :
    ∃ (u₀ : SailMachine) (t : CPU) (v : SailMachine) (f : CPU) (tr : List Event),
      Continuation e u s v f (findLog e tr) ∧ Ready e (findPC e+8) v f ∧
      Before (stack e.env) m f.mem ∧ Saved e s f ∧ Preserved e s f ∧
      FindVisit e m a u₀ t v f tr ∧
      ((f.reg 10).toNat = 0 ∧ Selection m f.mem a (area e) (CommitteeFind.ref t.mem (probe a (area e+96)))) := by
  have target : start e + addr (findPC e) + signedDisplacement (deltas e.layout e.pr).find =
      e.layout.find := by
    rw [ha.targets.findRange]
    change start e + addr (findPC e) + (e.layout.find - (start e + addr (findPC e))) = _
    bv_omega
  have words := linkedCalls e.pr (deltas e.layout e.pr)
  obtain ⟨u₀,t,c,pc,back,mem,regs,call⟩ := launch ha h
    (by unfold findPC findSite;cases e.pr <;> decide) (by unfold findPC findSite;cases e.pr <;> decide)
    sp before _ _ words.2.2.2.2.1 words.2.2.2.2.2 target (findTarget _ _ ha.targets) ha.targets.findEven
  have orig : Before (stack e.env) m t.mem := by rw [mem];exact before
  have inputs : Registers (findEnv e.layout u₀ t) (CommitteeFind.argsList (probe a (area e+96))) := by
    intro j hj
    change j < 3 at hj
    have values : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases values with rfl|rfl|rfl
    · exact (regs 10 (by decide)).trans a0
    · exact (regs 11 (by decide)).trans a1
    · exact (regs 12 (by decide)).trans a2
  obtain ⟨v,f,tr,w,ready,final,saved,ret,recorded,res⟩ := invokeFind ha he orig c pc back inputs
    present (by rw [mem];exact query) (by rw [mem];exact pointer)
  refine ⟨u₀,t,v,f,tr,?_,ready,final,?_,?_,⟨orig,recorded,back,(by rw [mem];exact query)⟩,res⟩
  · exact Continuation.join call.1 w
  · unfold Saved at saved ⊢;rw [mem] at saved;exact saved
  · intro k hk
    exact (ret.2 k hk).trans (regs _ (preservedNe hk))

end Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot
