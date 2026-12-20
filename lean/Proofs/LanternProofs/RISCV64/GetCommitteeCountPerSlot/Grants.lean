import LanternProofs.GetCommitteeCountPerSlot.Grants
import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.RISCV64.GetCommitteeCountPerSlot.Frame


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


variable {v₀ : Env} {xs : List Nat} {rd₀ wr₀ : Lantern.Reference.Address → Prop}

def Registers (v : Env) (xs : List Nat) :=
  ∀ i (h : i < xs.length), v.cpu.reg (BitVec.ofNat 5 (10 + i)) = addr xs[i]

theorem childSP (ha : Admitted e m a) (v : Env) (sp : (v.cpu.reg 2) = addr (frame e)) :
    (v.cpu.reg 2).toNat = (frame e) := by
  have fit := frameFit ha
  rw [sp,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by unfold Fits at fit;omega)]

theorem childStack (ha : Admitted e m a) (v : Env) (sp : (v.cpu.reg 2) = addr (frame e))
    (bound : v.bound ≤ 736) : Nested (stack e.env) (stack v) (area e) := by
  have lim := limits ha
  have height := childSP ha v sp

  constructor
  · intro p hp;apply (stackRange ha).2;unfold stack at hp;rw [height] at hp;unfold frame at *;omega
  · intro p hp;unfold stack at hp;rw [height] at hp;unfold area;omega

theorem keyExtent (ha : Admitted e m a) :
    Fits e.layout.key.toNat 172 ∧ ∀ p, Within e.layout.key.toNat 172 p → image e.env p := by
  have ft := ha.layout.fit
  have h0 := ha.layout.fourth
  have h1 := ha.layout.fifth
  have h2 := ha.layout.last
  have bound : e.layout.keyOffset+172 ≤ e.layout.size := by omega
  constructor
  · rw [Layout.key,Layout.atNat ft (by omega)]
    unfold Fits at *;omega
  · intro p hp
    exact Layout.within ft bound hp

theorem findExtent (ha : Admitted e m a) :
    Fits e.layout.find.toNat 272 ∧ ∀ p, Within e.layout.find.toNat 272 p → image e.env p := by
  have ft := ha.layout.fit
  have h0 := ha.layout.fourth
  have h1 := ha.layout.fifth
  have h2 := ha.layout.last
  have bound : e.layout.findOffset+272 ≤ e.layout.size := by omega
  constructor
  · rw [Layout.find,Layout.atNat ft (by omega)]
    unfold Fits at *;omega
  · intro p hp
    exact Layout.within ft bound hp

theorem permit (ha : Admitted e m a) (v : Env) (board : v.board) (view : v.view)
    (place : v.placed) (loaded : v.imageRead) (pc : v.cpu.pc = v.base + addr v.entryOffset)
    (sp : v.cpu.reg 2 = addr (frame e)) (even : (v.cpu.reg 1).toNat % 2 = 0)
    (bound : v.bound ≤ 736) (read : v.canRead = ramWindowPred) (write : v.canWrite = ramWindowPred)
    (sub : ∀ p, image v p → image e.env p) (len : xs.length ≤ 8) (args : Registers v xs)
    (fit : ArgsFit xs) (ok : Access a (area e) rd₀ wr₀) :
    Admissible xs v.bound rd₀ wr₀ v v.cpu.mem := by
  have nested := childStack ha v sp bound
  have localSpace := space ha
  have lim : 0x80000000+1072 ≤ top e ∧ top e ≤ 0x100000000 := ha.entry.stackRAM
  have height := childSP ha v sp
  have al := frameAligned ha
  refine ⟨board,view,place,loaded,fun _ => rfl,pc,len,args,fit,height.symm ▸ al,rfl,?_,even,
    nested.stackApart localSpace sub ok,ok.dataApart localSpace sub,?_,?_,?_⟩
  · unfold frame at *;omega
  · intro p hp;rw [read,write];exact ha.entry.stackPerm p (nested.inside p hp)
  · intro p hp;rw [read]
    rcases ok.read p hp with r|t
    · exact ha.entry.readPerm p r
    · exact (ha.entry.stackPerm p (localSpace.temp p t)).1
  · intro p hp;rw [read,write];exact ha.entry.stackPerm p (localSpace.temp p (ok.write p hp))

end Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot
