import LanternProofs.GetCommitteeCountPerSlot.Grants
import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.X86_64.GetCommitteeCountPerSlot.Frame

import LanternProofs.X86_64.ActivationChurn.Witness

namespace Lantern.Proofs.X86_64.GetCommitteeCountPerSlot

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000


open lantern_get_seed (fnAccessList fnAccessOf span_iff)
variable {e : Setup} {a : Args} {m : Lantern.Reference.Memory} {s t b : Cpu} {i j p n : Nat}


variable {v₀ : Env} {xs : List Nat} {rd₀ wr₀ : Lantern.Reference.Address → Prop}

def Registers (v : Env) (xs : List Nat) :=
  ∀ i (h : i < xs.length), v.cpu.regs.get (sysvArgRegs[i]!) = addr xs[i]

theorem childSP (ha : Admitted e m a) (v : Env) (sp : (v.cpu.regs.get .rsp) = addr (frame e-8)) :
    (v.cpu.regs.get .rsp).toNat = (frame e-8) := by
  have fit := frameFit ha
  rw [sp,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by unfold Fits at fit;omega)]

theorem childStack (ha : Admitted e m a) (v : Env) (sp : (v.cpu.regs.get .rsp) = addr (frame e-8))
    (bound : v.bound ≤ 736) : Nested (stack e.env) (stack v) (area e) := by
  have lim := limits ha
  have height := childSP ha v sp

  have lo : (stackLow v).toNat = frame e-v.bound := by
    unfold stackLow
    rw [BitVec.toNat_sub,BitVec.toNat_add,height,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : v.bound < 2^64)]
    change (2^64-v.bound+(frame e-8+8)%2^64)%2^64 = _
    rw [Nat.sub_add_cancel (by unfold frame;omega),Nat.add_mod_mod,
      show 2^64-v.bound+frame e = 2^64+(frame e-v.bound) by unfold frame;omega,
      Nat.add_mod_left,Nat.mod_eq_of_lt (by unfold frame;omega)]
  have range (p) (hp : stack v p) : frame e-v.bound ≤ p.toNat ∧ p.toNat < frame e := by
    unfold stack at hp
    rw [span_iff (by rw [lo];unfold frame;omega),lo,Nat.sub_add_cancel (by unfold frame;omega)] at hp
    exact hp
  constructor
  · intro p hp;have := range p hp;apply (stackRange ha).2;unfold frame at *;omega
  · intro p hp;have := range p hp;unfold area;omega

theorem keyExtent (ha : Admitted e m a) :
    Fits e.layout.key.toNat 166 ∧ ∀ p, Within e.layout.key.toNat 166 p → code e.env p := by
  have ft := ha.layout.fit
  have h0 := ha.layout.fourth
  have h1 := ha.layout.fifth
  have h2 := ha.layout.last
  have bound : e.layout.keyOffset+166 ≤ e.layout.size := by omega
  constructor
  · rw [Layout.key,Layout.atNat ft (by omega)]
    unfold Fits at *;omega
  · intro p hp
    apply (span_iff ft).2
    exact Layout.within ft bound hp

theorem findExtent (ha : Admitted e m a) :
    Fits e.layout.find.toNat 189 ∧ ∀ p, Within e.layout.find.toNat 189 p → code e.env p := by
  have ft := ha.layout.fit
  have h0 := ha.layout.fourth
  have h1 := ha.layout.fifth
  have h2 := ha.layout.last
  have bound : e.layout.findOffset+189 ≤ e.layout.size := by omega
  constructor
  · rw [Layout.find,Layout.atNat ft (by omega)]
    unfold Fits at *;omega
  · intro p hp
    apply (span_iff ft).2
    exact Layout.within ft bound hp

theorem permit (ha : Admitted e m a) (v : Env) (valid : v.valid) (load : v.loaded v.cpu.mem)
    (live : v.cpu.ms = none) (pc : v.cpu.rip = v.base + addr v.entryOffset)
    (df : v.cpu.flags.df = false) (sp : v.cpu.regs.get .rsp = addr (frame e-8))
    (ret : canonical (v.cpu.mem.readSize .q (v.cpu.regs.get .rsp)) = true)
    (bound : v.bound ≤ 736) (auth : v.authority = e.authority)
    (sub : ∀ p, code v p → code e.env p) (len : xs.length ≤ 6) (args : Registers v xs)
    (fit : ArgsFit xs) (ok : Access a (area e) rd₀ wr₀) :
    Admissible xs rd₀ wr₀ v v.cpu.mem.read := by
  have nested := childStack ha v sp bound
  have space₀ := space ha
  have lim := limits ha
  have height := childSP ha v sp
  have al := frameAligned ha
  refine ⟨valid,load,live,pc,fun _ => rfl,len,fit,args,df,?_,?_,ret,
    nested.stackApart space₀ sub ok,ok.dataApart space₀ sub,?_,?_,?_,?_⟩
  · unfold frame at *;omega
  · unfold frame at *;omega
  · intro p hp;rw [auth];exact ha.entry.codePerm p (sub p hp)
  · intro p hp;rw [auth];exact ha.entry.stackPerm p (nested.inside p hp)
  · intro p hp;rw [auth]
    rcases ok.read p hp with r|t
    · exact ha.entry.readPerm p r
    · exact (ha.entry.stackPerm p (space₀.temp p t)).1
  · intro p hp;rw [auth];exact ha.entry.stackPerm p (space₀.temp p (ok.write p hp))

end Lantern.Proofs.X86_64.GetCommitteeCountPerSlot
