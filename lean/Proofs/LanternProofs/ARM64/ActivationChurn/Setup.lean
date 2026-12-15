import LanternProofs.ARM64.ActivationChurn.Program

namespace Lantern.Proofs.ARM64.ActivationChurn

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ActivationChurn Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem


def preTrace (k : Kind) (b sp c : BitVec 64) : List Event :=
  match k with
  | .balance =>
    [⟨b,sp,[⟨true,sp - 48#64,8⟩,⟨true,sp - 40#64,8⟩],none⟩,
   ⟨b + 4#64,sp - 48#64,[],none⟩,
   ⟨b + 8#64,sp - 48#64,[⟨true,sp - 32#64,8⟩,⟨true,sp - 24#64,8⟩],none⟩,
   ⟨b + 12#64,sp - 48#64,[⟨true,sp - 16#64,8⟩],none⟩,⟨b + 16#64,sp - 48#64,[],none⟩,⟨b + 20#64,sp - 48#64,[],some c⟩]

  | .exit =>
    [⟨b,sp,[⟨true,sp - 48#64,8⟩,⟨true,sp - 40#64,8⟩],none⟩,
   ⟨b + 4#64,sp - 48#64,[],none⟩,
   ⟨b + 8#64,sp - 48#64,[⟨true,sp - 32#64,8⟩,⟨true,sp - 24#64,8⟩],none⟩,
   ⟨b + 12#64,sp - 48#64,[],none⟩,⟨b + 16#64,sp - 48#64,[],some c⟩]

structure Saved (k : Kind) (e : Contract.Env) (a : Args) (m : Arm64.Memory) : Prop where
  fp : m.read64 (e.state.sp - 48) = e.state.readReg64 (argReg 29)
  lr : m.read64 (e.state.sp - 40) = e.state.readReg64 (argReg 30)
  cfg : m.read64 (e.state.sp - BitVec.ofNat 64 (cfgDist k)) = addr a.config
  dst : m.read64 (e.state.sp - BitVec.ofNat 64 (outDist k)) = addr a.out

structure Pre (k : Kind) (e : Contract.Env) (a : Args) (l : Site) (s : Arm64.State) : Prop where
  run : s.status = .Running
  pc : s.pc = l.target
  sp : s.sp = e.state.sp - 48
  x0 : s.readReg64 (argReg 0) = addr a.state
  x1 : s.readReg64 (argReg 1) = addr a.config
  x2 : s.readReg64 (argReg 2) = addr a.scratch
  x3 : s.readReg64 (argReg 3) = e.state.sp - BitVec.ofNat 64 (dist k)
  lr : s.readReg64 (argReg 30) = e.base + BitVec.ofNat 64 (resumePC k)
  rest : ∀ i, 4 ≤ i → i ≤ 28 → s.readReg64 (argReg i) = e.state.readReg64 (argReg i)
  saved : Saved k e a s.mem
  perm : ∀ p, s.mem.perm p = e.state.mem.perm p
  lazy : ∀ p, e.state.mem.isLazyFree p = false → s.mem.isLazyFree p = false
  outside : ∀ p, ¬stack e p → s.mem.read8 p = e.state.mem.read8 p
  lift : ∀ f ev, DWalk e.prog e.mkEvent 1 s f ev →
    DWalk e.prog e.mkEvent 0 e.state f (preTrace k e.base e.state.sp l.target ++ ev)


end Lantern.Proofs.ARM64.ActivationChurn
