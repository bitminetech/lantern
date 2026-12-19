import LanternProofs.AddValidatorToRegistry.Agreement

namespace Lantern.Reference.AddValidatorToRegistry

open Lantern.Models

inductive Profile where
  | mainPhase
  | mainAltair
  | mainBellatrix
  | mainElectra
  | mainGloas
  | miniPhase
  | miniAltair
  | miniBellatrix
  | miniElectra
  | miniGloas
  deriving DecidableEq, Repr

def profileOf : Preset → Fork → Profile
  | .mainnet, .phase0 => .mainPhase
  | .mainnet, .altair => .mainAltair
  | .mainnet, .bellatrix => .mainBellatrix
  | .mainnet, .capella => .mainBellatrix
  | .mainnet, .deneb => .mainBellatrix
  | .mainnet, .electra => .mainElectra
  | .mainnet, .fulu => .mainElectra
  | .mainnet, .gloas => .mainGloas
  | .minimal, .phase0 => .miniPhase
  | .minimal, .altair => .miniAltair
  | .minimal, .bellatrix => .miniBellatrix
  | .minimal, .capella => .miniBellatrix
  | .minimal, .deneb => .miniBellatrix
  | .minimal, .electra => .miniElectra
  | .minimal, .fulu => .miniElectra
  | .minimal, .gloas => .miniGloas

def profile (a : Args) := profileOf a.preset a.fork

def newCap : Profile → Bool
  | .mainElectra | .mainGloas | .miniElectra | .miniGloas => true
  | _ => false

theorem profile_cap (a : Args) : newCap (profile a) = GetValidatorFromDeposit.modern a.deposit := by
  unfold profile GetValidatorFromDeposit.modern Args.deposit
  dsimp only
  cases a.preset <;> cases a.fork <;> rfl

end Lantern.Reference.AddValidatorToRegistry
