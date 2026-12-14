/-!
Target, fork, preset, image and relocation metadata shared across `lantern`
models and verification scripts (`ARCHITECTURE.md` sections 5, 7, 8).
-/
namespace Lantern.Models

/-- Supported operating systems (`ARCHITECTURE.md` section 7). -/
inductive Os where
  | linux
  | windows
  | macos
  deriving DecidableEq, Repr

/-- Supported CPU instruction set architectures (`ARCHITECTURE.md` section 7). -/
inductive Isa where
  | x86_64
  | arm64
  | riscv64
  deriving DecidableEq, Repr

/-- The 7 supported `(OS, ISA)` targets (`ARCHITECTURE.md` section 7).
Windows and macOS on RISC-V are unsupported. -/
def Target.supported (os : Os) (isa : Isa) : Bool :=
  match os, isa with
  | .windows, .riscv64 => false
  | .macos, .riscv64 => false
  | _, _ => true

/-- All supported operating systems for a given ISA. -/
def Isa.oses : Isa → List Os
  | .x86_64 => [.linux, .windows, .macos]
  | .arm64 => [.linux, .windows, .macos]
  | .riscv64 => [.linux]

/-- Object file formats used by the supported operating systems. -/
inductive ImageFormat where
  | elf
  | macho
  | pecoff
  deriving DecidableEq, Repr

def Os.imageFormat : Os → ImageFormat
  | .linux => .elf
  | .macos => .macho
  | .windows => .pecoff

/-- C symbol prefix on the target OS (`_` on macOS, empty elsewhere). -/
def Os.symbolPrefix : Os → String
  | .macos => "_"
  | .linux | .windows => ""

/-- `lantern` build presets (`include/mainnet/preset.inc`, `include/minimal/preset.inc`). -/
inductive Preset where
  | mainnet
  | minimal
  deriving DecidableEq, Repr

/-- `lantern` consensus forks (`include/forks.inc`, `FORK = 0..7`). -/
inductive Fork where
  | phase0
  | altair
  | bellatrix
  | capella
  | deneb
  | electra
  | fulu
  | gloas
  deriving DecidableEq, Repr

def Fork.name : Fork → String
  | .phase0 => "phase0"
  | .altair => "altair"
  | .bellatrix => "bellatrix"
  | .capella => "capella"
  | .deneb => "deneb"
  | .electra => "electra"
  | .fulu => "fulu"
  | .gloas => "gloas"

def Fork.number : Fork → Nat
  | .phase0 => 0
  | .altair => 1
  | .bellatrix => 2
  | .capella => 3
  | .deneb => 4
  | .electra => 5
  | .fulu => 6
  | .gloas => 7

/-- All 8 forks in chronological order. -/
def allForks : List Fork :=
  [.phase0, .altair, .bellatrix, .capella, .deneb, .electra, .fulu, .gloas]

/-- Strip leading `_` (macOS) and normalize `lantern_<fork>_<name>` to `lantern_<name>`. -/
def normalizeSymbol (sym : String) : String :=
  let s := if sym.startsWith "_" then String.ofList (sym.toList.drop 1) else sym
  match allForks.find? fun fk => s.startsWith s!"lantern_{fk.name}_" with
  | some fk => "lantern_" ++ String.ofList (s.toList.drop ("lantern_".length + fk.name.length + 1))
  | none => s

/-- A recorded function entry inside an assembled image or object. -/
structure FunctionEntry where
  name : String
  offset : Nat
  size : Nat := 0
  stackBytes : Nat := 0
  forkDependent : Bool := false
  deriving DecidableEq, Repr

/-- A recorded call or symbol relocation inside an object/image. -/
structure Relocation where
  offset : Nat
  target : String
  kind : String
  deriving DecidableEq, Repr

/-- An assembled executable code image for a given ISA, preset, and optional fork. -/
structure CodeImage where
  isa : Isa
  preset : Preset
  fork : Option Fork := none
  bytes : ByteArray
  functions : List FunctionEntry
  relocations : List Relocation := []

end Lantern.Models
