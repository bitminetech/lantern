import LanternReference.ActivationCall
import LanternModels.ARM64.lantern_get_activation_exit_churn_limitImage
import LanternModels.ARM64.lantern_get_activation_churn_limitImage
import LanternProofs.ARM64.BalanceChurn.Equal

namespace Lantern.Proofs.ARM64.ActivationChurn

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ActivationChurn Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem


def stepBound (m : Lantern.Reference.Memory) (a : Args) :=
  17 + Lantern.Proofs.ARM64.BalanceChurn.stepBound m a

abbrev mkEvent := lantern_get_total_active_balance.mkEvent

def words : Kind → Array (BitVec 32)
  | .balance => Lantern.Models.ARM64.lantern_get_activation_exit_churn_limit.words0
  | .exit => Lantern.Models.ARM64.lantern_get_activation_churn_limit.words0

def count (k : Kind) : Nat := match k with | .balance => 17 | .exit => 15
def index (k : Kind) : Nat := match k with | .balance => 5 | .exit => 4
def dist (k : Kind) : Nat := match k with | .balance => 8 | .exit => 16
def cfgDist (k : Kind) : Nat := match k with | .balance => 24 | .exit => 32
def outDist (k : Kind) : Nat := match k with | .balance => 16 | .exit => 24
def resumePC (k : Kind) : Nat := match k with | .balance => 24 | .exit => 20
def tailPC (k : Kind) : Nat := match k with | .balance => 60 | .exit => 52

def linkedWords (k : Kind) (base cBase : BitVec 64) :=
  ((words k).set! (index k) (blWord (callImm (base + BitVec.ofNat 64 (4 * index k)) cBase))).toList

structure Site extends Lantern.Proofs.ARM64.BalanceChurn.Site where
  target : BitVec 64

def child (k : Kind) (e : Contract.Env) (l : Site) (s : Arm64.State) : Contract.Env :=
  { e with
    state := s
    base := l.target
    textBytes := 88
    prog := Arm64.Program.ofWords l.target (Lantern.Proofs.ARM64.BalanceChurn.linkedWords k l.target l.callee)
    entryOffset := 0
    stackBytes := 112
    mkEvent := mkEvent }

structure Layout (k : Kind) (e : Contract.Env) (a : Args) (l : Site) : Prop where
  text : e.textBytes = 4 * count k
  entry : e.entryOffset = 0
  events : e.mkEvent = mkEvent
  code : e.prog = Arm64.Program.ofWords e.base (linkedWords k e.base l.target)
  call : CallReach (e.base + BitVec.ofNat 64 (4 * index k)) l.target
  callee : e.calleeName l.target = (Lantern.Reference.BalanceChurn.spec k).name
  parent : (child k e l e.state).prog.CodeLoaded e.state.mem
  room : Fits l.target.toNat 88
  free : ∀ p, Within l.target.toNat 88 p → ¬stack e p ∧ ¬Within a.out 8 p ∧ ¬image e p
  inner : Lantern.Proofs.ARM64.BalanceChurn.Layout k (child k e l e.state) a l.toSite
  images : ∀ p, Within l.callee.toNat l.extent p ∨ Within l.epoch.toNat 24 p ∨
      Within l.slot.toNat 20 p → ¬stack e p ∧ ¬Within a.out 8 p ∧ ¬image e p
  separate : ∀ p, argumentByte a p → ¬stack e p
  state : ∀ p, Within a.state a.stateBytes p → e.state.mem.canRead p 1 = true
  scratch : ∀ p, Within a.scratch a.scratchBytes p →
    e.state.mem.canRead p 1 = true ∧ e.state.mem.canWrite p 1 = true

abbrev Valid (k : Kind) (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args) :=
  Admissible (argsList a) 160 (readable k m a) (Within a.out 8) e m

def linkedArr (k : Kind) (base cBase : BitVec 64) := (linkedWords k base cBase).toArray

theorem callerLinkedArr_size (k : Kind) (base cBase : BitVec 64) :
    (linkedArr k base cBase).size = count k := by cases k <;> rfl

theorem caller_fetchAt {kind : Kind} {e : Contract.Env} {cBase : BitVec 64}
    (hProg : e.prog = Arm64.Program.ofWords e.base (linkedWords kind e.base cBase))
    (k : Fin (count kind)) (mem : Arm64.Memory)
    (hloadM : (Arm64.Program.ofWords e.base (linkedWords kind e.base cBase)).CodeLoaded mem)
    (inst : Arm64.Instr)
    (hdec : Arm64.decode ((linkedArr kind e.base cBase)[k.val]'(by rw [callerLinkedArr_size]; exact k.isLt)) = some inst) :
    e.prog.fetchMem mem (e.base + BitVec.ofNat 64 (4 * k.val)) = some inst := by
  have hwords : linkedWords kind e.base cBase = (linkedArr kind e.base cBase).toList := rfl
  have hlt : k.val < (linkedArr kind e.base cBase).size := by
    rw [callerLinkedArr_size]; exact k.isLt
  rw [hProg, ← hdec]
  exact fetch_word_at e.base (linkedArr kind e.base cBase) mem (hwords ▸ hloadM) ⟨k.val, hlt⟩

namespace BalanceCode

abbrev i0 : Instr := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (-48#64))
abbrev i1 : Instr := .addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false
abbrev i2 : Instr := .stp .W64 (.gpr 0#5) (.gpr 1#5) (.Offset .sp 16#64)
abbrev i3 : Instr := .str .X64 (.gpr 3#5) (.Offset .sp 32#64)
abbrev i4 : Instr := .addSubImm .W64 .ADD (.gpr 3#5) .sp 40#12 false
abbrev i6 : Instr := .cbz .W64 true (.gpr 0#5) 36
abbrev i7 : Instr := .ldp .W64 false (.gpr 0#5) (.gpr 1#5) (.Offset .sp 16#64)
abbrev i8 : Instr := .ldr .W64 .X64 false (.gpr 9#5) (.Offset .sp 40#64)
abbrev i9 : Instr := .ldr .W64 .X64 false (.gpr 10#5) (.Offset (.gpr 1#5) 184#64)
abbrev i10 : Instr := .addSubShift .W64 .SUBS .xzr (.gpr 9#5) (.gpr 10#5) .LSL 0
abbrev i11 : Instr := .condSelect .W64 .CSEL (.gpr 9#5) (.gpr 9#5) (.gpr 10#5) .CC
abbrev i12 : Instr := .ldr .W64 .X64 false (.gpr 3#5) (.Offset .sp 32#64)
abbrev i13 : Instr := .str .X64 (.gpr 9#5) (.Offset (.gpr 3#5) 0#64)
abbrev i14 : Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
abbrev i15 : Instr := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 48#64)
abbrev i16 : Instr := .ret (.gpr 30#5)

theorem dec0 (b c : BitVec 64) :
    decode ((linkedArr .balance b c)[0]'(by rw [callerLinkedArr_size]; decide)) =
      some i0 := by
  exact (show decode (words .balance)[0] = some i0 from by decide)

theorem dec1 (b c : BitVec 64) :
    decode ((linkedArr .balance b c)[1]'(by rw [callerLinkedArr_size]; decide)) =
      some i1 := by
  exact (show decode (words .balance)[1] = some i1 from by decide)

theorem dec2 (b c : BitVec 64) :
    decode ((linkedArr .balance b c)[2]'(by rw [callerLinkedArr_size]; decide)) =
      some i2 := by
  exact (show decode (words .balance)[2] = some i2 from by decide)

theorem dec3 (b c : BitVec 64) :
    decode ((linkedArr .balance b c)[3]'(by rw [callerLinkedArr_size]; decide)) =
      some i3 := by
  exact (show decode (words .balance)[3] = some i3 from by decide)

theorem dec4 (b c : BitVec 64) :
    decode ((linkedArr .balance b c)[4]'(by rw [callerLinkedArr_size]; decide)) =
      some i4 := by
  exact (show decode (words .balance)[4] = some i4 from by decide)

theorem dec5 (b c : BitVec 64) :
    decode ((linkedArr .balance b c)[5]'(by rw [callerLinkedArr_size]; decide)) =
      some (.bl ((callImm (b + 20#64) c).signExtend 64 <<< 2)) := by
  exact Lantern.Proofs.ARM64.BalanceChurn.decode_blWord (callImm (b + 20#64) c)

theorem dec6 (b c : BitVec 64) :
    decode ((linkedArr .balance b c)[6]'(by rw [callerLinkedArr_size]; decide)) =
      some i6 := by
  exact (show decode (words .balance)[6] = some i6 from by decide)

theorem dec7 (b c : BitVec 64) :
    decode ((linkedArr .balance b c)[7]'(by rw [callerLinkedArr_size]; decide)) =
      some i7 := by
  exact (show decode (words .balance)[7] = some i7 from by decide)

theorem dec8 (b c : BitVec 64) :
    decode ((linkedArr .balance b c)[8]'(by rw [callerLinkedArr_size]; decide)) =
      some i8 := by
  exact (show decode (words .balance)[8] = some i8 from by decide)

theorem dec9 (b c : BitVec 64) :
    decode ((linkedArr .balance b c)[9]'(by rw [callerLinkedArr_size]; decide)) =
      some i9 := by
  exact (show decode (words .balance)[9] = some i9 from by decide)

theorem dec10 (b c : BitVec 64) :
    decode ((linkedArr .balance b c)[10]'(by rw [callerLinkedArr_size]; decide)) =
      some i10 := by
  exact (show decode (words .balance)[10] = some i10 from by decide)

theorem dec11 (b c : BitVec 64) :
    decode ((linkedArr .balance b c)[11]'(by rw [callerLinkedArr_size]; decide)) =
      some i11 := by
  exact (show decode (words .balance)[11] = some i11 from by decide)

theorem dec12 (b c : BitVec 64) :
    decode ((linkedArr .balance b c)[12]'(by rw [callerLinkedArr_size]; decide)) =
      some i12 := by
  exact (show decode (words .balance)[12] = some i12 from by decide)

theorem dec13 (b c : BitVec 64) :
    decode ((linkedArr .balance b c)[13]'(by rw [callerLinkedArr_size]; decide)) =
      some i13 := by
  exact (show decode (words .balance)[13] = some i13 from by decide)

theorem dec14 (b c : BitVec 64) :
    decode ((linkedArr .balance b c)[14]'(by rw [callerLinkedArr_size]; decide)) =
      some i14 := by
  exact (show decode (words .balance)[14] = some i14 from by decide)

theorem dec15 (b c : BitVec 64) :
    decode ((linkedArr .balance b c)[15]'(by rw [callerLinkedArr_size]; decide)) =
      some i15 := by
  exact (show decode (words .balance)[15] = some i15 from by decide)

theorem dec16 (b c : BitVec 64) :
    decode ((linkedArr .balance b c)[16]'(by rw [callerLinkedArr_size]; decide)) =
      some i16 := by
  exact (show decode (words .balance)[16] = some i16 from by decide)

end BalanceCode

namespace ExitCode

abbrev i0 : Instr := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (-48#64))
abbrev i1 : Instr := .addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false
abbrev i2 : Instr := .stp .W64 (.gpr 1#5) (.gpr 3#5) (.Offset .sp 16#64)
abbrev i3 : Instr := .addSubImm .W64 .ADD (.gpr 3#5) .sp 32#12 false
abbrev i5 : Instr := .cbz .W64 true (.gpr 0#5) 32
abbrev i6 : Instr := .ldp .W64 false (.gpr 1#5) (.gpr 3#5) (.Offset .sp 16#64)
abbrev i7 : Instr := .ldr .W64 .X64 false (.gpr 9#5) (.Offset .sp 32#64)
abbrev i8 : Instr := .ldr .W64 .X64 false (.gpr 10#5) (.Offset (.gpr 1#5) 1384#64)
abbrev i9 : Instr := .addSubShift .W64 .SUBS .xzr (.gpr 9#5) (.gpr 10#5) .LSL 0
abbrev i10 : Instr := .condSelect .W64 .CSEL (.gpr 9#5) (.gpr 9#5) (.gpr 10#5) .CC
abbrev i11 : Instr := .str .X64 (.gpr 9#5) (.Offset (.gpr 3#5) 0#64)
abbrev i12 : Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
abbrev i13 : Instr := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 48#64)
abbrev i14 : Instr := .ret (.gpr 30#5)

theorem dec0 (b c : BitVec 64) :
    decode ((linkedArr .exit b c)[0]'(by rw [callerLinkedArr_size]; decide)) =
      some i0 := by
  exact (show decode (words .exit)[0] = some i0 from by decide)

theorem dec1 (b c : BitVec 64) :
    decode ((linkedArr .exit b c)[1]'(by rw [callerLinkedArr_size]; decide)) =
      some i1 := by
  exact (show decode (words .exit)[1] = some i1 from by decide)

theorem dec2 (b c : BitVec 64) :
    decode ((linkedArr .exit b c)[2]'(by rw [callerLinkedArr_size]; decide)) =
      some i2 := by
  exact (show decode (words .exit)[2] = some i2 from by decide)

theorem dec3 (b c : BitVec 64) :
    decode ((linkedArr .exit b c)[3]'(by rw [callerLinkedArr_size]; decide)) =
      some i3 := by
  exact (show decode (words .exit)[3] = some i3 from by decide)

theorem dec4 (b c : BitVec 64) :
    decode ((linkedArr .exit b c)[4]'(by rw [callerLinkedArr_size]; decide)) =
      some (.bl ((callImm (b + 16#64) c).signExtend 64 <<< 2)) := by
  exact Lantern.Proofs.ARM64.BalanceChurn.decode_blWord (callImm (b + 16#64) c)

theorem dec5 (b c : BitVec 64) :
    decode ((linkedArr .exit b c)[5]'(by rw [callerLinkedArr_size]; decide)) =
      some i5 := by
  exact (show decode (words .exit)[5] = some i5 from by decide)

theorem dec6 (b c : BitVec 64) :
    decode ((linkedArr .exit b c)[6]'(by rw [callerLinkedArr_size]; decide)) =
      some i6 := by
  exact (show decode (words .exit)[6] = some i6 from by decide)

theorem dec7 (b c : BitVec 64) :
    decode ((linkedArr .exit b c)[7]'(by rw [callerLinkedArr_size]; decide)) =
      some i7 := by
  exact (show decode (words .exit)[7] = some i7 from by decide)

theorem dec8 (b c : BitVec 64) :
    decode ((linkedArr .exit b c)[8]'(by rw [callerLinkedArr_size]; decide)) =
      some i8 := by
  exact (show decode (words .exit)[8] = some i8 from by decide)

theorem dec9 (b c : BitVec 64) :
    decode ((linkedArr .exit b c)[9]'(by rw [callerLinkedArr_size]; decide)) =
      some i9 := by
  exact (show decode (words .exit)[9] = some i9 from by decide)

theorem dec10 (b c : BitVec 64) :
    decode ((linkedArr .exit b c)[10]'(by rw [callerLinkedArr_size]; decide)) =
      some i10 := by
  exact (show decode (words .exit)[10] = some i10 from by decide)

theorem dec11 (b c : BitVec 64) :
    decode ((linkedArr .exit b c)[11]'(by rw [callerLinkedArr_size]; decide)) =
      some i11 := by
  exact (show decode (words .exit)[11] = some i11 from by decide)

theorem dec12 (b c : BitVec 64) :
    decode ((linkedArr .exit b c)[12]'(by rw [callerLinkedArr_size]; decide)) =
      some i12 := by
  exact (show decode (words .exit)[12] = some i12 from by decide)

theorem dec13 (b c : BitVec 64) :
    decode ((linkedArr .exit b c)[13]'(by rw [callerLinkedArr_size]; decide)) =
      some i13 := by
  exact (show decode (words .exit)[13] = some i13 from by decide)

theorem dec14 (b c : BitVec 64) :
    decode ((linkedArr .exit b c)[14]'(by rw [callerLinkedArr_size]; decide)) =
      some i14 := by
  exact (show decode (words .exit)[14] = some i14 from by decide)

end ExitCode


end Lantern.Proofs.ARM64.ActivationChurn
