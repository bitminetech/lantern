import LanternReference.EarlierConsolidation
import LanternModels.ARM64.lantern_get_consolidation_churn_limitImage
import LanternProofs.ARM64.BalanceChurn.Equal

namespace Lantern.Proofs.ARM64.EarlierConsolidation

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.EarlierConsolidation Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem


def stepBound (m : Lantern.Reference.Memory) (a : Args) :=
  18 + Lantern.Proofs.ARM64.BalanceChurn.stepBound m a

abbrev mkEvent := lantern_get_total_active_balance.mkEvent

def words := Lantern.Models.ARM64.lantern_get_consolidation_churn_limit.words0

def count := 18
def index := 5
def dist := 8
def cfgDist := 24
def outDist := 16
def resumePC := 24
def tailPC := 64

def linkedWords (base cBase : BitVec 64) :=
  ((words).set! (index) (blWord (callImm (base + BitVec.ofNat 64 (4 * index)) cBase))).toList

structure Site extends Lantern.Proofs.ARM64.BalanceChurn.Site where
  target : BitVec 64

def child (e : Contract.Env) (l : Site) (s : Arm64.State) : Contract.Env :=
  { e with
    state := s
    base := l.target
    textBytes := 88
    prog := Arm64.Program.ofWords l.target (Lantern.Proofs.ARM64.BalanceChurn.linkedWords .balance l.target l.callee)
    entryOffset := 0
    stackBytes := 112
    mkEvent := mkEvent }

structure Layout (e : Contract.Env) (a : Args) (l : Site) : Prop where
  text : e.textBytes = 4 * count
  entry : e.entryOffset = 0
  events : e.mkEvent = mkEvent
  code : e.prog = Arm64.Program.ofWords e.base (linkedWords e.base l.target)
  call : CallReach (e.base + BitVec.ofNat 64 (4 * index)) l.target
  callee : e.calleeName l.target = (Lantern.Reference.BalanceChurn.spec .balance).name
  parent : (child e l e.state).prog.CodeLoaded e.state.mem
  room : Fits l.target.toNat 88
  free : ∀ p, Within l.target.toNat 88 p → ¬stack e p ∧ ¬Within a.out 8 p ∧ ¬image e p
  inner : Lantern.Proofs.ARM64.BalanceChurn.Layout .balance (child e l e.state) a l.toSite
  images : ∀ p, Within l.callee.toNat l.extent p ∨ Within l.epoch.toNat 24 p ∨
      Within l.slot.toNat 20 p → ¬stack e p ∧ ¬Within a.out 8 p ∧ ¬image e p
  separate : ∀ p, argumentByte a p → ¬stack e p
  state : ∀ p, Within a.state a.stateBytes p → e.state.mem.canRead p 1 = true
  scratch : ∀ p, Within a.scratch a.scratchBytes p →
    e.state.mem.canRead p 1 = true ∧ e.state.mem.canWrite p 1 = true

abbrev Valid (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args) :=
  Admissible (argsList a) 160 (readable m a) (Within a.out 8) e m

def linkedArr (base cBase : BitVec 64) := (linkedWords base cBase).toArray

theorem callerLinkedArr_size (base cBase : BitVec 64) :
    (linkedArr base cBase).size = count := by rfl

theorem caller_fetchAt {e : Contract.Env} {cBase : BitVec 64}
    (hProg : e.prog = Arm64.Program.ofWords e.base (linkedWords e.base cBase))
    (k : Fin count) (mem : Arm64.Memory)
    (hloadM : (Arm64.Program.ofWords e.base (linkedWords e.base cBase)).CodeLoaded mem)
    (inst : Arm64.Instr)
    (hdec : Arm64.decode ((linkedArr e.base cBase)[k.val]'(by rw [callerLinkedArr_size]; exact k.isLt)) = some inst) :
    e.prog.fetchMem mem (e.base + BitVec.ofNat 64 (4 * k.val)) = some inst := by
  have hwords : linkedWords e.base cBase = (linkedArr e.base cBase).toList := rfl
  have hlt : k.val < (linkedArr e.base cBase).size := by
    rw [callerLinkedArr_size]; exact k.isLt
  rw [hProg, ← hdec]
  exact fetch_word_at e.base (linkedArr e.base cBase) mem (hwords ▸ hloadM) ⟨k.val, hlt⟩

namespace BalanceCode

abbrev i0 : Instr := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (-48#64))
abbrev i1 : Instr := .addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false
abbrev i2 : Instr := .stp .W64 (.gpr 0#5) (.gpr 1#5) (.Offset .sp 16#64)
abbrev i3 : Instr := .str .X64 (.gpr 3#5) (.Offset .sp 32#64)
abbrev i4 : Instr := .addSubImm .W64 .ADD (.gpr 3#5) .sp 40#12 false
abbrev i6 : Instr := .cbz .W64 true (.gpr 0#5) 40
abbrev i7 : Instr := .ldp .W64 false (.gpr 0#5) (.gpr 1#5) (.Offset .sp 16#64)
abbrev i8 : Instr := .ldr .W64 .X64 false (.gpr 9#5) (.Offset .sp 40#64)
abbrev i9 : Instr := .ldr .W64 .X64 false (.gpr 10#5) (.Offset (.gpr 1#5) 184#64)
abbrev i10 : Instr := .addSubShift .W64 .SUBS .xzr (.gpr 9#5) (.gpr 10#5) .LSL 0
abbrev i11 : Instr := .condSelect .W64 .CSEL (.gpr 10#5) (.gpr 9#5) (.gpr 10#5) .CC
abbrev i12 : Instr := .addSubShift .W64 .SUB (.gpr 9#5) (.gpr 9#5) (.gpr 10#5) .LSL 0
abbrev i13 : Instr := .ldr .W64 .X64 false (.gpr 3#5) (.Offset .sp 32#64)
abbrev i14 : Instr := .str .X64 (.gpr 9#5) (.Offset (.gpr 3#5) 0#64)
abbrev i15 : Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
abbrev i16 : Instr := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 48#64)
abbrev i17 : Instr := .ret (.gpr 30#5)

theorem dec0 (b c : BitVec 64) :
    decode ((linkedArr b c)[0]'(by rw [callerLinkedArr_size]; decide)) =
      some i0 := by
  exact (show decode (words)[0] = some i0 from by decide)

theorem dec1 (b c : BitVec 64) :
    decode ((linkedArr b c)[1]'(by rw [callerLinkedArr_size]; decide)) =
      some i1 := by
  exact (show decode (words)[1] = some i1 from by decide)

theorem dec2 (b c : BitVec 64) :
    decode ((linkedArr b c)[2]'(by rw [callerLinkedArr_size]; decide)) =
      some i2 := by
  exact (show decode (words)[2] = some i2 from by decide)

theorem dec3 (b c : BitVec 64) :
    decode ((linkedArr b c)[3]'(by rw [callerLinkedArr_size]; decide)) =
      some i3 := by
  exact (show decode (words)[3] = some i3 from by decide)

theorem dec4 (b c : BitVec 64) :
    decode ((linkedArr b c)[4]'(by rw [callerLinkedArr_size]; decide)) =
      some i4 := by
  exact (show decode (words)[4] = some i4 from by decide)

theorem dec5 (b c : BitVec 64) :
    decode ((linkedArr b c)[5]'(by rw [callerLinkedArr_size]; decide)) =
      some (.bl ((callImm (b + 20#64) c).signExtend 64 <<< 2)) := by
  exact Lantern.Proofs.ARM64.BalanceChurn.decode_blWord (callImm (b + 20#64) c)

theorem dec6 (b c : BitVec 64) :
    decode ((linkedArr b c)[6]'(by rw [callerLinkedArr_size]; decide)) =
      some i6 := by
  exact (show decode (words)[6] = some i6 from by decide)

theorem dec7 (b c : BitVec 64) :
    decode ((linkedArr b c)[7]'(by rw [callerLinkedArr_size]; decide)) =
      some i7 := by
  exact (show decode (words)[7] = some i7 from by decide)

theorem dec8 (b c : BitVec 64) :
    decode ((linkedArr b c)[8]'(by rw [callerLinkedArr_size]; decide)) =
      some i8 := by
  exact (show decode (words)[8] = some i8 from by decide)

theorem dec9 (b c : BitVec 64) :
    decode ((linkedArr b c)[9]'(by rw [callerLinkedArr_size]; decide)) =
      some i9 := by
  exact (show decode (words)[9] = some i9 from by decide)

theorem dec10 (b c : BitVec 64) :
    decode ((linkedArr b c)[10]'(by rw [callerLinkedArr_size]; decide)) =
      some i10 := by
  exact (show decode (words)[10] = some i10 from by decide)

theorem dec11 (b c : BitVec 64) :
    decode ((linkedArr b c)[11]'(by rw [callerLinkedArr_size]; decide)) =
      some i11 := by
  exact (show decode (words)[11] = some i11 from by decide)

theorem dec12 (b c : BitVec 64) :
    decode ((linkedArr b c)[12]'(by rw [callerLinkedArr_size]; decide)) =
      some i12 := by
  exact (show decode (words)[12] = some i12 from by decide)

theorem dec13 (b c : BitVec 64) :
    decode ((linkedArr b c)[13]'(by rw [callerLinkedArr_size]; decide)) =
      some i13 := by
  exact (show decode (words)[13] = some i13 from by decide)

theorem dec14 (b c : BitVec 64) :
    decode ((linkedArr b c)[14]'(by rw [callerLinkedArr_size]; decide)) =
      some i14 := by
  exact (show decode (words)[14] = some i14 from by decide)

theorem dec15 (b c : BitVec 64) :
    decode ((linkedArr b c)[15]'(by rw [callerLinkedArr_size]; decide)) =
      some i15 := by
  exact (show decode (words)[15] = some i15 from by decide)

theorem dec16 (b c : BitVec 64) :
    decode ((linkedArr b c)[16]'(by rw [callerLinkedArr_size]; decide)) =
      some i16 := by
  exact (show decode (words)[16] = some i16 from by decide)

theorem dec17 (b c : BitVec 64) :
    decode ((linkedArr b c)[17]'(by rw [callerLinkedArr_size]; decide)) =
      some i17 := by
  exact (show decode (words)[17] = some i17 from by decide)

end BalanceCode

end Lantern.Proofs.ARM64.EarlierConsolidation
