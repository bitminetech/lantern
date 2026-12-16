import LanternProofs.ARM64.BuilderPaymentQuorum.Steps
import LanternReference.AncestorCall
import LanternModels.ARM64.lantern_get_ancestorImage
import LanternProofs.ARM64.Ancestor

namespace Lantern.Proofs.ARM64.GetAncestor

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.GetAncestor Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem


open Lantern.Reference.Ancestor (Args argsList Shape)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

open Lantern.ARM64.Ancestor (floatingState)
open Lantern.Proofs.ARM64.lantern_app_store_slot (event)
open BuilderPaymentQuorum (decode_blWord)

def stepBound (_ : Lantern.Reference.Memory) (a : Args) := 32 + 8*a.size

def count (g : Bool) : Nat := if g then 5 else 21
def site (g : Bool) : Nat := if g then 2 else 12
def depth (g : Bool) : Nat := if g then 16 else 64
def linked (g : Bool) (b c : BitVec 64) :=
  let w := if g then lantern_get_ancestor.words1 else lantern_get_ancestor.words0
  w.set! (site g) (blWord (callImm (b + addr (4*site g)) c))

theorem length (g : Bool) (b c : BitVec 64) : (linked g b c).size = count g := by
  cases g <;> rfl

def child (e : Contract.Env) (c : BitVec 64) (a : Args) (s : State) : Contract.Env :=
  {e with
    state := s, base := c, entryOffset := 0, stackBytes := 0, textBytes := 80,
    prog := .ofWords c (Lantern.ARM64.Ancestor.words a.shape).toList, mkEvent := event}

structure Layout (g : Bool) (e : Contract.Env) (a : Args) (c : BitVec 64) : Prop where
  chosen : g = decide (a.fork = .gloas)
  text : e.textBytes = 4 * count g
  entry : e.entryOffset = 0
  events : e.mkEvent = event
  code : e.prog = Program.ofWords e.base (linked g e.base c).toList
  reach : CallReach (e.base + addr (4*site g)) c
  name : e.calleeName c = "lantern_ancestor"
  loaded : (child e c a e.state).prog.CodeLoaded e.state.mem
  fits : Fits c.toNat 80
  images : ∀ x, Within c.toNat 80 x → ¬stack e x ∧ ¬Writable a x ∧ ¬image e x

abbrev Valid (g : Bool) (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args) :=
  Admissible (argsList a) (depth g) (Readable a) (Writable a) e m

abbrev call (g : Bool) (b c : BitVec 64) : Instr :=
  .bl ((callImm (b + addr (4*site g)) c).signExtend 64 <<< 2)

abbrev push (g : Bool) : Instr :=
  .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (-addr (depth g)))
abbrev pop (g : Bool) : Instr :=
  .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp (addr (depth g)))
abbrev ptr (r : Nat) (o : BitVec 12) : Instr := .addSubImm .W64 .ADD (argReg r) .sp o false
abbrev read (r : Nat) (b : Reg) (o : BitVec 64) : Instr := .ldr .W64 .X64 false (argReg r) (.Offset b o)
abbrev write (r : Nat) (b : Reg) (o : BitVec 64) : Instr := .str .X64 (argReg r) (.Offset b o)
abbrev pending : Instr := .moveWide .W64 .MOVZ (.gpr 7#5) 2 0
abbrev branch : Instr := .cbz .W64 true (.gpr 0#5) 12
abbrev last : Instr := .ret (.gpr 30#5)

theorem fetch {g : Bool} {e : Contract.Env} {a : Args} {c : BitVec 64} (h : Layout g e a c)
    {s : State} (loaded : e.prog.CodeLoaded s.mem) (i : Nat) (hi : i < count g)
    (pc : s.pc = e.base + addr (4*i)) (j : Instr)
    (dec : decode ((linked g e.base c)[i]'(by rw [length]; exact hi)) = some j) :
    e.prog.fetchMem s.mem s.pc = some j := by
  rw [h.code] at loaded ⊢
  rw [pc,← dec]
  exact fetch_word_at _ _ _ loaded ⟨i,by rw [length]; exact hi⟩

theorem decf0 (b c : BitVec 64) :
    decode ((linked false b c)[0]'(by rw [length]; decide)) = some (push false) := by
  exact (show decode (lantern_get_ancestor.words0)[0] = some (push false) from by decide)

theorem decf1 (b c : BitVec 64) :
    decode ((linked false b c)[1]'(by rw [length]; decide)) = some (ptr 29 0) := by
  exact (show decode (lantern_get_ancestor.words0)[1] = some (ptr 29 0) from by decide)

theorem decf2 (b c : BitVec 64) :
    decode ((linked false b c)[2]'(by rw [length]; decide)) = some (write 3 .sp 56) := by
  exact (show decode (lantern_get_ancestor.words0)[2] = some (write 3 .sp 56) from by decide)

theorem decf3 (b c : BitVec 64) :
    decode ((linked false b c)[3]'(by rw [length]; decide)) = some (read 1 (argReg 1) 0) := by
  exact (show decode (lantern_get_ancestor.words0)[3] = some (read 1 (argReg 1) 0) from by decide)

theorem decf4 (b c : BitVec 64) :
    decode ((linked false b c)[4]'(by rw [length]; decide)) = some (read 2 (argReg 2) 0) := by
  exact (show decode (lantern_get_ancestor.words0)[4] = some (read 2 (argReg 2) 0) from by decide)

theorem decf5 (b c : BitVec 64) :
    decode ((linked false b c)[5]'(by rw [length]; decide)) = some (write 1 .sp 16) := by
  exact (show decode (lantern_get_ancestor.words0)[5] = some (write 1 .sp 16) from by decide)

theorem decf6 (b c : BitVec 64) :
    decode ((linked false b c)[6]'(by rw [length]; decide)) = some (pending) := by
  exact (show decode (lantern_get_ancestor.words0)[6] = some (pending) from by decide)

theorem decf7 (b c : BitVec 64) :
    decode ((linked false b c)[7]'(by rw [length]; decide)) = some (write 7 .sp 24) := by
  exact (show decode (lantern_get_ancestor.words0)[7] = some (write 7 .sp 24) from by decide)

theorem decf8 (b c : BitVec 64) :
    decode ((linked false b c)[8]'(by rw [length]; decide)) = some (write 2 .sp 32) := by
  exact (show decode (lantern_get_ancestor.words0)[8] = some (write 2 .sp 32) from by decide)

theorem decf9 (b c : BitVec 64) :
    decode ((linked false b c)[9]'(by rw [length]; decide)) = some (ptr 1 16) := by
  exact (show decode (lantern_get_ancestor.words0)[9] = some (ptr 1 16) from by decide)

theorem decf10 (b c : BitVec 64) :
    decode ((linked false b c)[10]'(by rw [length]; decide)) = some (ptr 2 32) := by
  exact (show decode (lantern_get_ancestor.words0)[10] = some (ptr 2 32) from by decide)

theorem decf11 (b c : BitVec 64) :
    decode ((linked false b c)[11]'(by rw [length]; decide)) = some (ptr 3 40) := by
  exact (show decode (lantern_get_ancestor.words0)[11] = some (ptr 3 40) from by decide)

theorem decf12 (b c : BitVec 64) :
    decode ((linked false b c)[12]'(by rw [length]; decide)) = some (call false b c) := by
  exact decode_blWord (callImm (b + addr (4*site false)) c)

theorem decf13 (b c : BitVec 64) :
    decode ((linked false b c)[13]'(by rw [length]; decide)) = some (branch) := by
  exact (show decode (lantern_get_ancestor.words0)[13] = some (branch) from by decide)

theorem decf14 (b c : BitVec 64) :
    decode ((linked false b c)[14]'(by rw [length]; decide)) = some (read 1 .sp 40) := by
  exact (show decode (lantern_get_ancestor.words0)[14] = some (read 1 .sp 40) from by decide)

theorem decf15 (b c : BitVec 64) :
    decode ((linked false b c)[15]'(by rw [length]; decide)) = some (read 7 .sp 48) := by
  exact (show decode (lantern_get_ancestor.words0)[15] = some (read 7 .sp 48) from by decide)

theorem decf16 (b c : BitVec 64) :
    decode ((linked false b c)[16]'(by rw [length]; decide)) = some (branch) := by
  exact (show decode (lantern_get_ancestor.words0)[16] = some (branch) from by decide)

theorem decf17 (b c : BitVec 64) :
    decode ((linked false b c)[17]'(by rw [length]; decide)) = some (read 3 .sp 56) := by
  exact (show decode (lantern_get_ancestor.words0)[17] = some (read 3 .sp 56) from by decide)

theorem decf18 (b c : BitVec 64) :
    decode ((linked false b c)[18]'(by rw [length]; decide)) = some (write 1 (argReg 3) 0) := by
  exact (show decode (lantern_get_ancestor.words0)[18] = some (write 1 (argReg 3) 0) from by decide)

theorem decf19 (b c : BitVec 64) :
    decode ((linked false b c)[19]'(by rw [length]; decide)) = some (pop false) := by
  exact (show decode (lantern_get_ancestor.words0)[19] = some (pop false) from by decide)

theorem decf20 (b c : BitVec 64) :
    decode ((linked false b c)[20]'(by rw [length]; decide)) = some (last) := by
  exact (show decode (lantern_get_ancestor.words0)[20] = some (last) from by decide)

theorem dect0 (b c : BitVec 64) :
    decode ((linked true b c)[0]'(by rw [length]; decide)) = some (push true) := by
  exact (show decode (lantern_get_ancestor.words1)[0] = some (push true) from by decide)

theorem dect1 (b c : BitVec 64) :
    decode ((linked true b c)[1]'(by rw [length]; decide)) = some (ptr 29 0) := by
  exact (show decode (lantern_get_ancestor.words1)[1] = some (ptr 29 0) from by decide)

theorem dect2 (b c : BitVec 64) :
    decode ((linked true b c)[2]'(by rw [length]; decide)) = some (call true b c) := by
  exact decode_blWord (callImm (b + addr (4*site true)) c)

theorem dect3 (b c : BitVec 64) :
    decode ((linked true b c)[3]'(by rw [length]; decide)) = some (pop true) := by
  exact (show decode (lantern_get_ancestor.words1)[3] = some (pop true) from by decide)

theorem dect4 (b c : BitVec 64) :
    decode ((linked true b c)[4]'(by rw [length]; decide)) = some (last) := by
  exact (show decode (lantern_get_ancestor.words1)[4] = some (last) from by decide)

end Lantern.Proofs.ARM64.GetAncestor
