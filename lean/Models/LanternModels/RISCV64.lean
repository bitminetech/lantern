import LeanRV64D.DecodeExt
import LeanRV64D.Fetch
import LanternModels.SailElab
import LanternModels.Image

/-!
RISC-V (`RV64GC`, LP64D) scalar execution model built on the pinned Sail model
(`LeanRV64D`). Specializes `LeanRV64D.Functions.execute` at elaboration time to
all scalar integer and compressed RV64GC instructions so unrelated floating-point
platform axioms stay out of the core scalar closure.
-/
noncomputable section

namespace Lantern.Models.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Lantern.Models.SailElab

abbrev Addr := BitVec 64
abbrev Reg := BitVec 5
abbrev SailMachine := SequentialState RegisterType trivialChoiceSource

local macro "sailCase% " "[" l:Lean.Parser.Tactic.simpLemma "]" i:term : term =>
  `(some (dsimp% only [LeanRV64D.Functions.execute, $l] (LeanRV64D.Functions.execute $i)))

def execute_RTYPE (rs2 rs1 rd : regidx) (op : rop) : SailM ExecutionResult :=
  dsimp% only [LeanRV64D.Functions.execute, LeanRV64D.Functions.execute_Make_instruction_R]
    (LeanRV64D.Functions.execute (.Make_instruction_R (.RTYPE (rs2, rs1, rd, op))))

def execute_RTYPEW (rs2 rs1 rd : regidx) (op : ropw) : SailM ExecutionResult :=
  dsimp% only [LeanRV64D.Functions.execute, LeanRV64D.Functions.execute_Make_instruction_R]
    (LeanRV64D.Functions.execute (.Make_instruction_R (.RTYPEW (rs2, rs1, rd, op))))

def execute_ITYPE (imm : BitVec 12) (rs1 rd : regidx) (op : iop) : SailM ExecutionResult :=
  dsimp% only [LeanRV64D.Functions.execute, LeanRV64D.Functions.execute_Make_instruction_I]
    (LeanRV64D.Functions.execute (.Make_instruction_I (.ITYPE (imm, rs1, rd, op))))

def execute_SHIFTIOP (shamt : BitVec 6) (rs1 rd : regidx) (op : sop) : SailM ExecutionResult :=
  dsimp% only [LeanRV64D.Functions.execute, LeanRV64D.Functions.execute_Make_instruction_S]
    (LeanRV64D.Functions.execute (.Make_instruction_S (.SHIFTIOP (shamt, rs1, rd, op))))

def execute_SHIFTIWOP (shamt : BitVec 5) (rs1 rd : regidx) (op : sopw) : SailM ExecutionResult :=
  dsimp% only [LeanRV64D.Functions.execute, LeanRV64D.Functions.execute_Make_instruction_S]
    (LeanRV64D.Functions.execute (.Make_instruction_S (.SHIFTIWOP (shamt, rs1, rd, op))))

def execute_UTYPE (imm : BitVec 20) (rd : regidx) (op : uop) : SailM ExecutionResult :=
  dsimp% only [LeanRV64D.Functions.execute, LeanRV64D.Functions.execute_Make_instruction_U]
    (LeanRV64D.Functions.execute (.Make_instruction_U (.UTYPE (imm, rd, op))))

def execute_ADDIW (imm : BitVec 12) (rs1 rd : regidx) : SailM ExecutionResult :=
  dsimp% only [LeanRV64D.Functions.execute, LeanRV64D.Functions.execute_Make_instruction_A]
    (LeanRV64D.Functions.execute (.Make_instruction_A (.ADDIW (imm, rs1, rd))))

def execute_MUL (rs2 rs1 rd : regidx) (mul_op : mul_op) : SailM ExecutionResult :=
  dsimp% only [LeanRV64D.Functions.execute, LeanRV64D.Functions.execute_Make_instruction_M]
    (LeanRV64D.Functions.execute (.Make_instruction_M (.MUL (rs2, rs1, rd, mul_op))))

def execute_DIV (rs2 rs1 rd : regidx) (unsigned : Bool) : SailM ExecutionResult :=
  dsimp% only [LeanRV64D.Functions.execute, LeanRV64D.Functions.execute_Make_instruction_D]
    (LeanRV64D.Functions.execute (.Make_instruction_D (.DIV (rs2, rs1, rd, unsigned))))

def execute_REM (rs2 rs1 rd : regidx) (unsigned : Bool) : SailM ExecutionResult :=
  dsimp% only [LeanRV64D.Functions.execute, LeanRV64D.Functions.execute_Make_instruction_R]
    (LeanRV64D.Functions.execute (.Make_instruction_R (.REM (rs2, rs1, rd, unsigned))))

def execute_JAL (imm : BitVec 21) (rd : regidx) : SailM ExecutionResult :=
  dsimp% only [LeanRV64D.Functions.execute, LeanRV64D.Functions.execute_Make_instruction_J]
    (LeanRV64D.Functions.execute (.Make_instruction_J (.JAL (imm, rd))))

def execute_JALR (imm : BitVec 12) (rs1 rd : regidx) : SailM ExecutionResult :=
  dsimp% only [LeanRV64D.Functions.execute, LeanRV64D.Functions.execute_Make_instruction_J]
    (LeanRV64D.Functions.execute (.Make_instruction_J (.JALR (imm, rs1, rd))))

def execute_BTYPE (imm : BitVec 13) (rs2 rs1 : regidx) (op : bop) : SailM ExecutionResult :=
  dsimp% only [LeanRV64D.Functions.execute, LeanRV64D.Functions.execute_Make_instruction_B]
    (LeanRV64D.Functions.execute (.Make_instruction_B (.BTYPE (imm, rs2, rs1, op))))

def execute_LOAD (imm : BitVec 12) (rs1 rd : regidx) (is_unsigned : Bool) (width : Int) : SailM ExecutionResult :=
  dsimp% only [LeanRV64D.Functions.execute, LeanRV64D.Functions.execute_Make_instruction_L]
    (LeanRV64D.Functions.execute (.Make_instruction_L (.LOAD (imm, rs1, rd, is_unsigned, width))))

def execute_STORE (imm : BitVec 12) (rs2 rs1 : regidx) (width : Int) : SailM ExecutionResult :=
  dsimp% only [LeanRV64D.Functions.execute, LeanRV64D.Functions.execute_Make_instruction_S]
    (LeanRV64D.Functions.execute (.Make_instruction_S (.STORE (imm, rs2, rs1, width))))

/-- Scalar RV64IMC dispatcher specialized from upstream `LeanRV64D.Functions.execute`. -/
def executeScalar : instruction → Option (SailM ExecutionResult)
  | .Make_instruction_U (.UTYPE (imm, rd, op)) => some (execute_UTYPE imm rd op)
  | .Make_instruction_J (.JAL (imm, rd)) => some (execute_JAL imm rd)
  | .Make_instruction_J (.JALR (imm, rs1, rd)) => some (execute_JALR imm rs1 rd)
  | .Make_instruction_B (.BTYPE (imm, rs2, rs1, op)) => some (execute_BTYPE imm rs2 rs1 op)
  | .Make_instruction_I (.ITYPE (imm, rs1, rd, op)) => some (execute_ITYPE imm rs1 rd op)
  | .Make_instruction_S (.SHIFTIOP (shamt, rs1, rd, op)) => some (execute_SHIFTIOP shamt rs1 rd op)
  | .Make_instruction_R (.RTYPE (rs2, rs1, rd, op)) => some (execute_RTYPE rs2 rs1 rd op)
  | .Make_instruction_L (.LOAD (imm, rs1, rd, is_unsigned, width)) => some (execute_LOAD imm rs1 rd is_unsigned width)
  | .Make_instruction_S (.STORE (imm, rs2, rs1, width)) => some (execute_STORE imm rs2 rs1 width)
  | .Make_instruction_A (.ADDIW (imm, rs1, rd)) => some (execute_ADDIW imm rs1 rd)
  | .Make_instruction_R (.RTYPEW (rs2, rs1, rd, op)) => some (execute_RTYPEW rs2 rs1 rd op)
  | .Make_instruction_S (.SHIFTIWOP (shamt, rs1, rd, op)) => some (execute_SHIFTIWOP shamt rs1 rd op)
  | .Make_instruction_M (.MUL (rs2, rs1, rd, mul_op)) => some (execute_MUL rs2 rs1 rd mul_op)
  | .Make_instruction_D (.DIV (rs2, rs1, rd, unsigned)) => some (execute_DIV rs2 rs1 rd unsigned)
  | .Make_instruction_R (.REM (rs2, rs1, rd, unsigned)) => some (execute_REM rs2 rs1 rd unsigned)
  | .Make_instruction_C (.C_NOP operands) => sailCase% [LeanRV64D.Functions.execute_Make_instruction_C] (.Make_instruction_C (.C_NOP operands))
  | .Make_instruction_C (.C_ADDI4SPN operands) => sailCase% [LeanRV64D.Functions.execute_Make_instruction_C] (.Make_instruction_C (.C_ADDI4SPN operands))
  | .Make_instruction_C (.C_LW operands) => sailCase% [LeanRV64D.Functions.execute_Make_instruction_C] (.Make_instruction_C (.C_LW operands))
  | .Make_instruction_C (.C_LD operands) => sailCase% [LeanRV64D.Functions.execute_Make_instruction_C] (.Make_instruction_C (.C_LD operands))
  | .Make_instruction_C (.C_SW operands) => sailCase% [LeanRV64D.Functions.execute_Make_instruction_C] (.Make_instruction_C (.C_SW operands))
  | .Make_instruction_C (.C_SD operands) => sailCase% [LeanRV64D.Functions.execute_Make_instruction_C] (.Make_instruction_C (.C_SD operands))
  | .Make_instruction_C (.C_ADDI operands) => sailCase% [LeanRV64D.Functions.execute_Make_instruction_C] (.Make_instruction_C (.C_ADDI operands))
  | .Make_instruction_C (.C_ADDIW operands) => sailCase% [LeanRV64D.Functions.execute_Make_instruction_C] (.Make_instruction_C (.C_ADDIW operands))
  | .Make_instruction_C (.C_LI operands) => sailCase% [LeanRV64D.Functions.execute_Make_instruction_C] (.Make_instruction_C (.C_LI operands))
  | .Make_instruction_C (.C_ADDI16SP operands) => sailCase% [LeanRV64D.Functions.execute_Make_instruction_C] (.Make_instruction_C (.C_ADDI16SP operands))
  | .Make_instruction_C (.C_LUI operands) => sailCase% [LeanRV64D.Functions.execute_Make_instruction_C] (.Make_instruction_C (.C_LUI operands))
  | .Make_instruction_C (.C_SRLI operands) => sailCase% [LeanRV64D.Functions.execute_Make_instruction_C] (.Make_instruction_C (.C_SRLI operands))
  | .Make_instruction_C (.C_SRAI operands) => sailCase% [LeanRV64D.Functions.execute_Make_instruction_C] (.Make_instruction_C (.C_SRAI operands))
  | .Make_instruction_C (.C_ANDI operands) => sailCase% [LeanRV64D.Functions.execute_Make_instruction_C] (.Make_instruction_C (.C_ANDI operands))
  | .Make_instruction_C (.C_SUB operands) => sailCase% [LeanRV64D.Functions.execute_Make_instruction_C] (.Make_instruction_C (.C_SUB operands))
  | .Make_instruction_C (.C_XOR operands) => sailCase% [LeanRV64D.Functions.execute_Make_instruction_C] (.Make_instruction_C (.C_XOR operands))
  | .Make_instruction_C (.C_OR operands) => sailCase% [LeanRV64D.Functions.execute_Make_instruction_C] (.Make_instruction_C (.C_OR operands))
  | .Make_instruction_C (.C_AND operands) => sailCase% [LeanRV64D.Functions.execute_Make_instruction_C] (.Make_instruction_C (.C_AND operands))
  | .Make_instruction_C (.C_SUBW operands) => sailCase% [LeanRV64D.Functions.execute_Make_instruction_C] (.Make_instruction_C (.C_SUBW operands))
  | .Make_instruction_C (.C_ADDW operands) => sailCase% [LeanRV64D.Functions.execute_Make_instruction_C] (.Make_instruction_C (.C_ADDW operands))
  | .Make_instruction_C (.C_J operands) => sailCase% [LeanRV64D.Functions.execute_Make_instruction_C] (.Make_instruction_C (.C_J operands))
  | .Make_instruction_C (.C_BEQZ operands) => sailCase% [LeanRV64D.Functions.execute_Make_instruction_C] (.Make_instruction_C (.C_BEQZ operands))
  | .Make_instruction_C (.C_BNEZ operands) => sailCase% [LeanRV64D.Functions.execute_Make_instruction_C] (.Make_instruction_C (.C_BNEZ operands))
  | .Make_instruction_C (.C_SLLI operands) => sailCase% [LeanRV64D.Functions.execute_Make_instruction_C] (.Make_instruction_C (.C_SLLI operands))
  | .Make_instruction_C (.C_LWSP operands) => sailCase% [LeanRV64D.Functions.execute_Make_instruction_C] (.Make_instruction_C (.C_LWSP operands))
  | .Make_instruction_C (.C_LDSP operands) => sailCase% [LeanRV64D.Functions.execute_Make_instruction_C] (.Make_instruction_C (.C_LDSP operands))
  | .Make_instruction_C (.C_SWSP operands) => sailCase% [LeanRV64D.Functions.execute_Make_instruction_C] (.Make_instruction_C (.C_SWSP operands))
  | .Make_instruction_C (.C_SDSP operands) => sailCase% [LeanRV64D.Functions.execute_Make_instruction_C] (.Make_instruction_C (.C_SDSP operands))
  | .Make_instruction_C (.C_JR operands) => sailCase% [LeanRV64D.Functions.execute_Make_instruction_C] (.Make_instruction_C (.C_JR operands))
  | .Make_instruction_C (.C_JALR operands) => sailCase% [LeanRV64D.Functions.execute_Make_instruction_C] (.Make_instruction_C (.C_JALR operands))
  | .Make_instruction_C (.C_MV operands) => sailCase% [LeanRV64D.Functions.execute_Make_instruction_C] (.Make_instruction_C (.C_MV operands))
  | .Make_instruction_C (.C_ADD operands) => sailCase% [LeanRV64D.Functions.execute_Make_instruction_C] (.Make_instruction_C (.C_ADD operands))
  | _ => none

/- Check that every case handled by `executeScalar` matches upstream `LeanRV64D.Functions.execute`. -/
set_option maxRecDepth 65536 in
example {i : instruction} {action : SailM ExecutionResult}
    (accepted : executeScalar i = some action) : execute i = action := by
  unfold executeScalar at accepted
  split at accepted <;> first | exact Option.some.inj accepted | cases accepted

def executeSupported (i : instruction) : SailM ExecutionResult :=
  (executeScalar i).getD (pure (.Illegal_Instruction ()))

def retireScalar (bytes : Nat) (i : instruction) : SailM Bool := do
  set_next_pc ((← get_arch_pc ()) + BitVec.ofNat 64 bytes)
  let result ← executeSupported i
  let result ← match result with
    | .ExecuteAs expanded => executeSupported expanded
    | other => pure other
  match result with
  | .Retire_Success () =>
    tick_pc ()
    pure true
  | _ => pure false

def stepScalar : SailM (Option instruction) := do
  match ← fetch () with
  | .F_RVC bits =>
    if !(← currentlyEnabled .Ext_Zca) then return none
    let i ← ext_decode_compressed bits
    return if ← retireScalar 2 i then some i else none
  | .F_Base bits =>
    let i ← ext_decode bits
    return if ← retireScalar 4 i then some i else none
  | _ => return none

/-- LP64D callee-saved register indices (`ra`, `sp`, `gp`, `tp`, `s0`..`s11`). -/
def lp64dPreservedRegs : List Nat :=
  [2, 3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]

/-- LP64D integer argument register indices (`a0`..`a7`, registers 10..17). -/
def lp64dArgRegs : List Nat := [10, 11, 12, 13, 14, 15, 16, 17]

/-- A single architectural data memory access performed by an RV64 instruction. -/
structure DataAccess where
  write : Bool
  address : Addr
  bytes : Nat
  deriving DecidableEq

def DataAccess.addresses (a : DataAccess) : List Addr :=
  (List.range a.bytes).map fun i => a.address + BitVec.ofNat 64 i

end Lantern.Models.RISCV64
end
