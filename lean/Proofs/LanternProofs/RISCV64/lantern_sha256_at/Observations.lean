import LanternProofs.RISCV64.lantern_sha256_at.Steps

/-! One public event per retired scalar SHA instruction, preserving data access order. -/
noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_sha256_at

open Lantern.Models.RISCV64
open Lantern.Proofs.RISCV64.Contract

private def accumulateObservation (sp : Addr) (o : Crypto.RISCV64.Access)
    (v : List DataAccess × List Event) : List DataAccess × List Event :=
  match o with
  | .fetch ip _ => ([], ⟨ip, sp, v.1, none⟩ :: v.2)
  | .read p w => (⟨false, p, w.bytes⟩ :: v.1, v.2)
  | .write p w => (⟨true, p, w.bytes⟩ :: v.1, v.2)

def groupObservations (sp : Addr) (raw : List Crypto.RISCV64.Access) : List Event :=
  (raw.foldr (accumulateObservation sp) ([], [])).2

def toDataAccess : Crypto.RISCV64.Access → Option DataAccess
  | .fetch _ _ => none
  | .read p w => some ⟨false, p, w.bytes⟩
  | .write p w => some ⟨true, p, w.bytes⟩

def fetchPC : Crypto.RISCV64.Access → Option Addr
  | .fetch pc _ => some pc
  | _ => none

private theorem folded_data (sp : Addr) (raw : List Crypto.RISCV64.Access) :
    let v := raw.foldr (accumulateObservation sp) ([], [])
    v.1 ++ v.2.flatMap Event.accesses = raw.filterMap toDataAccess := by
  induction raw with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp only [List.foldr_cons, accumulateObservation, List.filterMap_cons,
      toDataAccess, List.flatMap_cons, List.nil_append, List.cons_append, ih]

theorem groupObservations_data (sp : Addr) (i : Crypto.RISCV64.Instruction)
    (is : List Crypto.RISCV64.Instruction) (s : Crypto.RISCV64.CPU) :
    (groupObservations sp (Crypto.RISCV64.accessTrace (i :: is) s)).flatMap Event.accesses =
      (Crypto.RISCV64.accessTrace (i :: is) s).filterMap toDataAccess := by
  have eq := folded_data sp (Crypto.RISCV64.accessTrace (i :: is) s)
  simp only [Crypto.RISCV64.accessTrace, Crypto.RISCV64.Instruction.observations, List.cons_append,
    List.foldr_cons, accumulateObservation, List.nil_append] at eq
  simpa only [groupObservations, Crypto.RISCV64.accessTrace, Crypto.RISCV64.Instruction.observations,
    List.cons_append, List.foldr_cons, accumulateObservation] using eq

theorem groupObservations_pcs (sp : Addr) (raw : List Crypto.RISCV64.Access) :
    (groupObservations sp raw).map Event.pc = raw.filterMap fetchPC := by
  induction raw with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp only [groupObservations, List.foldr_cons, accumulateObservation,
      List.filterMap_cons, fetchPC, List.map_cons] at ih ⊢ <;> rw [ih]

theorem groupObservations_meta (sp : Addr) (raw : List Crypto.RISCV64.Access)
    (ev : Event) (he : ev ∈ groupObservations sp raw) :
    ev.sp = sp ∧ ev.target = none := by
  induction raw with
  | nil => contradiction
  | cons x xs ih =>
    cases x <;> simp only [groupObservations, List.foldr_cons, accumulateObservation] at he
    · rcases List.mem_cons.mp he with h | h
      · subst ev; exact ⟨rfl,rfl⟩
      · exact ih h
    · exact ih he
    · exact ih he

theorem groupObservations_data_mem (sp : Addr)
    (code : List Crypto.RISCV64.Instruction) (s : Crypto.RISCV64.CPU) (a : DataAccess)
    (ha : a ∈ (groupObservations sp (Crypto.RISCV64.accessTrace code s)).flatMap Event.accesses) :
    ∃ o ∈ Crypto.RISCV64.accessTrace code s, toDataAccess o = some a := by
  cases code with
  | nil => contradiction
  | cons i is =>
    rw [groupObservations_data] at ha
    exact List.mem_filterMap.mp ha

private theorem fetchPCs_length (code : List Crypto.RISCV64.Instruction) (s : Crypto.RISCV64.CPU) :
    ((Crypto.RISCV64.accessTrace code s).filterMap fetchPC).length = code.length := by
  induction code generalizing s with
  | nil => rfl
  | cons i is ih =>
    rw [Crypto.RISCV64.accessTrace, Crypto.RISCV64.Instruction.observations, List.cons_append,
      List.filterMap_cons]
    simp only [fetchPC, List.length_cons, Nat.succ.injEq]
    cases i.op <;> simp only [Crypto.RISCV64.Op.accesses, List.nil_append, List.cons_append, List.filterMap_cons, fetchPC, ih]

theorem groupObservations_length (sp : Addr) (code : List Crypto.RISCV64.Instruction)
    (s : Crypto.RISCV64.CPU) :
    (groupObservations sp (Crypto.RISCV64.accessTrace code s)).length = code.length := by
  rw [← List.length_map (f := Event.pc), groupObservations_pcs, fetchPCs_length]

end Lantern.Proofs.RISCV64.lantern_sha256_at
