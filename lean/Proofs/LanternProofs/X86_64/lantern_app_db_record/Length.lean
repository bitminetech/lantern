import LanternProofs.AppDbRecordStores
import LanternProofs.X86_64.lantern_app_db_record.Bounds

namespace Lantern.Proofs.X86_64.lantern_app_db_record

open X86 Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.AppDbRecord Lantern.Models
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 20000
set_option maxHeartbeats 420000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.AppDbRecord
variable {e : Env} {m : Memory} {a : Args} {s : Cpu}

def lengthRows : List Nat := [21, 24, 27, 30, 34, 37]

theorem inspectLength (he : Entry m a) (ha : admitted e m a) (ok : a.stop ≤ a.bytes)
    (ps : At e s 21) (same : s.mem = e.cpu.mem) (off : get s .r8 = addr a.offset)
    (bytes : get s .r9 = addr a.bytes) (stop : get s .rax = addr a.stop)
    (seg : get s .rsi = addr a.segment) :
    ∃ t, At e t (if a.room < payload m a then 70 else 39) ∧ t.mem = e.cpu.mem ∧
      get t .rcx = get s .rcx ∧ get t .r8 = addr a.offset ∧ get t .rax = addr a.base ∧
      get t .r10 = addr (payload m a) ∧
      Fragment e s t lengthRows [recordRead a 72] := by
  let s21 := s
  have p21 := ps
  let s24 := subResult s21 .r9 (get s21 .rax) 3
  have p24 : At e s24 24 := p21.sub (d := .r9) (by simp [kept,sysvCalleeSaved]) (get s21 .rax) 3
  have w21 := single (acs := []) (i := binReg .sub .r9 .rax) ha p21 rfl (by decide)
    (show step (binReg .sub .r9 .rax) s21 = s24 from subStep _ _ _ p21.frame.live) rfl ⟨rfl,rfl⟩
  let s27 := next (put s24 .rax (get s24 .rsi)) 3
  have p27 : At e s27 27 := (p24.write (d := .rax) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w24 := single (acs := []) (i := copyReg .rax .rsi) ha p24 rfl (by decide)
    (show step (copyReg .rax .rsi) s24 = s27 from movStep _ _ _ p24.frame.live) rfl ⟨rfl,rfl⟩
  let s30 := addResult s27 .rax (get s27 .r8) 3
  have p30 : At e s30 30 := p27.add (d := .rax) (by simp [kept,sysvCalleeSaved]) (get s27 .r8) 3
  have w27 := single (acs := []) (i := binReg .add .rax .r8) ha p27 rfl (by decide)
    (show step (binReg .add .rax .r8) s27 = s30 from addStep _ _ _ p27.frame.live) rfl ⟨rfl,rfl⟩
  have base : get s30 .rax = addr a.base := by
    simp (disch := decide) only [s30,s27,s24,s21,readNext,readPutSame,readPutOther,readAdd,readSub]
    rw [seg,off];exact (BitVec.ofNat_add ..).symm
  let s34 := next (put s30 .r10 (addr (u64At m (a.base+72)))) 4
  obtain ⟨p34,w30⟩ := fromRecord he ha p30 same ok base 72 .r10 rfl (by decide) (by decide) (by simp [kept,sysvCalleeSaved])
  have p34 : At e s34 34 := p34
  have left : get s34 .r9 = addr a.room := by
    simp (disch := decide) only [s34,s30,s27,s24,s21,readNext,readPutSame,readPutOther,readAdd,readSub]
    rw [bytes,stop]
    have sum : addr a.room + addr a.stop = addr a.bytes := by
      rw [← show addr (a.room+a.stop) = addr a.room + addr a.stop from BitVec.ofNat_add ..,
        show a.room+a.stop = a.bytes from Nat.sub_add_cancel ok]
    rw [← sum,BitVec.add_sub_cancel]
  have right : get s34 .r10 = addr (payload m a) := rfl
  have lim : a.room < 2^64 := by have := sizeLt he;unfold Args.room;omega
  have payloadLt : payload m a < 2^64 := DbSize.u64At_lt m (a.base+72)
  let s37 := next {s34 with flags := Flags.sub .q (get s34 .r9) (get s34 .r10) s34.flags} 3
  have p37 : At e s37 37 := p34.compare .r9 .r10
  have w34 := single (acs := []) (i := binReg .cmp .r9 .r10) ha p34 rfl (by decide)
    (show step (binReg .cmp .r9 .r10) s34 = s37 from compareStep _ _ _ p34.frame.live) rfl ⟨rfl,rfl⟩
  have castL : (addr (a.room)).toNat = a.room := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (lim)]
  have castR : (addr (payload m a)).toNat = payload m a := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (payloadLt)]
  have test : Cc.b.eval s37.flags = true ↔ a.room < payload m a := by
    change Cc.b.eval (Flags.sub .q (get s34 .r9) (get s34 .r10) s34.flags) = true ↔ _
    rw [carryFlag,left,right,castL,castR,decide_eq_true_eq]
  let t := {s37 with rip := e.base + addr (if a.room < payload m a then 70 else 39)}
  have sem : step (branch .b 31) s37 = t := by
    have inc : s37.rip + 2 = e.base + addr 39 := nextRip p37.pc 2
    rw [branchTo (target := 70) (c := .b) ha p37 31 (by decide) (by decide),inc]
    simp only [test,t]
    split <;> rfl
  have pt : At e t (if a.room < payload m a then 70 else 39) := p37.jump _
  have w37 := single (acs := []) (i := branch .b 31) ha p37 rfl (by decide) sem rfl ⟨rfl,rfl⟩
  have all := (((((w21.append w24).append w27).append w30).append w34).append w37)
  exact ⟨t,pt,same,rfl,off,base,right,all⟩

end Lantern.Proofs.X86_64.lantern_app_db_record
