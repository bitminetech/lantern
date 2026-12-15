import LanternProofs.E1QtyStores
import LanternProofs.X86_64.lantern_e1_qty.Steps

namespace Lantern.Proofs.X86_64.lantern_e1_qty

open X86 Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.E1Qty Lantern.Models
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.E1Qty
variable {e : Env} {m : Memory} {a : Args} {s : Cpu}

open EthLib.Base.ByteOrder

def initialRows : List Nat := [0,3,9,12]

theorem setup (he : Entry m a) (ha : admitted e m a) :
    ∃ t, At e t 16 ∧ get t .rax = addr (value m a) ∧
      get t .r8 = addr (cursor 0) ∧ get t .rcx = addr (port a 0) ∧
      Framed m a t.mem.read ∧
      Fragment e e.cpu t initialRows [readAt a 0] := by
  have p0 : At e e.cpu 0 := ⟨⟨ha.2.loaded,ha.2.live,rfl,fun _ _ => rfl,rfl⟩,
    by simpa only [ha.1.offset] using ha.2.pc⟩
  let s3 := next (put e.cpu .rax (addr (value m a))) 3
  obtain ⟨p3,w0⟩ := loadField he ha p0 rfl 0 .rax 3 rfl (by decide) (by decide)
    (by simp [kept,sysvCalleeSaved])
  have p3 : At e s3 3 := p3
  let s9 := next (put s3 .r8 (addr (cursor 0))) 6
  have p9 : At e s9 9 := (p3.write (d := .r8) (by simp [kept,sysvCalleeSaved]) _).next 6
  have w3 := single (acs := []) (i := initial) ha p3 rfl (by change 3+6 ≤ 77;decide)
    (show step (initial) s3 = s9 from by rw [initial,step_mov_reg_imm .d .r8 _ p3.frame.live];rfl) rfl ⟨rfl,rfl⟩
  let s12 := next (put s9 .rcx (get s9 .rsi)) 3
  have p12 : At e s12 12 := (p9.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w9 := single (acs := []) (i := copyReg .rcx .rsi) ha p9 rfl (by decide)
    (show step (copyReg .rcx .rsi) s9 = s12 from movStep _ _ _ p9.frame.live) rfl ⟨rfl,rfl⟩
  let s16 := addResult s12 .rcx 31 4
  have p16 : At e s16 16 := p12.add (d := .rcx) (by simp [kept,sysvCalleeSaved]) 31 4
  have w12 := single (acs := []) (i := binImm .add .rcx 31) ha p12 rfl (by decide)
    (show step (binImm .add .rcx 31) s12 = s16 from addImmStep _ _ _ p12.frame.live) rfl ⟨rfl,rfl⟩
  have port16 : get s16 .rcx = addr (port a 0) := by
    change get e.cpu .rsi + 31 = _
    rw [show get e.cpu .rsi = addr a.out from ha.2.argValues 1 (by simp [argsList,RlpHeader.argsList])]
    exact (BitVec.ofNat_add ..).symm
  have all := ((w0.append w3).append w9).append w12
  exact ⟨s16,p16,rfl,rfl,port16,fun q _ => ha.2.memory q,all⟩

end Lantern.Proofs.X86_64.lantern_e1_qty
