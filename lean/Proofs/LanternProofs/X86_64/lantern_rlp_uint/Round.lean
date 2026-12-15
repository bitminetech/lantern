import LanternProofs.RlpUintStores
import LanternProofs.X86_64.lantern_rlp_uint.Steps

namespace Lantern.Proofs.X86_64.lantern_rlp_uint

open X86 Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.RlpUint Lantern.Models
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.RlpUint
variable {e : Env} {m : Memory} {a : Args} {s : Cpu}

open EthLib.Base.ByteOrder

def roundRows : List Nat := [40,42,46,50,54,58]

theorem oneRound (he : Entry m a) (ha : admitted e m a)
    (pos : At e s 40) {j v b0 : Nat} (hj : j < 8) (hv : v < 2^64)
    (val : get s .rax = addr v) (tag0 : get s .rdx = addr b0)
    (count : get s .r8 = addr (cursor j)) (ptr : get s .rcx = addr (port a j))
    (fr : Framed m a s.mem.read) :
    ∃ t, At e t (if v/256 = 0 then 60 else 40) ∧
      get t .rax = addr (v/256) ∧ get t .rdx = addr (b0+1) ∧
      get t .r8 = addr (cursor (j+1)) ∧ get t .rcx = addr (port a (j+1)) ∧
      ByteStore s.mem.read t.mem.read (port a j) (UInt8.ofNat v) ∧
      Fragment e s t roundRows [byteAccess (port a j)] := by
  have hz : addr (v/256) = 0 ↔ v/256 = 0 := by
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rfl
  have plus : addr b0 + 1 = addr (b0+1) := (BitVec.ofNat_add ..).symm
  obtain ⟨s42,p42,regs,st,w40⟩ := saveByte he ha pos .rax rfl (by decide) (by omega) ptr val fr
  let s46 := subResult s42 .rcx 1 4
  have p46 : At e s46 46 := p42.sub (d := .rcx) (by simp [kept,sysvCalleeSaved]) 1 4
  have w42 := single (acs := []) (i := binImm .sub .rcx 1) ha p42 rfl (by decide)
    (show step (binImm .sub .rcx 1) s42 = s46 from subImmStep _ _ _ p42.frame.live) rfl ⟨rfl,rfl⟩
  have port46 : get s46 .rcx = addr (port a (j+1)) := by
    rw [show get s46 .rcx = get s42 .rcx - 1 from rfl,regs,ptr,portNext a hj]
  obtain ⟨s50,p50,keep,cu,w46⟩ : ∃ t, At e t 50 ∧
      (get t .rax = get s46 .rax ∧ get t .rdx = get s46 .rdx ∧ get t .rcx = get s46 .rcx ∧
        t.mem = s46.mem) ∧ get t .r8 = addr (cursor (j+1)) ∧
      Fragment e s46 t [46] [] := by
    have cu : get s46 .r8 = addr (cursor j) := by
      rw [show get s46 .r8 = get s42 .r8 from rfl,regs,count]
    have nextCur := cursorNext j
    · let s50 := addResult s46 .r8 1 4
      have p50 : At e s50 50 := p46.add (d := .r8) (by simp [kept,sysvCalleeSaved]) 1 4
      exact ⟨s50,p50,⟨rfl,rfl,rfl,rfl⟩,by
        change get s46 .r8 + 1 = _
        rw [cu];exact nextCur,
        single (i := binImm .add .r8 1) ha p46 rfl (by decide)
          (addImmStep _ _ _ p46.frame.live) rfl ⟨rfl,rfl⟩⟩
  let s54 := addResult s50 .rdx 1 4
  have p54 : At e s54 54 := p50.add (d := .rdx) (by simp [kept,sysvCalleeSaved]) 1 4
  have w50 := single (acs := []) (i := binImm .add .rdx 1) ha p50 rfl (by decide)
    (show step (binImm .add .rdx 1) s50 = s54 from addImmStep _ _ _ p50.frame.live) rfl ⟨rfl,rfl⟩
  let s58 := shifted s54
  have p58 : At e s58 58 := p54.scale
  have w54 := single (acs := []) (i := shrink) ha p54 rfl (by decide)
    (show step (shrink) s54 = s58 from scaleStep _ p54.frame.live) rfl ⟨rfl,rfl⟩
  have lo : get s54 .rax >>> (8:Nat) = addr (v/256) := by
    rw [show get s54 .rax = get s50 .rax from rfl,keep.1,
      show get s46 .rax = get s42 .rax from rfl,regs,val,shiftOctet hv]
  have hi : get s58 .rdx = addr (b0+1) := by
    rw [show get s58 .rdx = get s50 .rdx + 1 from rfl,keep.2.1,
      show get s46 .rdx = get s42 .rdx from rfl,regs,tag0,plus]
  have st' : ByteStore s.mem.read s58.mem.read (port a j) (UInt8.ofNat v) := by
    change ByteStore _ s50.mem.read _ _
    rw [keep.2.2.2];exact st
  have test : Cc.ne.eval s58.flags = true ↔ v/256 ≠ 0 := by
    rw [show Cc.ne.eval s58.flags = _ from nonzero s54,lo]
    by_cases h : v/256 = 0
    · rw [hz.mpr h];simp [h]
    · have ne : addr (v/256) ≠ 0#64 := fun heq => h (hz.mp heq)
      simp [ne,h]
  have jump := branchTo (c := .ne) (target := 40) ha p58 (-20) (by decide) (by decide)
  let t := {s58 with rip := e.base + addr (if v/256 = 0 then 60 else 40)}
  have sem : step (branch .ne (-20)) s58 = t := by
    rw [jump]
    have pc : s58.rip + 2#64 = e.base + addr 60 := nextRip p58.pc 2
    by_cases h : v/256 = 0 <;> simp [test,pc,h,t]
  have w58 := single (acs := []) (i := branch .ne (-20)) ha p58 rfl (by decide) sem rfl ⟨rfl,rfl⟩
  exact ⟨t,p58.jump _,lo,hi,cu,keep.2.2.1.trans port46,st',
    (((((w40).append w42).append w46).append w50).append w54).append w58⟩

end Lantern.Proofs.X86_64.lantern_rlp_uint
