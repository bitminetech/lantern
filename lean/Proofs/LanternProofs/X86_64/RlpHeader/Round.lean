import LanternProofs.RlpHeaderStores
import LanternProofs.X86_64.RlpHeader.Steps

namespace Lantern.Proofs.X86_64.RlpHeader

open X86 Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.RlpHeader Lantern.Models
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

variable {forward : Bool}


open Lantern.Proofs.RlpHeader
variable {e : Env} {m : Memory} {a : Args} {s : Cpu}

open EthLib.Base.ByteOrder

def roundRows : List Nat := [35,37,41,45,49,53]

theorem oneRound (he : Entry m a) (ha : admitted forward e m a)
    (pos : At e s 35) {j v b0 : Nat} (hj : j < 8) (hv : v < 2^64)
    (val : get s .rax = addr v) (tag0 : get s .rdx = addr b0)
    (count : get s .r8 = addr (cursor forward j)) (ptr : get s .rcx = addr (port a j))
    (fr : Framed m a s.mem.read) :
    ∃ t, At e t (if v/256 = 0 then 55 else 35) ∧
      get t .rax = addr (v/256) ∧ get t .rdx = addr (b0+1) ∧
      get t .r8 = addr (cursor forward (j+1)) ∧ get t .rcx = addr (port a (j+1)) ∧
      ByteStore s.mem.read t.mem.read (port a j) (UInt8.ofNat v) ∧
      Fragment forward e s t roundRows [byteAccess (port a j)] := by
  have hz : addr (v/256) = 0 ↔ v/256 = 0 := by
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rfl
  have plus : addr b0 + 1 = addr (b0+1) := (BitVec.ofNat_add ..).symm
  obtain ⟨s37,p37,regs,st,w35⟩ := saveByte he ha pos .rax rfl (by decide) (by omega) ptr val fr
  let s41 := subResult s37 .rcx 1 4
  have p41 : At e s41 41 := p37.sub (d := .rcx) (by simp [kept,sysvCalleeSaved]) 1 4
  have w37 := single (acs := []) (i := binImm .sub .rcx 1) ha p37 rfl (by decide)
    (show step (binImm .sub .rcx 1) s37 = s41 from subImmStep _ _ _ p37.frame.live) rfl ⟨rfl,rfl⟩
  have port41 : get s41 .rcx = addr (port a (j+1)) := by
    rw [show get s41 .rcx = get s37 .rcx - 1 from rfl,regs,ptr,portNext a hj]
  obtain ⟨s45,p45,keep,cu,w41⟩ : ∃ t, At e t 45 ∧
      (get t .rax = get s41 .rax ∧ get t .rdx = get s41 .rdx ∧ get t .rcx = get s41 .rcx ∧
        t.mem = s41.mem) ∧ get t .r8 = addr (cursor forward (j+1)) ∧
      Fragment forward e s41 t [41] [] := by
    have cu : get s41 .r8 = addr (cursor forward j) := by
      rw [show get s41 .r8 = get s37 .r8 from rfl,regs,count]
    have nextCur := cursorNext forward hj
    cases forward
    · let s45 := subResult s41 .r8 1 4
      have p45 : At e s45 45 := p41.sub (d := .r8) (by simp [kept,sysvCalleeSaved]) 1 4
      exact ⟨s45,p45,⟨rfl,rfl,rfl,rfl⟩,by
        change get s41 .r8 - 1 = _
        rw [cu];exact nextCur,
        single (i := binImm .sub .r8 1) ha p41 rfl (by decide)
          (subImmStep _ _ _ p41.frame.live) rfl ⟨rfl,rfl⟩⟩
    · let s45 := addResult s41 .r8 1 4
      have p45 : At e s45 45 := p41.add (d := .r8) (by simp [kept,sysvCalleeSaved]) 1 4
      exact ⟨s45,p45,⟨rfl,rfl,rfl,rfl⟩,by
        change get s41 .r8 + 1 = _
        rw [cu];exact nextCur,
        single (i := binImm .add .r8 1) ha p41 rfl (by decide)
          (addImmStep _ _ _ p41.frame.live) rfl ⟨rfl,rfl⟩⟩
  let s49 := addResult s45 .rdx 1 4
  have p49 : At e s49 49 := p45.add (d := .rdx) (by simp [kept,sysvCalleeSaved]) 1 4
  have w45 := single (acs := []) (i := binImm .add .rdx 1) ha p45 rfl (by decide)
    (show step (binImm .add .rdx 1) s45 = s49 from addImmStep _ _ _ p45.frame.live) rfl ⟨rfl,rfl⟩
  let s53 := shifted s49
  have p53 : At e s53 53 := p49.scale
  have w49 := single (acs := []) (i := shrink) ha p49 rfl (by decide)
    (show step (shrink) s49 = s53 from scaleStep _ p49.frame.live) rfl ⟨rfl,rfl⟩
  have lo : get s49 .rax >>> (8:Nat) = addr (v/256) := by
    rw [show get s49 .rax = get s45 .rax from rfl,keep.1,
      show get s41 .rax = get s37 .rax from rfl,regs,val,shiftOctet hv]
  have hi : get s53 .rdx = addr (b0+1) := by
    rw [show get s53 .rdx = get s45 .rdx + 1 from rfl,keep.2.1,
      show get s41 .rdx = get s37 .rdx from rfl,regs,tag0,plus]
  have st' : ByteStore s.mem.read s53.mem.read (port a j) (UInt8.ofNat v) := by
    change ByteStore _ s45.mem.read _ _
    rw [keep.2.2.2];exact st
  have test : Cc.ne.eval s53.flags = true ↔ v/256 ≠ 0 := by
    rw [show Cc.ne.eval s53.flags = _ from nonzero s49,lo]
    by_cases h : v/256 = 0
    · rw [hz.mpr h];simp [h]
    · have ne : addr (v/256) ≠ 0#64 := fun heq => h (hz.mp heq)
      simp [ne,h]
  have jump := branchTo (c := .ne) (target := 35) ha p53 (-20) (by decide) (by decide)
  let t := {s53 with rip := e.base + addr (if v/256 = 0 then 55 else 35)}
  have sem : step (branch .ne (-20)) s53 = t := by
    rw [jump]
    have pc : s53.rip + 2#64 = e.base + addr 55 := nextRip p53.pc 2
    by_cases h : v/256 = 0 <;> simp [test,pc,h,t]
  have w53 := single (acs := []) (i := branch .ne (-20)) ha p53 rfl (by decide) sem rfl ⟨rfl,rfl⟩
  exact ⟨t,p53.jump _,lo,hi,cu,keep.2.2.1.trans port41,st',
    (((((w35).append w37).append w41).append w45).append w49).append w53⟩

end Lantern.Proofs.X86_64.RlpHeader
