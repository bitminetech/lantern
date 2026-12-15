import LanternProofs.E1QtyStores
import LanternProofs.X86_64.lantern_e1_qty.Digit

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

def masked (s : Cpu) : Cpu :=
  let v := get s .rdx &&& 15
  next {put s .rdx v with
    flags := Flags.logic .q v (s.oracle.bits s.oracle.cursor) s.flags
    oracle := {s.oracle with cursor := s.oracle.cursor+1}} 4

theorem maskStep (s : Cpu) (h : Live s) : step (binImm .and .rdx 15) s = masked s := by
  rw [binImm,step_and_reg_op .q .rdx false (.imm 15) h rfl]
  simp [masked,Cpu.readOperand,getReg_q,Value.writeView,trunc_q,get]

def roundRows (v : Nat) := [16,19] ++ digitHigh (nibble v) ++ [39,43,47,51]

theorem oneRound (he : Entry m a) (ha : admitted e m a)
    (pos : At e s 16) {j v : Nat} (hj : j < 16) (hv : v < 2^64)
    (val : get s .rax = addr v) (count : get s .r8 = addr (cursor j))
    (ptr : get s .rcx = addr (port a j))
    (fr : Framed m a s.mem.read) :
    ∃ t, At e t (if v/16 = 0 then 53 else 16) ∧
      get t .rax = addr (v/16) ∧ get t .r8 = addr (cursor (j+1)) ∧
      get t .rcx = addr (port a (j+1)) ∧
      ByteStore s.mem.read t.mem.read (port a j) (UInt8.ofNat (digit v)) ∧
      Fragment e s t (roundRows v) [byteAccess (port a j)] := by
  have hz : addr (v/16) = 0 ↔ v/16 = 0 := by
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];rfl
  let tmp := next (put s .rdx (get s .rax)) 3
  have ptmp : At e tmp 19 := (pos.write (d := .rdx) (by simp [kept,sysvCalleeSaved]) _).next 3
  have cp := single (acs := []) (i := copyReg .rdx .rax) ha pos rfl (by decide)
    (show step (copyReg .rdx .rax) s = tmp from movStep _ _ _ pos.frame.live) rfl ⟨rfl,rfl⟩
  let u := masked tmp
  have pu : At e u 23 :=
    (((ptmp.write (d := .rdx) (by simp [kept,sysvCalleeSaved]) (get tmp .rdx &&& 15)).flags
      (f := Flags.logic .q (get tmp .rdx &&& 15) (tmp.oracle.bits tmp.oracle.cursor) tmp.flags) rfl).oracle
        {tmp.oracle with cursor := tmp.oracle.cursor+1}).next 4
  have wm := single (acs := []) (i := binImm .and .rdx 15) ha ptmp rfl (by decide)
    (maskStep _ ptmp.frame.live) rfl ⟨rfl,rfl⟩
  have part : get u .rdx = nibble v := by
    change get s .rax &&& 15 = _
    rw [val];rfl
  obtain ⟨s9,p9,src,cur,out,st,w⟩ :=
    emitHigh (k := j) he ha pu (by omega) (encode v hv) part ptr fr
  have addr9 : get s9 .rcx = addr (port a j) := out.trans ptr
  have count9 : get s9 .r8 = addr (cursor j) := cur.trans count
  have val9 : get s9 .rax = addr v := src.trans val
  let s43 := subResult s9 .rcx 1 4
  have p43 : At e s43 43 := p9.sub (d := .rcx) (by simp [kept,sysvCalleeSaved]) 1 4
  have w39 := single (acs := []) (i := binImm .sub .rcx 1) ha p9 rfl (by decide)
    (show step (binImm .sub .rcx 1) s9 = s43 from subImmStep _ _ _ p9.frame.live) rfl ⟨rfl,rfl⟩
  have port43 : get s43 .rcx = addr (port a (j+1)) := by
    rw [show get s43 .rcx = get s9 .rcx - 1 from rfl,addr9,portNext a (by omega)]
  let s47 := addResult s43 .r8 1 4
  have p47 : At e s47 47 := p43.add (d := .r8) (by simp [kept,sysvCalleeSaved]) 1 4
  have w43 := single (acs := []) (i := binImm .add .r8 1) ha p43 rfl (by decide)
    (show step (binImm .add .r8 1) s43 = s47 from addImmStep _ _ _ p43.frame.live) rfl ⟨rfl,rfl⟩
  have cu : get s47 .r8 = addr (cursor (j+1)) := by
    change get s9 .r8 + 1 = _
    rw [count9,cursorNext]
  let s51 := shifted s47
  have p51 : At e s51 51 := p47.scale
  have w47 := single (acs := []) (i := shrink) ha p47 rfl (by decide)
    (show step (shrink) s47 = s51 from scaleStep _ p47.frame.live) rfl ⟨rfl,rfl⟩
  have lo : get s47 .rax >>> (4:Nat) = addr (v/16) := by
    rw [show get s47 .rax = get s9 .rax from rfl,val9,shiftOctet hv]
  have test : Cc.ne.eval s51.flags = true ↔ v/16 ≠ 0 := by
    rw [show Cc.ne.eval s51.flags = _ from nonzero s47,lo]
    by_cases h : v/16 = 0
    · rw [hz.mpr h];simp [h]
    · have ne : addr (v/16) ≠ 0#64 := fun heq => h (hz.mp heq)
      simp [ne,h]
  have jump := branchTo (c := .ne) (target := 16) ha p51 (-37) (by decide) (by decide)
  let t := {s51 with rip := e.base + addr (if v/16 = 0 then 53 else 16)}
  have sem : step (branch .ne (-37)) s51 = t := by
    rw [jump]
    have pc : s51.rip + 2#64 = e.base + addr 53 := nextRip p51.pc 2
    by_cases h : v/16 = 0 <;> simp [test,pc,h,t]
  have w51 := single (acs := []) (i := branch .ne (-37)) ha p51 rfl (by decide) sem rfl ⟨rfl,rfl⟩
  have all := (((((cp.append wm).append w).append w39).append w43).append w47).append w51
  exact ⟨t,p51.jump _,lo,cu,port43,st,by
    simpa only [roundRows,List.append_assoc,List.cons_append,List.nil_append] using all⟩

end Lantern.Proofs.X86_64.lantern_e1_qty
