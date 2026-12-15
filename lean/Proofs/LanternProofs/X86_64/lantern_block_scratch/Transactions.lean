import LanternProofs.X86_64.lantern_block_scratch.LoadTransactions

namespace Lantern.Proofs.X86_64.lantern_block_scratch

open X86 Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.BlockScratch Lantern.Models
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 4096
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.BlockScratch

set_option maxHeartbeats 4000000

def transactionsTrace : List Nat := [197, 200, 203, 209, 213, 216, 219, 222, 225, 228, 231, 235, 239, 242]

def transactionsAccess (_a : Args) : List DataAccess := []

theorem doTransactions {e : Env} {m : Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s197 : Cpu}
    (p197 : At e s197 197)
    (hi : get s197 .rax = test3 m a)
    (hb : get s197 .rdx = addr (field m a 40) + addr (field m a 48)) :
    ∃ t, At e t 245 ∧
      get t .rax = addr (Lantern.Reference.BlockScratch.ref m a) ∧
      Fragment a.preset e s197 t transactionsTrace (transactionsAccess a) := by
  let s200 := next (put s197 .rcx (get s197 .rdx)) 3
  have p200 : At e s200 200 := (p197.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w197 := single (acs := []) (i := copyReg .rcx .rdx) ha p197 rfl (by decide)
    (show step (copyReg .rcx .rdx) s197 = s200 from movStep _ _ _ p197.frame.live) rfl ⟨rfl,rfl⟩
  let s203 := subResult s200 .rcx (get s200 .rax) 3
  have p203 : At e s203 203 := p200.sub (d := .rcx) (by simp [kept,sysvCalleeSaved]) _ _
  have w200 := single (acs := []) (i := binReg .sub .rcx .rax) ha p200 rfl (by decide)
    (show step (binReg .sub .rcx .rax) s200 = s203 from subStep _ _ _ p200.frame.live) rfl ⟨rfl,rfl⟩
  let s209 := next (put s203 .r10 (0)) 6
  have p209 : At e s209 209 := (p203.write (d := .r10) (by simp [kept,sysvCalleeSaved]) _).next 6
  have w203 := single (acs := []) (i := literal .r10 0 6) ha p203 rfl (by decide)
    (show step (literal .r10 0 6) s203 = s209 from literalStep _ _ _ _ p203.frame.live) rfl ⟨rfl,rfl⟩
  let s213 := subResult s209 .r10 (1) 4
  have p213 : At e s213 213 := p209.sub (d := .r10) (by simp [kept,sysvCalleeSaved]) _ _
  have w209 := single (acs := []) (i := binImm .sub .r10 1) ha p209 rfl (by decide)
    (show step (binImm .sub .r10 1) s209 = s213 from subImmStep _ _ _ p209.frame.live) rfl ⟨rfl,rfl⟩
  let s216 := subResult s213 .r10 (get s213 .rdx) 3
  have p216 : At e s216 216 := p213.sub (d := .r10) (by simp [kept,sysvCalleeSaved]) _ _
  have w213 := single (acs := []) (i := binReg .sub .r10 .rdx) ha p213 rfl (by decide)
    (show step (binReg .sub .r10 .rdx) s213 = s216 from subStep _ _ _ p213.frame.live) rfl ⟨rfl,rfl⟩
  let s219 := next (put s216 .rdx (get s216 .rax)) 3
  have p219 : At e s219 219 := (p216.write (d := .rdx) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w216 := single (acs := []) (i := copyReg .rdx .rax) ha p216 rfl (by decide)
    (show step (copyReg .rdx .rax) s216 = s219 from movStep _ _ _ p216.frame.live) rfl ⟨rfl,rfl⟩
  let s222 := uniteResult s219
  have p222 : At e s222 222 := p219.unite
  have w219 := single (acs := []) (i := binReg .or .rdx .r10) ha p219 rfl (by decide)
    (show step (binReg .or .rdx .r10) s219 = s222 from uniteStep _ p219.frame.live) rfl ⟨rfl,rfl⟩
  let s225 := meetResult s222
  have p225 : At e s225 225 := p222.meet
  have w222 := single (acs := []) (i := binReg .and .rdx .rcx) ha p222 rfl (by decide)
    (show step (binReg .and .rdx .rcx) s222 = s225 from meetStep _ p222.frame.live) rfl ⟨rfl,rfl⟩
  let s228 := retainResult s225
  have p228 : At e s228 228 := p225.retain
  have w225 := single (acs := []) (i := binReg .and .r10 .rax) ha p225 rfl (by decide)
    (show step (binReg .and .r10 .rax) s225 = s228 from retainStep _ p225.frame.live) rfl ⟨rfl,rfl⟩
  let s231 := uniteResult s228
  have p231 : At e s231 231 := p228.unite
  have w228 := single (acs := []) (i := binReg .or .rdx .r10) ha p228 rfl (by decide)
    (show step (binReg .or .rdx .r10) s228 = s231 from uniteStep _ p228.frame.live) rfl ⟨rfl,rfl⟩
  let s235 := shifted s231 .shr .rdx 63 (get s231 .rdx >>> 63) 4
  have p235 : At e s235 235 := p231.shiftedAt .shr (r := .rdx) (by simp [kept,sysvCalleeSaved]) 63 _ 4
  have w231 := single (acs := []) (i := fixed .shr .rdx 63 4) ha p231 rfl (by decide)
    (show step (fixed .shr .rdx 63 4) s231 = s235 from shrStep _ .rdx 63 63 4 p231.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s239 := subResult s235 .rdx (1) 4
  have p239 : At e s239 239 := p235.sub (d := .rdx) (by simp [kept,sysvCalleeSaved]) _ _
  have w235 := single (acs := []) (i := binImm .sub .rdx 1) ha p235 rfl (by decide)
    (show step (binImm .sub .rdx 1) s235 = s239 from subImmStep _ _ _ p235.frame.live) rfl ⟨rfl,rfl⟩
  let s242 := maskResult s239
  have p242 : At e s242 242 := p239.mask
  have w239 := single (acs := []) (i := binReg .and .rcx .rdx) ha p239 rfl (by decide)
    (show step (binReg .and .rcx .rdx) s239 = s242 from maskStep _ p239.frame.live) rfl ⟨rfl,rfl⟩
  let s245 := addResult s242 .rax (get s242 .rcx) 3
  have p245 : At e s245 245 := p242.add (d := .rax) (by simp [kept,sysvCalleeSaved]) _ _
  have w242 := single (acs := []) (i := binReg .add .rax .rcx) ha p242 rfl (by decide)
    (show step (binReg .add .rax .rcx) s242 = s245 from addStep _ _ _ p242.frame.live) rfl ⟨rfl,rfl⟩
  have all := (((((((((((((w197.append w200).append w203).append w209).append w213).append w216).append w219).append w222).append w225).append w228).append w231).append w235).append w239).append w242)
  refine ⟨s245,p245,?_,all⟩
  · rw [← answer he,show ∀ v : Lantern.Reference.Address, addr v.toNat = v from fun _ => BitVec.ofNat_toNat ..]
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readUnite,readMask,readMeet,readRetain,s200,s203,s209,s213,s216,s219,s222,s225,s228,s231,s235,s239,s242,s245,hi,hb,test4,choose,field,SeenSize.ethRead_eq] <;> rfl

end Lantern.Proofs.X86_64.lantern_block_scratch
