import LanternProofs.X86_64.lantern_base64url.Steps
import LanternProofs.E1HexStores
import LanternProofs.X86_64.lantern_e1_hex.Round

namespace Lantern.Proofs.X86_64.lantern_e1_hex

open X86 Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.E1Hex Lantern.Models
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.E1Hex
variable {e : Env} {m : Memory} {a : Args} {s : Cpu}

open EthLib.Base.ByteOrder

open Lantern.Proofs.X86_64.Helpers.Mem

theorem headerFit {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a) {d : Nat}
    (hd : d+8 ≤ 8) : Fits (a.size+d) 8 := by
  have := he.sizeFits
  unfold Fits at *
  omega

private theorem viewWord {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {s : Cpu} (same : s.mem = e.cpu.mem) (view : get s .rdi = addr a.size) (off : Nat)
    (fit : Fits (a.size + off) 8) :
    s.mem.readSize .q (get s .rdi + addr off) = addr (u64At m (a.size+off)) := by
  rw [view, ← show addr (a.size+off) = addr a.size + addr off from BitVec.ofNat_add .., same]
  exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory fit

private theorem viewRead (s : Cpu) (r : GPR) (off bytes : Nat) :
    accessOf (load r (addr off) bytes) s = [⟨false, get s .rdi + addr off, 8⟩] := by
  simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, fromView, Size.bytes, get]


theorem viewPointer (ha : admitted e m a) {i : Nat} (p : At e s i) : get s .rdi = addr a.size :=
  (p.frame.regs _ (Or.inr (Or.inr (Or.inl rfl)))).trans (ha.2.argValues 0 (by simp [argsList]))

def sizeRead (a : Args) (d : Nat) : DataAccess := ⟨false,addr (a.size+d),8⟩

theorem loadField (he : Entry m a) (ha : admitted e m a) {i : Nat} (p : At e s i) (same : s.mem = e.cpu.mem)
    (d : Nat) (r : GPR) (k : Nat) (code : instrAt i = some (load r (addr d) k))
    (fits : i+k ≤ 86) (hw : d+8 ≤ 8) (dead : ¬kept r) :
    At e (next (put s r (addr (u64At m (a.size+d)))) k) (i+k) ∧
    Fragment e s (next (put s r (addr (u64At m (a.size+d)))) k) [i] [sizeRead a d] := by
  have ptr := viewPointer ha p
  refine ⟨(p.write dead _).next _,single ha p code fits ?_ ?_ ⟨rfl,rfl⟩⟩
  · rw [loadStep _ _ _ _ p.frame.live,viewWord ha same ptr d (headerFit he hw)]
  · rw [viewRead,ptr,← show addr (a.size+d) = addr a.size + addr d from BitVec.ofNat_add ..];rfl

def initialRows : List Nat := [0,3,6,9,13]

theorem setup (he : Entry m a) (ha : admitted e m a) :
    ∃ t, At e t (if a.count = 0 then 83 else 15) ∧
      get t .r9 = addr a.view ∧ get t .r10 = addr a.count ∧ get t .rcx = addr a.out ∧
      Framed m a t.mem.read ∧
      Fragment e e.cpu t initialRows [sizeRead a 0] := by
  have hz : addr a.count = 0 ↔ a.count = 0 := by
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (countLt he)];rfl
  have p0 : At e e.cpu 0 := ⟨⟨ha.2.loaded,ha.2.live,rfl,fun _ _ => rfl,rfl⟩,
    by simpa only [ha.1.offset] using ha.2.pc⟩
  let s3 := next (put e.cpu .r10 (addr (u64At m a.size))) 3
  obtain ⟨p3,w0⟩ := loadField he ha p0 rfl 0 .r10 3 rfl (by decide) (by decide)
    (by simp [kept,sysvCalleeSaved])
  have p3 : At e s3 3 := p3
  let s6 := next (put s3 .r9 (get s3 .rsi)) 3
  have p6 : At e s6 6 := (p3.write (d := .r9) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w1 := single (acs := []) (i := copyReg .r9 .rsi) ha p3 rfl (by decide)
    (show step (copyReg .r9 .rsi) s3 = s6 from movStep _ _ _ p3.frame.live) rfl ⟨rfl,rfl⟩
  let s9 := next (put s6 .rcx (get s6 .rdx)) 3
  have p9 : At e s9 9 := (p6.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w2 := single (acs := []) (i := copyReg .rcx .rdx) ha p6 rfl (by decide)
    (show step (copyReg .rcx .rdx) s6 = s9 from movStep _ _ _ p6.frame.live) rfl ⟨rfl,rfl⟩
  let u := next {s9 with flags := Flags.sub .q (get s9 .r10) 0 s9.flags} 4
  have pu : At e u 13 := p9.compare .r10 0 4
  have w3 := single (acs := []) (i := binImm .cmp .r10 0) ha p9 rfl (by decide)
    (show step (binImm .cmp .r10 0) s9 = u from by rw [step_cmp_reg_imm _ _ _ p9.frame.live,getReg_q];rfl) rfl ⟨rfl,rfl⟩
  have cond : Cc.e.eval u.flags = true ↔ a.count = 0 := by
    change Cc.e.eval (Flags.sub .q (addr (u64At m a.size)) 0 s9.flags) = true ↔ _
    rw [he.sizeEq,← hz]
    simp [Cc.eval,Flags.sub,Flags.fromResult,Flags.subResult,Value.isZero,trunc_q]
  let t := {u with rip := e.base + addr (if a.count = 0 then 83 else 15)}
  have sem : step (branch .e 68) u = t := by
    rw [branchTo (target := 83) ha pu 68 (by decide) (by decide)]
    have pc : u.rip+2#64 = e.base + addr 15 := nextRip pu.pc 2
    by_cases h : a.count = 0 <;> simp [cond,pc,h,t]
  have w4 := single (acs := []) (i := branch .e 68) ha pu rfl (by decide) sem rfl ⟨rfl,rfl⟩
  have all := (((w0.append w1).append w2).append w3).append w4
  have output : get s6 .rdx = addr a.out := by
    rw [show get s6 .rdx = get s3 .rdx from rfl,show get s3 .rdx = get e.cpu .rdx from rfl]
    exact ha.2.argValues 2 (by simp [argsList])
  have out : get t .rcx = addr a.out := by
    change get (put s6 .rcx (get s6 .rdx)) .rcx = _
    rw [readPutSame,output]
  have input : get t .r9 = addr a.view := by
    rw [show get t .r9 = get s9 .r9 from rfl,show get s9 .r9 = get s6 .r9 from rfl,
      show get s6 .r9 = get s3 .rsi from rfl,show get s3 .rsi = get e.cpu .rsi from rfl]
    exact ha.2.argValues 1 (by simp [argsList])
  have len : get t .r10 = addr a.count := by
    rw [show get t .r10 = get s9 .r10 from rfl,show get s9 .r10 = get s6 .r10 from rfl,
      show get s6 .r10 = get s3 .r10 from rfl,show get s3 .r10 = addr (u64At m a.size) from rfl,he.sizeEq]
  exact ⟨t,pu.jump (if a.count = 0 then 83 else 15),input,len,
    out,fun q _ => ha.2.memory q,all⟩

end Lantern.Proofs.X86_64.lantern_e1_hex
