import LanternProofs.X86_64.lantern_base64url.Steps
import LanternProofs.RlpUint256Stores
import LanternProofs.X86_64.lantern_rlp_uint256.Spread

namespace Lantern.Proofs.X86_64.lantern_rlp_uint256

open X86 Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.RlpUint256 Lantern.Models
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.RlpUint256
variable {e : Env} {m : Memory} {a : Args} {s : Cpu}

open EthLib.Base.ByteOrder

def scanPC (v : Nat) := if v < 256 then 57 else 76
def width (v : Nat) := if v < 256 then 1 else byteLength v

def scanRows (v : Nat) : Nat → List Nat
  | 0 => [31,35,39]
  | j+1 => [31,35,39,41,45] ++ if v < 256^(j+1) then [47,51,55] ++ scanRows v j else []

def scanReads (a : Args) (v : Nat) : Nat → List DataAccess
  | 0 => [readAt a 0]
  | j+1 => [readAt a (j+1)] ++ if v < 256^(j+1) then scanReads a v j else []

@[simp] theorem readPC (s : Cpu) (pc : Word) (g : GPR) : get {s with rip := pc} g = get s g := rfl

theorem At.compare {i : Nat} (p : At e s i) (g : GPR) (x : Word) (n : Nat) :
    At e (lantern_rlp_uint256.next {s with flags := Flags.sub .q (get s g) x s.flags} n) (i+n) :=
  (p.flags (f := Flags.sub .q (get s g) x s.flags) rfl).next n

@[simp] theorem memNext (s : Cpu) (n : Nat) : (next s n).mem = s.mem := rfl
@[simp] theorem memPut (s : Cpu) (g : GPR) (v : Word) : (put s g v).mem = s.mem := rfl
@[simp] theorem memAdd (s : Cpu) (g : GPR) (v : Word) (n : Nat) : (addResult s g v n).mem = s.mem := rfl

theorem scan (he : Entry m a) (ha : admitted e m a) (v : Nat) (hv : value m a = v)
    (j : Nat) (hj : j < 32) (bound : v < 256^(j+1))
    (pos : At e s 31) (input : get s .r9 = addr (a.view+j)) (len : get s .r10 = addr (j+1))
    (base : get s .rdi = addr a.view) (tag0 : get s .rdx = 128)
    (count : get s .r8 = 1) (out : get s .rcx = addr (port a 0))
    (fr : Framed m a s.mem.read) :
    ∃ t, At e t (scanPC v) ∧
      (v < 256 → get t .rax = addr v) ∧ get t .r10 = addr (width v) ∧
      get t .rdi = addr a.view ∧ get t .rdx = 128 ∧ get t .r8 = 1 ∧ get t .rcx = addr (port a 0) ∧
      Framed m a t.mem.read ∧ Fragment e s t (scanRows v j) (scanReads a v j) := by
  induction j generalizing s with
  | zero =>
    obtain ⟨p1,w0⟩ := takeByte he ha pos rfl (by decide) hj input fr
    let s1 := next (put s .rax (addr (digit (value m a) (0)))) 4
    have small : v < 256 := bound
    have d : digit (value m a) 0 = v := by rw [hv,top bound];simp
    have eq : addr (0+1) = 1 := rfl
    let s2 := next {s1 with flags := Flags.sub .q (get s1 .r10) 1 s1.flags} 4
    have p2 : At e s2 39 := p1.compare .r10 1 4
    have w1 := single (acs := []) (i := binImm .cmp .r10 1) ha p1 rfl (by decide)
      (show step (binImm .cmp .r10 1) s1 = s2 from by rw [step_cmp_reg_imm _ _ _ p1.frame.live,getReg_q];rfl) rfl ⟨rfl,rfl⟩
    have one : Cc.e.eval s2.flags = true ↔ get s .r10 = 1 := by
      change Cc.e.eval (Flags.sub .q (get s .r10) 1 s1.flags) = true ↔ _
      simp [Cc.eval,Flags.sub,Flags.fromResult,Flags.subResult,Value.isZero,trunc_q]
      bv_omega
    have ev := branchTo (c := .e) (target := 57) ha p2 16 (by decide) (by decide)
    rw [ite_eq_left (one.mpr (len.trans eq))] at ev
    have w2 := single (acs := []) (i := branch .e 16) ha p2 rfl (by decide) ev rfl ⟨rfl,rfl⟩
    rw [scanPC,width,ite_eq_left small,ite_eq_left small,scanRows,scanReads]
    have all := (w0.append w1).append w2
    exact ⟨_,p2.jump 57,fun _ => congrArg addr d,len,base,tag0,count,out,fr,all⟩
  | succ j ih =>
    obtain ⟨p1,w0⟩ := takeByte he ha pos rfl (by decide) hj input fr
    let s1 := next (put s .rax (addr (digit (value m a) (j+1)))) 4
    have eq : addr (j+1+1) ≠ 1 := by
      intro h
      have hb := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at hb
      change _ = 1 at hb
      omega
    let s2 := next {s1 with flags := Flags.sub .q (get s1 .r10) 1 s1.flags} 4
    have p2 : At e s2 39 := p1.compare .r10 1 4
    have w1 := single (acs := []) (i := binImm .cmp .r10 1) ha p1 rfl (by decide)
      (show step (binImm .cmp .r10 1) s1 = s2 from by rw [step_cmp_reg_imm _ _ _ p1.frame.live,getReg_q];rfl) rfl ⟨rfl,rfl⟩
    have one : Cc.e.eval s2.flags = true ↔ get s .r10 = 1 := by
      change Cc.e.eval (Flags.sub .q (get s .r10) 1 s1.flags) = true ↔ _
      simp [Cc.eval,Flags.sub,Flags.fromResult,Flags.subResult,Value.isZero,trunc_q]
      bv_omega
    have ev := branchTo (c := .e) (target := 57) ha p2 16 (by decide) (by decide)
    rw [ite_eq_right (mt one.mp (fun h => eq (len.symm.trans h)))] at ev
    have w2 := single (acs := []) (i := branch .e 16) ha p2 rfl (by decide) ev rfl ⟨rfl,rfl⟩
    let s3 := next s2 2
    have p3 : At e s3 41 := p2.next 2
    let s4 := next {s3 with flags := Flags.sub .q (get s3 .rax) 0 s3.flags} 4
    have p4 : At e s4 45 := p3.compare .rax 0 4
    have w3 := single (acs := []) (i := binImm .cmp .rax 0) ha p3 rfl (by decide)
      (show step (binImm .cmp .rax 0) s3 = s4 from by rw [step_cmp_reg_imm _ _ _ p3.frame.live,getReg_q];rfl) rfl ⟨rfl,rfl⟩
    have nz : Cc.ne.eval s4.flags = true ↔ ¬v < 256^(j+1) := by
      change Cc.ne.eval (Flags.sub .q (addr (digit (value m a) (j+1))) 0 s3.flags) = true ↔ _
      rw [notZeroFlag,hv]
      simp
      rw [← Nat.not_lt]
      apply not_congr
      rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := digitLt v (j+1);omega)]
      exact digitZero bound
    have ev4 := branchTo (c := .ne) (target := 76) ha p4 29 (by decide) (by decide)
    rw [scanRows,scanReads]
    by_cases z : v < 256^(j+1)
    · have dec1 : addr (a.view+(j+1))-1 = addr (a.view+j) := by
        rw [← Nat.add_assoc,show addr (a.view+j+1) = addr (a.view+j)+1 from BitVec.ofNat_add ..,BitVec.add_sub_cancel]
      have dec2 : addr (j+1+1)-1 = addr (j+1) := by
        rw [show addr (j+1+1) = addr (j+1)+1 from BitVec.ofNat_add ..,BitVec.add_sub_cancel]
      rw [ite_eq_left z,ite_eq_left z]
      rw [ite_eq_right (mt nz.mp (not_not_intro z))] at ev4
      let s5 := next s4 2
      have p5 : At e s5 47 := p4.next 2
      have w4 := single (acs := []) (i := branch .ne 29) ha p4 rfl (by decide)
        (show step (branch .ne 29) s4 = s5 from ev4) rfl ⟨rfl,rfl⟩
      let s6 := subResult s5 .r9 1 4
      have p6 : At e s6 51 := p5.sub (d := .r9) (by simp [kept,sysvCalleeSaved]) 1 4
      have w5 := single (acs := []) (i := binImm .sub .r9 1) ha p5 rfl (by decide)
        (show step (binImm .sub .r9 1) s5 = s6 from subImmStep _ _ _ p5.frame.live) rfl ⟨rfl,rfl⟩
      let s7 := subResult s6 .r10 1 4
      have p7 : At e s7 55 := p6.sub (d := .r10) (by simp [kept,sysvCalleeSaved]) 1 4
      have w6 := single (acs := []) (i := binImm .sub .r10 1) ha p6 rfl (by decide)
        (show step (binImm .sub .r10 1) s6 = s7 from subImmStep _ _ _ p6.frame.live) rfl ⟨rfl,rfl⟩
      let s8 := {s7 with rip := e.base + addr 31}
      have loc : s7.rip + addr 2 + (-26) = e.base + addr 31 := by
        rw [p7.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
      have loaded : bytesLoaded bytes e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
      have canon := bytesLoaded_canonical_at loaded 31 (by rw [size];decide)
      have w7 := single (acs := []) (i := skip (-26)) ha p7 rfl (by decide)
        (show step (skip (-26)) s7 = s8 from by rw [skip,step_jmp_rel (-26) p7.frame.live (by rw [loc];exact canon),loc]) rfl ⟨rfl,rfl⟩
      have inp : get s8 .r9 = addr (a.view+j) := by change get s .r9-1 = _;rw [input,dec1]
      have l : get s8 .r10 = addr (j+1) := by change get s .r10-1 = _;rw [len,dec2]
      obtain ⟨t,P,D,L,A,T,C,O,F,W⟩ := ih (by omega) z (p7.jump 31) inp l base tag0 count out fr
      have all := ((((((((w0).append w1).append w2).append w3).append w4).append w5).append w6).append w7).append W
      exact ⟨t,P,D,L,A,T,C,O,F,all⟩
    · have high : ¬v < 256 := by
        have h : 256^1 ≤ 256^(j+1) := Nat.pow_le_pow_right (by decide) (by omega)
        simp only [Nat.pow_one] at h
        omega
      have w := byteLength_eq_of_bounds (Nat.le_of_not_gt z) bound
      rw [scanPC,width,ite_eq_right high,ite_eq_right high,w]
      rw [ite_eq_right z,ite_eq_right z]
      rw [ite_eq_left (nz.mpr z)] at ev4
      have w4 := single (acs := []) (i := branch .ne 29) ha p4 rfl (by decide) ev4 rfl ⟨rfl,rfl⟩
      have all := (((w0.append w1).append w2).append w3).append w4
      exact ⟨_,p4.jump 76,fun h => (high h).elim,len,base,tag0,count,out,fr,all⟩

end Lantern.Proofs.X86_64.lantern_rlp_uint256
