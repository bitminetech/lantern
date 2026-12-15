import LanternProofs.X86_64.lantern_base64url.Steps
import LanternProofs.RlpUint256Stores
import LanternProofs.X86_64.lantern_rlp_uint256.Scan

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

def routeRows (v : Nat) : List Nat :=
  if v < 256 then [57,63] ++ (if v < 128 then (if v = 0 then [65,69] else [65,69,71,74]) else []) else []

theorem route (ha : admitted e m a) (v : Nat) (pos : At e s (scanPC v))
    (smallVal : v < 256 → get s .rax = addr v) (len : get s .r10 = addr (width v))
    (base : get s .rdi = addr a.view) (tag0 : get s .rdx = 128)
    (count : get s .r8 = 1) (out : get s .rcx = addr (port a 0))
    (fr : Framed m a s.mem.read) :
    ∃ t, At e t (if v < 128 then 107 else 76) ∧
      get t .r10 = addr (width v) ∧ get t .rdi = addr a.view ∧
      get t .rdx = addr (if v < 128 then lowTag v else 128) ∧ get t .r8 = 1 ∧
      get t .rcx = addr (port a 0) ∧ Framed m a t.mem.read ∧
      Fragment e s t (routeRows v) [] := by
  unfold scanPC at pos
  unfold routeRows
  by_cases small : v < 256
  case neg =>
    have h : ¬v < 128 := by omega
    rw [ite_eq_right small] at pos ⊢
    rw [ite_eq_right h,ite_eq_right h]
    exact ⟨s,pos,len,base,tag0,count,out,fr,⟨.nil _,rfl,by simp [path,observe],by simp [path]⟩⟩
  rw [ite_eq_left small] at pos ⊢
  have val := smallVal small
  have hz : get s .rax = 0 ↔ v = 0 := by
    rw [val,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];rfl
  let s63 := next {s with flags := Flags.sub .q (get s .rax) 128 s.flags} 6
  have p63 : At e s63 63 := pos.compare .rax 128 6
  have w57 := single (acs := []) (i := checkHigh) ha pos rfl (by decide)
    (show step checkHigh s = s63 from by rw [checkHigh,step_cmp_reg_imm _ _ _ pos.frame.live,getReg_q];rfl) rfl ⟨rfl,rfl⟩
  have check : Cc.ae.eval s63.flags = !decide (v < 128) := by
    change (!Cc.b.eval (Flags.sub .q (get s .rax) 128 s.flags)) = _
    rw [val,carryFlag,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];rfl
  have ev := branchTo (c := .ae) (target := 76) ha p63 11 (by decide) (by decide)
  by_cases h : v < 128
  · rw [ite_eq_left h,ite_eq_left h,ite_eq_left h]
    let s65 := next s63 2
    have p65 : At e s65 65 := p63.next 2
    have w63 := single (acs := []) (i := branch .ae 11) ha p63 rfl (by decide)
      (show step (branch .ae 11) s63 = s65 from by rw [ev,check,decide_eq_true h];rfl) rfl ⟨rfl,rfl⟩
    let s69 := next {s65 with flags := Flags.sub .q (get s65 .rax) 0 s65.flags} 4
    have p69 : At e s69 69 := p65.compare .rax 0 4
    have w65 := single (acs := []) (i := binImm .cmp .rax 0) ha p65 rfl (by decide)
      (show step (binImm .cmp .rax 0) s65 = s69 from by rw [step_cmp_reg_imm _ _ _ p65.frame.live,getReg_q];rfl) rfl ⟨rfl,rfl⟩
    have eq : Cc.e.eval s69.flags = true ↔ v = 0 := by
      change Cc.e.eval (Flags.sub .q (get s63 .rax) 0 s65.flags) = true ↔ _
      change Cc.e.eval (Flags.sub .q (get s .rax) 0 s65.flags) = true ↔ _
      simp [Cc.eval,Flags.sub,Flags.fromResult,Flags.subResult,Value.isZero,trunc_q]
      exact hz
    have je := branchTo (c := .e) (target := 107) ha p69 36 (by decide) (by decide)
    unfold lowTag
    by_cases z : v = 0
    · rw [ite_eq_left z,ite_eq_left z]
      rw [ite_eq_left (eq.mpr z)] at je
      have w69 := single (acs := []) (i := branch .e 36) ha p69 rfl (by decide) je rfl ⟨rfl,rfl⟩
      have all := ((w57.append w63).append w65).append w69
      exact ⟨_,p69.jump 107,len,base,tag0,count,out,fr,all⟩
    · rw [ite_eq_right z,ite_eq_right z]
      rw [ite_eq_right (mt eq.mp z)] at je
      let s71 := next s69 2
      have p71 : At e s71 71 := p69.next 2
      have w69 := single (acs := []) (i := branch .e 36) ha p69 rfl (by decide)
        (show step (branch .e 36) s69 = s71 from je) rfl ⟨rfl,rfl⟩
      let s74 := next (put s71 .rdx (get s71 .rax)) 3
      have p74 : At e s74 74 := (p71.write (d := .rdx) (by simp [kept,sysvCalleeSaved]) _).next 3
      have w71 := single (acs := []) (i := copyReg .rdx .rax) ha p71 rfl (by decide)
        (show step (copyReg .rdx .rax) s71 = s74 from movStep _ _ _ p71.frame.live) rfl ⟨rfl,rfl⟩
      let s107 := {s74 with rip := e.base + addr 107}
      have loc : s74.rip + addr 2 + 31 = e.base + addr 107 := by
        rw [p74.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
      have loaded : bytesLoaded bytes e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
      have canon := bytesLoaded_canonical_at loaded 107 (by rw [size];decide)
      have w74 := single (acs := []) (i := skip 31) ha p74 rfl (by decide)
        (show step (skip 31) s74 = s107 from by rw [skip,step_jmp_rel 31 p74.frame.live (by rw [loc];exact canon),loc]) rfl ⟨rfl,rfl⟩
      have all := ((((w57.append w63).append w65).append w69).append w71).append w74
      exact ⟨s107,p74.jump 107,len,base,val,count,out,fr,all⟩
  · rw [ite_eq_right h,ite_eq_right h,ite_eq_right h]
    let s76 := {s63 with rip := e.base + addr 76}
    have w63 := single (acs := []) (i := branch .ae 11) ha p63 rfl (by decide)
      (show step (branch .ae 11) s63 = s76 from by rw [ev,check,decide_eq_false h];rfl) rfl ⟨rfl,rfl⟩
    have all := w57.append w63
    exact ⟨s76,p63.jump 76,len,base,tag0,count,out,fr,all⟩

end Lantern.Proofs.X86_64.lantern_rlp_uint256
