import LanternProofs.X86_64.StoreJustifiedCheckpointState.Log
namespace Lantern.X86_64.StoreJustifiedCheckpointState

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.StoreJustifiedCheckpointState Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Lantern.Proofs.X86_64.lantern_node_eth1_check
  (slot sp retAddr push pop subSp addSp moveSp pushState popState pushStep popStep subStep addStep
    savedWords frameMemory frameWord frameReturnWord stackHeight addrSlot writeOutside)

variable {e : Env} {m : Memory} {a : Args} {s b : Cpu} {i : Nat}

theorem shortStore (ha : admitted e m a) (he : Entry m a)
    (h0 : a.count < a.size)
    {tail : List Row} (rest : (W e m a) (.p16) tail) :
    (W e m a) (.p0) (shortStorePath a.preset .amd ++ tail) := by
  have start : SaveCursor e a e.cpu 0 0 e.cpu.mem :=
    ⟨by simpa using pcStart ha, by simp [slot], ha.2.live,
      fun _ _ => rfl, rfl, rfl, rfl, loadBytes ha⟩
  obtain ⟨s1, h1, w1⟩ := saveOne ha start .rbx 1 (by decide) (by decide)
    rfl (by decide)
  obtain ⟨s2, h2, w2⟩ := saveOne ha h1 .rbp 1 (by decide) (by decide)
    rfl (by decide)
  obtain ⟨s3, h3, w3⟩ := saveOne ha h2 .r12 2 (by decide) (by decide)
    rfl (by decide)
  obtain ⟨s4, h4, w4⟩ := saveOne ha h3 .r13 2 (by decide) (by decide)
    rfl (by decide)
  obtain ⟨s5, h5, w5⟩ := saveOne ha h4 .r14 2 (by decide) (by decide)
    rfl (by decide)
  obtain ⟨s6, h6, w6⟩ := saveOne ha h5 .r15 2 (by decide) (by decide)
    rfl (by decide)
  obtain ⟨s7, saved, w7⟩ := reserve ha h6
  have H7 : At e s7 14 (frameMemory e) :=
    ⟨saved.pc,saved.sp,saved.live,saved.mem,saved.fp,saved.df⟩
  have R7_rdi : s7.regs.get .rdi = addr a.store :=
    (saved.regs _ (by decide)).trans (ha.2.argValues 0 (by change 0 < 2;decide))
  have R7_rsi : s7.regs.get .rsi = addr a.state :=
    (saved.regs _ (by decide)).trans (ha.2.argValues 1 (by change 1 < 2;decide))
  have M := untouched e a
  have hs := entrySaved ha he
  have countLt := he.bounds.1
  have sizeLt := he.bounds.2.1
  obtain ⟨s8,E8⟩ : ∃ t, t = step i7 s7 := ⟨_,rfl⟩
  have L7 : (s7.regs.get .rdi + 288) = addr (a.store+288) := by
    rw [R7_rdi] <;> simp [field,addr,BitVec.ofNat_add,BitVec.add_assoc] <;> rfl
  have A7 : fnAccessOf i7 s7 = [⟨false,addr (a.store+288),8⟩] := by
    simp [fnAccessOf,fnDataAccesses,dataAccesses,operandAccess,i7,Ea.addr,Ea.offset]
    simpa [addr,BitVec.add_assoc] using L7
  have Q7 : s7.mem.readSize .q (s7.regs.get .rdi + 288) = addr (a.count) := by
    rw [L7,H7.memory,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (hs.grantCount).fit,
      hs.count] <;> rfl
  have F8 := prepend ha H7.live H7.pc (loaded ha H7 M) (op := i7) rfl (by change 21 ≤ 336;decide)
    E8 rfl rfl rfl A7 (heightAt H7.sp (by decide))
  obtain ⟨H8,U8,K8⟩ := i7Write H7 E8
  have R8_r13 : s8.regs.get .r13 = addr (a.count) := by
    rw [U8,Q7]
  obtain ⟨s9,E9⟩ : ∃ t, t = step i8 s8 := ⟨_,rfl⟩
  have L8 : (s8.regs.get .rdi + 280) = addr (a.store+280) := by
    rw [K8 .rdi (by decide),R7_rdi] <;> simp [field,addr,BitVec.ofNat_add,BitVec.add_assoc] <;> rfl
  have A8 : fnAccessOf i8 s8 = [⟨false,addr (a.store+280),8⟩] := by
    simp [fnAccessOf,fnDataAccesses,dataAccesses,operandAccess,i8,Ea.addr,Ea.offset]
    simpa [addr,BitVec.add_assoc] using L8
  have Q8 : s8.mem.readSize .q (s8.regs.get .rdi + 280) = addr (a.offset) := by
    rw [L8,H8.memory,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (hs.grantEntries).fit,
      hs.entries] <;> rfl
  have F9 := prepend ha H8.live H8.pc (loaded ha H8 M) (op := i8) rfl (by change 28 ≤ 336;decide)
    E9 rfl rfl rfl A8 (heightAt H8.sp (by decide))
  obtain ⟨H9,U9,K9⟩ := i8Write H8 E9
  have R9_r12 : s9.regs.get .r12 = addr (a.offset) := by
    rw [U9,Q8]
  obtain ⟨s10,E10⟩ : ∃ t, t = step i9 s9 := ⟨_,rfl⟩
  have F10 := prepend ha H9.live H9.pc (loaded ha H9 M) (op := i9) rfl (by change 31 ≤ 336;decide)
    E10 rfl rfl rfl (items := []) rfl (heightAt H9.sp (by decide))
  obtain ⟨H10,U10,K10⟩ := i9Write H9 E10
  have R10_r12 : s10.regs.get .r12 = addr (row a 0) := by
    rw [U10,R9_r12,K9 .rdi (by decide),K8 .rdi (by decide),R7_rdi,BitVec.add_comm] <;> simp [row,record,addr,BitVec.ofNat_add]
  obtain ⟨s11,E11⟩ : ∃ t, t = step (i10 a.preset) s10 := ⟨_,rfl⟩
  have L10 : (s10.regs.get .rsi + addr (GetTotalActiveBalance.validatorsOffset a.preset+8)) = addr (field a+8) := by
    rw [K10 .rsi (by decide),K9 .rsi (by decide),K8 .rsi (by decide),R7_rsi] <;> simp [field,addr,BitVec.ofNat_add,BitVec.add_assoc] <;> rfl
  have A10 : fnAccessOf (i10 a.preset) s10 = [⟨false,addr (field a+8),8⟩] := by
    simp [fnAccessOf,fnDataAccesses,dataAccesses,operandAccess,i10,Ea.addr,Ea.offset]
    simpa [addr,BitVec.add_assoc] using L10
  have Q10 : s10.mem.readSize .q (s10.regs.get .rsi + addr (GetTotalActiveBalance.validatorsOffset a.preset+8)) = addr (a.size) := by
    rw [L10,H10.memory,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (hs.grantLength).fit,
      hs.length] <;> rfl
  have F11 := prepend ha H10.live H10.pc (loaded ha H10 M) (op := (i10 a.preset)) rfl (by change 38 ≤ 336;decide)
    E11 rfl rfl rfl A10 (heightAt H10.sp (by decide))
  obtain ⟨H11,U11,K11⟩ := i10Write a.preset H10 E11
  have R11_r15 : s11.regs.get .r15 = addr (a.size) := by
    rw [U11,Q10]
  obtain ⟨s12,E12⟩ : ∃ t, t = step (i11 a.preset) s11 := ⟨_,rfl⟩
  have L11 : (s11.regs.get .rsi + addr (GetTotalActiveBalance.validatorsOffset a.preset)) = addr (field a) := by
    rw [K11 .rsi (by decide),K10 .rsi (by decide),K9 .rsi (by decide),K8 .rsi (by decide),R7_rsi] <;> simp [field,addr,BitVec.ofNat_add,BitVec.add_assoc] <;> rfl
  have A11 : fnAccessOf (i11 a.preset) s11 = [⟨false,addr (field a),8⟩] := by
    simp [fnAccessOf,fnDataAccesses,dataAccesses,operandAccess,i11,Ea.addr,Ea.offset]
    simpa [addr,BitVec.add_assoc] using L11
  have Q11 : s11.mem.readSize .q (s11.regs.get .rsi + addr (GetTotalActiveBalance.validatorsOffset a.preset)) = addr (a.registry) := by
    rw [L11,H11.memory,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (hs.grantValidators).fit,
      hs.validators] <;> rfl
  have F12 := prepend ha H11.live H11.pc (loaded ha H11 M) (op := (i11 a.preset)) rfl (by change 45 ≤ 336;decide)
    E12 rfl rfl rfl A11 (heightAt H11.sp (by decide))
  obtain ⟨H12,U12,K12⟩ := i11Write a.preset H11 E12
  have R12_r14 : s12.regs.get .r14 = addr (a.registry) := by
    rw [U12,Q11]
  obtain ⟨s13,E13⟩ : ∃ t, t = step i12 s12 := ⟨_,rfl⟩
  have F13 := prepend ha H12.live H12.pc (loaded ha H12 M) (op := i12) rfl (by change 48 ≤ 336;decide)
    E13 rfl rfl rfl (items := []) rfl (heightAt H12.sp (by decide))
  obtain ⟨H13,U13,K13⟩ := i12Write H12 E13
  have R13_r14 : s13.regs.get .r14 = addr (record a 0) := by
    rw [U13,R12_r14,K12 .rsi (by decide),K11 .rsi (by decide),K10 .rsi (by decide),K9 .rsi (by decide),K8 .rsi (by decide),R7_rsi,BitVec.add_comm] <;> simp [row,record,addr,BitVec.ofNat_add]
  obtain ⟨s14,E14⟩ : ∃ t, t = step i13 s13 := ⟨_,rfl⟩
  have F14 := prepend ha H13.live H13.pc (loaded ha H13 M) (op := i13) rfl (by change 51 ≤ 336;decide)
    E14 rfl rfl rfl (items := []) rfl (heightAt H13.sp (by decide))
  obtain ⟨H14,D14,K14⟩ := i13Write H13 E14
  obtain ⟨s15,E15⟩ : ∃ t, t = step i14 s14 := ⟨_,rfl⟩
  have F15 := prepend ha H14.live H14.pc (loaded ha H14 M) (op := i14) rfl (by change 57 ≤ 336;decide)
    E15 rfl rfl rfl (items := []) rfl (heightAt H14.sp (by decide))
  have flag14 : Cc.eval .a s14.flags = true := by
    rw [D14,K13 .r15 (by decide),K12 .r15 (by decide),R11_r15,K13 .r13 (by decide),K12 .r13 (by decide),K11 .r13 (by decide),K10 .r13 (by decide),K9 .r13 (by decide),R8_r13,above]
    simp only [addrVal countLt,addrVal sizeLt]
    simp <;> omega
  obtain ⟨H15,K15,_⟩ := jump14 ha H14 M E15 true flag14
  have done := rest s15 H15
  have run14 := F15 done
  have run13 := F14 run14
  have run12 := F13 run13
  have run11 := F12 run12
  have run10 := F11 run11
  have run9 := F10 run10
  have run8 := F9 run9
  have run7 := F8 run8
  have run6 := w7 run7
  have run5 := w6 run6
  have run4 := w5 run5
  have run3 := w4 run4
  have run2 := w3 run3
  have run1 := w2 run2
  have run0 := w1 run1
  exact run0

theorem hasRoom (ha : admitted e m a) (he : Entry m a)
    (h0 : a.size ≤ a.count)
    {tail : List Row} (rest : (W e m a) (.p1) tail) :
    (W e m a) (.p0) (hasRoomPath a.preset .amd ++ tail) := by
  have start : SaveCursor e a e.cpu 0 0 e.cpu.mem :=
    ⟨by simpa using pcStart ha, by simp [slot], ha.2.live,
      fun _ _ => rfl, rfl, rfl, rfl, loadBytes ha⟩
  obtain ⟨s1, h1, w1⟩ := saveOne ha start .rbx 1 (by decide) (by decide)
    rfl (by decide)
  obtain ⟨s2, h2, w2⟩ := saveOne ha h1 .rbp 1 (by decide) (by decide)
    rfl (by decide)
  obtain ⟨s3, h3, w3⟩ := saveOne ha h2 .r12 2 (by decide) (by decide)
    rfl (by decide)
  obtain ⟨s4, h4, w4⟩ := saveOne ha h3 .r13 2 (by decide) (by decide)
    rfl (by decide)
  obtain ⟨s5, h5, w5⟩ := saveOne ha h4 .r14 2 (by decide) (by decide)
    rfl (by decide)
  obtain ⟨s6, h6, w6⟩ := saveOne ha h5 .r15 2 (by decide) (by decide)
    rfl (by decide)
  obtain ⟨s7, saved, w7⟩ := reserve ha h6
  have H7 : At e s7 14 (frameMemory e) :=
    ⟨saved.pc,saved.sp,saved.live,saved.mem,saved.fp,saved.df⟩
  have R7_rdi : s7.regs.get .rdi = addr a.store :=
    (saved.regs _ (by decide)).trans (ha.2.argValues 0 (by change 0 < 2;decide))
  have R7_rsi : s7.regs.get .rsi = addr a.state :=
    (saved.regs _ (by decide)).trans (ha.2.argValues 1 (by change 1 < 2;decide))
  have M := untouched e a
  have hs := entrySaved ha he
  have countLt := he.bounds.1
  have sizeLt := he.bounds.2.1
  obtain ⟨s8,E8⟩ : ∃ t, t = step i7 s7 := ⟨_,rfl⟩
  have L7 : (s7.regs.get .rdi + 288) = addr (a.store+288) := by
    rw [R7_rdi] <;> simp [field,addr,BitVec.ofNat_add,BitVec.add_assoc] <;> rfl
  have A7 : fnAccessOf i7 s7 = [⟨false,addr (a.store+288),8⟩] := by
    simp [fnAccessOf,fnDataAccesses,dataAccesses,operandAccess,i7,Ea.addr,Ea.offset]
    simpa [addr,BitVec.add_assoc] using L7
  have Q7 : s7.mem.readSize .q (s7.regs.get .rdi + 288) = addr (a.count) := by
    rw [L7,H7.memory,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (hs.grantCount).fit,
      hs.count] <;> rfl
  have F8 := prepend ha H7.live H7.pc (loaded ha H7 M) (op := i7) rfl (by change 21 ≤ 336;decide)
    E8 rfl rfl rfl A7 (heightAt H7.sp (by decide))
  obtain ⟨H8,U8,K8⟩ := i7Write H7 E8
  have R8_r13 : s8.regs.get .r13 = addr (a.count) := by
    rw [U8,Q7]
  obtain ⟨s9,E9⟩ : ∃ t, t = step i8 s8 := ⟨_,rfl⟩
  have L8 : (s8.regs.get .rdi + 280) = addr (a.store+280) := by
    rw [K8 .rdi (by decide),R7_rdi] <;> simp [field,addr,BitVec.ofNat_add,BitVec.add_assoc] <;> rfl
  have A8 : fnAccessOf i8 s8 = [⟨false,addr (a.store+280),8⟩] := by
    simp [fnAccessOf,fnDataAccesses,dataAccesses,operandAccess,i8,Ea.addr,Ea.offset]
    simpa [addr,BitVec.add_assoc] using L8
  have Q8 : s8.mem.readSize .q (s8.regs.get .rdi + 280) = addr (a.offset) := by
    rw [L8,H8.memory,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (hs.grantEntries).fit,
      hs.entries] <;> rfl
  have F9 := prepend ha H8.live H8.pc (loaded ha H8 M) (op := i8) rfl (by change 28 ≤ 336;decide)
    E9 rfl rfl rfl A8 (heightAt H8.sp (by decide))
  obtain ⟨H9,U9,K9⟩ := i8Write H8 E9
  have R9_r12 : s9.regs.get .r12 = addr (a.offset) := by
    rw [U9,Q8]
  obtain ⟨s10,E10⟩ : ∃ t, t = step i9 s9 := ⟨_,rfl⟩
  have F10 := prepend ha H9.live H9.pc (loaded ha H9 M) (op := i9) rfl (by change 31 ≤ 336;decide)
    E10 rfl rfl rfl (items := []) rfl (heightAt H9.sp (by decide))
  obtain ⟨H10,U10,K10⟩ := i9Write H9 E10
  have R10_r12 : s10.regs.get .r12 = addr (row a 0) := by
    rw [U10,R9_r12,K9 .rdi (by decide),K8 .rdi (by decide),R7_rdi,BitVec.add_comm] <;> simp [row,record,addr,BitVec.ofNat_add]
  obtain ⟨s11,E11⟩ : ∃ t, t = step (i10 a.preset) s10 := ⟨_,rfl⟩
  have L10 : (s10.regs.get .rsi + addr (GetTotalActiveBalance.validatorsOffset a.preset+8)) = addr (field a+8) := by
    rw [K10 .rsi (by decide),K9 .rsi (by decide),K8 .rsi (by decide),R7_rsi] <;> simp [field,addr,BitVec.ofNat_add,BitVec.add_assoc] <;> rfl
  have A10 : fnAccessOf (i10 a.preset) s10 = [⟨false,addr (field a+8),8⟩] := by
    simp [fnAccessOf,fnDataAccesses,dataAccesses,operandAccess,i10,Ea.addr,Ea.offset]
    simpa [addr,BitVec.add_assoc] using L10
  have Q10 : s10.mem.readSize .q (s10.regs.get .rsi + addr (GetTotalActiveBalance.validatorsOffset a.preset+8)) = addr (a.size) := by
    rw [L10,H10.memory,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (hs.grantLength).fit,
      hs.length] <;> rfl
  have F11 := prepend ha H10.live H10.pc (loaded ha H10 M) (op := (i10 a.preset)) rfl (by change 38 ≤ 336;decide)
    E11 rfl rfl rfl A10 (heightAt H10.sp (by decide))
  obtain ⟨H11,U11,K11⟩ := i10Write a.preset H10 E11
  have R11_r15 : s11.regs.get .r15 = addr (a.size) := by
    rw [U11,Q10]
  obtain ⟨s12,E12⟩ : ∃ t, t = step (i11 a.preset) s11 := ⟨_,rfl⟩
  have L11 : (s11.regs.get .rsi + addr (GetTotalActiveBalance.validatorsOffset a.preset)) = addr (field a) := by
    rw [K11 .rsi (by decide),K10 .rsi (by decide),K9 .rsi (by decide),K8 .rsi (by decide),R7_rsi] <;> simp [field,addr,BitVec.ofNat_add,BitVec.add_assoc] <;> rfl
  have A11 : fnAccessOf (i11 a.preset) s11 = [⟨false,addr (field a),8⟩] := by
    simp [fnAccessOf,fnDataAccesses,dataAccesses,operandAccess,i11,Ea.addr,Ea.offset]
    simpa [addr,BitVec.add_assoc] using L11
  have Q11 : s11.mem.readSize .q (s11.regs.get .rsi + addr (GetTotalActiveBalance.validatorsOffset a.preset)) = addr (a.registry) := by
    rw [L11,H11.memory,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (hs.grantValidators).fit,
      hs.validators] <;> rfl
  have F12 := prepend ha H11.live H11.pc (loaded ha H11 M) (op := (i11 a.preset)) rfl (by change 45 ≤ 336;decide)
    E12 rfl rfl rfl A11 (heightAt H11.sp (by decide))
  obtain ⟨H12,U12,K12⟩ := i11Write a.preset H11 E12
  have R12_r14 : s12.regs.get .r14 = addr (a.registry) := by
    rw [U12,Q11]
  obtain ⟨s13,E13⟩ : ∃ t, t = step i12 s12 := ⟨_,rfl⟩
  have F13 := prepend ha H12.live H12.pc (loaded ha H12 M) (op := i12) rfl (by change 48 ≤ 336;decide)
    E13 rfl rfl rfl (items := []) rfl (heightAt H12.sp (by decide))
  obtain ⟨H13,U13,K13⟩ := i12Write H12 E13
  have R13_r14 : s13.regs.get .r14 = addr (record a 0) := by
    rw [U13,R12_r14,K12 .rsi (by decide),K11 .rsi (by decide),K10 .rsi (by decide),K9 .rsi (by decide),K8 .rsi (by decide),R7_rsi,BitVec.add_comm] <;> simp [row,record,addr,BitVec.ofNat_add]
  obtain ⟨s14,E14⟩ : ∃ t, t = step i13 s13 := ⟨_,rfl⟩
  have F14 := prepend ha H13.live H13.pc (loaded ha H13 M) (op := i13) rfl (by change 51 ≤ 336;decide)
    E14 rfl rfl rfl (items := []) rfl (heightAt H13.sp (by decide))
  obtain ⟨H14,D14,K14⟩ := i13Write H13 E14
  obtain ⟨s15,E15⟩ : ∃ t, t = step i14 s14 := ⟨_,rfl⟩
  have F15 := prepend ha H14.live H14.pc (loaded ha H14 M) (op := i14) rfl (by change 57 ≤ 336;decide)
    E15 rfl rfl rfl (items := []) rfl (heightAt H14.sp (by decide))
  have flag14 : Cc.eval .a s14.flags = false := by
    rw [D14,K13 .r15 (by decide),K12 .r15 (by decide),R11_r15,K13 .r13 (by decide),K12 .r13 (by decide),K11 .r13 (by decide),K10 .r13 (by decide),K9 .r13 (by decide),R8_r13,above]
    simp only [addrVal countLt,addrVal sizeLt]
    simp <;> omega
  obtain ⟨H15,K15,_⟩ := jump14 ha H14 M E15 false flag14
  have done := rest s15 H15
    (by rw [K15,K14,K13 .rdi (by decide),K12 .rdi (by decide),K11 .rdi (by decide),K10 .rdi (by decide),K9 .rdi (by decide),K8 .rdi (by decide),R7_rdi])
    (by rw [K15,K14,K13 .rsi (by decide),K12 .rsi (by decide),K11 .rsi (by decide),K10 .rsi (by decide),K9 .rsi (by decide),K8 .rsi (by decide),R7_rsi])
    (by rw [K15,K14,K13 .r12 (by decide),K12 .r12 (by decide),K11 .r12 (by decide),R10_r12])
    (by rw [K15,K14,K13 .r13 (by decide),K12 .r13 (by decide),K11 .r13 (by decide),K10 .r13 (by decide),K9 .r13 (by decide),R8_r13])
    (by rw [K15,K14,K13 .r15 (by decide),K12 .r15 (by decide),R11_r15])
    (by rw [K15,K14,R13_r14])
  have run14 := F15 done
  have run13 := F14 run14
  have run12 := F13 run13
  have run11 := F12 run12
  have run10 := F11 run11
  have run9 := F10 run10
  have run8 := F9 run9
  have run7 := F8 run8
  have run6 := w7 run7
  have run5 := w6 run6
  have run4 := w5 run5
  have run3 := w4 run4
  have run2 := w3 run3
  have run1 := w2 run2
  have run0 := w1 run1
  exact run0

theorem startSum (ha : admitted e m a) (he : Entry m a)
    {tail : List Row} (rest : (W e m a) (.p2 0) tail) :
    (W e m a) (.p1) (startSumPath .amd ++ tail) := by
  intro s15 H15 R15_rdi R15_rsi R15_r12 R15_r13 R15_r15 R15_r14
  have M := untouched e a
  have hs := entrySaved ha he
  obtain ⟨s16,E16⟩ : ∃ t, t = step i15 s15 := ⟨_,rfl⟩
  have L15 : (s15.regs.get .rsi + 48) = addr (a.state+48) := by
    rw [R15_rsi] <;> simp [field,addr,BitVec.ofNat_add,BitVec.add_assoc] <;> rfl
  have A15 : fnAccessOf i15 s15 = [⟨false,addr (a.state+48),8⟩] := by
    simp [fnAccessOf,fnDataAccesses,dataAccesses,operandAccess,i15,Ea.addr,Ea.offset]
    simpa [addr,BitVec.add_assoc] using L15
  have Q15 : s15.mem.readSize .q (s15.regs.get .rsi + 48) = addr (a.slot.toNat) := by
    rw [L15,H15.memory,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (hs.grantSlot).fit,
      hs.slot] <;> rfl
  have F16 := prepend ha H15.live H15.pc (loaded ha H15 M) (op := i15) rfl (by change 61 ≤ 336;decide)
    E16 rfl rfl rfl A15 (heightAt H15.sp (by decide))
  obtain ⟨H16,U16,K16⟩ := i15Write H15 E16
  have R16_rcx : s16.regs.get .rcx = addr (a.slot.toNat) := by
    rw [U16,Q15]
  obtain ⟨s17,E17⟩ : ∃ t, t = step (i16 a.preset) s16 := ⟨_,rfl⟩
  have F17 := prepend ha H16.live H16.pc (loaded ha H16 M) (op := (i16 a.preset)) rfl (by change 65 ≤ 336;decide)
    E17 rfl rfl rfl (items := []) rfl (heightAt H16.sp (by decide))
  obtain ⟨H17,U17,K17⟩ := i16Write a.preset H16 E17
  have R17_rcx : s17.regs.get .rcx = addr (now a) := by
    rw [U17,R16_rcx,epochShift]
  obtain ⟨s18,E18⟩ : ∃ t, t = step i17 s17 := ⟨_,rfl⟩
  have F18 := prepend ha H17.live H17.pc (loaded ha H17 M) (op := i17) rfl (by change 67 ≤ 336;decide)
    E18 rfl rfl rfl (items := []) rfl (heightAt H17.sp (by decide))
  obtain ⟨H18,U18,K18⟩ := i17Write H17 E18
  have R18_rax : s18.regs.get .rax = addr (0) := by
    rw [U18] <;> rfl
  obtain ⟨s19,E19⟩ : ∃ t, t = step i18 s18 := ⟨_,rfl⟩
  have F19 := prepend ha H18.live H18.pc (loaded ha H18 M) (op := i18) rfl (by change 69 ≤ 336;decide)
    E19 rfl rfl rfl (items := []) rfl (heightAt H18.sp (by decide))
  obtain ⟨H19,U19,K19⟩ := i18Write H18 E19
  have R19_rdx : s19.regs.get .rdx = addr (0) := by
    rw [U19] <;> rfl
  obtain ⟨s20,E20⟩ : ∃ t, t = step i19 s19 := ⟨_,rfl⟩
  have F20 := prepend ha H19.live H19.pc (loaded ha H19 M) (op := i19) rfl (by change 72 ≤ 336;decide)
    E20 rfl rfl rfl (items := []) rfl (heightAt H19.sp (by decide))
  obtain ⟨H20,U20,K20⟩ := i19Write H19 E20
  have R20_r8 : s20.regs.get .r8 = addr (record a 0) := by
    rw [U20,K19 .r14 (by decide),K18 .r14 (by decide),K17 .r14 (by decide),K16 .r14 (by decide),R15_r14]
  have done := rest s20 H20
    (by rw [K20 .rdi (by decide),K19 .rdi (by decide),K18 .rdi (by decide),K17 .rdi (by decide),K16 .rdi (by decide),R15_rdi])
    (by rw [K20 .r12 (by decide),K19 .r12 (by decide),K18 .r12 (by decide),K17 .r12 (by decide),K16 .r12 (by decide),R15_r12])
    (by rw [K20 .r13 (by decide),K19 .r13 (by decide),K18 .r13 (by decide),K17 .r13 (by decide),K16 .r13 (by decide),R15_r13])
    (by rw [K20 .r15 (by decide),K19 .r15 (by decide),K18 .r15 (by decide),K17 .r15 (by decide),K16 .r15 (by decide),R15_r15])
    (by rw [K20 .r14 (by decide),K19 .r14 (by decide),K18 .r14 (by decide),K17 .r14 (by decide),K16 .r14 (by decide),R15_r14])
    (by rw [K20 .rcx (by decide),K19 .rcx (by decide),K18 .rcx (by decide),R17_rcx])
    (by rw [K20 .rdx (by decide),R19_rdx])
    (by rw [K20 .rax (by decide),K19 .rax (by decide),R18_rax] <;> rfl)
    (by rw [R20_r8])
  have run19 := F20 done
  have run18 := F19 run19
  have run17 := F18 run18
  have run16 := F17 run17
  have run15 := F16 run16
  exact run15

theorem scan (ha : admitted e m a) (he : Entry m a) {i : Nat}
    (h0 : i < a.size)
    {tail : List Row} (rest : (W e m a) (.p3 i) tail) :
    (W e m a) (.p2 i) (scanPath i .amd ++ tail) := by
  intro s20 H20 R20_rdi R20_r12 R20_r13 R20_r15 R20_r14 R20_rcx R20_rdx R20_rax R20_r8
  have M := untouched e a
  have hs := entrySaved ha he
  have countLt := he.bounds.1
  have sizeLt := he.bounds.2.1
  obtain ⟨s21,E21⟩ : ∃ t, t = step i20 s20 := ⟨_,rfl⟩
  have F21 := prepend ha H20.live H20.pc (loaded ha H20 M) (op := i20) rfl (by change 75 ≤ 336;decide)
    E21 rfl rfl rfl (items := []) rfl (heightAt H20.sp (by decide))
  obtain ⟨H21,D21,K21⟩ := i20Write H20 E21
  obtain ⟨s22,E22⟩ : ∃ t, t = step i21 s21 := ⟨_,rfl⟩
  have F22 := prepend ha H21.live H21.pc (loaded ha H21 M) (op := i21) rfl (by change 77 ≤ 336;decide)
    E22 rfl rfl rfl (items := []) rfl (heightAt H21.sp (by decide))
  have flag21 : Cc.eval .ae s21.flags = false := by
    rw [D21,R20_rdx,R20_r15,atLeast]
    simp only [addrVal countLt,addrVal sizeLt,addrVal (by omega : i < 2^64)]
    simp <;> omega
  obtain ⟨H22,K22,_⟩ := jump21 ha H21 M E22 false flag21
  have done := rest s22 H22
    (by rw [K22,K21,R20_rdi])
    (by rw [K22,K21,R20_r12])
    (by rw [K22,K21,R20_r13])
    (by rw [K22,K21,R20_r15])
    (by rw [K22,K21,R20_r14])
    (by rw [K22,K21,R20_rcx])
    (by rw [K22,K21,R20_rdx])
    (by rw [K22,K21,R20_rax])
    (by rw [K22,K21,R20_r8])
  have run21 := F22 done
  have run20 := F21 run21
  exact run20

theorem scanned (ha : admitted e m a) (he : Entry m a)
    (_h0 : prefixSum a a.size < 2^64)
    {tail : List Row} (rest : (W e m a) (.p6) tail) :
    (W e m a) (.p2 a.size) (scannedPath .amd ++ tail) := by
  intro s20 H20 R20_rdi R20_r12 R20_r13 R20_r15 R20_r14 R20_rcx R20_rdx R20_rax R20_r8
  have M := untouched e a
  have hs := entrySaved ha he
  have countLt := he.bounds.1
  have sizeLt := he.bounds.2.1
  obtain ⟨s21,E21⟩ : ∃ t, t = step i20 s20 := ⟨_,rfl⟩
  have F21 := prepend ha H20.live H20.pc (loaded ha H20 M) (op := i20) rfl (by change 75 ≤ 336;decide)
    E21 rfl rfl rfl (items := []) rfl (heightAt H20.sp (by decide))
  obtain ⟨H21,D21,K21⟩ := i20Write H20 E21
  obtain ⟨s22,E22⟩ : ∃ t, t = step i21 s21 := ⟨_,rfl⟩
  have F22 := prepend ha H21.live H21.pc (loaded ha H21 M) (op := i21) rfl (by change 77 ≤ 336;decide)
    E22 rfl rfl rfl (items := []) rfl (heightAt H21.sp (by decide))
  have flag21 : Cc.eval .ae s21.flags = true := by
    rw [D21,R20_rdx,R20_r15,atLeast]
    simp only [addrVal countLt,addrVal sizeLt]
    simp <;> omega
  obtain ⟨H22,K22,_⟩ := jump21 ha H21 M E22 true flag21
  have done := rest s22 H22
    (by rw [K22,K21,R20_rdi])
    (by rw [K22,K21,R20_r12])
    (by rw [K22,K21,R20_r13])
    (by rw [K22,K21,R20_r15])
    (by rw [K22,K21,R20_r14])
    (by rw [K22,K21,R20_rcx])
    (by rw [K22,K21,R20_rax])
  have run21 := F22 done
  have run20 := F21 run21
  exact run20

theorem checkFuture (ha : admitted e m a) (he : Entry m a) {i : Nat}
    (h0 : i < a.size) (h1 : now a < act a i)
    {tail : List Row} (rest : (W e m a) (.p4 i) tail) :
    (W e m a) (.p3 i) (checkFuturePath i .amd ++ tail) := by
  intro s22 H22 R22_rdi R22_r12 R22_r13 R22_r15 R22_r14 R22_rcx R22_rdx R22_rax R22_r8
  have M := untouched e a
  have hs := entrySaved ha he
  have value : addr (mark a i) = 0 := by
    have hLive : live a i = false := by
      rw [Bool.eq_false_iff]; intro hl; have := (live_eq a i).mp hl;omega
    rw [mark,hLive]; rfl
  obtain ⟨s23,E23⟩ : ∃ t, t = step i22 s22 := ⟨_,rfl⟩
  have F23 := prepend ha H22.live H22.pc (loaded ha H22 M) (op := i22) rfl (by change 80 ≤ 336;decide)
    E23 rfl rfl rfl (items := []) rfl (heightAt H22.sp (by decide))
  obtain ⟨H23,U23,K23⟩ := i22Write H22 E23
  have R23_r9 : s23.regs.get .r9 = addr (0) := by
    rw [U23] <;> rfl
  obtain ⟨s24,E24⟩ : ∃ t, t = step i23 s23 := ⟨_,rfl⟩
  have L23 : (s23.regs.get .r8 + 104) = addr (record a i+104) := by
    rw [K23 .r8 (by decide),R22_r8] <;> simp [field,addr,BitVec.ofNat_add,BitVec.add_assoc] <;> rfl
  have A23 : fnAccessOf i23 s23 = [⟨false,addr (record a i+104),8⟩] := by
    simp [fnAccessOf,fnDataAccesses,dataAccesses,operandAccess,i23,Ea.addr,Ea.offset]
    simpa [addr,BitVec.add_assoc] using L23
  have Q23 : s23.mem.readSize .q (s23.regs.get .r8 + 104) = addr (act a i) := by
    rw [L23,H23.memory,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (hs.grantActivation h0).fit,
      M.validator hs h0 (p := 104) (by decide),hs.activation i h0] <;> rfl
  have F24 := prepend ha H23.live H23.pc (loaded ha H23 M) (op := i23) rfl (by change 84 ≤ 336;decide)
    E24 rfl rfl rfl A23 (heightAt H23.sp (by decide))
  obtain ⟨H24,D24,K24⟩ := i23Write H23 E24
  obtain ⟨s25,E25⟩ : ∃ t, t = step i24 s24 := ⟨_,rfl⟩
  have F25 := prepend ha H24.live H24.pc (loaded ha H24 M) (op := i24) rfl (by change 86 ≤ 336;decide)
    E25 rfl rfl rfl (items := []) rfl (heightAt H24.sp (by decide))
  have flag24 : Cc.eval .a s24.flags = true := by
    rw [D24,Q23,K23 .rcx (by decide),R22_rcx,above]
    simp only [addrVal (UInt64.toNat_lt _)]
    simp <;> omega
  obtain ⟨H25,K25,_⟩ := jump24 ha H24 M E25 true flag24
  have done := rest s25 H25
    (by rw [K25,K24,K23 .rdi (by decide),R22_rdi])
    (by rw [K25,K24,K23 .r12 (by decide),R22_r12])
    (by rw [K25,K24,K23 .r13 (by decide),R22_r13])
    (by rw [K25,K24,K23 .r15 (by decide),R22_r15])
    (by rw [K25,K24,K23 .r14 (by decide),R22_r14])
    (by rw [K25,K24,K23 .rcx (by decide),R22_rcx])
    (by rw [K25,K24,K23 .rdx (by decide),R22_rdx])
    (by rw [K25,K24,K23 .rax (by decide),R22_rax])
    (by rw [K25,K24,K23 .r8 (by decide),R22_r8])
    (by rw [K25,K24,R23_r9,value] <;> rfl)
  have run24 := F25 done
  have run23 := F24 run24
  have run22 := F23 run23
  exact run22

theorem checkExited (ha : admitted e m a) (he : Entry m a) {i : Nat}
    (h0 : i < a.size) (h1 : act a i ≤ now a) (h2 : stop a i ≤ now a)
    {tail : List Row} (rest : (W e m a) (.p4 i) tail) :
    (W e m a) (.p3 i) (checkExitedPath i .amd ++ tail) := by
  intro s22 H22 R22_rdi R22_r12 R22_r13 R22_r15 R22_r14 R22_rcx R22_rdx R22_rax R22_r8
  have M := untouched e a
  have hs := entrySaved ha he
  have value : addr (mark a i) = 0 := by
    have hLive : live a i = false := by
      rw [Bool.eq_false_iff]; intro hl; have := (live_eq a i).mp hl;omega
    rw [mark,hLive]; rfl
  obtain ⟨s23,E23⟩ : ∃ t, t = step i22 s22 := ⟨_,rfl⟩
  have F23 := prepend ha H22.live H22.pc (loaded ha H22 M) (op := i22) rfl (by change 80 ≤ 336;decide)
    E23 rfl rfl rfl (items := []) rfl (heightAt H22.sp (by decide))
  obtain ⟨H23,U23,K23⟩ := i22Write H22 E23
  have R23_r9 : s23.regs.get .r9 = addr (0) := by
    rw [U23] <;> rfl
  obtain ⟨s24,E24⟩ : ∃ t, t = step i23 s23 := ⟨_,rfl⟩
  have L23 : (s23.regs.get .r8 + 104) = addr (record a i+104) := by
    rw [K23 .r8 (by decide),R22_r8] <;> simp [field,addr,BitVec.ofNat_add,BitVec.add_assoc] <;> rfl
  have A23 : fnAccessOf i23 s23 = [⟨false,addr (record a i+104),8⟩] := by
    simp [fnAccessOf,fnDataAccesses,dataAccesses,operandAccess,i23,Ea.addr,Ea.offset]
    simpa [addr,BitVec.add_assoc] using L23
  have Q23 : s23.mem.readSize .q (s23.regs.get .r8 + 104) = addr (act a i) := by
    rw [L23,H23.memory,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (hs.grantActivation h0).fit,
      M.validator hs h0 (p := 104) (by decide),hs.activation i h0] <;> rfl
  have F24 := prepend ha H23.live H23.pc (loaded ha H23 M) (op := i23) rfl (by change 84 ≤ 336;decide)
    E24 rfl rfl rfl A23 (heightAt H23.sp (by decide))
  obtain ⟨H24,D24,K24⟩ := i23Write H23 E24
  obtain ⟨s25,E25⟩ : ∃ t, t = step i24 s24 := ⟨_,rfl⟩
  have F25 := prepend ha H24.live H24.pc (loaded ha H24 M) (op := i24) rfl (by change 86 ≤ 336;decide)
    E25 rfl rfl rfl (items := []) rfl (heightAt H24.sp (by decide))
  have flag24 : Cc.eval .a s24.flags = false := by
    rw [D24,Q23,K23 .rcx (by decide),R22_rcx,above]
    simp only [addrVal (UInt64.toNat_lt _)]
    simp <;> omega
  obtain ⟨H25,K25,_⟩ := jump24 ha H24 M E25 false flag24
  obtain ⟨s26,E26⟩ : ∃ t, t = step i25 s25 := ⟨_,rfl⟩
  have L25 : (s25.regs.get .r8 + 112) = addr (record a i+112) := by
    rw [K25,K24,K23 .r8 (by decide),R22_r8] <;> simp [field,addr,BitVec.ofNat_add,BitVec.add_assoc] <;> rfl
  have A25 : fnAccessOf i25 s25 = [⟨false,addr (record a i+112),8⟩] := by
    simp [fnAccessOf,fnDataAccesses,dataAccesses,operandAccess,i25,Ea.addr,Ea.offset]
    simpa [addr,BitVec.add_assoc] using L25
  have Q25 : s25.mem.readSize .q (s25.regs.get .r8 + 112) = addr (stop a i) := by
    rw [L25,H25.memory,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (hs.grantExiting h0).fit,
      M.validator hs h0 (p := 112) (by decide),hs.exiting i h0] <;> rfl
  have F26 := prepend ha H25.live H25.pc (loaded ha H25 M) (op := i25) rfl (by change 90 ≤ 336;decide)
    E26 rfl rfl rfl A25 (heightAt H25.sp (by decide))
  obtain ⟨H26,D26,K26⟩ := i25Write H25 E26
  obtain ⟨s27,E27⟩ : ∃ t, t = step i26 s26 := ⟨_,rfl⟩
  have F27 := prepend ha H26.live H26.pc (loaded ha H26 M) (op := i26) rfl (by change 92 ≤ 336;decide)
    E27 rfl rfl rfl (items := []) rfl (heightAt H26.sp (by decide))
  have flag26 : Cc.eval .be s26.flags = true := by
    rw [D26,Q25,K25,K24,K23 .rcx (by decide),R22_rcx,atMost]
    simp only [addrVal (UInt64.toNat_lt _)]
    simp <;> omega
  obtain ⟨H27,K27,_⟩ := jump26 ha H26 M E27 true flag26
  have done := rest s27 H27
    (by rw [K27,K26,K25,K24,K23 .rdi (by decide),R22_rdi])
    (by rw [K27,K26,K25,K24,K23 .r12 (by decide),R22_r12])
    (by rw [K27,K26,K25,K24,K23 .r13 (by decide),R22_r13])
    (by rw [K27,K26,K25,K24,K23 .r15 (by decide),R22_r15])
    (by rw [K27,K26,K25,K24,K23 .r14 (by decide),R22_r14])
    (by rw [K27,K26,K25,K24,K23 .rcx (by decide),R22_rcx])
    (by rw [K27,K26,K25,K24,K23 .rdx (by decide),R22_rdx])
    (by rw [K27,K26,K25,K24,K23 .rax (by decide),R22_rax])
    (by rw [K27,K26,K25,K24,K23 .r8 (by decide),R22_r8])
    (by rw [K27,K26,K25,K24,R23_r9,value] <;> rfl)
  have run26 := F27 done
  have run25 := F26 run26
  have run24 := F25 run25
  have run23 := F24 run24
  have run22 := F23 run23
  exact run22

theorem checkSlashed (ha : admitted e m a) (he : Entry m a) {i : Nat}
    (h0 : i < a.size) (h1 : act a i ≤ now a) (h2 : now a < stop a i) (h3 : slash a i ≠ 0)
    {tail : List Row} (rest : (W e m a) (.p4 i) tail) :
    (W e m a) (.p3 i) (checkSlashedPath i .amd ++ tail) := by
  intro s22 H22 R22_rdi R22_r12 R22_r13 R22_r15 R22_r14 R22_rcx R22_rdx R22_rax R22_r8
  have M := untouched e a
  have hs := entrySaved ha he
  have value : addr (mark a i) = 0 := by
    have hLive : live a i = false := by
      rw [Bool.eq_false_iff]; intro hl; have := (live_eq a i).mp hl;omega
    rw [mark,hLive]; rfl
  obtain ⟨s23,E23⟩ : ∃ t, t = step i22 s22 := ⟨_,rfl⟩
  have F23 := prepend ha H22.live H22.pc (loaded ha H22 M) (op := i22) rfl (by change 80 ≤ 336;decide)
    E23 rfl rfl rfl (items := []) rfl (heightAt H22.sp (by decide))
  obtain ⟨H23,U23,K23⟩ := i22Write H22 E23
  have R23_r9 : s23.regs.get .r9 = addr (0) := by
    rw [U23] <;> rfl
  obtain ⟨s24,E24⟩ : ∃ t, t = step i23 s23 := ⟨_,rfl⟩
  have L23 : (s23.regs.get .r8 + 104) = addr (record a i+104) := by
    rw [K23 .r8 (by decide),R22_r8] <;> simp [field,addr,BitVec.ofNat_add,BitVec.add_assoc] <;> rfl
  have A23 : fnAccessOf i23 s23 = [⟨false,addr (record a i+104),8⟩] := by
    simp [fnAccessOf,fnDataAccesses,dataAccesses,operandAccess,i23,Ea.addr,Ea.offset]
    simpa [addr,BitVec.add_assoc] using L23
  have Q23 : s23.mem.readSize .q (s23.regs.get .r8 + 104) = addr (act a i) := by
    rw [L23,H23.memory,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (hs.grantActivation h0).fit,
      M.validator hs h0 (p := 104) (by decide),hs.activation i h0] <;> rfl
  have F24 := prepend ha H23.live H23.pc (loaded ha H23 M) (op := i23) rfl (by change 84 ≤ 336;decide)
    E24 rfl rfl rfl A23 (heightAt H23.sp (by decide))
  obtain ⟨H24,D24,K24⟩ := i23Write H23 E24
  obtain ⟨s25,E25⟩ : ∃ t, t = step i24 s24 := ⟨_,rfl⟩
  have F25 := prepend ha H24.live H24.pc (loaded ha H24 M) (op := i24) rfl (by change 86 ≤ 336;decide)
    E25 rfl rfl rfl (items := []) rfl (heightAt H24.sp (by decide))
  have flag24 : Cc.eval .a s24.flags = false := by
    rw [D24,Q23,K23 .rcx (by decide),R22_rcx,above]
    simp only [addrVal (UInt64.toNat_lt _)]
    simp <;> omega
  obtain ⟨H25,K25,_⟩ := jump24 ha H24 M E25 false flag24
  obtain ⟨s26,E26⟩ : ∃ t, t = step i25 s25 := ⟨_,rfl⟩
  have L25 : (s25.regs.get .r8 + 112) = addr (record a i+112) := by
    rw [K25,K24,K23 .r8 (by decide),R22_r8] <;> simp [field,addr,BitVec.ofNat_add,BitVec.add_assoc] <;> rfl
  have A25 : fnAccessOf i25 s25 = [⟨false,addr (record a i+112),8⟩] := by
    simp [fnAccessOf,fnDataAccesses,dataAccesses,operandAccess,i25,Ea.addr,Ea.offset]
    simpa [addr,BitVec.add_assoc] using L25
  have Q25 : s25.mem.readSize .q (s25.regs.get .r8 + 112) = addr (stop a i) := by
    rw [L25,H25.memory,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (hs.grantExiting h0).fit,
      M.validator hs h0 (p := 112) (by decide),hs.exiting i h0] <;> rfl
  have F26 := prepend ha H25.live H25.pc (loaded ha H25 M) (op := i25) rfl (by change 90 ≤ 336;decide)
    E26 rfl rfl rfl A25 (heightAt H25.sp (by decide))
  obtain ⟨H26,D26,K26⟩ := i25Write H25 E26
  obtain ⟨s27,E27⟩ : ∃ t, t = step i26 s26 := ⟨_,rfl⟩
  have F27 := prepend ha H26.live H26.pc (loaded ha H26 M) (op := i26) rfl (by change 92 ≤ 336;decide)
    E27 rfl rfl rfl (items := []) rfl (heightAt H26.sp (by decide))
  have flag26 : Cc.eval .be s26.flags = false := by
    rw [D26,Q25,K25,K24,K23 .rcx (by decide),R22_rcx,atMost]
    simp only [addrVal (UInt64.toNat_lt _)]
    simp <;> omega
  obtain ⟨H27,K27,_⟩ := jump26 ha H26 M E27 false flag26
  obtain ⟨s28,E28⟩ : ∃ t, t = step i27 s27 := ⟨_,rfl⟩
  have L27 : (s27.regs.get .r8 + 88) = addr (record a i+88) := by
    rw [K27,K26,K25,K24,K23 .r8 (by decide),R22_r8] <;> simp [field,addr,BitVec.ofNat_add,BitVec.add_assoc] <;> rfl
  have A27 : fnAccessOf i27 s27 = [⟨false,addr (record a i+88),1⟩] := by
    simp [fnAccessOf,fnDataAccesses,dataAccesses,operandAccess,i27,Ea.addr,Ea.offset]
    simpa [addr,BitVec.add_assoc] using L27
  have F28 := prepend ha H27.live H27.pc (loaded ha H27 M) (op := i27) rfl (by change 97 ≤ 336;decide)
    E28 rfl rfl rfl A27 (heightAt H27.sp (by decide))
  obtain ⟨H28,D28,K28⟩ := i27Write H27 E28
  obtain ⟨s29,E29⟩ : ∃ t, t = step i28 s28 := ⟨_,rfl⟩
  have F29 := prepend ha H28.live H28.pc (loaded ha H28 M) (op := i28) rfl (by change 99 ≤ 336;decide)
    E29 rfl rfl rfl (items := []) rfl (heightAt H28.sp (by decide))
  have flag28 : Cc.eval .ne s28.flags = true := by
    rw [D28,L27,byteNonzero,H27.memory,M.byte hs h0]
    simp [h3]
  obtain ⟨H29,K29,_⟩ := jump28 ha H28 M E29 true flag28
  have done := rest s29 H29
    (by rw [K29,K28,K27,K26,K25,K24,K23 .rdi (by decide),R22_rdi])
    (by rw [K29,K28,K27,K26,K25,K24,K23 .r12 (by decide),R22_r12])
    (by rw [K29,K28,K27,K26,K25,K24,K23 .r13 (by decide),R22_r13])
    (by rw [K29,K28,K27,K26,K25,K24,K23 .r15 (by decide),R22_r15])
    (by rw [K29,K28,K27,K26,K25,K24,K23 .r14 (by decide),R22_r14])
    (by rw [K29,K28,K27,K26,K25,K24,K23 .rcx (by decide),R22_rcx])
    (by rw [K29,K28,K27,K26,K25,K24,K23 .rdx (by decide),R22_rdx])
    (by rw [K29,K28,K27,K26,K25,K24,K23 .rax (by decide),R22_rax])
    (by rw [K29,K28,K27,K26,K25,K24,K23 .r8 (by decide),R22_r8])
    (by rw [K29,K28,K27,K26,K25,K24,R23_r9,value] <;> rfl)
  have run28 := F29 done
  have run27 := F28 run28
  have run26 := F27 run27
  have run25 := F26 run26
  have run24 := F25 run25
  have run23 := F24 run24
  have run22 := F23 run23
  exact run22

theorem checkActive (ha : admitted e m a) (he : Entry m a) {i : Nat}
    (h0 : i < a.size) (h1 : act a i ≤ now a) (h2 : now a < stop a i) (h3 : slash a i = 0)
    {tail : List Row} (rest : (W e m a) (.p4 i) tail) :
    (W e m a) (.p3 i) (checkActivePath i .amd ++ tail) := by
  intro s22 H22 R22_rdi R22_r12 R22_r13 R22_r15 R22_r14 R22_rcx R22_rdx R22_rax R22_r8
  have M := untouched e a
  have hs := entrySaved ha he
  have value : addr (mark a i) = 1 := by
    have hLive : live a i = true := by
      exact (live_eq a i).mpr ⟨h1,h2,h3⟩
    rw [mark,hLive]; rfl
  obtain ⟨s23,E23⟩ : ∃ t, t = step i22 s22 := ⟨_,rfl⟩
  have F23 := prepend ha H22.live H22.pc (loaded ha H22 M) (op := i22) rfl (by change 80 ≤ 336;decide)
    E23 rfl rfl rfl (items := []) rfl (heightAt H22.sp (by decide))
  obtain ⟨H23,U23,K23⟩ := i22Write H22 E23
  have R23_r9 : s23.regs.get .r9 = addr (0) := by
    rw [U23] <;> rfl
  obtain ⟨s24,E24⟩ : ∃ t, t = step i23 s23 := ⟨_,rfl⟩
  have L23 : (s23.regs.get .r8 + 104) = addr (record a i+104) := by
    rw [K23 .r8 (by decide),R22_r8] <;> simp [field,addr,BitVec.ofNat_add,BitVec.add_assoc] <;> rfl
  have A23 : fnAccessOf i23 s23 = [⟨false,addr (record a i+104),8⟩] := by
    simp [fnAccessOf,fnDataAccesses,dataAccesses,operandAccess,i23,Ea.addr,Ea.offset]
    simpa [addr,BitVec.add_assoc] using L23
  have Q23 : s23.mem.readSize .q (s23.regs.get .r8 + 104) = addr (act a i) := by
    rw [L23,H23.memory,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (hs.grantActivation h0).fit,
      M.validator hs h0 (p := 104) (by decide),hs.activation i h0] <;> rfl
  have F24 := prepend ha H23.live H23.pc (loaded ha H23 M) (op := i23) rfl (by change 84 ≤ 336;decide)
    E24 rfl rfl rfl A23 (heightAt H23.sp (by decide))
  obtain ⟨H24,D24,K24⟩ := i23Write H23 E24
  obtain ⟨s25,E25⟩ : ∃ t, t = step i24 s24 := ⟨_,rfl⟩
  have F25 := prepend ha H24.live H24.pc (loaded ha H24 M) (op := i24) rfl (by change 86 ≤ 336;decide)
    E25 rfl rfl rfl (items := []) rfl (heightAt H24.sp (by decide))
  have flag24 : Cc.eval .a s24.flags = false := by
    rw [D24,Q23,K23 .rcx (by decide),R22_rcx,above]
    simp only [addrVal (UInt64.toNat_lt _)]
    simp <;> omega
  obtain ⟨H25,K25,_⟩ := jump24 ha H24 M E25 false flag24
  obtain ⟨s26,E26⟩ : ∃ t, t = step i25 s25 := ⟨_,rfl⟩
  have L25 : (s25.regs.get .r8 + 112) = addr (record a i+112) := by
    rw [K25,K24,K23 .r8 (by decide),R22_r8] <;> simp [field,addr,BitVec.ofNat_add,BitVec.add_assoc] <;> rfl
  have A25 : fnAccessOf i25 s25 = [⟨false,addr (record a i+112),8⟩] := by
    simp [fnAccessOf,fnDataAccesses,dataAccesses,operandAccess,i25,Ea.addr,Ea.offset]
    simpa [addr,BitVec.add_assoc] using L25
  have Q25 : s25.mem.readSize .q (s25.regs.get .r8 + 112) = addr (stop a i) := by
    rw [L25,H25.memory,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (hs.grantExiting h0).fit,
      M.validator hs h0 (p := 112) (by decide),hs.exiting i h0] <;> rfl
  have F26 := prepend ha H25.live H25.pc (loaded ha H25 M) (op := i25) rfl (by change 90 ≤ 336;decide)
    E26 rfl rfl rfl A25 (heightAt H25.sp (by decide))
  obtain ⟨H26,D26,K26⟩ := i25Write H25 E26
  obtain ⟨s27,E27⟩ : ∃ t, t = step i26 s26 := ⟨_,rfl⟩
  have F27 := prepend ha H26.live H26.pc (loaded ha H26 M) (op := i26) rfl (by change 92 ≤ 336;decide)
    E27 rfl rfl rfl (items := []) rfl (heightAt H26.sp (by decide))
  have flag26 : Cc.eval .be s26.flags = false := by
    rw [D26,Q25,K25,K24,K23 .rcx (by decide),R22_rcx,atMost]
    simp only [addrVal (UInt64.toNat_lt _)]
    simp <;> omega
  obtain ⟨H27,K27,_⟩ := jump26 ha H26 M E27 false flag26
  obtain ⟨s28,E28⟩ : ∃ t, t = step i27 s27 := ⟨_,rfl⟩
  have L27 : (s27.regs.get .r8 + 88) = addr (record a i+88) := by
    rw [K27,K26,K25,K24,K23 .r8 (by decide),R22_r8] <;> simp [field,addr,BitVec.ofNat_add,BitVec.add_assoc] <;> rfl
  have A27 : fnAccessOf i27 s27 = [⟨false,addr (record a i+88),1⟩] := by
    simp [fnAccessOf,fnDataAccesses,dataAccesses,operandAccess,i27,Ea.addr,Ea.offset]
    simpa [addr,BitVec.add_assoc] using L27
  have F28 := prepend ha H27.live H27.pc (loaded ha H27 M) (op := i27) rfl (by change 97 ≤ 336;decide)
    E28 rfl rfl rfl A27 (heightAt H27.sp (by decide))
  obtain ⟨H28,D28,K28⟩ := i27Write H27 E28
  obtain ⟨s29,E29⟩ : ∃ t, t = step i28 s28 := ⟨_,rfl⟩
  have F29 := prepend ha H28.live H28.pc (loaded ha H28 M) (op := i28) rfl (by change 99 ≤ 336;decide)
    E29 rfl rfl rfl (items := []) rfl (heightAt H28.sp (by decide))
  have flag28 : Cc.eval .ne s28.flags = false := by
    rw [D28,L27,byteNonzero,H27.memory,M.byte hs h0]
    simp [h3]
  obtain ⟨H29,K29,_⟩ := jump28 ha H28 M E29 false flag28
  obtain ⟨s30,E30⟩ : ∃ t, t = step i29 s29 := ⟨_,rfl⟩
  have F30 := prepend ha H29.live H29.pc (loaded ha H29 M) (op := i29) rfl (by change 106 ≤ 336;decide)
    E30 rfl rfl rfl (items := []) rfl (heightAt H29.sp (by decide))
  obtain ⟨H30,U30,K30⟩ := i29Write H29 E30
  have R30_r9 : s30.regs.get .r9 = addr (1) := by
    rw [U30] <;> rfl
  have done := rest s30 H30
    (by rw [K30 .rdi (by decide),K29,K28,K27,K26,K25,K24,K23 .rdi (by decide),R22_rdi])
    (by rw [K30 .r12 (by decide),K29,K28,K27,K26,K25,K24,K23 .r12 (by decide),R22_r12])
    (by rw [K30 .r13 (by decide),K29,K28,K27,K26,K25,K24,K23 .r13 (by decide),R22_r13])
    (by rw [K30 .r15 (by decide),K29,K28,K27,K26,K25,K24,K23 .r15 (by decide),R22_r15])
    (by rw [K30 .r14 (by decide),K29,K28,K27,K26,K25,K24,K23 .r14 (by decide),R22_r14])
    (by rw [K30 .rcx (by decide),K29,K28,K27,K26,K25,K24,K23 .rcx (by decide),R22_rcx])
    (by rw [K30 .rdx (by decide),K29,K28,K27,K26,K25,K24,K23 .rdx (by decide),R22_rdx])
    (by rw [K30 .rax (by decide),K29,K28,K27,K26,K25,K24,K23 .rax (by decide),R22_rax])
    (by rw [K30 .r8 (by decide),K29,K28,K27,K26,K25,K24,K23 .r8 (by decide),R22_r8])
    (by rw [R30_r9,value] <;> rfl)
  have run29 := F30 done
  have run28 := F29 run29
  have run27 := F28 run28
  have run26 := F27 run27
  have run25 := F26 run26
  have run24 := F25 run25
  have run23 := F24 run24
  have run22 := F23 run23
  exact run22

theorem tagFuture (ha : admitted e m a) (he : Entry m a) {i : Nat}
    (h0 : i < a.size) (h1 : now a < act a i)
    {tail : List Row} (rest : (W e m a) (.p11 i) tail) :
    (W e m a) (.p10 i) (tagFuturePath i .amd ++ tail) := by
  intro s49 mem H49 M X R49_rdi R49_r12 R49_r13 R49_r15 R49_r14 R49_rcx R49_rdx R49_rsi
  have hs := entrySaved ha he
  have value : addr (mark a i) = 0 := by
    have hLive : live a i = false := by
      rw [Bool.eq_false_iff]; intro hl; have := (live_eq a i).mp hl;omega
    rw [mark,hLive]; rfl
  obtain ⟨s50,E50⟩ : ∃ t, t = step i49 s49 := ⟨_,rfl⟩
  have F50 := prepend ha H49.live H49.pc (loaded ha H49 M) (op := i49) rfl (by change 179 ≤ 336;decide)
    E50 rfl rfl rfl (items := []) rfl (heightAt H49.sp (by decide))
  obtain ⟨H50,U50,K50⟩ := i49Write H49 E50
  have R50_r9 : s50.regs.get .r9 = addr (0) := by
    rw [U50] <;> rfl
  obtain ⟨s51,E51⟩ : ∃ t, t = step i50 s50 := ⟨_,rfl⟩
  have L50 : (s50.regs.get .r14 + 104) = addr (record a i+104) := by
    rw [K50 .r14 (by decide),R49_r14] <;> simp [field,addr,BitVec.ofNat_add,BitVec.add_assoc] <;> rfl
  have A50 : fnAccessOf i50 s50 = [⟨false,addr (record a i+104),8⟩] := by
    simp [fnAccessOf,fnDataAccesses,dataAccesses,operandAccess,i50,Ea.addr,Ea.offset]
    simpa [addr,BitVec.add_assoc] using L50
  have Q50 : s50.mem.readSize .q (s50.regs.get .r14 + 104) = addr (act a i) := by
    rw [L50,H50.memory,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (hs.grantActivation h0).fit,
      M.validator hs h0 (p := 104) (by decide),hs.activation i h0] <;> rfl
  have F51 := prepend ha H50.live H50.pc (loaded ha H50 M) (op := i50) rfl (by change 183 ≤ 336;decide)
    E51 rfl rfl rfl A50 (heightAt H50.sp (by decide))
  obtain ⟨H51,D51,K51⟩ := i50Write H50 E51
  obtain ⟨s52,E52⟩ : ∃ t, t = step i51 s51 := ⟨_,rfl⟩
  have F52 := prepend ha H51.live H51.pc (loaded ha H51 M) (op := i51) rfl (by change 185 ≤ 336;decide)
    E52 rfl rfl rfl (items := []) rfl (heightAt H51.sp (by decide))
  have flag51 : Cc.eval .a s51.flags = true := by
    rw [D51,Q50,K50 .rcx (by decide),R49_rcx,above]
    simp only [addrVal (UInt64.toNat_lt _)]
    simp <;> omega
  obtain ⟨H52,K52,_⟩ := jump51 ha H51 M E52 true flag51
  have done := rest s52 mem H52 M X
    (by rw [K52,K51,K50 .rdi (by decide),R49_rdi])
    (by rw [K52,K51,K50 .r12 (by decide),R49_r12])
    (by rw [K52,K51,K50 .r13 (by decide),R49_r13])
    (by rw [K52,K51,K50 .r15 (by decide),R49_r15])
    (by rw [K52,K51,K50 .r14 (by decide),R49_r14])
    (by rw [K52,K51,K50 .rcx (by decide),R49_rcx])
    (by rw [K52,K51,R50_r9,value] <;> rfl)
    (by rw [K52,K51,K50 .rdx (by decide),R49_rdx])
    (by rw [K52,K51,K50 .rsi (by decide),R49_rsi])
  have run51 := F52 done
  have run50 := F51 run51
  have run49 := F50 run50
  exact run49

theorem tagExited (ha : admitted e m a) (he : Entry m a) {i : Nat}
    (h0 : i < a.size) (h1 : act a i ≤ now a) (h2 : stop a i ≤ now a)
    {tail : List Row} (rest : (W e m a) (.p11 i) tail) :
    (W e m a) (.p10 i) (tagExitedPath i .amd ++ tail) := by
  intro s49 mem H49 M X R49_rdi R49_r12 R49_r13 R49_r15 R49_r14 R49_rcx R49_rdx R49_rsi
  have hs := entrySaved ha he
  have value : addr (mark a i) = 0 := by
    have hLive : live a i = false := by
      rw [Bool.eq_false_iff]; intro hl; have := (live_eq a i).mp hl;omega
    rw [mark,hLive]; rfl
  obtain ⟨s50,E50⟩ : ∃ t, t = step i49 s49 := ⟨_,rfl⟩
  have F50 := prepend ha H49.live H49.pc (loaded ha H49 M) (op := i49) rfl (by change 179 ≤ 336;decide)
    E50 rfl rfl rfl (items := []) rfl (heightAt H49.sp (by decide))
  obtain ⟨H50,U50,K50⟩ := i49Write H49 E50
  have R50_r9 : s50.regs.get .r9 = addr (0) := by
    rw [U50] <;> rfl
  obtain ⟨s51,E51⟩ : ∃ t, t = step i50 s50 := ⟨_,rfl⟩
  have L50 : (s50.regs.get .r14 + 104) = addr (record a i+104) := by
    rw [K50 .r14 (by decide),R49_r14] <;> simp [field,addr,BitVec.ofNat_add,BitVec.add_assoc] <;> rfl
  have A50 : fnAccessOf i50 s50 = [⟨false,addr (record a i+104),8⟩] := by
    simp [fnAccessOf,fnDataAccesses,dataAccesses,operandAccess,i50,Ea.addr,Ea.offset]
    simpa [addr,BitVec.add_assoc] using L50
  have Q50 : s50.mem.readSize .q (s50.regs.get .r14 + 104) = addr (act a i) := by
    rw [L50,H50.memory,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (hs.grantActivation h0).fit,
      M.validator hs h0 (p := 104) (by decide),hs.activation i h0] <;> rfl
  have F51 := prepend ha H50.live H50.pc (loaded ha H50 M) (op := i50) rfl (by change 183 ≤ 336;decide)
    E51 rfl rfl rfl A50 (heightAt H50.sp (by decide))
  obtain ⟨H51,D51,K51⟩ := i50Write H50 E51
  obtain ⟨s52,E52⟩ : ∃ t, t = step i51 s51 := ⟨_,rfl⟩
  have F52 := prepend ha H51.live H51.pc (loaded ha H51 M) (op := i51) rfl (by change 185 ≤ 336;decide)
    E52 rfl rfl rfl (items := []) rfl (heightAt H51.sp (by decide))
  have flag51 : Cc.eval .a s51.flags = false := by
    rw [D51,Q50,K50 .rcx (by decide),R49_rcx,above]
    simp only [addrVal (UInt64.toNat_lt _)]
    simp <;> omega
  obtain ⟨H52,K52,_⟩ := jump51 ha H51 M E52 false flag51
  obtain ⟨s53,E53⟩ : ∃ t, t = step i52 s52 := ⟨_,rfl⟩
  have L52 : (s52.regs.get .r14 + 112) = addr (record a i+112) := by
    rw [K52,K51,K50 .r14 (by decide),R49_r14] <;> simp [field,addr,BitVec.ofNat_add,BitVec.add_assoc] <;> rfl
  have A52 : fnAccessOf i52 s52 = [⟨false,addr (record a i+112),8⟩] := by
    simp [fnAccessOf,fnDataAccesses,dataAccesses,operandAccess,i52,Ea.addr,Ea.offset]
    simpa [addr,BitVec.add_assoc] using L52
  have Q52 : s52.mem.readSize .q (s52.regs.get .r14 + 112) = addr (stop a i) := by
    rw [L52,H52.memory,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (hs.grantExiting h0).fit,
      M.validator hs h0 (p := 112) (by decide),hs.exiting i h0] <;> rfl
  have F53 := prepend ha H52.live H52.pc (loaded ha H52 M) (op := i52) rfl (by change 189 ≤ 336;decide)
    E53 rfl rfl rfl A52 (heightAt H52.sp (by decide))
  obtain ⟨H53,D53,K53⟩ := i52Write H52 E53
  obtain ⟨s54,E54⟩ : ∃ t, t = step i53 s53 := ⟨_,rfl⟩
  have F54 := prepend ha H53.live H53.pc (loaded ha H53 M) (op := i53) rfl (by change 191 ≤ 336;decide)
    E54 rfl rfl rfl (items := []) rfl (heightAt H53.sp (by decide))
  have flag53 : Cc.eval .be s53.flags = true := by
    rw [D53,Q52,K52,K51,K50 .rcx (by decide),R49_rcx,atMost]
    simp only [addrVal (UInt64.toNat_lt _)]
    simp <;> omega
  obtain ⟨H54,K54,_⟩ := jump53 ha H53 M E54 true flag53
  have done := rest s54 mem H54 M X
    (by rw [K54,K53,K52,K51,K50 .rdi (by decide),R49_rdi])
    (by rw [K54,K53,K52,K51,K50 .r12 (by decide),R49_r12])
    (by rw [K54,K53,K52,K51,K50 .r13 (by decide),R49_r13])
    (by rw [K54,K53,K52,K51,K50 .r15 (by decide),R49_r15])
    (by rw [K54,K53,K52,K51,K50 .r14 (by decide),R49_r14])
    (by rw [K54,K53,K52,K51,K50 .rcx (by decide),R49_rcx])
    (by rw [K54,K53,K52,K51,R50_r9,value] <;> rfl)
    (by rw [K54,K53,K52,K51,K50 .rdx (by decide),R49_rdx])
    (by rw [K54,K53,K52,K51,K50 .rsi (by decide),R49_rsi])
  have run53 := F54 done
  have run52 := F53 run53
  have run51 := F52 run52
  have run50 := F51 run51
  have run49 := F50 run50
  exact run49

theorem tagSlashed (ha : admitted e m a) (he : Entry m a) {i : Nat}
    (h0 : i < a.size) (h1 : act a i ≤ now a) (h2 : now a < stop a i) (h3 : slash a i ≠ 0)
    {tail : List Row} (rest : (W e m a) (.p11 i) tail) :
    (W e m a) (.p10 i) (tagSlashedPath i .amd ++ tail) := by
  intro s49 mem H49 M X R49_rdi R49_r12 R49_r13 R49_r15 R49_r14 R49_rcx R49_rdx R49_rsi
  have hs := entrySaved ha he
  have value : addr (mark a i) = 0 := by
    have hLive : live a i = false := by
      rw [Bool.eq_false_iff]; intro hl; have := (live_eq a i).mp hl;omega
    rw [mark,hLive]; rfl
  obtain ⟨s50,E50⟩ : ∃ t, t = step i49 s49 := ⟨_,rfl⟩
  have F50 := prepend ha H49.live H49.pc (loaded ha H49 M) (op := i49) rfl (by change 179 ≤ 336;decide)
    E50 rfl rfl rfl (items := []) rfl (heightAt H49.sp (by decide))
  obtain ⟨H50,U50,K50⟩ := i49Write H49 E50
  have R50_r9 : s50.regs.get .r9 = addr (0) := by
    rw [U50] <;> rfl
  obtain ⟨s51,E51⟩ : ∃ t, t = step i50 s50 := ⟨_,rfl⟩
  have L50 : (s50.regs.get .r14 + 104) = addr (record a i+104) := by
    rw [K50 .r14 (by decide),R49_r14] <;> simp [field,addr,BitVec.ofNat_add,BitVec.add_assoc] <;> rfl
  have A50 : fnAccessOf i50 s50 = [⟨false,addr (record a i+104),8⟩] := by
    simp [fnAccessOf,fnDataAccesses,dataAccesses,operandAccess,i50,Ea.addr,Ea.offset]
    simpa [addr,BitVec.add_assoc] using L50
  have Q50 : s50.mem.readSize .q (s50.regs.get .r14 + 104) = addr (act a i) := by
    rw [L50,H50.memory,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (hs.grantActivation h0).fit,
      M.validator hs h0 (p := 104) (by decide),hs.activation i h0] <;> rfl
  have F51 := prepend ha H50.live H50.pc (loaded ha H50 M) (op := i50) rfl (by change 183 ≤ 336;decide)
    E51 rfl rfl rfl A50 (heightAt H50.sp (by decide))
  obtain ⟨H51,D51,K51⟩ := i50Write H50 E51
  obtain ⟨s52,E52⟩ : ∃ t, t = step i51 s51 := ⟨_,rfl⟩
  have F52 := prepend ha H51.live H51.pc (loaded ha H51 M) (op := i51) rfl (by change 185 ≤ 336;decide)
    E52 rfl rfl rfl (items := []) rfl (heightAt H51.sp (by decide))
  have flag51 : Cc.eval .a s51.flags = false := by
    rw [D51,Q50,K50 .rcx (by decide),R49_rcx,above]
    simp only [addrVal (UInt64.toNat_lt _)]
    simp <;> omega
  obtain ⟨H52,K52,_⟩ := jump51 ha H51 M E52 false flag51
  obtain ⟨s53,E53⟩ : ∃ t, t = step i52 s52 := ⟨_,rfl⟩
  have L52 : (s52.regs.get .r14 + 112) = addr (record a i+112) := by
    rw [K52,K51,K50 .r14 (by decide),R49_r14] <;> simp [field,addr,BitVec.ofNat_add,BitVec.add_assoc] <;> rfl
  have A52 : fnAccessOf i52 s52 = [⟨false,addr (record a i+112),8⟩] := by
    simp [fnAccessOf,fnDataAccesses,dataAccesses,operandAccess,i52,Ea.addr,Ea.offset]
    simpa [addr,BitVec.add_assoc] using L52
  have Q52 : s52.mem.readSize .q (s52.regs.get .r14 + 112) = addr (stop a i) := by
    rw [L52,H52.memory,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (hs.grantExiting h0).fit,
      M.validator hs h0 (p := 112) (by decide),hs.exiting i h0] <;> rfl
  have F53 := prepend ha H52.live H52.pc (loaded ha H52 M) (op := i52) rfl (by change 189 ≤ 336;decide)
    E53 rfl rfl rfl A52 (heightAt H52.sp (by decide))
  obtain ⟨H53,D53,K53⟩ := i52Write H52 E53
  obtain ⟨s54,E54⟩ : ∃ t, t = step i53 s53 := ⟨_,rfl⟩
  have F54 := prepend ha H53.live H53.pc (loaded ha H53 M) (op := i53) rfl (by change 191 ≤ 336;decide)
    E54 rfl rfl rfl (items := []) rfl (heightAt H53.sp (by decide))
  have flag53 : Cc.eval .be s53.flags = false := by
    rw [D53,Q52,K52,K51,K50 .rcx (by decide),R49_rcx,atMost]
    simp only [addrVal (UInt64.toNat_lt _)]
    simp <;> omega
  obtain ⟨H54,K54,_⟩ := jump53 ha H53 M E54 false flag53
  obtain ⟨s55,E55⟩ : ∃ t, t = step i54 s54 := ⟨_,rfl⟩
  have L54 : (s54.regs.get .r14 + 88) = addr (record a i+88) := by
    rw [K54,K53,K52,K51,K50 .r14 (by decide),R49_r14] <;> simp [field,addr,BitVec.ofNat_add,BitVec.add_assoc] <;> rfl
  have A54 : fnAccessOf i54 s54 = [⟨false,addr (record a i+88),1⟩] := by
    simp [fnAccessOf,fnDataAccesses,dataAccesses,operandAccess,i54,Ea.addr,Ea.offset]
    simpa [addr,BitVec.add_assoc] using L54
  have F55 := prepend ha H54.live H54.pc (loaded ha H54 M) (op := i54) rfl (by change 196 ≤ 336;decide)
    E55 rfl rfl rfl A54 (heightAt H54.sp (by decide))
  obtain ⟨H55,D55,K55⟩ := i54Write H54 E55
  obtain ⟨s56,E56⟩ : ∃ t, t = step i55 s55 := ⟨_,rfl⟩
  have F56 := prepend ha H55.live H55.pc (loaded ha H55 M) (op := i55) rfl (by change 198 ≤ 336;decide)
    E56 rfl rfl rfl (items := []) rfl (heightAt H55.sp (by decide))
  have flag55 : Cc.eval .ne s55.flags = true := by
    rw [D55,L54,byteNonzero,H54.memory,M.byte hs h0]
    simp [h3]
  obtain ⟨H56,K56,_⟩ := jump55 ha H55 M E56 true flag55
  have done := rest s56 mem H56 M X
    (by rw [K56,K55,K54,K53,K52,K51,K50 .rdi (by decide),R49_rdi])
    (by rw [K56,K55,K54,K53,K52,K51,K50 .r12 (by decide),R49_r12])
    (by rw [K56,K55,K54,K53,K52,K51,K50 .r13 (by decide),R49_r13])
    (by rw [K56,K55,K54,K53,K52,K51,K50 .r15 (by decide),R49_r15])
    (by rw [K56,K55,K54,K53,K52,K51,K50 .r14 (by decide),R49_r14])
    (by rw [K56,K55,K54,K53,K52,K51,K50 .rcx (by decide),R49_rcx])
    (by rw [K56,K55,K54,K53,K52,K51,R50_r9,value] <;> rfl)
    (by rw [K56,K55,K54,K53,K52,K51,K50 .rdx (by decide),R49_rdx])
    (by rw [K56,K55,K54,K53,K52,K51,K50 .rsi (by decide),R49_rsi])
  have run55 := F56 done
  have run54 := F55 run55
  have run53 := F54 run54
  have run52 := F53 run53
  have run51 := F52 run52
  have run50 := F51 run51
  have run49 := F50 run50
  exact run49

theorem tagActive (ha : admitted e m a) (he : Entry m a) {i : Nat}
    (h0 : i < a.size) (h1 : act a i ≤ now a) (h2 : now a < stop a i) (h3 : slash a i = 0)
    {tail : List Row} (rest : (W e m a) (.p11 i) tail) :
    (W e m a) (.p10 i) (tagActivePath i .amd ++ tail) := by
  intro s49 mem H49 M X R49_rdi R49_r12 R49_r13 R49_r15 R49_r14 R49_rcx R49_rdx R49_rsi
  have hs := entrySaved ha he
  have value : addr (mark a i) = 1 := by
    have hLive : live a i = true := by
      exact (live_eq a i).mpr ⟨h1,h2,h3⟩
    rw [mark,hLive]; rfl
  obtain ⟨s50,E50⟩ : ∃ t, t = step i49 s49 := ⟨_,rfl⟩
  have F50 := prepend ha H49.live H49.pc (loaded ha H49 M) (op := i49) rfl (by change 179 ≤ 336;decide)
    E50 rfl rfl rfl (items := []) rfl (heightAt H49.sp (by decide))
  obtain ⟨H50,U50,K50⟩ := i49Write H49 E50
  have R50_r9 : s50.regs.get .r9 = addr (0) := by
    rw [U50] <;> rfl
  obtain ⟨s51,E51⟩ : ∃ t, t = step i50 s50 := ⟨_,rfl⟩
  have L50 : (s50.regs.get .r14 + 104) = addr (record a i+104) := by
    rw [K50 .r14 (by decide),R49_r14] <;> simp [field,addr,BitVec.ofNat_add,BitVec.add_assoc] <;> rfl
  have A50 : fnAccessOf i50 s50 = [⟨false,addr (record a i+104),8⟩] := by
    simp [fnAccessOf,fnDataAccesses,dataAccesses,operandAccess,i50,Ea.addr,Ea.offset]
    simpa [addr,BitVec.add_assoc] using L50
  have Q50 : s50.mem.readSize .q (s50.regs.get .r14 + 104) = addr (act a i) := by
    rw [L50,H50.memory,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (hs.grantActivation h0).fit,
      M.validator hs h0 (p := 104) (by decide),hs.activation i h0] <;> rfl
  have F51 := prepend ha H50.live H50.pc (loaded ha H50 M) (op := i50) rfl (by change 183 ≤ 336;decide)
    E51 rfl rfl rfl A50 (heightAt H50.sp (by decide))
  obtain ⟨H51,D51,K51⟩ := i50Write H50 E51
  obtain ⟨s52,E52⟩ : ∃ t, t = step i51 s51 := ⟨_,rfl⟩
  have F52 := prepend ha H51.live H51.pc (loaded ha H51 M) (op := i51) rfl (by change 185 ≤ 336;decide)
    E52 rfl rfl rfl (items := []) rfl (heightAt H51.sp (by decide))
  have flag51 : Cc.eval .a s51.flags = false := by
    rw [D51,Q50,K50 .rcx (by decide),R49_rcx,above]
    simp only [addrVal (UInt64.toNat_lt _)]
    simp <;> omega
  obtain ⟨H52,K52,_⟩ := jump51 ha H51 M E52 false flag51
  obtain ⟨s53,E53⟩ : ∃ t, t = step i52 s52 := ⟨_,rfl⟩
  have L52 : (s52.regs.get .r14 + 112) = addr (record a i+112) := by
    rw [K52,K51,K50 .r14 (by decide),R49_r14] <;> simp [field,addr,BitVec.ofNat_add,BitVec.add_assoc] <;> rfl
  have A52 : fnAccessOf i52 s52 = [⟨false,addr (record a i+112),8⟩] := by
    simp [fnAccessOf,fnDataAccesses,dataAccesses,operandAccess,i52,Ea.addr,Ea.offset]
    simpa [addr,BitVec.add_assoc] using L52
  have Q52 : s52.mem.readSize .q (s52.regs.get .r14 + 112) = addr (stop a i) := by
    rw [L52,H52.memory,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (hs.grantExiting h0).fit,
      M.validator hs h0 (p := 112) (by decide),hs.exiting i h0] <;> rfl
  have F53 := prepend ha H52.live H52.pc (loaded ha H52 M) (op := i52) rfl (by change 189 ≤ 336;decide)
    E53 rfl rfl rfl A52 (heightAt H52.sp (by decide))
  obtain ⟨H53,D53,K53⟩ := i52Write H52 E53
  obtain ⟨s54,E54⟩ : ∃ t, t = step i53 s53 := ⟨_,rfl⟩
  have F54 := prepend ha H53.live H53.pc (loaded ha H53 M) (op := i53) rfl (by change 191 ≤ 336;decide)
    E54 rfl rfl rfl (items := []) rfl (heightAt H53.sp (by decide))
  have flag53 : Cc.eval .be s53.flags = false := by
    rw [D53,Q52,K52,K51,K50 .rcx (by decide),R49_rcx,atMost]
    simp only [addrVal (UInt64.toNat_lt _)]
    simp <;> omega
  obtain ⟨H54,K54,_⟩ := jump53 ha H53 M E54 false flag53
  obtain ⟨s55,E55⟩ : ∃ t, t = step i54 s54 := ⟨_,rfl⟩
  have L54 : (s54.regs.get .r14 + 88) = addr (record a i+88) := by
    rw [K54,K53,K52,K51,K50 .r14 (by decide),R49_r14] <;> simp [field,addr,BitVec.ofNat_add,BitVec.add_assoc] <;> rfl
  have A54 : fnAccessOf i54 s54 = [⟨false,addr (record a i+88),1⟩] := by
    simp [fnAccessOf,fnDataAccesses,dataAccesses,operandAccess,i54,Ea.addr,Ea.offset]
    simpa [addr,BitVec.add_assoc] using L54
  have F55 := prepend ha H54.live H54.pc (loaded ha H54 M) (op := i54) rfl (by change 196 ≤ 336;decide)
    E55 rfl rfl rfl A54 (heightAt H54.sp (by decide))
  obtain ⟨H55,D55,K55⟩ := i54Write H54 E55
  obtain ⟨s56,E56⟩ : ∃ t, t = step i55 s55 := ⟨_,rfl⟩
  have F56 := prepend ha H55.live H55.pc (loaded ha H55 M) (op := i55) rfl (by change 198 ≤ 336;decide)
    E56 rfl rfl rfl (items := []) rfl (heightAt H55.sp (by decide))
  have flag55 : Cc.eval .ne s55.flags = false := by
    rw [D55,L54,byteNonzero,H54.memory,M.byte hs h0]
    simp [h3]
  obtain ⟨H56,K56,_⟩ := jump55 ha H55 M E56 false flag55
  obtain ⟨s57,E57⟩ : ∃ t, t = step i56 s56 := ⟨_,rfl⟩
  have F57 := prepend ha H56.live H56.pc (loaded ha H56 M) (op := i56) rfl (by change 205 ≤ 336;decide)
    E57 rfl rfl rfl (items := []) rfl (heightAt H56.sp (by decide))
  obtain ⟨H57,U57,K57⟩ := i56Write H56 E57
  have R57_r9 : s57.regs.get .r9 = addr (1) := by
    rw [U57] <;> rfl
  have done := rest s57 mem H57 M X
    (by rw [K57 .rdi (by decide),K56,K55,K54,K53,K52,K51,K50 .rdi (by decide),R49_rdi])
    (by rw [K57 .r12 (by decide),K56,K55,K54,K53,K52,K51,K50 .r12 (by decide),R49_r12])
    (by rw [K57 .r13 (by decide),K56,K55,K54,K53,K52,K51,K50 .r13 (by decide),R49_r13])
    (by rw [K57 .r15 (by decide),K56,K55,K54,K53,K52,K51,K50 .r15 (by decide),R49_r15])
    (by rw [K57 .r14 (by decide),K56,K55,K54,K53,K52,K51,K50 .r14 (by decide),R49_r14])
    (by rw [K57 .rcx (by decide),K56,K55,K54,K53,K52,K51,K50 .rcx (by decide),R49_rcx])
    (by rw [R57_r9,value] <;> rfl)
    (by rw [K57 .rdx (by decide),K56,K55,K54,K53,K52,K51,K50 .rdx (by decide),R49_rdx])
    (by rw [K57 .rsi (by decide),K56,K55,K54,K53,K52,K51,K50 .rsi (by decide),R49_rsi])
  have run56 := F57 done
  have run55 := F56 run56
  have run54 := F55 run55
  have run53 := F54 run54
  have run52 := F53 run53
  have run51 := F52 run52
  have run50 := F51 run51
  have run49 := F50 run50
  exact run49

theorem skip (ha : admitted e m a) (he : Entry m a) {i : Nat}
    (h0 : live a i = false)
    {tail : List Row} (rest : (W e m a) (.p5 i) tail) :
    (W e m a) (.p4 i) (skipPath i .amd ++ tail) := by
  intro s30 H30 R30_rdi R30_r12 R30_r13 R30_r15 R30_r14 R30_rcx R30_rdx R30_rax R30_r8 R30_r9
  have M := untouched e a
  have hs := entrySaved ha he
  have sum : prefixSum a (i+1) = prefixSum a i := by simp [prefixSum,weight,h0]
  obtain ⟨s31,E31⟩ : ∃ t, t = step i30 s30 := ⟨_,rfl⟩
  have F31 := prepend ha H30.live H30.pc (loaded ha H30 M) (op := i30) rfl (by change 109 ≤ 336;decide)
    E31 rfl rfl rfl (items := []) rfl (heightAt H30.sp (by decide))
  obtain ⟨H31,D31,K31⟩ := i30Write H30 E31
  obtain ⟨s32,E32⟩ : ∃ t, t = step i31 s31 := ⟨_,rfl⟩
  have F32 := prepend ha H31.live H31.pc (loaded ha H31 M) (op := i31) rfl (by change 111 ≤ 336;decide)
    E32 rfl rfl rfl (items := []) rfl (heightAt H31.sp (by decide))
  have flag31 : Cc.eval .e s31.flags = true := by
    rw [D31,R30_r9,testZero,mark,h0];rfl
  obtain ⟨H32,K32,_⟩ := jump31 ha H31 M E32 true flag31
  have done := rest s32 H32
    (by rw [K32,K31,R30_rdi])
    (by rw [K32,K31,R30_r12])
    (by rw [K32,K31,R30_r13])
    (by rw [K32,K31,R30_r15])
    (by rw [K32,K31,R30_r14])
    (by rw [K32,K31,R30_rcx])
    (by rw [K32,K31,R30_rdx])
    (by rw [K32,K31,R30_rax,sum])
    (by rw [K32,K31,R30_r8])
  have run31 := F32 done
  have run30 := F31 run31
  exact run30

theorem includeBalance (ha : admitted e m a) (he : Entry m a) {i : Nat}
    (h0 : i < a.size) (h1 : live a i = true) (h2 : prefixSum a (i+1) < 2^64)
    {tail : List Row} (rest : (W e m a) (.p5 i) tail) :
    (W e m a) (.p4 i) (includeBalancePath i .amd ++ tail) := by
  intro s30 H30 R30_rdi R30_r12 R30_r13 R30_r15 R30_r14 R30_rcx R30_rdx R30_rax R30_r8 R30_r9
  have M := untouched e a
  have hs := entrySaved ha he
  have sum : prefixSum a (i+1) = prefixSum a i + bal a i := by simp [prefixSum,weight,h1,bal]
  have oldLt := Nat.lt_of_le_of_lt (prefix_mono a (Nat.le_succ i)) h2
  obtain ⟨s31,E31⟩ : ∃ t, t = step i30 s30 := ⟨_,rfl⟩
  have F31 := prepend ha H30.live H30.pc (loaded ha H30 M) (op := i30) rfl (by change 109 ≤ 336;decide)
    E31 rfl rfl rfl (items := []) rfl (heightAt H30.sp (by decide))
  obtain ⟨H31,D31,K31⟩ := i30Write H30 E31
  obtain ⟨s32,E32⟩ : ∃ t, t = step i31 s31 := ⟨_,rfl⟩
  have F32 := prepend ha H31.live H31.pc (loaded ha H31 M) (op := i31) rfl (by change 111 ≤ 336;decide)
    E32 rfl rfl rfl (items := []) rfl (heightAt H31.sp (by decide))
  have flag31 : Cc.eval .e s31.flags = false := by
    rw [D31,R30_r9,testZero,mark,h1];rfl
  obtain ⟨H32,K32,_⟩ := jump31 ha H31 M E32 false flag31
  obtain ⟨s33,E33⟩ : ∃ t, t = step i32 s32 := ⟨_,rfl⟩
  have L32 : (s32.regs.get .r8 + 80) = addr (record a i+80) := by
    rw [K32,K31,R30_r8] <;> simp [field,addr,BitVec.ofNat_add,BitVec.add_assoc] <;> rfl
  have A32 : fnAccessOf i32 s32 = [⟨false,addr (record a i+80),8⟩] := by
    simp [fnAccessOf,fnDataAccesses,dataAccesses,operandAccess,i32,Ea.addr,Ea.offset]
    simpa [addr,BitVec.add_assoc] using L32
  have Q32 : s32.mem.readSize .q (s32.regs.get .r8 + 80) = addr (bal a i) := by
    rw [L32,H32.memory,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (hs.grantBalance h0).fit,
      M.validator hs h0 (p := 80) (by decide),hs.balance i h0] <;> rfl
  have F33 := prepend ha H32.live H32.pc (loaded ha H32 M) (op := i32) rfl (by change 115 ≤ 336;decide)
    E33 rfl rfl rfl A32 (heightAt H32.sp (by decide))
  obtain ⟨H33,D33,U33,K33⟩ := i32Write H32 E33
  have R33_rax : s33.regs.get .rax = addr (prefixSum a (i+1)) := by
    rw [U33,Q32,K32,K31,R30_rax,sum]; exact (BitVec.ofNat_add _ _).symm
  obtain ⟨s34,E34⟩ : ∃ t, t = step i33 s33 := ⟨_,rfl⟩
  have F34 := prepend ha H33.live H33.pc (loaded ha H33 M) (op := i33) rfl (by change 121 ≤ 336;decide)
    E34 rfl rfl rfl (items := []) rfl (heightAt H33.sp (by decide))
  have flag33 : Cc.eval .b s33.flags = false := by
    rw [D33,Q32,K32,K31,R30_rax,carry,addrVal oldLt,addrVal (UInt64.toNat_lt _)]
    unfold bal at sum
    simp <;> omega
  obtain ⟨H34,K34,_⟩ := jump33 ha H33 M E34 false flag33
  have done := rest s34 H34
    (by rw [K34,K33 .rdi (by decide),K32,K31,R30_rdi])
    (by rw [K34,K33 .r12 (by decide),K32,K31,R30_r12])
    (by rw [K34,K33 .r13 (by decide),K32,K31,R30_r13])
    (by rw [K34,K33 .r15 (by decide),K32,K31,R30_r15])
    (by rw [K34,K33 .r14 (by decide),K32,K31,R30_r14])
    (by rw [K34,K33 .rcx (by decide),K32,K31,R30_rcx])
    (by rw [K34,K33 .rdx (by decide),K32,K31,R30_rdx])
    (by rw [K34,R33_rax])
    (by rw [K34,K33 .r8 (by decide),K32,K31,R30_r8])
  have run33 := F34 done
  have run32 := F33 run33
  have run31 := F32 run32
  have run30 := F31 run31
  exact run30

theorem overflow (ha : admitted e m a) (he : Entry m a) {i : Nat}
    (h0 : i < a.size) (h1 : live a i = true) (h2 : prefixSum a i < 2^64) (h3 : 2^64 ≤ prefixSum a (i+1))
    {tail : List Row} (rest : (W e m a) (.p15) tail) :
    (W e m a) (.p4 i) (overflowPath i .amd ++ tail) := by
  intro s30 H30 R30_rdi R30_r12 R30_r13 R30_r15 R30_r14 R30_rcx R30_rdx R30_rax R30_r8 R30_r9
  have M := untouched e a
  have hs := entrySaved ha he
  have sum : prefixSum a (i+1) = prefixSum a i + bal a i := by simp [prefixSum,weight,h1,bal]
  obtain ⟨s31,E31⟩ : ∃ t, t = step i30 s30 := ⟨_,rfl⟩
  have F31 := prepend ha H30.live H30.pc (loaded ha H30 M) (op := i30) rfl (by change 109 ≤ 336;decide)
    E31 rfl rfl rfl (items := []) rfl (heightAt H30.sp (by decide))
  obtain ⟨H31,D31,K31⟩ := i30Write H30 E31
  obtain ⟨s32,E32⟩ : ∃ t, t = step i31 s31 := ⟨_,rfl⟩
  have F32 := prepend ha H31.live H31.pc (loaded ha H31 M) (op := i31) rfl (by change 111 ≤ 336;decide)
    E32 rfl rfl rfl (items := []) rfl (heightAt H31.sp (by decide))
  have flag31 : Cc.eval .e s31.flags = false := by
    rw [D31,R30_r9,testZero,mark,h1];rfl
  obtain ⟨H32,K32,_⟩ := jump31 ha H31 M E32 false flag31
  obtain ⟨s33,E33⟩ : ∃ t, t = step i32 s32 := ⟨_,rfl⟩
  have L32 : (s32.regs.get .r8 + 80) = addr (record a i+80) := by
    rw [K32,K31,R30_r8] <;> simp [field,addr,BitVec.ofNat_add,BitVec.add_assoc] <;> rfl
  have A32 : fnAccessOf i32 s32 = [⟨false,addr (record a i+80),8⟩] := by
    simp [fnAccessOf,fnDataAccesses,dataAccesses,operandAccess,i32,Ea.addr,Ea.offset]
    simpa [addr,BitVec.add_assoc] using L32
  have Q32 : s32.mem.readSize .q (s32.regs.get .r8 + 80) = addr (bal a i) := by
    rw [L32,H32.memory,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (hs.grantBalance h0).fit,
      M.validator hs h0 (p := 80) (by decide),hs.balance i h0] <;> rfl
  have F33 := prepend ha H32.live H32.pc (loaded ha H32 M) (op := i32) rfl (by change 115 ≤ 336;decide)
    E33 rfl rfl rfl A32 (heightAt H32.sp (by decide))
  obtain ⟨H33,D33,U33,K33⟩ := i32Write H32 E33
  have R33_rax : s33.regs.get .rax = addr (prefixSum a (i+1)) := by
    rw [U33,Q32,K32,K31,R30_rax,sum]; exact (BitVec.ofNat_add _ _).symm
  obtain ⟨s34,E34⟩ : ∃ t, t = step i33 s33 := ⟨_,rfl⟩
  have F34 := prepend ha H33.live H33.pc (loaded ha H33 M) (op := i33) rfl (by change 121 ≤ 336;decide)
    E34 rfl rfl rfl (items := []) rfl (heightAt H33.sp (by decide))
  have flag33 : Cc.eval .b s33.flags = true := by
    rw [D33,Q32,K32,K31,R30_rax,carry,addrVal h2,addrVal (UInt64.toNat_lt _)]
    unfold bal at sum
    simp <;> omega
  obtain ⟨H34,K34,_⟩ := jump33 ha H33 M E34 true flag33
  have done := rest s34 H34
  have run33 := F34 done
  have run32 := F33 run33
  have run31 := F32 run32
  have run30 := F31 run31
  exact run30

theorem advanceSum (ha : admitted e m a) (he : Entry m a) {i : Nat}
    {tail : List Row} (rest : (W e m a) (.p2 (i+1)) tail) :
    (W e m a) (.p5 i) (advanceSumPath i .amd ++ tail) := by
  intro s34 H34 R34_rdi R34_r12 R34_r13 R34_r15 R34_r14 R34_rcx R34_rdx R34_rax R34_r8
  have M := untouched e a
  have hs := entrySaved ha he
  obtain ⟨s35,E35⟩ : ∃ t, t = step i34 s34 := ⟨_,rfl⟩
  have F35 := prepend ha H34.live H34.pc (loaded ha H34 M) (op := i34) rfl (by change 128 ≤ 336;decide)
    E35 rfl rfl rfl (items := []) rfl (heightAt H34.sp (by decide))
  obtain ⟨H35,U35,K35⟩ := i34Write H34 E35
  have R35_r8 : s35.regs.get .r8 = addr (record a (i+1)) := by
    rw [U35,R34_r8]
    simp only [record,row,Nat.mul_succ,← Nat.add_assoc,addr,BitVec.ofNat_add] <;> rfl
  obtain ⟨s36,E36⟩ : ∃ t, t = step i35 s35 := ⟨_,rfl⟩
  have F36 := prepend ha H35.live H35.pc (loaded ha H35 M) (op := i35) rfl (by change 131 ≤ 336;decide)
    E36 rfl rfl rfl (items := []) rfl (heightAt H35.sp (by decide))
  obtain ⟨H36,U36,K36⟩ := i35Write H35 E36
  have R36_rdx : s36.regs.get .rdx = addr (i+1) := by
    rw [U36,K35 .rdx (by decide),R34_rdx]
    simp only [record,row,Nat.mul_succ,← Nat.add_assoc,addr,BitVec.ofNat_add] <;> rfl
  obtain ⟨s37,E37⟩ : ∃ t, t = step i36 s36 := ⟨_,rfl⟩
  have F37 := prepend ha H36.live H36.pc (loaded ha H36 M) (op := i36) rfl (by change 133 ≤ 336;decide)
    E37 rfl rfl rfl (items := []) rfl (heightAt H36.sp (by decide))
  obtain ⟨H37,K37⟩ := jump36 ha H36 M E37
  have done := rest s37 H37
    (by rw [K37,K36 .rdi (by decide),K35 .rdi (by decide),R34_rdi])
    (by rw [K37,K36 .r12 (by decide),K35 .r12 (by decide),R34_r12])
    (by rw [K37,K36 .r13 (by decide),K35 .r13 (by decide),R34_r13])
    (by rw [K37,K36 .r15 (by decide),K35 .r15 (by decide),R34_r15])
    (by rw [K37,K36 .r14 (by decide),K35 .r14 (by decide),R34_r14])
    (by rw [K37,K36 .rcx (by decide),K35 .rcx (by decide),R34_rcx])
    (by rw [K37,R36_rdx])
    (by rw [K37,K36 .rax (by decide),K35 .rax (by decide),R34_rax])
    (by rw [K37,K36 .r8 (by decide),R35_r8])
  have run36 := F37 done
  have run35 := F36 run36
  have run34 := F35 run35
  exact run34

theorem useFloor (ha : admitted e m a) (he : Entry m a)
    (h0 : prefixSum a a.size < 1000000000)
    {tail : List Row} (rest : (W e m a) (.p7) tail) :
    (W e m a) (.p6) (useFloorPath .amd ++ tail) := by
  intro s37 H37 R37_rdi R37_r12 R37_r13 R37_r15 R37_r14 R37_rcx R37_rax
  have M := untouched e a
  have hs := entrySaved ha he
  obtain ⟨s38,E38⟩ : ∃ t, t = step i37 s37 := ⟨_,rfl⟩
  have F38 := prepend ha H37.live H37.pc (loaded ha H37 M) (op := i37) rfl (by change 140 ≤ 336;decide)
    E38 rfl rfl rfl (items := []) rfl (heightAt H37.sp (by decide))
  obtain ⟨H38,U38,K38⟩ := i37Write H37 E38
  have R38_r9 : s38.regs.get .r9 = addr (1000000000) := by
    rw [U38] <;> rfl
  obtain ⟨s39,E39⟩ : ∃ t, t = step i38 s38 := ⟨_,rfl⟩
  have F39 := prepend ha H38.live H38.pc (loaded ha H38 M) (op := i38) rfl (by change 143 ≤ 336;decide)
    E39 rfl rfl rfl (items := []) rfl (heightAt H38.sp (by decide))
  obtain ⟨H39,D39,K39⟩ := i38Write H38 E39
  obtain ⟨s40,E40⟩ : ∃ t, t = step i39 s39 := ⟨_,rfl⟩
  have F40 := prepend ha H39.live H39.pc (loaded ha H39 M) (op := i39) rfl (by change 147 ≤ 336;decide)
    E40 rfl rfl rfl (items := []) rfl (heightAt H39.sp (by decide))
  obtain ⟨H40,U40,K40⟩ := i39Write H39 E40
  have R40_rax : s40.regs.get .rax = addr (total a) := by
    rw [U40,K39,D39,K38 .rax (by decide),R37_rax,R38_r9,ccBelow,floor_eq]
    have lt : prefixSum a a.size < 2^64 := by omega
    simp [BitVec.lt_def,addrVal lt,show (addr 1000000000).toNat = 1000000000 from rfl,h0,Nat.max_eq_left (Nat.le_of_lt h0)]
  have done := rest s40 H40
    (by rw [K40 .rdi (by decide),K39,K38 .rdi (by decide),R37_rdi])
    (by rw [K40 .r12 (by decide),K39,K38 .r12 (by decide),R37_r12])
    (by rw [K40 .r13 (by decide),K39,K38 .r13 (by decide),R37_r13])
    (by rw [K40 .r15 (by decide),K39,K38 .r15 (by decide),R37_r15])
    (by rw [K40 .r14 (by decide),K39,K38 .r14 (by decide),R37_r14])
    (by rw [K40 .rcx (by decide),K39,K38 .rcx (by decide),R37_rcx])
    (by rw [R40_rax])
  have run39 := F40 done
  have run38 := F39 run39
  have run37 := F38 run38
  exact run37

theorem useSum (ha : admitted e m a) (he : Entry m a)
    (h0 : 1000000000 ≤ prefixSum a a.size) (h1 : prefixSum a a.size < 2^64)
    {tail : List Row} (rest : (W e m a) (.p7) tail) :
    (W e m a) (.p6) (useSumPath .amd ++ tail) := by
  intro s37 H37 R37_rdi R37_r12 R37_r13 R37_r15 R37_r14 R37_rcx R37_rax
  have M := untouched e a
  have hs := entrySaved ha he
  obtain ⟨s38,E38⟩ : ∃ t, t = step i37 s37 := ⟨_,rfl⟩
  have F38 := prepend ha H37.live H37.pc (loaded ha H37 M) (op := i37) rfl (by change 140 ≤ 336;decide)
    E38 rfl rfl rfl (items := []) rfl (heightAt H37.sp (by decide))
  obtain ⟨H38,U38,K38⟩ := i37Write H37 E38
  have R38_r9 : s38.regs.get .r9 = addr (1000000000) := by
    rw [U38] <;> rfl
  obtain ⟨s39,E39⟩ : ∃ t, t = step i38 s38 := ⟨_,rfl⟩
  have F39 := prepend ha H38.live H38.pc (loaded ha H38 M) (op := i38) rfl (by change 143 ≤ 336;decide)
    E39 rfl rfl rfl (items := []) rfl (heightAt H38.sp (by decide))
  obtain ⟨H39,D39,K39⟩ := i38Write H38 E39
  obtain ⟨s40,E40⟩ : ∃ t, t = step i39 s39 := ⟨_,rfl⟩
  have F40 := prepend ha H39.live H39.pc (loaded ha H39 M) (op := i39) rfl (by change 147 ≤ 336;decide)
    E40 rfl rfl rfl (items := []) rfl (heightAt H39.sp (by decide))
  obtain ⟨H40,U40,K40⟩ := i39Write H39 E40
  have R40_rax : s40.regs.get .rax = addr (total a) := by
    rw [U40,K39,D39,K38 .rax (by decide),R37_rax,R38_r9,ccBelow,floor_eq]
    have lt : prefixSum a a.size < 2^64 := by omega
    simp [BitVec.lt_def,addrVal lt,show (addr 1000000000).toNat = 1000000000 from rfl,Nat.not_lt.mpr h0,Nat.max_eq_right h0]
  have done := rest s40 H40
    (by rw [K40 .rdi (by decide),K39,K38 .rdi (by decide),R37_rdi])
    (by rw [K40 .r12 (by decide),K39,K38 .r12 (by decide),R37_r12])
    (by rw [K40 .r13 (by decide),K39,K38 .r13 (by decide),R37_r13])
    (by rw [K40 .r15 (by decide),K39,K38 .r15 (by decide),R37_r15])
    (by rw [K40 .r14 (by decide),K39,K38 .r14 (by decide),R37_r14])
    (by rw [K40 .rcx (by decide),K39,K38 .rcx (by decide),R37_rcx])
    (by rw [R40_rax])
  have run39 := F40 done
  have run38 := F39 run39
  have run37 := F38 run38
  exact run37

theorem saveTotal (ha : admitted e m a) (he : Entry m a)
    (h0 : total a < 2^64)
    {tail : List Row} (rest : (W e m a) (.p8 0) tail) :
    (W e m a) (.p7) (saveTotalPath .amd ++ tail) := by
  intro s40 H40 R40_rdi R40_r12 R40_r13 R40_r15 R40_r14 R40_rcx R40_rax
  have M := untouched e a
  have hs := entrySaved ha he
  obtain ⟨s41,E41⟩ : ∃ t, t = step i40 s40 := ⟨_,rfl⟩
  have L40 : (s40.regs.get .rdi + 256) = addr (a.store+256) := by
    rw [R40_rdi] <;> simp [field,addr,BitVec.ofNat_add,BitVec.add_assoc] <;> rfl
  have A40 : fnAccessOf i40 s40 = [⟨true,addr (a.store+256),8⟩] := by
    simp [fnAccessOf,fnDataAccesses,dataAccesses,operandAccess,i40,Ea.addr,Ea.offset]
    simpa [addr,BitVec.add_assoc] using L40
  have F41 := prepend ha H40.live H40.pc (loaded ha H40 M) (op := i40) rfl (by change 154 ≤ 336;decide)
    E41 rfl rfl rfl A40 (heightAt H40.sp (by decide))
  obtain ⟨H41,K41⟩ := i40Write H40 E41
  rw [H40.memory,L40,R40_rax] at H41
  let m40 := (frameMemory e).writeSize .q (addr (a.store+256)) (addr (total a))
  have w40 := storeWord (mem := (frameMemory e)) (hs.grantTotal) h0
  have M40 : Frame (frameMemory e).read a m40.read := M.put (hs.grantTotal) w40
  obtain ⟨s42,E42⟩ : ∃ t, t = step i41 s41 := ⟨_,rfl⟩
  have F42 := prepend ha H41.live H41.pc (loaded ha H41 M40) (op := i41) rfl (by change 156 ≤ 336;decide)
    E42 rfl rfl rfl (items := []) rfl (heightAt H41.sp (by decide))
  obtain ⟨H42,U42,K42⟩ := i41Write H41 E42
  have R42_rdx : s42.regs.get .rdx = addr (0) := by
    rw [U42] <;> rfl
  have done := rest s42 m40 H42 M40 (Filled.start hs w40)
    (by rw [K42 .rdi (by decide),K41,R40_rdi])
    (by rw [K42 .r12 (by decide),K41,R40_r12])
    (by rw [K42 .r13 (by decide),K41,R40_r13])
    (by rw [K42 .r15 (by decide),K41,R40_r15])
    (by rw [K42 .r14 (by decide),K41,R40_r14] <;> simp [prefixSum])
    (by rw [K42 .rcx (by decide),K41,R40_rcx])
    (by rw [R42_rdx])
  have run41 := F42 done
  have run40 := F41 run41
  exact run40

theorem emit (ha : admitted e m a) (he : Entry m a) {i : Nat}
    (h0 : i < a.count)
    {tail : List Row} (rest : (W e m a) (.p9 i) tail) :
    (W e m a) (.p8 i) (emitPath i .amd ++ tail) := by
  intro s42 mem H42 M X R42_rdi R42_r12 R42_r13 R42_r15 R42_r14 R42_rcx R42_rdx
  have hs := entrySaved ha he
  have countLt := he.bounds.1
  have sizeLt := he.bounds.2.1
  obtain ⟨s43,E43⟩ : ∃ t, t = step i42 s42 := ⟨_,rfl⟩
  have F43 := prepend ha H42.live H42.pc (loaded ha H42 M) (op := i42) rfl (by change 159 ≤ 336;decide)
    E43 rfl rfl rfl (items := []) rfl (heightAt H42.sp (by decide))
  obtain ⟨H43,D43,K43⟩ := i42Write H42 E43
  obtain ⟨s44,E44⟩ : ∃ t, t = step i43 s43 := ⟨_,rfl⟩
  have F44 := prepend ha H43.live H43.pc (loaded ha H43 M) (op := i43) rfl (by change 161 ≤ 336;decide)
    E44 rfl rfl rfl (items := []) rfl (heightAt H43.sp (by decide))
  have flag43 : Cc.eval .ae s43.flags = false := by
    rw [D43,R42_rdx,R42_r13,atLeast]
    simp only [addrVal countLt,addrVal sizeLt,addrVal (by omega : i < 2^64)]
    simp <;> omega
  obtain ⟨H44,K44,_⟩ := jump43 ha H43 M E44 false flag43
  have done := rest s44 mem H44 M X
    (by rw [K44,K43,R42_rdi])
    (by rw [K44,K43,R42_r12])
    (by rw [K44,K43,R42_r13])
    (by rw [K44,K43,R42_r15])
    (by rw [K44,K43,R42_r14])
    (by rw [K44,K43,R42_rcx])
    (by rw [K44,K43,R42_rdx])
  have run43 := F44 done
  have run42 := F43 run43
  exact run42

theorem emitted (ha : admitted e m a) (he : Entry m a)
    {tail : List Row} (rest : (W e m a) (.p13) tail) :
    (W e m a) (.p8 a.count) (emittedPath .amd ++ tail) := by
  intro s42 mem H42 M X R42_rdi R42_r12 R42_r13 R42_r15 R42_r14 R42_rcx R42_rdx
  have hs := entrySaved ha he
  have countLt := he.bounds.1
  have sizeLt := he.bounds.2.1
  obtain ⟨s43,E43⟩ : ∃ t, t = step i42 s42 := ⟨_,rfl⟩
  have F43 := prepend ha H42.live H42.pc (loaded ha H42 M) (op := i42) rfl (by change 159 ≤ 336;decide)
    E43 rfl rfl rfl (items := []) rfl (heightAt H42.sp (by decide))
  obtain ⟨H43,D43,K43⟩ := i42Write H42 E43
  obtain ⟨s44,E44⟩ : ∃ t, t = step i43 s43 := ⟨_,rfl⟩
  have F44 := prepend ha H43.live H43.pc (loaded ha H43 M) (op := i43) rfl (by change 161 ≤ 336;decide)
    E44 rfl rfl rfl (items := []) rfl (heightAt H43.sp (by decide))
  have flag43 : Cc.eval .ae s43.flags = true := by
    rw [D43,R42_rdx,R42_r13,atLeast]
    simp only [addrVal countLt,addrVal sizeLt]
    simp <;> omega
  obtain ⟨H44,K44,_⟩ := jump43 ha H43 M E44 true flag43
  have done := rest s44 mem H44 M X
    (by rw [K44,K43,R42_rdi])
  have run43 := F44 done
  have run42 := F43 run43
  exact run42

theorem outside (ha : admitted e m a) (he : Entry m a) {i : Nat}
    (h0 : i < a.count) (h1 : a.size ≤ i)
    {tail : List Row} (rest : (W e m a) (.p12 i) tail) :
    (W e m a) (.p9 i) (outsidePath i .amd ++ tail) := by
  intro s44 mem H44 M X R44_rdi R44_r12 R44_r13 R44_r15 R44_r14 R44_rcx R44_rdx
  have hs := entrySaved ha he
  have countLt := he.bounds.1
  have sizeLt := he.bounds.2.1
  obtain ⟨s45,E45⟩ : ∃ t, t = step i44 s44 := ⟨_,rfl⟩
  have L44 : (s44.regs.get .r12 + 24) = addr (row a i+24) := by
    rw [R44_r12] <;> simp [field,addr,BitVec.ofNat_add,BitVec.add_assoc] <;> rfl
  have A44 : fnAccessOf i44 s44 = [⟨false,addr (row a i+24),8⟩] := by
    simp [fnAccessOf,fnDataAccesses,dataAccesses,operandAccess,i44,Ea.addr,Ea.offset]
    simpa [addr,BitVec.add_assoc] using L44
  have Q44 : s44.mem.readSize .q (s44.regs.get .r12 + 24) = addr ((a.flags i).toNat) := by
    rw [L44,H44.memory,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (hs.grantFlags h0).fit,
      X.pending i (Nat.le_refl _) h0] <;> rfl
  have F45 := prepend ha H44.live H44.pc (loaded ha H44 M) (op := i44) rfl (by change 166 ≤ 336;decide)
    E45 rfl rfl rfl A44 (heightAt H44.sp (by decide))
  obtain ⟨H45,U45,K45⟩ := i44Write H44 E45
  have R45_rsi : s45.regs.get .rsi = addr ((a.flags i).toNat) := by
    rw [U45,Q44]
  obtain ⟨s46,E46⟩ : ∃ t, t = step i45 s45 := ⟨_,rfl⟩
  have F46 := prepend ha H45.live H45.pc (loaded ha H45 M) (op := i45) rfl (by change 169 ≤ 336;decide)
    E46 rfl rfl rfl (items := []) rfl (heightAt H45.sp (by decide))
  obtain ⟨H46,U46,K46⟩ := i45Write H45 E46
  have R46_rsi : s46.regs.get .rsi = addr (keep a i) := by
    rw [U46,R45_rsi,keepBits]
  obtain ⟨s47,E47⟩ : ∃ t, t = step i46 s46 := ⟨_,rfl⟩
  have F47 := prepend ha H46.live H46.pc (loaded ha H46 M) (op := i46) rfl (by change 171 ≤ 336;decide)
    E47 rfl rfl rfl (items := []) rfl (heightAt H46.sp (by decide))
  obtain ⟨H47,U47,K47⟩ := i46Write H46 E47
  have R47_rax : s47.regs.get .rax = addr (0) := by
    rw [U47] <;> rfl
  obtain ⟨s48,E48⟩ : ∃ t, t = step i47 s47 := ⟨_,rfl⟩
  have F48 := prepend ha H47.live H47.pc (loaded ha H47 M) (op := i47) rfl (by change 174 ≤ 336;decide)
    E48 rfl rfl rfl (items := []) rfl (heightAt H47.sp (by decide))
  obtain ⟨H48,D48,K48⟩ := i47Write H47 E48
  obtain ⟨s49,E49⟩ : ∃ t, t = step i48 s48 := ⟨_,rfl⟩
  have F49 := prepend ha H48.live H48.pc (loaded ha H48 M) (op := i48) rfl (by change 176 ≤ 336;decide)
    E49 rfl rfl rfl (items := []) rfl (heightAt H48.sp (by decide))
  have flag48 : Cc.eval .ae s48.flags = true := by
    rw [D48,K47 .rdx (by decide),K46 .rdx (by decide),K45 .rdx (by decide),R44_rdx,K47 .r15 (by decide),K46 .r15 (by decide),K45 .r15 (by decide),R44_r15,atLeast]
    simp only [addrVal countLt,addrVal sizeLt,addrVal (by omega : i < 2^64)]
    simp <;> omega
  obtain ⟨H49,K49,_⟩ := jump48 ha H48 M E49 true flag48
  have done := rest s49 mem H49 M X
    (by rw [K49,K48,K47 .rdi (by decide),K46 .rdi (by decide),K45 .rdi (by decide),R44_rdi])
    (by rw [K49,K48,K47 .r12 (by decide),K46 .r12 (by decide),K45 .r12 (by decide),R44_r12])
    (by rw [K49,K48,K47 .r13 (by decide),K46 .r13 (by decide),K45 .r13 (by decide),R44_r13])
    (by rw [K49,K48,K47 .r15 (by decide),K46 .r15 (by decide),K45 .r15 (by decide),R44_r15])
    (by rw [K49,K48,K47 .r14 (by decide),K46 .r14 (by decide),K45 .r14 (by decide),R44_r14] <;> simp [newBalance,newFlags,keep,Nat.not_lt.mpr h1,Nat.min_eq_right h1,Nat.min_eq_right (show a.size ≤ i+1 by omega)] <;> rfl)
    (by rw [K49,K48,K47 .rcx (by decide),K46 .rcx (by decide),K45 .rcx (by decide),R44_rcx])
    (by rw [K49,K48,K47 .rdx (by decide),K46 .rdx (by decide),K45 .rdx (by decide),R44_rdx])
    (by rw [K49,K48,K47 .rsi (by decide),R46_rsi] <;> simp [newBalance,newFlags,keep,Nat.not_lt.mpr h1,Nat.min_eq_right h1,Nat.min_eq_right (show a.size ≤ i+1 by omega)] <;> rfl)
    (by rw [K49,K48,R47_rax] <;> simp [newBalance,newFlags,keep,Nat.not_lt.mpr h1,Nat.min_eq_right h1,Nat.min_eq_right (show a.size ≤ i+1 by omega)] <;> rfl)
  have run48 := F49 done
  have run47 := F48 run48
  have run46 := F47 run47
  have run45 := F46 run46
  have run44 := F45 run45
  exact run44

theorem inside (ha : admitted e m a) (he : Entry m a) {i : Nat}
    (h0 : i < a.count) (h1 : i < a.size)
    {tail : List Row} (rest : (W e m a) (.p10 i) tail) :
    (W e m a) (.p9 i) (insidePath i .amd ++ tail) := by
  intro s44 mem H44 M X R44_rdi R44_r12 R44_r13 R44_r15 R44_r14 R44_rcx R44_rdx
  have hs := entrySaved ha he
  have countLt := he.bounds.1
  have sizeLt := he.bounds.2.1
  obtain ⟨s45,E45⟩ : ∃ t, t = step i44 s44 := ⟨_,rfl⟩
  have L44 : (s44.regs.get .r12 + 24) = addr (row a i+24) := by
    rw [R44_r12] <;> simp [field,addr,BitVec.ofNat_add,BitVec.add_assoc] <;> rfl
  have A44 : fnAccessOf i44 s44 = [⟨false,addr (row a i+24),8⟩] := by
    simp [fnAccessOf,fnDataAccesses,dataAccesses,operandAccess,i44,Ea.addr,Ea.offset]
    simpa [addr,BitVec.add_assoc] using L44
  have Q44 : s44.mem.readSize .q (s44.regs.get .r12 + 24) = addr ((a.flags i).toNat) := by
    rw [L44,H44.memory,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (hs.grantFlags h0).fit,
      X.pending i (Nat.le_refl _) h0] <;> rfl
  have F45 := prepend ha H44.live H44.pc (loaded ha H44 M) (op := i44) rfl (by change 166 ≤ 336;decide)
    E45 rfl rfl rfl A44 (heightAt H44.sp (by decide))
  obtain ⟨H45,U45,K45⟩ := i44Write H44 E45
  have R45_rsi : s45.regs.get .rsi = addr ((a.flags i).toNat) := by
    rw [U45,Q44]
  obtain ⟨s46,E46⟩ : ∃ t, t = step i45 s45 := ⟨_,rfl⟩
  have F46 := prepend ha H45.live H45.pc (loaded ha H45 M) (op := i45) rfl (by change 169 ≤ 336;decide)
    E46 rfl rfl rfl (items := []) rfl (heightAt H45.sp (by decide))
  obtain ⟨H46,U46,K46⟩ := i45Write H45 E46
  have R46_rsi : s46.regs.get .rsi = addr (keep a i) := by
    rw [U46,R45_rsi,keepBits]
  obtain ⟨s47,E47⟩ : ∃ t, t = step i46 s46 := ⟨_,rfl⟩
  have F47 := prepend ha H46.live H46.pc (loaded ha H46 M) (op := i46) rfl (by change 171 ≤ 336;decide)
    E47 rfl rfl rfl (items := []) rfl (heightAt H46.sp (by decide))
  obtain ⟨H47,U47,K47⟩ := i46Write H46 E47
  have R47_rax : s47.regs.get .rax = addr (0) := by
    rw [U47] <;> rfl
  obtain ⟨s48,E48⟩ : ∃ t, t = step i47 s47 := ⟨_,rfl⟩
  have F48 := prepend ha H47.live H47.pc (loaded ha H47 M) (op := i47) rfl (by change 174 ≤ 336;decide)
    E48 rfl rfl rfl (items := []) rfl (heightAt H47.sp (by decide))
  obtain ⟨H48,D48,K48⟩ := i47Write H47 E48
  obtain ⟨s49,E49⟩ : ∃ t, t = step i48 s48 := ⟨_,rfl⟩
  have F49 := prepend ha H48.live H48.pc (loaded ha H48 M) (op := i48) rfl (by change 176 ≤ 336;decide)
    E49 rfl rfl rfl (items := []) rfl (heightAt H48.sp (by decide))
  have flag48 : Cc.eval .ae s48.flags = false := by
    rw [D48,K47 .rdx (by decide),K46 .rdx (by decide),K45 .rdx (by decide),R44_rdx,K47 .r15 (by decide),K46 .r15 (by decide),K45 .r15 (by decide),R44_r15,atLeast]
    simp only [addrVal countLt,addrVal sizeLt,addrVal (by omega : i < 2^64)]
    simp <;> omega
  obtain ⟨H49,K49,_⟩ := jump48 ha H48 M E49 false flag48
  have done := rest s49 mem H49 M X
    (by rw [K49,K48,K47 .rdi (by decide),K46 .rdi (by decide),K45 .rdi (by decide),R44_rdi])
    (by rw [K49,K48,K47 .r12 (by decide),K46 .r12 (by decide),K45 .r12 (by decide),R44_r12])
    (by rw [K49,K48,K47 .r13 (by decide),K46 .r13 (by decide),K45 .r13 (by decide),R44_r13])
    (by rw [K49,K48,K47 .r15 (by decide),K46 .r15 (by decide),K45 .r15 (by decide),R44_r15])
    (by rw [K49,K48,K47 .r14 (by decide),K46 .r14 (by decide),K45 .r14 (by decide),R44_r14,Nat.min_eq_left (Nat.le_of_lt h1)])
    (by rw [K49,K48,K47 .rcx (by decide),K46 .rcx (by decide),K45 .rcx (by decide),R44_rcx])
    (by rw [K49,K48,K47 .rdx (by decide),K46 .rdx (by decide),K45 .rdx (by decide),R44_rdx])
    (by rw [K49,K48,K47 .rsi (by decide),R46_rsi])
  have run48 := F49 done
  have run47 := F48 run48
  have run46 := F47 run47
  have run45 := F46 run46
  have run44 := F45 run45
  exact run44

theorem prepare (ha : admitted e m a) (he : Entry m a) {i : Nat}
    (h0 : i < a.size)
    {tail : List Row} (rest : (W e m a) (.p12 i) tail) :
    (W e m a) (.p11 i) (preparePath i .amd ++ tail) := by
  intro s57 mem H57 M X R57_rdi R57_r12 R57_r13 R57_r15 R57_r14 R57_rcx R57_r9 R57_rdx R57_rsi
  have hs := entrySaved ha he
  obtain ⟨s58,E58⟩ : ∃ t, t = step i57 s57 := ⟨_,rfl⟩
  have F58 := prepend ha H57.live H57.pc (loaded ha H57 M) (op := i57) rfl (by change 209 ≤ 336;decide)
    E58 rfl rfl rfl (items := []) rfl (heightAt H57.sp (by decide))
  obtain ⟨H58,U58,K58⟩ := i57Write H57 E58
  have R58_rsi : s58.regs.get .rsi = addr (keep a i ||| 4) := by
    rw [U58,R57_rsi]
    unfold addr; rw [BitVec.ofNat_or];rfl
  obtain ⟨s59,E59⟩ : ∃ t, t = step i58 s58 := ⟨_,rfl⟩
  have F59 := prepend ha H58.live H58.pc (loaded ha H58 M) (op := i58) rfl (by change 212 ≤ 336;decide)
    E59 rfl rfl rfl (items := []) rfl (heightAt H58.sp (by decide))
  obtain ⟨H59,U59,K59⟩ := i58Write H58 E59
  have R59_rsi : s59.regs.get .rsi = addr (newFlags a i) := by
    rw [U59,R58_rsi,K58 .r9 (by decide),R57_r9]
    rw [← flagBits a h0]; unfold addr; rw [BitVec.ofNat_or];rfl
  obtain ⟨s60,E60⟩ : ∃ t, t = step i59 s59 := ⟨_,rfl⟩
  have L59 : (s59.regs.get .r14 + 80) = addr (record a i+80) := by
    rw [K59 .r14 (by decide),K58 .r14 (by decide),R57_r14] <;> simp [field,addr,BitVec.ofNat_add,BitVec.add_assoc] <;> rfl
  have A59 : fnAccessOf i59 s59 = [⟨false,addr (record a i+80),8⟩] := by
    simp [fnAccessOf,fnDataAccesses,dataAccesses,operandAccess,i59,Ea.addr,Ea.offset]
    simpa [addr,BitVec.add_assoc] using L59
  have Q59 : s59.mem.readSize .q (s59.regs.get .r14 + 80) = addr (bal a i) := by
    rw [L59,H59.memory,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (hs.grantBalance h0).fit,
      M.validator hs h0 (p := 80) (by decide),hs.balance i h0] <;> rfl
  have F60 := prepend ha H59.live H59.pc (loaded ha H59 M) (op := i59) rfl (by change 216 ≤ 336;decide)
    E60 rfl rfl rfl A59 (heightAt H59.sp (by decide))
  obtain ⟨H60,U60,K60⟩ := i59Write H59 E60
  have R60_rax : s60.regs.get .rax = addr (bal a i) := by
    rw [U60,Q59]
  obtain ⟨s61,E61⟩ : ∃ t, t = step i60 s60 := ⟨_,rfl⟩
  have F61 := prepend ha H60.live H60.pc (loaded ha H60 M) (op := i60) rfl (by change 223 ≤ 336;decide)
    E61 rfl rfl rfl (items := []) rfl (heightAt H60.sp (by decide))
  obtain ⟨H61,U61,K61⟩ := i60Write H60 E61
  have R61_r14 : s61.regs.get .r14 = addr (record a (i+1)) := by
    rw [U61,K60 .r14 (by decide),K59 .r14 (by decide),K58 .r14 (by decide),R57_r14]
    simp only [record,row,Nat.mul_succ,← Nat.add_assoc,addr,BitVec.ofNat_add] <;> rfl
  have done := rest s61 mem H61 M X
    (by rw [K61 .rdi (by decide),K60 .rdi (by decide),K59 .rdi (by decide),K58 .rdi (by decide),R57_rdi])
    (by rw [K61 .r12 (by decide),K60 .r12 (by decide),K59 .r12 (by decide),K58 .r12 (by decide),R57_r12])
    (by rw [K61 .r13 (by decide),K60 .r13 (by decide),K59 .r13 (by decide),K58 .r13 (by decide),R57_r13])
    (by rw [K61 .r15 (by decide),K60 .r15 (by decide),K59 .r15 (by decide),K58 .r15 (by decide),R57_r15])
    (by rw [R61_r14] <;> simp [newBalance,h0,bal,Nat.min_eq_left (show i+1 ≤ a.size by omega)])
    (by rw [K61 .rcx (by decide),K60 .rcx (by decide),K59 .rcx (by decide),K58 .rcx (by decide),R57_rcx])
    (by rw [K61 .rdx (by decide),K60 .rdx (by decide),K59 .rdx (by decide),K58 .rdx (by decide),R57_rdx])
    (by rw [K61 .rsi (by decide),K60 .rsi (by decide),R59_rsi])
    (by rw [K61 .rax (by decide),R60_rax] <;> simp [newBalance,h0,bal,Nat.min_eq_left (show i+1 ≤ a.size by omega)])
  have run60 := F61 done
  have run59 := F60 run60
  have run58 := F59 run59
  have run57 := F58 run58
  exact run57

theorem saveRow (ha : admitted e m a) (he : Entry m a) {i : Nat}
    (h0 : i < a.count)
    {tail : List Row} (rest : (W e m a) (.p8 (i+1)) tail) :
    (W e m a) (.p12 i) (saveRowPath i .amd ++ tail) := by
  intro s61 mem H61 M X R61_rdi R61_r12 R61_r13 R61_r15 R61_r14 R61_rcx R61_rdx R61_rsi R61_rax
  have hs := entrySaved ha he
  obtain ⟨s62,E62⟩ : ∃ t, t = step i61 s61 := ⟨_,rfl⟩
  have L61 : (s61.regs.get .r12 + 16) = addr (row a i+16) := by
    rw [R61_r12] <;> simp [field,addr,BitVec.ofNat_add,BitVec.add_assoc] <;> rfl
  have A61 : fnAccessOf i61 s61 = [⟨true,addr (row a i+16),8⟩] := by
    simp [fnAccessOf,fnDataAccesses,dataAccesses,operandAccess,i61,Ea.addr,Ea.offset]
    simpa [addr,BitVec.add_assoc] using L61
  have F62 := prepend ha H61.live H61.pc (loaded ha H61 M) (op := i61) rfl (by change 228 ≤ 336;decide)
    E62 rfl rfl rfl A61 (heightAt H61.sp (by decide))
  obtain ⟨H62,K62⟩ := i61Write H61 E62
  rw [H61.memory,L61,R61_rax] at H62
  let m61 := mem.writeSize .q (addr (row a i+16)) (addr (newBalance a i))
  have w61 := storeWord (mem := mem) (hs.grantSavebal h0) (balance_lt a i)
  have M61 : Frame (frameMemory e).read a m61.read := M.put (hs.grantSavebal h0) w61
  obtain ⟨s63,E63⟩ : ∃ t, t = step i62 s62 := ⟨_,rfl⟩
  have L62 : (s62.regs.get .r12 + 24) = addr (row a i+24) := by
    rw [K62,R61_r12] <;> simp [field,addr,BitVec.ofNat_add,BitVec.add_assoc] <;> rfl
  have A62 : fnAccessOf i62 s62 = [⟨true,addr (row a i+24),8⟩] := by
    simp [fnAccessOf,fnDataAccesses,dataAccesses,operandAccess,i62,Ea.addr,Ea.offset]
    simpa [addr,BitVec.add_assoc] using L62
  have F63 := prepend ha H62.live H62.pc (loaded ha H62 M61) (op := i62) rfl (by change 233 ≤ 336;decide)
    E63 rfl rfl rfl A62 (heightAt H62.sp (by decide))
  obtain ⟨H63,K63⟩ := i62Write H62 E63
  rw [H62.memory,L62,K62,R61_rsi] at H63
  let m62 := m61.writeSize .q (addr (row a i+24)) (addr (newFlags a i))
  have w62 := storeWord (mem := m61) (hs.grantSaveflags h0) (flags_lt a i)
  have M62 : Frame (frameMemory e).read a m62.read := M61.put (hs.grantSaveflags h0) w62
  obtain ⟨s64,E64⟩ : ∃ t, t = step i63 s63 := ⟨_,rfl⟩
  have F64 := prepend ha H63.live H63.pc (loaded ha H63 M62) (op := i63) rfl (by change 237 ≤ 336;decide)
    E64 rfl rfl rfl (items := []) rfl (heightAt H63.sp (by decide))
  obtain ⟨H64,U64,K64⟩ := i63Write H63 E64
  have R64_r12 : s64.regs.get .r12 = addr (row a (i+1)) := by
    rw [U64,K63,K62,R61_r12]
    simp only [record,row,Nat.mul_succ,← Nat.add_assoc,addr,BitVec.ofNat_add] <;> rfl
  obtain ⟨s65,E65⟩ : ∃ t, t = step i64 s64 := ⟨_,rfl⟩
  have F65 := prepend ha H64.live H64.pc (loaded ha H64 M62) (op := i64) rfl (by change 240 ≤ 336;decide)
    E65 rfl rfl rfl (items := []) rfl (heightAt H64.sp (by decide))
  obtain ⟨H65,U65,K65⟩ := i64Write H64 E65
  have R65_rdx : s65.regs.get .rdx = addr (i+1) := by
    rw [U65,K64 .rdx (by decide),K63,K62,R61_rdx]
    simp only [record,row,Nat.mul_succ,← Nat.add_assoc,addr,BitVec.ofNat_add] <;> rfl
  obtain ⟨s66,E66⟩ : ∃ t, t = step i65 s65 := ⟨_,rfl⟩
  have F66 := prepend ha H65.live H65.pc (loaded ha H65 M62) (op := i65) rfl (by change 242 ≤ 336;decide)
    E66 rfl rfl rfl (items := []) rfl (heightAt H65.sp (by decide))
  obtain ⟨H66,K66⟩ := jump65 ha H65 M62 E66
  have done := rest s66 m62 H66 M62 (Filled.push hs X h0 w61 w62)
    (by rw [K66,K65 .rdi (by decide),K64 .rdi (by decide),K63,K62,R61_rdi])
    (by rw [K66,K65 .r12 (by decide),R64_r12])
    (by rw [K66,K65 .r13 (by decide),K64 .r13 (by decide),K63,K62,R61_r13])
    (by rw [K66,K65 .r15 (by decide),K64 .r15 (by decide),K63,K62,R61_r15])
    (by rw [K66,K65 .r14 (by decide),K64 .r14 (by decide),K63,K62,R61_r14])
    (by rw [K66,K65 .rcx (by decide),K64 .rcx (by decide),K63,K62,R61_rcx])
    (by rw [K66,R65_rdx])
  have run65 := F66 done
  have run64 := F65 run65
  have run63 := F64 run64
  have run62 := F63 run63
  have run61 := F62 run62
  exact run61

theorem copyCheckpoint (ha : admitted e m a) (he : Entry m a)
    {tail : List Row} (rest : (W e m a) (.p14) tail) :
    (W e m a) (.p13) (copyCheckpointPath .amd ++ tail) := by
  intro s66 mem H66 M X R66_rdi
  have hs := entrySaved ha he
  have C0 : Copied a 0 mem.read := ⟨X,by intros; omega⟩
  obtain ⟨s67,E67⟩ : ∃ t, t = step i66 s66 := ⟨_,rfl⟩
  have F67 := prepend ha H66.live H66.pc (loaded ha H66 M) (op := i66) rfl (by change 249 ≤ 336;decide)
    E67 rfl rfl rfl (items := []) rfl (heightAt H66.sp (by decide))
  obtain ⟨H67,U67,K67⟩ := i66Write H66 E67
  have R67_rax : s67.regs.get .rax = addr (a.store+216) := by
    rw [U67,R66_rdi]
    exact (BitVec.ofNat_add _ _).symm
  obtain ⟨s68,E68⟩ : ∃ t, t = step i67 s67 := ⟨_,rfl⟩
  have F68 := prepend ha H67.live H67.pc (loaded ha H67 M) (op := i67) rfl (by change 253 ≤ 336;decide)
    E68 rfl rfl rfl (items := []) rfl (heightAt H67.sp (by decide))
  obtain ⟨H68,U68,K68⟩ := i67Write H67 E68
  have R68_rcx : s68.regs.get .rcx = addr (a.store+24) := by
    rw [U68,K67 .rdi (by decide),R66_rdi]
    exact (BitVec.ofNat_add _ _).symm
  obtain ⟨s69,E69⟩ : ∃ t, t = step i68 s68 := ⟨_,rfl⟩
  have L68 : (s68.regs.get .rcx) = addr (a.store+24+8*0) := by
    rw [R68_rcx] <;> simp [field,addr,BitVec.ofNat_add,BitVec.add_assoc] <;> rfl
  have A68 : fnAccessOf i68 s68 = [⟨false,addr (a.store+24+8*0),16⟩] := by
    simp [fnAccessOf,fnDataAccesses,dataAccesses,operandAccess,i68,Ea.addr,Ea.offset]
    simpa [addr,BitVec.add_assoc] using L68
  have F69 := prepend ha H68.live H68.pc (loaded ha H68 M) (op := i68) rfl (by change 257 ≤ 336;decide)
    E69 rfl rfl rfl A68 (heightAt H68.sp (by decide))
  obtain ⟨H69,K69,D69,Y69⟩ := i68Write H68 E69
  have V69 : s69.getXmm .x0 = pair a 0 := by
    rw [D69,L68]; exact readPair hs M H68.memory _ (by decide)
  obtain ⟨s70,E70⟩ : ∃ t, t = step i69 s69 := ⟨_,rfl⟩
  have L69 : (s69.regs.get .rcx + 16) = addr (a.store+24+8*2) := by
    rw [K69,R68_rcx] <;> simp [field,addr,BitVec.ofNat_add,BitVec.add_assoc] <;> rfl
  have A69 : fnAccessOf i69 s69 = [⟨false,addr (a.store+24+8*2),16⟩] := by
    simp [fnAccessOf,fnDataAccesses,dataAccesses,operandAccess,i69,Ea.addr,Ea.offset]
    simpa [addr,BitVec.add_assoc] using L69
  have F70 := prepend ha H69.live H69.pc (loaded ha H69 M) (op := i69) rfl (by change 262 ≤ 336;decide)
    E70 rfl rfl rfl A69 (heightAt H69.sp (by decide))
  obtain ⟨H70,K70,D70,Y70⟩ := i69Write H69 E70
  have V70 : s70.getXmm .x1 = pair a 2 := by
    rw [D70,L69]; exact readPair hs M H69.memory _ (by decide)
  obtain ⟨s71,E71⟩ : ∃ t, t = step i70 s70 := ⟨_,rfl⟩
  have L70 : (s70.regs.get .rax) = addr (a.store+216+8*0) := by
    rw [K70,K69,K68 .rax (by decide),R67_rax] <;> simp [field,addr,BitVec.ofNat_add,BitVec.add_assoc] <;> rfl
  have A70 : fnAccessOf i70 s70 = [⟨true,addr (a.store+216+8*0),16⟩] := by
    simp [fnAccessOf,fnDataAccesses,dataAccesses,operandAccess,i70,Ea.addr,Ea.offset]
    simpa [addr,BitVec.add_assoc] using L70
  have F71 := prepend ha H70.live H70.pc (loaded ha H70 M) (op := i70) rfl (by change 266 ≤ 336;decide)
    E71 rfl rfl rfl A70 (heightAt H70.sp (by decide))
  obtain ⟨H71,K71,Y71⟩ := i70Write H70 E71 (Y70.trans V69) L70
  let m0 := mem.writeSize .q (addr (a.store+216+8*0)) (addr ((a.checkpoint 0).toNat))
  have w0 := storeWord (mem := mem) (hs.grantDst (i := 0) (by decide)) (UInt64.toNat_lt (a.checkpoint 0))
  have M0 : Frame (frameMemory e).read a m0.read := M.put (hs.grantDst (i := 0) (by decide)) w0
  have C1 := Copied.next hs C0 (by decide) w0
  let m1 := m0.writeSize .q (addr (a.store+216+8*1)) (addr ((a.checkpoint 1).toNat))
  have w1 := storeWord (mem := m0) (hs.grantDst (i := 1) (by decide)) (UInt64.toNat_lt (a.checkpoint 1))
  have M1 : Frame (frameMemory e).read a m1.read := M0.put (hs.grantDst (i := 1) (by decide)) w1
  have C2 := Copied.next hs C1 (by decide) w1
  obtain ⟨s72,E72⟩ : ∃ t, t = step i71 s71 := ⟨_,rfl⟩
  have L71 : (s71.regs.get .rax + 16) = addr (a.store+216+8*2) := by
    rw [K71,K70,K69,K68 .rax (by decide),R67_rax] <;> simp [field,addr,BitVec.ofNat_add,BitVec.add_assoc] <;> rfl
  have A71 : fnAccessOf i71 s71 = [⟨true,addr (a.store+216+8*2),16⟩] := by
    simp [fnAccessOf,fnDataAccesses,dataAccesses,operandAccess,i71,Ea.addr,Ea.offset]
    simpa [addr,BitVec.add_assoc] using L71
  have F72 := prepend ha H71.live H71.pc (loaded ha H71 M1) (op := i71) rfl (by change 271 ≤ 336;decide)
    E72 rfl rfl rfl A71 (heightAt H71.sp (by decide))
  obtain ⟨H72,K72,Y72⟩ := i71Write H71 E72 (Y71.trans V70) L71
  let m2 := m1.writeSize .q (addr (a.store+216+8*2)) (addr ((a.checkpoint 2).toNat))
  have w2 := storeWord (mem := m1) (hs.grantDst (i := 2) (by decide)) (UInt64.toNat_lt (a.checkpoint 2))
  have M2 : Frame (frameMemory e).read a m2.read := M1.put (hs.grantDst (i := 2) (by decide)) w2
  have C3 := Copied.next hs C2 (by decide) w2
  let m3 := m2.writeSize .q (addr (a.store+216+8*3)) (addr ((a.checkpoint 3).toNat))
  have w3 := storeWord (mem := m2) (hs.grantDst (i := 3) (by decide)) (UInt64.toNat_lt (a.checkpoint 3))
  have M3 : Frame (frameMemory e).read a m3.read := M2.put (hs.grantDst (i := 3) (by decide)) w3
  have C4 := Copied.next hs C3 (by decide) w3
  obtain ⟨s73,E73⟩ : ∃ t, t = step i72 s72 := ⟨_,rfl⟩
  have L72 : (s72.regs.get .rcx + 32) = addr (a.store+24+8*4) := by
    rw [K72,K71,K70,K69,R68_rcx] <;> simp [field,addr,BitVec.ofNat_add,BitVec.add_assoc] <;> rfl
  have A72 : fnAccessOf i72 s72 = [⟨false,addr (a.store+24+8*4),8⟩] := by
    simp [fnAccessOf,fnDataAccesses,dataAccesses,operandAccess,i72,Ea.addr,Ea.offset]
    simpa [addr,BitVec.add_assoc] using L72
  have Q72 : s72.mem.readSize .q (s72.regs.get .rcx + 32) = addr ((a.checkpoint 4).toNat) := by
    rw [L72,H72.memory,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (hs.grantSrc (i := 4) (by decide)).fit,
      M3.source hs (j := 4) (by decide)] <;> rfl
  have F73 := prepend ha H72.live H72.pc (loaded ha H72 M3) (op := i72) rfl (by change 275 ≤ 336;decide)
    E73 rfl rfl rfl A72 (heightAt H72.sp (by decide))
  obtain ⟨H73,U73,K73⟩ := i72Write H72 E73
  have R73_r11 : s73.regs.get .r11 = addr ((a.checkpoint 4).toNat) := by
    rw [U73,Q72]
  obtain ⟨s74,E74⟩ : ∃ t, t = step i73 s73 := ⟨_,rfl⟩
  have L73 : (s73.regs.get .rax + 32) = addr (a.store+216+8*4) := by
    rw [K73 .rax (by decide),K72,K71,K70,K69,K68 .rax (by decide),R67_rax] <;> simp [field,addr,BitVec.ofNat_add,BitVec.add_assoc] <;> rfl
  have A73 : fnAccessOf i73 s73 = [⟨true,addr (a.store+216+8*4),8⟩] := by
    simp [fnAccessOf,fnDataAccesses,dataAccesses,operandAccess,i73,Ea.addr,Ea.offset]
    simpa [addr,BitVec.add_assoc] using L73
  have F74 := prepend ha H73.live H73.pc (loaded ha H73 M3) (op := i73) rfl (by change 279 ≤ 336;decide)
    E74 rfl rfl rfl A73 (heightAt H73.sp (by decide))
  obtain ⟨H74,K74⟩ := i73Write H73 E74
  rw [H73.memory,L73,R73_r11] at H74
  let m4 := m3.writeSize .q (addr (a.store+216+8*4)) (addr ((a.checkpoint 4).toNat))
  have w4 := storeWord (mem := m3) (hs.grantDst (i := 4) (by decide)) (UInt64.toNat_lt (a.checkpoint 4))
  have M4 : Frame (frameMemory e).read a m4.read := M3.put (hs.grantDst (i := 4) (by decide)) w4
  have C5 := Copied.next hs C4 (by decide) w4
  have done := rest s74 m4 H74 M4 C5.finish
  have run73 := F74 done
  have run72 := F73 run73
  have run71 := F72 run72
  have run70 := F71 run71
  have run69 := F70 run70
  have run68 := F69 run69
  have run67 := F68 run68
  have run66 := F67 run67
  exact run66

theorem succeed (ha : admitted e m a) (he : Entry m a)
    (h0 : Status.OK = status a) :
    (W e m a) (.p14) (succeedPath .amd) := by
  intro s74 mem H74 M X
  have hs := entrySaved ha he
  obtain ⟨s75,E75⟩ : ∃ t, t = step i74 s74 := ⟨_,rfl⟩
  have F75 := prepend ha H74.live H74.pc (loaded ha H74 M) (op := i74) rfl (by change 281 ≤ 336;decide)
    E75 rfl rfl rfl (items := []) rfl (heightAt H74.sp (by decide))
  obtain ⟨H75,U75,K75⟩ := i74Write H74 E75
  have R75_rax : s75.regs.get .rax = addr (0) := by
    rw [U75] <;> rfl
  have done := depart ha H75 M R75_rax
    ⟨h0,fun _ => X⟩ (fun bad => (bad rfl).elim)
    (by decide) rfl rfl rfl rfl rfl rfl rfl rfl
  have run74 := F75 done
  exact run74

theorem failOverflow (ha : admitted e m a) (he : Entry m a)
    (h0 : Status.INVALID_OVERFLOW = status a) :
    (W e m a) (.p15) (failOverflowPath .amd) := by
  intro s83 H83
  have M := untouched e a
  have hs := entrySaved ha he
  obtain ⟨s84,E84⟩ : ∃ t, t = step i83 s83 := ⟨_,rfl⟩
  have F84 := prepend ha H83.live H83.pc (loaded ha H83 M) (op := i83) rfl (by change 301 ≤ 336;decide)
    E84 rfl rfl rfl (items := []) rfl (heightAt H83.sp (by decide))
  obtain ⟨H84,U84,K84⟩ := i83Write H83 E84
  have R84_rax : s84.regs.get .rax = addr (4) := by
    rw [U84] <;> rfl
  have done := depart ha H84 M R84_rax
    ⟨h0,fun bad => by contradiction⟩ (fun _ _ hq => frameRead ha (.inl hq))
    (by decide) rfl rfl rfl rfl rfl rfl rfl rfl
  have run83 := F84 done
  exact run83

theorem failShort (ha : admitted e m a) (he : Entry m a)
    (h0 : Status.BUFFER_TOO_SMALL = status a) :
    (W e m a) (.p16) (failShortPath .amd) := by
  intro s92 H92
  have M := untouched e a
  have hs := entrySaved ha he
  obtain ⟨s93,E93⟩ : ∃ t, t = step i92 s92 := ⟨_,rfl⟩
  have F93 := prepend ha H92.live H92.pc (loaded ha H92 M) (op := i92) rfl (by change 321 ≤ 336;decide)
    E93 rfl rfl rfl (items := []) rfl (heightAt H92.sp (by decide))
  obtain ⟨H93,U93,K93⟩ := i92Write H92 E93
  have R93_rax : s93.regs.get .rax = addr (1) := by
    rw [U93] <;> rfl
  have done := depart ha H93 M R93_rax
    ⟨h0,fun bad => by contradiction⟩ (fun _ _ hq => frameRead ha (.inl hq))
    (by decide) rfl rfl rfl rfl rfl rfl rfl rfl
  have run92 := F93 done
  exact run92


end Lantern.X86_64.StoreJustifiedCheckpointState
