import LanternProofs.X86_64.lantern_get_matching_target_attestations.Scan

namespace Lantern.Proofs.X86_64.lantern_get_matching_target_attestations

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.GetMatchingTargetAttestations Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 4800000


private theorem lookup {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (ok : Recent a) (cap : need a ≤ a.room) (ne : a.count ≠ 0)
    (s79 : Cpu) (H79 : At e s79 79 e.cpu.mem)
    (src : s79.regs.get .rdi = addr a.state) (dst : s79.regs.get .rdx = addr a.out)
    (ptr : s79.regs.get .r8 = addr (headAt a))
    (epoch : s79.regs.get .rax = addr a.query.toNat) (len : s79.regs.get .rsi = addr a.count)
    (num : s79.regs.get .r10 = 0) :
    Runs e m a s79 (rootLog e m a) (rootData e m a) := by
  have hb := he.bounds
  have hn := he.num
  have init : bytesLoaded (imageBytes (shape a)) e.base e.cpu.mem := by rw [← ha.1.loaded];exact ha.2.loaded
  obtain ⟨s83,eq79⟩ : ∃ t, t = step (i79 (shape a)) s79 := ⟨_,rfl⟩
  obtain ⟨H83,set79,keep79⟩ := i79Write (shape a) H79 eq79
  obtain ⟨s87,eq83⟩ : ∃ t, t = step i83 s83 := ⟨_,rfl⟩
  obtain ⟨H87,regs83,flags83⟩ := i83Write H83 eq83
  have bound := recent ok
  have presetBounds := sizes a
  have loc83 : s83.regs.get .rdi + addr 48 = addr (a.state+48) := by
    rw [keep79 _ (by decide),src,← BitVec.ofNat_add]
  have slot : s83.mem.readSize .q (s83.regs.get .rdi + addr 48) = addr a.slot.toNat := by
    rw [loc83,H83.memory,readSize_q_eq_ofNat_u64At _ m _ ha.2.memory (by unfold Fits;omega),he.slotEq]
  have scale : s83.regs.get .rax = addr (first a) := by rw [set79,epoch,scaledSlot]
  have obs83 : accessOf i83 s83 = [⟨false,addr (a.state+48),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i83,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc83
  obtain ⟨s93,eq87⟩ : ∃ t, t = step i87 s87 := ⟨_,rfl⟩
  have test : Cc.eval .ae s87.flags = decide (¬(first a < a.slot.toNat)) := by
    rw [flags83]
    apply Bool.eq_iff_iff.mpr
    simp only [Cpu.setFlags,Cc.eval,Flags.sub,Flags.subCF,uval_q,scale,slot,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (bound.2.2),Nat.mod_eq_of_lt (a.slot.toNat_lt),Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
  obtain ⟨H93,regs87⟩ := jump87 ha init H87 eq87 _ test
  simp only [ite_not] at H93
  have rest : Runs e m a s93 (if first a < a.slot.toNat then
      (e.base+addr 93,(i93 (shape a))) :: (e.base+addr 100,i100) :: (e.base+addr 103,i103) :: (if first a+hist a < 2^64 then (e.base+addr 105,(i105 (shape a))) :: (e.base+addr 111,i111) :: (e.base+addr 114,i114) :: (e.base+addr 118,i118) :: (e.base+addr 126,i126) :: (e.base+addr 129,i129) :: loopLog e m a 0 a.count
        else overLog e) else lateLog e)
      (if first a < a.slot.toNat then (if first a+hist a < 2^64 then
        ⟨false,addr (headAt a),8⟩ :: loopData e m a 0 a.count else returnData e) else returnData e) := by
    by_cases early : first a < a.slot.toNat
    case neg =>
      simp only [ite_eq_right early] at H93 ⊢
      let s223 := s93
      have H223 : At e s223 223 e.cpu.mem := H93
      obtain ⟨s228,eq223⟩ : ∃ t, t = step i223 s223 := ⟨_,rfl⟩
      obtain ⟨H228,set223,keep223⟩ := i223Write H223 eq223
      have rest := done he ha 228 (by cases shape a <;> decide) (by cases shape a <;> decide) _ H228 init (by rw [set223,show e.cpu.mem.read = m from funext ha.2.memory];exact unavailable he ok cap ne early)
      have run223 := prepend ha H223 (loaded ha H223) (op := i223) (by cases shape a <;> decide) (by cases shape a <;> decide) eq223 rfl rfl rfl (items := []) rfl rest
      exact run223
    simp only [ite_eq_left early] at H93 ⊢
    obtain ⟨s100,eq93⟩ : ∃ t, t = step (i93 (shape a)) s93 := ⟨_,rfl⟩
    obtain ⟨H100,set93,keep93⟩ := i93Write (shape a) H93 eq93
    obtain ⟨s103,eq100⟩ : ∃ t, t = step i100 s100 := ⟨_,rfl⟩
    obtain ⟨H103,regs100,flags100⟩ := i100Write H100 eq100
    have threshold : s100.regs.get .r11 = addr (2^64-hist a) := set93
    have f : s100.regs.get .rax = addr (first a) := by rw [keep93 _ (by decide),regs87,regs83,scale]
    obtain ⟨s105,eq103⟩ : ∃ t, t = step i103 s103 := ⟨_,rfl⟩
    have test : Cc.eval .ae s103.flags = decide (¬(first a < 2^64-hist a)) := by
      rw [flags100]
      apply Bool.eq_iff_iff.mpr
      simp only [Cpu.setFlags,Cc.eval,Flags.sub,Flags.subCF,uval_q,f,threshold,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (bound.2.2),Nat.mod_eq_of_lt (show 2^64-hist a < 2^64 by omega),Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
    obtain ⟨H105,regs103⟩ := jump103 ha init H103 eq103 _ test
    simp only [ite_not] at H105
    simp only [show (first a < 2^64-hist a) ↔ (first a+hist a < 2^64) by omega] at H105
    have rest : Runs e m a s105 (if first a+hist a < 2^64 then (e.base+addr 105,(i105 (shape a))) :: (e.base+addr 111,i111) :: (e.base+addr 114,i114) :: (e.base+addr 118,i118) :: (e.base+addr 126,i126) :: (e.base+addr 129,i129) :: loopLog e m a 0 a.count else overLog e)
        (if first a+hist a < 2^64 then ⟨false,addr (headAt a),8⟩ :: loopData e m a 0 a.count else returnData e) := by
      by_cases safe : first a+hist a < 2^64
      case neg =>
        simp only [ite_eq_right safe] at H105 ⊢
        let s229 := s105
        have H229 : At e s229 229 e.cpu.mem := H105
        obtain ⟨s234,eq229⟩ : ∃ t, t = step i229 s229 := ⟨_,rfl⟩
        obtain ⟨H234,set229,keep229⟩ := i229Write H229 eq229
        have rest := done he ha 234 (by cases shape a <;> decide) (by cases shape a <;> decide) _ H234 init (by rw [set229,show e.cpu.mem.read = m from funext ha.2.memory];exact overflow he ok cap ne early safe)
        have run229 := prepend ha H229 (loaded ha H229) (op := i229) (by cases shape a <;> decide) (by cases shape a <;> decide) eq229 rfl rfl rfl (items := []) rfl rest
        exact run229
      simp only [ite_eq_left safe] at H105 ⊢
      obtain ⟨s111,eq105⟩ : ∃ t, t = step (i105 (shape a)) s105 := ⟨_,rfl⟩
      obtain ⟨H111,set105,keep105⟩ := i105Write (shape a) H105 eq105
      obtain ⟨s114,eq111⟩ : ∃ t, t = step i111 s111 := ⟨_,rfl⟩
      obtain ⟨H114,set111,keep111⟩ := i111Write H111 eq111
      obtain ⟨s118,eq114⟩ : ∃ t, t = step i114 s114 := ⟨_,rfl⟩
      obtain ⟨H118,set114,keep114⟩ := i114Write H114 eq114
      obtain ⟨s126,eq118⟩ : ∃ t, t = step i118 s118 := ⟨_,rfl⟩
      obtain ⟨H126,set118,keep118⟩ := i118Write H118 eq118
      obtain ⟨s129,eq126⟩ : ∃ t, t = step i126 s126 := ⟨_,rfl⟩
      obtain ⟨H129,set126,keep126⟩ := i126Write H126 eq126
      obtain ⟨s132,eq129⟩ : ∃ t, t = step i129 s129 := ⟨_,rfl⟩
      obtain ⟨H132,set129,keep129⟩ := i129Write H129 eq129
      have mask : s111.regs.get .r11 = addr (hist a-1) := set105
      have off : s118.regs.get .rax = addr (32*(first a % hist a)) := by
        rw [set114,set111,mask,keep105 _ (by decide),regs103,regs100,f,masked ok,rootShift]
      have base : s118.regs.get .rdi = addr a.state := by rw [keep114 .rdi (by decide),keep111 .rdi (by decide),keep105 .rdi (by decide),regs103,regs100,keep93 .rdi (by decide),regs87,regs83,keep79 .rdi (by decide),src]
      have root : s126.regs.get .rcx = addr (rootAt a) := by
        rw [set118,base,off,← BitVec.ofNat_add,← BitVec.ofNat_add]
        unfold rootAt;congr 1;omega
      have loc126 : s126.regs.get .r8 = addr (headAt a) := by rw [keep118 .r8 (by decide),keep114 .r8 (by decide),keep111 .r8 (by decide),keep105 .r8 (by decide),regs103,regs100,keep93 .r8 (by decide),regs87,regs83,keep79 .r8 (by decide),ptr]
      have obs126 : accessOf i126 s126 = [⟨false,addr (headAt a),8⟩] := by
        simp [accessOf,dataAccesses,operandAccess,i126,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc126
      have cur : s129.regs.get .r8 = addr (pos a 0) := by
        rw [set126,loc126,H126.memory,readSize_q_eq_ofNat_u64At _ m _ ha.2.memory (by unfold Fits;omega)]
        exact congrArg addr he.layout.offsetEq
      have zero : s132.regs.get .r10 = 0 := by rw [keep129 .r10 (by decide),keep126 .r10 (by decide),keep118 .r10 (by decide),keep114 .r10 (by decide),keep111 .r10 (by decide),keep105 .r10 (by decide),regs103,regs100,keep93 .r10 (by decide),regs87,regs83,keep79 .r10 (by decide),num]
      have start' : Scanned m a 0 e.cpu.mem.read := by rw [show e.cpu.mem.read = m from funext ha.2.memory];exact start m a
      have rest := scanLoop he ha ok cap (.inr ⟨early,safe⟩) a.count 0 (by omega) _ init start' _ H132
        ⟨by rw [keep129 .rdi (by decide),keep126 .rdi (by decide),keep118 .rdi (by decide),base],
         by rw [keep129 .rdx (by decide),keep126 .rdx (by decide),keep118 .rdx (by decide),keep114 .rdx (by decide),keep111 .rdx (by decide),keep105 .rdx (by decide),regs103,regs100,keep93 .rdx (by decide),regs87,regs83,keep79 .rdx (by decide),dst],
         by rw [keep129 .rsi (by decide),keep126 .rsi (by decide),keep118 .rsi (by decide),keep114 .rsi (by decide),keep111 .rsi (by decide),keep105 .rsi (by decide),regs103,regs100,keep93 .rsi (by decide),regs87,regs83,keep79 .rsi (by decide),len],
         by rw [keep129 .r8 (by decide),cur],set129,by rw [keep129 .rcx (by decide),keep126 .rcx (by decide),root],zero⟩
      have run129 := prepend ha H129 (loaded ha H129) (op := i129) (by cases shape a <;> decide) (by cases shape a <;> decide) eq129 rfl rfl rfl (items := []) rfl rest
      have run126 := prepend ha H126 (loaded ha H126) (op := i126) (by cases shape a <;> decide) (by cases shape a <;> decide) eq126 rfl rfl rfl obs126 run129
      have run118 := prepend ha H118 (loaded ha H118) (op := i118) (by cases shape a <;> decide) (by cases shape a <;> decide) eq118 rfl rfl rfl (items := []) rfl run126
      have run114 := prepend ha H114 (loaded ha H114) (op := i114) (by cases shape a <;> decide) (by cases shape a <;> decide) eq114 rfl rfl rfl (items := []) rfl run118
      have run111 := prepend ha H111 (loaded ha H111) (op := i111) (by cases shape a <;> decide) (by cases shape a <;> decide) eq111 rfl rfl rfl (items := []) rfl run114
      have run105 := prepend ha H105 (loaded ha H105) (op := (i105 (shape a))) (by cases shape a <;> decide) (by cases shape a <;> decide) eq105 rfl rfl rfl (items := []) rfl run111
      exact run105
    have run103 := prepend ha H103 (loaded ha H103) (op := i103) (by cases shape a <;> decide) (by cases shape a <;> decide) eq103 rfl rfl rfl (items := []) rfl rest
    have run100 := prepend ha H100 (loaded ha H100) (op := i100) (by cases shape a <;> decide) (by cases shape a <;> decide) eq100 rfl rfl rfl (items := []) rfl run103
    have run93 := prepend ha H93 (loaded ha H93) (op := (i93 (shape a))) (by cases shape a <;> decide) (by cases shape a <;> decide) eq93 rfl rfl rfl (items := []) rfl run100
    exact run93
  have run87 := prepend ha H87 (loaded ha H87) (op := i87) (by cases shape a <;> decide) (by cases shape a <;> decide) eq87 rfl rfl rfl (items := []) rfl rest
  have run83 := prepend ha H83 (loaded ha H83) (op := i83) (by cases shape a <;> decide) (by cases shape a <;> decide) eq83 rfl rfl rfl obs83 run87
  have run79 := prepend ha H79 (loaded ha H79) (op := (i79 (shape a))) (by cases shape a <;> decide) (by cases shape a <;> decide) eq79 rfl rfl rfl (items := []) rfl run83
  exact run79

private theorem room {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (ok : Recent a) (cap : need a ≤ a.room)
    (s67 : Cpu) (H67 : At e s67 67 e.cpu.mem)
    (src : s67.regs.get .rdi = addr a.state) (dst : s67.regs.get .rdx = addr a.out)
    (ptr : s67.regs.get .r8 = addr (headAt a))
    (epoch : s67.regs.get .rax = addr a.query.toNat) (len : s67.regs.get .rsi = addr a.count) :
    Runs e m a s67 (roomLog e m a) (roomData e m a) := by
  have hb := he.bounds
  have hn := he.num
  have init : bytesLoaded (imageBytes (shape a)) e.base e.cpu.mem := by rw [← ha.1.loaded];exact ha.2.loaded
  obtain ⟨s70,eq67⟩ : ∃ t, t = step i67 s67 := ⟨_,rfl⟩
  obtain ⟨H70,set67,keep67⟩ := i67Write H67 eq67
  obtain ⟨s73,eq70⟩ : ∃ t, t = step i70 s70 := ⟨_,rfl⟩
  obtain ⟨H73,regs70,flags70⟩ := i70Write H70 eq70
  obtain ⟨s79,eq73⟩ : ∃ t, t = step i73 s73 := ⟨_,rfl⟩
  have zero : Cc.eval .e s73.flags = decide (a.count = 0) := by
    rw [flags70]
    simp only [Cpu.setFlags,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,trunc_q,
      BitVec.and_self,keep67 .rsi (by decide),len]
    apply Bool.eq_iff_iff.mpr
    simp [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show a.count < 2^64 by omega)]
  obtain ⟨H79,regs73⟩ := jump73 ha init H73 eq73 _ zero
  have dest : s79.regs.get .rdx = addr a.out := by rw [regs73,regs70,keep67 .rdx (by decide),dst]
  have num : s79.regs.get .r10 = 0 := by rw [regs73,regs70,set67]
  have rest : Runs e m a s79 (if a.count = 0 then doneLog e else rootLog e m a) (roomData e m a) := by
    unfold roomData
    by_cases ne : a.count = 0
    · simp only [ite_eq_left ne] at H79 ⊢
      have start' : Scanned m a a.count e.cpu.mem.read := by
        rw [ne,show e.cpu.mem.read = m from funext ha.2.memory];exact start m a
      exact finish he ha ok cap (.inl ne) init start' _ H79 dest (by rw [ne];exact num)
    · simp only [ite_eq_right ne] at H79 ⊢
      exact lookup he ha ok cap ne _ H79 (by rw [regs73,regs70,keep67 .rdi (by decide),src]) dest (by rw [regs73,regs70,keep67 .r8 (by decide),ptr])
        (by rw [regs73,regs70,keep67 .rax (by decide),epoch]) (by rw [regs73,regs70,keep67 .rsi (by decide),len]) num
  have run73 := prepend ha H73 (loaded ha H73) (op := i73) (by cases shape a <;> decide) (by cases shape a <;> decide) eq73 rfl rfl rfl (items := []) rfl rest
  have run70 := prepend ha H70 (loaded ha H70) (op := i70) (by cases shape a <;> decide) (by cases shape a <;> decide) eq70 rfl rfl rfl (items := []) rfl run73
  have run67 := prepend ha H67 (loaded ha H67) (op := i67) (by cases shape a <;> decide) (by cases shape a <;> decide) eq67 rfl rfl rfl (items := []) rfl run70
  exact run67

private theorem selectList {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (ok : Recent a) (s46 : Cpu) (H46 : At e s46 46 e.cpu.mem)
    (src : s46.regs.get .rdi = addr a.state) (dst : s46.regs.get .rdx = addr a.out)
    (ptr : s46.regs.get .r8 = addr (headAt a)) (epoch : s46.regs.get .rax = addr a.query.toNat) :
    Runs e m a s46 (selectedLog e m a) (selectedData e m a) := by
  have hb := he.bounds
  have hn := he.num
  obtain ⟨s50,eq46⟩ : ∃ t, t = step i46 s46 := ⟨_,rfl⟩
  obtain ⟨H50,set46,keep46⟩ := i46Write H46 eq46
  obtain ⟨s58,eq50⟩ : ∃ t, t = step i50 s50 := ⟨_,rfl⟩
  obtain ⟨H58,set50,keep50⟩ := i50Write H50 eq50
  obtain ⟨s61,eq58⟩ : ∃ t, t = step i58 s58 := ⟨_,rfl⟩
  obtain ⟨H61,regs58,flags58⟩ := i58Write H58 eq58
  have loc46 : s46.regs.get .r8 + addr 8 = addr (headAt a+8) := by rw [ptr,← BitVec.ofNat_add]
  have obs46 : accessOf i46 s46 = [⟨false,addr (headAt a+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i46,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc46
  have num : s50.regs.get .rsi = addr a.count := by
    rw [set46,loc46,H46.memory,readSize_q_eq_ofNat_u64At _ m _ ha.2.memory (by unfold Fits;omega)]
    exact congrArg addr he.layout.countEq
  have val : s58.regs.get .r11 = addr (need a) := by
    rw [set50,num];unfold addr need;rw [BitVec.ofNat_add,BitVec.ofNat_mul,BitVec.add_comm,BitVec.mul_comm];rfl
  have loc58 : s58.regs.get .rdx = addr a.out := by rw [keep50 .rdx (by decide),keep46 .rdx (by decide),dst]
  have obs58 : accessOf i58 s58 = [⟨false,addr (a.out),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i58,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc58
  have roomEq : s58.mem.readSize .q (s58.regs.get .rdx) = addr a.room := by
    rw [loc58,H58.memory,readSize_q_eq_ofNat_u64At _ m _ ha.2.memory (by unfold Fits;omega),he.sizeEq]
  have init : bytesLoaded (imageBytes (shape a)) e.base e.cpu.mem := by rw [← ha.1.loaded];exact ha.2.loaded
  obtain ⟨s67,eq61⟩ : ∃ t, t = step i61 s61 := ⟨_,rfl⟩
  have test : Cc.eval .b s61.flags = decide ((a.room < need a)) := by
    rw [flags58]
    apply Bool.eq_iff_iff.mpr
    simp only [Cpu.setFlags,Cc.eval,Flags.sub,Flags.subCF,uval_q,roomEq,val,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show a.room < 2^64 by rw [← he.sizeEq];exact GetCurrentEpoch.u64At_lt ..),Nat.mod_eq_of_lt (show need a < 2^64 by omega),Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
  obtain ⟨H67,regs61⟩ := jump61 ha init H61 eq61 _ test
  have rest : Runs e m a s67 (if a.room < need a then badLog e else roomLog e m a)
      (if a.room < need a then returnData e else roomData e m a) := by
    by_cases bad : a.room < need a
    · simp only [ite_eq_left bad] at H67 ⊢
      let s241 := s67
      have H241 : At e s241 241 e.cpu.mem := H67
      obtain ⟨s246,eq241⟩ : ∃ t, t = step i241 s241 := ⟨_,rfl⟩
      obtain ⟨H246,set241,keep241⟩ := i241Write H241 eq241
      have rest := done he ha 246 (by cases shape a <;> decide) (by cases shape a <;> decide) _ H246 init (by rw [set241,show e.cpu.mem.read = m from funext ha.2.memory];exact short m ok bad)
      have run241 := prepend ha H241 (loaded ha H241) (op := i241) (by cases shape a <;> decide) (by cases shape a <;> decide) eq241 rfl rfl rfl (items := []) rfl rest
      exact run241
    simp only [ite_eq_right bad] at H67 ⊢
    exact room he ha ok (by omega) _ H67
      (by rw [regs61,regs58,keep50 .rdi (by decide),keep46 .rdi (by decide),src]) (by rw [regs61,regs58,keep50 .rdx (by decide),keep46 .rdx (by decide),dst])
      (by rw [regs61,regs58,keep50 .r8 (by decide),keep46 .r8 (by decide),ptr]) (by rw [regs61,regs58,keep50 .rax (by decide),keep46 .rax (by decide),epoch]) (by rw [regs61,regs58,keep50 .rsi (by decide),num])
  have run61 := prepend ha H61 (loaded ha H61) (op := i61) (by cases shape a <;> decide) (by cases shape a <;> decide) eq61 rfl rfl rfl (items := []) rfl rest
  have run58 := prepend ha H58 (loaded ha H58) (op := i58) (by cases shape a <;> decide) (by cases shape a <;> decide) eq58 rfl rfl rfl obs58 run61
  have run50 := prepend ha H50 (loaded ha H50) (op := i50) (by cases shape a <;> decide) (by cases shape a <;> decide) eq50 rfl rfl rfl (items := []) rfl run58
  have run46 := prepend ha H46 (loaded ha H46) (op := i46) (by cases shape a <;> decide) (by cases shape a <;> decide) eq46 rfl rfl rfl obs46 run50
  exact run46

private theorem reject {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (bad : ¬Recent a) (s235 : Cpu) (H235 : At e s235 235 e.cpu.mem) :
    Runs e m a s235 (invalidLog e) (returnData e) := by
  have init : bytesLoaded (imageBytes (shape a)) e.base e.cpu.mem := by rw [← ha.1.loaded];exact ha.2.loaded
  obtain ⟨s240,eq235⟩ : ∃ t, t = step i235 s235 := ⟨_,rfl⟩
  obtain ⟨H240,set235,keep235⟩ := i235Write H235 eq235
  have rest := done he ha 240 (by cases shape a <;> decide) (by cases shape a <;> decide) _ H240 init (by rw [set235,show e.cpu.mem.read = m from funext ha.2.memory];exact invalid m bad)
  have run235 := prepend ha H235 (loaded ha H235) (op := i235) (by cases shape a <;> decide) (by cases shape a <;> decide) eq235 rfl rfl rfl (items := []) rfl rest
  exact run235

private theorem above (x y : Val) (f : Flags) :
    Cc.eval .a (Flags.sub .q x y f) = decide (y.toNat < x.toNat) := by
  simp only [Cc.eval,Flags.sub,Flags.subCF,uval_q,Flags.fromResult,Value.isZero,Flags.subResult,trunc_q]
  apply Bool.eq_iff_iff.mpr
  simp
  bv_omega

theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.cpu (trace e m a) (accesses e m a) := by
  have H0 : At e e.cpu 0 e.cpu.mem :=
    ⟨ha.2.live, by rw [← ha.1.offset]; exact ha.2.pc, rfl, fun _ _ _ _ _ _ _ _ _ _ => rfl, ha.2.direction, rfl⟩
  let s0 := e.cpu
  have state : s0.regs.get .rdi = addr a.state := ha.2.argValues 0 (by simp [argsList])
  have body : s0.regs.get .rsi = addr a.epoch := ha.2.argValues 1 (by simp [argsList])
  have hb := he.bounds

  have dst : s0.regs.get .rdx = addr a.out := ha.2.argValues 2 (by simp [argsList])
  have bq := a.query.toNat_lt
  have be := EpochBounds a
  have init : bytesLoaded (imageBytes (shape a)) e.base e.cpu.mem := by rw [← ha.1.loaded];exact ha.2.loaded

  obtain ⟨s4,eq0⟩ : ∃ t, t = step i0 s0 := ⟨_,rfl⟩
  obtain ⟨H4,set0,keep0⟩ := i0Write H0 eq0
  obtain ⟨s8,eq4⟩ : ∃ t, t = step (i4 (shape a)) s4 := ⟨_,rfl⟩
  obtain ⟨H8,set4,keep4⟩ := i4Write (shape a) H4 eq4
  obtain ⟨s11,eq8⟩ : ∃ t, t = step i8 s8 := ⟨_,rfl⟩
  obtain ⟨H11,set8,keep8⟩ := i8Write H8 eq8
  obtain ⟨s18,eq11⟩ : ∃ t, t = step (i11 (shape a)) s11 := ⟨_,rfl⟩
  obtain ⟨H18,set11,keep11⟩ := i11Write (shape a) H11 eq11
  obtain ⟨s21,eq18⟩ : ∃ t, t = step i18 s18 := ⟨_,rfl⟩
  obtain ⟨H21,regs18,flags18⟩ := i18Write H18 eq18
  have loc0 : s0.regs.get .rdi + addr 48 = addr (a.state+48) := by rw [state,← BitVec.ofNat_add]
  have loc8 : s8.regs.get .rsi = addr a.epoch := by rw [keep4 _ (by decide),keep0 _ (by decide),body]
  have obs0 : accessOf i0 s0 = [⟨false,addr (a.state+48),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i0,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc0
  have obs8 : accessOf i8 s8 = [⟨false,addr (a.epoch),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i8,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc8
  have query : s18.regs.get .rax = addr a.query.toNat := by
    rw [keep11 _ (by decide),set8,loc8,H8.memory,readSize_q_eq_ofNat_u64At _ m _ ha.2.memory he.queryFit,he.epochEq]
  have now : s18.regs.get .rcx = addr (current a) := by
    rw [keep11 _ (by decide),keep8 _ (by decide),set4,set0,loc0,H0.memory,
      readSize_q_eq_ofNat_u64At _ m _ ha.2.memory (by unfold Fits;omega),he.slotEq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt a.slot.toNat_lt,Nat.mod_eq_of_lt be.1];rfl
  have ptr : s18.regs.get .r8 = addr (curHead a) := by
    rw [set11,keep8 _ (by decide),keep4 _ (by decide),keep0 _ (by decide),state,← BitVec.ofNat_add];rfl
  obtain ⟨s23,eq21⟩ : ∃ t, t = step i21 s21 := ⟨_,rfl⟩
  have eq : Cc.eval .e s21.flags = decide (a.query.toNat = current a) := by
    rw [flags18];simp only [Cpu.setFlags,cc_eq,query,now,natEq _ _ bq be.1]
  obtain ⟨H23,regs21,flags21⟩ := jump21 ha init H21 eq21 _ eq
  have src : s23.regs.get .rdi = addr a.state := by rw [regs21,regs18,keep11 .rdi (by decide),keep8 .rdi (by decide),keep4 .rdi (by decide),keep0 .rdi (by decide),state]
  have out : s23.regs.get .rdx = addr a.out := by rw [regs21,regs18,keep11 .rdx (by decide),keep8 .rdx (by decide),keep4 .rdx (by decide),keep0 .rdx (by decide),dst]
  have rest : Runs e m a s23 (if a.query.toNat = current a then selectedLog e m a else olderLog e m a)
      (if a.query.toNat = prev a ∨ a.query.toNat = current a then selectedData e m a else returnData e) := by
    by_cases cur : a.query.toNat = current a
    · simp only [ite_eq_left cur,ite_eq_left (Or.inr cur : a.query.toNat = prev a ∨ a.query.toNat = current a)] at H23 ⊢
      exact selectList he ha (.inr cur) _ H23 src out (by unfold headAt;rw [regs21,regs18,ptr,ite_eq_left cur]) (by rw [regs21,regs18,query])
    simp only [ite_eq_right cur,olderLog] at H23 ⊢
    obtain ⟨s29,eq23⟩ : ∃ t, t = step i23 s23 := ⟨_,rfl⟩
    have gt : Cc.eval .a s23.flags = decide (current a < a.query.toNat) := by
      rw [flags21,flags18]
      simp only [Cpu.setFlags,above,query,now,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bq,Nat.mod_eq_of_lt be.1]
    obtain ⟨H29,regs23⟩ := jump23 ha init H23 eq23 _ gt
    have rest : Runs e m a s29 (if current a < a.query.toNat then invalidLog e else
        (e.base+addr 29,i29) :: (e.base+addr 33,i33) :: (e.base+addr 36,i36) :: (if a.query.toNat = prev a then (e.base+addr 42,i42) :: selectedLog e m a else invalidLog e))
        (if a.query.toNat = prev a ∨ a.query.toNat = current a then selectedData e m a else returnData e) := by
      by_cases future : current a < a.query.toNat
      · have bad : ¬(a.query.toNat = prev a ∨ a.query.toNat = current a) := by unfold prev;omega
        simp only [ite_eq_left future,ite_eq_right bad] at H29 ⊢
        exact reject he ha bad _ H29
      simp only [ite_eq_right future] at H29 ⊢
      obtain ⟨s33,eq29⟩ : ∃ t, t = step i29 s29 := ⟨_,rfl⟩
      obtain ⟨H33,set29,keep29⟩ := i29Write H29 eq29
      obtain ⟨s36,eq33⟩ : ∃ t, t = step i33 s33 := ⟨_,rfl⟩
      obtain ⟨H36,regs33,flags33⟩ := i33Write H33 eq33
      obtain ⟨s42,eq36⟩ : ∃ t, t = step i36 s36 := ⟨_,rfl⟩
      have pv : s33.regs.get .rcx = addr (prev a) := by
        rw [set29,regs23,regs21,regs18,now,show current a = prev a+1 by unfold prev;omega]
        unfold addr;rw [BitVec.ofNat_add];simp [BitVec.add_sub_cancel]
      have ne : Cc.eval .ne s36.flags = decide (a.query.toNat ≠ prev a) := by
        rw [flags33];simp only [Cpu.setFlags,neFlag,keep29 .rax (by decide),
          regs23,regs21,regs18,query,pv,natEq _ _ bq (by omega : prev a < 2^64),decide_not]
      obtain ⟨H42,regs36⟩ := jump36 ha init H36 eq36 _ ne
      have rest : Runs e m a s42 (if a.query.toNat = prev a then (e.base+addr 42,i42) :: selectedLog e m a else invalidLog e)
          (if a.query.toNat = prev a ∨ a.query.toNat = current a then selectedData e m a else returnData e) := by
        by_cases old : a.query.toNat = prev a
        · simp only [ite_eq_right (show ¬a.query.toNat ≠ prev a from fun ne => ne old),ite_eq_left old,ite_eq_left (Or.inl old : a.query.toNat = prev a ∨ a.query.toNat = current a)] at H42 ⊢
          obtain ⟨s46,eq42⟩ : ∃ t, t = step i42 s42 := ⟨_,rfl⟩
          obtain ⟨H46,set42,keep42⟩ := i42Write H42 eq42
          have ptr' : s46.regs.get .r8 = addr (headAt a) := by
            have rel : curHead a = headAt a+16 := by unfold headAt;rw [ite_eq_right cur];omega
            rw [set42,regs36,regs33,keep29 _ (by decide),regs23,regs21,regs18,ptr,rel]
            unfold addr;rw [BitVec.ofNat_add];simp [BitVec.add_sub_cancel]
          have rest := selectList he ha (.inl old) _ H46 (by rw [keep42 .rdi (by decide),regs36,regs33,keep29 .rdi (by decide),regs23,src]) (by rw [keep42 .rdx (by decide),regs36,regs33,keep29 .rdx (by decide),regs23,out]) ptr' (by rw [keep42 .rax (by decide),regs36,regs33,keep29 .rax (by decide),regs23,regs21,regs18,query])
          have run42 := prepend ha H42 (loaded ha H42) (op := i42) (by cases shape a <;> decide) (by cases shape a <;> decide) eq42 rfl rfl rfl (items := []) rfl rest
          exact run42
        · have bad : ¬(a.query.toNat = prev a ∨ a.query.toNat = current a) := by omega
          simp only [ite_eq_left old,ite_eq_right old,ite_eq_right bad] at H42 ⊢
          exact reject he ha bad _ H42
      have run36 := prepend ha H36 (loaded ha H36) (op := i36) (by cases shape a <;> decide) (by cases shape a <;> decide) eq36 rfl rfl rfl (items := []) rfl rest
      have run33 := prepend ha H33 (loaded ha H33) (op := i33) (by cases shape a <;> decide) (by cases shape a <;> decide) eq33 rfl rfl rfl (items := []) rfl run36
      have run29 := prepend ha H29 (loaded ha H29) (op := i29) (by cases shape a <;> decide) (by cases shape a <;> decide) eq29 rfl rfl rfl (items := []) rfl run33
      exact run29
    have run23 := prepend ha H23 (loaded ha H23) (op := i23) (by cases shape a <;> decide) (by cases shape a <;> decide) eq23 rfl rfl rfl (items := []) rfl rest
    exact run23
  have run21 := prepend ha H21 (loaded ha H21) (op := i21) (by cases shape a <;> decide) (by cases shape a <;> decide) eq21 rfl rfl rfl (items := []) rfl rest
  have run18 := prepend ha H18 (loaded ha H18) (op := i18) (by cases shape a <;> decide) (by cases shape a <;> decide) eq18 rfl rfl rfl (items := []) rfl run21
  have run11 := prepend ha H11 (loaded ha H11) (op := (i11 (shape a))) (by cases shape a <;> decide) (by cases shape a <;> decide) eq11 rfl rfl rfl (items := []) rfl run18
  have run8 := prepend ha H8 (loaded ha H8) (op := i8) (by cases shape a <;> decide) (by cases shape a <;> decide) eq8 rfl rfl rfl obs8 run11
  have run4 := prepend ha H4 (loaded ha H4) (op := (i4 (shape a))) (by cases shape a <;> decide) (by cases shape a <;> decide) eq4 rfl rfl rfl (items := []) rfl run8
  have run0 := prepend ha H0 (loaded ha H0) (op := i0) (by cases shape a <;> decide) (by cases shape a <;> decide) eq0 rfl rfl rfl obs0 run4
  exact run0
theorem allowed (e : Env) (m : Memory) (a : Args) (he : Entry m a) :
    Allowed e a (accesses e m a) := by
  have hb := he.bounds

  have ret : Allowed e a (returnData e) := by
    intro x hx
    exact .inl (List.mem_singleton.mp hx)
  have read (p n : Nat) (lo : a.state ≤ p) (up : p+n ≤ a.state+a.extent) :
      okAccess e a ⟨false,addr p,n⟩ :=
    .inr (.inl ⟨p,n,by unfold Fits;omega,by intro q hq;left;unfold Within at *;omega,rfl⟩)

  have hr := rootRange he
  have last (ok : Recent a) (cap : need a ≤ a.room) (good : Good a) : Allowed e a (doneData e a) := by
    have room : 24+8*a.count ≤ a.room := cap
    apply Allowed.add
    · apply ret.add
      exact .inr (.inr ⟨a.out+16,8,by unfold Fits;omega,
        by intro q hq;refine ⟨⟨ok,cap,good⟩,?_⟩;unfold Within at *;omega,rfl⟩)
    · exact .inr (.inr ⟨a.out+8,8,by unfold Fits;omega,
        by intro q hq;refine ⟨⟨ok,cap,good⟩,?_⟩;unfold Within at *;omega,rfl⟩)
  have loop (ok : Recent a) (cap : need a ≤ a.room) (good : Good a) (n i : Nat) (ct : i+n = a.count) :
      Allowed e a (loopData e m a i n) := by
    have room : a.out+24+8*a.count ≤ 2^64 := by unfold need at cap;omega
    induction n generalizing i with
    | zero => exact last ok cap good
    | succ n ih =>
      have hi : i < a.count := by omega
      have hc := he.range hi
      have hu := usedBound m a i
      have tail := ih (i+1) (by omega)
      let xs := loopData e m a (i+1) n
      have adv : Allowed e a (advanceData a i xs) := tail.add (read (cursor a i) 8 (by omega) (by omega))
      have emit : Allowed e a (putData m a i xs) := by
        apply adv.add
        exact .inr (.inr ⟨cell a (used m a i),8,by unfold Fits cell;omega,
          fun _ hq => writableCell (m := m) ok good cap hi hq,rfl⟩)
      have t3 : Allowed e a (test3Data m a i xs) := by
        unfold test3Data
        refine Allowed.add ?_ (read _ _ (by omega) (by omega))
        refine Allowed.add ?_ (read _ _ (by omega) (by omega))
        split
        · exact emit
        · exact adv
      have t2 : Allowed e a (test2Data m a i xs) := by
        unfold test2Data
        refine Allowed.add ?_ (read _ _ (by omega) (by omega))
        refine Allowed.add ?_ (read _ _ (by omega) (by omega))
        split
        · exact t3
        · exact adv
      have t1 : Allowed e a (test1Data m a i xs) := by
        unfold test1Data
        refine Allowed.add ?_ (read _ _ (by omega) (by omega))
        refine Allowed.add ?_ (read _ _ (by omega) (by omega))
        split
        · exact t2
        · exact adv
      have t0 : Allowed e a (test0Data m a i xs) := by
        unfold test0Data
        refine Allowed.add ?_ (read _ _ (by omega) (by omega))
        refine Allowed.add ?_ (read _ _ (by omega) (by omega))
        split
        · exact t1
        · exact adv
      exact t0
  unfold accesses
  refine Allowed.add ?_ (read _ _ (by omega) (by omega))
  refine Allowed.add ?_ (.inr (.inl ⟨a.epoch,8,he.queryFit,fun _ h => .inr (.inl h),rfl⟩))
  split
  · next ok =>
    unfold selectedData
    refine Allowed.add ?_ (read _ _ (by omega) (by omega))
    refine Allowed.add ?_ (.inr (.inl ⟨a.out,8,by unfold Fits;omega,fun _ h => .inr (.inr h),rfl⟩))
    split
    · exact ret
    · next enough =>
      have cap : need a ≤ a.room := by omega
      unfold roomData
      split
      · next hz => exact last ok cap (.inl hz)
      · unfold rootData
        refine Allowed.add ?_ (read _ _ (by omega) (by omega))
        split
        · next early =>
          split
          · next safe =>
            refine Allowed.add ?_ (read _ _ (by omega) (by omega))
            exact loop ok cap (.inr ⟨early,safe⟩) a.count 0 (by omega)
          · exact ret
        · exact ret
  · exact ret

private theorem dataAllowed {e : Env} {m : Memory} {a : Args} {obs : List (Cpu × Instr)}
    (him : Image e (shape a)) (he : Entry m a) (hacc : accessList obs = accesses e m a)
    (write : Bool) (q : Val) (hq : q ∈ dataBytes e write obs) :
    if write then contract.writable m a q else contract.readable m a q := by
  unfold dataBytes at hq
  rw [hacc] at hq
  have outside := (List.mem_filter.mp hq).2
  obtain ⟨x, hx, hp⟩ := List.mem_flatMap.mp (List.mem_filter.mp hq).1
  have hwrite := beq_iff_eq.mp (List.mem_filter.mp hx).2
  have hraw := (List.mem_filter.mp hx).1
  clear hx hq
  rcases allowed e m a he x hraw with rfl | ⟨d,n,fit,perm,rfl⟩ | ⟨d,n,fit,perm,rfl⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    have hstack := codeRetAddr e him j (List.mem_range.mp hj)
    simp [hstack] at outside
  all_goals
    rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    have h : j < n := List.mem_range.mp hj
    apply perm
    unfold Fits at fit
    unfold Within
    rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
private theorem stackExact {e : Env} {obs : List (Cpu × Instr)}
    (hsp : ∀ x ∈ obs, x.1.regs.get .rsp = e.cpu.regs.get .rsp) (hn : obs ≠ []) :
    stackUse e obs = 8 := by
  apply stackUse_eq_of_const e obs 8
  · intro x hx
    rw [hsp x hx, BitVec.add_comm, BitVec.add_sub_cancel]
    rfl
  · exact hn




theorem bounded (e : Env) (m : Memory) (a : Args) :
    (trace e m a).length ≤ stepBound m a ∧ observe e.cpu ((trace e m a).map Prod.snd) ≠ [] := by
  have loop (n i : Nat) : (loopLog e m a i n).length ≤ 6+19*n := by
    induction n generalizing i with
    | zero => exact Nat.le_refl _
    | succ n ih =>
      have := ih (i+1)
      simp only [loopLog,test0Log,test1Log,test2Log,test3Log,putLog,advanceLog,List.length_cons]
      (repeat' split) <;> simp only [List.length_cons] <;> omega
  constructor
  · have := loop a.count 0
    simp only [trace,badLog,olderLog,invalidLog,selectedLog,roomLog,rootLog,doneLog,lateLog,overLog,
      List.length_cons,stepBound]
    (repeat' split) <;> simp only [List.length_cons,List.length_nil] <;> omega
  · simp [trace,observe]

attribute [local irreducible] result
private theorem contractAt (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a)
    (tr : Log) (hlen : tr.length ≤ stepBound m a) (hn : observe e.cpu (tr.map Prod.snd) ≠ [])
    (h : Runs e m a e.cpu tr (accesses e m a)) :
    (∃ f run, machine.exec e f run) ∧
    ∀ f run, machine.exec e f run → spec.Guarantees .x86_64 stepBound (machine.stack e) m a run ∧ machine.returned e f := by
  obtain ⟨f, hr, hcl, hs, habi, hacc, hc, hsp⟩ := h
  refine ⟨⟨f, project e f tr, ⟨tr, hr, hcl, rfl⟩⟩, ?_⟩
  intro f' run ⟨tr', hr', hcl', hrun⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hr hcl hr' hcl'
  rw [hrun]
  have w := dataAllowed ha.1 he hacc true
  have r := dataAllowed ha.1 he hacc false
  have hh := stackExact hsp hn
  refine ⟨⟨?_,fun q hq => Or.inl (w q hq),fun q hq => Or.inl (r q hq),
    fun q hq _ _ => hs.2 q hq, fun _ _ h => False.elim h, fun _ => rfl, ?_, Nat.le_of_eq hh, hlen,rfl⟩,habi.1⟩
  · change result m a (f.regs.get .rax).toNat f.mem.read
    exact hs.1
  · intro c hmem
    change c ∈ calls e (observe e.cpu (tr.map Prod.snd)) at hmem
    rw [hc] at hmem
    exact (List.not_mem_nil hmem).elim

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a he ha
  obtain ⟨hlen,hn⟩ := bounded e m a
  exact contractAt e m a he ha _ hlen hn (execution e m a he ha)

private theorem sameData {e₁ e₂ : Env} {l₁ l₂ : List (Cpu × Instr)}
    (hpub : SamePublic e₁ e₂) (hacc : accessList l₁ = accessList l₂) (w : Bool) :
    dataBytes e₁ w l₁ = dataBytes e₂ w l₂ := by
  obtain ⟨base, text, _, bound, _, sp, _⟩ := hpub
  unfold dataBytes
  rw [hacc]
  simp only [stack, stackLow, Lantern.Proofs.X86_64.Contract.code, base, text, bound, sp]
  rfl
private theorem samePath {e₁ e₂ : Env} {m₁ m₂ : Memory} {a : Args}
    (he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    trace e₁ m₁ a = trace e₂ m₂ a ∧ accesses e₁ m₁ a = accesses e₂ m₂ a := by


  have eq : ∀ q, Within a.state a.extent q → m₁ q = m₂ q := fun q hq => hm q (.inl hq) (fun h => h)
  have loop (n i : Nat) (ct : i+n = a.count) : loopLog e₁ m₁ a i n = loopLog e₂ m₂ a i n ∧
      loopData e₁ m₁ a i n = loopData e₂ m₂ a i n := by
    induction n generalizing i with
    | zero => simp only [loopLog,doneLog,loopData,doneData,returnData,hp.1,hp.2.2.2.2.2.1,and_self]
    | succ n ih =>
      have hi : i < a.count := by omega
      obtain ⟨tr,da⟩ := ih (i+1) (by omega)
      rw [loopLog,loopLog,loopData,loopData,tr,da]
      simp only [test0Log,test1Log,test2Log,test3Log,putLog,advanceLog,test0Data,test1Data,test2Data,test3Data,
        putData,advanceData,hp.1,and_self,sameUsed he eq (Nat.le_of_lt hi),
        (sameInput he eq hi (by decide : 0 ≤ 24)).1,(sameInput he eq hi (by decide : 0 ≤ 24)).2,
        (sameInput he eq hi (by decide : 8 ≤ 24)).1,(sameInput he eq hi (by decide : 8 ≤ 24)).2,
        (sameInput he eq hi (by decide : 16 ≤ 24)).1,(sameInput he eq hi (by decide : 16 ≤ 24)).2,
        (sameInput he eq hi (by decide : 24 ≤ 24)).1,(sameInput he eq hi (by decide : 24 ≤ 24)).2]
  obtain ⟨tr,da⟩ := loop a.count 0 (by omega)
  simp only [trace,badLog,olderLog,invalidLog,selectedLog,roomLog,rootLog,doneLog,lateLog,overLog,
    accesses,selectedData,roomData,rootData,doneData,returnData,tr,da,hp.1,hp.2.2.2.2.2.1,and_self]
theorem publicTrace : contract.PublicTrace (machine) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ hpub hm hx₁ hx₂

  have u := execution e₁ m₁ a he₁ ha₁
  have v := execution e₂ m₂ a he₂ ha₂
  obtain ⟨ht,hd⟩ := samePath he₁ hpub hm
  generalize trace e₁ m₁ a = t₁ at u ht
  generalize trace e₂ m₂ a = t₂ at v ht
  generalize accesses e₁ m₁ a = x₁ at u hd
  generalize accesses e₂ m₂ a = x₂ at v hd
  obtain ⟨_,hw₁,hcl₁,_,_,hacc₁,hc₁,_⟩ := u
  obtain ⟨_,hw₂,hcl₂,_,_,hacc₂,hc₂,_⟩ := v
  obtain ⟨l₁, hr₁, hclose₁, hp₁⟩ := hx₁
  obtain ⟨l₂, hr₂, hclose₂, hp₂⟩ := hx₂
  obtain ⟨rfl, rfl⟩ := closes_unique hw₁ hcl₁ hr₁ hclose₁
  obtain ⟨rfl, rfl⟩ := closes_unique hw₂ hcl₂ hr₂ hclose₂
  have heq := hacc₁.trans (hd.trans hacc₂.symm)
  rw [hp₁, hp₂]
  exact ⟨sameData hpub heq false, sameData hpub heq true, hc₁.trans hc₂.symm, rfl,
    congrArg List.length ht⟩

def controlExecution (e : Env) (f : Cpu) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ l, Run e.fetch e.cpu l f ∧ closes 0 l = true ∧ pcs = l.map Prod.fst

abbrev ControlTrace : Prop := Lantern.Reference.GetMatchingTargetAttestations.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hpub hm hx₁ hx₂
  obtain ⟨q₁, hw₁, hcl₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨q₂, hw₂, hcl₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨l₁, hr₁, hclose₁, rfl⟩ := hx₁
  obtain ⟨l₂, hr₂, hclose₂, rfl⟩ := hx₂
  obtain ⟨rfl, rfl⟩ := closes_unique hw₁ hcl₁ hr₁ hclose₁
  obtain ⟨rfl, rfl⟩ := closes_unique hw₂ hcl₂ hr₂ hclose₂
  exact congrArg (List.map Prod.fst) (samePath he₁ hpub hm).1

set_option maxHeartbeats 7000000 in
theorem nonVacuity : ∃ e m a, spec.entry m a ∧ (machine).admissible e m a := by
  let base : Val := 0x1000
  let args : Args := ⟨.minimal,0x20000,0x40000,0x30000,0x8000,24,0,0,⟨#[],fun _ => 0⟩,⟨#[],fun _ => 0⟩⟩
  let mem : Mem := ((((mkCodeMem base (imageBytes .minimal)).write 0x20001 128).write 0x30000 24).write 0x30008 24)
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := (((Regs.set default .rdi (addr args.state)).set .rsi (addr args.epoch)).set .rdx (addr args.out)).set .rsp 0x10008 }
  let e : Env := ⟨base, (imageBytes .minimal).size, fetchAt (imageBytes .minimal) (instrAt .minimal) base, bytesLoaded (imageBytes .minimal) base,
    True, fun _ => "", c, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 8, 0⟩
  have ent : Entry mem.read args := by
    constructor
    all_goals try apply Lantern.Reference.GetMatchingSourceAttestations.Layout.mk
    all_goals first
      | (unfold Fits; decide)
      | (unfold Apart; decide)
      | (intro i hi;change i < 0 at hi;omega)
      | (decide +kernel)
  have hload : bytesLoaded (imageBytes .minimal) base mem := by
    exact ⟨by decide, by decide⟩
  have hstack (q : Val) (h : stack e q) : 0x10008 ≤ q.toNat ∧ q.toNat < 0x10010 := by
    change (q - (0x10008#64 + 8 - 8#64)).toNat < 8 at h
    rw [show (0x10008#64 + 8 - 8#64 : Val) = 0x10008#64 from rfl] at h
    bv_omega
  refine ⟨e, mem.read, args, ent, ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩, ?_⟩
  · refine { valid := trivial
             loaded := hload
             live := rfl
             pc := by simp [e, c]
             memory := fun _ => rfl
             argCount := by decide
             argFit := ?_
             argValues := ?_
             direction := rfl
             aligned := by decide
             stackFits := by decide
             returnCanonical := by decide
             stackApart := ?_
             dataApart := ?_
             codePerm := fun _ _ => ⟨trivial, trivial⟩
             stackPerm := fun _ _ => ⟨trivial, trivial⟩
             readPerm := fun _ _ => trivial
             writePerm := fun _ _ => ⟨trivial, trivial⟩ }
    · intro i hi; simp only [argsList, args, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl <;> decide
    · intro i hi
      have h : i = 0 ∨ i = 1 ∨ i = 2 := by change i < 3 at hi; omega
      rcases h with rfl | rfl | rfl <;> rfl
    · intro p hp; have h := hstack p hp
      refine ⟨?_, ?_, ?_⟩
      · change ¬((p - 0x1000#64).toNat < (imageBytes .minimal).size)
        rw [bodySize,show lengthOf .minimal = 247 by decide]; bv_omega
      · change ¬(Within 0x20000 0x8000 p ∨ Within 0x40000 8 p ∨ Within 0x30000 8 p)
        unfold Within
        omega
      · intro w;have hw := w.2;rw [show args.count = 0 by decide +kernel,show args.out = 0x30000 from rfl] at hw;unfold Within at hw;omega
    · intro p hp
      have hw := hp.2
      rw [show args.count = 0 by decide +kernel,show args.out = 0x30000 from rfl] at hw
      unfold Within at hw
      change ¬((p - 0x1000#64).toNat < (imageBytes .minimal).size)
      rw [bodySize,show lengthOf .minimal = 247 by decide]; bv_omega

end Lantern.Proofs.X86_64.lantern_get_matching_target_attestations

namespace Lantern.X86_64.lantern_get_matching_target_attestations

abbrev machine := Lantern.Proofs.X86_64.lantern_get_matching_target_attestations.machine
abbrev stepBound := Lantern.Proofs.X86_64.lantern_get_matching_target_attestations.stepBound

theorem equal : Lantern.Reference.GetMatchingTargetAttestations.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_get_matching_target_attestations.equal

theorem publicTrace : Lantern.Reference.GetMatchingTargetAttestations.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_get_matching_target_attestations.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.GetMatchingTargetAttestations.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_get_matching_target_attestations.nonVacuity

theorem controlTrace : Lantern.Proofs.X86_64.lantern_get_matching_target_attestations.ControlTrace :=
  Lantern.Proofs.X86_64.lantern_get_matching_target_attestations.controlTrace

end Lantern.X86_64.lantern_get_matching_target_attestations
