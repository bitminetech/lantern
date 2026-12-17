import LanternProofs.X86_64.lantern_is_valid_switch_to_compounding_request.Scan

namespace Lantern.Proofs.X86_64.lantern_is_valid_switch_to_compounding_request

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.IsValidSwitchToCompoundingRequest Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 4800000


private theorem exitTest {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    {i : Nat} (hi : i < a.count) (s221 : Cpu) (H221 : At e s221 221 e.cpu.mem)
    (dst : s221.regs.get .rdx = addr a.out) (cur : s221.regs.get .r8 = addr (cursor a i))
    (prefixOk : u8At m (cursor a i+48) = 1)
    (ad : same m a.request (cursor a i+60) 20)
    (ans : Answer m a (decide (valid m a i))) (act : u64At m (cursor a i+104) ≤ current a) :
    Follows e m a s221 (exitPath e m a i) := by
  have hb := he.bounds
  have hc := he.range hi
  have img : bytesLoaded (imageBytes (shape a)) e.base e.cpu.mem := by rw [← ha.1.loaded];exact ha.2.loaded
  obtain ⟨s226,eq221⟩ : ∃ t, t = step i221 s221 := ⟨_,rfl⟩
  obtain ⟨H226,regs221,flags221⟩ := i221Write H221 eq221
  have loc221 : s221.regs.get .r8 + addr 112 = addr (cursor a i+112) := by
    rw [cur,← BitVec.ofNat_add] <;> rfl
  have obs221 : accessOf i221 s221 = [⟨false,addr (cursor a i+112),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i221,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc221
  obtain ⟨s228,eq226⟩ : ∃ t, t = step i226 s226 := ⟨_,rfl⟩
  have test : Cc.eval .ne s226.flags = decide (¬(u64At m (cursor a i+112) = 2^64-1)) := by
    rw [flags221,loc221,H221.memory,readSize_q_eq_ofNat_u64At _ m _ ha.2.memory (by unfold Fits;omega)]
    change Cc.eval .ne (Flags.sub .q (addr (u64At m (cursor a i+112))) (addr (2^64-1)) _) = _
    rw [neFlag]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq,natEq _ _ (GetCurrentEpoch.u64At_lt _ _) (show 2^64-1 < 2^64 by decide)]
  obtain ⟨H228,regs226⟩ := jump226 ha img H226 eq226 _ test
  simp only [ite_not] at H228
  have rest : Follows e m a s228 (if u64At m (cursor a i+112) = 2^64-1 then yesPath e a else noPath e a) := by
    by_cases h : u64At m (cursor a i+112) = 2^64-1
    · rw [ite_eq_left h] at H228 ⊢
      have ok : valid m a i := ⟨prefixOk,ad,act,h⟩
      rw [decide_eq_true ok] at ans
      exact accept he ha s228 H228 (by rw [regs226,regs221,dst]) ans
    · rw [ite_eq_right h] at H228 ⊢
      exact reject he ha s228 H228 (by rw [regs226,regs221,dst])
        (by have dec : decide (valid m a i) = false := decide_eq_false (by intro hv;exact h hv.2.2.2);rw [dec] at ans;exact ans)
  have run226 := prepend ha H226 (loaded ha H226) (op := i226) (by cases shape a <;> decide) (by cases shape a <;> decide) eq226 rfl rfl rfl (items := []) rfl rest
  have run221 := prepend ha H221 (loaded ha H221) (op := i221) (by cases shape a <;> decide) (by cases shape a <;> decide) eq221 rfl rfl rfl obs221 run226
  exact run221

private theorem activeTest {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    {i : Nat} (hi : i < a.count) (s207 : Cpu) (H207 : At e s207 207 e.cpu.mem)
    (dst : s207.regs.get .rdx = addr a.out) (cur : s207.regs.get .r8 = addr (cursor a i))
    (src : s207.regs.get .rdi = addr a.state) (prefixOk : u8At m (cursor a i+48) = 1)
    (ad : same m a.request (cursor a i+60) 20)
    (ans : Answer m a (decide (valid m a i)))  :
    Follows e m a s207 (activePath e m a i) := by
  have hb := he.bounds
  have hc := he.range hi
  have img : bytesLoaded (imageBytes (shape a)) e.base e.cpu.mem := by rw [← ha.1.loaded];exact ha.2.loaded
  obtain ⟨s211,eq207⟩ : ∃ t, t = step i207 s207 := ⟨_,rfl⟩
  obtain ⟨H211,set207,keep207⟩ := i207Write H207 eq207
  have loc207 : s207.regs.get .rdi + addr 48 = addr (a.state+48) := by
    rw [src,← BitVec.ofNat_add] <;> rfl
  have obs207 : accessOf i207 s207 = [⟨false,addr (a.state+48),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i207,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc207
  obtain ⟨s215,eq211⟩ : ∃ t, t = step (i211 (shape a)) s211 := ⟨_,rfl⟩
  obtain ⟨H215,set211,keep211⟩ := i211Write (shape a) H211 eq211
  have ep := epochBound a
  have now : s215.regs.get .rax = addr (current a) := by
    rw [set211,set207,loc207,H207.memory,readSize_q_eq_ofNat_u64At _ m _ ha.2.memory (by unfold Fits;omega),he.slotEq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt a.slot.toNat_lt,Nat.mod_eq_of_lt (show current a < 2^64 by omega)]
    rfl
  obtain ⟨s219,eq215⟩ : ∃ t, t = step i215 s215 := ⟨_,rfl⟩
  obtain ⟨H219,regs215,flags215⟩ := i215Write H215 eq215
  have loc215 : s215.regs.get .r8 + addr 104 = addr (cursor a i+104) := by
    rw [keep211 .r8 (by decide),keep207 .r8 (by decide),cur,← BitVec.ofNat_add] <;> rfl
  have obs215 : accessOf i215 s215 = [⟨false,addr (cursor a i+104),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i215,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc215
  obtain ⟨s221,eq219⟩ : ∃ t, t = step i219 s219 := ⟨_,rfl⟩
  have test : Cc.eval .b s219.flags = decide ((current a < u64At m (cursor a i+104))) := by
    rw [flags215]
    apply Bool.eq_iff_iff.mpr
    simp only [Cpu.setFlags,Cc.eval,Flags.sub,Flags.subCF,uval_q,now,loc215,H215.memory,readSize_q_eq_ofNat_u64At _ m (cursor a i+104) ha.2.memory (by unfold Fits;omega),BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show current a < 2^64 by omega),Nat.mod_eq_of_lt (GetCurrentEpoch.u64At_lt _ _),Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
  obtain ⟨H221,regs219⟩ := jump219 ha img H219 eq219 _ test
  have rest : Follows e m a s221 (if current a < u64At m (cursor a i+104) then noPath e a else exitPath e m a i) := by
    by_cases h : current a < u64At m (cursor a i+104)
    · rw [ite_eq_left h] at H221 ⊢
      exact reject he ha s221 H221 (by rw [regs219,regs215,keep211 .rdx (by decide),keep207 .rdx (by decide),dst])
        (by have dec : decide (valid m a i) = false := decide_eq_false (by intro hv;exact Nat.not_lt_of_le hv.2.2.1 h);rw [dec] at ans;exact ans)
    · rw [ite_eq_right h] at H221 ⊢
      exact exitTest he ha hi s221 H221 (by rw [regs219,regs215,keep211 .rdx (by decide),keep207 .rdx (by decide),dst])
        (by rw [regs219,regs215,keep211 .r8 (by decide),keep207 .r8 (by decide),cur]) prefixOk ad ans (Nat.le_of_not_lt h)
  have run219 := prepend ha H219 (loaded ha H219) (op := i219) (by cases shape a <;> decide) (by cases shape a <;> decide) eq219 rfl rfl rfl (items := []) rfl rest
  have run215 := prepend ha H215 (loaded ha H215) (op := i215) (by cases shape a <;> decide) (by cases shape a <;> decide) eq215 rfl rfl rfl obs215 run219
  have run211 := prepend ha H211 (loaded ha H211) (op := (i211 (shape a))) (by cases shape a <;> decide) (by cases shape a <;> decide) eq211 rfl rfl rfl (items := []) rfl run215
  have run207 := prepend ha H207 (loaded ha H207) (op := i207) (by cases shape a <;> decide) (by cases shape a <;> decide) eq207 rfl rfl rfl obs207 run211
  exact run207

private theorem check {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    {i : Nat} (hi : i < a.count) (s172 : Cpu) (H172 : At e s172 172 e.cpu.mem)
    (dst : s172.regs.get .rdx = addr a.out) (cur : s172.regs.get .r8 = addr (cursor a i))
    (src : s172.regs.get .rdi = addr a.state) (req : s172.regs.get .rsi = addr a.request)
    (ans : Answer m a (decide (valid m a i)))  :
    Follows e m a s172 (checkPath e m a i) := by
  have hb := he.bounds
  have hc := he.range hi
  have img : bytesLoaded (imageBytes (shape a)) e.base e.cpu.mem := by rw [← ha.1.loaded];exact ha.2.loaded
  obtain ⟨s177,eq172⟩ : ∃ t, t = step i172 s172 := ⟨_,rfl⟩
  obtain ⟨H177,regs172,flags172⟩ := i172Write H172 eq172
  have loc172 : s172.regs.get .r8 + addr 48 = addr (cursor a i+48) := by
    rw [cur,← BitVec.ofNat_add] <;> rfl
  have obs172 : accessOf i172 s172 = [⟨false,addr (cursor a i+48),1⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i172,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc172
  obtain ⟨s179,eq177⟩ : ∃ t, t = step i177 s177 := ⟨_,rfl⟩
  have test : Cc.eval .ne s177.flags = decide (¬(u8At m (cursor a i+48) = 1)) := by
    rw [flags172,loc172,H172.memory,byteRead _ m _ ha.2.memory (by unfold Fits;omega)]
    exact flagB _ _ (byteAt m _).toBitVec.isLt
  obtain ⟨H179,regs177⟩ := jump177 ha img H177 eq177 _ test
  simp only [ite_not] at H179
  have rest : Follows e m a s179 (if u8At m (cursor a i+48) = 1 then part179 e m a i (activePath e m a i) (noPath e a) else noPath e a) := by
    by_cases h : u8At m (cursor a i+48) = 1
    · rw [ite_eq_left h] at H179 ⊢
      refine cmp179 he ha hi s179 H179 (by rw [regs177,regs172,req])
        (by rw [regs177,regs172,cur]) _ _ ?_ ?_
      · intro t ht stay ad
        exact activeTest he ha hi t ht ((stay.reg .rdx (by decide)).trans (by rw [regs177,regs172,dst]))
          ((stay.reg .r8 (by decide)).trans (by rw [regs177,regs172,cur])) ((stay.reg .rdi (by decide)).trans (by rw [regs177,regs172,src])) h ad ans
      · intro t ht stay no
        exact reject he ha t ht ((stay.reg .rdx (by decide)).trans (by rw [regs177,regs172,dst]))
          (by have dec : decide (valid m a i) = false := decide_eq_false (by intro hv;exact no hv.2.1);rw [dec] at ans;exact ans)
    · rw [ite_eq_right h] at H179 ⊢
      exact reject he ha s179 H179 (by rw [regs177,regs172,dst])
        (by have dec : decide (valid m a i) = false := decide_eq_false (by intro hv;exact h hv.1);rw [dec] at ans;exact ans)
  have run177 := prepend ha H177 (loaded ha H177) (op := i177) (by cases shape a <;> decide) (by cases shape a <;> decide) eq177 rfl rfl rfl (items := []) rfl rest
  have run172 := prepend ha H172 (loaded ha H172) (op := i172) (by cases shape a <;> decide) (by cases shape a <;> decide) eq172 rfl rfl rfl obs172 run177
  exact run172

private structure Loop (a : Args) (i : Nat) (s : Cpu) : Prop where
  src : s.regs.get .rdi = addr a.state
  dst : s.regs.get .rdx = addr a.out
  req : s.regs.get .rsi = addr a.request
  cur : s.regs.get .r8 = addr (cursor a i)
  idx : s.regs.get .r9 = addr i
  count : s.regs.get .rcx = addr a.count

private theorem advance {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {i : Nat} (s238 : Cpu) (H238 : At e s238 238 e.cpu.mem) (l : Loop a i s238)
    (tail : Path) (next : ∀ t, At e t 104 e.cpu.mem → Loop a (i+1) t → Follows e m a t tail) :
    Follows e m a s238 (nextPath e tail) := by
  have img : bytesLoaded (imageBytes (shape a)) e.base e.cpu.mem := by rw [← ha.1.loaded];exact ha.2.loaded
  obtain ⟨s245,eq238⟩ : ∃ t, t = step i238 s238 := ⟨_,rfl⟩
  obtain ⟨H245,set238,keep238⟩ := i238Write H238 eq238
  obtain ⟨s249,eq245⟩ : ∃ t, t = step i245 s245 := ⟨_,rfl⟩
  obtain ⟨H249,set245,keep245⟩ := i245Write H245 eq245
  obtain ⟨s254,eq249⟩ : ∃ t, t = step i249 s249 := ⟨_,rfl⟩
  obtain ⟨H254,regs249⟩ := jump249 (a := a) img H249 eq249
  have cur : s254.regs.get .r8 = addr (cursor a (i+1)) := by
    rw [regs249,keep245 .r8 (by decide),set238,l.cur]
    change addr (cursor a i) + addr 128 = _
    rw [← BitVec.ofNat_add,show cursor a i+128 = cursor a (i+1) by unfold cursor;omega]
  have idx : s254.regs.get .r9 = addr (i+1) := by
    rw [regs249,set245,keep238 .r9 (by decide),l.idx]
    exact (BitVec.ofNat_add ..).symm
  have rest := next s254 H254 ⟨by rw [regs249,keep245 .rdi (by decide),keep238 .rdi (by decide),l.src],by rw [regs249,keep245 .rdx (by decide),keep238 .rdx (by decide),l.dst],by rw [regs249,keep245 .rsi (by decide),keep238 .rsi (by decide),l.req],cur,idx,by rw [regs249,keep245 .rcx (by decide),keep238 .rcx (by decide),l.count]⟩
  have run249 := prepend ha H249 (loaded ha H249) (op := i249) (by cases shape a <;> decide) (by cases shape a <;> decide) eq249 rfl rfl rfl (items := []) rfl rest
  have run245 := prepend ha H245 (loaded ha H245) (op := i245) (by cases shape a <;> decide) (by cases shape a <;> decide) eq245 rfl rfl rfl (items := []) rfl run249
  have run238 := prepend ha H238 (loaded ha H238) (op := i238) (by cases shape a <;> decide) (by cases shape a <;> decide) eq238 rfl rfl rfl (items := []) rfl run245
  exact run238

private theorem scan {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (n i : Nat) (ct : i+n = a.count) (prior : Prior m a i)
    (s104 : Cpu) (H104 : At e s104 104 e.cpu.mem) (l : Loop a i s104) :
    Follows e m a s104 (loopPath e m a i n) := by
  have img : bytesLoaded (imageBytes (shape a)) e.base e.cpu.mem := by rw [← ha.1.loaded];exact ha.2.loaded
  have hn := he.num
  induction n generalizing i s104 with
  | zero =>
    obtain ⟨s107,eq104⟩ : ∃ t, t = step i104 s104 := ⟨_,rfl⟩
    obtain ⟨H107,regs104,flags104⟩ := i104Write H104 eq104
    obtain ⟨s113,eq107⟩ : ∃ t, t = step i107 s107 := ⟨_,rfl⟩
    have test : Cc.eval .ae s107.flags = decide (¬(i < a.count)) := by
      rw [flags104]
      apply Bool.eq_iff_iff.mpr
      simp only [Cpu.setFlags,Cc.eval,Flags.sub,Flags.subCF,uval_q,l.idx,l.count,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show i < 2^64 by omega),Nat.mod_eq_of_lt (hn),Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
    obtain ⟨H113,regs107⟩ := jump107 ha img H107 eq107 _ test
    simp only [ite_not] at H113
    rw [ite_eq_right (by omega : ¬i < a.count)] at H113
    rw [show i = a.count by omega] at prior
    have rest := reject he ha s113 H113 (by rw [regs107,regs104,l.dst]) (absent he prior)
    have run107 := prepend ha H107 (loaded ha H107) (op := i107) (by cases shape a <;> decide) (by cases shape a <;> decide) eq107 rfl rfl rfl (items := []) rfl rest
    have run104 := prepend ha H104 (loaded ha H104) (op := i104) (by cases shape a <;> decide) (by cases shape a <;> decide) eq104 rfl rfl rfl (items := []) rfl run107
    exact run104
  | succ n ih =>
    obtain ⟨s107,eq104⟩ : ∃ t, t = step i104 s104 := ⟨_,rfl⟩
    obtain ⟨H107,regs104,flags104⟩ := i104Write H104 eq104
    obtain ⟨s113,eq107⟩ : ∃ t, t = step i107 s107 := ⟨_,rfl⟩
    have test : Cc.eval .ae s107.flags = decide (¬(i < a.count)) := by
      rw [flags104]
      apply Bool.eq_iff_iff.mpr
      simp only [Cpu.setFlags,Cc.eval,Flags.sub,Flags.subCF,uval_q,l.idx,l.count,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show i < 2^64 by omega),Nat.mod_eq_of_lt (hn),Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
    obtain ⟨H113,regs107⟩ := jump107 ha img H107 eq107 _ test
    simp only [ite_not] at H113
    have hi : i < a.count := by omega
    rw [ite_eq_left hi] at H113
    have rest : Follows e m a s113 (part113 e m a i (checkPath e m a i)
        (nextPath e (loopPath e m a (i+1) n))) := by
      refine cmp113 he ha hi s113 H113 (by rw [regs107,regs104,l.req]) (by rw [regs107,regs104,l.cur]) _ _ ?_ ?_
      · intro t ht stay yes
        exact check he ha hi t ht (by rw [stay.reg .rdx (by decide),regs107,regs104,l.dst]) (by rw [stay.reg .r8 (by decide),regs107,regs104,l.cur])
          (by rw [stay.reg .rdi (by decide),regs107,regs104,l.src]) (by rw [stay.reg .rsi (by decide),regs107,regs104,l.req]) (found he hi prior yes)
      · intro t ht stay no
        exact advance ha t ht
          ⟨(by rw [stay.reg .rdi (by decide),regs107,regs104,l.src]),(by rw [stay.reg .rdx (by decide),regs107,regs104,l.dst]),(by rw [stay.reg .rsi (by decide),regs107,regs104,l.req]),(by rw [stay.reg .r8 (by decide),regs107,regs104,l.cur]),(by rw [stay.reg .r9 (by decide),regs107,regs104,l.idx]),(by rw [stay.reg .rcx (by decide),regs107,regs104,l.count])⟩ _
          (ih (i+1) (by omega) (priorNext prior no))
    have run107 := prepend ha H107 (loaded ha H107) (op := i107) (by cases shape a <;> decide) (by cases shape a <;> decide) eq107 rfl rfl rfl (items := []) rfl rest
    have run104 := prepend ha H104 (loaded ha H104) (op := i104) (by cases shape a <;> decide) (by cases shape a <;> decide) eq104 rfl rfl rfl (items := []) rfl run107
    exact run104

private theorem start {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (s84 : Cpu) (H84 : At e s84 84 e.cpu.mem) (src : s84.regs.get .rdi = addr a.state)
    (dst : s84.regs.get .rdx = addr a.out) (req : s84.regs.get .rsi = addr a.request)
    (yes : gate m a) : Follows e m a s84 (startPath e m a) := by
  have hb := he.bounds
  have mono : cursor a 0 ≤ cursor a a.count := by unfold cursor;omega
  obtain ⟨s91,eq84⟩ : ∃ t, t = step (i84 (shape a)) s84 := ⟨_,rfl⟩
  obtain ⟨H91,set84,keep84⟩ := i84Write (shape a) H84 eq84
  have loc84 : s84.regs.get .rdi + addr (valRef (shape a)) = addr (headAt a) := by
    rw [src,← BitVec.ofNat_add] <;> rfl
  have obs84 : accessOf (i84 (shape a)) s84 = [⟨false,addr (headAt a),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i84,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc84
  obtain ⟨s94,eq91⟩ : ∃ t, t = step i91 s91 := ⟨_,rfl⟩
  obtain ⟨H94,set91,keep91⟩ := i91Write H91 eq91
  obtain ⟨s101,eq94⟩ : ∃ t, t = step (i94 (shape a)) s94 := ⟨_,rfl⟩
  obtain ⟨H101,set94,keep94⟩ := i94Write (shape a) H94 eq94
  have loc94 : s94.regs.get .rdi + addr (valRef (shape a)+8) = addr (headAt a+8) := by
    rw [keep91 .rdi (by decide),keep84 .rdi (by decide),src,← BitVec.ofNat_add] <;> simp [headAt,Nat.add_assoc]
  have obs94 : accessOf (i94 (shape a)) s94 = [⟨false,addr (headAt a+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i94,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc94
  obtain ⟨s104,eq101⟩ : ∃ t, t = step i101 s101 := ⟨_,rfl⟩
  obtain ⟨H104,set101,keep101⟩ := i101Write H101 eq101
  have cur : s104.regs.get .r8 = addr (cursor a 0) := by
    rw [keep101 .r8 (by decide),keep94 .r8 (by decide),set91,set84,loc84,H84.memory,readSize_q_eq_ofNat_u64At _ m _ ha.2.memory (by unfold Fits;omega),he.offsetEq,
      keep84 .rdi (by decide),src,BitVec.add_comm,← BitVec.ofNat_add];rfl
  have count : s104.regs.get .rcx = addr a.count := by
    rw [keep101 .rcx (by decide),set94,loc94,H94.memory,readSize_q_eq_ofNat_u64At _ m _ ha.2.memory (by unfold Fits;omega),he.countEq]
  have rest := scan he ha a.count 0 (by omega) ⟨yes,fun j hj => by omega⟩ s104 H104
    ⟨(by rw [keep101 .rdi (by decide),keep94 .rdi (by decide),keep91 .rdi (by decide),keep84 .rdi (by decide),src]),(by rw [keep101 .rdx (by decide),keep94 .rdx (by decide),keep91 .rdx (by decide),keep84 .rdx (by decide),dst]),(by rw [keep101 .rsi (by decide),keep94 .rsi (by decide),keep91 .rsi (by decide),keep84 .rsi (by decide),req]),cur,set101,count⟩
  have run101 := prepend ha H101 (loaded ha H101) (op := i101) (by cases shape a <;> decide) (by cases shape a <;> decide) eq101 rfl rfl rfl (items := []) rfl rest
  have run94 := prepend ha H94 (loaded ha H94) (op := (i94 (shape a))) (by cases shape a <;> decide) (by cases shape a <;> decide) eq94 rfl rfl rfl obs94 run101
  have run91 := prepend ha H91 (loaded ha H91) (op := i91) (by cases shape a <;> decide) (by cases shape a <;> decide) eq91 rfl rfl rfl (items := []) rfl run94
  have run84 := prepend ha H84 (loaded ha H84) (op := (i84 (shape a))) (by cases shape a <;> decide) (by cases shape a <;> decide) eq84 rfl rfl rfl obs84 run91
  exact run84
theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.cpu (trace e m a) (accesses e m a) := by
  have H0 : At e e.cpu 0 e.cpu.mem :=
    ⟨ha.2.live, by rw [← ha.1.offset]; exact ha.2.pc, rfl, fun _ _ _ _ _ _ _ _ _ _ => rfl, ha.2.direction, rfl⟩
  let s0 := e.cpu
  have state : s0.regs.get .rdi = addr a.state := ha.2.argValues 0 (by simp [argsList])
  have body : s0.regs.get .rsi = addr a.request := ha.2.argValues 1 (by simp [argsList])


  have dst : s0.regs.get .rdx = addr a.out := ha.2.argValues 2 (by simp [argsList])

  refine cmp0 he ha s0 H0 body _ _ ?_ ?_
  · intro t h g yes
    exact start he ha t h ((g.reg .rdi (by decide)).trans state)
      ((g.reg .rdx (by decide)).trans dst) ((g.reg .rsi (by decide)).trans body) yes
  · intro t h g no
    exact reject he ha t h ((g.reg .rdx (by decide)).trans dst) (different no)


private structure Safe (e : Env) (a : Args) (p : Path) (fuel : Nat) : Prop where
  data : Allowed e a p.data
  length : p.log.length ≤ fuel

private theorem Safe.raise {e : Env} {a : Args} {p : Path} {x y : Nat} (h : Safe e a p x)
    (le : x ≤ y) : Safe e a p y := ⟨h.data,Nat.le_trans h.length le⟩

private theorem safe70 {e : Env} {a : Args} {m : Memory} (he : Entry m a)

    {yes no : Path} {fuel : Nat} (hy : Safe e a yes fuel) (hn : Safe e a no fuel) :
    Safe e a (part70 e m a 0 yes no) (fuel+3) := by
  have hb := he.bounds

  have stop := hn.raise (y := fuel+0) (by omega)

  unfold part70
  split
  · exact ⟨((hy.data.add (Or.inr (Or.inl ⟨a.request+108,8,by unfold Fits;omega,fun q hq => Or.inr (by unfold Within at hq ⊢;omega),rfl⟩))).add (Or.inr (Or.inl ⟨a.request+60,8,by unfold Fits;omega,fun q hq => Or.inr (by unfold Within at hq ⊢;omega),rfl⟩))),(Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ hy.length)))⟩
  · exact ⟨((stop.data.add (Or.inr (Or.inl ⟨a.request+108,8,by unfold Fits;omega,fun q hq => Or.inr (by unfold Within at hq ⊢;omega),rfl⟩))).add (Or.inr (Or.inl ⟨a.request+60,8,by unfold Fits;omega,fun q hq => Or.inr (by unfold Within at hq ⊢;omega),rfl⟩))),(Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ stop.length)))⟩

private theorem safe56 {e : Env} {a : Args} {m : Memory} (he : Entry m a)

    {yes no : Path} {fuel : Nat} (hy : Safe e a yes fuel) (hn : Safe e a no fuel) :
    Safe e a (part56 e m a 0 yes no) (fuel+6) := by
  have hb := he.bounds

  have stop := hn.raise (y := fuel+3) (by omega)
  have next := safe70 (m := m) he hy hn
  unfold part56
  split
  · exact ⟨((next.data.add (Or.inr (Or.inl ⟨a.request+100,8,by unfold Fits;omega,fun q hq => Or.inr (by unfold Within at hq ⊢;omega),rfl⟩))).add (Or.inr (Or.inl ⟨a.request+52,8,by unfold Fits;omega,fun q hq => Or.inr (by unfold Within at hq ⊢;omega),rfl⟩))),(Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ next.length)))⟩
  · exact ⟨((stop.data.add (Or.inr (Or.inl ⟨a.request+100,8,by unfold Fits;omega,fun q hq => Or.inr (by unfold Within at hq ⊢;omega),rfl⟩))).add (Or.inr (Or.inl ⟨a.request+52,8,by unfold Fits;omega,fun q hq => Or.inr (by unfold Within at hq ⊢;omega),rfl⟩))),(Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ stop.length)))⟩

private theorem safe42 {e : Env} {a : Args} {m : Memory} (he : Entry m a)

    {yes no : Path} {fuel : Nat} (hy : Safe e a yes fuel) (hn : Safe e a no fuel) :
    Safe e a (part42 e m a 0 yes no) (fuel+9) := by
  have hb := he.bounds

  have stop := hn.raise (y := fuel+6) (by omega)
  have next := safe56 (m := m) he hy hn
  unfold part42
  split
  · exact ⟨((next.data.add (Or.inr (Or.inl ⟨a.request+92,8,by unfold Fits;omega,fun q hq => Or.inr (by unfold Within at hq ⊢;omega),rfl⟩))).add (Or.inr (Or.inl ⟨a.request+44,8,by unfold Fits;omega,fun q hq => Or.inr (by unfold Within at hq ⊢;omega),rfl⟩))),(Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ next.length)))⟩
  · exact ⟨((stop.data.add (Or.inr (Or.inl ⟨a.request+92,8,by unfold Fits;omega,fun q hq => Or.inr (by unfold Within at hq ⊢;omega),rfl⟩))).add (Or.inr (Or.inl ⟨a.request+44,8,by unfold Fits;omega,fun q hq => Or.inr (by unfold Within at hq ⊢;omega),rfl⟩))),(Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ stop.length)))⟩

private theorem safe28 {e : Env} {a : Args} {m : Memory} (he : Entry m a)

    {yes no : Path} {fuel : Nat} (hy : Safe e a yes fuel) (hn : Safe e a no fuel) :
    Safe e a (part28 e m a 0 yes no) (fuel+12) := by
  have hb := he.bounds

  have stop := hn.raise (y := fuel+9) (by omega)
  have next := safe42 (m := m) he hy hn
  unfold part28
  split
  · exact ⟨((next.data.add (Or.inr (Or.inl ⟨a.request+84,8,by unfold Fits;omega,fun q hq => Or.inr (by unfold Within at hq ⊢;omega),rfl⟩))).add (Or.inr (Or.inl ⟨a.request+36,8,by unfold Fits;omega,fun q hq => Or.inr (by unfold Within at hq ⊢;omega),rfl⟩))),(Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ next.length)))⟩
  · exact ⟨((stop.data.add (Or.inr (Or.inl ⟨a.request+84,8,by unfold Fits;omega,fun q hq => Or.inr (by unfold Within at hq ⊢;omega),rfl⟩))).add (Or.inr (Or.inl ⟨a.request+36,8,by unfold Fits;omega,fun q hq => Or.inr (by unfold Within at hq ⊢;omega),rfl⟩))),(Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ stop.length)))⟩

private theorem safe14 {e : Env} {a : Args} {m : Memory} (he : Entry m a)

    {yes no : Path} {fuel : Nat} (hy : Safe e a yes fuel) (hn : Safe e a no fuel) :
    Safe e a (part14 e m a 0 yes no) (fuel+15) := by
  have hb := he.bounds

  have stop := hn.raise (y := fuel+12) (by omega)
  have next := safe28 (m := m) he hy hn
  unfold part14
  split
  · exact ⟨((next.data.add (Or.inr (Or.inl ⟨a.request+76,8,by unfold Fits;omega,fun q hq => Or.inr (by unfold Within at hq ⊢;omega),rfl⟩))).add (Or.inr (Or.inl ⟨a.request+28,8,by unfold Fits;omega,fun q hq => Or.inr (by unfold Within at hq ⊢;omega),rfl⟩))),(Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ next.length)))⟩
  · exact ⟨((stop.data.add (Or.inr (Or.inl ⟨a.request+76,8,by unfold Fits;omega,fun q hq => Or.inr (by unfold Within at hq ⊢;omega),rfl⟩))).add (Or.inr (Or.inl ⟨a.request+28,8,by unfold Fits;omega,fun q hq => Or.inr (by unfold Within at hq ⊢;omega),rfl⟩))),(Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ stop.length)))⟩

private theorem safe0 {e : Env} {a : Args} {m : Memory} (he : Entry m a)

    {yes no : Path} {fuel : Nat} (hy : Safe e a yes fuel) (hn : Safe e a no fuel) :
    Safe e a (part0 e m a 0 yes no) (fuel+18) := by
  have hb := he.bounds

  have stop := hn.raise (y := fuel+15) (by omega)
  have next := safe14 (m := m) he hy hn
  unfold part0
  split
  · exact ⟨((next.data.add (Or.inr (Or.inl ⟨a.request+68,8,by unfold Fits;omega,fun q hq => Or.inr (by unfold Within at hq ⊢;omega),rfl⟩))).add (Or.inr (Or.inl ⟨a.request+20,8,by unfold Fits;omega,fun q hq => Or.inr (by unfold Within at hq ⊢;omega),rfl⟩))),(Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ next.length)))⟩
  · exact ⟨((stop.data.add (Or.inr (Or.inl ⟨a.request+68,8,by unfold Fits;omega,fun q hq => Or.inr (by unfold Within at hq ⊢;omega),rfl⟩))).add (Or.inr (Or.inl ⟨a.request+20,8,by unfold Fits;omega,fun q hq => Or.inr (by unfold Within at hq ⊢;omega),rfl⟩))),(Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ stop.length)))⟩

private theorem safe162 {e : Env} {a : Args} {m : Memory} (he : Entry m a)
    {i : Nat} (hi : i < a.count)
    {yes no : Path} {fuel : Nat} (hy : Safe e a yes fuel) (hn : Safe e a no fuel) :
    Safe e a (part162 e m a i yes no) (fuel+3) := by
  have hb := he.bounds
  have hc := he.range hi
  have stop := hn.raise (y := fuel+0) (by omega)

  unfold part162
  split
  · exact ⟨((hy.data.add (Or.inr (Or.inl ⟨cursor a i+40,8,by unfold Fits;omega,fun q hq => Or.inl (by unfold Within at hq ⊢;omega),rfl⟩))).add (Or.inr (Or.inl ⟨a.request+60,8,by unfold Fits;omega,fun q hq => Or.inr (by unfold Within at hq ⊢;omega),rfl⟩))),(Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ hy.length)))⟩
  · exact ⟨((stop.data.add (Or.inr (Or.inl ⟨cursor a i+40,8,by unfold Fits;omega,fun q hq => Or.inl (by unfold Within at hq ⊢;omega),rfl⟩))).add (Or.inr (Or.inl ⟨a.request+60,8,by unfold Fits;omega,fun q hq => Or.inr (by unfold Within at hq ⊢;omega),rfl⟩))),(Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ stop.length)))⟩

private theorem safe152 {e : Env} {a : Args} {m : Memory} (he : Entry m a)
    {i : Nat} (hi : i < a.count)
    {yes no : Path} {fuel : Nat} (hy : Safe e a yes fuel) (hn : Safe e a no fuel) :
    Safe e a (part152 e m a i yes no) (fuel+6) := by
  have hb := he.bounds
  have hc := he.range hi
  have stop := hn.raise (y := fuel+3) (by omega)
  have next := safe162 (m := m) he hi hy hn
  unfold part152
  split
  · exact ⟨((next.data.add (Or.inr (Or.inl ⟨cursor a i+32,8,by unfold Fits;omega,fun q hq => Or.inl (by unfold Within at hq ⊢;omega),rfl⟩))).add (Or.inr (Or.inl ⟨a.request+52,8,by unfold Fits;omega,fun q hq => Or.inr (by unfold Within at hq ⊢;omega),rfl⟩))),(Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ next.length)))⟩
  · exact ⟨((stop.data.add (Or.inr (Or.inl ⟨cursor a i+32,8,by unfold Fits;omega,fun q hq => Or.inl (by unfold Within at hq ⊢;omega),rfl⟩))).add (Or.inr (Or.inl ⟨a.request+52,8,by unfold Fits;omega,fun q hq => Or.inr (by unfold Within at hq ⊢;omega),rfl⟩))),(Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ stop.length)))⟩

private theorem safe142 {e : Env} {a : Args} {m : Memory} (he : Entry m a)
    {i : Nat} (hi : i < a.count)
    {yes no : Path} {fuel : Nat} (hy : Safe e a yes fuel) (hn : Safe e a no fuel) :
    Safe e a (part142 e m a i yes no) (fuel+9) := by
  have hb := he.bounds
  have hc := he.range hi
  have stop := hn.raise (y := fuel+6) (by omega)
  have next := safe152 (m := m) he hi hy hn
  unfold part142
  split
  · exact ⟨((next.data.add (Or.inr (Or.inl ⟨cursor a i+24,8,by unfold Fits;omega,fun q hq => Or.inl (by unfold Within at hq ⊢;omega),rfl⟩))).add (Or.inr (Or.inl ⟨a.request+44,8,by unfold Fits;omega,fun q hq => Or.inr (by unfold Within at hq ⊢;omega),rfl⟩))),(Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ next.length)))⟩
  · exact ⟨((stop.data.add (Or.inr (Or.inl ⟨cursor a i+24,8,by unfold Fits;omega,fun q hq => Or.inl (by unfold Within at hq ⊢;omega),rfl⟩))).add (Or.inr (Or.inl ⟨a.request+44,8,by unfold Fits;omega,fun q hq => Or.inr (by unfold Within at hq ⊢;omega),rfl⟩))),(Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ stop.length)))⟩

private theorem safe132 {e : Env} {a : Args} {m : Memory} (he : Entry m a)
    {i : Nat} (hi : i < a.count)
    {yes no : Path} {fuel : Nat} (hy : Safe e a yes fuel) (hn : Safe e a no fuel) :
    Safe e a (part132 e m a i yes no) (fuel+12) := by
  have hb := he.bounds
  have hc := he.range hi
  have stop := hn.raise (y := fuel+9) (by omega)
  have next := safe142 (m := m) he hi hy hn
  unfold part132
  split
  · exact ⟨((next.data.add (Or.inr (Or.inl ⟨cursor a i+16,8,by unfold Fits;omega,fun q hq => Or.inl (by unfold Within at hq ⊢;omega),rfl⟩))).add (Or.inr (Or.inl ⟨a.request+36,8,by unfold Fits;omega,fun q hq => Or.inr (by unfold Within at hq ⊢;omega),rfl⟩))),(Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ next.length)))⟩
  · exact ⟨((stop.data.add (Or.inr (Or.inl ⟨cursor a i+16,8,by unfold Fits;omega,fun q hq => Or.inl (by unfold Within at hq ⊢;omega),rfl⟩))).add (Or.inr (Or.inl ⟨a.request+36,8,by unfold Fits;omega,fun q hq => Or.inr (by unfold Within at hq ⊢;omega),rfl⟩))),(Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ stop.length)))⟩

private theorem safe122 {e : Env} {a : Args} {m : Memory} (he : Entry m a)
    {i : Nat} (hi : i < a.count)
    {yes no : Path} {fuel : Nat} (hy : Safe e a yes fuel) (hn : Safe e a no fuel) :
    Safe e a (part122 e m a i yes no) (fuel+15) := by
  have hb := he.bounds
  have hc := he.range hi
  have stop := hn.raise (y := fuel+12) (by omega)
  have next := safe132 (m := m) he hi hy hn
  unfold part122
  split
  · exact ⟨((next.data.add (Or.inr (Or.inl ⟨cursor a i+8,8,by unfold Fits;omega,fun q hq => Or.inl (by unfold Within at hq ⊢;omega),rfl⟩))).add (Or.inr (Or.inl ⟨a.request+28,8,by unfold Fits;omega,fun q hq => Or.inr (by unfold Within at hq ⊢;omega),rfl⟩))),(Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ next.length)))⟩
  · exact ⟨((stop.data.add (Or.inr (Or.inl ⟨cursor a i+8,8,by unfold Fits;omega,fun q hq => Or.inl (by unfold Within at hq ⊢;omega),rfl⟩))).add (Or.inr (Or.inl ⟨a.request+28,8,by unfold Fits;omega,fun q hq => Or.inr (by unfold Within at hq ⊢;omega),rfl⟩))),(Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ stop.length)))⟩

private theorem safe113 {e : Env} {a : Args} {m : Memory} (he : Entry m a)
    {i : Nat} (hi : i < a.count)
    {yes no : Path} {fuel : Nat} (hy : Safe e a yes fuel) (hn : Safe e a no fuel) :
    Safe e a (part113 e m a i yes no) (fuel+18) := by
  have hb := he.bounds
  have hc := he.range hi
  have stop := hn.raise (y := fuel+15) (by omega)
  have next := safe122 (m := m) he hi hy hn
  unfold part113
  split
  · exact ⟨((next.data.add (Or.inr (Or.inl ⟨cursor a i+0,8,by unfold Fits;omega,fun q hq => Or.inl (by unfold Within at hq ⊢;omega),rfl⟩))).add (Or.inr (Or.inl ⟨a.request+20,8,by unfold Fits;omega,fun q hq => Or.inr (by unfold Within at hq ⊢;omega),rfl⟩))),(Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ next.length)))⟩
  · exact ⟨((stop.data.add (Or.inr (Or.inl ⟨cursor a i+0,8,by unfold Fits;omega,fun q hq => Or.inl (by unfold Within at hq ⊢;omega),rfl⟩))).add (Or.inr (Or.inl ⟨a.request+20,8,by unfold Fits;omega,fun q hq => Or.inr (by unfold Within at hq ⊢;omega),rfl⟩))),(Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ stop.length)))⟩

private theorem safe198 {e : Env} {a : Args} {m : Memory} (he : Entry m a)
    {i : Nat} (hi : i < a.count)
    {yes no : Path} {fuel : Nat} (hy : Safe e a yes fuel) (hn : Safe e a no fuel) :
    Safe e a (part198 e m a i yes no) (fuel+3) := by
  have hb := he.bounds
  have hc := he.range hi
  have stop := hn.raise (y := fuel+0) (by omega)

  unfold part198
  split
  · exact ⟨((hy.data.add (Or.inr (Or.inl ⟨cursor a i+76,4,by unfold Fits;omega,fun q hq => Or.inl (by unfold Within at hq ⊢;omega),rfl⟩))).add (Or.inr (Or.inl ⟨a.request+16,4,by unfold Fits;omega,fun q hq => Or.inr (by unfold Within at hq ⊢;omega),rfl⟩))),(Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ hy.length)))⟩
  · exact ⟨((stop.data.add (Or.inr (Or.inl ⟨cursor a i+76,4,by unfold Fits;omega,fun q hq => Or.inl (by unfold Within at hq ⊢;omega),rfl⟩))).add (Or.inr (Or.inl ⟨a.request+16,4,by unfold Fits;omega,fun q hq => Or.inr (by unfold Within at hq ⊢;omega),rfl⟩))),(Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ stop.length)))⟩

private theorem safe188 {e : Env} {a : Args} {m : Memory} (he : Entry m a)
    {i : Nat} (hi : i < a.count)
    {yes no : Path} {fuel : Nat} (hy : Safe e a yes fuel) (hn : Safe e a no fuel) :
    Safe e a (part188 e m a i yes no) (fuel+6) := by
  have hb := he.bounds
  have hc := he.range hi
  have stop := hn.raise (y := fuel+3) (by omega)
  have next := safe198 (m := m) he hi hy hn
  unfold part188
  split
  · exact ⟨((next.data.add (Or.inr (Or.inl ⟨cursor a i+68,8,by unfold Fits;omega,fun q hq => Or.inl (by unfold Within at hq ⊢;omega),rfl⟩))).add (Or.inr (Or.inl ⟨a.request+8,8,by unfold Fits;omega,fun q hq => Or.inr (by unfold Within at hq ⊢;omega),rfl⟩))),(Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ next.length)))⟩
  · exact ⟨((stop.data.add (Or.inr (Or.inl ⟨cursor a i+68,8,by unfold Fits;omega,fun q hq => Or.inl (by unfold Within at hq ⊢;omega),rfl⟩))).add (Or.inr (Or.inl ⟨a.request+8,8,by unfold Fits;omega,fun q hq => Or.inr (by unfold Within at hq ⊢;omega),rfl⟩))),(Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ stop.length)))⟩

private theorem safe179 {e : Env} {a : Args} {m : Memory} (he : Entry m a)
    {i : Nat} (hi : i < a.count)
    {yes no : Path} {fuel : Nat} (hy : Safe e a yes fuel) (hn : Safe e a no fuel) :
    Safe e a (part179 e m a i yes no) (fuel+9) := by
  have hb := he.bounds
  have hc := he.range hi
  have stop := hn.raise (y := fuel+6) (by omega)
  have next := safe188 (m := m) he hi hy hn
  unfold part179
  split
  · exact ⟨((next.data.add (Or.inr (Or.inl ⟨cursor a i+60,8,by unfold Fits;omega,fun q hq => Or.inl (by unfold Within at hq ⊢;omega),rfl⟩))).add (Or.inr (Or.inl ⟨a.request+0,8,by unfold Fits;omega,fun q hq => Or.inr (by unfold Within at hq ⊢;omega),rfl⟩))),(Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ next.length)))⟩
  · exact ⟨((stop.data.add (Or.inr (Or.inl ⟨cursor a i+60,8,by unfold Fits;omega,fun q hq => Or.inl (by unfold Within at hq ⊢;omega),rfl⟩))).add (Or.inr (Or.inl ⟨a.request+0,8,by unfold Fits;omega,fun q hq => Or.inr (by unfold Within at hq ⊢;omega),rfl⟩))),(Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ stop.length)))⟩

private theorem safe (e : Env) (m : Memory) (a : Args) (he : Entry m a) :
    Safe e a (pathOf e m a) (stepBound m a) := by
  have hb := he.bounds
  have mono : cursor a 0 ≤ cursor a a.count := by unfold cursor;omega
  have ret : Allowed e a (returnData e) := by
    intro x hx
    exact Or.inl (List.mem_singleton.mp hx)
  have out : okAccess e a ⟨true,addr a.out,8⟩ :=
    Or.inr (Or.inr ⟨a.out,8,he.outFit,fun _ h => h,rfl⟩)
  have no : Safe e a (noPath e a) 3 := ⟨ret.add out,Nat.le_refl _⟩
  have yes : Safe e a (yesPath e a) 3 := ⟨ret.add out,Nat.le_refl _⟩
  have check (i : Nat) (hi : i < a.count) : Safe e a (checkPath e m a i) 20 := by
    have hc := he.range hi
    have ex : Safe e a (exitPath e m a i) 5 := by
      unfold exitPath
      split
      · exact ⟨(yes.data.add (Or.inr (Or.inl ⟨cursor a i+112,8,by unfold Fits;omega,fun q hq => Or.inl (by unfold Within at hq ⊢;omega),rfl⟩))),(Nat.succ_le_succ (Nat.succ_le_succ yes.length))⟩
      · exact ⟨(no.data.add (Or.inr (Or.inl ⟨cursor a i+112,8,by unfold Fits;omega,fun q hq => Or.inl (by unfold Within at hq ⊢;omega),rfl⟩))),(Nat.succ_le_succ (Nat.succ_le_succ no.length))⟩
    have active : Safe e a (activePath e m a i) 9 := by
      have stop := no.raise (y := 5) (by decide)
      unfold activePath
      split
      · exact ⟨((stop.data.add (Or.inr (Or.inl ⟨cursor a i+104,8,by unfold Fits;omega,fun q hq => Or.inl (by unfold Within at hq ⊢;omega),rfl⟩))).add (Or.inr (Or.inl ⟨a.state+48,8,by unfold Fits;omega,fun q hq => Or.inl (by unfold Within at hq ⊢;omega),rfl⟩))),(Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ stop.length))))⟩
      · exact ⟨((ex.data.add (Or.inr (Or.inl ⟨cursor a i+104,8,by unfold Fits;omega,fun q hq => Or.inl (by unfold Within at hq ⊢;omega),rfl⟩))).add (Or.inr (Or.inl ⟨a.state+48,8,by unfold Fits;omega,fun q hq => Or.inl (by unfold Within at hq ⊢;omega),rfl⟩))),(Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ ex.length))))⟩
    have address := safe179 (m := m) he hi active (no.raise (by decide))
    have stop := no.raise (y := 18) (by decide)
    unfold checkPath
    split
    · exact ⟨(address.data.add (Or.inr (Or.inl ⟨cursor a i+48,1,by unfold Fits;omega,fun q hq => Or.inl (by unfold Within at hq ⊢;omega),rfl⟩))),(Nat.succ_le_succ (Nat.succ_le_succ address.length))⟩
    · exact ⟨(stop.data.add (Or.inr (Or.inl ⟨cursor a i+48,1,by unfold Fits;omega,fun q hq => Or.inl (by unfold Within at hq ⊢;omega),rfl⟩))),(Nat.succ_le_succ (Nat.succ_le_succ stop.length))⟩
  have loop (n i : Nat) (ct : i+n = a.count) : Safe e a (loopPath e m a i n) (22+23*n) := by
    induction n generalizing i with
    | zero =>
      have stop := no.raise (y := 20) (by decide)
      exact ⟨stop.data,(Nat.succ_le_succ (Nat.succ_le_succ stop.length))⟩
    | succ n ih =>
      have hi : i < a.count := by omega
      have tail := ih (i+1) (by omega)
      have adv : Safe e a (nextPath e (loopPath e m a (i+1) n)) (22+23*n+3) :=
        ⟨tail.data,(Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ tail.length)))⟩
      have cmp := safe113 (m := m) he hi ((check i hi).raise (by omega : 20 ≤ 22+23*n+3)) adv
      exact ⟨cmp.data,(Nat.succ_le_succ (Nat.succ_le_succ cmp.length))⟩
  have tail := loop a.count 0 (by omega)
  have start : Safe e a (startPath e m a) (22+23*a.count+4) :=
    ⟨((tail.data.add (Or.inr (Or.inl ⟨headAt a+8,8,by unfold Fits;omega,fun q hq => Or.inl (by unfold Within at hq ⊢;omega),rfl⟩))).add (Or.inr (Or.inl ⟨headAt a,8,by unfold Fits;omega,fun q hq => Or.inl (by unfold Within at hq ⊢;omega),rfl⟩))),(Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ tail.length))))⟩
  exact (safe0 (m := m) he start (no.raise (by omega))).raise (by unfold stepBound;omega)

theorem allowed (e : Env) (m : Memory) (a : Args) (he : Entry m a) :
    Allowed e a (accesses e m a) := (safe e m a he).data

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




theorem bounded (e : Env) (m : Memory) (a : Args) (he : Entry m a) :
    (trace e m a).length ≤ stepBound m a ∧ observe e.cpu ((trace e m a).map Prod.snd) ≠ [] :=
  ⟨(safe e m a he).length,by exact List.cons_ne_nil _ _⟩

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
  obtain ⟨hlen,hn⟩ := bounded e m a he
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


  have hb := he.bounds
  have req (p w : Nat) (bound : a.request ≤ p ∧ p+w ≤ a.request+116) :
      readLE m₁ p w = readLE m₂ p w := by
    apply readCongr
    intro j hj
    exact hm _ (Or.inr (by unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)) (fun h => h)
  have state (p w : Nat) (bound : a.state ≤ p ∧ p+w ≤ a.state+a.extent) :
      readLE m₁ p w = readLE m₂ p w := by
    apply readCongr
    intro j hj
    exact hm _ (Or.inl (by unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)) (fun h => h)
  have no : noPath e₁ a = noPath e₂ a := by simp only [noPath,returnData,hp.1,hp.2.2.2.2.2.1]
  have yes : yesPath e₁ a = yesPath e₂ a := by simp only [yesPath,returnData,hp.1,hp.2.2.2.2.2.1]
  have cmp0  (y z y' z' : Path) (hy : y = y') (hz : z = z') :
      part0 e₁ m₁ a 0 y z = part0 e₂ m₂ a 0 y' z' := by

    have eq70 : part70 e₁ m₁ a 0 y z = part70 e₂ m₂ a 0 y' z' := by
      have l : u64At m₁ (a.request+60) = u64At m₂ (a.request+60) := req _ _ (by omega)
      have r : u64At m₁ (a.request+108) = u64At m₂ (a.request+108) := req _ _ (by omega)
      unfold part70
      rw [hy,hz,l,r,hp.1]
    have eq56 : part56 e₁ m₁ a 0 y z = part56 e₂ m₂ a 0 y' z' := by
      have l : u64At m₁ (a.request+52) = u64At m₂ (a.request+52) := req _ _ (by omega)
      have r : u64At m₁ (a.request+100) = u64At m₂ (a.request+100) := req _ _ (by omega)
      unfold part56
      rw [eq70,hz,l,r,hp.1]
    have eq42 : part42 e₁ m₁ a 0 y z = part42 e₂ m₂ a 0 y' z' := by
      have l : u64At m₁ (a.request+44) = u64At m₂ (a.request+44) := req _ _ (by omega)
      have r : u64At m₁ (a.request+92) = u64At m₂ (a.request+92) := req _ _ (by omega)
      unfold part42
      rw [eq56,hz,l,r,hp.1]
    have eq28 : part28 e₁ m₁ a 0 y z = part28 e₂ m₂ a 0 y' z' := by
      have l : u64At m₁ (a.request+36) = u64At m₂ (a.request+36) := req _ _ (by omega)
      have r : u64At m₁ (a.request+84) = u64At m₂ (a.request+84) := req _ _ (by omega)
      unfold part28
      rw [eq42,hz,l,r,hp.1]
    have eq14 : part14 e₁ m₁ a 0 y z = part14 e₂ m₂ a 0 y' z' := by
      have l : u64At m₁ (a.request+28) = u64At m₂ (a.request+28) := req _ _ (by omega)
      have r : u64At m₁ (a.request+76) = u64At m₂ (a.request+76) := req _ _ (by omega)
      unfold part14
      rw [eq28,hz,l,r,hp.1]
    have eq0 : part0 e₁ m₁ a 0 y z = part0 e₂ m₂ a 0 y' z' := by
      have l : u64At m₁ (a.request+20) = u64At m₂ (a.request+20) := req _ _ (by omega)
      have r : u64At m₁ (a.request+68) = u64At m₂ (a.request+68) := req _ _ (by omega)
      unfold part0
      rw [eq14,hz,l,r,hp.1]
    exact eq0
  have cmp113 (i : Nat) (hi : i < a.count) (y z y' z' : Path) (hy : y = y') (hz : z = z') :
      part113 e₁ m₁ a i y z = part113 e₂ m₂ a i y' z' := by
    have hc := he.range hi
    have eq162 : part162 e₁ m₁ a i y z = part162 e₂ m₂ a i y' z' := by
      have l : u64At m₁ (a.request+60) = u64At m₂ (a.request+60) := req _ _ (by omega)
      have r : u64At m₁ (cursor a i+40) = u64At m₂ (cursor a i+40) := state _ _ (by omega)
      unfold part162
      rw [hy,hz,l,r,hp.1]
    have eq152 : part152 e₁ m₁ a i y z = part152 e₂ m₂ a i y' z' := by
      have l : u64At m₁ (a.request+52) = u64At m₂ (a.request+52) := req _ _ (by omega)
      have r : u64At m₁ (cursor a i+32) = u64At m₂ (cursor a i+32) := state _ _ (by omega)
      unfold part152
      rw [eq162,hz,l,r,hp.1]
    have eq142 : part142 e₁ m₁ a i y z = part142 e₂ m₂ a i y' z' := by
      have l : u64At m₁ (a.request+44) = u64At m₂ (a.request+44) := req _ _ (by omega)
      have r : u64At m₁ (cursor a i+24) = u64At m₂ (cursor a i+24) := state _ _ (by omega)
      unfold part142
      rw [eq152,hz,l,r,hp.1]
    have eq132 : part132 e₁ m₁ a i y z = part132 e₂ m₂ a i y' z' := by
      have l : u64At m₁ (a.request+36) = u64At m₂ (a.request+36) := req _ _ (by omega)
      have r : u64At m₁ (cursor a i+16) = u64At m₂ (cursor a i+16) := state _ _ (by omega)
      unfold part132
      rw [eq142,hz,l,r,hp.1]
    have eq122 : part122 e₁ m₁ a i y z = part122 e₂ m₂ a i y' z' := by
      have l : u64At m₁ (a.request+28) = u64At m₂ (a.request+28) := req _ _ (by omega)
      have r : u64At m₁ (cursor a i+8) = u64At m₂ (cursor a i+8) := state _ _ (by omega)
      unfold part122
      rw [eq132,hz,l,r,hp.1]
    have eq113 : part113 e₁ m₁ a i y z = part113 e₂ m₂ a i y' z' := by
      have l : u64At m₁ (a.request+20) = u64At m₂ (a.request+20) := req _ _ (by omega)
      have r : u64At m₁ (cursor a i+0) = u64At m₂ (cursor a i+0) := state _ _ (by omega)
      unfold part113
      rw [eq122,hz,l,r,hp.1]
    exact eq113
  have cmp179 (i : Nat) (hi : i < a.count) (y z y' z' : Path) (hy : y = y') (hz : z = z') :
      part179 e₁ m₁ a i y z = part179 e₂ m₂ a i y' z' := by
    have hc := he.range hi
    have eq198 : part198 e₁ m₁ a i y z = part198 e₂ m₂ a i y' z' := by
      have l : u32At m₁ (a.request+16) = u32At m₂ (a.request+16) := req _ _ (by omega)
      have r : u32At m₁ (cursor a i+76) = u32At m₂ (cursor a i+76) := state _ _ (by omega)
      unfold part198
      rw [hy,hz,l,r,hp.1]
    have eq188 : part188 e₁ m₁ a i y z = part188 e₂ m₂ a i y' z' := by
      have l : u64At m₁ (a.request+8) = u64At m₂ (a.request+8) := req _ _ (by omega)
      have r : u64At m₁ (cursor a i+68) = u64At m₂ (cursor a i+68) := state _ _ (by omega)
      unfold part188
      rw [eq198,hz,l,r,hp.1]
    have eq179 : part179 e₁ m₁ a i y z = part179 e₂ m₂ a i y' z' := by
      have l : u64At m₁ (a.request+0) = u64At m₂ (a.request+0) := req _ _ (by omega)
      have r : u64At m₁ (cursor a i+60) = u64At m₂ (cursor a i+60) := state _ _ (by omega)
      unfold part179
      rw [eq188,hz,l,r,hp.1]
    exact eq179
  have check (i : Nat) (hi : i < a.count) : checkPath e₁ m₁ a i = checkPath e₂ m₂ a i := by
    have hc := he.range hi
    have ex : exitPath e₁ m₁ a i = exitPath e₂ m₂ a i := by
      have eq : u64At m₁ (cursor a i+112) = u64At m₂ (cursor a i+112) := state _ _ (by omega)
      unfold exitPath
      rw [eq,no,yes,hp.1]
    have act : activePath e₁ m₁ a i = activePath e₂ m₂ a i := by
      have eq : u64At m₁ (cursor a i+104) = u64At m₂ (cursor a i+104) := state _ _ (by omega)
      unfold activePath
      rw [eq,no,ex,hp.1]
    have pre : u8At m₁ (cursor a i+48) = u8At m₂ (cursor a i+48) := by
      rw [← low,← low,u64At,u64At,state _ _ (by omega)]
    have cmp := cmp179 i hi _ _ _ _ act no
    unfold checkPath
    rw [cmp,no,pre]
    simp only [hp.1]
  have loop (n i : Nat) (ct : i+n = a.count) : loopPath e₁ m₁ a i n = loopPath e₂ m₂ a i n := by
    induction n generalizing i with
    | zero => simp only [loopPath,no,hp.1]
    | succ n ih =>
      have hi : i < a.count := by omega
      have adv : nextPath e₁ (loopPath e₁ m₁ a (i+1) n) = nextPath e₂ (loopPath e₂ m₂ a (i+1) n) := by
        rw [nextPath,nextPath,ih (i+1) (by omega)]
        simp only [hp.1]
      have cmp := cmp113 i hi _ _ _ _ (check i hi) adv
      simp only [loopPath,cmp,hp.1]
  have start : startPath e₁ m₁ a = startPath e₂ m₂ a := by
    simp only [startPath,loop a.count 0 (by omega),hp.1]
  have path : pathOf e₁ m₁ a = pathOf e₂ m₂ a := cmp0 _ _ _ _ start no
  exact ⟨congrArg Path.log path,congrArg Path.data path⟩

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

abbrev ControlTrace : Prop := Lantern.Reference.IsValidSwitchToCompoundingRequest.ControlTrace machine controlExecution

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
  let args : Args := ⟨.minimal,.electra,0x20000,0x40000,0x30000,0x8000,0x8000,0,#[]⟩
  let mem : Mem := ((mkCodeMem base (imageBytes .minimal)).write 0x20001 128).write 0x21129 128
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := (((Regs.set default .rdi (addr args.state)).set .rsi (addr args.request)).set .rdx (addr args.out)).set .rsp 0x10008 }
  let e : Env := ⟨base, (imageBytes .minimal).size, fetchAt (imageBytes .minimal) (instrAt .minimal) base, bytesLoaded (imageBytes .minimal) base,
    True, fun _ => "", c, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 8, 0⟩
  have ent : Entry mem.read args := by
    constructor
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
        rw [bodySize,show lengthOf .minimal = 264 by decide]; bv_omega
      · change ¬(Within 0x20000 0x8000 p ∨ Within 0x40000 116 p)
        unfold Within
        omega
      · intro w;change Within 0x30000 8 p at w;unfold Within at w;omega
    · intro p hp
      have hw : Within 0x30000 8 p := hp
      unfold Within at hw
      change ¬((p - 0x1000#64).toNat < (imageBytes .minimal).size)
      rw [bodySize,show lengthOf .minimal = 264 by decide]; bv_omega

end Lantern.Proofs.X86_64.lantern_is_valid_switch_to_compounding_request

namespace Lantern.X86_64.lantern_is_valid_switch_to_compounding_request

abbrev machine := Lantern.Proofs.X86_64.lantern_is_valid_switch_to_compounding_request.machine
abbrev stepBound := Lantern.Proofs.X86_64.lantern_is_valid_switch_to_compounding_request.stepBound

theorem equal : Lantern.Reference.IsValidSwitchToCompoundingRequest.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_is_valid_switch_to_compounding_request.equal

theorem publicTrace : Lantern.Reference.IsValidSwitchToCompoundingRequest.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_is_valid_switch_to_compounding_request.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.IsValidSwitchToCompoundingRequest.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_is_valid_switch_to_compounding_request.nonVacuity

theorem controlTrace : Lantern.Proofs.X86_64.lantern_is_valid_switch_to_compounding_request.ControlTrace :=
  Lantern.Proofs.X86_64.lantern_is_valid_switch_to_compounding_request.controlTrace

end Lantern.X86_64.lantern_is_valid_switch_to_compounding_request
