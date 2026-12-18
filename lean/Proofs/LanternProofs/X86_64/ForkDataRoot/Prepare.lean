import LanternProofs.X86_64.ForkDataRoot.Guard

namespace Lantern.X86_64.ForkDataRoot

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ForkDataRoot
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.X86_64.lantern_sha256_at (shaOffset shaAddress callDisp linkedBytes)
open Lantern.Proofs.X86_64.CryptoCall (fetchWithSha)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}

structure Transfer (e : Env) (m : Memory) (a : Args) (t : Cpu) : Prop where
  ready : Ready e a t 80
  payload : Staged m t.mem.read a
  first : t.regs.get .rdi = addr (a.work+32)
  count : t.regs.get .rsi = addr (a.work+96)
  header : t.regs.get .rdx = addr (a.work+8)

def prepLog (e : Env) : Log := testLog e ++
  [entry e 9 i9,
   entry e 11 i11,
   entry e 15 i15,
   entry e 17 i17,
   entry e 21 i21,
   entry e 25 i25,
   entry e 29 i29,
   entry e 32 i32,
   entry e 36 i36,
   entry e 40 i40,
   entry e 44 i44,
   entry e 48 i48,
   entry e 52 i52,
   entry e 56 i56,
   entry e 60 i60,
   entry e 68 i68,
   entry e 72 i72,
   entry e 76 i76]

def fullAcc (a : Args) : List DataAccess :=
  [rd a.work 8,rd a.version 4,wr (a.work+32),wr (a.work+40),wr (a.work+48),wr (a.work+56),
   rd (a.genesis+0) 8,wr (a.work+64),rd (a.genesis+8) 8,wr (a.work+72),
   rd (a.genesis+16) 8,wr (a.work+80),rd (a.genesis+24) 8,wr (a.work+88),wr (a.work+96)]

private theorem loadD (mem : Mem) (he : Entry m a) (hm : mem.read = m) :
    Value.trunc .d (mem.readSize .d (addr a.version)) = addr (u32At m a.version) := by
  have eq : (mem.readSize .d (addr a.version)).toNat = u32At m a.version :=
    readN_toNat_eq_readLE _ _ _ 4 (congrFun hm) he.versionFit (by decide)
  have bound : u32At m a.version < 2^32 := readLE_lt _ _ _
  rw [truncated _ (by rw [eq];exact bound),← eq]
  simp [addr]

set_option maxHeartbeats 6500000 in
theorem prepare (he : Entry m a) (ha : admitted e m a) (space : required ≤ a.capacity) :
    ∃ t, Segment e e.cpu t (prepLog e) (fullAcc a) ∧ Transfer e m a t := by
  obtain ⟨s9,h9,w,inp9,m9⟩ := test he ha
  rw [ite_eq_left space] at h9
  generalize st9 : step i9 s9 = s11
  have w9 := single ha h9 i9 rfl (by decide) ⟨rfl,rfl⟩ st9.symm (xs := [rd a.version 4])
    (by simp [accessOf,dataAccesses,operandAccess,i9,Ea.addr,Ea.offset,inp9.version,rd,wr,Size.bytes,BitVec.ofNat_add])
  obtain ⟨pc9,live9,fp9,df9,mem9,v11,k11⟩ := exec9 h9.live st9.symm
  have h11 : Ready e a s11 11 := h9.move pc9 live9 fp9 df9 mem9 .rax (by decide) k11
  have inp11 := inp9.next k11
  have same : s9.mem.read = m := by rw [m9];exact funext ha.2.1.memory
  have ver : s11.regs.get .rax = addr (u32At m a.version) := by
    rw [v11,inp9.version,loadD _ he same]
  have prep11 : Prefix m a 0 s11.mem.read := by rw [mem9,same];exact start m a
  generalize st11 : step i11 s11 = s15
  have w11 := single ha h11 i11 rfl (by decide) ⟨rfl,rfl⟩ st11.symm (xs := [wr (a.work+32)])
    (by simp [accessOf,dataAccesses,operandAccess,i11,Ea.addr,Ea.offset,inp11.work,rd,wr,Size.bytes,BitVec.ofNat_add])
  obtain ⟨pc11,live11,fp11,df11,mem11,k15⟩ := exec11 h11.live st11.symm
  have loc11 : s11.regs.get .rdx + 32 = addr (a.work+32) := by rw [inp11.work,addr,addr,BitVec.ofNat_add];rfl
  rw [loc11,ver] at mem11
  obtain ⟨frame11,write11⟩ := wrote he space (a := a) (p := a.work+32)
    (by unfold Mutable;omega) h11 (u32At m a.version) (Nat.lt_trans (show u32At m a.version < 2^32 from readLE_lt _ _ _) (by decide)) mem11
  have h15 : Ready e a s15 15 := h11.store pc11 live11 fp11 df11 k15 frame11
  have inp15 := inp11.write k15
  have prep15 : Prefix m a 8 s15.mem.read :=
    prep11.next he space (by decide) (by omega) write11 (first m a)
  generalize st15 : step i15 s15 = s17
  have w15 := single ha h15 i15 rfl (by decide) ⟨rfl,rfl⟩ st15.symm (xs := [])
    rfl
  obtain ⟨pc15,live15,fp15,df15,mem15,v17,k17⟩ := exec15 h15.live st15.symm
  have h17 : Ready e a s17 17 := h15.move pc15 live15 fp15 df15 mem15 .rax (by decide) k17
  have inp17 := inp15.next k17
  have zero17 := v17
  have prep17 : Prefix m a 8 s17.mem.read := by rw [mem15];exact prep15
  generalize st17 : step i17 s17 = s21
  have w17 := single ha h17 i17 rfl (by decide) ⟨rfl,rfl⟩ st17.symm (xs := [wr (a.work+40)])
    (by simp [accessOf,dataAccesses,operandAccess,i17,Ea.addr,Ea.offset,inp17.work,rd,wr,Size.bytes,BitVec.ofNat_add])
  obtain ⟨pc17,live17,fp17,df17,mem17,k21⟩ := exec17 h17.live st17.symm
  have loc17 : s17.regs.get .rdx + 40 = addr (a.work+40) := by rw [inp17.work,addr,addr,BitVec.ofNat_add];rfl
  rw [loc17,zero17] at mem17
  obtain ⟨frame17,write17⟩ := wrote he space (a := a) (p := a.work+40)
    (by unfold Mutable;omega) h17 0 (by decide) mem17
  have h21 : Ready e a s21 21 := h17.store pc17 live17 fp17 df17 k21 frame17
  have inp21 := inp17.write k21
  have prep21 : Prefix m a 16 s21.mem.read :=
    prep17.next he space (by decide) (by omega) write17 (zeros (by decide) (by decide))
  generalize st21 : step i21 s21 = s25
  have w21 := single ha h21 i21 rfl (by decide) ⟨rfl,rfl⟩ st21.symm (xs := [wr (a.work+48)])
    (by simp [accessOf,dataAccesses,operandAccess,i21,Ea.addr,Ea.offset,inp21.work,rd,wr,Size.bytes,BitVec.ofNat_add])
  obtain ⟨pc21,live21,fp21,df21,mem21,k25⟩ := exec21 h21.live st21.symm
  have zero21 : s21.regs.get .rax = 0 := by rw [k21,zero17]
  have loc21 : s21.regs.get .rdx + 48 = addr (a.work+48) := by rw [inp21.work,addr,addr,BitVec.ofNat_add];rfl
  rw [loc21,zero21] at mem21
  obtain ⟨frame21,write21⟩ := wrote he space (a := a) (p := a.work+48)
    (by unfold Mutable;omega) h21 0 (by decide) mem21
  have h25 : Ready e a s25 25 := h21.store pc21 live21 fp21 df21 k25 frame21
  have inp25 := inp21.write k25
  have prep25 : Prefix m a 24 s25.mem.read :=
    prep21.next he space (by decide) (by omega) write21 (zeros (by decide) (by decide))
  generalize st25 : step i25 s25 = s29
  have w25 := single ha h25 i25 rfl (by decide) ⟨rfl,rfl⟩ st25.symm (xs := [wr (a.work+56)])
    (by simp [accessOf,dataAccesses,operandAccess,i25,Ea.addr,Ea.offset,inp25.work,rd,wr,Size.bytes,BitVec.ofNat_add])
  obtain ⟨pc25,live25,fp25,df25,mem25,k29⟩ := exec25 h25.live st25.symm
  have zero25 : s25.regs.get .rax = 0 := by rw [k25,zero21]
  have loc25 : s25.regs.get .rdx + 56 = addr (a.work+56) := by rw [inp25.work,addr,addr,BitVec.ofNat_add];rfl
  rw [loc25,zero25] at mem25
  obtain ⟨frame25,write25⟩ := wrote he space (a := a) (p := a.work+56)
    (by unfold Mutable;omega) h25 0 (by decide) mem25
  have h29 : Ready e a s29 29 := h25.store pc25 live25 fp25 df25 k29 frame25
  have inp29 := inp25.write k29
  have prep29 : Prefix m a 32 s29.mem.read :=
    prep25.next he space (by decide) (by omega) write25 (zeros (by decide) (by decide))
  generalize st29 : step i29 s29 = s32
  have w29 := single ha h29 i29 rfl (by decide) ⟨rfl,rfl⟩ st29.symm (xs := [rd (a.genesis+0) 8])
    (by simp [accessOf,dataAccesses,operandAccess,i29,Ea.addr,Ea.offset,inp29.genesis,rd,wr,Size.bytes,BitVec.ofNat_add])
  obtain ⟨pc29,live29,fp29,df29,mem29,v32,k32⟩ := exec29 h29.live st29.symm
  have h32 : Ready e a s32 32 := h29.move pc29 live29 fp29 df29 mem29 .rax (by decide) k32
  have inp32 := inp29.next k32
  have inside0 : Inside a (a.genesis+0) 8 := Or.inr (Or.inl (by omega))
  have word0 : s32.regs.get .rax = addr (u64At m (a.genesis+0)) := by
    rw [v32,inp29.genesis]
    change s29.mem.readSize .q (addr (a.genesis+0)) = _
    rw [readSize_q_eq_ofNat_u64At _ s29.mem.read _ (fun _ => rfl) (inside0.fits he)]
    exact congrArg addr (prep29.input he space (by decide) inside0)
  have prep32 : Prefix m a 32 s32.mem.read := by rw [mem29];exact prep29
  generalize st32 : step i32 s32 = s36
  have w32 := single ha h32 i32 rfl (by decide) ⟨rfl,rfl⟩ st32.symm (xs := [wr (a.work+64)])
    (by simp [accessOf,dataAccesses,operandAccess,i32,Ea.addr,Ea.offset,inp32.work,rd,wr,Size.bytes,BitVec.ofNat_add])
  obtain ⟨pc32,live32,fp32,df32,mem32,k36⟩ := exec32 h32.live st32.symm
  have loc32 : s32.regs.get .rdx + 64 = addr (a.work+64) := by rw [inp32.work,addr,addr,BitVec.ofNat_add];rfl
  rw [loc32,word0] at mem32
  obtain ⟨frame32,write32⟩ := wrote he space (a := a) (p := a.work+64)
    (by unfold Mutable;omega) h32 (u64At m (a.genesis+0)) (u64At_lt _ _) mem32
  have h36 : Ready e a s36 36 := h32.store pc32 live32 fp32 df32 k36 frame32
  have inp36 := inp32.write k36
  have prep36 : Prefix m a 40 s36.mem.read :=
    prep32.next he space (by decide) (by omega) write32 (genesisWord (by decide) rfl)
  generalize st36 : step i36 s36 = s40
  have w36 := single ha h36 i36 rfl (by decide) ⟨rfl,rfl⟩ st36.symm (xs := [rd (a.genesis+8) 8])
    (by simp [accessOf,dataAccesses,operandAccess,i36,Ea.addr,Ea.offset,inp36.genesis,rd,wr,Size.bytes,BitVec.ofNat_add])
  obtain ⟨pc36,live36,fp36,df36,mem36,v40,k40⟩ := exec36 h36.live st36.symm
  have h40 : Ready e a s40 40 := h36.move pc36 live36 fp36 df36 mem36 .rax (by decide) k40
  have inp40 := inp36.next k40
  have inside8 : Inside a (a.genesis+8) 8 := Or.inr (Or.inl (by omega))
  have word8 : s40.regs.get .rax = addr (u64At m (a.genesis+8)) := by
    rw [v40,inp36.genesis]
    rw [show addr a.genesis + 8 = addr (a.genesis+8) by rw [addr,addr,BitVec.ofNat_add];rfl]
    rw [readSize_q_eq_ofNat_u64At _ s36.mem.read _ (fun _ => rfl) (inside8.fits he)]
    exact congrArg addr (prep36.input he space (by decide) inside8)
  have prep40 : Prefix m a 40 s40.mem.read := by rw [mem36];exact prep36
  generalize st40 : step i40 s40 = s44
  have w40 := single ha h40 i40 rfl (by decide) ⟨rfl,rfl⟩ st40.symm (xs := [wr (a.work+72)])
    (by simp [accessOf,dataAccesses,operandAccess,i40,Ea.addr,Ea.offset,inp40.work,rd,wr,Size.bytes,BitVec.ofNat_add])
  obtain ⟨pc40,live40,fp40,df40,mem40,k44⟩ := exec40 h40.live st40.symm
  have loc40 : s40.regs.get .rdx + 72 = addr (a.work+72) := by rw [inp40.work,addr,addr,BitVec.ofNat_add];rfl
  rw [loc40,word8] at mem40
  obtain ⟨frame40,write40⟩ := wrote he space (a := a) (p := a.work+72)
    (by unfold Mutable;omega) h40 (u64At m (a.genesis+8)) (u64At_lt _ _) mem40
  have h44 : Ready e a s44 44 := h40.store pc40 live40 fp40 df40 k44 frame40
  have inp44 := inp40.write k44
  have prep44 : Prefix m a 48 s44.mem.read :=
    prep40.next he space (by decide) (by omega) write40 (genesisWord (by decide) rfl)
  generalize st44 : step i44 s44 = s48
  have w44 := single ha h44 i44 rfl (by decide) ⟨rfl,rfl⟩ st44.symm (xs := [rd (a.genesis+16) 8])
    (by simp [accessOf,dataAccesses,operandAccess,i44,Ea.addr,Ea.offset,inp44.genesis,rd,wr,Size.bytes,BitVec.ofNat_add])
  obtain ⟨pc44,live44,fp44,df44,mem44,v48,k48⟩ := exec44 h44.live st44.symm
  have h48 : Ready e a s48 48 := h44.move pc44 live44 fp44 df44 mem44 .rax (by decide) k48
  have inp48 := inp44.next k48
  have inside16 : Inside a (a.genesis+16) 8 := Or.inr (Or.inl (by omega))
  have word16 : s48.regs.get .rax = addr (u64At m (a.genesis+16)) := by
    rw [v48,inp44.genesis]
    rw [show addr a.genesis + 16 = addr (a.genesis+16) by rw [addr,addr,BitVec.ofNat_add];rfl]
    rw [readSize_q_eq_ofNat_u64At _ s44.mem.read _ (fun _ => rfl) (inside16.fits he)]
    exact congrArg addr (prep44.input he space (by decide) inside16)
  have prep48 : Prefix m a 48 s48.mem.read := by rw [mem44];exact prep44
  generalize st48 : step i48 s48 = s52
  have w48 := single ha h48 i48 rfl (by decide) ⟨rfl,rfl⟩ st48.symm (xs := [wr (a.work+80)])
    (by simp [accessOf,dataAccesses,operandAccess,i48,Ea.addr,Ea.offset,inp48.work,rd,wr,Size.bytes,BitVec.ofNat_add])
  obtain ⟨pc48,live48,fp48,df48,mem48,k52⟩ := exec48 h48.live st48.symm
  have loc48 : s48.regs.get .rdx + 80 = addr (a.work+80) := by rw [inp48.work,addr,addr,BitVec.ofNat_add];rfl
  rw [loc48,word16] at mem48
  obtain ⟨frame48,write48⟩ := wrote he space (a := a) (p := a.work+80)
    (by unfold Mutable;omega) h48 (u64At m (a.genesis+16)) (u64At_lt _ _) mem48
  have h52 : Ready e a s52 52 := h48.store pc48 live48 fp48 df48 k52 frame48
  have inp52 := inp48.write k52
  have prep52 : Prefix m a 56 s52.mem.read :=
    prep48.next he space (by decide) (by omega) write48 (genesisWord (by decide) rfl)
  generalize st52 : step i52 s52 = s56
  have w52 := single ha h52 i52 rfl (by decide) ⟨rfl,rfl⟩ st52.symm (xs := [rd (a.genesis+24) 8])
    (by simp [accessOf,dataAccesses,operandAccess,i52,Ea.addr,Ea.offset,inp52.genesis,rd,wr,Size.bytes,BitVec.ofNat_add])
  obtain ⟨pc52,live52,fp52,df52,mem52,v56,k56⟩ := exec52 h52.live st52.symm
  have h56 : Ready e a s56 56 := h52.move pc52 live52 fp52 df52 mem52 .rax (by decide) k56
  have inp56 := inp52.next k56
  have inside24 : Inside a (a.genesis+24) 8 := Or.inr (Or.inl (by omega))
  have word24 : s56.regs.get .rax = addr (u64At m (a.genesis+24)) := by
    rw [v56,inp52.genesis]
    rw [show addr a.genesis + 24 = addr (a.genesis+24) by rw [addr,addr,BitVec.ofNat_add];rfl]
    rw [readSize_q_eq_ofNat_u64At _ s52.mem.read _ (fun _ => rfl) (inside24.fits he)]
    exact congrArg addr (prep52.input he space (by decide) inside24)
  have prep56 : Prefix m a 56 s56.mem.read := by rw [mem52];exact prep52
  generalize st56 : step i56 s56 = s60
  have w56 := single ha h56 i56 rfl (by decide) ⟨rfl,rfl⟩ st56.symm (xs := [wr (a.work+88)])
    (by simp [accessOf,dataAccesses,operandAccess,i56,Ea.addr,Ea.offset,inp56.work,rd,wr,Size.bytes,BitVec.ofNat_add])
  obtain ⟨pc56,live56,fp56,df56,mem56,k60⟩ := exec56 h56.live st56.symm
  have loc56 : s56.regs.get .rdx + 88 = addr (a.work+88) := by rw [inp56.work,addr,addr,BitVec.ofNat_add];rfl
  rw [loc56,word24] at mem56
  obtain ⟨frame56,write56⟩ := wrote he space (a := a) (p := a.work+88)
    (by unfold Mutable;omega) h56 (u64At m (a.genesis+24)) (u64At_lt _ _) mem56
  have h60 : Ready e a s60 60 := h56.store pc56 live56 fp56 df56 k60 frame56
  have inp60 := inp56.write k60
  have prep60 : Prefix m a 64 s60.mem.read :=
    prep56.next he space (by decide) (by omega) write56 (genesisWord (by decide) rfl)
  generalize st60 : step i60 s60 = s68
  have w60 := single ha h60 i60 rfl (by decide) ⟨rfl,rfl⟩ st60.symm (xs := [wr (a.work+96)])
    (by simp [accessOf,dataAccesses,operandAccess,i60,Ea.addr,Ea.offset,inp60.work,rd,wr,Size.bytes,BitVec.ofNat_add])
  obtain ⟨pc60,live60,fp60,df60,mem60,k68⟩ := exec60 h60.live st60.symm
  have loc60 : s60.regs.get .rdx + 96 = addr (a.work+96) := by rw [inp60.work,addr,addr,BitVec.ofNat_add];rfl
  rw [loc60] at mem60
  obtain ⟨frame60,write60⟩ := wrote he space (a := a) (p := a.work+96)
    (by unfold Mutable;omega) h60 64 (by decide) mem60
  have h68 : Ready e a s68 68 := h60.store pc60 live60 fp60 df60 k68 frame60
  have inp68 := inp60.write k68
  have staged := prep60.finish he space write60
  generalize st68 : step i68 s68 = s72
  have w68 := single ha h68 i68 rfl (by decide) ⟨rfl,rfl⟩ st68.symm (xs := [])
    rfl
  obtain ⟨pc68,live68,fp68,df68,mem68,v72,k72⟩ := exec68 h68.live st68.symm
  have h72 : Ready e a s72 72 := h68.move pc68 live68 fp68 df68 mem68 .rdi (by decide) k72
  generalize st72 : step i72 s72 = s76
  have w72 := single ha h72 i72 rfl (by decide) ⟨rfl,rfl⟩ st72.symm (xs := [])
    rfl
  obtain ⟨pc72,live72,fp72,df72,mem72,v76,k76⟩ := exec72 h72.live st72.symm
  have h76 : Ready e a s76 76 := h72.move pc72 live72 fp72 df72 mem72 .rsi (by decide) k76
  generalize st76 : step i76 s76 = s80
  have w76 := single ha h76 i76 rfl (by decide) ⟨rfl,rfl⟩ st76.symm (xs := [])
    rfl
  obtain ⟨pc76,live76,fp76,df76,mem76,v80,k80⟩ := exec76 h76.live st76.symm
  have h80 : Ready e a s80 80 := h76.move pc76 live76 fp76 df76 mem76 .rdx (by decide) k80
  refine ⟨s80,?_,h80,?_,?_,?_,?_⟩
  · exact w.join (w9.join (w11.join (w15.join (w17.join (w21.join (w25.join (w29.join (w32.join (w36.join (w40.join (w44.join (w48.join (w52.join (w56.join (w60.join (w68.join (w72.join (w76))))))))))))))))))
  · rw [mem76,mem72,mem68];exact staged
  · rw [k80 _ (by decide),k76 _ (by decide),v72,inp68.work,addr,addr,BitVec.ofNat_add]
    rfl
  · rw [k80 _ (by decide),v76,k72 _ (by decide),inp68.work,addr,addr,BitVec.ofNat_add]
    rfl
  · rw [v80,k76 _ (by decide),k72 _ (by decide),inp68.work,addr,addr,BitVec.ofNat_add]
    rfl

end Lantern.X86_64.ForkDataRoot
