import LanternProofs.X86_64.SeenAddBlock.Packed

namespace Lantern.Proofs.X86_64.SeenAddBlock

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.SeenAddBlock
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 4200000

set_option linter.unusedSimpArgs false
open BaseReward (rsp slot bytesLoaded_of_agree val_sub_toNat_lt run_append run_mono
  readSize_eq_of_agree readSize_q_writeN_self writeN_q_unchanged Trace obs visible Outside Saved keep
  visibleOne step_mov_store_rsp_disp step_call_rel rootBytes images)
variable {e d viewer : Contract.Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : Cpu}


theorem targetEq (e : Contract.Env) (l : Site) : e.base + 109#64 + disp e l = l.target := by
  unfold disp;bv_omega

def firstName := "lantern_seen_find_block"
def firstTrace (e : Contract.Env) (l : Site) : Trace :=
  [(e.base + addr 0,i0),
    (e.base + addr 4,i4),
    (e.base + addr 7,i7),
    (e.base + addr 10,i10),
    (e.base + addr 14,i14),
    (e.base + addr 19,i19),
    (e.base + addr 24,i24),
    (e.base + addr 29,i29),
    (e.base + addr 33,i33),
    (e.base + addr 37,i37),
    (e.base + addr 40,i40),
    (e.base + addr 45,i45),
    (e.base + addr 50,i50),
    (e.base + addr 59,i59),
    (e.base + addr 62,i62),
    (e.base + addr 67,i67),
    (e.base + addr 71,i71),
    (e.base + addr 76,i76),
    (e.base + addr 80,i80),
    (e.base + addr 85,i85),
    (e.base + addr 89,i89),
    (e.base + addr 94,i94),
    (e.base + addr 99,i99),
    (e.base + addr 104,(i104 (disp e l)))]

def initialReads (viewer : Contract.Env) (a : Args) :=
  visible viewer (addr a.payload) ++
    visible viewer (addr a.slot) ++
    visible viewer (addr (a.seen+40)) ++
    visible viewer (addr (a.seen+48)) ++
    visible viewer (addr (a.root+0)) ++
    visible viewer (addr (a.root+8)) ++
    visible viewer (addr (a.root+16)) ++
    visible viewer (addr (a.root+24))

structure Pre (e viewer : Contract.Env) (m : Lantern.Reference.Memory) (a : Args) (l : Site) (s : Cpu) : Prop where
  ready : Ready e m a l s
  saved : Saved e s
  packed : Packed e m a s
  caller : s.mem.readSize .q (rsp e) = e.cpu.mem.readSize .q (rsp e)
  chunk : Chunk e viewer e.cpu s (firstTrace e l) (initialReads viewer a) [] [firstName]

theorem beginCall (h : Layout e a l) (v : Valid e m a) (ent : Entry m a)
    (incl : ∀ p, stack e p → stack viewer p) : ∃ s, Pre e viewer m a l s := by
  let s0 := e.cpu
  have live0 : s0.ms = none := v.live
  have pc0 : s0.rip = e.base + 0#64 := by simpa [h.entry,s0] using v.pc
  have sp0 : s0.regs.get .rsp = rsp e := rfl
  have out0 : Outside e s0.mem := fun _ _ => rfl
  have save0 : Saved e s0 := fun _ _ => rfl
  have df0 : s0.flags.df = false := v.direction
  have arg0 : s0.regs.get .rdi = addr a.seen := v.argValues 0 (by simp [argsList])
  have arg1 : s0.regs.get .rsi = addr a.root := v.argValues 1 (by simp [argsList])
  have arg2 : s0.regs.get .rdx = addr a.payload := v.argValues 2 (by simp [argsList])
  have arg3 : s0.regs.get .rcx = addr a.slot := v.argValues 3 (by simp [argsList])
  obtain ⟨s4,eq0⟩ : ∃ y, y = X86.step i0 s0 := ⟨_,rfl⟩
  have fact0 := step_sub_rsp s0 live0
  try dsimp only at fact0
  have tmp0 := eq0.symm
  dsimp only [i0] at tmp0
  erw [tmp0] at fact0
  obtain ⟨live4,mem4,ip4,dir4,val4,reg4⟩ := fact0
  have df4 := dir4.trans df0
  have c0 := single (viewer:=viewer) (off:=0) (i:=i0) h v (cleanStack v out0) pc0 rfl
    (by change 0+4 ≤ 245;decide) live0 eq0 (depth0 h sp0) [] [] [] rfl rfl rfl
  have pc4 : s4.rip = e.base + 4#64 := by rw [ip4,pc0,BitVec.add_assoc] <;> rfl
  have sp4 : s4.regs.get .rsp = frame e := val4
  have save4 := keep (r:=.rsp) (by simp [sysvCalleeSaved]) save0 reg4
  have out4 : Outside e s4.mem := by rw [mem4];exact out0

  have ad4 : s4.regs.get .rdx + 0#64 = addr a.payload := by
    rw [reg4 _ (by decide),arg2];rw [BitVec.add_zero]
  have load4 := readOriginal (s:=s4) v out4 a.payload ent.pay.fit ent.pay.rd
  obtain ⟨s7,eq4⟩ : ∃ y, y = X86.step i4 s4 := ⟨_,rfl⟩
  have fact4 := loadQ s4 .rdx 0#64 .rdx 3 live4
  try dsimp only at fact4
  have tmp4 := eq4.symm
  dsimp only [i4] at tmp4
  erw [tmp4] at fact4
  obtain ⟨live7,mem7,ip7,dir7,val7,reg7⟩ := fact4
  have df7 := dir7.trans df4
  have c4 := single (viewer:=viewer) (off:=4) (i:=i4) h v (cleanStack v out4) pc4 rfl
    (by change 4+3 ≤ 245;decide) live4 eq4 (depthLocal h sp4) (visible viewer (addr a.payload)) [] [] (by
      rw [visibleQ (b:=s4.regs.get .rdx + 0#64) (by simp [i4,opAccess,accessOf,dataAccesses,operandAccess,Ea.addr,Ea.offset]),ad4]) rfl rfl
  have pc7 : s7.rip = e.base + 7#64 := by rw [ip7,pc4,BitVec.add_assoc] <;> rfl
  have sp7 : s7.regs.get .rsp = frame e := by rw [reg7 _ (by decide),sp4]
  have save7 := keep (r:=.rdx) (by simp [sysvCalleeSaved]) save4 reg7
  have out7 : Outside e s7.mem := by rw [mem7];exact out4
  have set7 : s7.regs.get .rdx = addr (u64At m a.payload) := by rw [val7,ad4,load4]

  have ad7 : s7.regs.get .rcx + 0#64 = addr a.slot := by
    rw [reg7 _ (by decide),reg4 _ (by decide),arg3];rw [BitVec.add_zero]
  have load7 := readOriginal (s:=s7) v out7 a.slot ent.time.fit ent.time.rd
  obtain ⟨s10,eq7⟩ : ∃ y, y = X86.step i7 s7 := ⟨_,rfl⟩
  have fact7 := loadQ s7 .rcx 0#64 .rcx 3 live7
  try dsimp only at fact7
  have tmp7 := eq7.symm
  dsimp only [i7] at tmp7
  erw [tmp7] at fact7
  obtain ⟨live10,mem10,ip10,dir10,val10,reg10⟩ := fact7
  have df10 := dir10.trans df7
  have c7 := single (viewer:=viewer) (off:=7) (i:=i7) h v (cleanStack v out7) pc7 rfl
    (by change 7+3 ≤ 245;decide) live7 eq7 (depthLocal h sp7) (visible viewer (addr a.slot)) [] [] (by
      rw [visibleQ (b:=s7.regs.get .rcx + 0#64) (by simp [i7,opAccess,accessOf,dataAccesses,operandAccess,Ea.addr,Ea.offset]),ad7]) rfl rfl
  have pc10 : s10.rip = e.base + 10#64 := by rw [ip10,pc7,BitVec.add_assoc] <;> rfl
  have sp10 : s10.regs.get .rsp = frame e := by rw [reg10 _ (by decide),sp7]
  have save10 := keep (r:=.rcx) (by simp [sysvCalleeSaved]) save7 reg10
  have out10 : Outside e s10.mem := by rw [mem10];exact out7
  have set10 : s10.regs.get .rcx = addr (u64At m a.slot) := by rw [val10,ad7,load7]

  have ad10 : s10.regs.get .rsp + 0#64 = rsp e - addr 104 := by
    rw [sp10,cellEq e a 0 (by decide)];rfl
  obtain ⟨s14,eq10⟩ : ∃ y, y = X86.step i10 s10 := ⟨_,rfl⟩
  have fact10 := step_mov_store_rsp_disp s10 0#64 .rdi 4 live10
  try dsimp only at fact10
  have tmp10 := eq10.symm
  dsimp only [i10] at tmp10
  erw [tmp10] at fact10
  obtain ⟨live14,mem14,ip14,dir14,reg14⟩ := fact10
  have df14 := dir14.trans df10
  have c10 := single (viewer:=viewer) (off:=10) (i:=i10) h v (cleanStack v out10) pc10 rfl
    (by change 10+4 ≤ 245;decide) live10 eq10 (depthLocal h sp10) [] [] [] rfl (by
      rw [visibleQ (b:=s10.regs.get .rsp + 0#64) (by simp [i10,opAccess,accessOf,dataAccesses,operandAccess,Ea.addr,Ea.offset]),ad10]
      exact masked h v incl 104 (by decide)) rfl
  have pc14 : s14.rip = e.base + 14#64 := by rw [ip14,pc10,BitVec.add_assoc] <;> rfl
  have sp14 : s14.regs.get .rsp = frame e := by rw [reg14,sp10]
  have save14 : Saved e s14 := by intro g hg;rw [reg14];exact save10 g hg
  rw [ad10,reg10 _ (by decide),reg7 _ (by decide),reg4 _ (by decide),arg0] at mem14
  have out14 : Outside e s14.mem := by rw [mem14];exact store h v out10 104 (by decide) _

  have ad14 : s14.regs.get .rsp + 8#64 = rsp e - addr 96 := by
    rw [sp14,cellEq e a 8 (by decide)];rfl
  obtain ⟨s19,eq14⟩ : ∃ y, y = X86.step i14 s14 := ⟨_,rfl⟩
  have fact14 := step_mov_store_rsp_disp s14 8#64 .rsi 5 live14
  try dsimp only at fact14
  have tmp14 := eq14.symm
  dsimp only [i14] at tmp14
  erw [tmp14] at fact14
  obtain ⟨live19,mem19,ip19,dir19,reg19⟩ := fact14
  have df19 := dir19.trans df14
  have c14 := single (viewer:=viewer) (off:=14) (i:=i14) h v (cleanStack v out14) pc14 rfl
    (by change 14+5 ≤ 245;decide) live14 eq14 (depthLocal h sp14) [] [] [] rfl (by
      rw [visibleQ (b:=s14.regs.get .rsp + 8#64) (by simp [i14,opAccess,accessOf,dataAccesses,operandAccess,Ea.addr,Ea.offset]),ad14]
      exact masked h v incl 96 (by decide)) rfl
  have pc19 : s19.rip = e.base + 19#64 := by rw [ip19,pc14,BitVec.add_assoc] <;> rfl
  have sp19 : s19.regs.get .rsp = frame e := by rw [reg19,sp14]
  have save19 : Saved e s19 := by intro g hg;rw [reg19];exact save14 g hg
  rw [ad14,reg14,reg10 _ (by decide),reg7 _ (by decide),reg4 _ (by decide),arg1] at mem19
  have out19 : Outside e s19.mem := by rw [mem19];exact store h v out14 96 (by decide) _

  have ad19 : s19.regs.get .rsp + 16#64 = rsp e - addr 88 := by
    rw [sp19,cellEq e a 16 (by decide)];rfl
  obtain ⟨s24,eq19⟩ : ∃ y, y = X86.step i19 s19 := ⟨_,rfl⟩
  have fact19 := step_mov_store_rsp_disp s19 16#64 .rdx 5 live19
  try dsimp only at fact19
  have tmp19 := eq19.symm
  dsimp only [i19] at tmp19
  erw [tmp19] at fact19
  obtain ⟨live24,mem24,ip24,dir24,reg24⟩ := fact19
  have df24 := dir24.trans df19
  have c19 := single (viewer:=viewer) (off:=19) (i:=i19) h v (cleanStack v out19) pc19 rfl
    (by change 19+5 ≤ 245;decide) live19 eq19 (depthLocal h sp19) [] [] [] rfl (by
      rw [visibleQ (b:=s19.regs.get .rsp + 16#64) (by simp [i19,opAccess,accessOf,dataAccesses,operandAccess,Ea.addr,Ea.offset]),ad19]
      exact masked h v incl 88 (by decide)) rfl
  have pc24 : s24.rip = e.base + 24#64 := by rw [ip24,pc19,BitVec.add_assoc] <;> rfl
  have sp24 : s24.regs.get .rsp = frame e := by rw [reg24,sp19]
  have save24 : Saved e s24 := by intro g hg;rw [reg24];exact save19 g hg
  rw [ad19,reg19,reg14,reg10 _ (by decide),set7] at mem24
  have out24 : Outside e s24.mem := by rw [mem24];exact store h v out19 88 (by decide) _

  have ad24 : s24.regs.get .rsp + 24#64 = rsp e - addr 80 := by
    rw [sp24,cellEq e a 24 (by decide)];rfl
  obtain ⟨s29,eq24⟩ : ∃ y, y = X86.step i24 s24 := ⟨_,rfl⟩
  have fact24 := step_mov_store_rsp_disp s24 24#64 .rcx 5 live24
  try dsimp only at fact24
  have tmp24 := eq24.symm
  dsimp only [i24] at tmp24
  erw [tmp24] at fact24
  obtain ⟨live29,mem29,ip29,dir29,reg29⟩ := fact24
  have df29 := dir29.trans df24
  have c24 := single (viewer:=viewer) (off:=24) (i:=i24) h v (cleanStack v out24) pc24 rfl
    (by change 24+5 ≤ 245;decide) live24 eq24 (depthLocal h sp24) [] [] [] rfl (by
      rw [visibleQ (b:=s24.regs.get .rsp + 24#64) (by simp [i24,opAccess,accessOf,dataAccesses,operandAccess,Ea.addr,Ea.offset]),ad24]
      exact masked h v incl 80 (by decide)) rfl
  have pc29 : s29.rip = e.base + 29#64 := by rw [ip29,pc24,BitVec.add_assoc] <;> rfl
  have sp29 : s29.regs.get .rsp = frame e := by rw [reg29,sp24]
  have save29 : Saved e s29 := by intro g hg;rw [reg29];exact save24 g hg
  rw [ad24,reg24,reg19,reg14,set10] at mem29
  have out29 : Outside e s29.mem := by rw [mem29];exact store h v out24 80 (by decide) _

  have ad29 : s29.regs.get .rdi + 40#64 = addr (a.seen+40) := by
    rw [reg29,reg24,reg19,reg14,reg10 _ (by decide),reg7 _ (by decide),reg4 _ (by decide),arg0];exact (BitVec.ofNat_add ..).symm
  have load29 := readOriginal (s:=s29) v out29 (a.seen+40) (ent.header 40 (by decide) (by decide)).fit (ent.header 40 (by decide) (by decide)).rd
  obtain ⟨s33,eq29⟩ : ∃ y, y = X86.step i29 s29 := ⟨_,rfl⟩
  have fact29 := loadQ s29 .rdi 40#64 .rax 4 live29
  try dsimp only at fact29
  have tmp29 := eq29.symm
  dsimp only [i29] at tmp29
  erw [tmp29] at fact29
  obtain ⟨live33,mem33,ip33,dir33,val33,reg33⟩ := fact29
  have df33 := dir33.trans df29
  have c29 := single (viewer:=viewer) (off:=29) (i:=i29) h v (cleanStack v out29) pc29 rfl
    (by change 29+4 ≤ 245;decide) live29 eq29 (depthLocal h sp29) (visible viewer (addr (a.seen+40))) [] [] (by
      rw [visibleQ (b:=s29.regs.get .rdi + 40#64) (by simp [i29,opAccess,accessOf,dataAccesses,operandAccess,Ea.addr,Ea.offset]),ad29]) rfl rfl
  have pc33 : s33.rip = e.base + 33#64 := by rw [ip33,pc29,BitVec.add_assoc] <;> rfl
  have sp33 : s33.regs.get .rsp = frame e := by rw [reg33 _ (by decide),sp29]
  have save33 := keep (r:=.rax) (by simp [sysvCalleeSaved]) save29 reg33
  have out33 : Outside e s33.mem := by rw [mem33];exact out29
  have set33 : s33.regs.get .rax = addr a.blocks := by rw [val33,ad29,load29];rw [ent.blocksEq]

  have ad33 : s33.regs.get .rdi + 48#64 = addr (a.seen+48) := by
    rw [reg33 _ (by decide),reg29,reg24,reg19,reg14,reg10 _ (by decide),reg7 _ (by decide),reg4 _ (by decide),arg0];exact (BitVec.ofNat_add ..).symm
  have load33 := readOriginal (s:=s33) v out33 (a.seen+48) (ent.header 48 (by decide) (by decide)).fit (ent.header 48 (by decide) (by decide)).rd
  obtain ⟨s37,eq33⟩ : ∃ y, y = X86.step i33 s33 := ⟨_,rfl⟩
  have fact33 := loadQ s33 .rdi 48#64 .rcx 4 live33
  try dsimp only at fact33
  have tmp33 := eq33.symm
  dsimp only [i33] at tmp33
  erw [tmp33] at fact33
  obtain ⟨live37,mem37,ip37,dir37,val37,reg37⟩ := fact33
  have df37 := dir37.trans df33
  have c33 := single (viewer:=viewer) (off:=33) (i:=i33) h v (cleanStack v out33) pc33 rfl
    (by change 33+4 ≤ 245;decide) live33 eq33 (depthLocal h sp33) (visible viewer (addr (a.seen+48))) [] [] (by
      rw [visibleQ (b:=s33.regs.get .rdi + 48#64) (by simp [i33,opAccess,accessOf,dataAccesses,operandAccess,Ea.addr,Ea.offset]),ad33]) rfl rfl
  have pc37 : s37.rip = e.base + 37#64 := by rw [ip37,pc33,BitVec.add_assoc] <;> rfl
  have sp37 : s37.regs.get .rsp = frame e := by rw [reg37 _ (by decide),sp33]
  have save37 := keep (r:=.rcx) (by simp [sysvCalleeSaved]) save33 reg37
  have out37 : Outside e s37.mem := by rw [mem37];exact out33
  have set37 : s37.regs.get .rcx = addr a.count := by rw [val37,ad33,load33];exact congrArg addr ent.countEq

  obtain ⟨s40,eq37⟩ : ∃ y, y = X86.step i37 s37 := ⟨_,rfl⟩
  have fact37 := addTable s37 live37
  try dsimp only at fact37
  have tmp37 := eq37.symm
  dsimp only [i37] at tmp37
  erw [tmp37] at fact37
  obtain ⟨live40,mem40,ip40,dir40,val40,reg40⟩ := fact37
  have df40 := dir40.trans df37
  have c37 := single (viewer:=viewer) (off:=37) (i:=i37) h v (cleanStack v out37) pc37 rfl
    (by change 37+3 ≤ 245;decide) live37 eq37 (depthLocal h sp37) [] [] [] rfl rfl rfl
  have pc40 : s40.rip = e.base + 40#64 := by rw [ip40,pc37,BitVec.add_assoc] <;> rfl
  have sp40 : s40.regs.get .rsp = frame e := by rw [reg40 _ (by decide),sp37]
  have save40 := keep (r:=.rdi) (by simp [sysvCalleeSaved]) save37 reg40
  have out40 : Outside e s40.mem := by rw [mem40];exact out37
  have set40 : s40.regs.get .rdi = addr (table a) := by rw [val40,reg37 _ (by decide),reg33 _ (by decide),reg29,reg24,reg19,reg14,reg10 _ (by decide),reg7 _ (by decide),reg4 _ (by decide),arg0,reg37 _ (by decide),set33];exact (BitVec.ofNat_add ..).symm

  have ad40 : s40.regs.get .rsp + 88#64 = rsp e - addr 16 := by
    rw [sp40,cellEq e a 88 (by decide)];rfl
  obtain ⟨s45,eq40⟩ : ∃ y, y = X86.step i40 s40 := ⟨_,rfl⟩
  have fact40 := step_mov_store_rsp_disp s40 88#64 .rdi 5 live40
  try dsimp only at fact40
  have tmp40 := eq40.symm
  dsimp only [i40] at tmp40
  erw [tmp40] at fact40
  obtain ⟨live45,mem45,ip45,dir45,reg45⟩ := fact40
  have df45 := dir45.trans df40
  have c40 := single (viewer:=viewer) (off:=40) (i:=i40) h v (cleanStack v out40) pc40 rfl
    (by change 40+5 ≤ 245;decide) live40 eq40 (depthLocal h sp40) [] [] [] rfl (by
      rw [visibleQ (b:=s40.regs.get .rsp + 88#64) (by simp [i40,opAccess,accessOf,dataAccesses,operandAccess,Ea.addr,Ea.offset]),ad40]
      exact masked h v incl 16 (by decide)) rfl
  have pc45 : s45.rip = e.base + 45#64 := by rw [ip45,pc40,BitVec.add_assoc] <;> rfl
  have sp45 : s45.regs.get .rsp = frame e := by rw [reg45,sp40]
  have save45 : Saved e s45 := by intro g hg;rw [reg45];exact save40 g hg
  rw [ad40,set40] at mem45
  have out45 : Outside e s45.mem := by rw [mem45];exact store h v out40 16 (by decide) _

  have ad45 : s45.regs.get .rsp + 64#64 = rsp e - addr 40 := by
    rw [sp45,cellEq e a 64 (by decide)];rfl
  obtain ⟨s50,eq45⟩ : ∃ y, y = X86.step i45 s45 := ⟨_,rfl⟩
  have fact45 := step_mov_store_rsp_disp s45 64#64 .rcx 5 live45
  try dsimp only at fact45
  have tmp45 := eq45.symm
  dsimp only [i45] at tmp45
  erw [tmp45] at fact45
  obtain ⟨live50,mem50,ip50,dir50,reg50⟩ := fact45
  have df50 := dir50.trans df45
  have c45 := single (viewer:=viewer) (off:=45) (i:=i45) h v (cleanStack v out45) pc45 rfl
    (by change 45+5 ≤ 245;decide) live45 eq45 (depthLocal h sp45) [] [] [] rfl (by
      rw [visibleQ (b:=s45.regs.get .rsp + 64#64) (by simp [i45,opAccess,accessOf,dataAccesses,operandAccess,Ea.addr,Ea.offset]),ad45]
      exact masked h v incl 40 (by decide)) rfl
  have pc50 : s50.rip = e.base + 50#64 := by rw [ip50,pc45,BitVec.add_assoc] <;> rfl
  have sp50 : s50.regs.get .rsp = frame e := by rw [reg50,sp45]
  have save50 : Saved e s50 := by intro g hg;rw [reg50];exact save45 g hg
  rw [ad45,reg45,reg40 _ (by decide),set37] at mem50
  have out50 : Outside e s50.mem := by rw [mem50];exact store h v out45 40 (by decide) _

  have ad50 : s50.regs.get .rsp + 72#64 = rsp e - addr 32 := by
    rw [sp50,cellEq e a 72 (by decide)];rfl
  obtain ⟨s59,eq50⟩ : ∃ y, y = X86.step i50 s50 := ⟨_,rfl⟩
  have fact50 := storeStride s50 live50
  try dsimp only at fact50
  have tmp50 := eq50.symm
  dsimp only [i50] at tmp50
  erw [tmp50] at fact50
  obtain ⟨live59,mem59,ip59,dir59,reg59⟩ := fact50
  have df59 := dir59.trans df50
  have c50 := single (viewer:=viewer) (off:=50) (i:=i50) h v (cleanStack v out50) pc50 rfl
    (by change 50+9 ≤ 245;decide) live50 eq50 (depthLocal h sp50) [] [] [] rfl (by
      rw [visibleQ (b:=s50.regs.get .rsp + 72#64) (by simp [i50,opAccess,accessOf,dataAccesses,operandAccess,Ea.addr,Ea.offset]),ad50]
      exact masked h v incl 32 (by decide)) rfl
  have pc59 : s59.rip = e.base + 59#64 := by rw [ip59,pc50,BitVec.add_assoc] <;> rfl
  have sp59 : s59.regs.get .rsp = frame e := by rw [reg59,sp50]
  have save59 : Saved e s59 := by intro g hg;rw [reg59];exact save50 g hg
  rw [ad50] at mem59
  have out59 : Outside e s59.mem := by rw [mem59];exact store h v out50 32 (by decide) _

  have ad59 : s59.regs.get .rsi + 0#64 = addr (a.root+0) := by
    rw [reg59,reg50,reg45,reg40 _ (by decide),reg37 _ (by decide),reg33 _ (by decide),reg29,reg24,reg19,reg14,reg10 _ (by decide),reg7 _ (by decide),reg4 _ (by decide),arg1];exact (BitVec.ofNat_add ..).symm
  have load59 := readOriginal (s:=s59) v out59 (a.root+0) (ent.key 0 (by decide) (by decide)).fit (ent.key 0 (by decide) (by decide)).rd
  obtain ⟨s62,eq59⟩ : ∃ y, y = X86.step i59 s59 := ⟨_,rfl⟩
  have fact59 := loadQ s59 .rsi 0#64 .rax 3 live59
  try dsimp only at fact59
  have tmp59 := eq59.symm
  dsimp only [i59] at tmp59
  erw [tmp59] at fact59
  obtain ⟨live62,mem62,ip62,dir62,val62,reg62⟩ := fact59
  have df62 := dir62.trans df59
  have c59 := single (viewer:=viewer) (off:=59) (i:=i59) h v (cleanStack v out59) pc59 rfl
    (by change 59+3 ≤ 245;decide) live59 eq59 (depthLocal h sp59) (visible viewer (addr (a.root+0))) [] [] (by
      rw [visibleQ (b:=s59.regs.get .rsi + 0#64) (by simp [i59,opAccess,accessOf,dataAccesses,operandAccess,Ea.addr,Ea.offset]),ad59]) rfl rfl
  have pc62 : s62.rip = e.base + 62#64 := by rw [ip62,pc59,BitVec.add_assoc] <;> rfl
  have sp62 : s62.regs.get .rsp = frame e := by rw [reg62 _ (by decide),sp59]
  have save62 := keep (r:=.rax) (by simp [sysvCalleeSaved]) save59 reg62
  have out62 : Outside e s62.mem := by rw [mem62];exact out59
  have set62 : s62.regs.get .rax = addr (u64At m (a.root+0)) := by rw [val62,ad59,load59]

  have ad62 : s62.regs.get .rsp + 32#64 = rsp e - addr 72 := by
    rw [sp62,cellEq e a 32 (by decide)];rfl
  obtain ⟨s67,eq62⟩ : ∃ y, y = X86.step i62 s62 := ⟨_,rfl⟩
  have fact62 := step_mov_store_rsp_disp s62 32#64 .rax 5 live62
  try dsimp only at fact62
  have tmp62 := eq62.symm
  dsimp only [i62] at tmp62
  erw [tmp62] at fact62
  obtain ⟨live67,mem67,ip67,dir67,reg67⟩ := fact62
  have df67 := dir67.trans df62
  have c62 := single (viewer:=viewer) (off:=62) (i:=i62) h v (cleanStack v out62) pc62 rfl
    (by change 62+5 ≤ 245;decide) live62 eq62 (depthLocal h sp62) [] [] [] rfl (by
      rw [visibleQ (b:=s62.regs.get .rsp + 32#64) (by simp [i62,opAccess,accessOf,dataAccesses,operandAccess,Ea.addr,Ea.offset]),ad62]
      exact masked h v incl 72 (by decide)) rfl
  have pc67 : s67.rip = e.base + 67#64 := by rw [ip67,pc62,BitVec.add_assoc] <;> rfl
  have sp67 : s67.regs.get .rsp = frame e := by rw [reg67,sp62]
  have save67 : Saved e s67 := by intro g hg;rw [reg67];exact save62 g hg
  rw [ad62,set62] at mem67
  have out67 : Outside e s67.mem := by rw [mem67];exact store h v out62 72 (by decide) _

  have ad67 : s67.regs.get .rsi + 8#64 = addr (a.root+8) := by
    rw [reg67,reg62 _ (by decide),reg59,reg50,reg45,reg40 _ (by decide),reg37 _ (by decide),reg33 _ (by decide),reg29,reg24,reg19,reg14,reg10 _ (by decide),reg7 _ (by decide),reg4 _ (by decide),arg1];exact (BitVec.ofNat_add ..).symm
  have load67 := readOriginal (s:=s67) v out67 (a.root+8) (ent.key 8 (by decide) (by decide)).fit (ent.key 8 (by decide) (by decide)).rd
  obtain ⟨s71,eq67⟩ : ∃ y, y = X86.step i67 s67 := ⟨_,rfl⟩
  have fact67 := loadQ s67 .rsi 8#64 .rax 4 live67
  try dsimp only at fact67
  have tmp67 := eq67.symm
  dsimp only [i67] at tmp67
  erw [tmp67] at fact67
  obtain ⟨live71,mem71,ip71,dir71,val71,reg71⟩ := fact67
  have df71 := dir71.trans df67
  have c67 := single (viewer:=viewer) (off:=67) (i:=i67) h v (cleanStack v out67) pc67 rfl
    (by change 67+4 ≤ 245;decide) live67 eq67 (depthLocal h sp67) (visible viewer (addr (a.root+8))) [] [] (by
      rw [visibleQ (b:=s67.regs.get .rsi + 8#64) (by simp [i67,opAccess,accessOf,dataAccesses,operandAccess,Ea.addr,Ea.offset]),ad67]) rfl rfl
  have pc71 : s71.rip = e.base + 71#64 := by rw [ip71,pc67,BitVec.add_assoc] <;> rfl
  have sp71 : s71.regs.get .rsp = frame e := by rw [reg71 _ (by decide),sp67]
  have save71 := keep (r:=.rax) (by simp [sysvCalleeSaved]) save67 reg71
  have out71 : Outside e s71.mem := by rw [mem71];exact out67
  have set71 : s71.regs.get .rax = addr (u64At m (a.root+8)) := by rw [val71,ad67,load67]

  have ad71 : s71.regs.get .rsp + 40#64 = rsp e - addr 64 := by
    rw [sp71,cellEq e a 40 (by decide)];rfl
  obtain ⟨s76,eq71⟩ : ∃ y, y = X86.step i71 s71 := ⟨_,rfl⟩
  have fact71 := step_mov_store_rsp_disp s71 40#64 .rax 5 live71
  try dsimp only at fact71
  have tmp71 := eq71.symm
  dsimp only [i71] at tmp71
  erw [tmp71] at fact71
  obtain ⟨live76,mem76,ip76,dir76,reg76⟩ := fact71
  have df76 := dir76.trans df71
  have c71 := single (viewer:=viewer) (off:=71) (i:=i71) h v (cleanStack v out71) pc71 rfl
    (by change 71+5 ≤ 245;decide) live71 eq71 (depthLocal h sp71) [] [] [] rfl (by
      rw [visibleQ (b:=s71.regs.get .rsp + 40#64) (by simp [i71,opAccess,accessOf,dataAccesses,operandAccess,Ea.addr,Ea.offset]),ad71]
      exact masked h v incl 64 (by decide)) rfl
  have pc76 : s76.rip = e.base + 76#64 := by rw [ip76,pc71,BitVec.add_assoc] <;> rfl
  have sp76 : s76.regs.get .rsp = frame e := by rw [reg76,sp71]
  have save76 : Saved e s76 := by intro g hg;rw [reg76];exact save71 g hg
  rw [ad71,set71] at mem76
  have out76 : Outside e s76.mem := by rw [mem76];exact store h v out71 64 (by decide) _

  have ad76 : s76.regs.get .rsi + 16#64 = addr (a.root+16) := by
    rw [reg76,reg71 _ (by decide),reg67,reg62 _ (by decide),reg59,reg50,reg45,reg40 _ (by decide),reg37 _ (by decide),reg33 _ (by decide),reg29,reg24,reg19,reg14,reg10 _ (by decide),reg7 _ (by decide),reg4 _ (by decide),arg1];exact (BitVec.ofNat_add ..).symm
  have load76 := readOriginal (s:=s76) v out76 (a.root+16) (ent.key 16 (by decide) (by decide)).fit (ent.key 16 (by decide) (by decide)).rd
  obtain ⟨s80,eq76⟩ : ∃ y, y = X86.step i76 s76 := ⟨_,rfl⟩
  have fact76 := loadQ s76 .rsi 16#64 .rax 4 live76
  try dsimp only at fact76
  have tmp76 := eq76.symm
  dsimp only [i76] at tmp76
  erw [tmp76] at fact76
  obtain ⟨live80,mem80,ip80,dir80,val80,reg80⟩ := fact76
  have df80 := dir80.trans df76
  have c76 := single (viewer:=viewer) (off:=76) (i:=i76) h v (cleanStack v out76) pc76 rfl
    (by change 76+4 ≤ 245;decide) live76 eq76 (depthLocal h sp76) (visible viewer (addr (a.root+16))) [] [] (by
      rw [visibleQ (b:=s76.regs.get .rsi + 16#64) (by simp [i76,opAccess,accessOf,dataAccesses,operandAccess,Ea.addr,Ea.offset]),ad76]) rfl rfl
  have pc80 : s80.rip = e.base + 80#64 := by rw [ip80,pc76,BitVec.add_assoc] <;> rfl
  have sp80 : s80.regs.get .rsp = frame e := by rw [reg80 _ (by decide),sp76]
  have save80 := keep (r:=.rax) (by simp [sysvCalleeSaved]) save76 reg80
  have out80 : Outside e s80.mem := by rw [mem80];exact out76
  have set80 : s80.regs.get .rax = addr (u64At m (a.root+16)) := by rw [val80,ad76,load76]

  have ad80 : s80.regs.get .rsp + 48#64 = rsp e - addr 56 := by
    rw [sp80,cellEq e a 48 (by decide)];rfl
  obtain ⟨s85,eq80⟩ : ∃ y, y = X86.step i80 s80 := ⟨_,rfl⟩
  have fact80 := step_mov_store_rsp_disp s80 48#64 .rax 5 live80
  try dsimp only at fact80
  have tmp80 := eq80.symm
  dsimp only [i80] at tmp80
  erw [tmp80] at fact80
  obtain ⟨live85,mem85,ip85,dir85,reg85⟩ := fact80
  have df85 := dir85.trans df80
  have c80 := single (viewer:=viewer) (off:=80) (i:=i80) h v (cleanStack v out80) pc80 rfl
    (by change 80+5 ≤ 245;decide) live80 eq80 (depthLocal h sp80) [] [] [] rfl (by
      rw [visibleQ (b:=s80.regs.get .rsp + 48#64) (by simp [i80,opAccess,accessOf,dataAccesses,operandAccess,Ea.addr,Ea.offset]),ad80]
      exact masked h v incl 56 (by decide)) rfl
  have pc85 : s85.rip = e.base + 85#64 := by rw [ip85,pc80,BitVec.add_assoc] <;> rfl
  have sp85 : s85.regs.get .rsp = frame e := by rw [reg85,sp80]
  have save85 : Saved e s85 := by intro g hg;rw [reg85];exact save80 g hg
  rw [ad80,set80] at mem85
  have out85 : Outside e s85.mem := by rw [mem85];exact store h v out80 56 (by decide) _

  have ad85 : s85.regs.get .rsi + 24#64 = addr (a.root+24) := by
    rw [reg85,reg80 _ (by decide),reg76,reg71 _ (by decide),reg67,reg62 _ (by decide),reg59,reg50,reg45,reg40 _ (by decide),reg37 _ (by decide),reg33 _ (by decide),reg29,reg24,reg19,reg14,reg10 _ (by decide),reg7 _ (by decide),reg4 _ (by decide),arg1];exact (BitVec.ofNat_add ..).symm
  have load85 := readOriginal (s:=s85) v out85 (a.root+24) (ent.key 24 (by decide) (by decide)).fit (ent.key 24 (by decide) (by decide)).rd
  obtain ⟨s89,eq85⟩ : ∃ y, y = X86.step i85 s85 := ⟨_,rfl⟩
  have fact85 := loadQ s85 .rsi 24#64 .rax 4 live85
  try dsimp only at fact85
  have tmp85 := eq85.symm
  dsimp only [i85] at tmp85
  erw [tmp85] at fact85
  obtain ⟨live89,mem89,ip89,dir89,val89,reg89⟩ := fact85
  have df89 := dir89.trans df85
  have c85 := single (viewer:=viewer) (off:=85) (i:=i85) h v (cleanStack v out85) pc85 rfl
    (by change 85+4 ≤ 245;decide) live85 eq85 (depthLocal h sp85) (visible viewer (addr (a.root+24))) [] [] (by
      rw [visibleQ (b:=s85.regs.get .rsi + 24#64) (by simp [i85,opAccess,accessOf,dataAccesses,operandAccess,Ea.addr,Ea.offset]),ad85]) rfl rfl
  have pc89 : s89.rip = e.base + 89#64 := by rw [ip89,pc85,BitVec.add_assoc] <;> rfl
  have sp89 : s89.regs.get .rsp = frame e := by rw [reg89 _ (by decide),sp85]
  have save89 := keep (r:=.rax) (by simp [sysvCalleeSaved]) save85 reg89
  have out89 : Outside e s89.mem := by rw [mem89];exact out85
  have set89 : s89.regs.get .rax = addr (u64At m (a.root+24)) := by rw [val89,ad85,load85]

  have ad89 : s89.regs.get .rsp + 56#64 = rsp e - addr 48 := by
    rw [sp89,cellEq e a 56 (by decide)];rfl
  obtain ⟨s94,eq89⟩ : ∃ y, y = X86.step i89 s89 := ⟨_,rfl⟩
  have fact89 := step_mov_store_rsp_disp s89 56#64 .rax 5 live89
  try dsimp only at fact89
  have tmp89 := eq89.symm
  dsimp only [i89] at tmp89
  erw [tmp89] at fact89
  obtain ⟨live94,mem94,ip94,dir94,reg94⟩ := fact89
  have df94 := dir94.trans df89
  have c89 := single (viewer:=viewer) (off:=89) (i:=i89) h v (cleanStack v out89) pc89 rfl
    (by change 89+5 ≤ 245;decide) live89 eq89 (depthLocal h sp89) [] [] [] rfl (by
      rw [visibleQ (b:=s89.regs.get .rsp + 56#64) (by simp [i89,opAccess,accessOf,dataAccesses,operandAccess,Ea.addr,Ea.offset]),ad89]
      exact masked h v incl 48 (by decide)) rfl
  have pc94 : s94.rip = e.base + 94#64 := by rw [ip94,pc89,BitVec.add_assoc] <;> rfl
  have sp94 : s94.regs.get .rsp = frame e := by rw [reg94,sp89]
  have save94 : Saved e s94 := by intro g hg;rw [reg94];exact save89 g hg
  rw [ad89,set89] at mem94
  have out94 : Outside e s94.mem := by rw [mem94];exact store h v out89 48 (by decide) _

  obtain ⟨s99,eq94⟩ : ∃ y, y = X86.step i94 s94 := ⟨_,rfl⟩
  have fact94 := leaQ s94 .rsi 32#64 live94
  try dsimp only at fact94
  have tmp94 := eq94.symm
  dsimp only [i94] at tmp94
  erw [tmp94] at fact94
  obtain ⟨live99,mem99,ip99,dir99,val99,reg99⟩ := fact94
  have df99 := dir99.trans df94
  have c94 := single (viewer:=viewer) (off:=94) (i:=i94) h v (cleanStack v out94) pc94 rfl
    (by change 94+5 ≤ 245;decide) live94 eq94 (depthLocal h sp94) [] [] [] rfl rfl rfl
  have pc99 : s99.rip = e.base + 99#64 := by rw [ip99,pc94,BitVec.add_assoc] <;> rfl
  have sp99 : s99.regs.get .rsp = frame e := by rw [reg99 _ (by decide),sp94]
  have save99 := keep (r:=.rsi) (by simp [sysvCalleeSaved]) save94 reg99
  have out99 : Outside e s99.mem := by rw [mem99];exact out94
  have set99 : s99.regs.get .rsi = addr (query e) := by rw [val99,sp94,cellEq e a 32 (by decide)];simp only [cell,query,output,slot,addr,BitVec.ofNat_toNat,BitVec.setWidth_eq] <;> rfl

  obtain ⟨s104,eq99⟩ : ∃ y, y = X86.step i99 s99 := ⟨_,rfl⟩
  have fact99 := leaQ s99 .rdx 80#64 live99
  try dsimp only at fact99
  have tmp99 := eq99.symm
  dsimp only [i99] at tmp99
  erw [tmp99] at fact99
  obtain ⟨live104,mem104,ip104,dir104,val104,reg104⟩ := fact99
  have df104 := dir104.trans df99
  have c99 := single (viewer:=viewer) (off:=99) (i:=i99) h v (cleanStack v out99) pc99 rfl
    (by change 99+5 ≤ 245;decide) live99 eq99 (depthLocal h sp99) [] [] [] rfl rfl rfl
  have pc104 : s104.rip = e.base + 104#64 := by rw [ip104,pc99,BitVec.add_assoc] <;> rfl
  have sp104 : s104.regs.get .rsp = frame e := by rw [reg104 _ (by decide),sp99]
  have save104 := keep (r:=.rdx) (by simp [sysvCalleeSaved]) save99 reg104
  have out104 : Outside e s104.mem := by rw [mem104];exact out99
  have set104 : s104.regs.get .rdx = addr (output e) := by rw [val104,sp99,cellEq e a 80 (by decide)];simp only [cell,query,output,slot,addr,BitVec.ofNat_toNat,BitVec.setWidth_eq] <;> rfl

  have ret : s104.rip + 5#64 = e.base + 109#64 := by rw [pc104,BitVec.add_assoc];rfl
  have target : s104.rip + 5#64 + disp e l = l.target := by rw [ret];exact targetEq e l
  have ad104 : s104.regs.get .rsp - 8#64 = callAddr e := by rw [sp104,fsub]
  obtain ⟨s109,eq104⟩ : ∃ y, y = X86.step (i104 (disp e l)) s104 := ⟨_,rfl⟩
  have fact104 := step_call_rel s104 (disp e l) live104 (by rw [target];exact h.canon)
  try dsimp only at fact104
  have tmp104 := eq104.symm
  dsimp only [i104] at tmp104
  erw [tmp104] at fact104
  obtain ⟨live109,mem109,ip109,dir109,val109,reg109⟩ := fact104
  have df109 := dir109.trans df104
  have c104 := single (viewer:=viewer) (off:=104) (i:=(i104 (disp e l))) h v (cleanStack v out104) pc104 rfl
    (by change 104+5 ≤ 245;decide) live104 eq104 (depthLocal h sp104) [] [] [firstName] rfl (by rw [visibleQ (b:=s104.regs.get .rsp - 8#64) (by rfl),ad104];exact masked h v incl 112 (by decide)) (by change [e.calleeName (s104.rip + 5#64 + disp e l)] = _;rw [target,h.name,firstName])
  have save109 := keep (r:=.rsp) (by simp [sysvCalleeSaved]) save104 reg109
  rw [ad104,ret,callAddr] at mem109
  have out109 : Outside e s109.mem := by rw [mem109];exact store h v out104 112 (by decide) _

  have packed : Packed e m a s109 := by
    constructor
    · unfold cell
      rw [mem109,
        other h v _ 112 104 (by decide) (by decide) (by decide),
        mem104,
        mem99,
        mem94,
        other h v _ 48 104 (by decide) (by decide) (by decide),
        mem89,
        mem85,
        other h v _ 56 104 (by decide) (by decide) (by decide),
        mem80,
        mem76,
        other h v _ 64 104 (by decide) (by decide) (by decide),
        mem71,
        mem67,
        other h v _ 72 104 (by decide) (by decide) (by decide),
        mem62,
        mem59,
        other h v _ 32 104 (by decide) (by decide) (by decide),
        mem50,
        other h v _ 40 104 (by decide) (by decide) (by decide),
        mem45,
        other h v _ 16 104 (by decide) (by decide) (by decide),
        mem40,
        mem37,
        mem33,
        mem29,
        other h v _ 80 104 (by decide) (by decide) (by decide),
        mem24,
        other h v _ 88 104 (by decide) (by decide) (by decide),
        mem19,
        other h v _ 96 104 (by decide) (by decide) (by decide),
        mem14,
        readSize_q_writeN_self _ _ _ (slotFits h v 104 (by decide))] <;> rfl
    · unfold cell
      rw [mem109,
        other h v _ 112 96 (by decide) (by decide) (by decide),
        mem104,
        mem99,
        mem94,
        other h v _ 48 96 (by decide) (by decide) (by decide),
        mem89,
        mem85,
        other h v _ 56 96 (by decide) (by decide) (by decide),
        mem80,
        mem76,
        other h v _ 64 96 (by decide) (by decide) (by decide),
        mem71,
        mem67,
        other h v _ 72 96 (by decide) (by decide) (by decide),
        mem62,
        mem59,
        other h v _ 32 96 (by decide) (by decide) (by decide),
        mem50,
        other h v _ 40 96 (by decide) (by decide) (by decide),
        mem45,
        other h v _ 16 96 (by decide) (by decide) (by decide),
        mem40,
        mem37,
        mem33,
        mem29,
        other h v _ 80 96 (by decide) (by decide) (by decide),
        mem24,
        other h v _ 88 96 (by decide) (by decide) (by decide),
        mem19,
        readSize_q_writeN_self _ _ _ (slotFits h v 96 (by decide))] <;> rfl
    · unfold cell
      rw [mem109,
        other h v _ 112 88 (by decide) (by decide) (by decide),
        mem104,
        mem99,
        mem94,
        other h v _ 48 88 (by decide) (by decide) (by decide),
        mem89,
        mem85,
        other h v _ 56 88 (by decide) (by decide) (by decide),
        mem80,
        mem76,
        other h v _ 64 88 (by decide) (by decide) (by decide),
        mem71,
        mem67,
        other h v _ 72 88 (by decide) (by decide) (by decide),
        mem62,
        mem59,
        other h v _ 32 88 (by decide) (by decide) (by decide),
        mem50,
        other h v _ 40 88 (by decide) (by decide) (by decide),
        mem45,
        other h v _ 16 88 (by decide) (by decide) (by decide),
        mem40,
        mem37,
        mem33,
        mem29,
        other h v _ 80 88 (by decide) (by decide) (by decide),
        mem24,
        readSize_q_writeN_self _ _ _ (slotFits h v 88 (by decide))] <;> rfl
    · unfold cell
      rw [mem109,
        other h v _ 112 80 (by decide) (by decide) (by decide),
        mem104,
        mem99,
        mem94,
        other h v _ 48 80 (by decide) (by decide) (by decide),
        mem89,
        mem85,
        other h v _ 56 80 (by decide) (by decide) (by decide),
        mem80,
        mem76,
        other h v _ 64 80 (by decide) (by decide) (by decide),
        mem71,
        mem67,
        other h v _ 72 80 (by decide) (by decide) (by decide),
        mem62,
        mem59,
        other h v _ 32 80 (by decide) (by decide) (by decide),
        mem50,
        other h v _ 40 80 (by decide) (by decide) (by decide),
        mem45,
        other h v _ 16 80 (by decide) (by decide) (by decide),
        mem40,
        mem37,
        mem33,
        mem29,
        readSize_q_writeN_self _ _ _ (slotFits h v 80 (by decide))] <;> rfl
    · unfold cell
      rw [mem109,
        other h v _ 112 72 (by decide) (by decide) (by decide),
        mem104,
        mem99,
        mem94,
        other h v _ 48 72 (by decide) (by decide) (by decide),
        mem89,
        mem85,
        other h v _ 56 72 (by decide) (by decide) (by decide),
        mem80,
        mem76,
        other h v _ 64 72 (by decide) (by decide) (by decide),
        mem71,
        mem67,
        readSize_q_writeN_self _ _ _ (slotFits h v 72 (by decide))] <;> rfl
    · unfold cell
      rw [mem109,
        other h v _ 112 64 (by decide) (by decide) (by decide),
        mem104,
        mem99,
        mem94,
        other h v _ 48 64 (by decide) (by decide) (by decide),
        mem89,
        mem85,
        other h v _ 56 64 (by decide) (by decide) (by decide),
        mem80,
        mem76,
        readSize_q_writeN_self _ _ _ (slotFits h v 64 (by decide))] <;> rfl
    · unfold cell
      rw [mem109,
        other h v _ 112 56 (by decide) (by decide) (by decide),
        mem104,
        mem99,
        mem94,
        other h v _ 48 56 (by decide) (by decide) (by decide),
        mem89,
        mem85,
        readSize_q_writeN_self _ _ _ (slotFits h v 56 (by decide))] <;> rfl
    · unfold cell
      rw [mem109,
        other h v _ 112 48 (by decide) (by decide) (by decide),
        mem104,
        mem99,
        mem94,
        readSize_q_writeN_self _ _ _ (slotFits h v 48 (by decide))] <;> rfl
    · unfold cell
      rw [mem109,
        other h v _ 112 40 (by decide) (by decide) (by decide),
        mem104,
        mem99,
        mem94,
        other h v _ 48 40 (by decide) (by decide) (by decide),
        mem89,
        mem85,
        other h v _ 56 40 (by decide) (by decide) (by decide),
        mem80,
        mem76,
        other h v _ 64 40 (by decide) (by decide) (by decide),
        mem71,
        mem67,
        other h v _ 72 40 (by decide) (by decide) (by decide),
        mem62,
        mem59,
        other h v _ 32 40 (by decide) (by decide) (by decide),
        mem50,
        readSize_q_writeN_self _ _ _ (slotFits h v 40 (by decide))] <;> rfl
    · unfold cell
      rw [mem109,
        other h v _ 112 32 (by decide) (by decide) (by decide),
        mem104,
        mem99,
        mem94,
        other h v _ 48 32 (by decide) (by decide) (by decide),
        mem89,
        mem85,
        other h v _ 56 32 (by decide) (by decide) (by decide),
        mem80,
        mem76,
        other h v _ 64 32 (by decide) (by decide) (by decide),
        mem71,
        mem67,
        other h v _ 72 32 (by decide) (by decide) (by decide),
        mem62,
        mem59,
        readSize_q_writeN_self _ _ _ (slotFits h v 32 (by decide))] <;> rfl
    · unfold cell
      rw [mem109,
        other h v _ 112 16 (by decide) (by decide) (by decide),
        mem104,
        mem99,
        mem94,
        other h v _ 48 16 (by decide) (by decide) (by decide),
        mem89,
        mem85,
        other h v _ 56 16 (by decide) (by decide) (by decide),
        mem80,
        mem76,
        other h v _ 64 16 (by decide) (by decide) (by decide),
        mem71,
        mem67,
        other h v _ 72 16 (by decide) (by decide) (by decide),
        mem62,
        mem59,
        other h v _ 32 16 (by decide) (by decide) (by decide),
        mem50,
        other h v _ 40 16 (by decide) (by decide) (by decide),
        mem45,
        readSize_q_writeN_self _ _ _ (slotFits h v 16 (by decide))] <;> rfl
  refine ⟨s109,⟨live109,ip109.trans target,df109,val109.trans ad104,?_,?_,?_,out109,?_,packed.prepare h v ent out109⟩,save109,packed,?_,?_⟩
  · rw [reg109 _ (by decide),reg104 _ (by decide),reg99 _ (by decide),reg94,reg89 _ (by decide),reg85,reg80 _ (by decide),reg76,reg71 _ (by decide),reg67,reg62 _ (by decide),reg59,reg50,reg45,set40]
  · rw [reg109 _ (by decide),reg104 _ (by decide),set99]
  · rw [reg109 _ (by decide),set104]
  · unfold callAddr;rw [mem109,readSize_q_writeN_self _ _ _ (slotFits h v 112 (by decide))]
  · rw [← BitVec.sub_zero (rsp e)]
    rw [mem109,
      other h v _ 112 0 (by decide) (by decide) (by decide),
      mem104,
      mem99,
      mem94,
      other h v _ 48 0 (by decide) (by decide) (by decide),
      mem89,
      mem85,
      other h v _ 56 0 (by decide) (by decide) (by decide),
      mem80,
      mem76,
      other h v _ 64 0 (by decide) (by decide) (by decide),
      mem71,
      mem67,
      other h v _ 72 0 (by decide) (by decide) (by decide),
      mem62,
      mem59,
      other h v _ 32 0 (by decide) (by decide) (by decide),
      mem50,
      other h v _ 40 0 (by decide) (by decide) (by decide),
      mem45,
      other h v _ 16 0 (by decide) (by decide) (by decide),
      mem40,
      mem37,
      mem33,
      mem29,
      other h v _ 80 0 (by decide) (by decide) (by decide),
      mem24,
      other h v _ 88 0 (by decide) (by decide) (by decide),
      mem19,
      other h v _ 96 0 (by decide) (by decide) (by decide),
      mem14,
      other h v _ 104 0 (by decide) (by decide) (by decide),
      mem10,
      mem7,
      mem4] <;> rfl
  · have all := c0.join (c4.join (c7.join (c10.join (c14.join (c19.join (c24.join (c29.join (c33.join (c37.join (c40.join (c45.join (c50.join (c59.join (c62.join (c67.join (c71.join (c76.join (c80.join (c85.join (c89.join (c94.join (c99.join (c104)))))))))))))))))))))))
    simp only [List.nil_append,List.append_nil] at all
    unfold initialReads; simp only [List.append_assoc]; exact all

end Lantern.Proofs.X86_64.SeenAddBlock
