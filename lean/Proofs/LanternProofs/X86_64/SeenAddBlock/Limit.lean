import LanternProofs.X86_64.SeenAddBlock.Dispatch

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
set_option maxHeartbeats 1300000

set_option linter.unusedSimpArgs false
open BaseReward (rsp slot bytesLoaded_of_agree val_sub_toNat_lt run_append run_mono
  readSize_eq_of_agree readSize_q_writeN_self writeN_q_unchanged Trace obs visible Outside Saved keep
  visibleOne step_mov_store_rsp_disp step_call_rel rootBytes images)
variable {e d viewer : Contract.Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : Cpu}


open Lantern.Reference (Memory)

theorem advance (h : Layout e a l) (v : Valid e m a) {i : Nat} (r : Cursor e l s i)
    {x : Instr} {d : GPR} {z : Val} {rd : List Val}
    (hd : instrAt (disp e l) i = some x)
    (fit : i+x.len ≤ 245) (dest : d ∉ sysvCalleeSaved) (sp : GPR.rsp ≠ d)
    (read : bytesOf viewer false [(s,x)] = rd)
    (write : bytesOf viewer true [(s,x)] = [])
    (noCall : calls e [(s,x)] = [])
    (step : let t := X86.step x s
            t.ms = none ∧ t.mem = s.mem ∧ t.rip = s.rip + addr x.len ∧ t.flags.df = s.flags.df ∧
            t.regs.get d = z ∧ (∀ g, g ≠ d → t.regs.get g = s.regs.get g)) :
    ∃ t, Cursor e l t (i+x.len) ∧ Chunk e viewer s t [word e i x] rd [] [] ∧
      t.mem = s.mem ∧ t.regs.get d = z ∧ ∀ g, g ≠ d → t.regs.get g = s.regs.get g := by
  obtain ⟨live,mem,pc,df,val,reg⟩ := step
  refine ⟨_,⟨live,?_,(reg _ sp).trans r.sp,df.trans r.df,keep dest r.saved reg,mem.symm ▸ r.clean⟩,
    single h v r.clean r.ip hd fit r.live rfl (depthLocal h r.sp) rd [] [] read write noCall,mem,val,reg⟩
  rw [pc,r.ip,BitVec.add_assoc,BitVec.ofNat_add]

theorem step_mov_reg_imm_d (s : Cpu) (dst : GPR) (v : Val) (len : Nat) (hlive : s.ms = none) :
    let s' := X86.step ⟨.mov .d (.reg dst) (.imm v), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get dst = Value.trunc .d v ∧
    (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have h := step_mov_reg_imm .d dst v (s := s) (len := len) (by simp [Live, hlive])
  dsimp only; rw [h]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Value.writeView, Regs.get_set_same]
  · intro g hg; simp [Regs.get_set_ne _ _ _ _ hg.symm]


theorem minus (s : Cpu) (hlive : s.ms = none) :
    let t := X86.step i151 s
    t.ms = none ∧ t.mem = s.mem ∧ t.rip = s.rip + 4#64 ∧ t.flags.df = s.flags.df ∧
    t.regs.get .rax = s.regs.get .rax - s.mem.readSize .q (s.regs.get .rdi + 40#64) ∧
    ∀ g, g ≠ .rax → t.regs.get g = s.regs.get g := by
  have hstop : s.stopped = false := by simp [Cpu.stopped,hlive]
  have he : X86.step i151 s =
      (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .rdi + 40#64)) s.flags)
        |>.setReg .q .rax (s.regs.get .rax - s.mem.readSize .q (s.regs.get .rdi + 40#64))
        |>.setRip (s.rip+4#64)) := by
    simp [i151,X86.step,hstop,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
      Cpu.writeOperand,Cpu.readMem,getReg_q,Ea.addr,Ea.offset,Flags.subResult,trunc_q]
    <;> rfl
  rw [he]
  refine ⟨hlive,rfl,rfl,rfl,?_,?_⟩
  · rw [Cpu.setRip_regs,setReg_q_same]
  · intro g hg;rw [Cpu.setRip_regs,setReg_q_ne _ _ _ _ hg];rfl

def limitTrace (e : Contract.Env) : Trace :=
  [word e 138 i138,word e 142 i142,word e 147 i147,word e 151 i151,word e 155 i155,word e 157 i157,word e 162 i162,word e 165 i165]

def limitReads (viewer : Contract.Env) (a : Args) :=
  visible viewer (addr (a.seen+96)) ++ (visible viewer (addr (a.seen+40)) ++ visible viewer (addr (a.seen+48)))

theorem limit (h : Layout e a l) (v : Valid e m a) (ent : Entry m a)
    (c138 : Cursor e l s 138) (out : Outside e s.mem)
    (seen : s.mem.readSize .q (cell e a 0) = addr a.seen)
    (root : s.mem.readSize .q (cell e a 8) = addr a.root)
    (incl : ∀ p, stack e p → stack viewer p) :
    ∃ t, Cursor e l t 169 ∧ Chunk e viewer s t (limitTrace e) (limitReads viewer a) [] [] ∧
      t.mem = s.mem ∧ t.regs.get .rax = addr (capacity a) ∧ t.regs.get .r8 = addr a.count ∧
      t.regs.get .rdi = addr a.seen ∧ t.regs.get .rsi = addr a.root := by
  let s138 := s
  have ad138 : s138.regs.get .rsp + 0#64 = cell e a 0 := by rw [c138.sp];exact cellEq e a 0 (by decide)
  obtain ⟨s142,c142,p138,m142,val142,reg142⟩ := advance (viewer:=viewer) (d:=.rdi) (rd:=[]) (x:=i138)
    h v c138 rfl (by decide) (by simp [sysvCalleeSaved]) (by decide)
    (by rw [visibleQ (b:=s138.regs.get .rsp + 0#64) (by simp [i138,opAccess,accessOf,dataAccesses,operandAccess,Ea.addr,Ea.offset,s138]),ad138];exact masked h v incl 104 (by decide)) rfl rfl (loadQ s138 .rsp 0#64 .rdi 4 c138.live)
  have set142 : s142.regs.get .rdi = addr a.seen := by
    rw [val142,ad138,seen]
  have ad142 : s142.regs.get .rsp + 8#64 = cell e a 8 := by rw [c142.sp];exact cellEq e a 8 (by decide)
  obtain ⟨s147,c147,p142,m147,val147,reg147⟩ := advance (viewer:=viewer) (d:=.rsi) (rd:=[]) (x:=i142)
    h v c142 rfl (by decide) (by simp [sysvCalleeSaved]) (by decide)
    (by rw [visibleQ (b:=s142.regs.get .rsp + 8#64) (by simp [i142,opAccess,accessOf,dataAccesses,operandAccess,Ea.addr,Ea.offset]),ad142];exact masked h v incl 96 (by decide)) rfl rfl (loadQ s142 .rsp 8#64 .rsi 5 c142.live)
  have set147 : s147.regs.get .rsi = addr a.root := by
    rw [val147,ad142,m142,root]
  have ad147 : s147.regs.get .rdi + 96#64 = addr (a.seen+96) := by rw [reg147 _ (by decide),set142];exact (BitVec.ofNat_add ..).symm
  obtain ⟨s151,c151,p147,m151,val151,reg151⟩ := advance (viewer:=viewer) (d:=.rax) (rd:=(visible viewer (addr (a.seen+96)))) (x:=i147)
    h v c147 rfl (by decide) (by simp [sysvCalleeSaved]) (by decide)
    (by rw [visibleQ (b:=s147.regs.get .rdi + 96#64) (by simp [i147,opAccess,accessOf,dataAccesses,operandAccess,Ea.addr,Ea.offset]),ad147]) rfl rfl (loadQ s147 .rdi 96#64 .rax 4 c147.live)
  have w147 := ent.header 96 (by decide) (by decide)
  have set151 : s151.regs.get .rax = addr a.roots := by
    rw [val151,ad147,m147,m142,readOriginal (s:=s) v out _ w147.fit w147.rd,ent.rootsEq]
  have ad151 : s151.regs.get .rdi + 40#64 = addr (a.seen+40) := by rw [reg151 _ (by decide),reg147 _ (by decide),set142];exact (BitVec.ofNat_add ..).symm
  obtain ⟨s155,c155,p151,m155,val155,reg155⟩ := advance (viewer:=viewer) (d:=.rax) (rd:=(visible viewer (addr (a.seen+40)))) (x:=i151)
    h v c151 rfl (by decide) (by simp [sysvCalleeSaved]) (by decide)
    (by rw [visibleQ (b:=s151.regs.get .rdi + 40#64) (by simp [i151,opAccess,accessOf,dataAccesses,operandAccess,Ea.addr,Ea.offset]),ad151]) rfl rfl (minus s151 c151.live)
  have w151 := ent.header 40 (by decide) (by decide)
  have set155 : s155.regs.get .rax = addr a.roots - addr a.blocks := by
    rw [val155,ad151,m151,m147,m142,readOriginal (s:=s) v out _ w151.fit w151.rd,ent.blocksEq,set151]
  obtain ⟨s157,c157,p155,m157,val157,reg157⟩ := advance (viewer:=viewer) (d:=.rdx) (rd:=[]) (x:=i155)
    h v c155 rfl (by decide) (by simp [sysvCalleeSaved]) (by decide)
    rfl rfl rfl (BaseReward.c_step_xor_d_self s155 .rdx 2 c155.live)
  obtain ⟨s162,c162,p157,m162,val162,reg162⟩ := advance (viewer:=viewer) (d:=.rcx) (rd:=[]) (x:=i157)
    h v c157 rfl (by decide) (by simp [sysvCalleeSaved]) (by decide)
    rfl rfl rfl (step_mov_reg_imm_d s157 .rcx 48#64 5 c157.live)
  obtain ⟨s165,eq⟩ : ∃ y, y = X86.step i162 s162 := ⟨_,rfl⟩
  have facts := ValidatorReward.step_div_rcx s162 c162.live (by rw [reg162 _ (by decide),val157]) (by rw [val162];decide)
  erw [← eq] at facts
  obtain ⟨live,m165,ip,df,val165,reg165⟩ := facts
  have p162 := single (viewer:=viewer) (i:=i162) h v c162.clean c162.ip rfl (by decide)
    c162.live eq (depthLocal h c162.sp) [] [] [] rfl rfl rfl
  have c165 : Cursor e l s165 165 := ⟨live,by rw [ip,c162.ip,BitVec.add_assoc];rfl,
    (reg165 _ (by decide) (by decide)).trans c162.sp,df.trans c162.df,
    BaseReward.keepPair c162.saved reg165,m165.symm ▸ c162.clean⟩
  have set165 : s165.regs.get .rax = addr (capacity a) := by
    rw [val165,reg162 _ (by decide),reg157 _ (by decide),set155,val162,← ent.space]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat,BitVec.toNat_udiv,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self ..) (BitVec.isLt _))]
    rfl
  have ad165 : s165.regs.get .rdi + 48#64 = addr (a.seen+48) := by rw [reg165 _ (by decide) (by decide),reg162 _ (by decide),reg157 _ (by decide),reg155 _ (by decide),reg151 _ (by decide),reg147 _ (by decide),set142];exact (BitVec.ofNat_add ..).symm
  obtain ⟨s169,c169,p165,m169,val169,reg169⟩ := advance (viewer:=viewer) (d:=.r8) (rd:=(visible viewer (addr (a.seen+48)))) (x:=i165)
    h v c165 rfl (by decide) (by simp [sysvCalleeSaved]) (by decide)
    (by rw [visibleQ (b:=s165.regs.get .rdi + 48#64) (by simp [i165,opAccess,accessOf,dataAccesses,operandAccess,Ea.addr,Ea.offset]),ad165]) rfl rfl (loadQ s165 .rdi 48#64 .r8 4 c165.live)
  have w165 := ent.header 48 (by decide) (by decide)
  have set169 : s169.regs.get .r8 = addr a.count := by
    rw [val169,ad165,m165,m162,m157,m155,m151,m147,m142,readOriginal (s:=s) v out _ w165.fit w165.rd,show u64At m (a.seen+48) = a.count from ent.countEq]
  exact ⟨s169,c169,p138.join (p142.join (p147.join (p151.join (p155.join (p157.join (p162.join (p165))))))),by rw [m169,m165,m162,m157,m155,m151,m147,m142],
    by rw [reg169 _ (by decide),set165],
    by rw [set169],
    by rw [reg169 _ (by decide),reg165 _ (by decide) (by decide),reg162 _ (by decide),reg157 _ (by decide),reg155 _ (by decide),reg151 _ (by decide),reg147 _ (by decide),set142],
    by rw [reg169 _ (by decide),reg165 _ (by decide) (by decide),reg162 _ (by decide),reg157 _ (by decide),reg155 _ (by decide),reg151 _ (by decide),set147]⟩

def capPC (a : Args) := if a.count < capacity a then 174 else 235

theorem checkSpace (h : Layout e a l) (v : Valid e m a) (ent : Entry m a)
    (p : Cursor e l s 169) (cnt : s.regs.get .r8 = addr a.count) (cap : s.regs.get .rax = addr (capacity a)) :
    ∃ t, Chunk e viewer s t [word e 169 i169,word e 172 i172] [] [] [] ∧
      Cursor e l t (capPC a) ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  obtain ⟨u,eq⟩ : ∃ u, u = X86.step i169 s := ⟨_,rfl⟩
  have cm : u = (s.setFlags (Flags.sub .q (s.regs.get .r8) (s.regs.get .rax) s.flags)).setRip (s.rip+3#64) := by
    have hl : s.stopped = false := by simp [Cpu.stopped,p.live]
    rw [eq];simp [i169,X86.step,hl,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,getReg_q]
  have live : u.ms = none := by rw [cm];exact p.live
  have mem : u.mem = s.mem := by rw [cm];rfl
  have reg : u.regs = s.regs := by rw [cm];rfl
  have df : u.flags.df = s.flags.df := by rw [cm];rfl
  have flag : Cc.eval .ae u.flags = !decide (a.count < capacity a) := by
    rw [cm]
    simp only [Cpu.setRip_flags,Cpu.setFlags_flags,Cc.eval,Flags.sub,Flags.fromResult,Flags.subCF,uval_q,
      cnt,cap,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ent.countLt,Nat.mod_eq_of_lt ent.capLt]
  have pc : u.rip = e.base + 172#64 := by rw [cm];change s.rip + 3#64 = _;rw [p.ip,BitVec.add_assoc];rfl
  have cl : Clean e u.mem := by rw [mem];exact p.clean
  have sp : u.regs.get .rsp = frame e := by rw [reg,p.sp]
  have c := single (viewer:=viewer) (off:=169) (i:=i169) h v p.clean p.ip rfl (by decide)
    p.live eq (depthLocal h p.sp) [] [] [] rfl rfl rfl
  have sel : (if Cc.eval .ae u.flags then u.rip + 2#64 + 61#64 else u.rip + 2#64) =
      e.base + addr (capPC a) := by
    by_cases lt : a.count < capacity a <;> simp [flag,lt,pc,capPC,BitVec.add_assoc] <;> rfl
  have can : canonical (if Cc.eval .ae u.flags then u.rip + 2#64 + 61#64 else u.rip + 2#64) = true := by
    rw [sel]
    apply bytesLoaded_canonical_at (loadParent h v cl)
    rw [linkedBytes_size]
    unfold capPC;split <;> decide
  obtain ⟨t,eq'⟩ : ∃ t, t = X86.step i172 u := ⟨_,rfl⟩
  have facts := BaseReward.c_step_jcc u .ae 61#64 2 live can
  erw [← eq'] at facts
  obtain ⟨live',mem',ip',df',reg'⟩ := facts
  have d := single (viewer:=viewer) (off:=172) (i:=i172) h v cl pc rfl (by decide)
    live eq' (depthLocal h sp) [] [] [] rfl rfl rfl
  refine ⟨t,c.join d,⟨live',ip'.trans sel,by rw [reg',sp],by rw [df',df,p.df],?_,
    by rw [mem'];exact cl⟩,mem'.trans mem,reg'.trans reg⟩
  intro g hg
  rw [reg',reg];exact p.saved g hg

end Lantern.Proofs.X86_64.SeenAddBlock
