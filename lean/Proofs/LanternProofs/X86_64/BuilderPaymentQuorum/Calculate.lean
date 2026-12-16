import LanternProofs.X86_64.BuilderPaymentQuorum.Arithmetic

namespace Lantern.Proofs.X86_64.BuilderPaymentQuorum

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.BuilderPaymentQuorum
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem


variable {k : Preset} {e d viewer : Contract.Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : Cpu}



def calcTrace (k : Preset) (e : Contract.Env) : Trace :=
  [(e.base + 32#64,i32),
   (e.base + 37#64,(i37 k)),
   (e.base + 41#64,i41),
   (e.base + 46#64,i46),
   (e.base + 49#64,i49),
   (e.base + 52#64,i52),
   (e.base + 54#64,i54),
   (e.base + 59#64,i59)]

theorem compute (h : Layout k e a l) (v : Valid k e m a)
    (incl : ∀ p, stack e p → stack viewer p) (r : Resume e m a t)
    (ok : good m a) (s32 : Cpu) (start : Ready e s32 32) (mem : s32.mem = t.mem)
    (dest : s32.regs.get .rbx = addr a.out) :
    ∃ u, Chunk e viewer s32 u (calcTrace k e) [] [] [] ∧ Ready e u 62 ∧ u.mem = t.mem ∧
      u.regs.get .rbx = addr a.out ∧
      (u.regs.get .rax).toNat = quorum a.preset (GetTotalActiveBalance.expectedTotalActiveBalance m a) := by
  let z := GetTotalActiveBalance.expectedTotalActiveBalance m a
  have lim : z < 2^64 := (r.result (r.status.trans ok)).1
  have live32 := start.live
  have pc32 := start.ip
  have sp32 := start.sp
  have cl32 := start.clean
  obtain ⟨s37,eq32⟩ : ∃ t, t = X86.step i32 s32 := ⟨_,rfl⟩
  have facts32 := step_mov_load_rsp s32 .rax 32#64 5 live32
  try dsimp only at facts32
  have st32 := eq32.symm
  dsimp only [i32] at st32
  erw [st32] at facts32
  obtain ⟨live37,mem37,ip37,df37,val37,reg37⟩ := facts32
  have pc37 : s37.rip = e.base + 37#64 := by rw [ip37,pc32,BitVec.add_assoc] <;> rfl
  have sp37 : s37.regs.get .rsp = rsp e - 104#64 := by rw [reg37 _ (by decide),sp32]
  have cl37 : Clean e s37.mem := mem37.symm ▸ cl32
  have addr32 : s32.regs.get .rsp + 32#64 = rsp e - 72#64 := by rw [sp32]; exact tmpAdd _
  rw [addr32] at val37
  have c32 := single (viewer := viewer) (off := 32) (i := i32) h v cl32 pc32 rfl (by change 32 + 5 ≤ 102; decide)
    live32 eq32 (depth104 sp32) [] [] [] (by
      rw [visibleOne (b := s32.regs.get .rsp + 32#64)
        (by simp [accessOf,dataAccesses,operandAccess,Ea.addr,Ea.offset])]
      rw [addr32]; exact masked h v incl 72 (by decide)) rfl rfl

  have total : (s37.regs.get .rax).toNat = z := by
    rw [val37,mem]
    have addrTmp : addr (tmp e) = rsp e - 72#64 := by
      simp only [addr,tmp,slot,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    rw [← addrTmp,u64At_eq_readSize_q_toNat _ _ (slotFits h v 72 (by decide))]
    exact (r.result (r.status.trans ok)).2

  have dst37 : s37.regs.get .rbx = addr a.out := (reg37 _ (by decide)).trans dest
  have dir37 : s37.flags.df = false := df37.trans start.df
  have same37 := mem37.trans mem

  obtain ⟨s41,eq37⟩ : ∃ t, t = X86.step (i37 k) s37 := ⟨_,rfl⟩
  have facts37 := step_shift_shr .rax (if k = .mainnet then 5 else 3) (by cases k <;> decide) s37 live37
  try dsimp only at facts37
  have st37 := eq37.symm
  dsimp only [i37] at st37
  erw [st37] at facts37
  obtain ⟨live41,mem41,ip41,df41,_,val41,reg41⟩ := facts37
  have pc41 : s41.rip = e.base + 41#64 := by rw [ip41,pc37,BitVec.add_assoc] <;> rfl
  have c37 := single (viewer := viewer) (off := 37) (i := (i37 k)) h v cl37 pc37 rfl (by change 37 + 4 ≤ 102; decide)
    live37 eq37 (depth104 sp37) [] [] [] rfl rfl rfl
  have sp41 : s41.regs.get .rsp = rsp e - 104#64 := by rw [reg41 _ (by decide),sp37]
  have cl41 : Clean e s41.mem := mem41.symm ▸ cl37
  have dst41 : s41.regs.get .rbx = addr a.out := by rw [reg41 _ (by decide),dst37]
  have dir41 : s41.flags.df = false := by rw [df41,dir37]
  have same41 := mem41.trans same37

  have per : (s41.regs.get .rax).toNat = z / slots a.preset := by
    rw [val41,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,total,← h.chosen]
    cases k <;> rfl

  obtain ⟨s46,eq41⟩ : ∃ t, t = X86.step i41 s41 := ⟨_,rfl⟩
  have facts41 := step_mov_d_imm .rcx 6#64 5 s41 live41
  try dsimp only at facts41
  have st41 := eq41.symm
  dsimp only [i41] at st41
  erw [st41] at facts41
  obtain ⟨live46,mem46,ip46,df46,val46,reg46⟩ := facts41
  have pc46 : s46.rip = e.base + 46#64 := by rw [ip46,pc41,BitVec.add_assoc] <;> rfl
  have c41 := single (viewer := viewer) (off := 41) (i := i41) h v cl41 pc41 rfl (by change 41 + 5 ≤ 102; decide)
    live41 eq41 (depth104 sp41) [] [] [] rfl rfl rfl
  have sp46 : s46.regs.get .rsp = rsp e - 104#64 := by rw [reg46 _ (by decide),sp41]
  have cl46 : Clean e s46.mem := mem46.symm ▸ cl41
  have dst46 : s46.regs.get .rbx = addr a.out := by rw [reg46 _ (by decide),dst41]
  have dir46 : s46.flags.df = false := by rw [df46,dir41]
  have same46 := mem46.trans same41

  obtain ⟨s49,eq46⟩ : ∃ t, t = X86.step i46 s46 := ⟨_,rfl⟩
  have facts46 := step_mul_reg .rcx 3 s46 live46
  try dsimp only at facts46
  have st46 := eq46.symm
  dsimp only [i46] at st46
  erw [st46] at facts46
  obtain ⟨live49,mem49,ip49,df49,val49,high49,reg49⟩ := facts46
  have pc49 : s49.rip = e.base + 49#64 := by rw [ip49,pc46,BitVec.add_assoc] <;> rfl
  have c46 := single (viewer := viewer) (off := 46) (i := i46) h v cl46 pc46 rfl (by change 46 + 3 ≤ 102; decide)
    live46 eq46 (depth104 sp46) [] [] [] rfl rfl rfl
  have sp49 : s49.regs.get .rsp = rsp e - 104#64 := by rw [reg49 _ (by decide) (by decide),sp46]
  have cl49 : Clean e s49.mem := mem49.symm ▸ cl46
  have dst49 : s49.regs.get .rbx = addr a.out := by rw [reg49 _ (by decide) (by decide),dst46]
  have dir49 : s49.flags.df = false := by rw [df49,dir46]
  have same49 := mem49.trans same46

  have prod : (s46.regs.get .rax).toNat * (s46.regs.get .rcx).toNat = z / slots a.preset * 6 := by
    rw [reg46 _ (by decide),per,val46];rfl
  have fits : (s46.regs.get .rax).toNat * (s46.regs.get .rcx).toNat < 2^64 := prod.symm ▸ fitsProduct _ lim
  have hi : s49.regs.get .rdx = 0#64 := by
    rw [high49,← beq_iff_eq,mulPair_hi_zero_iff,decide_eq_true_eq]
    exact fits
  have lo : (s49.regs.get .rax).toNat = z / slots a.preset * 6 := by
    rw [val49,mulPair_fst_toNat _ _ fits,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fits,prod]

  obtain ⟨s52,eq49⟩ : ∃ t, t = X86.step i49 s49 := ⟨_,rfl⟩
  have facts49 := c_step_test_self s49 .rdx 3 live49
  try dsimp only at facts49
  have st49 := eq49.symm
  dsimp only [i49] at st49
  erw [st49] at facts49
  obtain ⟨live52,mem52,ip52,df52,zf52,regs52⟩ := facts49
  have pc52 : s52.rip = e.base + 52#64 := by rw [ip52,pc49,BitVec.add_assoc] <;> rfl
  have c49 := single (viewer := viewer) (off := 49) (i := i49) h v cl49 pc49 rfl (by change 49 + 3 ≤ 102; decide)
    live49 eq49 (depth104 sp49) [] [] [] rfl rfl rfl
  have sp52 : s52.regs.get .rsp = rsp e - 104#64 := by rw [regs52,sp49]
  have cl52 : Clean e s52.mem := mem52.symm ▸ cl49
  have dst52 : s52.regs.get .rbx = addr a.out := by rw [regs52,dst49]
  have dir52 : s52.flags.df = false := by rw [df52,dir49]
  have same52 := mem52.trans same49

  have sel : (if Cc.eval .ne s52.flags then s52.rip + 2#64 + 28#64 else s52.rip + 2#64) =
      s52.rip + 2#64 := by
    have cc : Cc.eval .ne s52.flags = false := by
      change (!Cc.eval .e s52.flags) = _
      rw [zf52,hi];rfl
    rw [cc,ite_eq_right (by decide)]
  have can : canonical (if Cc.eval .ne s52.flags then s52.rip + 2#64 + 28#64 else s52.rip + 2#64) = true := by
    rw [sel,pc52,BitVec.add_assoc]
    exact bytesLoaded_canonical_at (loadParent h v cl52) 54 (by rw [linkedBytes_size];decide)

  obtain ⟨s54,eq52⟩ : ∃ t, t = X86.step i52 s52 := ⟨_,rfl⟩
  have facts52 := c_step_jcc s52 .ne 28#64 2 live52 can
  try dsimp only at facts52
  have st52 := eq52.symm
  dsimp only [i52] at st52
  erw [st52] at facts52
  obtain ⟨live54,mem54,ip54,df54,regs54⟩ := facts52
  have pc54 : s54.rip = e.base + 54#64 := by rw [ip54,sel,pc52,BitVec.add_assoc] <;> rfl
  have c52 := single (viewer := viewer) (off := 52) (i := i52) h v cl52 pc52 rfl (by change 52 + 2 ≤ 102; decide)
    live52 eq52 (depth104 sp52) [] [] [] rfl rfl rfl
  have sp54 : s54.regs.get .rsp = rsp e - 104#64 := by rw [regs54,sp52]
  have cl54 : Clean e s54.mem := mem54.symm ▸ cl52
  have dst54 : s54.regs.get .rbx = addr a.out := by rw [regs54,dst52]
  have dir54 : s54.flags.df = false := by rw [df54,dir52]
  have same54 := mem54.trans same52

  obtain ⟨s59,eq54⟩ : ∃ t, t = X86.step i54 s54 := ⟨_,rfl⟩
  have facts54 := step_mov_d_imm .rcx 10#64 5 s54 live54
  try dsimp only at facts54
  have st54 := eq54.symm
  dsimp only [i54] at st54
  erw [st54] at facts54
  obtain ⟨live59,mem59,ip59,df59,val59,reg59⟩ := facts54
  have pc59 : s59.rip = e.base + 59#64 := by rw [ip59,pc54,BitVec.add_assoc] <;> rfl
  have c54 := single (viewer := viewer) (off := 54) (i := i54) h v cl54 pc54 rfl (by change 54 + 5 ≤ 102; decide)
    live54 eq54 (depth104 sp54) [] [] [] rfl rfl rfl
  have sp59 : s59.regs.get .rsp = rsp e - 104#64 := by rw [reg59 _ (by decide),sp54]
  have cl59 : Clean e s59.mem := mem59.symm ▸ cl54
  have dst59 : s59.regs.get .rbx = addr a.out := by rw [reg59 _ (by decide),dst54]
  have dir59 : s59.flags.df = false := by rw [df59,dir54]
  have same59 := mem59.trans same54

  obtain ⟨s62,eq59⟩ : ∃ t, t = X86.step i59 s59 := ⟨_,rfl⟩
  have facts59 := step_div_rcx s59 live59 (by rw [reg59 _ (by decide),regs54,regs52,hi]) (by rw [val59];decide)
  try dsimp only at facts59
  have st59 := eq59.symm
  dsimp only [i59] at st59
  erw [st59] at facts59
  obtain ⟨live62,mem62,ip62,df62,val62,reg62⟩ := facts59
  have pc62 : s62.rip = e.base + 62#64 := by rw [ip62,pc59,BitVec.add_assoc] <;> rfl
  have c59 := single (viewer := viewer) (off := 59) (i := i59) h v cl59 pc59 rfl (by change 59 + 3 ≤ 102; decide)
    live59 eq59 (depth104 sp59) [] [] [] rfl rfl rfl
  have sp62 : s62.regs.get .rsp = rsp e - 104#64 := by rw [reg62 _ (by decide) (by decide),sp59]
  have cl62 : Clean e s62.mem := mem62.symm ▸ cl59
  have dst62 : s62.regs.get .rbx = addr a.out := by rw [reg62 _ (by decide) (by decide),dst59]
  have dir62 : s62.flags.df = false := by rw [df62,dir59]
  have same62 := mem62.trans same59
  refine ⟨s62,(((((((c32.join c37).join c41).join c46).join c49).join c52).join c54).join c59),⟨live62,pc62,sp62,dir62,cl62⟩,same62,dst62,?_⟩
  rw [val62,reg59 _ (by decide),regs54,regs52,lo,val59,BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (fitsQuorum _ lim)

end Lantern.Proofs.X86_64.BuilderPaymentQuorum
