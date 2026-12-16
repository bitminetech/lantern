import LanternProofs.X86_64.NodeEntryServing.Leave

namespace Lantern.Proofs.X86_64.NodeEntryServing

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.NodeEntryServing
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 2200000

set_option linter.unusedSimpArgs false
open BaseReward (rsp slot bytesLoaded_of_agree val_sub_toNat_lt run_append run_mono
  readSize_eq_of_agree readSize_q_writeN_self writeN_q_unchanged Trace obs visible Outside Saved keep
  visibleOne step_mov_store_rsp_disp step_call_rel rootBytes images)
variable {e d viewer : Contract.Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : Cpu}


theorem advance {i n j : Nat} {r : GPR} (p : Cursor e a s i)
    (free : r ∉ sysvCalleeSaved) (ns : r ≠ .rsp)
    (live : t.ms = none) (mem : t.mem = s.mem) (ip : t.rip = s.rip + addr n)
    (df : t.flags.df = s.flags.df) (reg : ∀ g, g ≠ r → t.regs.get g = s.regs.get g)
    (next : i+n=j) : Cursor e a t j := by
  refine ⟨live,by rw [ip,p.ip,BitVec.add_assoc,← BitVec.ofNat_add,next],(reg _ ns.symm).trans p.sp,
    df.trans p.df,keep free p.saved reg,?_,by rw [mem];exact p.outside⟩
  exact ⟨by rw [mem,p.slots.table],by rw [mem,p.slots.layout],by rw [mem,p.slots.entry],
    by rw [mem,p.slots.out],by rw [mem,p.slots.caller]⟩

def testTrace (e : Contract.Env) : Trace :=
  [word e 32 i32,word e 37 i37,word e 40 i40,word e 43 i43]

theorem test (h : Layout e a l) (v : Valid e m a) (p : Cursor e a s 32)
    {b : Nat} (small : b < 2^64) (out : s.mem.readSize .q (addr a.out) = addr b) :
    ∃ t, Cursor e a t (if b = 0 then 45 else 71) ∧ Chunk e e s t (testTrace e) (visible e (addr a.out)) [] [] ∧
      t.mem = s.mem ∧ t.regs.get .rax = s.regs.get .rax ∧ t.regs.get .rcx = addr a.out := by
  obtain ⟨s37,eq32⟩ : ∃ t, t = X86.step i32 s := ⟨_,rfl⟩
  have f32 := loadQ s .rsp 24#64 .rcx 5 p.live
  erw [← eq32] at f32
  obtain ⟨li32,me32,ip32,df32,va32,rg32⟩ := f32
  have p37 := advance (j:=37) (n:=5) (r:=.rcx) p (by simp [sysvCalleeSaved]) (by decide)
    li32 me32 ip32 df32 rg32 rfl
  have ad32 : s.regs.get .rsp + 24#64 = rsp e - addr 16 := by rw [p.sp];unfold frame addr;bv_omega
  rw [ad32] at va32
  have c32 := single (viewer:=e) (off:=32) (i:=i32) h v (p.clean v) p.ip rfl (by decide)
    p.live eq32 (depthLocal h p.sp) [] [] [] (by
      rw [visibleOne (b:=s.regs.get .rsp + 24#64) (by simp [i32,accessOf,dataAccesses,operandAccess,Ea.addr,Ea.offset]),ad32];exact masked h v (fun _ x => x) 16 (by decide)) rfl rfl
  obtain ⟨s40,eq37⟩ : ∃ t, t = X86.step i37 s37 := ⟨_,rfl⟩
  have f37 := loadQ s37 .rcx 0#64 .r8 3 p37.live
  erw [← eq37] at f37
  obtain ⟨li37,me37,ip37,df37,va37,rg37⟩ := f37
  have p40 := advance (j:=40) (n:=3) (r:=.r8) p37 (by simp [sysvCalleeSaved]) (by decide)
    li37 me37 ip37 df37 rg37 rfl
  have ad37 : s37.regs.get .rcx + 0#64 = addr a.out := by rw [va32,p.slots.out,BitVec.add_zero]
  rw [ad37] at va37
  have c37 := single (viewer:=e) (off:=37) (i:=i37) h v (p37.clean v) p37.ip rfl (by decide)
    p37.live eq37 (depthLocal h p37.sp) (visible e (addr a.out)) [] [] (by
      rw [visibleOne (b:=s37.regs.get .rcx + 0#64) (by simp [i37,accessOf,dataAccesses,operandAccess,Ea.addr,Ea.offset]),ad37]) rfl rfl

  have z : (s40.regs.get .r8).toNat = b := by rw [va37,me32,out,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
  obtain ⟨u,eq⟩ : ∃ u, u = X86.step i40 s40 := ⟨_,rfl⟩
  have facts := BaseReward.c_step_test_self s40 .r8 3 p40.live
  erw [← eq] at facts
  obtain ⟨live,mem,ip,df,zf,reg⟩ := facts
  have pc : u.rip = e.base + 43#64 := by rw [ip,p40.ip,BitVec.add_assoc];rfl
  have cl : Clean e u.mem := by rw [mem];exact p40.clean v
  have sp : u.regs.get .rsp = frame e := by rw [reg,p40.sp]
  have c := single (viewer:=e) (off:=40) (i:=i40) h v (p40.clean v) p40.ip rfl (by decide)
    p40.live eq (depthLocal h p40.sp) [] [] [] rfl rfl rfl
  have sel : (if Cc.eval .ne u.flags then u.rip + 2#64 + 26#64 else u.rip + 2#64) =
      e.base + addr (if b = 0 then 45 else 71) := by
    rw [show Cc.eval .ne u.flags = !(Cc.eval .e u.flags) from rfl,zf,z,pc]
    by_cases hb : b = 0 <;> simp [hb,BitVec.add_assoc] <;> rfl
  have can : canonical (if Cc.eval .ne u.flags then u.rip + 2#64 + 26#64 else u.rip + 2#64) = true := by
    rw [sel]
    apply bytesLoaded_canonical_at (loadParent h v cl)
    rw [linkedBytes_size]
    split <;> decide
  obtain ⟨t,eq'⟩ : ∃ t, t = X86.step i43 u := ⟨_,rfl⟩
  have facts := BaseReward.c_step_jcc u .ne 26#64 2 live can
  erw [← eq'] at facts
  obtain ⟨live',mem',ip',df',reg'⟩ := facts
  have d := single (viewer:=e) (off:=43) (i:=i43) h v cl pc rfl (by decide)
    live eq' (depthLocal h sp) [] [] [] rfl rfl rfl

  have mt : t.mem = s.mem := mem'.trans (mem.trans (me37.trans me32))
  have all := c32.join (c37.join (c.join d))
  simp only [List.append_nil,List.nil_append] at all
  refine ⟨t,⟨live',ip'.trans sel,by rw [reg',sp],by rw [df',df,p40.df],?_,?_,by rw [mt];exact p.outside⟩,
    all,mt,?_,?_⟩
  · intro g hg;rw [reg',reg];exact p40.saved g hg
  · exact ⟨by rw [mt,p.slots.table],by rw [mt,p.slots.layout],by rw [mt,p.slots.entry],
      by rw [mt,p.slots.out],by rw [mt,p.slots.caller]⟩
  · rw [reg',reg,rg37 _ (by decide),rg32 _ (by decide)]
  · rw [reg',reg,rg37 _ (by decide),va32,p.slots.out]

end Lantern.Proofs.X86_64.NodeEntryServing
