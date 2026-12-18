import LanternProofs.X86_64.GetDomain.Steps

namespace Lantern.X86_64.GetDomain

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.GetDomain
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.X86_64.lantern_sha256_at (shaOffset shaAddress callDisp linkedBytes)
open Lantern.Proofs.X86_64.CryptoCall (fetchWithSha)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}

theorem Ready.move (h : Ready e a s i) (pc : t.rip = s.rip + addr n) (live : t.ms = none)
    (fp : platform t = platform s) (df : t.flags.df = s.flags.df)
    (mem : t.mem = s.mem) (r : GPR) (chg : r = .rax ∨ r = .rdi ∨ r = .rsi ∨ r = .rdx ∨ r = .r9 ∨ r = .r10 ∨ r = .r11)
    (regs : ∀ g, g ≠ r → t.regs.get g = s.regs.get g) : Ready e a t (i+n) := by
  refine ⟨?_,live,?_,fp.trans h.fp,df.trans h.df,?_,?_⟩
  · rw [pc,h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  · exact (regs _ (by rcases chg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans h.sp
  · intro g h0 h1 h2 h3 h4 h5 h6
    exact (regs _ (by rcases chg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)).trans (h.regs _ h0 h1 h2 h3 h4 h5 h6)
  · rw [mem];exact h.mem

def prepLog (e : Env) : Log := [entry e 0 i0, entry e 3 i3, entry e 7 i7, entry e 11 i11, entry e 15 i15, entry e 18 i18, entry e 22 i22, entry e 26 i26, entry e 29 i29]

def fullAcc (a : Args) := [rd a.epoch 8,rd (a.state+64) 8]

structure Transfer (e : Env) (m : Memory) (a : Args) (s : Cpu) : Prop where
  ready : Ready e a s 32
  kind : s.regs.get .rdi = addr a.kind
  version : s.regs.get .rsi = addr (selected m a)
  genesis : s.regs.get .rdx = addr (a.state+16)
  sixth : s.regs.get .r9 = s.regs.get .rsi

theorem prepare (he : Entry m a) (ha : admitted e m a) :
    ∃ t, Transfer e m a t ∧ Segment e e.cpu t (prepLog e) (fullAcc a) := by
  have h0 := Ready.init ha
  have x : e.cpu.regs.get .rdi = addr a.state := ha.2.1.argValues 0 (by simp [argsList])
  have y : e.cpu.regs.get .rsi = addr a.kind := ha.2.1.argValues 1 (by simp [argsList])
  have z : e.cpu.regs.get .rdx = addr a.epoch := ha.2.1.argValues 2 (by simp [argsList])
  generalize st0 : step i0 e.cpu = s3
  obtain ⟨pc0,live0,fp0,df0,mem0,v0,k0⟩ := exec0 h0.live st0.symm
  have h3 := h0.move pc0 live0 fp0 df0 mem0 .rax (by decide) k0
  have w0 := single ha h0 i0 rfl (by decide) ⟨rfl,rfl⟩ st0.symm (xs := [rd a.epoch 8])
    (by simp [accessOf,dataAccesses,operandAccess,i0,Ea.addr,Ea.offset,z,rd,Size.bytes])
  generalize st3 : step i3 s3 = s7
  obtain ⟨pc3,live3,fp3,df3,mem3,v3,k3⟩ := exec3 h3.live st3.symm
  have h7 := h3.move pc3 live3 fp3 df3 mem3 .r9 (by decide) k3
  have w3 := single ha h3 i3 rfl (by decide) ⟨rfl,rfl⟩ st3.symm (xs := []) rfl
  generalize st7 : step i7 s7 = s11
  obtain ⟨pc7,live7,fp7,df7,mem7,v7,k7⟩ := exec7 h7.live st7.symm
  have h11 := h7.move pc7 live7 fp7 df7 mem7 .r10 (by decide) k7
  have w7 := single ha h7 i7 rfl (by decide) ⟨rfl,rfl⟩ st7.symm (xs := []) rfl
  generalize st11 : step i11 s11 = s15
  obtain ⟨pc11,live11,fp11,df11,mem11,v11,k11⟩ := exec11 h11.live st11.symm
  have loc : s11.regs.get .rdi + 64 = addr (a.state+64) := by
    rw [k7 _ (by decide),k3 _ (by decide),k0 _ (by decide),x]
    exact (BitVec.ofNat_add a.state 64).symm
  have h15 := h11.move pc11 live11 fp11 df11 mem11 .r11 (by decide) k11
  have w11 := single ha h11 i11 rfl (by decide) ⟨rfl,rfl⟩ st11.symm (xs := [rd (a.state+64) 8])
    (by simp [accessOf,dataAccesses,operandAccess,i11,Ea.addr,Ea.offset,rd,Size.bytes];exact loc)
  generalize st15 : step i15 s15 = s18
  obtain ⟨pc15,live15,fp15,df15,mem15,regs15,flags⟩ := exec15 h15.live st15.symm
  have k15 (g : GPR) : s18.regs.get g = s15.regs.get g := by rw [regs15]
  have h18 := h15.move pc15 live15 fp15 df15 mem15 .rax (by decide) (fun g _ => k15 g)
  have w15 := single ha h15 i15 rfl (by decide) ⟨rfl,rfl⟩ st15.symm (xs := []) rfl
  generalize st18 : step i18 s18 = s22
  obtain ⟨pc18,live18,fp18,df18,mem18,v18,k18⟩ := exec18 h18.live st18.symm
  have h22 := h18.move pc18 live18 fp18 df18 mem18 .r9 (by decide) k18
  have w18 := single ha h18 i18 rfl (by decide) ⟨rfl,rfl⟩ st18.symm (xs := []) rfl
  generalize st22 : step i22 s22 = s26
  obtain ⟨pc22,live22,fp22,df22,mem22,v22,k22⟩ := exec22 h22.live st22.symm
  have h26 := h22.move pc22 live22 fp22 df22 mem22 .rdx (by decide) k22
  have w22 := single ha h22 i22 rfl (by decide) ⟨rfl,rfl⟩ st22.symm (xs := []) rfl
  generalize st26 : step i26 s26 = s29
  obtain ⟨pc26,live26,fp26,df26,mem26,v26,k26⟩ := exec26 h26.live st26.symm
  have h29 := h26.move pc26 live26 fp26 df26 mem26 .rdi (by decide) k26
  have w26 := single ha h26 i26 rfl (by decide) ⟨rfl,rfl⟩ st26.symm (xs := []) rfl
  generalize st29 : step i29 s29 = s32
  obtain ⟨pc29,live29,fp29,df29,mem29,v29,k29⟩ := exec29 h29.live st29.symm
  have h32 := h29.move pc29 live29 fp29 df29 mem29 .rsi (by decide) k29
  have w29 := single ha h29 i29 rfl (by decide) ⟨rfl,rfl⟩ st29.symm (xs := []) rfl

  have flag : Cc.eval .ae s18.flags = !decide (u64At m a.epoch < u64At m (a.state+64)) := by
    rw [flags,k11 .rax (by decide),k7 .rax (by decide),k3 .rax (by decide),v0,z,
      v11,h11.mem,loc,readSize_q_eq_ofNat_u64At _ _ _ ha.2.1.memory he.epochFit,
      readSize_q_eq_ofNat_u64At _ _ _ ha.2.1.memory he.forkFit]
    simp only [Cc.eval,Flags.sub,Flags.subCF,uval_q,BitVec.lt_def,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (u64At_lt m a.epoch),Nat.mod_eq_of_lt (u64At_lt m (a.state+64))]
  refine ⟨s32,⟨h32,?_,?_,?_,?_⟩,w0.join (w3.join (w7.join (w11.join (w15.join
    (w18.join (w22.join (w26.join w29)))))))⟩
  · rw [k29 _ (by decide),v26,k22 _ (by decide),k18 _ (by decide),k15,
      k11 _ (by decide),k7 _ (by decide),k3 _ (by decide),k0 _ (by decide),y]
  · rw [v29,k26 _ (by decide),k22 _ (by decide),v18,flag,k15,k15,k11 _ (by decide),
      k11 _ (by decide),k7 .r9 (by decide),v7,v3,k3 .rdi (by decide),k0 _ (by decide),x,selected]
    by_cases b : u64At m a.epoch < u64At m (a.state+64) <;>
      simp [b,addr,BitVec.ofNat_add]
  · rw [k29 _ (by decide),k26 _ (by decide),v22,k18 _ (by decide),k15,
      k11 _ (by decide),k7 _ (by decide),k3 _ (by decide),k0 _ (by decide),x,addr,addr,BitVec.ofNat_add]
    rfl
  · rw [k29 .r9 (by decide),v29]

end Lantern.X86_64.GetDomain
