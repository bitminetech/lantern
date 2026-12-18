import LanternProofs.X86_64.ComputeDomain.Copy
import LanternProofs.X86_64.ComputeDomain.Exit

namespace Lantern.X86_64.ComputeDomain

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ComputeDomain
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.X86_64.lantern_sha256_at (shaOffset shaAddress callDisp linkedBytes)
open Lantern.Proofs.X86_64.CryptoCall (fetchWithSha)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}

def body (e : Env) := restoreLog e ++
  [entry e 46 i46,entry e 48 i48,entry e 50 i50,entry e 55 i55,
   entry e 59 i59,entry e 64 i64,entry e 68 i68,entry e 73 i73,
   entry e 77 i77,entry e 81 i81,entry e 84 i84]
def bodyAcc (e : Env) (a : Args) := restoreAcc e ++
  [rd a.kind 4,wr a.out 4,rd (dst e) 8,wr (a.out+4) 8,
   rd (dst e+8) 8,wr (a.out+12) 8,rd (dst e+16) 8,wr (a.out+20) 8,
   rd (dst e+24) 4,wr (a.out+28) 4]

def middle (e : Env) (a : Args) := testLog e ++ (if required ≤ a.capacity then body e else [])
def middleAcc (e : Env) (a : Args) := if required ≤ a.capacity then bodyAcc e a else []
def post (e : Env) (a : Args) := middle e a ++ back e
def postAcc (e : Env) (a : Args) := middleAcc e a ++ retAcc e

theorem output (he : Entry m a) (ha : admitted e m a) (res : Resume e m a s) :
    ∃ t, Ready e a t 86 ∧ Segment e s t (middle e a) (middleAcc e a) ∧
      result m a (t.regs.get .rax).toNat t.mem.read := by
  obtain ⟨u,h,p,mem,reg⟩ := branch ha res
  by_cases space : required ≤ a.capacity
  case neg =>
    obtain ⟨status,eq⟩ := res.short space
    rw [ite_eq_right space] at h
    rw [middle,middleAcc,ite_eq_right space,ite_eq_right space,List.append_nil]
    refine ⟨_,h,p,?_⟩
    rw [result,ite_eq_right space,reg,status,mem]
    exact ⟨rfl,eq⟩
  rw [ite_eq_left space] at h
  obtain ⟨v,h46,p37,m46,src,out⟩ := restore ha h (by rw [mem];exact res.saved)
  obtain ⟨s50,h50,p46,z,out50⟩ := copy46 he ha h46 src out
  have kind : readLE s.mem.read a.kind 4 = u32At m a.kind := by
    apply GetMaxPayloadGasLimit.readLE_congr
    intro j hj
    have hk := inside he.kindFit hj
    exact res.frame _ (he.kindSafe hk) (fun sk => (ha.2.1.stackApart _ sk).2.1 (.inl hk))
  rw [m46,mem,kind] at z
  have cp50 := copyKind (d := dst e) he z
  have fit : Fits (dst e) 32 := lowFit ha (i := 24) (by decide)
  have sep := apart fit he.outFit (by decide) (by decide) (fun q hd ho =>
    (ha.2.1.stackApart q (inDst ha hd)).2.2 (.inr ho))
  obtain ⟨s59,h59,p50,z50,out59⟩ := copy50 he ha h50 out50
  have cp59 := cp50.chunk he fit sep (by decide) (n := 8) (by decide) z50
  obtain ⟨s68,h68,p59,z59,out68⟩ := copy59 he ha h59 out59
  have cp68 := cp59.chunk he fit sep (by decide) (n := 8) (by decide) z59
  obtain ⟨s77,h77,p68,z68,out77⟩ := copy68 he ha h68 out68
  have cp77 := cp68.chunk he fit sep (by decide) (n := 8) (by decide) z68
  obtain ⟨s84,h84,p77,z77,out84⟩ := copy77 he ha h77 out77
  have cp84 := cp77.chunk he fit sep (by decide) (n := 4) (by decide) z77

  generalize st : step i84 s84 = t
  obtain ⟨pc,l,fp,df,mm,x,regs⟩ := exec84 h84.live st.symm
  have h86 : Ready e a t 86 := h84.move pc l fp df mm .rax (by simp [sysvCalleeSaved]) regs
    ((regs _ (by decide)).trans h84.slot)
  have p84 := single ha h84 i84 rfl (by decide) (by decide) st.symm (xs := []) rfl
  rw [middle,middleAcc,ite_eq_left space,ite_eq_left space]
  refine ⟨_,h86,((((((p.join p37).join p46).join p50).join p59).join p68).join p77).join p84,?_⟩
  rw [x,mm]
  exact cp84.done space (res.enough space).2

theorem completed (he : Entry m a) (ha : admitted e m a) (res : Resume e m a s) :
    ∃ f, Run e.fetch s (post e a) f ∧ closes 0 (post e a) = true ∧ machine.returned e f ∧
      result m a (f.regs.get .rax).toNat f.mem.read ∧ Frame e a f ∧
      accessList (obs s (post e a)) = postAcc e a ∧ calls e (obs s (post e a)) = [] ∧
      ∀ x ∈ obs s (post e a), shallow e x.1 := by
  obtain ⟨t,h,p,z⟩ := output he ha res
  obtain ⟨f,w,c,r,mem,reg,access,names,depth⟩ := finish ha h
  refine ⟨f,p.run.append w,p.close c,r,by rw [reg,mem];exact z,
    by unfold Frame;rw [mem];exact h.frame,?_,?_,?_⟩
  · rw [post,p.observed,postAcc,← p.accesses,← access,accessList,List.flatMap_append]
    rfl
  · rw [post,p.observed,calls_append,p.silent,names];rfl
  · rw [post,p.observed]
    exact fun x hx => (List.mem_append.mp hx).elim (p.sp _) (depth _)

end Lantern.X86_64.ComputeDomain
