import LanternProofs.ComputeCommitteeBounds
import LanternProofs.X86_64.ComputeCommittee.Pop

namespace Lantern.X86_64.ComputeCommittee

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ComputeCommittee
open Lantern.Reference.ShuffledIndex (rounds roundBound prefixIndex prefixBound seedAt Seed inside rootExt)
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.X86_64.lantern_sha256_at (shaOffset shaAddress)
open Lantern.Proofs.X86_64.lantern_sha256_short (linkedBytes)
open Lantern.Proofs.X86_64.CryptoCall (fetchWithSha)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}



variable {v w : Trace} {l r : Log} {f : Cpu}
structure Done (e : Env) (m : Memory) (a : Args) (s f : Cpu) (l : Log) (v : Trace) (k : Nat) : Prop
    extends Path e a s f l v k where
  close : closes 0 l = true
  returned : machine.returned e f
  live : f.ms = none
  frame : Frame e a f
  value : result m a (f.regs.get .rax).toNat f.mem.read

theorem Flow.finish (h : Flow e a s t l v k) (g : Done e m a t f r w n) :
    Done e m a s f (l++r) (v.cat w) (k+n) :=
  ⟨h.toPath.join g.toPath,h.close g.close,g.returned,g.live,g.frame,g.value⟩

theorem Done.relax (h : Done e m a s f l v k) (le : k ≤ n) : Done e m a s f l v n :=
  ⟨{h.toPath with size := h.size.trans le},h.close,h.returned,h.live,h.frame,h.value⟩

theorem retSafe (ha : admitted e m a) :
    ∀ z ∈ retAcc e, Safe e a z := by
  intro z hx
  simp only [retAcc,restoreAcc,
    List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact sk ha false 80 (by decide)
  · exact sk ha false 88 (by decide)
  · exact sk ha false 96 (by decide)
  · exact sk ha false 104 (by decide)
  · exact sk ha false 112 (by decide)
  · exact sk ha false 120 (by decide)
  · exact returnSafe ha



theorem closeRest (ha : admitted e m a) (h : Ready e a s 205) (save : Saved e s.mem.read)
    (res : result m a (s.regs.get .rax).toNat s.mem.read) :
    ∃ f, Done e m a s f (recover e) (localTrace (recover e) (retAcc e)) 8 := by
  obtain ⟨f,run,cl,ret,live,frame,mem,rax,acc,names,low⟩ := finish ha h save
  have good := localSafeLog low acc (retSafe ha) (by rw [names];simp)
  refine ⟨f,⟨run,good,le_rfl,rfl,acc,names⟩,cl,ret,live,frame,?_⟩
  rw [rax,mem];exact res

def exit0 (e : Env) := (localTrace [entry e 203 i203] []).cat (localTrace (recover e) (retAcc e))
theorem close0 (l : Layout m a) (ha : admitted e m a) (h : Loop e m a s 203 (width m a)) :
    ∃ f log, Done e m a s f log (exit0 e) 9 := by
  let s203 := s
  have h203 : Ready e a s203 203 := h.toReady
  generalize st203 : X86.step i203 s203 = s205
  obtain ⟨pc203,l203,fp203,df203,m203,x203,r203⟩ := exec203 h203.live st203.symm
  have p203 := single ha h203 i203 rfl (by decide) (by decide) st203.symm (xs := []) (rfl)
  have h205 : Ready e a s205 205 := h203.move pc203 l203 fp203 df203 m203 .rax r203 ((r203 _ (by decide)).trans h203.slot)
  have mem : s205.mem = s.mem := m203
  have x : s205.regs.get .rax = addr 0 := x203
  obtain ⟨f,tail⟩ := closeRest ha h205 (by rw [mem];exact h.savedData) (by
    rw [x,mem]
    exact success l h.list)
  exact ⟨_,_,(p203.empty a 1 le_rfl).finish tail⟩

def exit4 (e : Env) := (localTrace [entry e 220 i220,entry e 225 i225] []).cat (localTrace (recover e) (retAcc e))
theorem close4 (he : Entry m a) (ha : admitted e m a) (h : Base e m a s 220) (err : Failure m a 4) :
    ∃ f log, Done e m a s f log (exit4 e) 10 := by
  let s220 := s
  have h220 : Ready e a s220 220 := h.toReady
  generalize st220 : X86.step i220 s220 = s225
  obtain ⟨pc220,l220,fp220,df220,m220,x220,r220⟩ := exec220 h220.live st220.symm
  have p220 := single ha h220 i220 rfl (by decide) (by decide) st220.symm (xs := []) (rfl)
  have h225 : Ready e a s225 225 := h220.move pc220 l220 fp220 df220 m220 .rax r220 ((r220 _ (by decide)).trans h220.slot)
  obtain ⟨t,ht,w,mm,regs⟩ := goto225 ha h225
  have mem : t.mem = s.mem := mm.trans m220
  have x : t.regs.get .rax = addr 4 := by rw [regs];exact x220
  obtain ⟨f,tail⟩ := closeRest ha ht (by rw [mem];exact h.saved) (by
    rw [x,mem]
    exact failure he err (fun q w => h.original q (fun sk => (ha.2.1.stackApart q (inStack ha sk)).2.2 w)))
  exact ⟨_,_,((p220.join w).empty a 2 le_rfl).finish tail⟩

def exit5 (e : Env) := (localTrace [entry e 227 i227,entry e 232 i232] []).cat (localTrace (recover e) (retAcc e))
theorem close5 (he : Entry m a) (ha : admitted e m a) (h : Base e m a s 227) (err : Failure m a 5) :
    ∃ f log, Done e m a s f log (exit5 e) 10 := by
  let s227 := s
  have h227 : Ready e a s227 227 := h.toReady
  generalize st227 : X86.step i227 s227 = s232
  obtain ⟨pc227,l227,fp227,df227,m227,x227,r227⟩ := exec227 h227.live st227.symm
  have p227 := single ha h227 i227 rfl (by decide) (by decide) st227.symm (xs := []) (rfl)
  have h232 : Ready e a s232 232 := h227.move pc227 l227 fp227 df227 m227 .rax r227 ((r227 _ (by decide)).trans h227.slot)
  obtain ⟨t,ht,w,mm,regs⟩ := goto232 ha h232
  have mem : t.mem = s.mem := mm.trans m227
  have x : t.regs.get .rax = addr 5 := by rw [regs];exact x227
  obtain ⟨f,tail⟩ := closeRest ha ht (by rw [mem];exact h.saved) (by
    rw [x,mem]
    exact failure he err (fun q w => h.original q (fun sk => (ha.2.1.stackApart q (inStack ha sk)).2.2 w)))
  exact ⟨_,_,((p227.join w).empty a 2 le_rfl).finish tail⟩

def exit1 (e : Env) := (localTrace [entry e 234 i234,entry e 239 i239] []).cat (localTrace (recover e) (retAcc e))
theorem close1 (he : Entry m a) (ha : admitted e m a) (h : Base e m a s 234) (err : Failure m a 1) :
    ∃ f log, Done e m a s f log (exit1 e) 10 := by
  let s234 := s
  have h234 : Ready e a s234 234 := h.toReady
  generalize st234 : X86.step i234 s234 = s239
  obtain ⟨pc234,l234,fp234,df234,m234,x234,r234⟩ := exec234 h234.live st234.symm
  have p234 := single ha h234 i234 rfl (by decide) (by decide) st234.symm (xs := []) (rfl)
  have h239 : Ready e a s239 239 := h234.move pc234 l234 fp234 df234 m234 .rax r234 ((r234 _ (by decide)).trans h234.slot)
  obtain ⟨t,ht,w,mm,regs⟩ := goto239 ha h239
  have mem : t.mem = s.mem := mm.trans m234
  have x : t.regs.get .rax = addr 1 := by rw [regs];exact x234
  obtain ⟨f,tail⟩ := closeRest ha ht (by rw [mem];exact h.saved) (by
    rw [x,mem]
    exact failure he err (fun q w => h.original q (fun sk => (ha.2.1.stackApart q (inStack ha sk)).2.2 w)))
  exact ⟨_,_,((p234.join w).empty a 2 le_rfl).finish tail⟩

end Lantern.X86_64.ComputeCommittee
