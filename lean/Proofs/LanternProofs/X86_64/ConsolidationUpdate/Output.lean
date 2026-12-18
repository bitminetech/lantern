import LanternProofs.X86_64.ConsolidationUpdate.Calc
import LanternProofs.X86_64.ConsolidationUpdate.Scalar6

namespace Lantern.Proofs.X86_64.ConsolidationUpdate

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ChurnUpdate
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ChurnUpdate
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}

theorem goto194 (ha : admitted e m a) (h : Ready e a s 194) :
    ∃ t, Ready e a t 203 ∧ Segment e s t [entry e 194 i194] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have pc : s.rip + addr 2 + 7 = origin e + addr 203 := by
    rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 2 + 7) = true := by
    rw [pc];exact bytesLoaded_canonical_at (initial ha) 203 (by rw [bodySize];decide)
  let t := {s with rip := origin e + addr 203}
  have eq : t = step i194 s := by rw [i194,step_jmp_rel _ h.live can,pc]
  have path := single ha h i194 rfl (by decide) (by decide) eq (xs := []) rfl
  exact ⟨t,⟨rfl,h.live,h.slot,h.kept,h.df,h.frame⟩,path,rfl,rfl⟩


theorem publish (frame : Frame e a s) (fit : Fits p 8)
    (wr : ∀ q, Within p 8 q → writable .consolidation a q)
    (lt : n < 2^64) (mem : t.mem = s.mem.writeSize .q (addr p) (addr n)) :
    Frame e a t ∧ HoldsU64 t.mem.read p n ∧ ∀ q, ¬Within p 8 q → t.mem.read q = s.mem.read q := by
  unfold Frame
  rw [mem]
  have same := writeSize_q_unchanged s.mem _ (addr n) fit
  have eq := readLE_write8 s.mem p (addr n) fit
  rw [val lt] at eq
  exact ⟨fun q nw ns => (same q (fun z => nw (wr q z))).trans (frame q nw ns),⟨lt,eq⟩,same⟩

def okLog (e : Env) (a : Args) := [entry e 165 i165, entry e 170 (i170 a.preset (later a)), entry e 177 (i177 a.preset (later a)), entry e 184 i184, entry e 187 i187, entry e 194 i194]
def okData (e : Env) (a : Args) := [rd (low e+24) 8,wr (queue .consolidation a) 8,wr (queue .consolidation a+8) 8,
  wr a.out 8,wr a.verdict 8]
def badLog (e : Env) := [entry e 196 i196]
def badData (a : Args) := [wr a.verdict 8]

theorem written (ha : admitted e m a) (he : Entry .consolidation m a) (h : Data e m a s 165)
    {left epoch : Nat} (l6 : s.regs.get .rcx = addr left) (e3 : s.regs.get .rsi = addr epoch)
    (lf : left < 2^64) (ef : epoch < 2^64) :
    ∃ t, Ready e a t 203 ∧ Segment e s t (okLog e a) (okData e a) ∧ accepted .consolidation a t.mem.read epoch left := by
  let s165 := s
  have h165 : Ready e a s165 165 := h.ready
  generalize st165 : step i165 s165 = s170
  obtain ⟨pc165,l165,df165,m165,x165,r165⟩ := exec165 h165.live st165.symm
  have loc165 : s165.regs.get .rsp + 16 = addr (low e+24) := by rw [h165.slot];simp [sp,addr,BitVec.ofNat_add,BitVec.add_assoc]
  rw [loc165] at x165
  have p165 := single ha h165 i165 rfl (by decide) (by decide) st165.symm (xs:=[rd (low e+24) 8]) (by simp [accessOf,dataAccesses,operandAccess,i165,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc165)
  have h170 : Ready e a s170 170 := h165.move pc165 l165 df165 m165 .r10 (by simp [sysvCalleeSaved]) r165 (by rw [r165 _ (by decide)];exact h165.slot)

  have out : s170.regs.get .r10 = addr a.out := by
    rw [x165,readWord (s:=s) (lowFit ha (i:=24) (by decide)) h.out,addr,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    exact ha.2.1.argValues 4 (by change 4 < 6;decide)
  have hq := queueFit he
  unfold Fits at hq
  generalize st170 : step (i170 a.preset (later a)) s170 = s177
  obtain ⟨pc170,l170,df170,m170,r170⟩ := exec170 a.preset (later a) h170.live st170.symm
  have loc170 : s170.regs.get .r8 + addr (off a.preset (later a)) = addr (queue .consolidation a) := by simp [r165 .r8 (by decide),s165,h.state,offset,queue,addr,BitVec.ofNat_add]
  rw [loc170] at m170
  have p170 := single ha h170 (i170 a.preset (later a)) rfl (by change 170 < 210 ∧ 170 + 7 ≤ 210;decide) (by constructor <;> rfl) st170.symm (xs:=[wr (queue .consolidation a) 8]) (by simp [accessOf,dataAccesses,operandAccess,i170,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc170)

  rw [r165 .rcx (by decide),l6] at m170
  obtain ⟨f170,w170,a170⟩ := publish (t:=s177) h170.frame (p:=queue .consolidation a) (by unfold Fits;omega)
    (fun _ hq => .inl (by unfold Within at *;omega)) lf m170
  have h177 : Ready e a s177 177 := h170.store pc170 l170 df170 r170 f170 rfl
  generalize st177 : step (i177 a.preset (later a)) s177 = s184
  obtain ⟨pc177,l177,df177,m177,r177⟩ := exec177 a.preset (later a) h177.live st177.symm
  have loc177 : s177.regs.get .r8 + addr (off a.preset (later a) + 8) = addr (queue .consolidation a+8) := by simp [r170,r165 .r8 (by decide),s165,h.state,offset,queue,addr,BitVec.ofNat_add,BitVec.add_assoc]
  rw [loc177] at m177
  have p177 := single ha h177 (i177 a.preset (later a)) rfl (by change 177 < 210 ∧ 177 + 7 ≤ 210;decide) (by constructor <;> rfl) st177.symm (xs:=[wr (queue .consolidation a+8) 8]) (by simp [accessOf,dataAccesses,operandAccess,i177,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc177)

  rw [r170,r165 .rsi (by decide),e3] at m177
  obtain ⟨f177,w177,a177⟩ := publish (t:=s184) h177.frame (p:=queue .consolidation a+8) (by unfold Fits;omega)
    (fun _ hq => .inl (by unfold Within at *;omega)) ef m177
  have h184 : Ready e a s184 184 := h177.store pc177 l177 df177 r177 f177 rfl
  generalize st184 : step i184 s184 = s187
  obtain ⟨pc184,l184,df184,m184,r184⟩ := exec184 h184.live st184.symm
  have loc184 : s184.regs.get .r10 = addr (a.out) := by rw [r177,r170,out]
  rw [loc184] at m184
  have p184 := single ha h184 i184 rfl (by decide) (by decide) st184.symm (xs:=[wr (a.out) 8]) (by simp [accessOf,dataAccesses,operandAccess,i184,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc184)

  rw [r177,r170,r165 .rsi (by decide),e3] at m184
  obtain ⟨f184,w184,a184⟩ := publish (t:=s187) h184.frame (outFit he) (fun _ hq => .inr (.inl hq)) ef m184
  have h187 : Ready e a s187 187 := h184.store pc184 l184 df184 r184 f184 rfl
  generalize st187 : step i187 s187 = s194
  obtain ⟨pc187,l187,df187,m187,r187⟩ := exec187 h187.live st187.symm
  have loc187 : s187.regs.get .r9 = addr (a.verdict) := by rw [r184,r177,r170,r165 .r9 (by decide),h.verdict]
  rw [loc187] at m187
  have p187 := single ha h187 i187 rfl (by decide) (by decide) st187.symm (xs:=[wr (a.verdict) 8]) (by simp [accessOf,dataAccesses,operandAccess,i187,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc187)

  obtain ⟨f187,w187,a187⟩ := publish (t:=s194) h187.frame he.verdictFit (fun _ hq => .inr (.inr hq))
    (n:=0) (by decide) m187
  have h194 : Ready e a s194 194 := h187.store pc187 l187 df187 r187 f187 rfl
  obtain ⟨t,ht,p194,mt,_⟩ := goto194 ha h194
  have seq (q : Reference.Address) (hq : Within (queue .consolidation a) 16 q) : s194.mem.read q = s184.mem.read q := by
    have hs := queueIn he hq
    have ho := outState he
    have hv' := he.stateVerdict
    exact (a187 _ (by unfold Apart Within at *;omega)).trans (a184 _ (by unfold Apart Within at *;omega))
  have keep (p : Nat) (h1 : queue .consolidation a ≤ p) (h2 : p+8 ≤ queue .consolidation a+16) :
      u64At s194.mem.read p = u64At s184.mem.read p :=
    wordEq (Nat.le_trans h2 (queueFit he)) (fun q hq => seq q (by unfold Within at *;omega))
  have out' : u64At s194.mem.read a.out = epoch := by
    have ap := he.outVerdict
    exact (wordEq (outFit he) (fun q hq => a187 q (by unfold Apart Within at *;omega))).trans w184.2
  have ll : u64At s184.mem.read (queue .consolidation a) = left :=
    (wordEq (by unfold Fits;omega) (fun q hq => a177 q (by unfold Within at *;omega))).trans w170.2
  refine ⟨t,ht,(((((p165.join p170).join p177).join p184).join p187).join p194),?_⟩
  rw [mt]
  exact ⟨w187,⟨ef,out'⟩,⟨lf,(keep _ (by omega) (by omega)).trans ll⟩,
    ⟨ef,(keep _ (by omega) (by omega)).trans w177.2⟩⟩

theorem failWrite {l : Site} (ha : admitted e m a) (he : Entry .consolidation m a) (hl : Layout e a l)
    (h : Base e m a s 196) :
    ∃ t, Ready e a t 203 ∧ Segment e s t (badLog e) (badData a) ∧ rejected m a t.mem.read := by
  let s196 := s
  have h196 : Ready e a s196 196 := h.ready
  generalize st196 : step i196 s196 = s203
  obtain ⟨pc196,l196,df196,m196,r196⟩ := exec196 h196.live st196.symm
  have loc196 : s196.regs.get .r9 = addr (a.verdict) := by exact h.verdict
  rw [loc196] at m196
  have p196 := single ha h196 i196 rfl (by decide) (by decide) st196.symm (xs:=[wr (a.verdict) 8]) (by simp [accessOf,dataAccesses,operandAccess,i196,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc196)

  obtain ⟨f,w,at'⟩ := publish (t:=s203) h196.frame he.verdictFit (fun _ hq => .inr (.inr hq))
    (n:=Status.INVALID_OVERFLOW) (by decide) m196
  have h203 : Ready e a s203 203 := h196.store pc196 l196 df196 r196 f rfl
  refine ⟨s203,h203,p196,w,?_,?_⟩
  · intro q hq
    have ap := he.stateVerdict
    rw [at' q (by unfold Apart Within at *;omega)]
    exact h.original q (fun hs => hl.separate q (.inl (.inl (.inl hq))) (inStack ha hs))
  · intro q hq
    have ap := he.outVerdict
    rw [at' q (by unfold Apart Within at *;omega)]
    exact h.original q (fun hs => hl.separate q (.inl (.inl (.inr (.inr hq)))) (inStack ha hs))

end Lantern.Proofs.X86_64.ConsolidationUpdate
