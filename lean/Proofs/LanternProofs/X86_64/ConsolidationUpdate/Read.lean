import LanternProofs.X86_64.ConsolidationUpdate.Gate
import LanternProofs.X86_64.ConsolidationUpdate.Scalar2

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


abbrev x (m : Memory) (a : Args) := input .consolidation m a

theorem offset (a : Args) : off a.preset (later a) = queueOffset .consolidation a.preset a.fork := by
  unfold off queueOffset later
  by_cases g : a.fork = .gloas <;> simp [g]

theorem shift (m : Memory) (a : Args) :
    addr (u64At m (a.state+48)) >>> ComputeEpochAtSlot.log2SlotsPerEpoch a.preset = addr (current m a) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (GetTotalActiveBalance.u64At_lt _ _),
    ← ComputeEpochAtSlot.ref_eq_shift a.preset _ (GetTotalActiveBalance.u64At_lt _ _),
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show current m a < 2^64 from GetTotalActiveBalance.currentEpoch_lt _ _)]
  rfl

structure Data (e : Env) (m : Memory) (a : Args) (s : Cpu) (i : Nat)  : Prop extends Base e m a s i where
  out : u64At s.mem.read (low e+24) = (e.cpu.regs.get .r8).toNat
  state : s.regs.get .r8 = addr a.state
  amount : s.regs.get .r11 = addr (x m a).amount
  limit : s.regs.get .rdi = addr (x m a).rate

def readLog (e : Env) (a : Args) := [entry e 63 i63, entry e 67 i67, entry e 72 i72, entry e 75 i75, entry e 80 i80, entry e 84 (i84 a.preset), entry e 88 i88, entry e 92 (i92 a.preset (later a)), entry e 99 (i99 a.preset (later a))]
def readData (e : Env) (a : Args) := [rd (low e+8) 8, rd (low e+16) 8, rd a.amount 8,
  rd (low e+40) 8, rd (a.state+48) 8, rd (queue .consolidation a+8) 8, rd (queue .consolidation a) 8]

theorem readQueue (ha : admitted e m a) (he : Entry .consolidation m a) (h : Base e m a s 63)
    (sv : Saved e s.mem.read) (rateAt : HoldsU64 s.mem.read (tmp e) (rate .consolidation m a)) :
    ∃ t, Segment e s t (readLog e a) (readData e a) ∧ Data e m a t 106 ∧
      t.regs.get .rsi = addr (x m a).first ∧ t.regs.get .rax = addr (x m a).earliest ∧
      t.regs.get .rcx = addr (x m a).left := by
  let s63 := s
  have h63 : Ready e a s63 63 := h.ready
  generalize st63 : step i63 s63 = s67
  obtain ⟨pc63,l63,df63,m63,x63,r63⟩ := exec63 h63.live st63.symm
  have loc63 : s63.regs.get .rsp = addr (low e+8) := by exact h63.slot
  rw [loc63] at x63
  have p63 := single ha h63 i63 rfl (by decide) (by decide) st63.symm (xs:=[rd (low e+8) 8]) (by simp [accessOf,dataAccesses,operandAccess,i63,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc63)
  have h67 : Ready e a s67 67 := h63.move pc63 l63 df63 m63 .r8 (by simp [sysvCalleeSaved]) r63 (by rw [r63 _ (by decide)];exact h63.slot)
  generalize st67 : step i67 s67 = s72
  obtain ⟨pc67,l67,df67,m67,x67,r67⟩ := exec67 h67.live st67.symm
  have loc67 : s67.regs.get .rsp + 8 = addr (low e+16) := by rw [h67.slot];simp [sp,addr,BitVec.ofNat_add,BitVec.add_assoc]
  rw [loc67] at x67
  have p67 := single ha h67 i67 rfl (by decide) (by decide) st67.symm (xs:=[rd (low e+16) 8]) (by simp [accessOf,dataAccesses,operandAccess,i67,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc67)
  have h72 : Ready e a s72 72 := h67.move pc67 l67 df67 m67 .r11 (by simp [sysvCalleeSaved]) r67 (by rw [r67 _ (by decide)];exact h67.slot)

  have st : s67.regs.get .r8 = addr a.state := by
    rw [x63,readWord (s:=s) (lowFit ha (i:=8) (by decide)) sv.1,addr,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    exact ha.2.1.argValues 0 (by change 0 < 6;decide)
  have am : s72.regs.get .r11 = addr a.amount := by
    rw [x67,m63,readWord (s:=s) (lowFit ha (i:=16) (by decide)) sv.2.1,addr,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    exact ha.2.1.argValues 1 (by change 1 < 6;decide)
  generalize st72 : step i72 s72 = s75
  obtain ⟨pc72,l72,df72,m72,x72,r72⟩ := exec72 h72.live st72.symm
  have loc72 : s72.regs.get .r11 = addr (a.amount) := by exact am
  rw [loc72] at x72
  have p72 := single ha h72 i72 rfl (by decide) (by decide) st72.symm (xs:=[rd (a.amount) 8]) (by simp [accessOf,dataAccesses,operandAccess,i72,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc72)
  have h75 : Ready e a s75 75 := h72.move pc72 l72 df72 m72 .r11 (by simp [sysvCalleeSaved]) r72 (by rw [r72 _ (by decide)];exact h72.slot)
  generalize st75 : step i75 s75 = s80
  obtain ⟨pc75,l75,df75,m75,x75,r75⟩ := exec75 h75.live st75.symm
  have loc75 : s75.regs.get .rsp + 32 = addr (low e+40) := by rw [h75.slot];simp [sp,addr,BitVec.ofNat_add,BitVec.add_assoc]
  rw [loc75] at x75
  have p75 := single ha h75 i75 rfl (by decide) (by decide) st75.symm (xs:=[rd (low e+40) 8]) (by simp [accessOf,dataAccesses,operandAccess,i75,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc75)
  have h80 : Ready e a s80 80 := h75.move pc75 l75 df75 m75 .rdi (by simp [sysvCalleeSaved]) r75 (by rw [r75 _ (by decide)];exact h75.slot)
  generalize st80 : step i80 s80 = s84
  obtain ⟨pc80,l80,df80,m80,x80,r80⟩ := exec80 h80.live st80.symm
  have loc80 : s80.regs.get .r8 + 48 = addr (a.state+48) := by rw [r75 .r8 (by decide),r72 .r8 (by decide),r67 .r8 (by decide),st,addr,addr,BitVec.ofNat_add];rfl
  rw [loc80] at x80
  have p80 := single ha h80 i80 rfl (by decide) (by decide) st80.symm (xs:=[rd (a.state+48) 8]) (by simp [accessOf,dataAccesses,operandAccess,i80,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc80)
  have h84 : Ready e a s84 84 := h80.move pc80 l80 df80 m80 .rsi (by simp [sysvCalleeSaved]) r80 (by rw [r80 _ (by decide)];exact h80.slot)
  generalize st84 : step (i84 a.preset) s84 = s88
  obtain ⟨pc84,l84,df84,m84,x84,r84⟩ := exec84 a.preset h84.live st84.symm
  have p84 := single ha h84 (i84 a.preset) rfl (by change 84 < 210 ∧ 84 + 4 ≤ 210;decide) (by constructor <;> rfl) st84.symm (xs:=[]) rfl
  have h88 : Ready e a s88 88 := h84.move pc84 l84 df84 m84 .rsi (by simp [sysvCalleeSaved]) r84 (by rw [r84 _ (by decide)];exact h84.slot)
  generalize st88 : step i88 s88 = s92
  obtain ⟨pc88,l88,df88,m88,x88,r88⟩ := exec88 h88.live st88.symm
  have p88 := single ha h88 i88 rfl (by decide) (by decide) st88.symm (xs:=[]) rfl
  have h92 : Ready e a s92 92 := h88.move pc88 l88 df88 m88 .rsi (by simp [sysvCalleeSaved]) r88 (by rw [r88 _ (by decide)];exact h88.slot)

  have state : s92.regs.get .r8 = addr a.state := by rw [r88 .r8 (by decide),r84 .r8 (by decide),r80 .r8 (by decide),r75 .r8 (by decide),r72 .r8 (by decide),r67 .r8 (by decide),st]
  generalize st92 : step (i92 a.preset (later a)) s92 = s99
  obtain ⟨pc92,l92,df92,m92,x92,r92⟩ := exec92 a.preset (later a) h92.live st92.symm
  have loc92 : s92.regs.get .r8 + addr (off a.preset (later a) + 8) = addr (queue .consolidation a+8) := by simp [state,offset,queue,addr,BitVec.ofNat_add,BitVec.add_assoc]
  rw [loc92] at x92
  have p92 := single ha h92 (i92 a.preset (later a)) rfl (by change 92 < 210 ∧ 92 + 7 ≤ 210;decide) (by constructor <;> rfl) st92.symm (xs:=[rd (queue .consolidation a+8) 8]) (by simp [accessOf,dataAccesses,operandAccess,i92,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc92)
  have h99 : Ready e a s99 99 := h92.move pc92 l92 df92 m92 .rax (by simp [sysvCalleeSaved]) r92 (by rw [r92 _ (by decide)];exact h92.slot)
  generalize st99 : step (i99 a.preset (later a)) s99 = s106
  obtain ⟨pc99,l99,df99,m99,x99,r99⟩ := exec99 a.preset (later a) h99.live st99.symm
  have loc99 : s99.regs.get .r8 + addr (off a.preset (later a)) = addr (queue .consolidation a) := by simp [r92 .r8 (by decide),state,offset,queue,addr,BitVec.ofNat_add]
  rw [loc99] at x99
  have p99 := single ha h99 (i99 a.preset (later a)) rfl (by change 99 < 210 ∧ 99 + 7 ≤ 210;decide) (by constructor <;> rfl) st99.symm (xs:=[rd (queue .consolidation a) 8]) (by simp [accessOf,dataAccesses,operandAccess,i99,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc99)
  have h106 : Ready e a s106 106 := h99.move pc99 l99 df99 m99 .rcx (by simp [sysvCalleeSaved]) r99 (by rw [r99 _ (by decide)];exact h99.slot)

  have mem : s106.mem = s.mem := by rw [m99,m92,m88,m84,m80,m75,m72,m67,m63]
  have hf := stateFit he
  have hs := slotInside he
  have hq := queueFit he
  unfold Fits at hf hq
  refine ⟨s106,((((((((p63.join p67).join p72).join p75).join p80).join p84).join p88).join p92).join p99),⟨⟨h106,mem.symm ▸ h.original,?_⟩,mem.symm ▸ sv.2.2.1,?_,?_,?_⟩,?_,?_,?_⟩
  · rw [r99 .r9 (by decide),r92 .r9 (by decide),r88 .r9 (by decide),r84 .r9 (by decide),r80 .r9 (by decide),r75 .r9 (by decide),r72 .r9 (by decide),r67 .r9 (by decide),r63 .r9 (by decide),h.verdict]
  · rw [r99 .r8 (by decide),r92 .r8 (by decide),state]
  · rw [r99 .r11 (by decide),r92 .r11 (by decide),r88 .r11 (by decide),r84 .r11 (by decide),r80 .r11 (by decide),r75 .r11 (by decide),x72,m67,m63,readWord (s:=s) he.amountFit
      (h.original.input ha he.amountFit (fun _ hq => Or.inr (Or.inr (Or.inr hq))))]
    rfl
  · rw [r99 .rdi (by decide),r92 .rdi (by decide),r88 .rdi (by decide),r84 .rdi (by decide),r80 .rdi (by decide),x75,m72,m67,m63,readWord (s:=s) (lowFit ha (i:=40) (by decide)) rateAt.2]
    rfl
  · have fit : Fits (a.state+48) 8 := by unfold Fits;omega
    rw [r99 .rsi (by decide),r92 .rsi (by decide),x88,x84,x80,m75,m72,m67,m63,readWord (s:=s) fit
      (h.original.input ha fit (fun _ => slotRead he)),shift]
    exact (BitVec.ofNat_add (current m a) 5).symm
  · have fit : Fits (queue .consolidation a+8) 8 := by unfold Fits;omega
    rw [r99 _ (by decide),x92,m88,m84,m80,m75,m72,m67,m63,readWord (s:=s) fit
      (h.original.input ha fit (fun _ hq => Or.inl (queueIn he (by unfold Within at *;omega))))]
    rfl
  · have fit : Fits (queue .consolidation a) 8 := by unfold Fits;omega
    rw [x99,m92,m88,m84,m80,m75,m72,m67,m63,readWord (s:=s) fit
      (h.original.input ha fit (fun _ hq => Or.inl (queueIn he (by unfold Within at *;omega))))]
    rfl

end Lantern.Proofs.X86_64.ConsolidationUpdate
