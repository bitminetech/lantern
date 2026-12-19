import LanternProofs.BuilderSweepArithmetic
import LanternProofs.GetBuildersSweepWithdrawals
import LanternProofs.X86_64.GetBuildersSweepWithdrawals.Flags

namespace Lantern.Proofs.X86_64.GetBuildersSweepWithdrawals

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetBuildersSweepWithdrawals
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.GetBuildersSweepWithdrawals
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Reference.GetBuilderWithdrawals (listBytes maxCount)
open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)
open Lantern.Reference.GetIndexForNewBuilder (buildersOffset u64At_lt)
open EthLib.Consensus (Withdrawal)
variable {ws : Array Withdrawal} {next : UInt64} {sum : UInt64} {j : Nat}

def dueLog (e : Env) (a : Args) (_idx : Nat) : Log := [
    entry e 239 (i239 a.preset),
    entry e 246 i246,
    entry e 249 i249,
    entry e 252 i252,
    entry e 256 i256,
    entry e 259 i259,
    entry e 262 i262,
    entry e 265 i265,
    entry e 269 (i269 a.preset),
    entry e 273 i273,
    entry e 277 i277]

def dueData (_e : Env) (a : Args) (idx : Nat) : List DataAccess := [
    rd (field a+0) 8,
    rd (a.state+48) 8,
    rd (source a idx+88) 8]


theorem runDue (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem.read ws next k) (small : ws.size ≤ limit a)
    (hi : idx < a.builders)
    (h : Ready e a s 239)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (idx))
    (gr11 : s.regs.get .r11 = addr ((named idx).toNat))
    (grsi : s.regs.get .rsi = addr (sum.toNat)) :
    ∃ t, Ready e a t (if epoch a < due m a idx then 377 else 279) ∧
      Segment e s t (dueLog e a idx) (dueData e a idx) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (idx) ∧
      t.regs.get .r11 = addr ((named idx).toNat) ∧
      t.regs.get .rsi = addr (sum.toNat) ∧
      t.regs.get .rcx = addr (source a idx) := by
  let s239 := s
  have h239 : Ready e a s239 239 := h
  have b239 : s239.mem.read = s.mem.read := rfl
  have hk := pub.done.1
  have read := frame pub small
  generalize st239 : step (i239 a.preset) s239 = s246
  obtain ⟨pc239,l239,df239,m239,d239,r239⟩ := exec239 a.preset h239.live st239.symm
  have loc239 : s239.regs.get .rdi + addr (GetIndexForNewBuilder.buildersOffset a.preset + 0) = addr (field a+0) := by rw [grdi];unfold field;rw [Nat.add_assoc];exact (BitVec.ofNat_add _ _).symm
  rw [loc239] at d239
  have p239 := single ha h239 (i239 a.preset) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st239.symm
    (xs:=[rd (field a+0) 8]) (by generalize a.preset = pr at loc239 ⊢; cases pr <;> simp [accessOf,dataAccesses,operandAccess,i239,Ea.addr,Ea.offset,rd,wr,Size.bytes,AddBuilderToRegistry.lastField,GetIndexForNewBuilder.buildersOffset,GetIndexForNewBuilder.slotsPerEpoch,GetIndexForNewBuilder.toEthLibPreset] at loc239 ⊢ <;> exact loc239)
  have h246 : Ready e a s246 246 := h239.move pc239 l239 df239 m239 .rcx (by simp [sysvCalleeSaved])
    r239 (by rw [r239 _ (by decide)];exact h239.slot)
  have x239 : s246.regs.get .rcx = addr (a.offset) := by exact d239.trans (readWord (s:=s239) (fieldSpan he (off:=0) (by decide) (by decide)).fit (show u64At s239.mem.read (field a+0) = a.offset from by rw [b239];exact (read.read he (fieldSpan he (off:=0) (by decide) (by decide)).toInput).trans he.off))
  have b246 : s246.mem.read = s.mem.read := by rw [m239]
  generalize st246 : step i246 s246 = s249
  obtain ⟨pc246,l246,df246,m246,d246,r246⟩ := exec246 h246.live st246.symm
  have p246 := single ha h246 i246 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st246.symm (xs:=[]) rfl
  have h249 : Ready e a s249 249 := h246.move pc246 l246 df246 m246 .rcx (by simp [sysvCalleeSaved])
    r246 (by rw [r246 _ (by decide)];exact h246.slot)
  have x246 : s249.regs.get .rcx = addr (base a) := by rw [d246,x239,r239 .rdi (by decide),grdi];exact (BitVec.add_comm _ _).trans (BitVec.ofNat_add a.state a.offset).symm
  have b249 : s249.mem.read = s.mem.read := by rw [m246];exact b246
  generalize st249 : step i249 s249 = s252
  obtain ⟨pc249,l249,df249,m249,d249,r249⟩ := exec249 h249.live st249.symm
  have p249 := single ha h249 i249 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st249.symm (xs:=[]) rfl
  have h252 : Ready e a s252 252 := h249.move pc249 l249 df249 m249 .rax (by simp [sysvCalleeSaved])
    r249 (by rw [r249 _ (by decide)];exact h249.slot)
  have x249 : s252.regs.get .rax = addr (idx) := by rw [d249,r246 .r9 (by decide),r239 .r9 (by decide),gr9]
  have b252 : s252.mem.read = s.mem.read := by rw [m249];exact b249
  generalize st252 : step i252 s252 = s256
  obtain ⟨pc252,l252,df252,m252,d252,r252⟩ := exec252 h252.live st252.symm
  have p252 := single ha h252 i252 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st252.symm (xs:=[]) rfl
  have h256 : Ready e a s256 256 := h252.move pc252 l252 df252 m252 .rax (by simp [sysvCalleeSaved])
    r252 (by rw [r252 _ (by decide)];exact h252.slot)
  have x252 : s256.regs.get .rax = addr (idx*32) := by rw [d252,x249,leftShift]
  have b256 : s256.mem.read = s.mem.read := by rw [m252];exact b252
  generalize st256 : step i256 s256 = s259
  obtain ⟨pc256,l256,df256,m256,d256,r256⟩ := exec256 h256.live st256.symm
  have p256 := single ha h256 i256 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st256.symm (xs:=[]) rfl
  have h259 : Ready e a s259 259 := h256.move pc256 l256 df256 m256 .rcx (by simp [sysvCalleeSaved])
    r256 (by rw [r256 _ (by decide)];exact h256.slot)
  have x256 : s259.regs.get .rcx = addr (base a + idx*32) := by rw [d256,r252 .rcx (by decide),r249 .rcx (by decide),x246,x252];exact (BitVec.ofNat_add (base a) (idx*32)).symm
  have b259 : s259.mem.read = s.mem.read := by rw [m256];exact b256
  generalize st259 : step i259 s259 = s262
  obtain ⟨pc259,l259,df259,m259,d259,r259⟩ := exec259 h259.live st259.symm
  have p259 := single ha h259 i259 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st259.symm (xs:=[]) rfl
  have h262 : Ready e a s262 262 := h259.move pc259 l259 df259 m259 .rax (by simp [sysvCalleeSaved])
    r259 (by rw [r259 _ (by decide)];exact h259.slot)
  have x259 : s262.regs.get .rax = addr (idx*32 + idx*32) := by rw [d259,r256 .rax (by decide),x252];exact (BitVec.ofNat_add (idx*32) (idx*32)).symm
  have b262 : s262.mem.read = s.mem.read := by rw [m259];exact b259
  generalize st262 : step i262 s262 = s265
  obtain ⟨pc262,l262,df262,m262,d262,r262⟩ := exec262 h262.live st262.symm
  have p262 := single ha h262 i262 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st262.symm (xs:=[]) rfl
  have h265 : Ready e a s265 265 := h262.move pc262 l262 df262 m262 .rcx (by simp [sysvCalleeSaved])
    r262 (by rw [r262 _ (by decide)];exact h262.slot)
  have x262 : s265.regs.get .rcx = addr (source a idx) := by rw [d262,r259 .rcx (by decide),x256,x259];exact rowEnd (base a) idx 32
  have b265 : s265.mem.read = s.mem.read := by rw [m262];exact b262
  generalize st265 : step i265 s265 = s269
  obtain ⟨pc265,l265,df265,m265,d265,r265⟩ := exec265 h265.live st265.symm
  have loc265 : s265.regs.get .rdi + 48 = addr (a.state+48) := by rw [r262 .rdi (by decide),r259 .rdi (by decide),r256 .rdi (by decide),r252 .rdi (by decide),r249 .rdi (by decide),r246 .rdi (by decide),r239 .rdi (by decide),grdi];exact (BitVec.ofNat_add (a.state) 48).symm
  rw [loc265] at d265
  have p265 := single ha h265 i265 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st265.symm
    (xs:=[rd (a.state+48) 8]) (by simp [accessOf,dataAccesses,operandAccess,i265,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc265)
  have h269 : Ready e a s269 269 := h265.move pc265 l265 df265 m265 .rax (by simp [sysvCalleeSaved])
    r265 (by rw [r265 _ (by decide)];exact h265.slot)
  have x265 : s269.regs.get .rax = addr (a.slot) := by exact d265.trans (readWord (s:=s265) (slotSpan he).fit (show u64At s265.mem.read (a.state+48) = a.slot from by rw [b265];exact (read.read he (slotSpan he).toInput).trans he.clock))
  have b269 : s269.mem.read = s.mem.read := by rw [m265];exact b265
  generalize st269 : step (i269 a.preset) s269 = s273
  obtain ⟨pc269,l269,df269,m269,d269,r269⟩ := exec269 a.preset h269.live st269.symm
  have p269 := single ha h269 (i269 a.preset) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st269.symm (xs:=[]) rfl
  have h273 : Ready e a s273 273 := h269.move pc269 l269 df269 m269 .rax (by simp [sysvCalleeSaved])
    r269 (by rw [r269 _ (by decide)];exact h269.slot)
  have x269 : s273.regs.get .rax = addr (epoch a) := by rw [d269,x265,clockShift he]
  have b273 : s273.mem.read = s.mem.read := by rw [m269];exact b269
  generalize st273 : step i273 s273 = s277
  obtain ⟨pc273,l273,df273,m273,cf273,zf273,r273⟩ := exec273 h273.live st273.symm
  have loc273 : s273.regs.get .rcx + 88 = addr (source a idx+88) := by rw [r269 .rcx (by decide),r265 .rcx (by decide),x262];exact (BitVec.ofNat_add (source a idx) 88).symm

  have p273 := single ha h273 i273 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st273.symm
    (xs:=[rd (source a idx+88) 8]) (by simp [accessOf,dataAccesses,operandAccess,i273,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc273)
  have load273 := readWord (s:=s273) (itemAligned he hi (off:=88) (by decide) (by decide)).fit (show u64At s273.mem.read (source a idx+88) = due m a idx from by rw [b273];exact (read.read he (itemAligned he hi (off:=88) (by decide) (by decide)).toInput).trans rfl)
  have h277 : Ready e a s277 277 := h273.store pc273 l273 df273 r273 (by unfold Frame;rw [m273];exact h273.frame) rfl
  have b277 : s277.mem.read = s.mem.read := by rw [m273];exact b273
  obtain ⟨s279,h279,p277,m277,r277⟩ := branch277 ha h277 (epoch a < due m a idx) (by
      simp only [Cc.eval,cf273,decide_eq_true_eq];rw [x269,addrVal (clockLt he),loc273,load273,addrVal (show due m a idx < 2^64 from GetIndexForNewBuilder.u64At_lt _ _)])
  have b279 : s279.mem.read = s.mem.read := by rw [m277];exact b277
  exact ⟨_,
    h279,
    ((((((((((p239.join p246).join p249).join p252).join p256).join p259).join p262).join p265).join p269).join p273).join p277),
    b279,
    (by rw [r277, r273, r269 .rdi (by decide), r265 .rdi (by decide), r262 .rdi (by decide), r259 .rdi (by decide), r256 .rdi (by decide), r252 .rdi (by decide), r249 .rdi (by decide), r246 .rdi (by decide), r239 .rdi (by decide), grdi]),
    (by rw [r277, r273, r269 .rdx (by decide), r265 .rdx (by decide), r262 .rdx (by decide), r259 .rdx (by decide), r256 .rdx (by decide), r252 .rdx (by decide), r249 .rdx (by decide), r246 .rdx (by decide), r239 .rdx (by decide), grdx]),
    (by rw [r277, r273, r269 .r8 (by decide), r265 .r8 (by decide), r262 .r8 (by decide), r259 .r8 (by decide), r256 .r8 (by decide), r252 .r8 (by decide), r249 .r8 (by decide), r246 .r8 (by decide), r239 .r8 (by decide), gr8]),
    (by rw [r277, r273, r269 .r9 (by decide), r265 .r9 (by decide), r262 .r9 (by decide), r259 .r9 (by decide), r256 .r9 (by decide), r252 .r9 (by decide), r249 .r9 (by decide), r246 .r9 (by decide), r239 .r9 (by decide), gr9]),
    (by rw [r277, r273, r269 .r11 (by decide), r265 .r11 (by decide), r262 .r11 (by decide), r259 .r11 (by decide), r256 .r11 (by decide), r252 .r11 (by decide), r249 .r11 (by decide), r246 .r11 (by decide), r239 .r11 (by decide), gr11]),
    (by rw [r277, r273, r269 .rsi (by decide), r265 .rsi (by decide), r262 .rsi (by decide), r259 .rsi (by decide), r256 .rsi (by decide), r252 .rsi (by decide), r249 .rsi (by decide), r246 .rsi (by decide), r239 .rsi (by decide), grsi]),
    (by rw [r277, r273, r269 .rcx (by decide), r265 .rcx (by decide), x262])⟩

end Lantern.Proofs.X86_64.GetBuildersSweepWithdrawals
