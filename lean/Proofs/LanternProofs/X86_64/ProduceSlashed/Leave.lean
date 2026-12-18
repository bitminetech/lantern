import LanternProofs.X86_64.ProduceSlashed.Stack
namespace Lantern.X86_64.ProduceSlashed

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ProduceSlashed Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Lantern.Proofs.X86_64.lantern_node_eth1_check
  (slot sp retAddr push pop subSp addSp moveSp pushState popState pushStep popStep subStep addStep
    savedWords frameMemory frameWord frameReturnWord stackHeight writeOutside)

variable {e : Env} {m : Memory} {a : Args} {s b : Cpu} {i : Nat}

open Lantern.Proofs.X86_64.lantern_node_eth1_check
  (putRegSame putRegOther setRegSame setRegOther setSp put returned retStep retInst)

variable {mem : Mem} {v : Val}

theorem savedSlot (ha : admitted e m a) (fr : Frame e a mem)
    (n : Nat) (hn : n ≤ 88) :
    mem.readSize .q (slot e n) = (frameMemory e).readSize .q (slot e n) := by
  unfold Mem.readSize
  apply Mem.readN_congr
  intro j hj
  have bound : j < 8 := hj
  refine fr.outside _ (ha.2.stackApart _ (addrSlot e n j ha.1.bound (by omega) bound)).2.2 ?_
  rintro ⟨k,hk,eq⟩
  change slot e n + addr j = slot e 96 + addr k at eq
  have an : (addr n).toNat = n := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have aj : (addr j).toNat = j := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have ak : (addr k).toNat = k := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  unfold slot at eq
  bv_omega

private theorem accessPop (r : GPR) (n : Nat) (s : Cpu) :
    accessOf (pop r n) s = [⟨false, s.regs.get .rsp, 8⟩] := rfl

private theorem accessRet (s : Cpu) :
    accessOf retInst s = [⟨false, s.regs.get .rsp, 8⟩] := rfl

structure RestoreCursor (e : Env) (mem : Mem) (v : Val) (s : Cpu)
    (off depth : Nat) (restored : List GPR) : Prop where
  pc : s.rip = e.base + addr off
  sp : s.regs.get .rsp = slot e depth
  live : s.ms = none
  code : bytesLoaded imageBytes e.base s.mem
  memory : s.mem = mem
  status : s.regs.get .rax = v
  regs : ∀ g ∈ restored, s.regs.get g = e.cpu.regs.get g
  fp : floatingState s = floatingState e.cpu
  df : s.flags.df = e.cpu.flags.df

private theorem release {e : Env} {m : Memory} {a : Args} {s : Cpu}
    (ha : admitted e m a) (fr : Frame e a mem)
    (h : At e s i mem) (hv : s.regs.get .rax = v)
    (found : instrAt i = some addSp) (fits : i + 4 ≤ 129) :
    ∃ t, RestoreCursor e mem v t (i + 4) 48 [] ∧
      Fragment e m a s t i addSp [] := by
  let t := moveSp s true (slot e 88)
  have step : X86.step addSp s = t := by rw [addStep s h.live, h.sp]
  have pc : t.rip = e.base + addr (i + 4) := by
    change s.rip + addr 4 = _
    rw [h.pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs : t.regs.get .rsp = slot e 48 := by
    change (setSp (s.setFlags _) (slot e 88 + 40) 4).regs.get .rsp = _
    rw [setSp, putRegSame]
    unfold slot
    bv_omega
  have st : t.regs.get .rax = v := (putRegOther _ _ _ _ _ (by decide)).trans hv
  refine ⟨t, ⟨pc, hs, h.live, loaded (s := s) ha h fr, h.memory, st, fun _ hn => (List.not_mem_nil hn).elim,
    h.fp, h.df⟩, ?_⟩
  exact prepend ha h.live h.pc (loaded ha h fr) found fits step.symm rfl rfl rfl rfl
    (heightAt h.sp (by decide))

private theorem popOne {e : Env} {m : Memory} {a : Args} {s : Cpu} {off depth : Nat}
    {regs : List GPR} (fr : Frame e a mem) (ha : admitted e m a)
    (h : RestoreCursor e mem v s off (depth + 8) regs) (reg : GPR) (len : Nat)
    (hn : depth + 8 ≤ 88) (hg : reg ≠ .rsp) (hx : reg ≠ .rax)
    (kept : ∀ g ∈ regs, g ≠ .rsp)
    (saved : (depth + 8, e.cpu.regs.get reg) ∈ savedWords e)
    (found : instrAt off = some (pop reg len)) (fits : off + len ≤ 129) :
    ∃ t, RestoreCursor e mem v t (off + len) depth (reg :: regs) ∧
      Fragment e m a s t off (pop reg len) [⟨false, slot e (depth + 8), 8⟩] := by
  let t := popState s reg (slot e (depth + 8)) (e.cpu.regs.get reg) len
  have step : X86.step (pop reg len) s = t := by
    rw [popStep s _ _ h.live, h.sp, h.memory, savedSlot ha fr _ hn, frameWord e _ _ saved]
  have pc : t.rip = e.base + addr (off + len) := by
    change s.rip + addr len = _
    simp only [h.pc, addr, BitVec.add_assoc, BitVec.ofNat_add]
  have hs : t.regs.get .rsp = slot e depth := by
    change (put _ _ _ _).regs.get .rsp = _
    rw [putRegOther _ _ _ _ _ (Ne.symm hg), setRegSame]
    unfold slot addr
    rw [BitVec.ofNat_add]
    bv_omega
  have same (g : GPR) (h1 : g ≠ reg) (h2 : g ≠ .rsp) :
      t.regs.get g = s.regs.get g := by
    change (put _ _ _ _).regs.get _ = _
    rw [putRegOther _ _ _ _ _ h1, setRegOther _ _ _ _ h2]
  have restored (g : GPR) (member : g ∈ reg :: regs) : t.regs.get g = e.cpu.regs.get g := by
    rcases List.mem_cons.mp member with rfl | old
    · exact putRegSame _ _ _ _
    · by_cases equal : g = reg
      · subst g; exact putRegSame _ _ _ _
      · exact (same g equal (kept g old)).trans (h.regs g old)
  refine ⟨t, ⟨pc, hs, h.live, h.code, h.memory, (same .rax (Ne.symm hx) (by decide)).trans h.status,
    restored, h.fp, h.df⟩, ?_⟩
  refine prepend ha h.live h.pc h.code found fits step.symm rfl rfl rfl ?_ (heightAt h.sp hn)
  rw [accessPop, h.sp]

theorem depart (ha : admitted e m a) (h : At e s i mem)
    (fr : Frame e a mem) (hv : s.regs.get .rax = v)
    (result : spec.result m a v.toNat mem.read)
    (fits : i + 15 ≤ 129)
    (f0 : instrAt (i+0) = some i39)
    (f1 : instrAt (i+4) = some i40)
    (f2 : instrAt (i+6) = some i41)
    (f3 : instrAt (i+8) = some i42)
    (f4 : instrAt (i+10) = some i43)
    (f5 : instrAt (i+12) = some i44)
    (f6 : instrAt (i+13) = some i45)
    (f7 : instrAt (i+14) = some i46)
    : Runs e m a s
      [(e.base+addr (i+0), i39),
       (e.base+addr (i+4), i40),
       (e.base+addr (i+6), i41),
       (e.base+addr (i+8), i42),
       (e.base+addr (i+10), i43),
       (e.base+addr (i+12), i44),
       (e.base+addr (i+13), i45),
       (e.base+addr (i+14), i46)]
      [⟨false,slot e 48,8⟩, ⟨false,slot e 40,8⟩, ⟨false,slot e 32,8⟩, ⟨false,slot e 24,8⟩, ⟨false,slot e 16,8⟩, ⟨false,slot e 8,8⟩, ⟨false,slot e 0,8⟩] [] := by
  obtain ⟨s1, h1, w1⟩ := release ha fr h hv f0 (by omega)
  obtain ⟨s2, h2, w2⟩ := popOne fr ha (depth := 40) h1 .r15 2 (by decide) (by decide)
    (by decide) (by simp) (by simp [savedWords]) f1 (by omega)
  obtain ⟨s3, h3, w3⟩ := popOne fr ha (depth := 32) h2 .r14 2 (by decide) (by decide)
    (by decide) (by simp) (by simp [savedWords]) f2 (by omega)
  obtain ⟨s4, h4, w4⟩ := popOne fr ha (depth := 24) h3 .r13 2 (by decide) (by decide)
    (by decide) (by simp) (by simp [savedWords]) f3 (by omega)
  obtain ⟨s5, h5, w5⟩ := popOne fr ha (depth := 16) h4 .r12 2 (by decide) (by decide)
    (by decide) (by simp) (by simp [savedWords]) f4 (by omega)
  obtain ⟨s6, h6, w6⟩ := popOne fr ha (depth := 8) h5 .rbp 1 (by decide) (by decide)
    (by decide) (by simp) (by simp [savedWords]) f5 (by omega)
  obtain ⟨pre, hp, wp⟩ := popOne fr ha (depth := 0) h6 .rbx 1 (by decide) (by decide)
    (by decide) (by simp) (by simp [savedWords]) f6 (by omega)
  let final := returned pre (retAddr e)
  have pc : pre.rip = e.base + addr (i+14) := by
    simpa only [Nat.add_assoc] using hp.pc
  have before : pre.regs.get .rsp = sp e := by simpa [slot] using hp.sp
  have saved : pre.mem.readSize .q (sp e) = retAddr e := by
    rw [hp.memory, ← show slot e 0 = sp e by simp [slot], savedSlot ha fr 0 (by decide)]
    exact frameReturnWord e
  have step : X86.step retInst pre = final :=
    retStep pre hp.live _ (by rw [before, saved]) ha.2.returnCanonical
  have preserved : machine.returned e final := by
    refine ⟨⟨rfl, ?_, ?_, hp.df.trans ha.2.direction⟩, hp.fp⟩
    · exact (setRegSame pre .rsp _).trans (congrArg (· + 8) before)
    · intro g member
      have rg : g ≠ .rsp := by
        simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact (setRegOther _ _ _ _ rg).trans (hp.regs g (by simpa [sysvCalleeSaved] using member))
  have value : final.regs.get .rax = v := (setRegOther _ _ _ _ (by decide)).trans hp.status
  have memory : final.mem = mem := hp.memory
  have last : Runs e m a pre [(e.base + addr (i+14),i46)] [⟨false,slot e 0,8⟩] [] := by
    refine ⟨final,?_,rfl,preserved,?_,?_,?_,rfl,?_⟩
    · rw [← pc, ← step]
      exact .step hp.live (encodedFetch ha.1 hp.code pc f7
        (by rw [bodySize]; change i+14+1 ≤ 129; omega)) (.nil _)
    · rw [value,memory]; exact result
    · rw [memory]
      exact fun q hw hs => (fr.original ha hw hs).trans (ha.2.memory q)
    · change accessOf retInst pre ++ [] = _
      rw [accessRet,hp.sp]; rfl
    · intro x hx
      change x ∈ [(pre,i46)] at hx
      rw [List.mem_singleton.mp hx]
      exact heightAt hp.sp (by decide)
  exact w1 (w2 (w3 (w4 (w5 (w6 (wp last))))))

end Lantern.X86_64.ProduceSlashed
