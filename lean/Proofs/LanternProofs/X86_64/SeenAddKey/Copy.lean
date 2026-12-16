import LanternProofs.X86_64.SeenAddKey.Publish

namespace Lantern.X86_64.SeenAddKey

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.SeenProbe Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {e : Env} {s t : Cpu} {m : Memory} {a : Args} {j i k n : Nat} {h : Lantern.Reference.Address}

structure Copying (e : Env) (m : Memory) (a : Args) (h : Lantern.Reference.Address)
    (s : Cpu) (i j : Nat) : Prop where
  live : At e s i s.mem
  code : bytesLoaded (imageBytes a.preset) e.base s.mem
  copy : Copy m a s.mem.read j
  seen : s.regs.get .rdi = addr a.seen
  key : s.regs.get .rsi = addr a.key
  ptr : s.regs.get .r11 + s.regs.get .r9 * 4 = addr (cell m a h)
  count : s.regs.get .rax = addr (SeenProbe.count m a)
  out : s.regs.get .r10 = addr (dest m a)

def pairData (m : Memory) (a : Args) (j : Nat) : List DataAccess :=
  [⟨false,addr (a.key+j),8⟩,⟨true,addr (dest m a+j),8⟩]

def pairLog94 (e : Env) := [(e.base+addr 94,op94),(e.base+addr 97,op97)]

attribute [local irreducible] u64At readLE in
theorem copyWord94 (he : Entry .add m a) (ha : admitted e m a)
    (b : Copying e m a h s 94 0) :
    ∃ t, Copying e m a h t 100 8 ∧ Path e m a s t (pairLog94 e) (pairData m a 0) := by
  have H := b.live
  have le : 0+8 ≤ 32 := by decide
  obtain ⟨x,val⟩ : ∃ x, u64At m (a.key+0) = x := ⟨_,rfl⟩
  have ptr : s.regs.get .rsi + addr 0 = addr (a.key+0) := by rw [b.key,← BitVec.ofNat_add]
  obtain ⟨u,eq⟩ : ∃ u, u = step op94 s := ⟨_,rfl⟩
  obtain ⟨J,value,regs⟩ := read94 H eq _ x ptr (by have := he.keyFit;unfold Fits at *;omega)
    ((b.copy.source he le).trans val)
  have rd : accessOf op94 s = [⟨false,addr (a.key+0),8⟩] := by
    rw [← ptr];simp [accessOf,dataAccesses,operandAccess,op94,readAt,Ea.addr,Ea.offset] <;> rfl
  have code : bytesLoaded (imageBytes a.preset) e.base u.mem := by rw [J.memory];exact b.code
  have out : u.regs.get .r10 + addr 0 = addr (dest m a+0) := by
    rw [regs _ (by decide),b.out,← BitVec.ofNat_add]
  have wr : accessOf op97 u = [⟨true,addr (dest m a+0),8⟩] := by
    rw [← out];simp [accessOf,dataAccesses,operandAccess,op97,storeAt,Ea.addr,Ea.offset] <;> rfl
  obtain ⟨t,eq'⟩ : ∃ t, t = step op97 u := ⟨_,rfl⟩
  let buf := u.mem.writeSize .q (addr (dest m a+0)) (addr x)
  have K : At e t 100 buf ∧ t.regs = u.regs := by
    rw [eq',storeStep_r10 _ _ J.live,out,value]
    refine ⟨⟨J.live,?_,rfl,J.regs,J.direction,J.fp⟩,rfl⟩
    rw [Cpu.setRip_rip,J.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  obtain ⟨K,r⟩ := K
  obtain ⟨newCode,w⟩ := writeWord ha code _ x (he.destWord le)
    (by rw [← val]; exact SeenSize.u64At_lt _ _) (fun _ => he.destByte le)
  have ww : Write s.mem.read (dest m a+0) x t.mem.read := by rw [K.memory,← J.memory];exact w
  rw [← val] at ww
  refine ⟨t,⟨K.self,by rw [K.memory];exact newCode,b.copy.extend he (by decide) le ww,?_,?_,?_,?_,?_⟩,?_⟩
  all_goals try solve | simp (config := {decide := true}) only [r,regs,b.seen,b.key,b.ptr,b.count,b.out]
  intro _ _ run
  have run := prepend ha J code (enc97 _).1 (enc97 _).2 eq' rfl rfl rfl wr run
  exact prepend ha H b.code (enc94 _).1 (enc94 _).2 eq rfl rfl rfl rd run

def pairLog100 (e : Env) := [(e.base+addr 100,op100),(e.base+addr 104,op104)]

attribute [local irreducible] u64At readLE in
theorem copyWord100 (he : Entry .add m a) (ha : admitted e m a)
    (b : Copying e m a h s 100 8) :
    ∃ t, Copying e m a h t 108 16 ∧ Path e m a s t (pairLog100 e) (pairData m a 8) := by
  have H := b.live
  have le : 8+8 ≤ 32 := by decide
  obtain ⟨x,val⟩ : ∃ x, u64At m (a.key+8) = x := ⟨_,rfl⟩
  have ptr : s.regs.get .rsi + addr 8 = addr (a.key+8) := by rw [b.key,← BitVec.ofNat_add]
  obtain ⟨u,eq⟩ : ∃ u, u = step op100 s := ⟨_,rfl⟩
  obtain ⟨J,value,regs⟩ := read100 H eq _ x ptr (by have := he.keyFit;unfold Fits at *;omega)
    ((b.copy.source he le).trans val)
  have rd : accessOf op100 s = [⟨false,addr (a.key+8),8⟩] := by
    rw [← ptr];simp [accessOf,dataAccesses,operandAccess,op100,readAt,Ea.addr,Ea.offset] <;> rfl
  have code : bytesLoaded (imageBytes a.preset) e.base u.mem := by rw [J.memory];exact b.code
  have out : u.regs.get .r10 + addr 8 = addr (dest m a+8) := by
    rw [regs _ (by decide),b.out,← BitVec.ofNat_add]
  have wr : accessOf op104 u = [⟨true,addr (dest m a+8),8⟩] := by
    rw [← out];simp [accessOf,dataAccesses,operandAccess,op104,storeAt,Ea.addr,Ea.offset] <;> rfl
  obtain ⟨t,eq'⟩ : ∃ t, t = step op104 u := ⟨_,rfl⟩
  let buf := u.mem.writeSize .q (addr (dest m a+8)) (addr x)
  have K : At e t 108 buf ∧ t.regs = u.regs := by
    rw [eq',storeStep_r10 _ _ J.live,out,value]
    refine ⟨⟨J.live,?_,rfl,J.regs,J.direction,J.fp⟩,rfl⟩
    rw [Cpu.setRip_rip,J.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  obtain ⟨K,r⟩ := K
  obtain ⟨newCode,w⟩ := writeWord ha code _ x (he.destWord le)
    (by rw [← val]; exact SeenSize.u64At_lt _ _) (fun _ => he.destByte le)
  have ww : Write s.mem.read (dest m a+8) x t.mem.read := by rw [K.memory,← J.memory];exact w
  rw [← val] at ww
  refine ⟨t,⟨K.self,by rw [K.memory];exact newCode,b.copy.extend he (by decide) le ww,?_,?_,?_,?_,?_⟩,?_⟩
  all_goals try solve | simp (config := {decide := true}) only [r,regs,b.seen,b.key,b.ptr,b.count,b.out]
  intro _ _ run
  have run := prepend ha J code (enc104 _).1 (enc104 _).2 eq' rfl rfl rfl wr run
  exact prepend ha H b.code (enc100 _).1 (enc100 _).2 eq rfl rfl rfl rd run

def pairLog108 (e : Env) := [(e.base+addr 108,op108),(e.base+addr 112,op112)]

attribute [local irreducible] u64At readLE in
theorem copyWord108 (he : Entry .add m a) (ha : admitted e m a)
    (b : Copying e m a h s 108 16) :
    ∃ t, Copying e m a h t 116 24 ∧ Path e m a s t (pairLog108 e) (pairData m a 16) := by
  have H := b.live
  have le : 16+8 ≤ 32 := by decide
  obtain ⟨x,val⟩ : ∃ x, u64At m (a.key+16) = x := ⟨_,rfl⟩
  have ptr : s.regs.get .rsi + addr 16 = addr (a.key+16) := by rw [b.key,← BitVec.ofNat_add]
  obtain ⟨u,eq⟩ : ∃ u, u = step op108 s := ⟨_,rfl⟩
  obtain ⟨J,value,regs⟩ := read108 H eq _ x ptr (by have := he.keyFit;unfold Fits at *;omega)
    ((b.copy.source he le).trans val)
  have rd : accessOf op108 s = [⟨false,addr (a.key+16),8⟩] := by
    rw [← ptr];simp [accessOf,dataAccesses,operandAccess,op108,readAt,Ea.addr,Ea.offset] <;> rfl
  have code : bytesLoaded (imageBytes a.preset) e.base u.mem := by rw [J.memory];exact b.code
  have out : u.regs.get .r10 + addr 16 = addr (dest m a+16) := by
    rw [regs _ (by decide),b.out,← BitVec.ofNat_add]
  have wr : accessOf op112 u = [⟨true,addr (dest m a+16),8⟩] := by
    rw [← out];simp [accessOf,dataAccesses,operandAccess,op112,storeAt,Ea.addr,Ea.offset] <;> rfl
  obtain ⟨t,eq'⟩ : ∃ t, t = step op112 u := ⟨_,rfl⟩
  let buf := u.mem.writeSize .q (addr (dest m a+16)) (addr x)
  have K : At e t 116 buf ∧ t.regs = u.regs := by
    rw [eq',storeStep_r10 _ _ J.live,out,value]
    refine ⟨⟨J.live,?_,rfl,J.regs,J.direction,J.fp⟩,rfl⟩
    rw [Cpu.setRip_rip,J.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  obtain ⟨K,r⟩ := K
  obtain ⟨newCode,w⟩ := writeWord ha code _ x (he.destWord le)
    (by rw [← val]; exact SeenSize.u64At_lt _ _) (fun _ => he.destByte le)
  have ww : Write s.mem.read (dest m a+16) x t.mem.read := by rw [K.memory,← J.memory];exact w
  rw [← val] at ww
  refine ⟨t,⟨K.self,by rw [K.memory];exact newCode,b.copy.extend he (by decide) le ww,?_,?_,?_,?_,?_⟩,?_⟩
  all_goals try solve | simp (config := {decide := true}) only [r,regs,b.seen,b.key,b.ptr,b.count,b.out]
  intro _ _ run
  have run := prepend ha J code (enc112 _).1 (enc112 _).2 eq' rfl rfl rfl wr run
  exact prepend ha H b.code (enc108 _).1 (enc108 _).2 eq rfl rfl rfl rd run

def pairLog116 (e : Env) := [(e.base+addr 116,op116),(e.base+addr 120,op120)]

attribute [local irreducible] u64At readLE in
theorem copyWord116 (he : Entry .add m a) (ha : admitted e m a)
    (b : Copying e m a h s 116 24) :
    ∃ t, Copying e m a h t 124 32 ∧ Path e m a s t (pairLog116 e) (pairData m a 24) := by
  have H := b.live
  have le : 24+8 ≤ 32 := by decide
  obtain ⟨x,val⟩ : ∃ x, u64At m (a.key+24) = x := ⟨_,rfl⟩
  have ptr : s.regs.get .rsi + addr 24 = addr (a.key+24) := by rw [b.key,← BitVec.ofNat_add]
  obtain ⟨u,eq⟩ : ∃ u, u = step op116 s := ⟨_,rfl⟩
  obtain ⟨J,value,regs⟩ := read116 H eq _ x ptr (by have := he.keyFit;unfold Fits at *;omega)
    ((b.copy.source he le).trans val)
  have rd : accessOf op116 s = [⟨false,addr (a.key+24),8⟩] := by
    rw [← ptr];simp [accessOf,dataAccesses,operandAccess,op116,readAt,Ea.addr,Ea.offset] <;> rfl
  have code : bytesLoaded (imageBytes a.preset) e.base u.mem := by rw [J.memory];exact b.code
  have out : u.regs.get .r10 + addr 24 = addr (dest m a+24) := by
    rw [regs _ (by decide),b.out,← BitVec.ofNat_add]
  have wr : accessOf op120 u = [⟨true,addr (dest m a+24),8⟩] := by
    rw [← out];simp [accessOf,dataAccesses,operandAccess,op120,storeAt,Ea.addr,Ea.offset] <;> rfl
  obtain ⟨t,eq'⟩ : ∃ t, t = step op120 u := ⟨_,rfl⟩
  let buf := u.mem.writeSize .q (addr (dest m a+24)) (addr x)
  have K : At e t 124 buf ∧ t.regs = u.regs := by
    rw [eq',storeStep_r10 _ _ J.live,out,value]
    refine ⟨⟨J.live,?_,rfl,J.regs,J.direction,J.fp⟩,rfl⟩
    rw [Cpu.setRip_rip,J.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  obtain ⟨K,r⟩ := K
  obtain ⟨newCode,w⟩ := writeWord ha code _ x (he.destWord le)
    (by rw [← val]; exact SeenSize.u64At_lt _ _) (fun _ => he.destByte le)
  have ww : Write s.mem.read (dest m a+24) x t.mem.read := by rw [K.memory,← J.memory];exact w
  rw [← val] at ww
  refine ⟨t,⟨K.self,by rw [K.memory];exact newCode,b.copy.extend he (by decide) le ww,?_,?_,?_,?_,?_⟩,?_⟩
  all_goals try solve | simp (config := {decide := true}) only [r,regs,b.seen,b.key,b.ptr,b.count,b.out]
  intro _ _ run
  have run := prepend ha J code (enc120 _).1 (enc120 _).2 eq' rfl rfl rfl wr run
  exact prepend ha H b.code (enc116 _).1 (enc116 _).2 eq rfl rfl rfl rd run

def copyLog (e : Env) :=
  pairLog94 e ++ pairLog100 e ++ pairLog108 e ++ pairLog116 e
def copyData (m : Memory) (a : Args) :=
  pairData m a 0 ++ pairData m a 8 ++ pairData m a 16 ++ pairData m a 24

theorem copyAll (he : Entry .add m a) (ha : admitted e m a) (b : Copying e m a h s 94 0) :
    ∃ t, Copying e m a h t 124 32 ∧ Path e m a s t (copyLog e) (copyData m a) := by
  obtain ⟨_,b,f0⟩ := copyWord94 he ha b
  obtain ⟨_,b,f1⟩ := copyWord100 he ha b
  obtain ⟨_,b,f2⟩ := copyWord108 he ha b
  obtain ⟨_,b,f3⟩ := copyWord116 he ha b

  exact ⟨_,b,fun _ _ walk => f0 _ _ (f1 _ _ (f2 _ _ (f3 _ _ walk)))⟩

end Lantern.X86_64.SeenAddKey
