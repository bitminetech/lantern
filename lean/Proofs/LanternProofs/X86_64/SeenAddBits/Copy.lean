import LanternProofs.X86_64.SeenAddBits.Prepare

namespace Lantern.X86_64.SeenAddBits

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.SeenAddBits Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {e : Env} {s t : Cpu} {m : Memory} {a : Args} {j i k n : Nat} {h : Lantern.Reference.Address}

def pairData (m : Memory) (a : Args) (j : Nat) : List DataAccess :=
  [⟨false,addr (source a j),8⟩,⟨true,addr (dest m a+j),8⟩]

def pairLog28 (e : Env) := [(e.base+addr 28,op28),(e.base+addr 31,op31)]

attribute [local irreducible] u64At readLE in
theorem copyWord28 (he : Entry m a) (ha : admitted e m a)
    (b : Moving e m a s 28 0) :
    ∃ t, Moving e m a t 34 8 ∧ t.regs.get .r11 = addr (u64At m (source a 0)) ∧
      Path e m a s t (pairLog28 e) (pairData m a 0) := by
  have H := b.live
  have le : 0+8 ≤ 320 := by decide
  obtain ⟨x,val⟩ : ∃ x, u64At m (source a 0) = x := ⟨_,rfl⟩
  have ptr : s.regs.get .rsi + addr 0 = addr (source a 0) := by rw [b.sel,← BitVec.ofNat_add];rfl
  obtain ⟨u,eq⟩ : ∃ u, u = step op28 s := ⟨_,rfl⟩
  obtain ⟨J,value,regs⟩ := read28 H eq _ x ptr (he.sourceInfo (by decide) (by decide)).1
    ((b.copy.read he (by decide) (by decide)).trans val)
  have rd : accessOf op28 s = [⟨false,addr (source a 0),8⟩] := by
    rw [← ptr];simp [accessOf,dataAccesses,operandAccess,op28,readAt,Ea.addr,Ea.offset] <;> rfl
  have code : bytesLoaded (imageBytes a.preset) e.base u.mem := by rw [J.memory];exact b.code
  have out : u.regs.get .r9 + addr 0 = addr (dest m a+0) := by
    rw [regs _ (by decide),b.ptr,← BitVec.ofNat_add]
  have wr : accessOf op31 u = [⟨true,addr (dest m a+0),8⟩] := by
    rw [← out];simp [accessOf,dataAccesses,operandAccess,op31,storeAt,Ea.addr,Ea.offset] <;> rfl
  obtain ⟨t,eq'⟩ : ∃ t, t = step op31 u := ⟨_,rfl⟩
  let buf := u.mem.writeSize .q (addr (dest m a+0)) (addr x)
  have K : At e t 34 buf ∧ t.regs = u.regs := by
    rw [eq',storeStep_r9 _ _ J.live,out,value]
    refine ⟨⟨J.live,?_,rfl,J.regs,J.direction,J.fp⟩,rfl⟩
    rw [Cpu.setRip_rip,J.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  obtain ⟨K,r⟩ := K
  obtain ⟨newCode,w⟩ := writeWord ha code _ x (he.destWord le)
    (by rw [← val]; exact SeenSize.u64At_lt _ _) (fun _ => he.destByte le)
  have ww : Write s.mem.read (dest m a+0) x t.mem.read := by rw [K.memory,← J.memory];exact w
  rw [← val] at ww
  refine ⟨t,⟨K.self,by rw [K.memory];exact newCode,b.copy.extend he (by decide) (by decide) ww,?_,?_,?_,?_⟩,
    by rw [r,value,val],?_⟩
  all_goals try solve | simp (config := {decide := true}) only [r,regs,b.sel,b.root,b.bits,b.ptr]
  intro _ _ run
  have run := prepend ha J code (enc31 _).1 (enc31 _).2 eq' rfl rfl rfl wr run
  exact prepend ha H b.code (enc28 _).1 (enc28 _).2 eq rfl rfl rfl rd run

def pairLog34 (e : Env) := [(e.base+addr 34,op34),(e.base+addr 37,op37)]

attribute [local irreducible] u64At readLE in
theorem copyWord34 (he : Entry m a) (ha : admitted e m a)
    (b : Moving e m a s 34 8) :
    ∃ t, Moving e m a t 41 16 ∧ t.regs.get .r11 = addr (u64At m (source a 8)) ∧
      Path e m a s t (pairLog34 e) (pairData m a 8) := by
  have H := b.live
  have le : 8+8 ≤ 320 := by decide
  obtain ⟨x,val⟩ : ∃ x, u64At m (source a 8) = x := ⟨_,rfl⟩
  have ptr : s.regs.get .rdx + addr 0 = addr (source a 8) := by rw [b.root,← BitVec.ofNat_add];rfl
  obtain ⟨u,eq⟩ : ∃ u, u = step op34 s := ⟨_,rfl⟩
  obtain ⟨J,value,regs⟩ := read34 H eq _ x ptr (he.sourceInfo (by decide) (by decide)).1
    ((b.copy.read he (by decide) (by decide)).trans val)
  have rd : accessOf op34 s = [⟨false,addr (source a 8),8⟩] := by
    rw [← ptr];simp [accessOf,dataAccesses,operandAccess,op34,readAt,Ea.addr,Ea.offset] <;> rfl
  have code : bytesLoaded (imageBytes a.preset) e.base u.mem := by rw [J.memory];exact b.code
  have out : u.regs.get .r9 + addr 8 = addr (dest m a+8) := by
    rw [regs _ (by decide),b.ptr,← BitVec.ofNat_add]
  have wr : accessOf op37 u = [⟨true,addr (dest m a+8),8⟩] := by
    rw [← out];simp [accessOf,dataAccesses,operandAccess,op37,storeAt,Ea.addr,Ea.offset] <;> rfl
  obtain ⟨t,eq'⟩ : ∃ t, t = step op37 u := ⟨_,rfl⟩
  let buf := u.mem.writeSize .q (addr (dest m a+8)) (addr x)
  have K : At e t 41 buf ∧ t.regs = u.regs := by
    rw [eq',storeStep_r9 _ _ J.live,out,value]
    refine ⟨⟨J.live,?_,rfl,J.regs,J.direction,J.fp⟩,rfl⟩
    rw [Cpu.setRip_rip,J.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  obtain ⟨K,r⟩ := K
  obtain ⟨newCode,w⟩ := writeWord ha code _ x (he.destWord le)
    (by rw [← val]; exact SeenSize.u64At_lt _ _) (fun _ => he.destByte le)
  have ww : Write s.mem.read (dest m a+8) x t.mem.read := by rw [K.memory,← J.memory];exact w
  rw [← val] at ww
  refine ⟨t,⟨K.self,by rw [K.memory];exact newCode,b.copy.extend he (by decide) (by decide) ww,?_,?_,?_,?_⟩,
    by rw [r,value,val],?_⟩
  all_goals try solve | simp (config := {decide := true}) only [r,regs,b.sel,b.root,b.bits,b.ptr]
  intro _ _ run
  have run := prepend ha J code (enc37 _).1 (enc37 _).2 eq' rfl rfl rfl wr run
  exact prepend ha H b.code (enc34 _).1 (enc34 _).2 eq rfl rfl rfl rd run

def pairLog41 (e : Env) := [(e.base+addr 41,op41),(e.base+addr 45,op45)]

attribute [local irreducible] u64At readLE in
theorem copyWord41 (he : Entry m a) (ha : admitted e m a)
    (b : Moving e m a s 41 16) :
    ∃ t, Moving e m a t 49 24 ∧ t.regs.get .r11 = addr (u64At m (source a 16)) ∧
      Path e m a s t (pairLog41 e) (pairData m a 16) := by
  have H := b.live
  have le : 16+8 ≤ 320 := by decide
  obtain ⟨x,val⟩ : ∃ x, u64At m (source a 16) = x := ⟨_,rfl⟩
  have ptr : s.regs.get .rdx + addr 8 = addr (source a 16) := by rw [b.root,← BitVec.ofNat_add];rfl
  obtain ⟨u,eq⟩ : ∃ u, u = step op41 s := ⟨_,rfl⟩
  obtain ⟨J,value,regs⟩ := read41 H eq _ x ptr (he.sourceInfo (by decide) (by decide)).1
    ((b.copy.read he (by decide) (by decide)).trans val)
  have rd : accessOf op41 s = [⟨false,addr (source a 16),8⟩] := by
    rw [← ptr];simp [accessOf,dataAccesses,operandAccess,op41,readAt,Ea.addr,Ea.offset] <;> rfl
  have code : bytesLoaded (imageBytes a.preset) e.base u.mem := by rw [J.memory];exact b.code
  have out : u.regs.get .r9 + addr 16 = addr (dest m a+16) := by
    rw [regs _ (by decide),b.ptr,← BitVec.ofNat_add]
  have wr : accessOf op45 u = [⟨true,addr (dest m a+16),8⟩] := by
    rw [← out];simp [accessOf,dataAccesses,operandAccess,op45,storeAt,Ea.addr,Ea.offset] <;> rfl
  obtain ⟨t,eq'⟩ : ∃ t, t = step op45 u := ⟨_,rfl⟩
  let buf := u.mem.writeSize .q (addr (dest m a+16)) (addr x)
  have K : At e t 49 buf ∧ t.regs = u.regs := by
    rw [eq',storeStep_r9 _ _ J.live,out,value]
    refine ⟨⟨J.live,?_,rfl,J.regs,J.direction,J.fp⟩,rfl⟩
    rw [Cpu.setRip_rip,J.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  obtain ⟨K,r⟩ := K
  obtain ⟨newCode,w⟩ := writeWord ha code _ x (he.destWord le)
    (by rw [← val]; exact SeenSize.u64At_lt _ _) (fun _ => he.destByte le)
  have ww : Write s.mem.read (dest m a+16) x t.mem.read := by rw [K.memory,← J.memory];exact w
  rw [← val] at ww
  refine ⟨t,⟨K.self,by rw [K.memory];exact newCode,b.copy.extend he (by decide) (by decide) ww,?_,?_,?_,?_⟩,
    by rw [r,value,val],?_⟩
  all_goals try solve | simp (config := {decide := true}) only [r,regs,b.sel,b.root,b.bits,b.ptr]
  intro _ _ run
  have run := prepend ha J code (enc45 _).1 (enc45 _).2 eq' rfl rfl rfl wr run
  exact prepend ha H b.code (enc41 _).1 (enc41 _).2 eq rfl rfl rfl rd run

def pairLog49 (e : Env) := [(e.base+addr 49,op49),(e.base+addr 53,op53)]

attribute [local irreducible] u64At readLE in
theorem copyWord49 (he : Entry m a) (ha : admitted e m a)
    (b : Moving e m a s 49 24) :
    ∃ t, Moving e m a t 57 32 ∧ t.regs.get .r11 = addr (u64At m (source a 24)) ∧
      Path e m a s t (pairLog49 e) (pairData m a 24) := by
  have H := b.live
  have le : 24+8 ≤ 320 := by decide
  obtain ⟨x,val⟩ : ∃ x, u64At m (source a 24) = x := ⟨_,rfl⟩
  have ptr : s.regs.get .rdx + addr 16 = addr (source a 24) := by rw [b.root,← BitVec.ofNat_add];rfl
  obtain ⟨u,eq⟩ : ∃ u, u = step op49 s := ⟨_,rfl⟩
  obtain ⟨J,value,regs⟩ := read49 H eq _ x ptr (he.sourceInfo (by decide) (by decide)).1
    ((b.copy.read he (by decide) (by decide)).trans val)
  have rd : accessOf op49 s = [⟨false,addr (source a 24),8⟩] := by
    rw [← ptr];simp [accessOf,dataAccesses,operandAccess,op49,readAt,Ea.addr,Ea.offset] <;> rfl
  have code : bytesLoaded (imageBytes a.preset) e.base u.mem := by rw [J.memory];exact b.code
  have out : u.regs.get .r9 + addr 24 = addr (dest m a+24) := by
    rw [regs _ (by decide),b.ptr,← BitVec.ofNat_add]
  have wr : accessOf op53 u = [⟨true,addr (dest m a+24),8⟩] := by
    rw [← out];simp [accessOf,dataAccesses,operandAccess,op53,storeAt,Ea.addr,Ea.offset] <;> rfl
  obtain ⟨t,eq'⟩ : ∃ t, t = step op53 u := ⟨_,rfl⟩
  let buf := u.mem.writeSize .q (addr (dest m a+24)) (addr x)
  have K : At e t 57 buf ∧ t.regs = u.regs := by
    rw [eq',storeStep_r9 _ _ J.live,out,value]
    refine ⟨⟨J.live,?_,rfl,J.regs,J.direction,J.fp⟩,rfl⟩
    rw [Cpu.setRip_rip,J.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  obtain ⟨K,r⟩ := K
  obtain ⟨newCode,w⟩ := writeWord ha code _ x (he.destWord le)
    (by rw [← val]; exact SeenSize.u64At_lt _ _) (fun _ => he.destByte le)
  have ww : Write s.mem.read (dest m a+24) x t.mem.read := by rw [K.memory,← J.memory];exact w
  rw [← val] at ww
  refine ⟨t,⟨K.self,by rw [K.memory];exact newCode,b.copy.extend he (by decide) (by decide) ww,?_,?_,?_,?_⟩,
    by rw [r,value,val],?_⟩
  all_goals try solve | simp (config := {decide := true}) only [r,regs,b.sel,b.root,b.bits,b.ptr]
  intro _ _ run
  have run := prepend ha J code (enc53 _).1 (enc53 _).2 eq' rfl rfl rfl wr run
  exact prepend ha H b.code (enc49 _).1 (enc49 _).2 eq rfl rfl rfl rd run

def pairLog57 (e : Env) := [(e.base+addr 57,op57),(e.base+addr 61,op61)]

attribute [local irreducible] u64At readLE in
theorem copyWord57 (he : Entry m a) (ha : admitted e m a)
    (b : Moving e m a s 57 32) :
    ∃ t, Moving e m a t 65 40 ∧ t.regs.get .r11 = addr (u64At m (source a 32)) ∧
      Path e m a s t (pairLog57 e) (pairData m a 32) := by
  have H := b.live
  have le : 32+8 ≤ 320 := by decide
  obtain ⟨x,val⟩ : ∃ x, u64At m (source a 32) = x := ⟨_,rfl⟩
  have ptr : s.regs.get .rdx + addr 24 = addr (source a 32) := by rw [b.root,← BitVec.ofNat_add];rfl
  obtain ⟨u,eq⟩ : ∃ u, u = step op57 s := ⟨_,rfl⟩
  obtain ⟨J,value,regs⟩ := read57 H eq _ x ptr (he.sourceInfo (by decide) (by decide)).1
    ((b.copy.read he (by decide) (by decide)).trans val)
  have rd : accessOf op57 s = [⟨false,addr (source a 32),8⟩] := by
    rw [← ptr];simp [accessOf,dataAccesses,operandAccess,op57,readAt,Ea.addr,Ea.offset] <;> rfl
  have code : bytesLoaded (imageBytes a.preset) e.base u.mem := by rw [J.memory];exact b.code
  have out : u.regs.get .r9 + addr 32 = addr (dest m a+32) := by
    rw [regs _ (by decide),b.ptr,← BitVec.ofNat_add]
  have wr : accessOf op61 u = [⟨true,addr (dest m a+32),8⟩] := by
    rw [← out];simp [accessOf,dataAccesses,operandAccess,op61,storeAt,Ea.addr,Ea.offset] <;> rfl
  obtain ⟨t,eq'⟩ : ∃ t, t = step op61 u := ⟨_,rfl⟩
  let buf := u.mem.writeSize .q (addr (dest m a+32)) (addr x)
  have K : At e t 65 buf ∧ t.regs = u.regs := by
    rw [eq',storeStep_r9 _ _ J.live,out,value]
    refine ⟨⟨J.live,?_,rfl,J.regs,J.direction,J.fp⟩,rfl⟩
    rw [Cpu.setRip_rip,J.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  obtain ⟨K,r⟩ := K
  obtain ⟨newCode,w⟩ := writeWord ha code _ x (he.destWord le)
    (by rw [← val]; exact SeenSize.u64At_lt _ _) (fun _ => he.destByte le)
  have ww : Write s.mem.read (dest m a+32) x t.mem.read := by rw [K.memory,← J.memory];exact w
  rw [← val] at ww
  refine ⟨t,⟨K.self,by rw [K.memory];exact newCode,b.copy.extend he (by decide) (by decide) ww,?_,?_,?_,?_⟩,
    by rw [r,value,val],?_⟩
  all_goals try solve | simp (config := {decide := true}) only [r,regs,b.sel,b.root,b.bits,b.ptr]
  intro _ _ run
  have run := prepend ha J code (enc61 _).1 (enc61 _).2 eq' rfl rfl rfl wr run
  exact prepend ha H b.code (enc57 _).1 (enc57 _).2 eq rfl rfl rfl rd run

def pairLog65 (e : Env) := [(e.base+addr 65,op65),(e.base+addr 69,op69)]

attribute [local irreducible] u64At readLE in
theorem copyWord65 (he : Entry m a) (ha : admitted e m a)
    (b : Moving e m a s 65 40) :
    ∃ t, Moving e m a t 73 48 ∧ t.regs.get .r11 = addr (u64At m (source a 40)) ∧
      Path e m a s t (pairLog65 e) (pairData m a 40) := by
  have H := b.live
  have le : 40+8 ≤ 320 := by decide
  obtain ⟨x,val⟩ : ∃ x, u64At m (source a 40) = x := ⟨_,rfl⟩
  have ptr : s.regs.get .rsi + addr 8 = addr (source a 40) := by rw [b.sel,← BitVec.ofNat_add];rfl
  obtain ⟨u,eq⟩ : ∃ u, u = step op65 s := ⟨_,rfl⟩
  obtain ⟨J,value,regs⟩ := read65 H eq _ x ptr (he.sourceInfo (by decide) (by decide)).1
    ((b.copy.read he (by decide) (by decide)).trans val)
  have rd : accessOf op65 s = [⟨false,addr (source a 40),8⟩] := by
    rw [← ptr];simp [accessOf,dataAccesses,operandAccess,op65,readAt,Ea.addr,Ea.offset] <;> rfl
  have code : bytesLoaded (imageBytes a.preset) e.base u.mem := by rw [J.memory];exact b.code
  have out : u.regs.get .r9 + addr 40 = addr (dest m a+40) := by
    rw [regs _ (by decide),b.ptr,← BitVec.ofNat_add]
  have wr : accessOf op69 u = [⟨true,addr (dest m a+40),8⟩] := by
    rw [← out];simp [accessOf,dataAccesses,operandAccess,op69,storeAt,Ea.addr,Ea.offset] <;> rfl
  obtain ⟨t,eq'⟩ : ∃ t, t = step op69 u := ⟨_,rfl⟩
  let buf := u.mem.writeSize .q (addr (dest m a+40)) (addr x)
  have K : At e t 73 buf ∧ t.regs = u.regs := by
    rw [eq',storeStep_r9 _ _ J.live,out,value]
    refine ⟨⟨J.live,?_,rfl,J.regs,J.direction,J.fp⟩,rfl⟩
    rw [Cpu.setRip_rip,J.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  obtain ⟨K,r⟩ := K
  obtain ⟨newCode,w⟩ := writeWord ha code _ x (he.destWord le)
    (by rw [← val]; exact SeenSize.u64At_lt _ _) (fun _ => he.destByte le)
  have ww : Write s.mem.read (dest m a+40) x t.mem.read := by rw [K.memory,← J.memory];exact w
  rw [← val] at ww
  refine ⟨t,⟨K.self,by rw [K.memory];exact newCode,b.copy.extend he (by decide) (by decide) ww,?_,?_,?_,?_⟩,
    by rw [r,value,val],?_⟩
  all_goals try solve | simp (config := {decide := true}) only [r,regs,b.sel,b.root,b.bits,b.ptr]
  intro _ _ run
  have run := prepend ha J code (enc69 _).1 (enc69 _).2 eq' rfl rfl rfl wr run
  exact prepend ha H b.code (enc65 _).1 (enc65 _).2 eq rfl rfl rfl rd run

def pairLog73 (e : Env) := [(e.base+addr 73,op73),(e.base+addr 77,op77)]

attribute [local irreducible] u64At readLE in
theorem copyWord73 (he : Entry m a) (ha : admitted e m a)
    (b : Moving e m a s 73 48) :
    ∃ t, Moving e m a t 81 56 ∧ t.regs.get .r11 = addr (u64At m (source a 48)) ∧
      Path e m a s t (pairLog73 e) (pairData m a 48) := by
  have H := b.live
  have le : 48+8 ≤ 320 := by decide
  obtain ⟨x,val⟩ : ∃ x, u64At m (source a 48) = x := ⟨_,rfl⟩
  have ptr : s.regs.get .rsi + addr 16 = addr (source a 48) := by rw [b.sel,← BitVec.ofNat_add];rfl
  obtain ⟨u,eq⟩ : ∃ u, u = step op73 s := ⟨_,rfl⟩
  obtain ⟨J,value,regs⟩ := read73 H eq _ x ptr (he.sourceInfo (by decide) (by decide)).1
    ((b.copy.read he (by decide) (by decide)).trans val)
  have rd : accessOf op73 s = [⟨false,addr (source a 48),8⟩] := by
    rw [← ptr];simp [accessOf,dataAccesses,operandAccess,op73,readAt,Ea.addr,Ea.offset] <;> rfl
  have code : bytesLoaded (imageBytes a.preset) e.base u.mem := by rw [J.memory];exact b.code
  have out : u.regs.get .r9 + addr 48 = addr (dest m a+48) := by
    rw [regs _ (by decide),b.ptr,← BitVec.ofNat_add]
  have wr : accessOf op77 u = [⟨true,addr (dest m a+48),8⟩] := by
    rw [← out];simp [accessOf,dataAccesses,operandAccess,op77,storeAt,Ea.addr,Ea.offset] <;> rfl
  obtain ⟨t,eq'⟩ : ∃ t, t = step op77 u := ⟨_,rfl⟩
  let buf := u.mem.writeSize .q (addr (dest m a+48)) (addr x)
  have K : At e t 81 buf ∧ t.regs = u.regs := by
    rw [eq',storeStep_r9 _ _ J.live,out,value]
    refine ⟨⟨J.live,?_,rfl,J.regs,J.direction,J.fp⟩,rfl⟩
    rw [Cpu.setRip_rip,J.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  obtain ⟨K,r⟩ := K
  obtain ⟨newCode,w⟩ := writeWord ha code _ x (he.destWord le)
    (by rw [← val]; exact SeenSize.u64At_lt _ _) (fun _ => he.destByte le)
  have ww : Write s.mem.read (dest m a+48) x t.mem.read := by rw [K.memory,← J.memory];exact w
  rw [← val] at ww
  refine ⟨t,⟨K.self,by rw [K.memory];exact newCode,b.copy.extend he (by decide) (by decide) ww,?_,?_,?_,?_⟩,
    by rw [r,value,val],?_⟩
  all_goals try solve | simp (config := {decide := true}) only [r,regs,b.sel,b.root,b.bits,b.ptr]
  intro _ _ run
  have run := prepend ha J code (enc77 _).1 (enc77 _).2 eq' rfl rfl rfl wr run
  exact prepend ha H b.code (enc73 _).1 (enc73 _).2 eq rfl rfl rfl rd run

def pairLog81 (e : Env) := [(e.base+addr 81,op81),(e.base+addr 85,op85)]

attribute [local irreducible] u64At readLE in
theorem copyWord81 (he : Entry m a) (ha : admitted e m a)
    (b : Moving e m a s 81 56) :
    ∃ t, Moving e m a t 89 64 ∧ t.regs.get .r11 = addr (u64At m (source a 56)) ∧
      Path e m a s t (pairLog81 e) (pairData m a 56) := by
  have H := b.live
  have le : 56+8 ≤ 320 := by decide
  obtain ⟨x,val⟩ : ∃ x, u64At m (source a 56) = x := ⟨_,rfl⟩
  have ptr : s.regs.get .rsi + addr 24 = addr (source a 56) := by rw [b.sel,← BitVec.ofNat_add];rfl
  obtain ⟨u,eq⟩ : ∃ u, u = step op81 s := ⟨_,rfl⟩
  obtain ⟨J,value,regs⟩ := read81 H eq _ x ptr (he.sourceInfo (by decide) (by decide)).1
    ((b.copy.read he (by decide) (by decide)).trans val)
  have rd : accessOf op81 s = [⟨false,addr (source a 56),8⟩] := by
    rw [← ptr];simp [accessOf,dataAccesses,operandAccess,op81,readAt,Ea.addr,Ea.offset] <;> rfl
  have code : bytesLoaded (imageBytes a.preset) e.base u.mem := by rw [J.memory];exact b.code
  have out : u.regs.get .r9 + addr 56 = addr (dest m a+56) := by
    rw [regs _ (by decide),b.ptr,← BitVec.ofNat_add]
  have wr : accessOf op85 u = [⟨true,addr (dest m a+56),8⟩] := by
    rw [← out];simp [accessOf,dataAccesses,operandAccess,op85,storeAt,Ea.addr,Ea.offset] <;> rfl
  obtain ⟨t,eq'⟩ : ∃ t, t = step op85 u := ⟨_,rfl⟩
  let buf := u.mem.writeSize .q (addr (dest m a+56)) (addr x)
  have K : At e t 89 buf ∧ t.regs = u.regs := by
    rw [eq',storeStep_r9 _ _ J.live,out,value]
    refine ⟨⟨J.live,?_,rfl,J.regs,J.direction,J.fp⟩,rfl⟩
    rw [Cpu.setRip_rip,J.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  obtain ⟨K,r⟩ := K
  obtain ⟨newCode,w⟩ := writeWord ha code _ x (he.destWord le)
    (by rw [← val]; exact SeenSize.u64At_lt _ _) (fun _ => he.destByte le)
  have ww : Write s.mem.read (dest m a+56) x t.mem.read := by rw [K.memory,← J.memory];exact w
  rw [← val] at ww
  refine ⟨t,⟨K.self,by rw [K.memory];exact newCode,b.copy.extend he (by decide) (by decide) ww,?_,?_,?_,?_⟩,
    by rw [r,value,val],?_⟩
  all_goals try solve | simp (config := {decide := true}) only [r,regs,b.sel,b.root,b.bits,b.ptr]
  intro _ _ run
  have run := prepend ha J code (enc85 _).1 (enc85 _).2 eq' rfl rfl rfl wr run
  exact prepend ha H b.code (enc81 _).1 (enc81 _).2 eq rfl rfl rfl rd run

def copyLog (e : Env) :=
  pairLog28 e ++
  pairLog34 e ++
  pairLog41 e ++
  pairLog49 e ++
  pairLog57 e ++
  pairLog65 e ++
  pairLog73 e ++
  pairLog81 e
def copyData (m : Memory) (a : Args) :=
  pairData m a 0 ++
  pairData m a 8 ++
  pairData m a 16 ++
  pairData m a 24 ++
  pairData m a 32 ++
  pairData m a 40 ++
  pairData m a 48 ++
  pairData m a 56

theorem copyAll (he : Entry m a) (ha : admitted e m a) (b0 : Moving e m a s 28 0) :
    ∃ t, Moving e m a t 89 64 ∧ t.regs.get .r11 = addr (u64At m (a.selector+24)) ∧
      Path e m a s t (copyLog e) (copyData m a) := by
  obtain ⟨s1,b1,_,f0⟩ := copyWord28 he ha b0
  obtain ⟨s2,b2,_,f1⟩ := copyWord34 he ha b1
  obtain ⟨s3,b3,_,f2⟩ := copyWord41 he ha b2
  obtain ⟨s4,b4,_,f3⟩ := copyWord49 he ha b3
  obtain ⟨s5,b5,_,f4⟩ := copyWord57 he ha b4
  obtain ⟨s6,b6,_,f5⟩ := copyWord65 he ha b5
  obtain ⟨s7,b7,_,f6⟩ := copyWord73 he ha b6
  obtain ⟨s8,b8,v,f7⟩ := copyWord81 he ha b7
  exact ⟨s8,b8,v,fun _ _ walk => f0 _ _ (f1 _ _ (f2 _ _ (f3 _ _ (f4 _ _ (f5 _ _ (f6 _ _ (f7 _ _ (walk))))))))⟩

end Lantern.X86_64.SeenAddBits
