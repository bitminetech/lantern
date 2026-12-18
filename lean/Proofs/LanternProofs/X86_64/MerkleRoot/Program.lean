import LanternProofs.X86_64.lantern_sr_hash.Equal
import LanternProofs.MerkleRoot
import LanternModels.X86_64.lantern_merkle_rootImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.MerkleRoot

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.MerkleRoot
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.X86_64.lantern_sha256_at (shaOffset shaAddress callDisp linkedBytes)
open Lantern.Proofs.X86_64.CryptoCall (fetchWithSha)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


abbrev stepBound (_ : Memory) (a : Args) := 100 + (100 + Crypto.X86_64.callSteps 64)*(a.count+1)
abbrev Log := List (Val × Instr)
abbrev origin (e : Env) := e.base + 624#64
/-- CALL from +216 to the pair hash at -624. -/
def imageBytes : ByteArray :=
  ⟨(((lantern_merkle_root.bytes0.data.set! 217 0xb3).set! 218 0xfc).set! 219 0xff).set! 220 0xff⟩

abbrev i0 : Instr := ⟨.push .q (.reg .rbx),1⟩
abbrev i1 : Instr := ⟨.push .q (.reg .rbp),1⟩
abbrev i2 : Instr := ⟨.push .q (.reg .r12),2⟩
abbrev i4 : Instr := ⟨.push .q (.reg .r13),2⟩
abbrev i6 : Instr := ⟨.push .q (.reg .r14),2⟩
abbrev i8 : Instr := ⟨.push .q (.reg .r15),2⟩
abbrev i10 : Instr := ⟨.bin .sub .q (.reg .rsp) (.imm 200),7⟩
abbrev i17 : Instr := ⟨.lea .q .rbx { base := some .rdi, disp := 8 },4⟩
abbrev i21 : Instr := ⟨.mov .q (.reg .rbp) (.mem { base := some .rdx }),3⟩
abbrev i24 : Instr := ⟨.mov .q (.reg .r12) (.mem { base := some .rdi }),3⟩
abbrev i27 : Instr := ⟨.mov .q (.reg .r13) (.reg .rsi),3⟩
abbrev i30 : Instr := ⟨.mov .q (.reg .r14) (.reg .rcx),3⟩
abbrev i33 : Instr := ⟨.mov .q (.reg .r15) (.reg .rsi),3⟩
abbrev i36 : Instr := ⟨.mov .q (.mem { base := some .rsp, disp := 160 }) (.reg .r12),8⟩
abbrev i44 : Instr := ⟨.mov .q (.mem { base := some .rsp, disp := 168 }) (.imm 0),12⟩
abbrev i56 : Instr := ⟨.mov .q (.mem { base := some .rsp, disp := 176 }) (.imm 0),12⟩
abbrev i68 : Instr := ⟨.mov .q (.mem { base := some .rsp, disp := 184 }) (.imm 0),12⟩
abbrev i80 : Instr := ⟨.mov .q (.reg .rdi) (.reg .r15),3⟩
abbrev i83 : Instr := ⟨.lea .q .rsi { base := some .rsp, disp := 160 },8⟩
abbrev i91 : Instr := ⟨.bin .test .q (.reg .rbp) (.reg .rbp),3⟩
abbrev i94 : Instr := ⟨.jcc .e 18,2⟩
abbrev i96 : Instr := ⟨.mov .q (.reg .rsi) (.reg .r13),3⟩
abbrev i99 : Instr := ⟨.bin .test .q (.reg .r12) (.imm 1),7⟩
abbrev i106 : Instr := ⟨.jcc .e 6,2⟩
abbrev i108 : Instr := ⟨.mov .q (.reg .rdi) (.reg .rbx),3⟩
abbrev i111 : Instr := ⟨.mov .q (.reg .rsi) (.reg .r15),3⟩
abbrev i114 : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rdi }),3⟩
abbrev i117 : Instr := ⟨.mov .q (.mem { base := some .rsp, disp := 56 }) (.reg .rax),5⟩
abbrev i122 : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rsi }),3⟩
abbrev i125 : Instr := ⟨.mov .q (.mem { base := some .rsp, disp := 88 }) (.reg .rax),5⟩
abbrev i130 : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rdi, disp := 8 }),4⟩
abbrev i134 : Instr := ⟨.mov .q (.mem { base := some .rsp, disp := 64 }) (.reg .rax),5⟩
abbrev i139 : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rsi, disp := 8 }),4⟩
abbrev i143 : Instr := ⟨.mov .q (.mem { base := some .rsp, disp := 96 }) (.reg .rax),5⟩
abbrev i148 : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rdi, disp := 16 }),4⟩
abbrev i152 : Instr := ⟨.mov .q (.mem { base := some .rsp, disp := 72 }) (.reg .rax),5⟩
abbrev i157 : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rsi, disp := 16 }),4⟩
abbrev i161 : Instr := ⟨.mov .q (.mem { base := some .rsp, disp := 104 }) (.reg .rax),5⟩
abbrev i166 : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rdi, disp := 24 }),4⟩
abbrev i170 : Instr := ⟨.mov .q (.mem { base := some .rsp, disp := 80 }) (.reg .rax),5⟩
abbrev i175 : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rsi, disp := 24 }),4⟩
abbrev i179 : Instr := ⟨.mov .q (.mem { base := some .rsp, disp := 112 }) (.reg .rax),5⟩
abbrev i184 : Instr := ⟨.mov .q (.mem { base := some .rsp, disp := 120 }) (.imm 64),9⟩
abbrev i193 : Instr := ⟨.lea .q .rdi { base := some .rsp, disp := 56 },5⟩
abbrev i198 : Instr := ⟨.lea .q .rsi { base := some .rsp, disp := 120 },5⟩
abbrev i203 : Instr := ⟨.lea .q .rdx { base := some .rsp, disp := 32 },5⟩
abbrev i208 : Instr := ⟨.lea .q .rcx { base := some .rsp, disp := 128 },8⟩
abbrev i216 : Instr := ⟨.call (.rel (-845)),5⟩
abbrev i221 : Instr := ⟨.lea .q .r15 { base := some .rsp, disp := 128 },8⟩
abbrev i229 : Instr := ⟨.bin .test .q (.reg .rbp) (.reg .rbp),3⟩
abbrev i232 : Instr := ⟨.jcc .e 19,2⟩
abbrev i234 : Instr := ⟨.bin .add .q (.reg .rbx) (.imm 32),4⟩
abbrev i238 : Instr := ⟨.bin .add .q (.reg .r13) (.imm 32),4⟩
abbrev i242 : Instr := ⟨.shift .shr .q (.reg .r12) (.imm8 1),3⟩
abbrev i245 : Instr := ⟨.un .dec .q (.reg .rbp),3⟩
abbrev i248 : Instr := ⟨.jmp (.rel (-173)),5⟩
abbrev i253 : Instr := ⟨.mov .q (.reg .rdx) (.mem { base := some .r15 }),3⟩
abbrev i256 : Instr := ⟨.mov .q (.mem { base := some .r14 }) (.reg .rdx),3⟩
abbrev i259 : Instr := ⟨.mov .q (.reg .rdx) (.mem { base := some .r15, disp := 8 }),4⟩
abbrev i263 : Instr := ⟨.mov .q (.mem { base := some .r14, disp := 8 }) (.reg .rdx),4⟩
abbrev i267 : Instr := ⟨.mov .q (.reg .rdx) (.mem { base := some .r15, disp := 16 }),4⟩
abbrev i271 : Instr := ⟨.mov .q (.mem { base := some .r14, disp := 16 }) (.reg .rdx),4⟩
abbrev i275 : Instr := ⟨.mov .q (.reg .rdx) (.mem { base := some .r15, disp := 24 }),4⟩
abbrev i279 : Instr := ⟨.mov .q (.mem { base := some .r14, disp := 24 }) (.reg .rdx),4⟩
abbrev i283 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩
abbrev i285 : Instr := ⟨.bin .add .q (.reg .rsp) (.imm 200),7⟩
abbrev i292 : Instr := ⟨.pop .q (.reg .r15),2⟩
abbrev i294 : Instr := ⟨.pop .q (.reg .r14),2⟩
abbrev i296 : Instr := ⟨.pop .q (.reg .r13),2⟩
abbrev i298 : Instr := ⟨.pop .q (.reg .r12),2⟩
abbrev i300 : Instr := ⟨.pop .q (.reg .rbp),1⟩
abbrev i301 : Instr := ⟨.pop .q (.reg .rbx),1⟩
abbrev i302 : Instr := ⟨.ret,1⟩

def program : List (Nat × Instr × List UInt8) :=
  [(0,i0,[0x53]),
   (1,i1,[0x55]),
   (2,i2,[0x41, 0x54]),
   (4,i4,[0x41, 0x55]),
   (6,i6,[0x41, 0x56]),
   (8,i8,[0x41, 0x57]),
   (10,i10,[0x48, 0x81, 0xec, 0xc8, 0x00, 0x00, 0x00]),
   (17,i17,[0x48, 0x8d, 0x5f, 0x08]),
   (21,i21,[0x48, 0x8b, 0x2a]),
   (24,i24,[0x4c, 0x8b, 0x27]),
   (27,i27,[0x49, 0x89, 0xf5]),
   (30,i30,[0x49, 0x89, 0xce]),
   (33,i33,[0x49, 0x89, 0xf7]),
   (36,i36,[0x4c, 0x89, 0xa4, 0x24, 0xa0, 0x00, 0x00, 0x00]),
   (44,i44,[0x48, 0xc7, 0x84, 0x24, 0xa8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]),
   (56,i56,[0x48, 0xc7, 0x84, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]),
   (68,i68,[0x48, 0xc7, 0x84, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]),
   (80,i80,[0x4c, 0x89, 0xff]),
   (83,i83,[0x48, 0x8d, 0xb4, 0x24, 0xa0, 0x00, 0x00, 0x00]),
   (91,i91,[0x48, 0x85, 0xed]),
   (94,i94,[0x74, 0x12]),
   (96,i96,[0x4c, 0x89, 0xee]),
   (99,i99,[0x49, 0xf7, 0xc4, 0x01, 0x00, 0x00, 0x00]),
   (106,i106,[0x74, 0x06]),
   (108,i108,[0x48, 0x89, 0xdf]),
   (111,i111,[0x4c, 0x89, 0xfe]),
   (114,i114,[0x48, 0x8b, 0x07]),
   (117,i117,[0x48, 0x89, 0x44, 0x24, 0x38]),
   (122,i122,[0x48, 0x8b, 0x06]),
   (125,i125,[0x48, 0x89, 0x44, 0x24, 0x58]),
   (130,i130,[0x48, 0x8b, 0x47, 0x08]),
   (134,i134,[0x48, 0x89, 0x44, 0x24, 0x40]),
   (139,i139,[0x48, 0x8b, 0x46, 0x08]),
   (143,i143,[0x48, 0x89, 0x44, 0x24, 0x60]),
   (148,i148,[0x48, 0x8b, 0x47, 0x10]),
   (152,i152,[0x48, 0x89, 0x44, 0x24, 0x48]),
   (157,i157,[0x48, 0x8b, 0x46, 0x10]),
   (161,i161,[0x48, 0x89, 0x44, 0x24, 0x68]),
   (166,i166,[0x48, 0x8b, 0x47, 0x18]),
   (170,i170,[0x48, 0x89, 0x44, 0x24, 0x50]),
   (175,i175,[0x48, 0x8b, 0x46, 0x18]),
   (179,i179,[0x48, 0x89, 0x44, 0x24, 0x70]),
   (184,i184,[0x48, 0xc7, 0x44, 0x24, 0x78, 0x40, 0x00, 0x00, 0x00]),
   (193,i193,[0x48, 0x8d, 0x7c, 0x24, 0x38]),
   (198,i198,[0x48, 0x8d, 0x74, 0x24, 0x78]),
   (203,i203,[0x48, 0x8d, 0x54, 0x24, 0x20]),
   (208,i208,[0x48, 0x8d, 0x8c, 0x24, 0x80, 0x00, 0x00, 0x00]),
   (216,i216,[0xe8, 0xb3, 0xfc, 0xff, 0xff]),
   (221,i221,[0x4c, 0x8d, 0xbc, 0x24, 0x80, 0x00, 0x00, 0x00]),
   (229,i229,[0x48, 0x85, 0xed]),
   (232,i232,[0x74, 0x13]),
   (234,i234,[0x48, 0x83, 0xc3, 0x20]),
   (238,i238,[0x49, 0x83, 0xc5, 0x20]),
   (242,i242,[0x49, 0xd1, 0xec]),
   (245,i245,[0x48, 0xff, 0xcd]),
   (248,i248,[0xe9, 0x53, 0xff, 0xff, 0xff]),
   (253,i253,[0x49, 0x8b, 0x17]),
   (256,i256,[0x49, 0x89, 0x16]),
   (259,i259,[0x49, 0x8b, 0x57, 0x08]),
   (263,i263,[0x49, 0x89, 0x56, 0x08]),
   (267,i267,[0x49, 0x8b, 0x57, 0x10]),
   (271,i271,[0x49, 0x89, 0x56, 0x10]),
   (275,i275,[0x49, 0x8b, 0x57, 0x18]),
   (279,i279,[0x49, 0x89, 0x56, 0x18]),
   (283,i283,[0x31, 0xc0]),
   (285,i285,[0x48, 0x81, 0xc4, 0xc8, 0x00, 0x00, 0x00]),
   (292,i292,[0x41, 0x5f]),
   (294,i294,[0x41, 0x5e]),
   (296,i296,[0x41, 0x5d]),
   (298,i298,[0x41, 0x5c]),
   (300,i300,[0x5d]),
   (301,i301,[0x5b]),
   (302,i302,[0xc3])]
theorem encodingMatches : program.flatMap (·.2.2) = imageBytes.data.toList := by decide
def instrAt (offset : Nat) : Option Instr :=
  (program.find? (·.1 == offset)).map (·.2.1)
theorem bodySize : imageBytes.size = 303 := by decide

abbrev shaOps := Lantern.Proofs.X86_64.lantern_sha256_at.instrAt
def tailFetch (e : Env) := fetchWithSha
  (fetchAt (linkedBytes (callDisp e)) (shaOps (callDisp e)) e.base) (shaAddress e)
def tailLoaded (e : Env) (mem : Mem) :=
  bytesLoaded (linkedBytes (callDisp e)) e.base mem ∧ Crypto.X86_64.ImageLoaded (shaAddress e) mem
def tailEnv (e : Env) (s : Cpu) : Env :=
  { e with cpu := s, entryOffset := 0, bound := 528, fetch := tailFetch e, loaded := tailLoaded e }
def fetch (e : Env) (s : Cpu) :=
  (tailFetch e s).or (fetchAt imageBytes instrAt (origin e) s)
structure Image (e : Env) : Prop where
  offset : e.entryOffset = 624
  space : 927 ≤ shaOffset e
  tail : Lantern.Proofs.X86_64.lantern_sha256_at.HasImage (tailEnv e e.cpu)
  name : e.calleeName e.base = "lantern_sr_hash"
  fetchEq : e.fetch = fetch e
  loaded : e.loaded = fun mem => bytesLoaded imageBytes (origin e) mem ∧ tailLoaded e mem

def machine : Lantern.Contract.Machine Args :=
  { Lantern.Proofs.X86_64.Contract.machine spec argsList Image with
    returned := fun e f => Returned e f ∧ Crypto.X86_64.platformState f = Crypto.X86_64.platformState e.cpu }
abbrev admitted (e : Env) (m : Memory) (a : Args) :=
  Image e ∧ Admissible (argsList a) (Readable a) (Writable a) e m ∧ e.bound = 784

theorem Image.placed (h : Image e) : e.base.toNat + e.textSize ≤ 2^64 := h.tail.2.2.1
theorem initial (ha : admitted e m a) : bytesLoaded imageBytes (origin e) e.cpu.mem ∧ tailLoaded e e.cpu.mem :=
  by have h := ha.2.1.loaded;rw [ha.1.loaded] at h;exact h

theorem liftRun {l : Log} (h : Image e) (r : Run (tailFetch e) s l t) : Run e.fetch s l t := by
  induction r with
  | nil => exact .nil _
  | step live ok _ ih =>
    exact .step live (by rw [h.fetchEq,fetch,ok];rfl) ih

private theorem shaOps_lt {disp : Val} {n : Nat} {i : Instr} (h : shaOps disp n = some i) :
    70 ≤ n → False := by
  intro hge
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hge
  simp [shaOps,Lantern.Proofs.X86_64.lantern_sha256_at.Linked.instrAt] at h

private theorem fetchAt_localOnly (disp : Val) (base : Val) (s : Cpu)
    (h : 70 ≤ (s.rip - base).toNat) :
    fetchAt (linkedBytes disp) (shaOps disp) base s = none := by
  unfold fetchAt
  dsimp only
  cases hi : shaOps disp (s.rip - base).toNat with
  | none => rfl
  | some ins => exact absurd hi (fun h' => shaOps_lt h' h)


theorem absent (h : Image e) (pc : s.rip = origin e + addr i) (bound : i < 303) :
    tailFetch e s = none := by
  have x := h.space
  have y := h.placed
  have z : shaOffset e + 1200 = e.textSize := by unfold shaOffset at *;omega
  have gap : (s.rip - e.base).toNat = 624+i := by
    rw [pc,origin,BitVec.add_assoc,BitVec.add_comm e.base,BitVec.add_sub_cancel,
      show (624#64 : Val) = addr 624 from rfl,← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have far : ¬(s.rip - shaAddress e).toNat < Crypto.X86_64.codeEnd := by
    have cancel (x y z : Val) : x + y - (x+z) = y-z := by bv_omega
    rw [pc,origin,BitVec.add_assoc,shaAddress,cancel,
      show (624#64 : Val) = addr 624 from rfl,← BitVec.ofNat_add,BitVec.toNat_sub,
      BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : 624+i < 2^64),
      Nat.mod_eq_of_lt (by omega : shaOffset e < 2^64),Nat.mod_eq_of_lt (by omega)]
    unfold Crypto.X86_64.codeEnd
    omega
  have away : Crypto.X86_64.fetch (shaAddress e) s = none := by
    simp only [Crypto.X86_64.fetch,guard,far,ite_false]
    rfl
  rw [tailFetch,fetchWithSha,fetchAt_localOnly _ _ _ (by omega),away];rfl

theorem getOp (h : Image e) (load : bytesLoaded imageBytes (origin e) s.mem)
    {op : Instr} (pc : s.rip = origin e + addr i) (code : instrAt i = some op)
    (bound : i < 303 ∧ i + op.len ≤ 303) : e.fetch s = some op := by
  rw [h.fetchEq,fetch,absent h pc bound.1]
  exact fetchAt_of_loaded _ _ _ _ i op load pc code (by rw [bodySize];exact bound.2) (by omega)

end Lantern.X86_64.MerkleRoot
