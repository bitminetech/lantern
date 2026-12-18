import LanternProofs.X86_64.lantern_sr_hash.Equal
import LanternProofs.MerkleBranch
import LanternModels.X86_64.lantern_is_valid_merkle_branchImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.MerkleBranch

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.MerkleBranch
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.X86_64.lantern_sha256_at (shaOffset shaAddress callDisp linkedBytes)
open Lantern.Proofs.X86_64.CryptoCall (fetchWithSha)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


abbrev stepBound (_ : Memory) (a : Args) := 100 + (100 + Crypto.X86_64.callSteps 64)*a.count
abbrev Log := List (Val × Instr)
abbrev origin (e : Env) := e.base + 320#64
/-- CALL from +167 to the pair hash at -320. -/
def imageBytes : ByteArray :=
  ⟨(((lantern_is_valid_merkle_branch.bytes0.data.set! 168 0x14).set! 169 0xfe).set! 170 0xff).set! 171 0xff⟩

abbrev i0 : Instr := ⟨.push .q (.reg .rbx),1⟩
abbrev i1 : Instr := ⟨.push .q (.reg .rbp),1⟩
abbrev i2 : Instr := ⟨.push .q (.reg .r12),2⟩
abbrev i4 : Instr := ⟨.push .q (.reg .r13),2⟩
abbrev i6 : Instr := ⟨.push .q (.reg .r14),2⟩
abbrev i8 : Instr := ⟨.push .q (.reg .r15),2⟩
abbrev i10 : Instr := ⟨.bin .sub .q (.reg .rsp) (.imm 168),7⟩
abbrev i17 : Instr := ⟨.mov .q (.reg .rbx) (.reg .rsi),3⟩
abbrev i20 : Instr := ⟨.mov .q (.reg .rbp) (.mem { base := some .rdx }),3⟩
abbrev i23 : Instr := ⟨.mov .q (.reg .r12) (.mem { base := some .rcx }),3⟩
abbrev i26 : Instr := ⟨.mov .q (.reg .r13) (.reg .r8),3⟩
abbrev i29 : Instr := ⟨.mov .q (.reg .r14) (.reg .r9),3⟩
abbrev i32 : Instr := ⟨.mov .q (.reg .r15) (.reg .rdi),3⟩
abbrev i35 : Instr := ⟨.bin .test .q (.reg .rbp) (.reg .rbp),3⟩
abbrev i38 : Instr := ⟨.jcc .e 151,6⟩
abbrev i44 : Instr := ⟨.mov .q (.reg .rdi) (.reg .r15),3⟩
abbrev i47 : Instr := ⟨.mov .q (.reg .rsi) (.reg .rbx),3⟩
abbrev i50 : Instr := ⟨.bin .test .q (.reg .r12) (.imm 1),7⟩
abbrev i57 : Instr := ⟨.jcc .e 6,2⟩
abbrev i59 : Instr := ⟨.mov .q (.reg .rdi) (.reg .rbx),3⟩
abbrev i62 : Instr := ⟨.mov .q (.reg .rsi) (.reg .r15),3⟩
abbrev i65 : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rdi }),3⟩
abbrev i68 : Instr := ⟨.mov .q (.mem { base := some .rsp, disp := 56 }) (.reg .rax),5⟩
abbrev i73 : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rsi }),3⟩
abbrev i76 : Instr := ⟨.mov .q (.mem { base := some .rsp, disp := 88 }) (.reg .rax),5⟩
abbrev i81 : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rdi, disp := 8 }),4⟩
abbrev i85 : Instr := ⟨.mov .q (.mem { base := some .rsp, disp := 64 }) (.reg .rax),5⟩
abbrev i90 : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rsi, disp := 8 }),4⟩
abbrev i94 : Instr := ⟨.mov .q (.mem { base := some .rsp, disp := 96 }) (.reg .rax),5⟩
abbrev i99 : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rdi, disp := 16 }),4⟩
abbrev i103 : Instr := ⟨.mov .q (.mem { base := some .rsp, disp := 72 }) (.reg .rax),5⟩
abbrev i108 : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rsi, disp := 16 }),4⟩
abbrev i112 : Instr := ⟨.mov .q (.mem { base := some .rsp, disp := 104 }) (.reg .rax),5⟩
abbrev i117 : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rdi, disp := 24 }),4⟩
abbrev i121 : Instr := ⟨.mov .q (.mem { base := some .rsp, disp := 80 }) (.reg .rax),5⟩
abbrev i126 : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rsi, disp := 24 }),4⟩
abbrev i130 : Instr := ⟨.mov .q (.mem { base := some .rsp, disp := 112 }) (.reg .rax),5⟩
abbrev i135 : Instr := ⟨.mov .q (.mem { base := some .rsp, disp := 120 }) (.imm 64),9⟩
abbrev i144 : Instr := ⟨.lea .q .rdi { base := some .rsp, disp := 56 },5⟩
abbrev i149 : Instr := ⟨.lea .q .rsi { base := some .rsp, disp := 120 },5⟩
abbrev i154 : Instr := ⟨.lea .q .rdx { base := some .rsp, disp := 32 },5⟩
abbrev i159 : Instr := ⟨.lea .q .rcx { base := some .rsp, disp := 128 },8⟩
abbrev i167 : Instr := ⟨.call (.rel (-492)),5⟩
abbrev i172 : Instr := ⟨.lea .q .r15 { base := some .rsp, disp := 128 },8⟩
abbrev i180 : Instr := ⟨.bin .add .q (.reg .rbx) (.imm 32),4⟩
abbrev i184 : Instr := ⟨.shift .shr .q (.reg .r12) (.imm8 1),3⟩
abbrev i187 : Instr := ⟨.un .dec .q (.reg .rbp),3⟩
abbrev i190 : Instr := ⟨.jmp (.rel (-160)),5⟩
abbrev i195 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩
abbrev i197 : Instr := ⟨.mov .q (.reg .rdx) (.mem { base := some .r15 }),3⟩
abbrev i200 : Instr := ⟨.mov .q (.reg .rcx) (.mem { base := some .r13 }),4⟩
abbrev i204 : Instr := ⟨.bin .xor .q (.reg .rdx) (.reg .rcx),3⟩
abbrev i207 : Instr := ⟨.bin .or .q (.reg .rax) (.reg .rdx),3⟩
abbrev i210 : Instr := ⟨.mov .q (.reg .rdx) (.mem { base := some .r15, disp := 8 }),4⟩
abbrev i214 : Instr := ⟨.mov .q (.reg .rcx) (.mem { base := some .r13, disp := 8 }),4⟩
abbrev i218 : Instr := ⟨.bin .xor .q (.reg .rdx) (.reg .rcx),3⟩
abbrev i221 : Instr := ⟨.bin .or .q (.reg .rax) (.reg .rdx),3⟩
abbrev i224 : Instr := ⟨.mov .q (.reg .rdx) (.mem { base := some .r15, disp := 16 }),4⟩
abbrev i228 : Instr := ⟨.mov .q (.reg .rcx) (.mem { base := some .r13, disp := 16 }),4⟩
abbrev i232 : Instr := ⟨.bin .xor .q (.reg .rdx) (.reg .rcx),3⟩
abbrev i235 : Instr := ⟨.bin .or .q (.reg .rax) (.reg .rdx),3⟩
abbrev i238 : Instr := ⟨.mov .q (.reg .rdx) (.mem { base := some .r15, disp := 24 }),4⟩
abbrev i242 : Instr := ⟨.mov .q (.reg .rcx) (.mem { base := some .r13, disp := 24 }),4⟩
abbrev i246 : Instr := ⟨.bin .xor .q (.reg .rdx) (.reg .rcx),3⟩
abbrev i249 : Instr := ⟨.bin .or .q (.reg .rax) (.reg .rdx),3⟩
abbrev i252 : Instr := ⟨.mov .d (.reg .rcx) (.imm 0),5⟩
abbrev i257 : Instr := ⟨.mov .d (.reg .rdx) (.imm 1),5⟩
abbrev i262 : Instr := ⟨.cmov .e .q .rcx (.reg .rdx),4⟩
abbrev i266 : Instr := ⟨.mov .q (.mem { base := some .r14 }) (.reg .rcx),3⟩
abbrev i269 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩
abbrev i271 : Instr := ⟨.bin .add .q (.reg .rsp) (.imm 168),7⟩
abbrev i278 : Instr := ⟨.pop .q (.reg .r15),2⟩
abbrev i280 : Instr := ⟨.pop .q (.reg .r14),2⟩
abbrev i282 : Instr := ⟨.pop .q (.reg .r13),2⟩
abbrev i284 : Instr := ⟨.pop .q (.reg .r12),2⟩
abbrev i286 : Instr := ⟨.pop .q (.reg .rbp),1⟩
abbrev i287 : Instr := ⟨.pop .q (.reg .rbx),1⟩
abbrev i288 : Instr := ⟨.ret,1⟩

def program : List (Nat × Instr × List UInt8) :=
  [(0,i0,[0x53]),
   (1,i1,[0x55]),
   (2,i2,[0x41, 0x54]),
   (4,i4,[0x41, 0x55]),
   (6,i6,[0x41, 0x56]),
   (8,i8,[0x41, 0x57]),
   (10,i10,[0x48, 0x81, 0xec, 0xa8, 0x00, 0x00, 0x00]),
   (17,i17,[0x48, 0x89, 0xf3]),
   (20,i20,[0x48, 0x8b, 0x2a]),
   (23,i23,[0x4c, 0x8b, 0x21]),
   (26,i26,[0x4d, 0x89, 0xc5]),
   (29,i29,[0x4d, 0x89, 0xce]),
   (32,i32,[0x49, 0x89, 0xff]),
   (35,i35,[0x48, 0x85, 0xed]),
   (38,i38,[0x0f, 0x84, 0x97, 0x00, 0x00, 0x00]),
   (44,i44,[0x4c, 0x89, 0xff]),
   (47,i47,[0x48, 0x89, 0xde]),
   (50,i50,[0x49, 0xf7, 0xc4, 0x01, 0x00, 0x00, 0x00]),
   (57,i57,[0x74, 0x06]),
   (59,i59,[0x48, 0x89, 0xdf]),
   (62,i62,[0x4c, 0x89, 0xfe]),
   (65,i65,[0x48, 0x8b, 0x07]),
   (68,i68,[0x48, 0x89, 0x44, 0x24, 0x38]),
   (73,i73,[0x48, 0x8b, 0x06]),
   (76,i76,[0x48, 0x89, 0x44, 0x24, 0x58]),
   (81,i81,[0x48, 0x8b, 0x47, 0x08]),
   (85,i85,[0x48, 0x89, 0x44, 0x24, 0x40]),
   (90,i90,[0x48, 0x8b, 0x46, 0x08]),
   (94,i94,[0x48, 0x89, 0x44, 0x24, 0x60]),
   (99,i99,[0x48, 0x8b, 0x47, 0x10]),
   (103,i103,[0x48, 0x89, 0x44, 0x24, 0x48]),
   (108,i108,[0x48, 0x8b, 0x46, 0x10]),
   (112,i112,[0x48, 0x89, 0x44, 0x24, 0x68]),
   (117,i117,[0x48, 0x8b, 0x47, 0x18]),
   (121,i121,[0x48, 0x89, 0x44, 0x24, 0x50]),
   (126,i126,[0x48, 0x8b, 0x46, 0x18]),
   (130,i130,[0x48, 0x89, 0x44, 0x24, 0x70]),
   (135,i135,[0x48, 0xc7, 0x44, 0x24, 0x78, 0x40, 0x00, 0x00, 0x00]),
   (144,i144,[0x48, 0x8d, 0x7c, 0x24, 0x38]),
   (149,i149,[0x48, 0x8d, 0x74, 0x24, 0x78]),
   (154,i154,[0x48, 0x8d, 0x54, 0x24, 0x20]),
   (159,i159,[0x48, 0x8d, 0x8c, 0x24, 0x80, 0x00, 0x00, 0x00]),
   (167,i167,[0xe8, 0x14, 0xfe, 0xff, 0xff]),
   (172,i172,[0x4c, 0x8d, 0xbc, 0x24, 0x80, 0x00, 0x00, 0x00]),
   (180,i180,[0x48, 0x83, 0xc3, 0x20]),
   (184,i184,[0x49, 0xd1, 0xec]),
   (187,i187,[0x48, 0xff, 0xcd]),
   (190,i190,[0xe9, 0x60, 0xff, 0xff, 0xff]),
   (195,i195,[0x31, 0xc0]),
   (197,i197,[0x49, 0x8b, 0x17]),
   (200,i200,[0x49, 0x8b, 0x4d, 0x00]),
   (204,i204,[0x48, 0x31, 0xca]),
   (207,i207,[0x48, 0x09, 0xd0]),
   (210,i210,[0x49, 0x8b, 0x57, 0x08]),
   (214,i214,[0x49, 0x8b, 0x4d, 0x08]),
   (218,i218,[0x48, 0x31, 0xca]),
   (221,i221,[0x48, 0x09, 0xd0]),
   (224,i224,[0x49, 0x8b, 0x57, 0x10]),
   (228,i228,[0x49, 0x8b, 0x4d, 0x10]),
   (232,i232,[0x48, 0x31, 0xca]),
   (235,i235,[0x48, 0x09, 0xd0]),
   (238,i238,[0x49, 0x8b, 0x57, 0x18]),
   (242,i242,[0x49, 0x8b, 0x4d, 0x18]),
   (246,i246,[0x48, 0x31, 0xca]),
   (249,i249,[0x48, 0x09, 0xd0]),
   (252,i252,[0xb9, 0x00, 0x00, 0x00, 0x00]),
   (257,i257,[0xba, 0x01, 0x00, 0x00, 0x00]),
   (262,i262,[0x48, 0x0f, 0x44, 0xca]),
   (266,i266,[0x49, 0x89, 0x0e]),
   (269,i269,[0x31, 0xc0]),
   (271,i271,[0x48, 0x81, 0xc4, 0xa8, 0x00, 0x00, 0x00]),
   (278,i278,[0x41, 0x5f]),
   (280,i280,[0x41, 0x5e]),
   (282,i282,[0x41, 0x5d]),
   (284,i284,[0x41, 0x5c]),
   (286,i286,[0x5d]),
   (287,i287,[0x5b]),
   (288,i288,[0xc3])]
theorem encodingMatches : program.flatMap (·.2.2) = imageBytes.data.toList := by decide
def instrAt (offset : Nat) : Option Instr :=
  (program.find? (·.1 == offset)).map (·.2.1)
theorem bodySize : imageBytes.size = 289 := by decide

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
  offset : e.entryOffset = 320
  space : 609 ≤ shaOffset e
  tail : Lantern.Proofs.X86_64.lantern_sha256_at.HasImage (tailEnv e e.cpu)
  name : e.calleeName e.base = "lantern_sr_hash"
  fetchEq : e.fetch = fetch e
  loaded : e.loaded = fun mem => bytesLoaded imageBytes (origin e) mem ∧ tailLoaded e mem

def machine : Lantern.Contract.Machine Args :=
  { Lantern.Proofs.X86_64.Contract.machine spec argsList Image with
    returned := fun e f => Returned e f ∧ Crypto.X86_64.platformState f = Crypto.X86_64.platformState e.cpu }
abbrev admitted (e : Env) (m : Memory) (a : Args) :=
  Image e ∧ Admissible (argsList a) (Readable a) (Writable a) e m ∧ e.bound = 752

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


theorem absent (h : Image e) (pc : s.rip = origin e + addr i) (bound : i < 289) :
    tailFetch e s = none := by
  have x := h.space
  have y := h.placed
  have z : shaOffset e + 1200 = e.textSize := by unfold shaOffset at *;omega
  have gap : (s.rip - e.base).toNat = 320+i := by
    rw [pc,origin,BitVec.add_assoc,BitVec.add_comm e.base,BitVec.add_sub_cancel,
      show (320#64 : Val) = addr 320 from rfl,← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have far : ¬(s.rip - shaAddress e).toNat < Crypto.X86_64.codeEnd := by
    have cancel (x y z : Val) : x + y - (x+z) = y-z := by bv_omega
    rw [pc,origin,BitVec.add_assoc,shaAddress,cancel,
      show (320#64 : Val) = addr 320 from rfl,← BitVec.ofNat_add,BitVec.toNat_sub,
      BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : 320+i < 2^64),
      Nat.mod_eq_of_lt (by omega : shaOffset e < 2^64),Nat.mod_eq_of_lt (by omega)]
    unfold Crypto.X86_64.codeEnd
    omega
  have away : Crypto.X86_64.fetch (shaAddress e) s = none := by
    simp only [Crypto.X86_64.fetch,guard,far,ite_false]
    rfl
  rw [tailFetch,fetchWithSha,fetchAt_localOnly _ _ _ (by omega),away];rfl

theorem getOp (h : Image e) (load : bytesLoaded imageBytes (origin e) s.mem)
    {op : Instr} (pc : s.rip = origin e + addr i) (code : instrAt i = some op)
    (bound : i < 289 ∧ i + op.len ≤ 289) : e.fetch s = some op := by
  rw [h.fetchEq,fetch,absent h pc bound.1]
  exact fetchAt_of_loaded _ _ _ _ i op load pc code (by rw [bodySize];exact bound.2) (by omega)

end Lantern.X86_64.MerkleBranch
