import LanternProofs.RISCV64.ComputeDomain.Copy
import LanternProofs.RISCV64.ComputeDomain.Decode2
import LanternProofs.RISCV64.ComputeDomain.Exit

noncomputable section
namespace Lantern.Proofs.RISCV64.ComputeDomain

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ComputeDomain
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open lantern_sha256_at.Steps (shaOffset CodeLoaded)
open lantern_sha256_at (shaAddress)

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args}
def body (e : Env) (a : Args) :=
  [rwEvent e 44 false (low e) 8,rwEvent e 48 false (low e+8) 8,
   rwEvent e 52 false a.kind 4,rwEvent e 56 true a.out 4] ++
  chunkTrace e a 60 4 ++ chunkTrace e a 68 8 ++ chunkTrace e a 76 12 ++
  chunkTrace e a 84 16 ++ chunkTrace e a 92 20 ++ chunkTrace e a 100 24 ++
  chunkTrace e a 108 28 ++ [quiet e 116]
def post (e : Env) (a : Args) :=
  [quiet e 40] ++ (if required ≤ a.capacity then body e a else []) ++ back e

theorem completed (he : Entry m a) (ha : admitted e m a) (r : Resume e m a u s) :
    ∃ f : Final, Walk e.base (shaAddress e) e.textBytes u s f.sail f.cpu (post e a) ∧
      Returned e f ∧ f.cpu.reg 1 = e.cpu.reg 1 ∧ result m a (f.cpu.reg 10).toNat f.cpu.mem ∧
      ∀ q, ¬Writable a q → ¬stack e q → f.cpu.mem q = m q := by
  by_cases space : required ≤ a.capacity
  case neg =>
    obtain ⟨status,eq⟩ := r.short space
    obtain ⟨v,t,h,p,mem,reg⟩ := branchStep r.ready (.inr ⟨status,rfl⟩)
    have held' : held e t := fun j hj ne => (reg _).trans (r.held j hj ne)
    obtain ⟨f,w,ret,ra,mm,x⟩ := finish ha h held' (by rw [mem];exact r.saved.ra)
    rw [post,ite_eq_right space]
    refine ⟨f,p.1 w,ret,ra,?_,?_⟩
    · rw [result,ite_eq_right space,x,reg,status,mm,mem]
      exact ⟨rfl,eq⟩
    · rw [mm,mem];exact r.frame
  obtain ⟨status,digest⟩ := r.enough space
  obtain ⟨u44,s44,h44,p40,m44,reg⟩ := branchStep r.ready (.inl ⟨status,rfl⟩)
  obtain ⟨u48,s48,h48,p44,r48⟩ := restore ha h44 (by decide) (by decide) (by decide)
    5 (by decide) 0 (by decide) (decode44 _ h44.board) 0 (by decide) (by decide) rfl (addr a.kind)
    (by rw [m44,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (ha.2.argFit _ (by simp [argsList]))];exact r.saved.kind)
  obtain ⟨u52,s52,h52,p48,r52⟩ := restore ha h48 (by decide) (by decide) (by decide)
    6 (by decide) 8 (by decide) (decode48 _ h48.board) 8 (by decide) (by decide) rfl (addr a.out)
    (by rw [r48.mem,m44,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (ha.2.argFit _ (by simp [argsList]))];exact r.saved.out)
  have held52 : held e s52 := by
    intro j hj ne
    obtain ⟨_,_,a5,a6,_⟩ := avoid j hj ne
    rw [r52.other _ a6,r48.other _ a5,reg,r.held j hj ne]
  obtain ⟨u60,s60,h60,p52,z,out60,reg60⟩ := copy he ha h52 (by decide) (by decide) (by decide)
    5 0 0 (by decide) (decode52 _ h52.board) (by decide) decode56 a.kind he.kindFit he.kindAlign
    (fun q z => by rw [← ha.1.read];exact ha.2.readPerm q (.inl z))
    (by rw [r52.other _ (by decide),r48.value];exact BitVec.add_zero _)
    0 (by decide) (by decide) rfl r52.value held52
  have kind : u32At s.mem a.kind = u32At m a.kind := by
    apply GetMaxPayloadGasLimit.readLE_congr
    intro j hj
    have hk := inside he.kindFit hj
    exact r.frame _ (he.kindSafe hk) (fun sk => (ha.2.stackApart _ sk).2.1 (.inl hk))
  rw [r52.mem,r48.mem,m44,kind] at z
  have cp60 := copyKind (d := dst e) he z
  obtain ⟨u68,s68,h68,p60,cp68,out68,reg68⟩ := chunk he ha h60 (by decide) (by decide) (by decide)
    16 4 (by decide) (decode60 _ h60.board) (by decide) decode64
    4 (by decide) (by decide) (by decide) rfl rfl out60 reg60 cp60
  obtain ⟨u76,s76,h76,p68,cp76,out76,reg76⟩ := chunk he ha h68 (by decide) (by decide) (by decide)
    20 8 (by decide) (decode68 _ h68.board) (by decide) decode72
    8 (by decide) (by decide) (by decide) rfl rfl out68 reg68 cp68
  obtain ⟨u84,s84,h84,p76,cp84,out84,reg84⟩ := chunk he ha h76 (by decide) (by decide) (by decide)
    24 12 (by decide) (decode76 _ h76.board) (by decide) decode80
    12 (by decide) (by decide) (by decide) rfl rfl out76 reg76 cp76
  obtain ⟨u92,s92,h92,p84,cp92,out92,reg92⟩ := chunk he ha h84 (by decide) (by decide) (by decide)
    28 16 (by decide) (decode84 _ h84.board) (by decide) decode88
    16 (by decide) (by decide) (by decide) rfl rfl out84 reg84 cp84
  obtain ⟨u100,s100,h100,p92,cp100,out100,reg100⟩ := chunk he ha h92 (by decide) (by decide) (by decide)
    32 20 (by decide) (decode92 _ h92.board) (by decide) decode96
    20 (by decide) (by decide) (by decide) rfl rfl out92 reg92 cp92
  obtain ⟨u108,s108,h108,p100,cp108,out108,reg108⟩ := chunk he ha h100 (by decide) (by decide) (by decide)
    36 24 (by decide) (decode100 _ h100.board) (by decide) decode104
    24 (by decide) (by decide) (by decide) rfl rfl out100 reg100 cp100
  obtain ⟨u116,s116,h116,p108,cp116,out116,reg116⟩ := chunk he ha h108 (by decide) (by decide) (by decide)
    40 28 (by decide) (decode108 _ h108.board) (by decide) decode112
    28 (by decide) (by decide) (by decide) rfl rfl out108 reg108 cp108

  obtain ⟨u120,s120,h120,p116,r120⟩ := writeReg h116 (by decide) (by decide) _ (by decide)
    (decode116 _ h116.board) (lantern_store_size.retireAddi _ _ h116.agree h116.board 10 0 0) rfl
    10 (by decide) 0 rfl (by rfl) (ds := []) (Event.mk.injEq .. |>.mpr ⟨h116.pc,h116.sp,rfl,rfl⟩)
  have reg120 : held e s120 := fun j hj ne =>
    (r120.other _ (avoid j hj ne).2.2.2.2.2.1).trans (reg116 j hj ne)
  have saved : u64At s120.mem (low e+48) = (e.cpu.reg 1).toNat := by
    rw [r120.mem]
    refine Eq.trans (wordEq (localFit ha (i := 48) (by decide)) ?_) r.saved.ra
    exact fun q z => cp116.outside q (fun hw =>
      (ha.2.stackApart q (localByte ha (i := 48) (n := 8) (by decide) z)).2.2 (.inr hw))
  obtain ⟨f,wf,ret,ra,mm,val⟩ := finish ha h120 reg120 saved
  rw [post,ite_eq_left space]
  refine ⟨f,p40.1 (p44.1 (p48.1 (p52.1 (p60.1 (p68.1 (p76.1 (p84.1 (p92.1 (p100.1 (p108.1 (p116.1 (wf)))))))))))),ret,ra,?_,?_⟩
  · rw [val,r120.value,mm,r120.mem]
    exact cp116.done space digest
  · rw [mm,r120.mem]
    exact fun q nw ns => (cp116.outside q (fun z => nw (.inr z))).trans (r.frame q nw ns)

end Lantern.Proofs.RISCV64.ComputeDomain
