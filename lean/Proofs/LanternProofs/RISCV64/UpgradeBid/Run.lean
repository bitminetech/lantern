import LanternProofs.UpgradeBid
import LanternProofs.RISCV64.UpgradeBid.Return

noncomputable section
namespace Lantern.Proofs.RISCV64.UpgradeBid

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.UpgradeBid
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.UpgradeBid

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}

theorem run (ha : admitted e m a) (he : Entry m a) :
    ∃ f : Final, Walk e.sail e.cpu f.sail f.cpu (trace e m a) ∧
      (Returned e f ∧ f.cpu.reg 1 = e.cpu.reg 1) ∧ result m a (f.cpu.reg 10).toNat f.cpu.mem ∧
      (∀ q, ¬Writable a q → f.cpu.mem q = m q) := by
  obtain ⟨u0,s0,h0,p0,b0,k0,v00,v01,v02⟩ := run0 ha he (Ready.initial ha) (Lantern.Reference.UpgradeBid.initial a ha.2.memory) (fun _ _ _ => rfl)
    (ha.2.argRegs 0 (by change 0 < 3; decide))
    (ha.2.argRegs 2 (by change 2 < 3; decide))
  obtain ⟨u1,s1,h1,p1,b1,k1,v10,v11,v12⟩ := run1 ha he h0 b0 k0 v00 v01 v02
  obtain ⟨u2,s2,h2,p2,b2,k2,v20,v21,v22⟩ := run2 ha he h1 b1 k1 v10 v11 v12
  obtain ⟨u3,s3,h3,p3,b3,k3,v30,v31,v32⟩ := run3 ha he h2 b2 k2 v20 v21 v22
  obtain ⟨u4,s4,h4,p4,b4,k4,v40,v41,v42⟩ := run4 ha he h3 b3 k3 v30 v31 v32
  obtain ⟨u5,s5,h5,p5,b5,k5,v50,v51,v52⟩ := run5 ha he h4 b4 k4 v40 v41 v42
  obtain ⟨u6,s6,h6,p6,b6,k6,v60,v61,v62⟩ := run6 ha he h5 b5 k5 v50 v51 v52
  obtain ⟨u7,s7,h7,p7,b7,k7,v70,v71,v72⟩ := run7 ha he h6 b6 k6 v60 v61 v62
  obtain ⟨u8,s8,h8,p8,b8,k8,v80,v81,v82⟩ := run8 ha he h7 b7 k7 v70 v71 v72
  obtain ⟨u9,s9,h9,p9,b9,k9,v90,v91,v92⟩ := run9 ha he h8 b8 k8 v80 v81 v82
  obtain ⟨u10,s10,h10,p10,b10,k10,v100,v101,v102⟩ := run10 ha he h9 b9 k9 v90 v91 v92
  obtain ⟨u11,s11,h11,p11,b11,k11,v110,v111,v112⟩ := run11 ha he h10 b10 k10 v100 v101 v102
  obtain ⟨u12,s12,h12,p12,b12,k12,v120,v121,v122⟩ := run12 ha he h11 b11 k11 v110 v111 v112
  obtain ⟨u13,s13,h13,p13,b13,k13,v130,v131,v132⟩ := run13 ha he h12 b12 k12 v120 v121 v122
  obtain ⟨u14,s14,h14,p14,b14,k14,_,v141,_⟩ := run14 ha he h13 b13 k13 v130 v131 v132
  obtain ⟨_,t,h,p15,b15,keep,zero⟩ := run15 ha he h14 b14 k14 v141
  have path := (((((((((((((((p0.join p1).join p2).join p3).join p4).join p5).join p6).join p7).join p8).join p9).join p10).join p11).join p12).join p13).join p14).join p15)
  obtain ⟨res,frame⟩ := b15.finish
  obtain ⟨f,ret,hret,same,st⟩ := finish ha h keep rfl
  exact ⟨f,path.1 ret,hret,by rw [st,zero,same];exact res,by rw [same];exact frame⟩


end Lantern.Proofs.RISCV64.UpgradeBid
