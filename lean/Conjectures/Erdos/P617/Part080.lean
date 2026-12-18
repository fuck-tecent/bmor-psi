import Mathlib
import Conjectures.Erdos.P617.Part079
/- Ported and split for v 4.36 from H0W4RD-dev/erdos-617-proof
609ef9b72d6d8bcdb7fa8d2207f61ee0ffe61cdf, Apache-2.0. See P617 for license. -/
namespace Bounty
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V}
  {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Hatch
open Gem Maple Ash
variable {Z : ℕ}
lemma plan17z2 : Sumac.Plan 17 2 (gate 17 2) := by
    refine ⟨4,0,by decide +kernel,test17z2,by decide +kernel,by decide +kernel,?_⟩
    intro S T d E body sup
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 11 ≤ d
    · exact afford (e:=0) (L:=11) (M:=33) (by omega) (by omega) (by omega) ⟨0x1133f,0x6a89,0x1a72,449,0x14712a,by decide +kernel⟩
    interval_cases d
    · by_cases cost0 : E ≤ 3
      · omega
      by_cases cost4 : E ≤ 6
      · have red := crop (m:=17) (n:=10) (p:=4) (q:=8) (u:=6) body (by omega) (by decide +kernel)
        exact best (e:=4) (m:=5) (by omega) (by omega) ⟨0xff4a,0xf2af,0x5a90,0x4b05,0x2038e,0x1e6cab,⟨0x93f1,0xc63,0x2cc6,0x688,0x373a,394⟩,by decide +kernel⟩
      by_cases cost7 : E ≤ 10
      · have red := crop (m:=18) (n:=6) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        exact best (e:=7) (m:=6) (by omega) (by omega) ⟨0xf514,0xe85f,0x5d9e,0x4a41,0x1f1a0,0x23c0ab,⟨0x9e41,0xa42,0x33ee,0x722,0x39ec,383⟩,by decide +kernel⟩
      exact spear (e:=11) (by omega) ⟨0xd67f,0x6f9c,0x2254f,0x2ea28d,by decide +kernel⟩
    · by_cases cost0 : E ≤ 4
      · omega
      by_cases cost5 : E ≤ 9
      · have red := crop (m:=18) (n:=7) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        exact best (e:=5) (m:=7) (by omega) (by omega) ⟨0xfffb,0xd595,0x4e7f,0x3e6e,0x1a82a,0x200355,⟨0xb10b,0x99d,0x3826,0x6e2,0x3c2f,458⟩,by decide +kernel⟩
      exact best (e:=10) (m:=8) (by omega) (by omega) ⟨0xf63b,0xcd47,0x5103,0x3ded,0x19889,0x28efdf,⟨0xb959,0x888,0x3f62,0x728,0x3ddd,452⟩,by decide +kernel⟩
    · by_cases cost0 : E ≤ 5
      · exact lone (e:=0) (m:=2) (l:=9) (by omega) (by omega) (by omega) ⟨0x10d7f,0x56cf,0x211e5,0x16de01,by decide +kernel⟩
      exact best (e:=6) (m:=9) (by omega) (by omega) ⟨0xfb9e,0xbc0e,0x457d,0x3586,0x13f38,0x21b986,⟨0xca92,0x83c,0x4585,0x729,0x416b,496⟩,by decide +kernel⟩
    · by_cases cost0 : E ≤ 6
      · exact afford (e:=0) (L:=7) (M:=35) (by omega) (by omega) (by omega) ⟨0x1133f,0xa76a,0x1fbd,570,0x14712a,by decide +kernel⟩
      exact afford (e:=7) (L:=7) (M:=29) (by omega) (by omega) (by omega) ⟨0xf709,0xa76a,0x13d6,0x3f1,0x20729a,by decide +kernel⟩
    · by_cases cost0 : E ≤ 7
      · exact afford (e:=0) (L:=8) (M:=34) (by omega) (by omega) (by omega) ⟨0x1133f,0x927c,0x1cda,490,0x14712a,by decide +kernel⟩
      exact afford (e:=8) (L:=8) (M:=29) (by omega) (by omega) (by omega) ⟨0xefd0,0x927c,0x13d6,662,0x2390ac,by decide +kernel⟩
    · by_cases cost0 : E ≤ 8
      · exact afford (e:=0) (L:=9) (M:=33) (by omega) (by omega) (by omega) ⟨0x1133f,0x8236,0x1a72,449,0x14712a,by decide +kernel⟩
      exact afford (e:=9) (L:=9) (M:=29) (by omega) (by omega) (by omega) ⟨0xe8b3,0x8236,0x13d6,677,0x26a6dd,by decide +kernel⟩
    · by_cases cost0 : E ≤ 9
      · exact afford (e:=0) (L:=10) (M:=32) (by omega) (by omega) (by omega) ⟨0x1133f,0x7530,0x186a,414,0x14712a,by decide +kernel⟩
      exact afford (e:=10) (L:=10) (M:=30) (by omega) (by omega) (by omega) ⟨0xe1b2,0x7530,0x1528,782,0x29b59b,by decide +kernel⟩

lemma plan18z1 : Sumac.Plan 18 1 (gate 18 1) := by
    refine ⟨3,0,by decide +kernel,test18z1,by decide +kernel,by decide +kernel,?_⟩
    intro S T d E body sup
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 4 ≤ d
    · exact afford (e:=0) (L:=4) (M:=16) (by omega) (by omega) (by omega) ⟨0x107c1,0xc350,0x158a,0x4d7,0x127b05,by decide +kernel⟩
    interval_cases d
    · exact spear (e:=0) (by omega) ⟨0x10481,0x662a,0x158a3,0x142813,by decide +kernel⟩

lemma plan18z2 : Sumac.Plan 18 2 (gate 18 2) := by
    refine ⟨4,0,by decide +kernel,test18z2,by decide +kernel,by decide +kernel,?_⟩
    intro S T d E body sup
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 10 ≤ d
    · exact afford (e:=0) (L:=10) (M:=31) (by omega) (by omega) (by omega) ⟨0x10e1b,0x7530,0x129b,790,0x15b37d,by decide +kernel⟩
    interval_cases d
    · by_cases cost0 : E ≤ 3
      · omega
      by_cases cost4 : E ≤ 11
      · have red := crop (m:=19) (n:=6) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        exact best (e:=4) (m:=6) (by omega) (by omega) ⟨0xf9fa,0xef41,0x5ced,0x4a6d,0x205e6,0x203cda,⟨0x975f,0x9e1,0x2fb9,0x67b,0x35e8,337⟩,by decide +kernel⟩
      exact spear (e:=12) (by omega) ⟨0xd1e9,0x61a8,0x25889,0x339558,by decide +kernel⟩
    · by_cases cost0 : E ≤ 7
      · have red := crop (m:=18) (n:=10) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        exact best (e:=0) (m:=6) (by omega) (by omega) ⟨0x10df1,0xe60a,0x4b8a,0x3f05,0x1d196,0x178801,⟨0xa096,0xabf,0x2d25,0x617,0x361a,346⟩,by decide +kernel⟩
      exact best (e:=8) (m:=8) (by omega) (by omega) ⟨0xfc6c,0xd4d9,0x5062,0x3e0d,0x1b4ea,0x277209,⟨0xb1c7,0x83d,0x39d2,0x64f,0x394d,395⟩,by decide +kernel⟩
    · by_cases cost0 : E ≤ 9
      · have red := crop (m:=19) (n:=8) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        exact best (e:=0) (m:=8) (by omega) (by omega) ⟨0x10c32,0xcb82,0x42fe,0x35f1,0x170f6,0x174693,⟨0xbb1e,0x8d2,0x3770,0x626,0x3b79,402⟩,by decide +kernel⟩
      exact afford (e:=10) (L:=6) (M:=31) (by omega) (by omega) (by omega) ⟨0xf0be,0xc350,0x12ec,0x415,0x241b13,by decide +kernel⟩
    · by_cases cost0 : E ≤ 8
      · have red := crop (m:=19) (n:=9) (p:=18) (q:=42) (u:=20) body (by omega) (by decide +kernel)
        exact afford (e:=0) (L:=7) (M:=32) (by omega) (by omega) (by omega) ⟨0x10e1b,0xa76a,0x11b7,0x462,0x15b37d,by decide +kernel⟩
      exact afford (e:=9) (L:=7) (M:=31) (by omega) (by omega) (by omega) ⟨0xef18,0xa76a,0x12ec,860,0x24ec60,by decide +kernel⟩
    · by_cases cost0 : E ≤ 7
      · exact afford (e:=0) (L:=8) (M:=37) (by omega) (by omega) (by omega) ⟨0x10e1b,0x927c,0x1d3e,600,0x15b37d,by decide +kernel⟩
      exact afford (e:=8) (L:=8) (M:=31) (by omega) (by omega) (by omega) ⟨0xef6a,0x927c,0x12ec,621,0x24c3f9,by decide +kernel⟩
    · by_cases cost0 : E ≤ 8
      · exact afford (e:=0) (L:=9) (M:=36) (by omega) (by omega) (by omega) ⟨0x10e1b,0x8236,0x1ace,550,0x15b37d,by decide +kernel⟩
      exact afford (e:=9) (L:=9) (M:=31) (by omega) (by omega) (by omega) ⟨0xe933,0x8236,0x12ec,666,0x27dbc0,by decide +kernel⟩

lemma plan19z1 : Sumac.Plan 19 1 (gate 19 1) := by
    refine ⟨3,0,by decide +kernel,test19z1,by decide +kernel,by decide +kernel,?_⟩
    intro S T d E body sup
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 4 ≤ d
    · exact afford (e:=0) (L:=4) (M:=17) (by omega) (by omega) (by omega) ⟨0x106e6,0xc350,0x146c,0x476,0x1390ae,by decide +kernel⟩
    interval_cases d
    · exact spear (e:=0) (by omega) ⟨0x1040c,0x65e7,0x158f7,0x153971,by decide +kernel⟩

lemma plan19z2 : Sumac.Plan 19 2 (gate 19 2) := by
    refine ⟨4,0,by decide +kernel,test19z2,by decide +kernel,by decide +kernel,?_⟩
    intro S T d E body sup
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 7 ≤ d
    · exact afford (e:=0) (L:=7) (M:=33) (by omega) (by omega) (by omega) ⟨0x10a4e,0xa76a,0x1067,0x420,0x16f015,by decide +kernel⟩
    interval_cases d
    · by_cases cost0 : E ≤ 8
      · have red := crop (m:=19) (n:=10) (p:=4) (q:=8) (u:=6) body (by omega) (by decide +kernel)
        exact lone (e:=0) (m:=5) (l:=10) (by omega) (by omega) (by omega) ⟨0x10471,0x51c3,0x2caa5,0x1a2fba,by decide +kernel⟩
      exact spear (e:=9) (by omega) ⟨0xded7,0x56cf,0x290db,0x2f5a6d,by decide +kernel⟩
    · by_cases cost0 : E ≤ 11
      · have red := crop (m:=20) (n:=7) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        exact best (e:=0) (m:=7) (by omega) (by omega) ⟨0x109ea,0xe3dd,0x4d88,0x3e9f,0x1d9ba,0x18d197,⟨0xa2c3,0x8f3,0x2f2e,0x571,0x3411,352⟩,by decide +kernel⟩
      exact spear (e:=12) (by omega) ⟨0xd914,0x6f9c,0x1b848,0x32a626,by decide +kernel⟩
    · exact best (e:=0) (m:=9) (by omega) (by omega) ⟨0x10934,0xcb80,0x44ab,0x35a9,0x18502,0x188b09,⟨0xbb20,0x7b3,0x38c1,0x5b1,0x37ea,377⟩,by decide +kernel⟩

lemma plan20z1 : Sumac.Plan 20 1 (gate 20 1) := by
    refine ⟨3,0,by decide +kernel,test20z1,by decide +kernel,by decide +kernel,?_⟩
    intro S T d E body sup
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 4 ≤ d
    · exact afford (e:=0) (L:=4) (M:=18) (by omega) (by omega) (by omega) ⟨0x1065f,0xc350,0x136a,0x428,0x149ff0,by decide +kernel⟩
    interval_cases d
    · exact spear (e:=0) (by omega) ⟨0x103d8,0x65ac,0x15974,0x16452f,by decide +kernel⟩

lemma plan20z2 : Sumac.Plan 20 2 (gate 20 2) := by
    refine ⟨4,0,by decide +kernel,test20z2,by decide +kernel,by decide +kernel,?_⟩
    intro S T d E body sup
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 6 ≤ d
    · exact afford (e:=0) (L:=6) (M:=35) (by omega) (by omega) (by omega) ⟨0x1077a,0xc350,0x1088,0x3f6,0x1826c1,by decide +kernel⟩
    interval_cases d
    · exact spear (e:=0) (by omega) ⟨0x1024f,0x5190,0x2c94f,0x1b61b7,by decide +kernel⟩
    · exact best (e:=0) (m:=8) (by omega) (by omega) ⟨0x10689,0xe25a,0x4f34,0x3e49,0x1e293,0x1a1dff,⟨0xa446,0x7b2,0x30e3,0x536,0x31f5,308⟩,by decide +kernel⟩

lemma plan20z3 : Sumac.Plan 20 3 (gate 20 3) := by
    refine ⟨8,11,by decide +kernel,test20z3,by decide +kernel,by decide +kernel,?_⟩
    intro S T d E body sup
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 14 ≤ d
    · exact afford (e:=0) (L:=14) (M:=56) (by omega) (by omega) (by omega) ⟨0x1159f,0x6f9c,0x1346,246,0x1e181d,by decide +kernel⟩
    interval_cases d
    · by_cases cost0 : E ≤ 7
      · exact afford (e:=0) (L:=8) (M:=58) (by omega) (by omega) (by omega) ⟨0x1159f,0xc350,0x1607,533,0x1e181d,by decide +kernel⟩
      by_cases cost8 : E ≤ 8
      · have red := crop (m:=23) (n:=11) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        exact best (e:=8) (m:=12) (by omega) (by omega) ⟨0xfc4a,0x9f49,0x3ae1,0x2978,0x1c192,0x30cb22,⟨0xe757,0x711,0x4f75,0x5be,0x505b,346⟩,by decide +kernel⟩
      have red := crop (m:=24) (n:=9) (p:=18) (q:=42) (u:=20) body (by omega) (by decide +kernel)
      exact best (e:=9) (m:=13) (by omega) (by omega) ⟨0xf4a0,0x9a93,0x3c65,0x2948,0x1b238,0x32f592,⟨0xec0d,0x689,0x559b,0x604,0x5181,342⟩,by decide +kernel⟩
    · by_cases cost0 : E ≤ 8
      · exact afford (e:=0) (L:=9) (M:=57) (by omega) (by omega) (by omega) ⟨0x1159f,0xad9d,0x148c,528,0x1e181d,by decide +kernel⟩
      exact (Sumac.nine sup (by omega)).elim
    · by_cases cost0 : E ≤ 9
      · exact afford (e:=0) (L:=10) (M:=56) (by omega) (by omega) (by omega) ⟨0x1159f,0x9c40,0x122a,642,0x1e181d,by decide +kernel⟩
      exact best (e:=10) (m:=16) (by omega) (by omega) ⟨0xf045,0x7f16,0x31a6,0x221a,0xe4dd,0x34a113,⟨0x1078a,0x7c3,0x64b5,0x59e,0x543a,403⟩,by decide +kernel⟩
    · by_cases cost0 : E ≤ 4
      · have red := crop (m:=20) (n:=15) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        exact afford (e:=0) (L:=11) (M:=56) (by omega) (by omega) (by omega) ⟨0x1159f,0x8e0c,0x1323,521,0x1e181d,by decide +kernel⟩
      exact afford (e:=5) (L:=11) (M:=55) (by omega) (by omega) (by omega) ⟨0x104da,0x8e0c,0x1223,521,0x28142d,by decide +kernel⟩
    · by_cases cost0 : E ≤ 3
      · have red := crop (m:=20) (n:=16) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        exact afford (e:=0) (L:=12) (M:=56) (by omega) (by omega) (by omega) ⟨0x1159f,0x8236,0x1346,461,0x1e181d,by decide +kernel⟩
      exact afford (e:=4) (L:=12) (M:=54) (by omega) (by omega) (by omega) ⟨0x1077d,0x8236,0x1121,542,0x267fef,by decide +kernel⟩
    · by_cases cost0 : E ≤ 2
      · have red := crop (m:=20) (n:=17) (p:=18) (q:=42) (u:=20) body (by omega) (by decide +kernel)
        exact afford (e:=0) (L:=13) (M:=56) (by omega) (by omega) (by omega) ⟨0x1159f,0x7832,0x1346,383,0x1e181d,by decide +kernel⟩
      by_cases cost3 : E ≤ 4
      · have red := crop (m:=22) (n:=15) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        exact afford (e:=3) (L:=13) (M:=54) (by omega) (by omega) (by omega) ⟨0x10a8f,0x7832,0x1121,533,0x24aa84,by decide +kernel⟩
      exact afford (e:=5) (L:=13) (M:=53) (by omega) (by omega) (by omega) ⟨0x1034c,0x7832,0x103b,551,0x290283,by decide +kernel⟩

lemma plan21z1 : Sumac.Plan 21 1 (gate 21 1) := by
    refine ⟨3,0,by decide +kernel,test21z1,by decide +kernel,by decide +kernel,?_⟩
    intro S T d E body sup
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 4 ≤ d
    · exact afford (e:=0) (L:=4) (M:=19) (by omega) (by omega) (by omega) ⟨0x10614,0xc350,0x1280,1000,0x15a9cf,by decide +kernel⟩
    interval_cases d
    · exact spear (e:=0) (by omega) ⟨0x103d3,0x6577,0x15a0e,0x174bf8,by decide +kernel⟩

lemma plan21z2 : Sumac.Plan 21 2 (gate 21 2) := by
    refine ⟨4,0,by decide +kernel,test21z2,by decide +kernel,by decide +kernel,?_⟩
    intro S T d E body sup
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 6 ≤ d
    · exact afford (e:=0) (L:=6) (M:=37) (by omega) (by omega) (by omega) ⟨0x1055e,0xc350,0x109a,862,0x19579b,by decide +kernel⟩
    interval_cases d
    · exact spear (e:=0) (by omega) ⟨0x100c7,0x5162,0x2c87f,0x1c8e5a,by decide +kernel⟩
    · exact best (e:=0) (m:=8) (by omega) (by omega) ⟨0x10a8d,0xe864,0x4ea9,0x3e65,0x1f51a,0x1ad095,⟨0x9e3c,0x772,0x2d6a,0x4c8,0x2ef2,275⟩,by decide +kernel⟩

lemma plan21z3 : Sumac.Plan 21 3 (gate 21 3) := by
    refine ⟨9,12,by decide +kernel,test21z3,by decide +kernel,by decide +kernel,?_⟩
    intro S T d E body sup
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 15 ≤ d
    · exact afford (e:=0) (L:=15) (M:=60) (by omega) (by omega) (by omega) ⟨0x11045,0x682b,0x1388,321,0x1f4e8e,by decide +kernel⟩
    interval_cases d
    · by_cases cost0 : E ≤ 8
      · exact afford (e:=0) (L:=9) (M:=61) (by omega) (by omega) (by omega) ⟨0x11045,0xad9d,0x14d5,496,0x1f4e8e,by decide +kernel⟩
      exact best (e:=9) (m:=15) (by omega) (by omega) ⟨0xf2d7,0x913a,0x3725,0x2547,0x16ccf,0x348a64,⟨0xf566,0x5d6,0x5ca4,0x584,0x4f61,346⟩,by decide +kernel⟩
    · by_cases cost0 : E ≤ 9
      · exact afford (e:=0) (L:=10) (M:=60) (by omega) (by omega) (by omega) ⟨0x11045,0x9c40,0x1388,473,0x1f4e8e,by decide +kernel⟩
      exact afford (e:=10) (L:=10) (M:=54) (by omega) (by omega) (by omega) ⟨0xf469,0x9c40,0xe34,703,0x3217c5,by decide +kernel⟩
    · by_cases cost0 : E ≤ 10
      · exact afford (e:=0) (L:=11) (M:=59) (by omega) (by omega) (by omega) ⟨0x11045,0x8e0c,0x1261,460,0x1f4e8e,by decide +kernel⟩
      exact afford (e:=11) (L:=11) (M:=54) (by omega) (by omega) (by omega) ⟨0xefc2,0x8e0c,0xe34,613,0x3544d1,by decide +kernel⟩
    · exact afford (e:=0) (L:=12) (M:=58) (by omega) (by omega) (by omega) ⟨0x11045,0x8236,0x115c,461,0x1f4e8e,by decide +kernel⟩
    · exact afford (e:=0) (L:=13) (M:=57) (by omega) (by omega) (by omega) ⟨0x11045,0x7832,0x1072,489,0x1f4e8e,by decide +kernel⟩
    · by_cases cost0 : E ≤ 4
      · have red := crop (m:=23) (n:=16) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        exact afford (e:=0) (L:=14) (M:=57) (by omega) (by omega) (by omega) ⟨0x11045,0x6f9c,0x1072,302,0x1f4e8e,by decide +kernel⟩
      exact afford (e:=5) (L:=14) (M:=56) (by omega) (by omega) (by omega) ⟨0xff59,0x6f9c,0xfa0,355,0x2aac45,by decide +kernel⟩

lemma plan22z1 : Sumac.Plan 22 1 (gate 22 1) := by
    refine ⟨3,0,by decide +kernel,test22z1,by decide +kernel,by decide +kernel,?_⟩
    intro S T d E body sup
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 4 ≤ d
    · exact afford (e:=0) (L:=4) (M:=20) (by omega) (by omega) (by omega) ⟨0x105f4,0xc350,0x11ab,945,0x16af26,by decide +kernel⟩
    interval_cases d
    · exact spear (e:=0) (by omega) ⟨0x103ef,0x6546,0x15abd,0x184e89,by decide +kernel⟩

lemma plan22z2 : Sumac.Plan 22 2 (gate 22 2) := by
    refine ⟨4,0,by decide +kernel,test22z2,by decide +kernel,by decide +kernel,?_⟩
    intro S T d E body sup
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 5 ≤ d
    · exact afford (e:=0) (L:=5) (M:=39) (by omega) (by omega) (by omega) ⟨0x103cd,0xea60,0xfba,963,0x1a82d8,by decide +kernel⟩
    interval_cases d
    · exact spear (e:=0) (by omega) ⟨0xffb0,0x5139,0x2c80c,0x1db601,by decide +kernel⟩

lemma plan22z3 : Sumac.Plan 22 3 (gate 22 3) := by
    refine ⟨10,13,by decide +kernel,test22z3,by decide +kernel,by decide +kernel,?_⟩
    intro S T d E body sup
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 15 ≤ d
    · exact afford (e:=0) (L:=15) (M:=60) (by omega) (by omega) (by omega) ⟨0x10c10,0x682b,0xfcf,307,0x20865d,by decide +kernel⟩
    interval_cases d
    · by_cases cost0 : E ≤ 9
      · exact afford (e:=0) (L:=10) (M:=64) (by omega) (by omega) (by omega) ⟨0x10c10,0x9c40,0x13c3,452,0x20865d,by decide +kernel⟩
      exact afford (e:=10) (L:=10) (M:=57) (by omega) (by omega) (by omega) ⟨0xf2f1,0x9c40,0xdbf,646,0x33748c,by decide +kernel⟩
    · by_cases cost0 : E ≤ 10
      · exact afford (e:=0) (L:=11) (M:=63) (by omega) (by omega) (by omega) ⟨0x10c10,0x8e0c,0x1299,415,0x20865d,by decide +kernel⟩
      exact afford (e:=11) (L:=11) (M:=57) (by omega) (by omega) (by omega) ⟨0xeebd,0x8e0c,0xdbf,561,0x36a7dd,by decide +kernel⟩
    · by_cases cost0 : E ≤ 11
      · exact afford (e:=0) (L:=12) (M:=62) (by omega) (by omega) (by omega) ⟨0x10c10,0x8236,0x1191,373,0x20865d,by decide +kernel⟩
      exact afford (e:=12) (L:=12) (M:=57) (by omega) (by omega) (by omega) ⟨0xea8e,0x8236,0xdbf,450,0x39d981,by decide +kernel⟩
    · exact afford (e:=0) (L:=13) (M:=61) (by omega) (by omega) (by omega) ⟨0x10c10,0x7832,0x10a4,324,0x20865d,by decide +kernel⟩
    · exact afford (e:=0) (L:=14) (M:=60) (by omega) (by omega) (by omega) ⟨0x10c10,0x6f9c,0xfcf,307,0x20865d,by decide +kernel⟩

lemma plan23z1 : Sumac.Plan 23 1 (gate 23 1) := by
    refine ⟨3,0,by decide +kernel,test23z1,by decide +kernel,by decide +kernel,?_⟩
    intro S T d E body sup
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 4 ≤ d
    · exact afford (e:=0) (L:=4) (M:=21) (by omega) (by omega) (by omega) ⟨0x105f5,0xc350,0x10e9,896,0x17b05a,by decide +kernel⟩
    interval_cases d
    · exact spear (e:=0) (by omega) ⟨0x10421,0x651b,0x15b70,0x194d96,by decide +kernel⟩

lemma plan23z2 : Sumac.Plan 23 2 (gate 23 2) := by
    refine ⟨4,0,by decide +kernel,test23z2,by decide +kernel,by decide +kernel,?_⟩
    intro S T d E body sup
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 5 ≤ d
    · exact afford (e:=0) (L:=5) (M:=41) (by omega) (by omega) (by omega) ⟨0x102a5,0xea60,0xf55,885,0x1ba8e4,by decide +kernel⟩
    interval_cases d
    · exact spear (e:=0) (by omega) ⟨0xfef0,0x5113,0x2c7e4,0x1ed8c8,by decide +kernel⟩

lemma plan23z3 : Sumac.Plan 23 3 (gate 23 3) := by
    refine ⟨10,13,by decide +kernel,test23z3,by decide +kernel,by decide +kernel,?_⟩
    intro S T d E body sup
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 11 ≤ d
    · exact afford (e:=0) (L:=11) (M:=60) (by omega) (by omega) (by omega) ⟨0x108bc,0x8e0c,0xad9,781,0x21bdbe,by decide +kernel⟩
    interval_cases d
    · exact best (e:=0) (m:=16) (by omega) (by omega) ⟨0x10755,0x92f9,0x3176,0x221e,0x169ed,0x2343a4,⟨0xf3a7,0x927,0x4dd5,925,0x4936,313⟩,by decide +kernel⟩


theorem checked (hr : 17 ≤ r) (ur : r < 24) (p : 1 ≤ Z) (q : Z*6 < r) :
    Sumac.Plan r Z (gate r Z) ∨ r=19 ∧ Z=3 := by
  have u : Z ≤ 3 := by omega
  interval_cases r
  · have w : Z ≤ 2 := by omega
    interval_cases Z
    · exact Or.inl plan17z1
    · exact Or.inl plan17z2
  · have w : Z ≤ 2 := by omega
    interval_cases Z
    · exact Or.inl plan18z1
    · exact Or.inl plan18z2
  · interval_cases Z
    · exact Or.inl plan19z1
    · exact Or.inl plan19z2
    · exact Or.inr ⟨rfl,rfl⟩
  · interval_cases Z
    · exact Or.inl plan20z1
    · exact Or.inl plan20z2
    · exact Or.inl plan20z3
  · interval_cases Z
    · exact Or.inl plan21z1
    · exact Or.inl plan21z2
    · exact Or.inl plan21z3
  · interval_cases Z
    · exact Or.inl plan22z1
    · exact Or.inl plan22z2
    · exact Or.inl plan22z3
  · interval_cases Z
    · exact Or.inl plan23z1
    · exact Or.inl plan23z2
    · exact Or.inl plan23z3

end Hatch

end
end Packet617

/- Weighted elimination of closed neighbourhoods. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

variable {V W : Type} {X Y Z A B C P L H F : Finset V}
  {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}

variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}

variable {J : Finset V} {θ A₀ : ℝ}

namespace Forest
open Arcs Coast
open Cutset (Span)
open Glacier (cut_weights value)

variable {Q T Q' T' z m H M M' : ℝ}

def fare (a : ℕ) : ℝ :=
  if a ≤ 1 then 0 else if a = 2 then 0.8 else if a = 3 then 1.08 else 1.27
def quad (a : ℕ) : ℝ :=
  if a ≤ 2 then 0 else if a = 3 then 0.22 else 0.454
def tilt (a : ℕ) : ℝ :=
  if a ≤ 2 then 0 else if a = 3 then 0.865 else 0.89

def unit (a : ℕ) (Q T : ℝ) : ℝ := fare a+quad a*Q+tilt a*T
def phi (a : ℕ) (δ Q T : ℝ) : ℝ :=
  unit a Q T * Q + (2+1.04*δ+T)*T

lemma prices (a : ℕ) :
    0 ≤ fare a ∧ fare a ≤ 1.27 ∧ 0 ≤ quad a ∧ quad a ≤ 0.454 ∧
    0 ≤ tilt a ∧ tilt a ≤ 1.06 := by
  by_cases h : a ≤ 4
  · interval_cases a <;> norm_num [fare,quad,tilt]
  norm_num [fare,quad,tilt,show ¬a ≤ 2 by omega,show ¬a ≤ 1 by omega,
    show a ≠ 2 by omega,show a ≠ 3 by omega,show a ≠ 4 by omega]

lemma more (le : b ≤ a) (nq : 0 ≤ Q) (nt : 0 ≤ T) (ut : T ≤ 0.671) :
    unit b Q T ≤ unit a Q T := by
  have step : ∀ i : ℕ, unit i Q T ≤ unit (i+1) Q T := by
    intro i
    by_cases h : i ≤ 4
    · interval_cases i <;> norm_num [unit,fare,quad,tilt] <;> linarith only [nq,nt,ut]
    simp [unit,fare,quad,tilt,show ¬i ≤ 2 by omega,show ¬i ≤ 1 by omega,
      show i ≠ 2 by omega,show i ≠ 3 by omega,show i ≠ 4 by omega,
      show ¬i+1 ≤ 2 by omega,show ¬i+1 ≤ 1 by omega,
      show i+1 ≠ 2 by omega,show i+1 ≠ 3 by omega,show i+1 ≠ 4 by omega]
  exact monotone_nat_of_le_succ step le

lemma unit_nn (a : ℕ) (nq : 0 ≤ Q) (nt : 0 ≤ T) : 0 ≤ unit a Q T :=
  (add_nonneg) (add_nonneg (prices a).1 (mul_nonneg (prices a).2.2.1 nq))
    (mul_nonneg (prices a).2.2.2.2.1 nt)

lemma unit_inc (le : b ≤ a) (nq : 0 ≤ Q') (uq : Q' ≤ Q)
    (nt : 0 ≤ T') (lt : T' ≤ T) (ut : T' ≤ 0.671) :
    unit b Q' T' ≤ unit a Q T := by
  apply (more le nq nt ut).trans
  unfold unit
  exact add_le_add (by gcongr;exact (prices a).2.2.1)
    (mul_le_mul_of_nonneg_left lt (prices a).2.2.2.2.1)

lemma rise (d : Span δ) (le : b ≤ a) (nq : 0 ≤ Q') (uq : Q' ≤ Q)
    (nt : 0 ≤ T') (lt : T' ≤ T) (ut : T' ≤ 0.671) :
    phi b δ Q' T' ≤ phi a δ Q T := by
  apply add_le_add (mul_le_mul (unit_inc le nq uq nt lt ut) uq nq
    (unit_nn a (nq.trans uq) (nt.trans lt)))
  exact mul_le_mul (by linarith only [lt]) lt nt (by linarith only [d.ld,nt,lt])

lemma cap (d : Span δ) (a : ℕ) (nq : 0 ≤ Q) (nt : 0 ≤ T) (top : Q+1.53*T ≤ 1.026) :
    phi a δ Q T ≤ 1.85 := by
  have u : unit a Q T ≤ 1.27+0.454*Q+1.06*T := by
    obtain ⟨_,i,_,j,_,k⟩ := prices a
    unfold unit
    linarith only [i,mul_le_mul_of_nonneg_right j nq,mul_le_mul_of_nonneg_right k nt]
  unfold phi
  linarith only [mul_le_mul_of_nonneg_right u nq,mul_le_mul_of_nonneg_right d.ud nt,
    mul_nonneg nq nt,mul_le_mul_of_nonneg_left top
      (show 0 ≤ 0.454*Q+0.656*T by positivity),sq_nonneg T,top,nq,nt]

def Safe (G : Web V) (X : Finset V) (w l : V → ℝ) (δ : ℝ) (a : ℕ) :=
  value G X w a+1.53*lengthCost X w l ≤ 1.026 ∧
    value G X w a+2.53*δ ≤ 1.026

def Target (G : Web V) (X : Finset V) (w l : V → ℝ) (δ : ℝ) (a : ℕ) :=
  (∑ i ∈ X,w i)-(a:ℝ) ≤ δ*phi a δ (value G X w a) (lengthCost X w l)

def Holds (δ : ℝ) (b : ℕ) := ∀ {U : Type} [Fintype U] {N : Web U}
    {Y : Finset U} {v t : U → ℝ}, WeightSys N Y v t δ b → Box N Y v t δ →
      Sharp.Gap Y t → Iris.Bound N Y v t δ → 0 < b →
      (b:ℝ) ≤ ∑ i ∈ Y, v i → Safe N Y v t δ b → Target N Y v t δ b


lemma unroll (G : Web V) (X : Finset V) (w : V → ℝ) (a : ℕ) :
    value G X w a = sq G X w - ∑ i ∈ X,w i := by
  unfold value energy
  ring

lemma core_nn (h : WeightSys G X w l δ a) (pa : 0 < a)
    (ge : (a:ℝ) ≤ ∑ i ∈ X, w i) : 0 ≤ value G X w a :=
  (add_nonneg) (h.energy_nn pa) (sub_nonneg.mpr ge)

lemma reduce (h : WeightSys G X w l δ a) (pa : 0 < a) (d : Span δ)
    (box : Box G X w l δ) (ir : Iris.Bound G X w l δ) (ok : Safe G X w l δ a)
    (ge : (a:ℝ) ≤ ∑ i ∈ X, w i)
    (bound : ∀ v, WeightSys G X v l δ a → Box G X v l δ → Iris.Bound G X v l δ → Safe G X v l δ a →
      (a:ℝ) ≤ ∑ i ∈ X, v i → (∑ i ∈ X, v i) ≤ (a:ℝ)+1.98*δ → Target G X v l δ a) :
    Target G X w l δ a := by
  have pd := d.pd
  rcases le_or_gt (∑ i ∈ X,w i) ((a:ℝ)+1.98*δ) with sm|lg
  · exact bound _ h box ir ok ge sm
  obtain ⟨v,t,b,e,y,u,sm⟩ := cut_weights h pa box (by linarith only [d.ud])
    (le_add_of_nonneg_right (by positivity)) lg.le
  have s : Safe G X v l δ a := by
    unfold Safe value at *
    constructor <;> linarith only [ok.1,ok.2,y,u,lg,e]
  have ge' : (a:ℝ) ≤ ∑ i ∈ X, v i := by linarith only [e,pd]
  have z := bound _ t b (ir.shrink (Subset.refl _) sm) s ge' e.le
  have c := cap d a (core_nn t pa ge') (len_nonneg t.pos.nn t.len) s.1
  unfold Target at z
  linarith only [e,z,pd,mul_le_mul_of_nonneg_left c pd.le]

lemma first (h : WeightSys G X w l δ 1) (gap : Sharp.Gap X l) (d : Span δ) :
    Target G X w l δ 1 := by
  have j := Sharp.last h gap d.pd.le (by linarith only [d.ud] : δ ≤ 0.06) rfl
  simpa [Target,phi,unit,fare,quad,tilt] using sub_le_iff_le_add.mpr
    (by linarith only [j] : (∑ i ∈ X,w i) ≤
      δ*((2+1.04*δ+lengthCost X w l)*lengthCost X w l)+1)

lemma second (h : WeightSys G X w l δ 2) (gap : Sharp.Gap X l) (d : Span δ)
    (ge : ((2:ℕ):ℝ) ≤ ∑ i ∈ X,w i) (up : (∑ i ∈ X,w i) ≤ ((2:ℕ):ℝ)+1.98*δ)
    (s : Safe G X w l δ 2) : Target G X w l δ 2 := by
  by_contra bad
  have gm := core_nn h (by decide) ge
  have top := s.1
  have t : lengthCost X w l ≤ 0.67 := by
    by_contra! t
    have nt := len_nonneg h.pos.nn h.len
    have j := h.energy_nn (by decide : 0 < 2)
    have lo : 1 ≤ phi 2 δ (value G X w 2) (lengthCost X w l) := by
      unfold phi
      linarith only [mul_nonneg (unit_nn 2 gm nt) gm,mul_nonneg d.pd.le nt,
        sq_nonneg (lengthCost X w l),t]
    have m := lt_of_not_ge (show ¬(∑ i ∈ X,w i)-((2:ℕ):ℝ) ≤
      δ * phi 2 δ (value G X w 2) (lengthCost X w l) from bad)
    have le : δ ≤ value G X w 2 := by
      unfold value at *
      linarith only [j,m,mul_le_mul_of_nonneg_left lo d.pd.le]
    linarith only [le,d.ld,top,t]
  push_cast at ge up
  have h₂ := Cutset.Sage.two h gap d rfl (unroll G X w 2).symm rfl ge
    (by linarith only [up,d.ud]) top t
  apply bad
  unfold Target
  push_cast
  unfold Cutset.Sage.phi at h₂
  rw [show phi 2 δ (value G X w 2) (lengthCost X w l)=
    (2+1.04*δ+lengthCost X w l)*lengthCost X w l+0.8*value G X w 2 by
     simp only [phi,unit,fare,quad,tilt];norm_num;ring]
  exact h₂

lemma restore [Fintype W] {N : Web W} {Y : Finset W} {v u : W → ℝ}
    (p : Span δ) (le : b ≤ a) (safe : Safe G X w l δ a) (ge : (a:ℝ) ≤ ∑ i ∈ X,w i)
    (j : Holds δ b) (pb : 0 < b)
    (h : WeightSys N Y v u δ b) (box : Box N Y v u δ) (gap : Sharp.Gap Y u) (ir : Iris.Bound N Y v u δ)
    (ae : energy N Y v b ≤ energy G X w a)
    (te : lengthCost Y v u ≤ lengthCost X w l)
    (me : (∑ i ∈ X,w i)-(a:ℝ) ≤ (∑ i ∈ Y,v i)-(b:ℝ)) : Target G X w l δ a := by
  obtain ⟨t,d,bx,e,y,f,sm⟩ := cut_weights (m:=(b:ℝ)+((∑ i ∈ X,w i)-(a:ℝ))) h pb box (by linarith only [p.ud])
    (le_add_of_nonneg_right (sub_nonneg.mpr ge)) (by linarith only [me])
  have s : Safe N Y t u δ b := by
    unfold Safe value at *
    constructor <;> linarith only [safe.1,safe.2,ae,te,y,f,e]
  have gem : (b:ℝ) ≤ ∑ i ∈ Y, t i := by linarith only [ge,e]
  have q := j d bx gap (ir.shrink (Subset.refl _) sm) pb gem s
  have nn := core_nn d pb gem
  have ut : lengthCost Y t u ≤ 0.671 := by linarith only [nn,s.1]
  have v : value N Y t b ≤ value G X w a := by unfold value;linarith only [y,ae,e]
  have g := rise p le nn v (len_nonneg d.pos.nn d.len) (f.trans te) ut
  unfold Target at *
  linarith only [e,q,mul_le_mul_of_nonneg_left g p.pd.le]

lemma skip [Fintype V] (j : Holds δ a) (h : WeightSys G X w l δ (a+1)) (box : Box G X w l δ)
    (gap : Sharp.Gap X l) (ir : Iris.Bound G X w l δ) (safe : Safe G X w l δ (a+1)) (pa : 0 < a) (p : Span δ)
    (ge : ((a+1:ℕ):ℝ) ≤ ∑ i ∈ X,w i)
    (hx : x ∈ X) (n : (∑ i ∈ row G X x,w i) = 1+z)
    (mi : ∀ i ∈ X, 1+z ≤ load G X w i) (nz : z ≤ 0) : Target G X w l δ (a+1) := by
  have sub := row_sub G X x
  have v := Loss.empty G (h.pos.mono sub) δ
  obtain ⟨R,er,s⟩ := Upper.arranged h v sub n mi
  have t := v.ordered_step h hx er
  have e := v.new_length sub w l
  rw [empty_total] at s e
  have nd := v.defect_nn (fun i hi => h.len _ (sub hi))

  refine restore p (by omega) safe ge j pa t (v.box box sub R) (gap.update v.toReady sub)
    (ir.step v.toReady sub h.len R) (by linarith only [s,sq_nonneg z]) (by linarith only [e,nd]) ?_
  rw [new_total (Arcs.empty V) sub,n,empty_total]
  push_cast
  linarith only [nz]



structure Board (δ H m T z Q : ℝ) (a : ℕ)  : Prop extends Cutset.Span δ where
  three : 3 ≤ a
  bm : (a:ℝ) ≤ m
  mb : m ≤ (a:ℝ)+1.98*δ
  nt : 0 ≤ T
  pz : 0 < z
  nh : 0 ≤ H
  eq : H+m*z=Q
  pal : Q ≤ δ*((m+T)^2-m)
  top : Q+1.53*T ≤ 1.026
  start : Q+2.53*δ ≤ 1.026
  fail : δ*phi a δ Q T < m-(a:ℝ)

namespace Board
variable (bd : Board δ H m T z Q a)
include bd

lemma pd : 0 < δ := bd.toSpan.pd

lemma floor : 3 ≤ m := (show (3:ℝ) ≤ a by exact_mod_cast bd.three).trans bd.bm

lemma mz : m*z ≤ Q := by linarith only [bd.eq,bd.nh]
lemma az : (a:ℝ)*z ≤ Q := (mul_le_mul_of_nonneg_right bd.bm bd.pz.le).trans bd.mz
lemma base : 3*z ≤ Q := (mul_le_mul_of_nonneg_right bd.floor bd.pz.le).trans bd.mz
lemma nq : 0 ≤ Q := by linarith only [bd.base,bd.pz]
lemma ut : T ≤ 0.671 := by linarith only [bd.top,bd.nq]
lemma uq : Q ≤ 0.917 := by linarith only [bd.start,bd.ld]
lemma slope {c : ℝ} (uc : T ≤ c*m) : z ≤ δ*(m-1+(2+c)*T) := by
  apply le_of_mul_le_mul_left _ (by linarith only [bd.floor] : 0 < m)
  linarith only [bd.pal,bd.mz,mul_nonneg (mul_nonneg bd.pd.le bd.nt) (sub_nonneg.mpr uc)]
lemma inc : m ≤ (a:ℝ)+0.117 := by linarith only [bd.mb,bd.ud]

lemma uz : z ≤ 0.202 := by
  by_contra! bad
  have f : a < 5 := by
    by_contra! f
    have u : (5:ℝ) ≤ a := by exact_mod_cast f
    linarith only [bd.uq,bad,bd.az,mul_le_mul_of_nonneg_right u bd.pz.le]
  have tr := bd.three
  have m' := bd.inc
  have u := bd.az
  interval_cases a
  · norm_num at m' u
    have t : T ≤ 0.275 := by linarith only [bd.top,u,bad]
    linarith only [bad,bd.ud,bd.slope (c:=0.1) (by linarith only [bd.floor,t]),
      mul_le_mul_of_nonneg_left (show m-1+(2+0.1)*T ≤ 2.7 by linarith only [m',t]) bd.pd.le]
  norm_num at m' u
  have t : T ≤ 0.143 := by linarith only [bd.top,u,bad]
  linarith only [bad,bd.ud,bd.slope (c:=0.05) (by linarith only [bd.floor,t]),
    mul_le_mul_of_nonneg_left (show m-1+(2+0.05)*T ≤ 3.414 by linarith only [m',t]) bd.pd.le]

lemma roof : Q ≤ δ*(((a:ℝ)+0.117+T)^2-((a:ℝ)+0.117)) := by
  linarith only [bd.pal,mul_nonneg (mul_nonneg bd.pd.le (sub_nonneg.mpr bd.inc))
    (show 0 ≤ (a:ℝ)+0.117+m+2*T-1 by linarith only [bd.inc,bd.floor,bd.nt])]

lemma pay : H+z*((a:ℝ)+δ*phi a δ Q T) ≤ Q := by
  linarith only [bd.eq,mul_le_mul_of_nonneg_left bd.fail.le bd.pz.le]

end Board

abbrev State (G : Web V) (X : Finset V) (w l : V → ℝ) (a : ℕ) (δ z : ℝ) :=
  Board δ (∑ i ∈ X,w i*surplus G X w z i) (∑ i ∈ X,w i)
    (lengthCost X w l) z (value G X w a) a

lemma state (d : Span δ) (h : WeightSys G X w l δ a) (mi : ∀ i ∈ X, 1+z ≤ load G X w i)
    (ba : 3 ≤ a) (ge : (a:ℝ) ≤ ∑ i ∈ X, w i) (up : (∑ i ∈ X,w i) ≤ (a:ℝ)+1.98*δ)
    (s : Safe G X w l δ a) (pz : 0 < z) (bad : ¬Target G X w l δ a) : State G X w l a δ z := by
  refine ⟨d,ba,ge,up,len_nonneg h.pos.nn h.len,pz,?_,?_,?_,s.1,s.2,lt_of_not_ge bad⟩
  · exact sum_nonneg fun i hi => mul_nonneg (h.pos.nn i hi) (sub_nonneg.mpr (mi i hi))
  · linarith only [Mast.excess G X w a z,show value G X w a =
      energy G X w a + ((∑ i ∈ X,w i)-(a:ℝ)) by rfl]
  rw [unroll]
  linarith only [h.test]

end Forest

end
end Packet617

/- Weighted elimination of closed neighbourhoods. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

variable {V W : Type} {X Y Z A B C P L H F : Finset V}
  {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}

variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}

variable {J : Finset V} {θ A₀ : ℝ}

namespace Cherry
open Arcs Wall Hatch
open Cutset (Span)
variable {Z H A c k : ℕ} {z u b t : ℝ}

def full (δ Q T : ℝ) := (1.27+0.454*Q+0.89*T)*Q+(2+1.04*δ+T)*T

lemma high (a : ℕ) (la : 5 ≤ a) (δ Q T : ℝ) :
    Forest.phi a δ Q T = full δ Q T := by
  simp [Forest.phi,Forest.unit,Forest.fare,Forest.tilt,Forest.quad,full,
    show ¬a ≤ 1 by omega,show ¬a ≤ 2 by omega,show a ≠ 2 by omega,show a ≠ 3 by omega,
    show a ≠ 4 by omega]

lemma entry (p : Span δ) (nt : 0 ≤ t)
    (top : u+1.53*t ≤ 1.026) (s : full δ u t * δ ≤ t) : u+2.53*δ ≤ 1.026 := by
  by_contra! h
  have lu : 0.877 ≤ u := by linarith only [p.ud,h]
  have q : 1.461 + 2.78*t ≤ full δ u t := by
    unfold full
    linarith only [lu,nt,mul_le_mul_of_nonneg_right lu nt,
      mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 0.877) lu,
      mul_nonneg p.pd.le nt,sq_nonneg t]
  have f : 1.654 ≤ full δ u t := by
    linarith only [q,s,nt,mul_le_mul_of_nonneg_left p.ld
      (show 0 ≤ full δ u t by linarith only [q,nt])]
  linarith only [top,h,s,p.pd,mul_le_mul_of_nonneg_right f p.pd.le]

lemma result {X T L : ℕ} (p : Span δ) (e : (r:ℝ)*δ=1)
    (pl : 0 < (L:ℝ)) (pr : 0 < (r:ℝ))
    (xt : (T:ℝ) = (L:ℝ)*t)
    (nx : 0 ≤ u) (ux : (L:ℝ)*u ≤ X)
    (ok : Hatch.scale*(X*(1270*r*L+454*r*X)+T*((2000*r+1040)*L+890*r*X+1000*r*T)) <
      (Hatch.scale+A)*(1000*r*L^2)) :
    full δ u t < 1+unit A := by
  have nt : 0 ≤ t := nonneg_of_mul_nonneg_right (xt ▸ Nat.cast_nonneg (α:=ℝ) T) pl
  apply lt_of_le_of_lt (show full δ u t ≤ full δ (X/L) t by
    have q := (le_div_iff₀' pl).mpr ux
    unfold full
    gcongr)
  have pe : δ = 1/r := (eq_div_iff pr.ne').mpr (by linarith only [e])
  rw [pe,show t=(T:ℝ)/L from (eq_div_iff pl.ne').mpr (by linarith only [xt])]
  unfold Wall.unit full
  unfold Hatch.scale at ok
  rify at ok
  field_simp
  linarith only [ok]

lemma check (p : Span δ) (e : (r:ℝ)*δ=1)
    (ok : price r Z A c k) (na : 0 ≤ u)
    (z0 : z = (Z:ℝ)*δ) (t0 : t=z+unit A*δ)
    (paid : u+2*t+z^2-unit c*t^2+unit k*δ^2 ≤ 1-δ+δ^2) :
    u+(1+unit A)*δ+1.53*t ≤ 1.026 ∧ full δ (u+(1+unit A)*δ) t < 1+unit A := by
  let b := Hatch.scale*r
  let n := Hatch.scale*Z+A
  let L := Hatch.scale*b^2
  let T := n*Hatch.scale*b
  let X := Hatch.scale*(b^2+Hatch.scale^2)+c*n^2-(Hatch.scale*(b*(Hatch.scale*Z+n)+(Hatch.scale*Z)^2)+k*Hatch.scale^2)
  have pr : 0 < (r:ℝ) := pos_of_mul_pos_left (by linarith only [e] : 0 < (r:ℝ)*δ) p.pd.le
  have pd := p.pd
  have pe : δ = 1/r := (eq_div_iff pr.ne').mpr (by linarith only [e])
  have pl : 0 < (L:ℝ) := by unfold L b Hatch.scale; push_cast; positivity
  let m := (1+unit A)*δ
  have nm : 0 ≤ u+m := by unfold m unit; positivity
  have xt : (T:ℝ) = (L:ℝ)*t := by
    unfold T L b n Hatch.scale
    rw [t0,z0,pe]
    unfold unit
    push_cast
    field_simp
  have em : (((Hatch.scale+A)*Hatch.scale*b:ℕ):ℝ)=(L:ℝ)*m := by
    unfold L b m Hatch.scale unit
    rw [pe]
    push_cast
    field_simp
  have xu : (L:ℝ)*(u+m) ≤ X := by
    have g : Hatch.scale*(b^2+Hatch.scale^2)+c*n^2 ≤ X+(Hatch.scale*(b*(Hatch.scale*Z+n)+(Hatch.scale*Z)^2)+k*Hatch.scale^2) :=
      by unfold X; omega
    have a : (L:ℝ)*(u+m) ≤ (L:ℝ)*(1-δ+δ^2-2*t-z^2+unit c*t^2-unit k*δ^2+m) :=
      mul_le_mul_of_nonneg_left (by linarith only [paid]) pl.le
    apply a.trans
    unfold Hatch.scale at g
    rify at g
    have h : (L:ℝ)*(1-δ+δ^2-2*t-z^2+unit c*t^2-unit k*δ^2+m) +
        (100000*((b:ℝ)*(100000*Z+n)+(100000*Z:ℝ)^2)+k*(100000:ℝ)^2) =
        100000*((b:ℝ)^2+100000^2)+c*(n:ℝ)^2 := by
      unfold L b n Hatch.scale m
      rw [t0,z0,pe]
      unfold unit
      push_cast
      field_simp
      ring
    linarith only [h,g]
  have ok' := of_decide_eq_true ok
  constructor
  · have g : 1000*X+1530*T ≤ 1026*L := ok'.1
    push_cast at em
    rify at g
    change u+m+1.53*t ≤ 1.026
    apply le_of_mul_le_mul_left _ pl
    linarith only [xt,xu,g]
  exact result p e pl pr xt nm xu ok'.2

theorem launch (cert : ∀ i, Forest.Holds δ i) [Fintype V] [Fintype W] (h : WeightSys G X w l δ (a+1))
    (box : Box G X w l δ) (gap : Sharp.Gap X l) (ir : Iris.Bound G X w l δ) (la : 5 ≤ a)
    (p : Span δ) (rate : (r:ℝ)*δ=1)
    (en : energy G X w (a+1) ≤ 1-δ+δ^2) (lt : lengthCost X w l = 0)
    (size : (∑ i ∈ X,w i) = ((a+1:ℕ):ℝ)+δ)
    (hx : x ∈ X) (n : (∑ i ∈ row G X x,w i) = 1+z)
    (nz : 1 ≤ Z) (z0 : z=(Z:ℝ)*δ) (ok : price r Z A c k)
    (v : D.Valid G (row G X x) w δ)
    (eq : D.total = z+unit A*δ)
    (bonus : (4-unit c)*D.total^2 + unit k*δ^2 ≤
      D.returned G (row G X x)+gone G (row G X x) (w-D.pay)+
      2*D.margin (row G X x) w (surplus G X w z)) : False := by
  have pa : 0 < a := by omega
  have sub := row_sub G X x
  obtain ⟨R,er,s⟩ := v.save_order
  have t := v.ordered_step h hx er
  obtain ⟨u,uc⟩ := check p rate ok (t.energy_nn pa) z0 eq (by
    linarith only [v.ordered_drop sub h.pos.nn a n (R:=R) s,bonus,en])
  have line := v.new_length sub w l
  have ef := Climb.def_le h sub v
  have nt := v.defect_nn (fun i hi => h.len _ (sub hi))
  rw [lt] at line ef
  rw [le_antisymm ef nt,zero_add,sub_zero] at line
  have norm : ((a+1:ℕ):ℝ)+δ-(1+z)+D.total-(a:ℝ)=(1+unit A)*δ := by
    rw [eq,Nat.cast_add,Nat.cast_one]
    ring
  have ge : (a:ℝ) ≤ ∑ i ∈ (X\row G X x).disjSum D.E,D.newW w i := by
    rw [D.new_total sub,size,n]
    linarith only [norm,show 0 ≤ (1+unit A)*δ by unfold unit;have := p.pd;positivity]
  have sm : full δ (energy (D.ordered G R) ((X\row G X x).disjSum D.E) (D.newW w) a+
      (1+unit A)*δ) D.total * δ ≤ D.total := by
    rw [eq] at *
    linarith only [mul_le_mul_of_nonneg_right uc.le p.pd.le,z0,
      mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ Z by exact_mod_cast nz) p.pd.le]
  have claim := cert a t (v.box box sub R) (gap.update v.toReady sub) (ir.step v.toReady sub h.len R) pa ge (by
    unfold Forest.Safe Glacier.value
    rw [line,D.new_total sub,size,n,norm]
    exact ⟨u,entry p v.total_nn u sm⟩)
  unfold Forest.Target Glacier.value at claim
  rw [line,D.new_total sub,size,n,norm,high a la] at claim
  exact (not_le.mpr (mul_lt_mul_of_pos_left uc p.pd)) (by linarith only [claim])



open Gem Local617 Quartz
variable {N : SimpleGraph V} {H : ℕ}

def gate (r Z : ℕ) : Gate := fun A E => price r Z A 400000 E

lemma first (cert : ∀ i, Forest.Holds δ i) [Fintype V] (M : Core N r X (a+1)) (la : 5 ≤ a)
    (p : Span δ) (rate : (r:ℝ)*δ=1) (nz : 1 ≤ Z)
    (mi : ∀ i ∈ X,r+Z ≤ deg N X i+1) (f : Few N X r H) :
    Pivot N X r Z H (a+1) δ (gate r Z) := by
  have pr : (0:ℝ) < r := pos_of_mul_pos_left (by linarith only [rate] : 0 < (r:ℝ)*δ) p.pd.le
  have pd := p.pd
  have ud := p.ud
  refine ⟨M,nz,pd,by linarith,rate,mi,f,?_⟩
  obtain ⟨h,size,L,en⟩ := initial M rate
  intro x hx n A E valid cr
  obtain ⟨W,i,D,v,eq,bonus⟩ := cr
  rw [← fromGraph_row N hx] at n v bonus
  have count : (∑ _j ∈ Packet617.row (fromGraph N) X x,δ) = 1+(Z:ℝ)*δ := by
    rw [sum_const,nsmul_eq_mul,n,Nat.cast_add,add_mul,rate]
  refine launch cert h ((Initial.density M.pal (by have := M.hr; omega) rate).box X)
    (Sharp.Gap.one _) (Iris.root M pd rate) la p rate en L size hx count nz rfl valid v ?_ ?_
  · rw [eq]
    unfold Wall.unit
    push_cast
    ring
  rw [show Wall.unit 400000=4 by norm_num [Wall.unit],sub_self,zero_mul,zero_add]
  have e : D.margin (Packet617.row (fromGraph N) X x) (fun _ => δ)
      (surplus (fromGraph N) X (fun _ => δ) (Z*δ)) =
      D.margin (Packet617.row (fromGraph N) X x) (fun _ => δ)
        (fun i => δ*excess N X r Z i) := by
    exact sum_congr rfl fun i hi => by rw [excess_eq rate (row_sub _ _ _ hi)]
  rw [e,mul_comm (Wall.unit E)]
  exact bonus




end Cherry
end
end Packet617

end Bounty
