import Conjectures.Goldbach.FqMonicThreeIrreducibles.FiniteCanon
import Conjectures.Goldbach.FqMonicThreeIrreducibles.FiniteLogic



open Polynomial FqSmallGate FqMonicThreeOrbit
open Polynomial FqMonicThreeOrbit

namespace FqFiniteCenter.Five
abbrev K:=ZMod 5
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
def normal (a b c d:K) : Prop :=
  (a=1 ∧ b=0) ∨ (a=0 ∧ ((b≠0 ∧ c=0) ∨ (b=0 ∧ (c=0 ∨ d=0))))
instance (a b c d:K) : Decidable (normal a b c d) := by unfold normal;infer_instance
def t4 (v w A:K) := v*(A+10*w)
def t3 (v w A B:K) := v^2*(B+4*w*A+20*w^2)
def t2 (v w A B C:K) := v^3*(C+3*w*B+6*w^2*A+20*w^3)
def t1 (v w A B C D:K) := v^4*(D+2*w*C+3*w^2*B+4*w^3*A+10*w^4)
set_option maxHeartbeats 1000000 in
private theorem normalize : ∀ A B C D:K, ∃ v w:K, v≠0 ∧
    normal (t4 v w A) (t3 v w A B) (t2 v w A B C) (t1 v w A B C D) := by
  decide

theorem normalized_low
    (solve:∀ p:K[X],p.natDegree=5 → p.coeff 5=2 →
      normal (p.coeff 4) (p.coeff 3) (p.coeff 2) (p.coeff 1) → splitInto 5 p)
    (p:K[X]) (hd:p.natDegree=5) (hp:p.coeff 5=2) : splitInto 5 p := by
  obtain ⟨v,b,hv,hn⟩ := normalize (p.coeff 4) (p.coeff 3) (p.coeff 2) (p.coeff 1)
  let g:=affine 5 v⁻¹ b p
  have coef (i:ℕ) (hi:i≤5) : g.coeff i=v^(5-i)*∑ j∈Finset.range 6,
        p.coeff j*(b^(j-i)*(j.choose i:K)) := by
    rw [←hd] at hi
    simpa only [g,hd] using (row_eq 5 (inv_ne_zero hv) b p i).symm.trans
      (row_inv 5 hv b p (i:=i) (hd ▸ hi))
  have g5 : g.coeff 5=2 := by
    rw [coef 5 (by decide)]
    norm_num [Finset.sum_range_succ,Nat.choose,hp]
  have g4 : g.coeff 4=t4 v b (p.coeff 4) := by
    rw [coef 4 (by decide)];norm_num [t4,Finset.sum_range_succ,Nat.choose,hp]; ring_nf; exact Or.inl trivial
  have g3 : g.coeff 3=t3 v b (p.coeff 4) (p.coeff 3) := by
    rw [coef 3 (by decide)];norm_num [t3,Finset.sum_range_succ,Nat.choose,hp]; ring_nf; exact Or.inl trivial
  have g2 : g.coeff 2=t2 v b (p.coeff 4) (p.coeff 3) (p.coeff 2) := by
    rw [coef 2 (by decide)];norm_num [t2,Finset.sum_range_succ,Nat.choose,hp]; ring_nf; exact Or.inl trivial
  have g1 : g.coeff 1=t1 v b (p.coeff 4) (p.coeff 3) (p.coeff 2) (p.coeff 1) := by
    rw [coef 1 (by decide)];norm_num [t1,Finset.sum_range_succ,Nat.choose,hp]; ring_nf; exact Or.inl trivial
  apply unsplitAffine (inv_ne_zero hv) b p
  apply solve g ((natDegree_affine 5 (inv_ne_zero hv) b p).trans hd) g5
  rw [g4,g3,g2,g1]
  exact hn
end FqFiniteCenter.Five

open Polynomial FqMonicThreeOrbit
namespace FqFiniteCenter
variable {q:ℕ} [Fact q.Prime]

theorem split_of_one_row (s c d t v b:ℕ) (hv:(v:ZMod q)≠0)
    (lc:Irreducible (wordPoly q s c)) (ld:Irreducible (wordPoly q s d))
    (p:(ZMod q)[X]) (pd:p.natDegree=s) (hp:p.coeff s=2)
    (hr:∀i:Fin s, (rowN q s c v b i.val+rowN q s d v b i.val) % q=digitNat q t i.val)
    (ht:∀i:Fin s, digit q t i.val=p.coeff i.val) : splitInto s p := by
  let A : Seed (ZMod q) s := ⟨wordPoly q s c,word_monic ..,word_degree ..,lc⟩
  let B : Seed (ZMod q) s := ⟨wordPoly q s d,word_monic ..,word_degree ..,ld⟩
  let g:= A.applyAffine ((v:ZMod q)⁻¹) b (inv_ne_zero hv)
  let h:= B.applyAffine ((v:ZMod q)⁻¹) b (inv_ne_zero hv)
  have low (i:Fin s) : g.val.coeff i.val+h.val.coeff i.val=p.coeff i.val := by
    change (affine s _ _ (wordPoly q s c)).coeff i.val+(affine s _ _ (wordPoly q s d)).coeff i.val=_
    rw [←row_eq s (inv_ne_zero hv),←row_eq s (inv_ne_zero hv),
      transport_numRow _ _ hv _ i.isLt.le,transport_numRow _ _ hv _ i.isLt.le,
      ←cast_rowN,←cast_rowN,←Nat.cast_add]
    exact (zmod_of_mod_eq (hr i)).trans (ht i)
  refine ⟨g,h,?_⟩
  ext j;rw [coeff_add]
  by_cases hl:j<s
  · exact (low ⟨j,hl⟩).symm
  by_cases eq:j=s
  · subst j
    have hg:g.val.coeff s=1 := (congrArg g.val.coeff g.deg.symm).trans g.monic.coeff_natDegree
    have hh:h.val.coeff s=1 := (congrArg h.val.coeff h.deg.symm).trans h.monic.coeff_natDegree
    rw [hp,hg,hh];ring
  · rw [coeff_eq_zero_of_natDegree_lt (show p.natDegree<j by omega),
      coeff_eq_zero_of_natDegree_lt (show g.val.natDegree<j by rw [g.deg];omega),
      coeff_eq_zero_of_natDegree_lt (show h.val.natDegree<j by rw [h.deg];omega),add_zero]
end FqFiniteCenter

namespace FqCertV3.MidFast
open FqMonicThreeOrbit
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
def ix (d j:ℕ) : ℕ := if j=1 then 0 else if d=8 ∧ j=2 then 1 else if d=8 then 2 else 1
def cnt (d:ℕ) : ℕ := if d=8 then 3 else 2
def u (d h w j:ℕ) := blobGet w h (5*d+ix d j)
def v (d h w j:ℕ) := blobGet w h (5*d+cnt d+ix d j)
def test (d h c w:ℕ) : Prop := FastCheck 5 d c (blobE d h w) (blobR d h w) (u d h w) (v d h w)
instance (d h c w:ℕ):Decidable (test d h c w) := by unfold test FastCheck XCheck DCheck BezCheck;infer_instance
theorem ok {d h c w:ℕ} (dp:2≤d) (source:test d h c w) : Irreducible (wordPoly 5 d c) :=
  irr_of_fast d c _ _ _ _ dp source
end FqCertV3.MidFast

namespace FqCertV3.FiveHigh8
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
private def codeA : Array ℕ := #[
0x88cb864983dc81677ef77c857a2e5f3b5cd25a6f57e555765303509f4e234bbb493f46cf445f41ed3f833d25160e138e111e0eb80c4a09c6075604e502730002,
0x9c4499d2975f94f4927d900e8d9c8b2c]
def code : ℕ→ℕ := fixedWidth 16 codeA
private def selA : Array ℕ := #[
0x6557c58d4a4c5183fcf5370c32a8913acd22e4a021cf035cbe2948c398cd2d09b208691403707805,
0xeefa2e2770d5f3ec970cbcedab06a8a3e767bdd66f5a462e6c94e3a88608976448ae127e5e071dae,
0xdeb5cd0f2ac46f8d8748cbf16bf7d9f03a7e3b75b7ec6ab6949ef66d3734c6f02f8fcaec798dffd4,
0xea38fdda6793a3587203795cc6cd9a605ea745b867d8698a498c2177f96853d3647504f7bc5eb393,
0x5a5504dd1e4166b94a3988207b82c7aba959f3e2f27b0e5f7ed7744caf12be765d3333c6b01f6bc1,
0x80073e0df318ad250ec34cba284883d0db308a9241e6735b466d827b9d56f1a362a6392a31861ff,
0x765c069d8e9be568f62482e5f91a2d851fb789c96c1975f96553133469013a0cf2d89d2106b14839,
0xc0fe4f2fb2e6780f5bbde938bdcb59d0327c3af5b72c3aaa919e369d4337c7b05f9bcded39be09f2,
0xea790ddee1b22afa5a7df87c8ebf96df7d8effa6e3774d6f42ca710bdedeb16aca4e7ad9f4ecd71c,
0x79dce6d59c60ded751bb689899924b8ca198016a5453847d06d7b45cb313beb64d2f32c6700f6fc2,
0x859fd1b4540ec22024f6374c42ac923b4d42eca2224f3368c12a08f3a8d12e09f21a6a9463887e06,
0xf3bb5e7383f57bce8f8adc5e472db26658059d4e4d51c40df075dbe6958c9b6548ee22826619222f,
0xdf35fd1b2dc52fbd8f4acc718bffdcf0faae4778d633fc9b0dbd2dbb0aa9a4277dab51ce31fc1be7,
0x8de1e815e873db6675847b1d36e9a1622659323386a015ad524e52041ee2b26b0a5e7ef83c7ebb95,
0x9c2578fa25830ee354bc28c8a3c8d9300a7238e7338b5270831a8510e01f018f9380c72b8959a650,
0xe4b79b8ecaac6989ffdff1bade537b97a458b2137e9e1721af6597d5914b4c919401f3769c16a18f,
0x93e36876047a5d06dd9e615eb749b96818799a4d8d21b80b60d1f2ec56fcd8b49cc317bfbddf13ab,
0x408f1360bf2988d3a4d02dc9e2146c14c3a084083dcde314ac24cef358bd2908b5b1534e92142268,
0xecf9ae07d7efba5e33737c5d86fda66366e9563c88e0a982478ba157f1e3729b16617f5994d4d11b,
0x35ad0728c3ef6b76c4aae929e768d3f36c7704f97cc]
def sel : ℕ→ℕ := fixedWidth 10 selA
def ix (i:ℕ) := sel i/25 % 40
def v (i:ℕ) := digitNat 5 (sel i) 1
def b (i:ℕ) := digitNat 5 (sel i) 0
def rowTest (i:ℕ) : Prop := (v i:ZMod 5) ≠ 0 ∧ ∀ j: Fin 4,
  (rowN 5 8 (code (ix i)) (v i) (b i) (4+j.val)) % 5=digitNat 5 i j.val
instance (i:ℕ) : Decidable (rowTest i) := by unfold rowTest; infer_instance
end FqCertV3.FiveHigh8


open Polynomial FqSmallGate FqMonicThreeOrbit
namespace FqCertV3.FiveHigh8
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
def proved (i:ℕ) : Prop := Irreducible (wordPoly 5 8 (code i))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem z0 : span proved 0 1 := span_one (MidFast.ok (d:=8) (h:=19) (c:=2) (w:=0x2625a2625a265480000c0001809c70493e0003c186a00014030d400028061a800032625a0f424061a80271000fa000640002800014c4b41e8480c35004e2001f4000c8000500002989683d090186a009c4003e800190000a000047270e2dc6c124f80753002ee0012c000780003) (by decide) (by decide))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem z1 : span proved 1 1 := span_one (MidFast.ok (d:=8) (h:=19) (c:=627) (w:=0x2635426354989680000c0001802740493e0003c186a00014030d400028061a8027572af62ddfc125980757728082dcd01252007544c4b41e8480c35004e2001f4000c800050000298d503d2201874009c8729022dd3412548075598b5c3d158186f009c698c563d1bc1871809c7) (by decide) (by decide))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem z2 : span proved 2 1 := span_one (MidFast.ok (d:=8) (h:=19) (c:=1253) (w:=0x9913cc62b26354000080001009c6030d400028186a000140493e0003c061a804e3729fc2dd9812570075698a623d0f4186c809c57270e2dc6c124f80753002ee0012c00078000398c563d1bc1871809c798b5c3d158186f009c6263540f488061d00272729022dd34125480755) (by decide) (by decide))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem z3 : span proved 3 1 := span_one (MidFast.ok (d:=8) (h:=19) (c:=1878) (w:=0x99524c5ae98d5000008000100273030d400028186a000140493e0003c061a80754729022dd34125480755263540f488061d002727270e2dc6c124f80753002ee0012c00078000398b5c3d158186f009c62644e0f4ec061f80273266420f5b40624802754c6a81e9100c3a004e4) (by decide) (by decide))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem z4 : span proved 4 1 := span_one (MidFast.ok (d:=8) (h:=19) (c:=2502) (w:=0x26298a63d1001f40000c0001800030493e0003c186a00014030d400028061a809c8728082dcd01252007544c5ae1e8ac0c37804e34c4b41e8480c35004e2001f4000c800050000298a623d0f4186c809c54c6a81e9100c3a004e498c563d1bc1871809c7265480f550062200274) (by decide) (by decide))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem z5 : span proved 5 1 := span_one (MidFast.ok (d:=8) (h:=19) (c:=3146) (w:=0x16bfa22a9b737b0091d85de0804e330c1061f9e88db9062859a0ebaab4061ac4b241b7a93b8eedf5b4c1009041b1d5d90bf3d2d72479674d339b2ca448c640584b38c975569c8f258544bd2361915c657c4296ab163e0e45d94c6bc00a981bcd08b8536b0215f316547a28830dd) (by decide) (by decide))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem z6 : span proved 6 1 := span_one (MidFast.ok (d:=8) (h:=19) (c:=3768) (w:=0xecc45818954bde0dfb84e3d009498090c61dd6bf6504c980e7e4d01f4061ac8dc6b6e48df8c6ba4f373543c990aea160de7d969570ca910886cde4cacd28fef11d9ada03e9da987d92b62ab65c060f19c2b077424324dd75adb2965b16c96525c7875839b2916e810929a03aa4) (by decide) (by decide))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem z7 : span proved 7 1 := span_one (MidFast.ok (d:=8) (h:=19) (c:=4382) (w:=0x2815e2407982cfe3b328216b8065c0bda89fa76d56c432524cfc37ab7c061a9c48a0b50404869cf7c4524d41ed467851efc21fae65983a23ce40e5293a53a18b573fd6f56fdf2b2261153f8c1ad150aba22956e5daf4be8d50ff16d8c512a8100d3866bb747575f8388c9b0383e) (by decide) (by decide))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem z8 : span proved 8 1 := span_one (MidFast.ok (d:=8) (h:=19) (c:=5006) (w:=0x171f822eab35bf83a2740dd380b3cb4a93564cc54761d4963f90234ce4061ab9590b0de8e011e20b3c68071c3360b47e64eb227cf5ac2e6de9e8d97a3a855b3ab08074699ca91f4a88c57747af6825f2a32610e58d5debd45942c96ffa3c664ab5e0448c4ead7504788683035ce) (by decide) (by decide))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem z9 : span proved 9 1 := span_one (MidFast.ok (d:=8) (h:=19) (c:=5646) (w:=0x4d4e2a33d003f00d6b46aa1000016cdf60931d31414ac075823060674061ac2c958cab0d2708542d27bb681d8033f00af8e8463974ee1151dad51b2552f355285f100c0cebe8f019060a42ea0841d9f0b23f9e5b2d0b7edd1883209cf3dbbd13c586e4f27ed740a7880430334e) (by decide) (by decide))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem z10 : span proved 10 1 := span_one (MidFast.ok (d:=8) (h:=19) (c:=15653) (w:=0x9eb38010901c7a000080033000664e10698b84186a00014789b0e5628061a841eb01a5e00a8c00438001b27ad80fdf0a50c8420578ad230455323107a7a5266620f5dcac50b7829ba5a3e42675308fbad4e0341f34949d5883ef034c60151ddc950bea22c70e11c6e63590f48a) (by decide) (by decide))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem z11 : span proved 11 1 := span_one (MidFast.ok (d:=8) (h:=19) (c:=16259) (w:=0xd065c783563fca13f3c3477008887f34caa10e81b64d33aa1882f5704061a967eba7a0a91e8cb99040168b0f1774c86f2585e5bd950267bcf03186151af579a672829eae0d7c5fba6a2da3e976a7c126e6987958d2a46fe327e414329361451af58712f02d460121e7af88fdfd) (by decide) (by decide))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem z12 : span proved 12 1 := span_one (MidFast.ok (d:=8) (h:=19) (c:=16877) (w:=0x27b7f80087757f60000c0027004fe4f592e5614186a000147707498b98061a8b9c09be383e5b274b38fb7b75bca2f18412d680789774482fb526ed78f92375ada2f125317307a2e2ad961123d43fe881999a2e03dac275a60fbdc4df3a1f2e5ca458b74f9bd3e3e54e74b10fb7a) (by decide) (by decide))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem z13 : span proved 13 1 := span_one (MidFast.ok (d:=8) (h:=19) (c:=17503) (w:=0x9f6c826a27292a0000803c38052f27ac452e40186a000149eb113a790061a8f938063b0027e09f3303fae2972a10944a4d5841ef510e0206c00cf8005309ef163f93e74f20fb944e1101f3a1c9cd8b71f4c5ae1e8ac0c37804e3771462fa1c130d8079f7725e2fa8e6e940f908) (by decide) (by decide))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem z14 : span proved 14 1 := span_one (MidFast.ok (d:=8) (h:=19) (c:=18127) (w:=0x27b02bc46f9a5c40000c5bc1002bf789ce55d20186a000144e11b378b0061a8054927be60fe5de2eb8c12b4c6c61e91cabe5044c298d783d231d67f8bc33743742e7ca6f160f93c75bde2f18e6f548f95575be82f190b149046ea789ba303e531ac87a455295e2108e687c0f698) (by decide) (by decide))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem z15 : span proved 15 1 := span_one (MidFast.ok (d:=8) (h:=19) (c:=18751) (w:=0xced994a0da8426144b4884a0044d016b429d80155a4fc0902c7883430061a9724d813108094a8e75b856ead4aee22d45a78cda3e4708afd05c65359684e577010fca906863df3d90b71676648fc2839819fd2e8cd5559a3c49ba69df8b7f344994a9d14372dd4395edc76124fc) (by decide) (by decide))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem z16 : span proved 16 1 := span_one (MidFast.ok (d:=8) (h:=19) (c:=19387) (w:=0x271f7340170d358187fc176c8023862fd6b3141c380a13209494e1c5c4061ad22de70a4e2d0edcca69f894a34f36f54254e246402648c677af16a14890d59a5168dcd438b8a8b1aae9ab2327cf618062700276000fc0a08d9808aa04eee04757566b15fb13bff354a2f50312ece) (by decide) (by decide))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem z17 : span proved 17 1 := span_one (MidFast.ok (d:=8) (h:=19) (c:=20003) (w:=0x619d9ca21c562001d0457b801339948f07a08232792aee2fc3cc1514061adebc6bcd588bdd5f830348d5aba7c44a981b7713f943016e636f8c82cacf3a39c68b6e6582a29db747a6bd61e66ee33de12825a109c87cdf0319a0180b8280a2e8f36b853ead2a772892eec092c4d) (by decide) (by decide))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem z18 : span proved 18 1 := span_one (MidFast.ok (d:=8) (h:=19) (c:=20639) (w:=0x8131bf90d47bea007f03f1580aa92524b5c20436e803cca0349280e38061abc4983ec0546db082be0344c77a7b1c8e91278d226397350ca34a11dbb51a23b926f5e0101c72aa35110e3349525c25c67621c2f498ff21de9d8d5dba6968ba00b8c2aca098832d643d6e8c9129ea) (by decide) (by decide))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem z19 : span proved 19 1 := span_one (MidFast.ok (d:=8) (h:=19) (c:=21251) (w:=0x1abc54ca4eb2dce02e5451ba803a37ae7c18ed24566026d655328d1d68061ac555a43a68a9070e34751174709346d9ac2bd7bc5c73ed72f9fd503a9bdf1240ffaf7cd1a3ad1e7343292264ac1679ac41a469daa771f9eb40d87404b4c41e1e9e4f2b34715d05555492e2909276d) (by decide) (by decide))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem z20 : span proved 20 1 := span_one (MidFast.ok (d:=8) (h:=19) (c:=21878) (w:=0x10835ec4cba614004a821660032c8d3e127c3d8edb90bd8394f893c1c061aa3c867e01f5f4e52da7971af59cee717002d601546a7fd58d136c53af9578857a0f4ff452783d29d1210ba4e8681f6914ed47fb1d5ffb2ecb392b7b269d74ea8e5d0e5a5a24ae5efa4bebdec918c5) (by decide) (by decide))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem z21 : span proved 21 1 := span_one (MidFast.ok (d:=8) (h:=19) (c:=22501) (w:=0x18df49eb178106a25a64021f8073b0c15c9b8805f2ddaeb6b5e240c5c0061a973bb59fb512656c7525dbdc45e7efb1b5a117d59f6223fcecd819a2a8a4119a7e03dcc018b84fc7dbdeeb78c12f043a266aa5fb76f2caf2894aa643e44ef80d46338ce7051f602ebb1ed65b9228b) (by decide) (by decide))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem z22 : span proved 22 1 := span_one (MidFast.ok (d:=8) (h:=19) (c:=23151) (w:=0x7604c69630cd0001af8552780227b43eecb562e4a0052c1a36dc7f6d0061a80cbe77b5f1eab190161e34b5b0de718cc2d6b8122b9fefc3ff9819973b91117d3ae90e4feda1a6a9a0e4c405b9d8cb0bd1e2d22afdc3243060e79c753f6ccd7cf3915140bb85ab28a1ed13b1207e) (by decide) (by decide))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem z23 : span proved 23 1 := span_one (MidFast.ok (d:=8) (h:=19) (c:=23762) (w:=0xff22c11ba3bb301e9f04d1700b84121981b549cc79bef54928ea72fbc061aa914737116f5e79a4de8a8599a79f7d3f1b52a1b320a2abedf46a1910d88fc4be3aad4c8e5f799d430a54ef2a8ad9e1c94cb1d51f38dfaf5f7ca27d6522558a6ae2ee5e861957171b0b6ca4991db7) (by decide) (by decide))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem z24 : span proved 24 1 := span_one (MidFast.ok (d:=8) (h:=19) (c:=24379) (w:=0x129c2aa3ea4c2b2089c094b180a8153b7a2cb89ddd70f04a55b272d880061a8aa152af2d001210136be56a90136c83560e20b4c3d151b2087140360cfeb11ff7b3c40e5b1046d508bd8037f00166013e85307d901ad501db2a3e5a8ef8439309e9f53a59706090bf92c40491b35) (by decide) (by decide))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem z25 : span proved 25 1 := span_one (MidFast.ok (d:=8) (h:=19) (c:=31278) (w:=0xa4ce14a28062a200008016b8001b75be8038a4186a0001450f000c544061a8c0fc4f98e1fd6e62de8f4599ba463e41dca480b7509a1dc3da59ca098b7379a1d23da5418a8809dd003f200195cfe30b98e2635e0f48dd6028bc014f7901fca0b185047029ef023f935cac28b781) (by decide) (by decide))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem z26 : span proved 26 1 := span_one (MidFast.ok (d:=8) (h:=19) (c:=31877) (w:=0x275a3bb8302acb00000c1e9f00a2b9ed189f2f4186a0001427dd0ee2dc061a807882972a109467b0c8fe057290c2dd393de407f2898a763d0fe6f8b8f96b5120220735dc5b8be8b789ba303e53da307f0e4e1101f3a1380d07cd2774522fb54999a83d7175af82f131e2350c0e2) (by decide) (by decide))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem z27 : span proved 27 1 := span_one (MidFast.ok (d:=8) (h:=19) (c:=32503) (w:=0xa54880cc69ed1800008027e802d773f78a1fe0186a000145265ceb5f0061a8be8704c3601e7dd0df8b9f39a5e23dbf54386881694df121f2d40c78804fd2972010941d6be0bc4c4f6a01fc42625c8f425728082dcd0125200754743602e7c01298007705285a21025dc180be70) (by decide) (by decide))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem z28 : span proved 28 1 := span_one (MidFast.ok (d:=8) (h:=19) (c:=33127) (w:=0x27526801f901c700000c003380067293564c8c4186a000149d2b1318e8061a846e89ec143f809437f081664e1061f39c0c7d804ff7407c2e6993de187f274e0201f342631d0f47227dd00ff20abe7844c32acba111e5d6780bc304f88a1fd06635b8f48b27dda0ff25d6000bc00) (by decide) (by decide))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem z29 : span proved 29 1 := span_one (MidFast.ok (d:=8) (h:=19) (c:=33756) (w:=0xf55c50df95fd4a438f88db0008fd03f9ed175a687c94f839b69751c78061a9ba1f56014b84e4ee4650c156af2555fa12e903dcb118b7b35149c5f2d625a6d1b0c0ee6a38f5baffba4628e231636ed77fb22ffe51046954fdf25592363651165f2d8f2df06126026ddd01a0b9a4) (by decide) (by decide))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem z30 : span proved 30 1 := span_one (MidFast.ok (d:=8) (h:=19) (c:=34377) (w:=0x2b3c931175b302a0b6b878af8039bb7fe0f8f300cb58ec4c5153479804061aaa11daf36c960aa90f0a52ce0edececa905eaa134dc3139a66b2a9c855f24a6fe8ec0780f300d0b0c49c7ab137846e33c3694196cb0fe046cc168597c5d71b82a3ed458fc7b8d357464643dd0e7f2) (by decide) (by decide))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem z31 : span proved 31 1 := span_one (MidFast.ok (d:=8) (h:=19) (c:=35019) (w:=0x2f6225ce071bd401c8a45af6801302d09013e8294c421db269fdcc201c061ad1881955ff661608f3c148c508382ed6ac5ef7bcc108b891215559a699b3a9a1968d706d8403c3513447e545bbd288f3d375420ce5e4a1527f9d3e90bb2a9b1218954546b296879668da5c5b0f1be) (by decide) (by decide))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem z32 : span proved 32 1 := span_one (MidFast.ok (d:=8) (h:=19) (c:=35628) (w:=0x21ba6c6085887703a7ac32120068d70f6642df17e15d0b2eafd9cfd1f0061a861eb2c12f4b1b12af2077942ac8c645d9556a2e31a127a45aa4a9735def3046734602c5fa3e4636567b506cdda86159026f5215507ab23d3db33a0601cebd144f0ea5093c6b8c55849e562a0ef44) (by decide) (by decide))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem z33 : span proved 33 1 := span_one (MidFast.ok (d:=8) (h:=19) (c:=36252) (w:=0x35c9abd9baa5f00c17841630041d0f054175a2a188a84861771364220061a84bfb4d56c1eef8b31f047a69ffe88fb58c1b6aa9005c76f52be52d063d5bc8d5d51f22ec84411ce8510955a612dff6a3467a37697b59a46670e8f6265b14c5bc84f1cdd8f48d374739e50120ecd4) (by decide) (by decide))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem z34 : span proved 34 1 := span_one (MidFast.ok (d:=8) (h:=19) (c:=36878) (w:=0x2a97318754899803293457a18060b507eadf18e2c8cc0ea4670031609c061a8fc72736182e27012761555e0888d404ec801fa8d4c61b1351a91b4169bcf10b1faeb6822c13c86773d3fd462292839984ffa6575297e6cc2a4ba4b1e41e4cada9875deeb625f7d3929249f50ea62) (by decide) (by decide))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem z35 : span proved 35 1 := span_one (MidFast.ok (d:=8) (h:=19) (c:=37501) (w:=0x1526c5989324a3204260284e800a628ca480212e53888cf48485695f3c061aad6173a6f6175fc0959ba5ea8b9eb64c05b88d4155c8e67f21818f66a862914ced55aeed2be7d1f5e20c8ce6661aaa18aaa77889d18c2641641ec2f2e7be66360ca043f2fbb5d472e396255b0dbbe) (by decide) (by decide))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem z36 : span proved 36 1 := span_one (MidFast.ok (d:=8) (h:=19) (c:=38132) (w:=0x1b965d01c26e88a0faac41a180805a1f5b0cce17b6daa89f62044c44e4061ac851eb1cac8b995e9eadb41f6ec802c5013c11d6e9a96e9ed0ec17de9c39f41b0c89f605889cd43f5b817722acda4b7d4f3321faea2c24411a96901a584d7b31c97adb94a38b5f520a963df48e595) (by decide) (by decide))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem z37 : span proved 37 1 := span_one (MidFast.ok (d:=8) (h:=19) (c:=38751) (w:=0x26a45041600cfe4005800d16802271bf7e85a62d6c8806f55a12ee7be4061aa16e3a22d17d662440c8e805789b8810d8339f014a69e79b27722cf7f4c005b334447ae9cf7c8b9659b45126c619f841ac6956f1676076826d4a3a23ffe14641afa56c87ea693b11225e37aa8e311) (by decide) (by decide))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem z38 : span proved 38 1 := span_one (MidFast.ok (d:=8) (h:=19) (c:=39378) (w:=0x29915cfd1a4707a37cc839df80a6b25ccc46efd2f9dbebab1bff0939d0061ac7a473d304b0930ed609a03d32df4fcc550bdb16f65a763442f48a30318eb333a794d67d273a3dabe8ce1320c619d9a8a571992f03d46148b5566756d15d04cc23929c855a3d77301022318b0e09e) (by decide) (by decide))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem z39 : span proved 39 1 := span_one (MidFast.ok (d:=8) (h:=19) (c:=40004) (w:=0x19c8a0a0ad815a6445d000fa8070cb13c75b48427f5c47b9ac47e0b848061a98065099c257570c3d32a37f5d0f22539539794208ab0ed1732f6464fc4f0a8ff843996817094ee2493f287f6aa8d045f3e69107f138aac84411ce827b72b46fd72c2435031aecef2f2a2b6e0de2c) (by decide) (by decide))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem irrs : ∀i:Fin 40,proved i.val := by
  have h : span proved 0 40 := bisect (bisect (bisect (bisect (bisect (z0) (z1)) (bisect (z2) (bisect (z3) (z4)))) (bisect (bisect (z5) (z6)) (bisect (z7) (bisect (z8) (z9))))) (bisect (bisect (bisect (z10) (z11)) (bisect (z12) (bisect (z13) (z14)))) (bisect (bisect (z15) (z16)) (bisect (z17) (bisect (z18) (z19)))))) (bisect (bisect (bisect (bisect (z20) (z21)) (bisect (z22) (bisect (z23) (z24)))) (bisect (bisect (z25) (z26)) (bisect (z27) (bisect (z28) (z29))))) (bisect (bisect (bisect (z30) (z31)) (bisect (z32) (bisect (z33) (z34)))) (bisect (bisect (z35) (z36)) (bisect (z37) (bisect (z38) (z39))))))
  simpa only [span,Nat.zero_add] using h
end FqCertV3.FiveHigh8


open Polynomial FqSmallGate FqMonicThreeOrbit
namespace FqCertV3.FiveHigh8
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem rowTestB1 : span rowTest 0 156 :=
  bisect (bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))) (bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem rowTestB2 : span rowTest 156 156 :=
  bisect (bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))) (bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem rowTestB3 : span rowTest 312 156 :=
  bisect (bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))) (bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem rowTestB4 : span rowTest 468 157 :=
  bisect (bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))) (bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem rowTestRoot : span rowTest 0 625 :=
  bisect (bisect (rowTestB1) (rowTestB2)) (bisect (rowTestB3) (rowTestB4))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem rowTestAll : ∀ i : Fin 625, rowTest i.val := by simpa only [span,Nat.zero_add] using rowTestRoot
end FqCertV3.FiveHigh8


open Polynomial FqSmallGate FqMonicThreeOrbit
namespace FqCertV3.FiveLow4
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
private def codeLA : Array ℕ := #[
0x2b131b510e0302023d180302030213090e028b0e0e031b0e03021b02098a0302,
0x3020e0302261b09]
def codeL : ℕ→ℕ := fixedWidth 8 codeLA
private def codeRA : Array ℕ := #[
0xac4206c7a110350d4251982b0982607c1f0ac1b0b81b8802b0a81b1ac18024091b0020620700c03,
0xf43d0d43f0fc2e07c35]
def codeR : ℕ→ℕ := fixedWidth 10 codeRA
private def selA : Array ℕ := #[
0x6557c58d4a4c5183fcf5370c32a8913acd22e4a021cf035cbe2948c398cd2d09b208691403707805,
0xeefa2e2770d5f3ec970cbcedab06a8a3e767bdd66f5a462e6c94e3a88608976448ae127e5e071dae,
0xdeb5cd0f2ac46f8d8748cbf16bf7d9f03a7e3b75b7ec6ab6949ef66d3734c6f02f8fcaec798dffd4,
0xe6f82f9a6793a3587203795cc6cd9a605ea745b867d8698a498c2177f96853d3647504f7bc5eb393,
0x9f2e0b1eaea57b0e5f7ef8bc9dcbd6ef7a4e2f27c3af5d6740b72c3aaa919e31ec1769d4337f37b4,
0x6d19b6f1a3629ee7566392a31861ff479055a5504df5dd132bc4af9c6b01d974cccfc1ea38fddbda,
0x80071ac523e0df318ad250a1220ec34cba36cc22a4903d0843a0cf2d89d94a39882079ad82799cd,
0x9f7c8ebf96df7e165d7e789c96c14c4cd1a40565639f2765c069e3d8920b9be5697e468b6147ec39,
0x79dce6d5897b5d46eda29924b8ca198032cc4efad7b45c6700d934bccb77f6fc2ea790b86c8abe96,
0x344b827c863a83b088091b4542ac923d8dd310893b4d42eca25453847d065aa3887e069aa5167183,
0xf63bf631f075dbe6966d9523b88a099222f859fd985b266580791cb4710359d4e4d4f3368c12a08f,
0xc62ffd8f4af0faae4778f7310bdf5bd0b299eadeb16aca4f67d3b35c7303f2fb2e6780f93a6e3774,
0x6ea3386a019964c54939481075ae699423787a05b8ac9ac2979fb7cf83c7ebb95c52fbd7f46cb731,
0x39cce2d43807c061a851380c72b8953e4ee354bc28c8a238f2364c029d847a1cf6d99d685887b1d3,
0xed79ce0fe7f39c16a18f7cdda95e3e8960c9c25e9162c84dfa5f5e1721af659194016452d3227083,
0xda34fe07e5f33b3e6bbee978cdcfd7ef3a3e2b71f5758cff26c36f49dedbb0aa9a431fc1b6ad4738,
0xeb794defdfc56fcd8347cbb62d2730c5efeeaf92de7ddf130fbdb5ad0728b76c4aae929e736c7704,
0x2b26893e36876046dd9e615e9741877add26e5a09363486e02999214216c54d3a9fee3b2ab1a63c6,
0x7c5d86fe6e9563c88e0a358bd2908b3bca6234f1360bf3a4d02dc9e2143a084081b05324cf7378c5,
0x22e855fc982475fde3729b16614d4d11b409666998d]
def sel : ℕ→ℕ := fixedWidth 10 selA
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem fromGate (k:ℕ) (h:Gate4 (digit 5 (k) 0) (digit 5 (k) 1) (digit 5 (k) 2) (digit 5 (k) 3)) : Irreducible (wordPoly 5 4 k) := by
  have h' := form4 (word_monic (q:=5) 4 k) (word_degree (q:=5) 4 k)
  have he : wordPoly 5 4 k = P4 (digit 5 (k) 0) (digit 5 (k) 1) (digit 5 (k) 2) (digit 5 (k) 3) := by norm_num [word_coeff,vals] at h'; exact h'
  rw [he]; exact irr4 h
def ix (i:ℕ) := sel i/25 % 40
def v (i:ℕ) := digitNat 5 (sel i) 1
def b (i:ℕ) := digitNat 5 (sel i) 0
def primeTest (i:ℕ) : Prop := Gate4 (digit 5 (codeL i) 0) (digit 5 (codeL i) 1) (digit 5 (codeL i) 2) (digit 5 (codeL i) 3) ∧ Gate4 (digit 5 (codeR i) 0) (digit 5 (codeR i) 1) (digit 5 (codeR i) 2) (digit 5 (codeR i) 3)
instance (i:ℕ) : Decidable (primeTest i) := by unfold primeTest Gate4; infer_instance
def rowTest (i:ℕ) : Prop := (v i:ZMod 5) ≠ 0 ∧ ∀ j:Fin 4,
  (rowN 5 4 (codeL (ix i)) (v i) (b i) j.val + rowN 5 4 (codeR (ix i)) (v i) (b i) j.val) % 5 = digitNat 5 i j.val
instance (i:ℕ) : Decidable (rowTest i) := by unfold rowTest; infer_instance
end FqCertV3.FiveLow4


open Polynomial FqSmallGate FqMonicThreeOrbit
namespace FqCertV3.FiveLow4
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem primeTestB1 : span primeTest 0 40 :=
  bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem primeTestRoot : span primeTest 0 40 :=
  primeTestB1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem primeTestAll : ∀ i : Fin 40, primeTest i.val := by simpa only [span,Nat.zero_add] using primeTestRoot
end FqCertV3.FiveLow4


open Polynomial FqSmallGate FqMonicThreeOrbit
namespace FqCertV3.FiveLow4
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem rowTestB1 : span rowTest 0 156 :=
  bisect (bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))) (bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem rowTestB2 : span rowTest 156 156 :=
  bisect (bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))) (bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem rowTestB3 : span rowTest 312 156 :=
  bisect (bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))) (bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem rowTestB4 : span rowTest 468 157 :=
  bisect (bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))) (bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem rowTestRoot : span rowTest 0 625 :=
  bisect (bisect (rowTestB1) (rowTestB2)) (bisect (rowTestB3) (rowTestB4))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem rowTestAll : ∀ i : Fin 625, rowTest i.val := by simpa only [span,Nat.zero_add] using rowTestRoot
end FqCertV3.FiveLow4


open Polynomial FqSmallGate FqMonicThreeOrbit
namespace FqCertV3.Q5N8
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem exact_three (f:(ZMod 5)[X]) (hm:f.Monic) (hn:f.natDegree=8) :
    ∃ g h k:(ZMod 5)[X],g.Monic ∧ h.Monic ∧ k.Monic ∧ Irreducible g ∧
      Irreducible h ∧ Irreducible k ∧ f=g+h+k := by
  apply cover_of_codes (q:=5) (n:=8) (s:=4) (by decide)
    (fun i:Fin 40 => FiveHigh8.code i.val) (fun i:Fin 40 => FiveLow4.codeL i.val)
    (fun i => FiveLow4.codeR i.val) _ _ _ _ _ f hm hn
  · intro i; exact FiveHigh8.irrs i
  · intro i; exact FiveLow4.fromGate _ (FiveLow4.primeTestAll i).1
  · intro i; exact FiveLow4.fromGate _ (FiveLow4.primeTestAll i).2
  · intro t
    obtain ⟨hz,hh⟩ := FiveHigh8.rowTestAll t
    refine ⟨⟨FiveHigh8.ix t.val,Nat.mod_lt _ (by decide)⟩, (FiveHigh8.v t.val:ZMod 5), (FiveHigh8.b t.val:ZMod 5), hz, ?_⟩
    intro j; rw [←cast_rowN]; exact zmod_of_mod_eq (hh j)
  · intro t
    obtain ⟨hz,hl⟩ := FiveLow4.rowTestAll t
    refine ⟨⟨FiveLow4.ix t.val,Nat.mod_lt _ (by decide)⟩, (FiveLow4.v t.val:ZMod 5), (FiveLow4.b t.val:ZMod 5), hz, ?_⟩
    intro j; rw [←cast_rowN,←cast_rowN,←Nat.cast_add]; exact zmod_of_mod_eq (hl j)
end FqCertV3.Q5N8


open Polynomial FqSmallGate FqMonicThreeOrbit
namespace FqCertV3.FiveHigh9
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
private def codeA : Array ℕ := #[
0xaae729f6ea4d12870a9eb7e6e91989f1dc1b73f81c3b46de2dab4267c2d92e261a917a745b8e56207557ad49994f5b931331b77c61a9155d8494f0f44430d5092e41886031480026,
0xc351f0117bd3cee8a2b71d2d03ab100eb7d3]
def code : ℕ→ℕ := fixedWidth 18 codeA
private def selA : Array ℕ := #[
0x6557c58d4a4c5183fcf5370c32a8913acd22e4a021cf035cbe2948c398cd2d09b208691403707805,
0xeefa2e2770d5f3ec970cbcedab06a8a3e767bdd66f5a462e6c94e3a88608976448ae127e5e071dae,
0xdeb5cd0f2ac46f8d8748cbf16bf7d9f03a7e3b75b7ec6ab6949ef66d3734c6f02f8fcaec798dffd4,
0x7b5d46ee6793a3587203795cc6cd9a605ea745b867d8698a498c2177f96853d3647504f7bc5eb393,
0x1503b088091b4c42ac923d8dd8026492e328656a5453847d069463887e069a9b56718379dce68989,
0x75dbe8266d9523b88a619222f859fd72db266580790a2224ed350bb23cf3368c12a0ea344b827c86,
0xe9b8ddd3d8ca710bdf5bd0a939eadeb16acc0f67d3b35c73e4f2fb2e67804d51c40d67539a5631f0,
0x981985fde3729b1f87c8ebf96df745cb313beb5eccb19c0364d2f90ddfdbf0ba99f6e1b22afa5bbf,
0xe978cdcf28c3ef6d6b419e6ddb12aba49665353446d026fda6635f17620a9ba558f22391e2e855fc,
0xbfb62d2730c5fc4eaf92de7dda627fb8ecaac7dff1bade537bd3f36c7704da39ae07e5f33b3f5fbe,
0x3c4d8681877add26e6669363486e024e9214216c54e049a24f8da1d741b7679857a72ec56fcd8347,
0x531334690169d8e7c9d9700853a4d02dc9e14c3a084081b0ac24cf7378c53bcd62f4a422cbf2988d,
0xe0b8bdcbd6ef7a4d0327c3af5d6678b72c3aaa9195a3d8920b9bdfb97e468b6146c1975f9e272565,
0xb82c7abbc9ec397dfbe2be75dd132bc4b33c6b01d974cf6bc1ea38fddb37c7b05da750f9bcded39b,
0x2e8a1220ec34dff98e4a8c6184dd1e415695426b94a398820766d82799cd6d1d56f1a3629eea567c,
0x4810781669942378799d611e873db63d0db308a92409d210e833cb614839080071ac943e0df318ad,
0x380c72b895228ee354bc28ca7238f2364c02d49c20ce7339ba685887b1d39323386a019956b54939,
0xdc67095e3e8960c7ea5e9162c84d965f5e1721af4c9194016452dda705a863df31443807c061a8f9,
0xeab91de27eb8ac9ac297bd358cff26c36909dedbb0aa9ce31fc1b6ad47ceed79ce0fe7f57bce8f8a,
0x395df3e0f1faecb714bef5fd1b4acc718bff63f73c3]
def sel : ℕ→ℕ := fixedWidth 10 selA
def ix (i:ℕ) := sel i/25 % 40
def v (i:ℕ) := digitNat 5 (sel i) 1
def b (i:ℕ) := digitNat 5 (sel i) 0
def rowTest (i:ℕ) : Prop := (v i:ZMod 5) ≠ 0 ∧ ∀ j: Fin 4,
  (rowN 5 9 (code (ix i)) (v i) (b i) (5+j.val)) % 5=digitNat 5 i j.val
instance (i:ℕ) : Decidable (rowTest i) := by unfold rowTest; infer_instance
end FqCertV3.FiveHigh9


open Polynomial FqSmallGate FqMonicThreeOrbit
namespace FqCertV3.FiveHigh9
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
def proved (i:ℕ) : Prop := Irreducible (wordPoly 5 9 (code i))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem z0 : span proved 0 1 := span_one (MidFast.ok (d:=9) (h:=21) (c:=38) (w:=0xb7621e7024143420006a965aa4a385ab798ad4e3c353a1334e0b42f2840186a0255f2feae04cab3029e10bcaed9845751ec57a20d43eb450136cf88593dfd8de87a45ef3e65c5b9eb73da23b2f69f84bdcf028650bca11ac76e20b7d5b98622c270379d8058fc008e6becaea2211ef9474b287211da501c90802db40049200075) (by decide) (by decide))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem z1 : span proved 1 1 := span_one (MidFast.ok (d:=9) (h:=21) (c:=3154) (w:=0x109d545cf9f8c174c01502833ad2c97fcc9c014f7671e642dda83d9c5780186aecd677733b3bae485f7d4c89767393ceae2fd6a0c883b850d2c0815134c126672d61ca85e5be446d02444803a07339600c92d547b6715ee2f2ac643c12f7753c242de45a45fc7c6ffa66ab813a0c4e5223ca1d06102e7c046a933a441ec3a03139) (by decide) (by decide))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem z2 : span proved 2 1 := span_one (MidFast.ok (d:=9) (h:=21) (c:=6278) (w:=0x1a8d58e6d4d16e19c006a90a55aabdfbc54f60eeddd816c6ca01a7015800186b17f877b4a153e45d440968013d0ccecc8d86df1b5af05b0a7296c05cc12653c7d1b49ba30a77b083f2b4065125febc393cfe98193c05608c203d593c546becdf425759d7eb0dc8ab494cfb69d35a5f46d14ba48212a0d909b88e75f41723202505) (by decide) (by decide))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem z3 : span proved 3 1 := span_one (MidFast.ok (d:=9) (h:=21) (c:=9401) (w:=0x17a402d7f750badc00085f9d950a5610e192eacd3b911ddc4ea99d4bbfc0186abd9e6726820b70d0d06e8d3ba1749d56b1adba6ea5db43eee69d5f5403928bfd87728e4e93df40063200c80a1d2e40dc936e11e6b52effb0ded592ce54ccea805819bceda758bc3ef478411be54ff765fe8bd66412f0a60f4509b2080f834018d2) (by decide) (by decide))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem z4 : span proved 4 1 := span_one (MidFast.ok (d:=9) (h:=21) (c:=12501) (w:=0x134dc1004e215767800003dc136e2b3f1c21c0e7d9cb438276e3f34cf980186ad33e574b878bac0c12acf204664c6f51fa34c329ef82af356469e8087d6668823d7433310051e82450169a1403f03e064d30c8830d33e644bb506df880aff51f81d4c5ba87a2c40c37b7ed8155e448896d40dbe2015fd2fbea84c64407a3a00c39) (by decide) (by decide))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem z5 : span proved 5 1 := span_one (MidFast.ok (d:=9) (h:=21) (c:=15633) (w:=0x19a04acbf80039eac009968ee134805c6b3ae4cb4276bcd01eff50c022c0186bc4146eb8faaf96b9c50842d4da34987e46faae17aaa9e0e3f252865084ca5d4745df6bc46bad78d1e688dce6e763883be329e056e3008b34de385496d88fa8274c4640f73a122c5ce9e696c0c8e539416ece066e1670b023e7df66a898a440f43a) (by decide) (by decide))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem z6 : span proved 6 1 := span_one (MidFast.ok (d:=9) (h:=21) (c:=18767) (w:=0x172329c41e893c3dc0057e51fc207cbeaa28cb6737a4b57f8e95c5e7b240186b023dfa7f5a90cbc41adfb7f3dfb65df123c981d2dc6270499e325768ff84f73d76a0ed6b35ecf4097b218bb9185910eda3c7a888779ec9e473875fbc634c03558242226a4a7b99f0acef23bda65bdc0c70526aec1d77ec13967275f4b723212505) (by decide) (by decide))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem z7 : span proved 7 1 := span_one (MidFast.ok (d:=9) (h:=21) (c:=21878) (w:=0xfe936e8ad2950998006a97a163b3f490786965d253c7f54a7e59ed07a40186a3c77295efdee1816f13cf680d8b25ea91d64655ff5b8f6d8c268261fb8f4b6cd957a75c9cd3ea2e067ad4fd06801c0ec1a22258cdb41e92b9cab463634c9fc54766c7074db15cb922b2b7465d0e8e73fdc978ee625b1791c09edacf4af7b2118c5) (by decide) (by decide))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem z8 : span proved 8 1 := span_one (MidFast.ok (d:=9) (h:=21) (c:=25001) (w:=0x189f56d7b588cf5ac0085ee83aa2504a5d48651f6df7ed79829c450d9c40186a9d53c9fda1d71757855ea5a231c723613e9f19f29ae61d61702f024d1a3c8783940c65ee9697238a8b6d8de2227c9d63fea95803343671ae8d5f0b54fae5b77aa8d5440acfb8d13f3494028bde23f2e2b990985c1a8d6627afe8e908a7db410c92) (by decide) (by decide))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem z9 : span proved 9 1 := span_one (MidFast.ok (d:=9) (h:=21) (c:=28127) (w:=0x167470c44259507400057f425e5abac55eefe47d7d62b45886e536e90200186a08a0700dcde0413959f69a345387ff5bdc7851b2c47d0edcaef7f38226fa34bc8512bbb0e59fd4f89b3bd76df2f24984b6de3fc7bba408bc311f208b56ec7ce194f45056b714ee905e3025af49d30ce697d3d6a21fbdd3329be423f0a03981005c) (by decide) (by decide))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem z10 : span proved 10 1 := span_one (MidFast.ok (d:=9) (h:=21) (c:=78131) (w:=0x715b6b321a93e26800be2324a59e9aa91689346de80a7b535e2bbfe6f40186a7be606f927a3f3d43986268ef49f4430fed3a466d7c6f89ea53175d89fafdd174dc24d5724d5a26cedae47e2b60d5609aef23c70cff9bd7334b69ef2ed6712fbef7a46e2c208c13004f980e828ce40414a31ffc44fffa300db84ce2efaff84c4cc) (by decide) (by decide))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem z11 : span proved 11 1 := span_one (MidFast.ok (d:=9) (h:=21) (c:=81262) (w:=0x18506772c748d6014012123e6991984f8babfba578d32b458dc64ae3b7c0186b134651b87082c0b5903835143121b9e835f671e8cb7918a7f204396bbb4ee136b9e6e11d0dc3e79f94234974eac693be23db57f4cb8edf6c4a723a99c390f72ef28e4951f53bd7ae949746d07ea8b0caa78daeee15e4b0230780380f198044f59a) (by decide) (by decide))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem z12 : span proved 12 1 := span_one (MidFast.ok (d:=9) (h:=21) (c:=84377) (w:=0x2ce63daebd831bbc007fed37dccb7ae85d62d28755372255aae96184ac0186bb8d01b764da6715f31bbf7b78e4e277207f1b2838579c207fb9f523cfe100129849a0f3a94bc1c0793600c1f032f4acf85307f3b98612bbbdb5711f86e23f6fcf6872dd8ea03c4a99fb27967e3c5396c6ee502b03b378c298b9375af11d5c4e956) (by decide) (by decide))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem z13 : span proved 13 1 := span_one (MidFast.ok (d:=9) (h:=21) (c:=87531) (w:=0x2b7ece9bff03aaf000657255b98dd3d1e2d5e3030714c3734836eaf1940186a5ead2315eb9da815bc7cc2c72e8f9a80e5c4016fa18f54727eede24b349d4525f8826ccffe95f5ad53e35f9c5aeb38570d21f228fabc652ac70b123a9dba5da987e5bfdd8932fcd479a781fe0c0335fb0e0991b00f4f8969ba0f0f930a8044dd9a) (by decide) (by decide))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem z14 : span proved 14 1 := span_one (MidFast.ok (d:=9) (h:=21) (c:=90631) (w:=0x148db5e1bc1091ce80071f7256693878c2fe856172e93a4a96200b85a2c0186b222bf806d80cd7c30829d76b4a4d72da0809687b4bb9d0f5db24e7d24f98341d5d435757a9cb92a81a9706fccd6d22c6ff391181ee168b168a782410f1d5e44fbca92fb4c0674b5aa91cfac6eb4561786f18b9ce278fb675de0a563302a0a4d101) (by decide) (by decide))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem z15 : span proved 15 1 := span_one (MidFast.ok (d:=9) (h:=21) (c:=93753) (w:=0x1d23367d4360090c00111652e418905882dcb5921fea20a704e1c96f5c40186a9a75ccdcca72cd8ee93555f77c551e8a08b65bc38d54715de7d8163fc31561e4ef039446558d5277fea96e89e4d16f66e2bb9666a5bd712fb6604c570cf862dca47aa1311101e81b36402b8a963094009ac6675ece52444b286517bf938845b8da) (by decide) (by decide))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem z16 : span proved 16 1 := span_one (MidFast.ok (d:=9) (h:=21) (c:=96884) (w:=0xaf5d241c6e09cf64017dd89df183d9d9f3ad4598eb32ab9ad571303b6c0186b9bb1c292b6041df18f596f02121803560960962bbd9c3668b69422327dc594da618e2a35b318066a6439bc90c2c74e49cbf476132c0edb134afb3fa5913bb2e3c4846eb1cc71607a4f1257321d5856212ae2bc84ebefb1797fe08b63b218a5e9c1) (by decide) (by decide))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem z17 : span proved 17 1 := span_one (MidFast.ok (d:=9) (h:=21) (c:=100004) (w:=0x4ff2541dca01ae68017dc656fe3b703245fc2ee312d3b1e55c92adc9e80186ba7f342a652043d5006c88c86a7a820c90d014e1e00da82aa9f005644c48a07a0dcd963577bc0f2d2711ce16e0168b034304f6ad28b727a6b1f20ab65242f7c9d6250fbd0dfe94899754c4c5d45cd6a00af724713182e8d84fc73c723aa6b05dd78) (by decide) (by decide))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem z18 : span proved 18 1 := span_one (MidFast.ok (d:=9) (h:=21) (c:=103138) (w:=0x702327d520977380011171697c7c305b2ed81092cafad433abe00f020c0186bd0e1a88977bae6c05e3e1829f48aaf1bb1c534f71d6e1de7eb6f52d2d084849220b91d01282e68655e683bca405faa0099125851e3c083924ed40a445d15d54725584bc5d278d083f48c22a1453c6cd1371429a2d53aaab2a16f39a7a2d3e5d153) (by decide) (by decide))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem z19 : span proved 19 1 := span_one (MidFast.ok (d:=9) (h:=21) (c:=106251) (w:=0x10191e92c900441400656924ab737ae970ddd1405d00f7e46a6f4a6f240186ae86c949237e59334a2853894bf8998a3b14068f22159d13aebbd3e99e9cd2f5aafa5e6d6b17157b17061db38787ded0d964815bd529bc9500d2080152fee5ddc9f6ebcd9abc290e7743434928236b0d057a3dd0101baa740756aa0839b2aa5c511) (by decide) (by decide))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem z20 : span proved 20 1 := span_one (MidFast.ok (d:=9) (h:=21) (c:=109378) (w:=0xe09d6cc4aa903aac0095a46dc28f7545c4c315087a4fd014254b32dbf80186b40eaa82e46b9b89f543dc55396c496413a8a317576b0070cf931df55b4988938761fecbd517ac898aef0ed1837a82924796c3a5becb6fed9f1e95cb665157d65a4cdfd435c311ec1fa8f9202d6e26f3854ee74e1c275a5d7e1ce345f6d62a57bd1) (by decide) (by decide))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem z21 : span proved 21 1 := span_one (MidFast.ok (d:=9) (h:=21) (c:=112523) (w:=0x4f7bccc399024d940095b03a37b48e7b789b478c18ddac872b2eeb1e100186a815d6c8ecc5ec8cd339979a8d2e50b24490ed0fc0f321b4510a74dd63e06d3dac9f55d4adcf0fe146b24d2bd347810cce21a0cee5ac7845d46f4f0f7d46b1ad2bd2aa752c285b06a6f80aa4c9610ed981e88f365864bf27079c9a2c38bea45acaa) (by decide) (by decide))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem z22 : span proved 22 1 := span_one (MidFast.ok (d:=9) (h:=21) (c:=115636) (w:=0x1d056c6009a0b9e1c00f2ae82dfc7364282db31e9b6e1ca56806215a5e80186abd17812e8c19fffa7e8636a503243b3c94792c8a54f9a3b740f0bdec0523f2734955b3b53d6dd4155028d479dd3113c76c2b61ec45697a945a859736df3df1ada012af6698c7ef4512a53b51085eeb232fddb373a81bae89c85ceae78450a5a081) (by decide) (by decide))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem z23 : span proved 23 1 := span_one (MidFast.ok (d:=9) (h:=21) (c:=118752) (w:=0x81ca75e6e28fbc6c01515cf8e34a41e9dbd496358c7e50973c420669640186af23acd470adb03c9fe9d3ae8c2e6e3f5d0cf094e186f79e6e064bc70e28edf3bcf922c7f5628eeef201a4b66960e15a2c9e90077a19a5997a49d8bff1f35c431efa35ab4e83e6e324c4eae90d59d92e765739aebcb00ab9711d850a37ca585943c) (by decide) (by decide))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem z24 : span proved 24 1 := span_one (MidFast.ok (d:=9) (h:=21) (c:=121883) (w:=0x98d81cc5bc00f0900095a0a89d79eb00444033ec155f421035faabad500186a276e3363889d9b7a849984075cc41cfc4ef7b5edc16dd392495283a884c755da31a6bcedb26801e6cae968aef7d2e0eb8ac39ca14aeb546c7d5a3fcd039948cb0daa99cec248fc6a0e78220189a440dc3a0d7813a0e818cb8453c447751045881a) (by decide) (by decide))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem z25 : span proved 25 1 := span_one (MidFast.ok (d:=9) (h:=21) (c:=156284) (w:=0x23de4b127281741c00c9c80ccb62aad75f586bd6a573a3cd9d82cdf7840186b18bd9a37f510598b05d656f4c34eb131cd9a02e2906b9d49bb8b0f927b049ae4d42bc2a539376ed94fd54a6b4548a588743cdb85f37de1e3a4916c3a8246c58c8df8ea75ebb99e22310369e80576462c6363a0783900cc09ea1343123c80039400) (by decide) (by decide))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem z26 : span proved 26 1 := span_one (MidFast.ok (d:=9) (h:=21) (c:=159377) (w:=0x504778834f8237fc010474bb5f7577f74a7ec75a0bb3ba37de231505480186a8bec66b3938ab8ec1127e01b73c48d593a7bd945f8f6bc775e7a3a67f45d73209585c550a93bb45947ecf6bf975e7f3a67ff48d3454152c3a2313903995c08289346149ed252936f1777a48a25d4103c868d2d341515292ea00eb1025abac3c45e) (by decide) (by decide))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem z27 : span proved 27 1 := span_one (MidFast.ok (d:=9) (h:=21) (c:=162527) (w:=0x1ae0d7a0c7c0a616400e20cfe60d47eeb99c735a3ac50d658612c1e880c0186b724f782cc2a222b903b2819f84c6e695c68893ac9673b5568f4b2452467e3f9c87038b07651764ac67c5691d9b525e921d64c3eac7a203d0e5d14e3c8c85b6e1df873f8e8b98e656b3b09b6b444d3e436b0a05781008c688670a73da535823b88d) (by decide) (by decide))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem z28 : span proved 28 1 := span_one (MidFast.ok (d:=9) (h:=21) (c:=165642) (w:=0x1c58b7888e793aec0010475cfce157ae4d77864d7c273007db21c9da0340186b69e174dff307ccb80c7ac67f0b9b46abe4ba863ac409f7a6811ebdf192a6a3443dd206c95491ea385e6e5a30b905d4708cf15cd827680d9d1d23e7ac9da1d151f0321cb3cbd206159b1571fe55a870890db1e9da4fdc931cb804fac24b7ec3abfe) (by decide) (by decide))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem z29 : span proved 29 1 := span_one (MidFast.ok (d:=9) (h:=21) (c:=168772) (w:=0x22aaeeb29480c938005f651bc972df24014c78c2e764b100bbdcf717340186a5c8edc4409dbfd660869a340a96282e89d9e58684e8ea8a0e441301489e84dfa6d282a4843312a91f6833e334533df1d444f40f5ddc5cd8cf1b51b0e2c59f502574aa905d99cad36ec3408cf200e183349e499243a8ea05db10095ea43da839fc4) (by decide) (by decide))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem z30 : span proved 30 1 := span_one (MidFast.ok (d:=9) (h:=21) (c:=171886) (w:=0x727667408809d284012736020f39e8a9f7d667037cdb1f5a939138dcbc0186a1648cc8362c6f280718400b5a0c535ddbd18c92e8f83c49b8e11127ceb07bcab5557705b35355488555582690eab759778bcc74c6e372fdad21aede5265a00a51f6a0b53a90e8c41b0e0691b92c28d7ba3ed4c6bbd8dfe7180f460eed4d6c487be) (by decide) (by decide))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem z31 : span proved 31 1 := span_one (MidFast.ok (d:=9) (h:=21) (c:=175004) (w:=0x448b5b072902705400c9c7ae672faf73d42fcbda6d1911443539d3bbc80186bb92a0be1112743403ed206e31c3e981a00bfb434565386f6658c8a3c1410602d17657a91da5480a7d5915fd21818ec21f989ae5614eef2217e54b5eec7897e0c0f30134be312e49e84a0fda1c5f7393cbed97a6bb0c36bb51beff68ef35004b880) (by decide) (by decide))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem z32 : span proved 32 1 := span_one (MidFast.ok (d:=9) (h:=21) (c:=178131) (w:=0x1a747fd53a4859b58008372efd69a4356e86d7554870baf1436eb56c4ac0186b79315e01af166918cdd6614957c8451f5fd07a653519b9ad68efc48781161ab402b653ab0367c91d14acead26177b75fbb62e1e315b12bdf002f37e3a32e708c8480e0d4498a7c75aa660c21cfe32c2e89515097913d186a6d6b9ca2ebbd44ac62) (by decide) (by decide))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem z33 : span proved 33 1 := span_one (MidFast.ok (d:=9) (h:=21) (c:=181251) (w:=0x9831bd51d593cdf000836720dd024a8516268b541e29f37552f31699100186aafbef11931e3df196712ee0818da4c115d4699a995b0c0ce5f77754bc6d600e4899bc1f38ad423cf12d0d4b7515458cb54cb87ea85a644333acb8d9a9223d792681ba446efc818b2d9d87448b73efefab94b2ac3873ff5ada2e63d7ae40fa4a019) (by decide) (by decide))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem z34 : span proved 34 1 := span_one (MidFast.ok (d:=9) (h:=21) (c:=184378) (w:=0x1ab823c669591fbf0005d726c5fed0ff3368049eafd9d7e1bd71ced73240186a31ffebf9d6c6f70e8cca3ba52d567fccd02607b370c939ad846372ef57a9fc3d243fe93dd468cd119f2990a962810f1954adc6f53b5cc92bc7a8460c59dcdc2961662355ebe58e1ed003648095c6ba8e1232a575d95662f55761d9a2dc6d4493e2) (by decide) (by decide))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem z35 : span proved 35 1 := span_one (MidFast.ok (d:=9) (h:=21) (c:=187508) (w:=0x1b1e14de54f80087400752a13b58f4b8bb069737684f83ce005f24c5be80186bac901e5036ac43826608b60153b48c7409821123ff938dcb9b21c11bd0682c97ebb4ebdfd2bff00f14ae80a6f69f1aed651d7872d316faafe225a42189069d82c1626acf03de1a43eaf5cabd4d9781d1f1cffa3f3c3eae3517de72b2aeb3044ab8) (by decide) (by decide))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem z36 : span proved 36 1 := span_one (MidFast.ok (d:=9) (h:=21) (c:=190626) (w:=0x143686597b38c21d4014c14a21460f40cf708ccdc8a2ad39562fc890dbc0186a1fa2f606516c66ea20d79ae75fbc3bc413f8b50b8854df4c29175c3dc09396182ebaec379179f2999318f5b131891bdf7f556a2562436f039f1c8f4b20fcd1a9b47bbc205699e2cf4fa99b7d3a2c305d138094ed24118ae64eda087acd2c447b7a) (by decide) (by decide))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem z37 : span proved 37 1 := span_one (MidFast.ok (d:=9) (h:=21) (c:=193779) (w:=0x19fef3e47b84051401782a2c4ce54dead38256d3096e6c44d50ef1198c0186ba7d825ecc8cc7722c00129c27f0f9d9ca454784fefceded8b4a651de42c71f8471cc2fb3404c52184cd226e15954e58eee3e5d8c9c46638a3e50dd30a54265c37598a2640dd0a2fe1eb6f72b81bf955af13711c37af2782e5f55cc1ec5c7c46fa6) (by decide) (by decide))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem z38 : span proved 38 1 := span_one (MidFast.ok (d:=9) (h:=21) (c:=196887) (w:=0x2e0e0667ca80d3d800ee8dea3173dfc01486625f4eecb5025944c10dc00186ad26daa6b022ae9fce7527a2a3bed542f4e33fa44225d39d31fcce7e027b40f7d36d259509e6d96617a6e3590b37f08e78476eaaed043701a0581bb3e02c530c1cb8a4a4aee92b6f5f8d061baab797d8d35ed4b3b672ed4cf6f50540ebdf2c4631e) (by decide) (by decide))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem z39 : span proved 39 1 := span_one (MidFast.ok (d:=9) (h:=21) (c:=200007) (w:=0x1a29606641088cc1400ee930a868d44c1603ad4e11d5723d33c868a2f600186a6bc5dce8c2434f028b84b64233b51b2121c52616b9c3b82e767c7535fd662199b553ba3e7c1166aae1befe76ad5964955bd59767028bd8c036fad505048809266bdaeef36f90562635146ee8dcd57c57ff9e2e7b5346621ed74bf2ceb654c456ee) (by decide) (by decide))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem irrs : ∀i:Fin 40,proved i.val := by
  have h : span proved 0 40 := bisect (bisect (bisect (bisect (bisect (z0) (z1)) (bisect (z2) (bisect (z3) (z4)))) (bisect (bisect (z5) (z6)) (bisect (z7) (bisect (z8) (z9))))) (bisect (bisect (bisect (z10) (z11)) (bisect (z12) (bisect (z13) (z14)))) (bisect (bisect (z15) (z16)) (bisect (z17) (bisect (z18) (z19)))))) (bisect (bisect (bisect (bisect (z20) (z21)) (bisect (z22) (bisect (z23) (z24)))) (bisect (bisect (z25) (z26)) (bisect (z27) (bisect (z28) (z29))))) (bisect (bisect (bisect (z30) (z31)) (bisect (z32) (bisect (z33) (z34)))) (bisect (bisect (z35) (z36)) (bisect (z37) (bisect (z38) (z39))))))
  simpa only [span,Nat.zero_add] using h
end FqCertV3.FiveHigh9


open Polynomial FqSmallGate FqMonicThreeOrbit
namespace FqCertV3.FiveHigh9
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem rowTestB1 : span rowTest 0 156 :=
  bisect (bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))) (bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem rowTestB2 : span rowTest 156 156 :=
  bisect (bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))) (bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem rowTestB3 : span rowTest 312 156 :=
  bisect (bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))) (bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem rowTestB4 : span rowTest 468 157 :=
  bisect (bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))) (bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem rowTestRoot : span rowTest 0 625 :=
  bisect (bisect (rowTestB1) (rowTestB2)) (bisect (rowTestB3) (rowTestB4))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem rowTestAll : ∀ i : Fin 625, rowTest i.val := by simpa only [span,Nat.zero_add] using rowTestRoot
end FqCertV3.FiveHigh9


open Polynomial FqSmallGate FqMonicThreeOrbit
namespace FqCertV3.FiveLow5
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
private def codeLA : Array ℕ := #[
0xa8582a180b858bc1b0d8c0603e0c05c2c180b858444a828cc30170b0544e160a888541b,
0xb8582a170b0549e181506c4e2a110a836221389c60180b8582a150b054441b13888361b,
0xa88830170b0e43630150cc2c150b8582a170b05494180a88830170b0cc72300d8883618,
0xb8582c15138602e1b110884e600b0544e180b85430170b0542c15210602e58139604e33,
0xa8542c150b0544e180b85c2c151f0602e160a8e430150b0542e160a92830170b0542c15,
0x2a4f0c05c2c16]
def codeL : ℕ→ℕ := fixedWidth 9 codeLA
private def codeRA : Array ℕ := #[
0x4150842102409022dcf93e0f93e0d023c8f23c8a2288a3e0cf81c6708822088221bc180606a1d867,
0x9d6759d686a1a86ad286baee0b62edb6ee6b6ed8baeeab6e7a9ea7a9e8fb3f8fe5ad71591665b16b,
0xaaea2aaeabaaee6a1a759eaeda82a0a8aa2a8a9aa6a9ab9a9aa5e75a5e97a5ed8baa7a9d686bae75,
0xb3aceb22c8aeac8b22a5aeebaad27aa96a5a5ea5a96baaeebbaeebbad2b4a1ab4ad2eaa8aeda827a,
0xbaeeabb6edb9ae6afee6b9ae0b82e0aeee0b6edbb6ebbb6ebfaf6bdafebfb4ea2b4ed3b4eceb32cc,
0xb62a2b62d8b62eb]
def codeR : ℕ→ℕ := fixedWidth 10 codeRA
private def selA : Array ℕ := #[
0x5b82781fe0e606682d0136086042821010608203c01cc0dc06902800e007203a01d80dc04201f011008003c0070048018010005,
0x7882fc2140d807983042180da05403c017c10906b829416c09d08083a019e09f08183a81a20b805a82702000e706704081d20d0,
0x6a03bc1480d608402f420a0ba07602841a60d508382f01dc0a306904101720eb050029c1e40c0085836421a0db05483d01840a6,
0xa504c42300f708802b018a0de07003e42240ae06383d821e0ab062037418c0df07c044415a0c306e03d421c0aa08302ec1da0a2,
0x1378a204f025f12308503f622411e88b44d828513b097448822111d08ac4241f90eb07bc3c01c70d7062c3481950be058c280159,
0xa085684c22481368a184f41fd11108ec45e2160eb87c03c81cb0d907c83c41c90d807642ca18e0d3865c2fc14c099846828615c,
0xc786a032c17d099046428815d0a589dc4bc2451380a2447c22c10987e844a1da0f987843901af0d286643001670c6053826a11c,
0x16d0adc5a02c11540a3c3621d80f8878c3941a60cc05fc2cc18d09a046c28415b0a689b850e279130091c45c2150fe088c478164,
0x1868bd05b629015d8b505842a91ea8ef07ce4001f70f8c7f83ed1ea0eec7303b11d10e246e034d1b30d5c67c3251810c6c6182f3,
0x1eb0ef47cc3ff1f78ed074838b1b90e6c64e3501b48d6468030e17a8b7060a31e1d18e286e239c1da8da86b033f1930d4460c31f,
0x1f20ff45722d21620aac5243f01eb8ef87ca3fe1b98e687663a51c60da06b43411940d3c5ec2dd1820c7461e2ba1698b0c554291,
0x17e8be062c2df1630ac855a2cb14a0e346e83991d90e9865234e1b38d6c68430318e0c405ee2de1688b1455829315c0fc47b03bf,
0x1fa0e4075e3771d48e586c832c1af0d2c68a2e11898c005f43191f90f787b23f71e00e9c72638e1d60dd46b83481a18d84654311,
0x1d68de47563621970d8069234718a8bf85f83171718ac45982981650acc7883f61ef8f747f02c815a8abc59c2961f08f6c7f43c2,
0x17f8bec6302e218a0dd87503971c78ec06883651958d746983121808be46342e01678a5458e2b61570f887b43fb1e08fcc728392,
0xf506cc3341860c0867c2d014f09d84d82a811d1648ad05602cd14b8f0c7ea3e01ee0fe475c3781d50e547223461b18cb46be34a,
0xa984f0274155134099850224d13f88d840423410e886c3d21d20e807ac36e27b1338988500249118087042e2350ff07943a21cc,
0x11907b036c1e80e9873c3081a10b5867431013d09c855824015213f09a44ca282126080446621e10d08dc30a1a00b6067830e121,
0xff88c44401e60ea87343dc1b40e707b436a1e70ea06882d419c0c4860c23e15109f04e02ae27d135099050624b10f8864470200,
0x2b2152ca64519280139c99c4b524e120c8d445121c107c80c1a30b4866c31418209f84dc2b011e0a809284f826b1318a10430239,
0x44221ad0a4839410201cfdc7d53de1e8cf147713ac1cfce4c70d37a1b6cd846a934819dccbc645316184cbf45e12e416bcb2c57d,
0x5d22e2d6e4b595a02c9d61caf556e2b0d554a9153c297d48ca2d50a27ed3c49c94d8265d2fc9654a624cd234901474233d16c89d,
0x7623aadd24e79730391dc5ce156fe378db94db16cc35fdaccd4d69a346da04ce966832dd93cc85636314d874c216042fbd7acbbd,
0x7193865c00fc28134035fe8fdb7d4be41eeef5e7a2bc4ddf4ee17643cb20450097f83f5df7cfa57c63dcdeb4f417943c3ddecedd,
0x2e616ccb345812f294d8a3a5042b4153c940487275934897240a23711548784233311924c606172ff39f5cc8e4b757ba59bcedce,
0x5a22cad4f8a63563aab952a6df3631ab4d2867b45d228511086f469a0910167f242b20f4f1c7753ec9f00f4e6f83ae1d0ce54711,
0x65132258e0c57612b0317e6bda61f2e3d6ecb5d5e0aea13cca4a518a8613fe9cd4da266d30496949ba47920a8ec4a82c495f2ae0,
0x36f221d0dc8d245ca2810aa83c411a028fe27a63c69dd0fb07bf37b9d6ce8472938835a9aa2db56ce360d9a8d3868fb4199dacbb,
0x6b4b541b68b1157c2b7d686b2a5312b1955aa9453da8c142e9fe4f2a9253029684e626cd33494f49b24752088eb3629ab0d2667a,
0x812c031fe6fda7e0bdd9ebaf447d43e3d9d8cd369bb479a0acba650b2218dec56605afc97b2c3d6122d71780ba75c72dd5b36d82,
0x2369150bfa66132418bcc2c5cb2d91664b005e428e140cace54e29abb1de56f1277cbb81d2ae7c731b929d5cde66e6b8c5c30dff,
0x41da0890127f03c61dccfae7be3d29d04e5070f37b1d68cf26dd3621aacd2489f44321b51a28b8275134497049f24310ec844409,
0x65caf61878c236052fc5652b1057bab79684a61562aab1526a7a50b27f53c8a48517a72d3649994c0259d2068ea4a724d5238854,
0x805bfc9fb2f757ae3d0df4ef8e7953c45df0edf7632e356e8b5b5dfae99b66d9a6c0b5a1a9eceb66934d9a3ad04650321d8dcc55,
0x25b927890a4e926811b08a643a2109020c2a5fc330191cc5c5ca2d89660afe5e37313925d5ae9473db85dbfcde56e638c1f81024,
0x25b1275d8af297883bdddbce617243ab1d26e7a6feb791b96e2f70b4029fe2fd87dfc08df4cf8d7ba3d6de845022b31534a6851b,
0x36e1b0cd54691442a1b11a08b744f108080e46b22910e4c5a6142fd997cc8c5c92d8165cafc5e22b29530a6651a28092109d04cf,
0x474ab75682b28587abd94f2a605622aad524a154fe278d48ea2e410a020fde85341d1ef4f4878b3b91f58eb27403939c38dea678,
0x6c0359da9ccd169ab471a06cea636b151970c9f64330257e0bd761db08974ab8c5b9ad6977c9b14cc25fd2cc9ca4a6a4d1236902,
0x48fa54520c93847698c4cc661832517fcb685e62cd9734b045372b49478aa050525d13b09424d324410f48de42422b102db64d99,
0x78a3b25cfceb0732ba5dc98e01719b7a1c34dcf589ad155f4b2c570aa59590a7d557a991432a4b50028c93ce99c4e7260d36a96a,
0x42ba03107c7f33d41f68f1e7c13bb1caceba7123a21be4d5c6e034a9b1ccf8ff5813bf7201cfc37bc3ea9ebef917a33bede5aee2,
0x7a3b611b6cd6b6ceb549a0ed3967734819aac8a65e31c5946c58606b0fd7e8c265edae41784b775d4ad791448d4444a2ed0e0825,
0x3579b84d2c8d544522f10e28a378abb29df8f2e771bac5ccce98726b9fdba0e0271a37a5c36fdd807bf11fed0287bcbeadec0f92,
0x65eb1c9948c59645af7181cc405fab09d6f0baa5afae457867f4413216101a83f3c81f08eee7a93ed9cb0ebc7133a29be8d9067d,
0x20610f8c006323321864c9659c2e7160cb6a5e729c15a8a3e55128313509124bb2769289b0adb76b63679aa6d2166b3421a74cef,
0x45223591168bd4c226d92d699d4e7a4812a490749ca3b965aae258a2d195f6ac953f2ac14caa974f42869498a0151991c084a457,
0x684b1cd94ac5a64632f9850bdd607b1057ec82742ca0390807f53ee1e44f867783d51c50e8c6fb3969d7cd9267e3581b88d2e872,
0x277128c9aa43f23890988b040d3329868c986013199674b9e5842db17a16c0b925e22de5756d866dc35b5b3ed5469db3c1a44cd7,
0x57e2cb95c6b155a3aac54cca9856529fd3d2a1b526a80946899e4e8261536e96c4a9a4212748ef4909548a0e5392b594809144bc,
0x3c91f10e8e6fc3971d80e2aeb2733ba65c9ce806f53871ba2e0371ac041f8aff7814bf79e90f7a7d63d85f26efd797bb91e2cecb,
0x60831097eec295d62d85726bc55bd35b9b40d556c3b6e4d306ca33f9ac4dc68d744622f90e68a5414216901e8413fb1de4f567dd,
0x24590388804722139164c9a60231a1998c3659e2e81614b6e5e92b61484aa650829d34f19e2d2366c342991acbf63a32998b6bde,
0x7d6bd89f28ae458b2d215fab2f559299d532acb540280d46a9ea50e29393a29864dc25b533e9224aa24252768f025e93bc9484d6,
0x7be3eb9ec6f957a53b99e30ecd77fbcc5e2eecc77f3cc1dcae6874d393dd02eb371b37adc3add27023fe2054fdf808bf19e92f7b,
0x4532360fee82942da0410847de3c99f14ef47ac3a41bf4e5e76138b3941d04eb4734ba6dc6edec70f374dc0b0127e3bfe6056fe0,
0x6b7b685aacd886923365a16d3d6793239980c75653b1717f0c2a5efb045886b625ca2f196f6bad3591b90d326cb340223517e874,
0x5982b31502ab35342a68b3e5d12c316e0bd450929d95b4a4455427812949ae48c25f116881e44123990a0c6a66730e1938c06dba,
0x2b714f0a144d825313c497e48d22d90a48e844220828d93d6a1d527a8113409d24c3a6e52dc90a49e23c5246955572ac5d692afe,
0x692b3cda7cd0c66d32a18eccc1647b175856bf962230497c0bae5be2f1d72ab633279874cd06363021748b405eb2dc961caaa523,
0x703375118088e46ca29d0ea843408a1710547f83e31e50fbe7ad3bd9d24e2e7623981bf8d9869a3729accd02da26b836edb12d57,
0x4c4274d34296f49ea42d2ac924479404dfc302c7fd3f21f2cf647d7bdf5e96f19773bcc9e00ece74e39a9d6ae83728b87dbdae38,
0x74237b9c72e076eab881ff6fc980a3f8a05af977b2bec1efcf4c598abfd694b185732ad1504acd54da9a546ea0552828793d89ba,
0x4dda6253a893e486255d24a8f35a5ac655ceb3258029a956aa835672a7140ca5150fa7b5470f33780bb3de34ee87293a75cd6eb6,
0x5cb2d9175eb7d5e410448b842a23a910cc3c66931b9814ca05ba2c4174cb425ec2ab1490ade53d28593c898048e26c929d344970,
0x3989bfcdcc6b43411b34d36876460a23d1b48a86d1b5c5b78d8a6ac34fda1acdb69333d18bcca963bb309920bfa622b04d7c2c2c,
0x3e41e58fc27af3991c00e967193b21b9cd6a6833671a711208db454a1dd18481242ea0acff28443d71df0f8e7953f01d28e30763,
0x493394dd3ce6c75bba15c10dd6710b7bdc7502e7fe3f2a02afe37b33ec5efef4d7cc3c6ddd2f347813b4108a81342f20b0ff477d,
0x30f99a8c705bb2c49750b445ed58d2ba1666b015a62b3d53aa6b55b2a1140ea5251027b94729bc4c5275534697147a24fd21a958,
0x66e349d9ead4068732458becaa63c330d88cc145f130b57f657029f1430aae52525413cc98248f26d11748564762221048c0c651,
0x34e9ba10f08c3448a37115484640a217d05a7fb3cb9f88f6077e3e49d94e667013a61c696fcbc95cbad95760da46b936f5b16d59,
0x487256524e8f579abc0dda2f1c7753a19ca8e9f736bae1baee226f838edc130167f240bdffafcb7b3bec9f00f4e7cc9ad8d086cf,
0x31016f0b145d52d197b8a1a55829315c4a7eb025a6ac6d5d2b345682a794d8ab7542a8853dea3a504294d2e49bd4c5a759348940,
0x66232498c0bfc623b0557c6c2e5e52e616ccbb15bfb631ab4da56b9b6f89b64a927a130892042c23b911482645e33598e4c0e652,
0x7373ae5d0ee557503761c46df171e382a060ffe7e6405dfcaf9a7b43ecdf02f4f7823b49e3aeeb79b3375a50cf66a0b43d956c79,
0x22f90b4ca662133618e8c10a5451127c1476a094df26313ae9a54b9a4a11ec941487a569606b4e58e2ba966aa6d55c2a195a2a9f,
0x63d3315926c6160b2f9185ebfd6242e01796b995b3aec8b7a58b2eb1690bde5272b91500a1c55924893709544f526191e088c414,
0x342a2ad0f28c4449237502a8604171ff108e77f3e51e60fc67b13b31cd0e0474d38db56db4cd746dfb635a84d1066f34a59eecac,
0x71238f5bb262231d9950cda6092d296f8bae5f02c614a0a8255a2b9943c9564c426e93d892442e22391808f24153681a78dd26b7,
0x5ff305d860c495f2ae05734bb35e62da1fccfff80c40c5f9af697c13e6df68f507763c15e3cf37769b9bdd10ea175d3959be4e0b,
0x56929b9414a2351e29553e298d4d326fd3b097448824a528495b47bb5d5b1cda76e035719f0d11695350d9bec7b64a32b598cc62,
0x45623151bc87a40b20bd0908613fe9e64f647cb3f21e00e387353a71d9ce0669f35c1b44dd46865822c7566cb4f575aa1d540ab9,
0x626af416d8b855cf2eddd7ce5a739ba31d4ae28720b775bece0f801c07206afd17f53db5f0cf9f7dc3d51daeef0784bc89e76893,
0x496a5192beb53577ac21642b3a55eab594e4a8b55236adb88d606bcb649a2ad2e6a3b38d9f8c7f64c32c5994c665f4b009836c34,
0x43f225d1608c9471219500281a419a130f9e7e83c21e74f6c7393a91dace0e720513a9014b29f550726453549c34ee25e11f6914,
0x3831c7cb205a92e1176cbe857728994b0a8a55e27093e892c4af264112c8c847d20c90c8c4c63f32c19c4c1a6a335e1b54ddc68a,
0x2d41704bb45f32ae95d8a2452b2a21a24d446bb36a1bb51908e143ea25915e819419212d0c88003f39e0cf387b53e71ce0ea276a,
0x75eb89dc80ddc6fab839fd300280dc0d1fa0fb77a9bdb1f0af9e257131c9c04f924a91f0830431225118cc7c6573381830c4a58f,
0x67133eda28c7e64bb2c1992c656262fa1802c1a619ae7576cbcf5b5ae11abed786c8b6a9b86f08790bce9daceef72cb9c9d16ea4,
0x47021f112a8ae463ad495dcb075902ce5546abc56aa9c55149f4506a89947ea584e1276d2ee9904d4a44d2589454af23e9a5ad46,
0x23d905ccac66f3059890c7a58e2d39700bb25f240c20c50948633ff9f34fcc7823cd9ed0e0a71e39b9d40ed26ba3699bb0d106a1,
0x6fa3835c4ce3f800c06a066fcf7f43ed9ea4f6b7c23e75ddcf077903ce5daa5432ae15d4a2252a27c125095a4c626f90c0892462,
0x495af396d4b835ce2ed5aeed906d4b709abcd2c6a2b3859f4d1363231f592ccaf6643065864c4b5f3b001d46ebc72c39c5d14ddb,
0x8004066064f6a7c1be71f6af51576ac1963eb385a8aa89576ad45382a254ae9f3506289547c98f4d427053b49764a225751f2912,
0x657331d8c6c7c64ab1297ccbff60c30c56d2b825cdaed179af0678fbce1da8eed7513aedcaee70744b8f9bb4df37063895f9cfe7,
0x4e0276522292a4a1a5711f0b1e59bad415d8b0555d2b4d4dea88550a9593e4a0b51228f5aecd8f6d43705abad12695b5119c0cf9,
0x26f13dc9264ac4311ff902e8304249e04f347b33e61f94e3a7363a79da0e086b93691bacd0e6a0463237d0f6894456a5d531c9a7,
0x46123d105885e4483371828c4663c32a9634b4c5bf2ec17c4a525422ad95d0a204c5]
def sel : ℕ→ℕ := fixedWidth 13 selA
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem fromGate (k:ℕ) (h:Gate5 (digit 5 (k) 0) (digit 5 (k) 1) (digit 5 (k) 2) (digit 5 (k) 3) (digit 5 (k) 4)) : Irreducible (wordPoly 5 5 k) := by
  have h' := form5 (word_monic (q:=5) 5 k) (word_degree (q:=5) 5 k)
  have he : wordPoly 5 5 k = P5 (digit 5 (k) 0) (digit 5 (k) 1) (digit 5 (k) 2) (digit 5 (k) 3) (digit 5 (k) 4) := by norm_num [word_coeff,vals] at h'; exact h'
  rw [he]; exact irr5 h
def ix (i:ℕ) := sel i/25 % 166
def v (i:ℕ) := digitNat 5 (sel i) 1
def b (i:ℕ) := digitNat 5 (sel i) 0
def primeTest (i:ℕ) : Prop := Gate5 (digit 5 (codeL i) 0) (digit 5 (codeL i) 1) (digit 5 (codeL i) 2) (digit 5 (codeL i) 3) (digit 5 (codeL i) 4) ∧ Gate5 (digit 5 (codeR i) 0) (digit 5 (codeR i) 1) (digit 5 (codeR i) 2) (digit 5 (codeR i) 3) (digit 5 (codeR i) 4)
instance (i:ℕ) : Decidable (primeTest i) := by unfold primeTest Gate5; infer_instance
def rowTest (i:ℕ) : Prop := (v i:ZMod 5) ≠ 0 ∧ ∀ j:Fin 5,
  (rowN 5 5 (codeL (ix i)) (v i) (b i) j.val + rowN 5 5 (codeR (ix i)) (v i) (b i) j.val) % 5 = digitNat 5 i j.val
instance (i:ℕ) : Decidable (rowTest i) := by unfold rowTest; infer_instance
end FqCertV3.FiveLow5


open Polynomial FqSmallGate FqMonicThreeOrbit
namespace FqCertV3.FiveLow5
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem primeTestB1 : span primeTest 0 41 :=
  bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem primeTestB2 : span primeTest 41 42 :=
  bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem primeTestB3 : span primeTest 83 41 :=
  bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem primeTestB4 : span primeTest 124 42 :=
  bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem primeTestRoot : span primeTest 0 166 :=
  bisect (bisect (primeTestB1) (primeTestB2)) (bisect (primeTestB3) (primeTestB4))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem primeTestAll : ∀ i : Fin 166, primeTest i.val := by simpa only [span,Nat.zero_add] using primeTestRoot
end FqCertV3.FiveLow5


open Polynomial FqSmallGate FqMonicThreeOrbit
namespace FqCertV3.FiveLow5
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
def isShort (i:ℕ) : Prop := FqFiniteCenter.Five.normal (digit 5 i 4) (digit 5 i 3) (digit 5 i 2) (digit 5 i 1)
instance (i:ℕ) : Decidable (isShort i) := by unfold isShort;infer_instance
def shortRow (i:ℕ) : Prop := isShort i → rowTest i
instance (i:ℕ) : Decidable (shortRow i) := by unfold shortRow;infer_instance
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem shortRowB1 : span shortRow 0 97 :=
  bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem shortRowB2 : span shortRow 97 98 :=
  bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem shortRowB3 : span shortRow 195 97 :=
  bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem shortRowB4 : span shortRow 292 98 :=
  bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem shortRowB5 : span shortRow 390 97 :=
  bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem shortRowB6 : span shortRow 487 98 :=
  bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem shortRowB7 : span shortRow 585 98 :=
  bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem shortRowB8 : span shortRow 683 98 :=
  bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem shortRowB9 : span shortRow 781 97 :=
  bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem shortRowB10 : span shortRow 878 98 :=
  bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem shortRowB11 : span shortRow 976 97 :=
  bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem shortRowB12 : span shortRow 1073 98 :=
  bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem shortRowB13 : span shortRow 1171 97 :=
  bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem shortRowB14 : span shortRow 1268 98 :=
  bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem shortRowB15 : span shortRow 1366 98 :=
  bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem shortRowB16 : span shortRow 1464 98 :=
  bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem shortRowB17 : span shortRow 1562 97 :=
  bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem shortRowB18 : span shortRow 1659 98 :=
  bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem shortRowB19 : span shortRow 1757 97 :=
  bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem shortRowB20 : span shortRow 1854 98 :=
  bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem shortRowB21 : span shortRow 1952 97 :=
  bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem shortRowB22 : span shortRow 2049 98 :=
  bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem shortRowB23 : span shortRow 2147 98 :=
  bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem shortRowB24 : span shortRow 2245 98 :=
  bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem shortRowB25 : span shortRow 2343 97 :=
  bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem shortRowB26 : span shortRow 2440 98 :=
  bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem shortRowB27 : span shortRow 2538 98 :=
  bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem shortRowB28 : span shortRow 2636 98 :=
  bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem shortRowB29 : span shortRow 2734 97 :=
  bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem shortRowB30 : span shortRow 2831 98 :=
  bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem shortRowB31 : span shortRow 2929 98 :=
  bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem shortRowB32 : span shortRow 3027 98 :=
  bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem shortRowRoot : span shortRow 0 3125 :=
  bisect (bisect (bisect (bisect (bisect (shortRowB1) (shortRowB2)) (bisect (shortRowB3) (shortRowB4))) (bisect (bisect (shortRowB5) (shortRowB6)) (bisect (shortRowB7) (shortRowB8)))) (bisect (bisect (bisect (shortRowB9) (shortRowB10)) (bisect (shortRowB11) (shortRowB12))) (bisect (bisect (shortRowB13) (shortRowB14)) (bisect (shortRowB15) (shortRowB16))))) (bisect (bisect (bisect (bisect (shortRowB17) (shortRowB18)) (bisect (shortRowB19) (shortRowB20))) (bisect (bisect (shortRowB21) (shortRowB22)) (bisect (shortRowB23) (shortRowB24)))) (bisect (bisect (bisect (shortRowB25) (shortRowB26)) (bisect (shortRowB27) (shortRowB28))) (bisect (bisect (shortRowB29) (shortRowB30)) (bisect (shortRowB31) (shortRowB32)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem shortRowAll : ∀ i : Fin 3125, shortRow i.val := by simpa only [span,Nat.zero_add] using shortRowRoot

theorem every (p:(ZMod 5)[X]) (hd:p.natDegree=5) (hc:p.coeff 5=2) : splitInto 5 p := by
  apply FqFiniteCenter.Five.normalized_low _ p hd hc
  intro F Fd F5 norm
  let words : Fin 5→ZMod 5 := fun i => F.coeff i.val
  let t: Fin 3125 := ⟨pack 5 5 words,pack_lt 5 words⟩
  have eq (i:Fin 5) : digit 5 t.val i.val=F.coeff i.val := digit_pack 5 words i
  have term (i:ℕ) (h:i<5) : digit 5 t.val i=F.coeff i := eq ⟨i,h⟩
  have ok:isShort t.val := by
    change FqFiniteCenter.Five.normal _ _ _ _
    rw [term 4 (by decide),term 3 (by decide),term 2 (by decide),term 1 (by decide)];exact norm
  obtain ⟨hh,rows⟩ := shortRowAll t ok
  let J:Fin 166 := ⟨ix t.val,Nat.mod_lt _ (by decide)⟩
  exact FqFiniteCenter.split_of_one_row 5 (codeL (ix t.val)) (codeR (ix t.val)) t.val (v t.val) (b t.val)
    hh (fromGate _ (primeTestAll J).1) (fromGate _ (primeTestAll J).2) F Fd F5 rows eq
end FqCertV3.FiveLow5


open Polynomial FqSmallGate FqMonicThreeOrbit
namespace FqCertV3.Q5N9
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem exact_three (f:(ZMod 5)[X]) (hm:f.Monic) (hn:f.natDegree=9) :
    ∃ g h k:(ZMod 5)[X],g.Monic ∧ h.Monic ∧ k.Monic ∧ Irreducible g ∧
      Irreducible h ∧ Irreducible k ∧ f=g+h+k := by
  apply positive_lower_join (q:=5) (n:=9) (s:=5) (by decide) (by decide)
    (fun i:Fin 40 => FiveHigh9.code i.val) FiveHigh9.irrs _ FiveLow5.every f hm hn
  · intro t
    obtain ⟨hz,hh⟩ := FiveHigh9.rowTestAll t
    refine ⟨⟨FiveHigh9.ix t.val,Nat.mod_lt _ (by decide)⟩, (FiveHigh9.v t.val:ZMod 5), (FiveHigh9.b t.val:ZMod 5), hz, ?_⟩
    intro j; rw [←cast_rowN]; exact zmod_of_mod_eq (hh j)
end FqCertV3.Q5N9
