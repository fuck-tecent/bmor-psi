import Conjectures.Cuts.Refute6f3ceaea66519c168e6f2865.Kourovka2052Spec
import Conjectures.Cuts.Refute6f3ceaea66519c168e6f2865.Kourovka2052Section1
import Conjectures.Cuts.Refute6f3ceaea66519c168e6f2865.Kourovka2052CharTheory
import Conjectures.Cuts.Refute6f3ceaea66519c168e6f2865.Kourovka2052ClassFormulas
import Conjectures.Cuts.Refute6f3ceaea66519c168e6f2865.Kourovka2052Solvability
import Conjectures.Cuts.Refute6f3ceaea66519c168e6f2865.Kourovka2052SieveBridge

/-
MIT License

Copyright (c) 2026 Sohaib Ali

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

来源 https://github.com/SohaibAli9/math-research
改动：证明分片、导入重定位、冻结声明桥接。
-/
section
namespace Kourovka2052

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma prime_index_coprime_complement_classNum
    (X : Type) [Group X] [Finite X] (Y C : Subgroup X) [Y.Normal] (p : ℕ)
    (hp : p.Prime) (hidx : Y.index = p) (hcop : Nat.Coprime p (Nat.card Y))
    (hcomp : Y.IsComplement' C) :
    p * classNum X =
      classNum Y + (p ^ 2 - 1) * classNum ((Subgroup.centralizer (C : Set X)).subgroupOf Y) := by
  have hCcard : Nat.card C = p := by
    have hmul : Nat.card Y * Nat.card C = Nat.card X := by
      let e : Y × C ≃ X := Equiv.ofBijective (fun q => (q.1 : X) * (q.2 : X)) ⟨hcomp.1, hcomp.2⟩
      rw [← Nat.card_prod, Nat.card_congr e]
    have hidx_mul := Subgroup.card_mul_index Y
    rw [hidx] at hidx_mul
    exact Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := Y)) (hmul.trans hidx_mul.symm)
  have hcop' : Nat.Coprime (Nat.card Y) (Nat.card C) := by
    rw [hCcard]; exact hcop.symm
  have h5 := coprime_semidirect_classNum Y C hcomp hcop'
  rw [hCcard] at h5
  have : Fact p.Prime := ⟨hp⟩
  have hCcyc : IsCyclic C := isCyclic_of_prime_card hCcard
  have hCcomm : ∀ a b : C, a * b = b * a := fun a b =>
    (IsMulCommutative.is_comm (M := C)).comm a b
  classical
  let _ : Fintype C := Fintype.ofFinite C
  have hcomm_eq : commPairFinset C = Finset.univ := by
    ext ⟨u, v⟩
    simp [commPairFinset, hCcomm]
  rw [hcomm_eq] at h5
  
  have h11 : centralizerIn Y (1 : X) (1 : X) = Y := by
    ext x
    simp [centralizerIn, Subgroup.mem_centralizer_iff]
  have hne11 : ∀ q : C × C, q ≠ (1, 1) →
      centralizerIn Y (q.1 : X) (q.2 : X) = Y ⊓ Subgroup.centralizer (C : Set X) := by
    intro ⟨u, v⟩ hne
    have hgen : ∃ g : C, g ≠ 1 ∧ (g = u ∨ g = v) := by
      by_cases hu : u = 1
      · have hv : v ≠ 1 := fun hv => hne (Prod.ext hu hv)
        exact ⟨v, hv, Or.inr rfl⟩
      · exact ⟨u, hu, Or.inl rfl⟩
    obtain ⟨g, hg_ne, hguv⟩ := hgen
    have hzg : Subgroup.zpowers g = ⊤ := by
      have hcard_dvd : Nat.card (Subgroup.zpowers g) ∣ p := by
        rw [← hCcard]; exact Subgroup.card_subgroup_dvd_card _
      rcases (Nat.dvd_prime hp).mp hcard_dvd with h1 | hp'
      · exfalso
        have hbot : Subgroup.zpowers g = ⊥ := Subgroup.card_eq_one.mp h1
        have hgmem : g ∈ (⊥ : Subgroup C) := hbot ▸ Subgroup.mem_zpowers g
        exact hg_ne (Subgroup.mem_bot.mp hgmem)
      · exact Subgroup.eq_top_of_card_eq _ (by rw [hp', hCcard])
    ext x
    simp only [centralizerIn, Subgroup.mem_inf, Subgroup.mem_centralizer_iff, SetLike.mem_coe]
    constructor
    · rintro ⟨hxY, huv⟩
      refine ⟨hxY, ?_⟩
      intro c hcC
      have hc_mem : (⟨c, hcC⟩ : C) ∈ Subgroup.zpowers g := hzg ▸ Subgroup.mem_top _
      obtain ⟨k, hk⟩ := hc_mem
      have hgx : (g : X) * x = x * (g : X) := by
        rcases hguv with rfl | rfl
        · exact huv (g : X) (Or.inl rfl)
        · exact huv (g : X) (Or.inr rfl)
      have hgkx : (g : X) ^ k * x = x * (g : X) ^ k := (Commute.zpow_left hgx k).eq
      have hc_eq : c = (g : X) ^ k := by
        have := congrArg (Subtype.val : C → X) hk
        simpa using this.symm
      rw [hc_eq]; exact hgkx
    · rintro ⟨hxY, hxC⟩
      refine ⟨hxY, ?_⟩
      intro h hh
      rcases hh with rfl | rfl
      · exact hxC u.1 u.2
      · exact hxC v.1 v.2
  have hsub_equiv : ((Y ⊓ Subgroup.centralizer (C : Set X) : Subgroup X) : Type) ≃*
      ((Subgroup.centralizer (C : Set X)).subgroupOf Y : Type) :=
    { toFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
      invFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      map_mul' := fun _ _ => rfl }
  have hsub_class :
      classNum (Y ⊓ Subgroup.centralizer (C : Set X) : Subgroup X) =
      classNum ((Subgroup.centralizer (C : Set X)).subgroupOf Y) :=
    classNum_congr hsub_equiv
  rw [← Finset.add_sum_erase Finset.univ
    (fun q : C × C => classNum (centralizerIn Y (q.1 : X) (q.2 : X)))
    (Finset.mem_univ ((1 : C), (1 : C)))] at h5
  have hfirst : classNum (centralizerIn Y ((1 : C) : X) ((1 : C) : X)) = classNum Y := by
    simp only [OneMemClass.coe_one]
    exact classNum_congr (MulEquiv.subgroupCongr h11)
  have hrest :
      ∑ q ∈ Finset.univ.erase ((1 : C), (1 : C)), classNum (centralizerIn Y (q.1 : X) (q.2 : X)) =
      (p ^ 2 - 1) * classNum ((Subgroup.centralizer (C : Set X)).subgroupOf Y) := by
    have hconst : ∀ q ∈ Finset.univ.erase ((1 : C), (1 : C)),
        classNum (centralizerIn Y (q.1 : X) (q.2 : X)) =
        classNum ((Subgroup.centralizer (C : Set X)).subgroupOf Y) := by
      intro q hq
      have hne : q ≠ (1, 1) := (Finset.mem_erase.mp hq).1
      rw [hne11 q hne, hsub_class]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
    congr 1
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_prod, ← Nat.card_eq_fintype_card, hCcard, sq]
  rw [hfirst, hrest] at h5
  exact h5

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma single_free_complement_classNum
    (X : Type) [Group X] [Finite X] (P H : Subgroup X) [P.Normal]
    (hcomp : P.IsComplement' H) (hcop : Nat.Coprime (Nat.card P) (Nat.card H))
    (hPcomm : IsMulCommutative P)
    (hfree : ∀ h : H, h ∉ (Subgroup.centralizer (P : Set X)).subgroupOf H →
      ∀ x ∈ P, (h : X) * x * (h : X)⁻¹ = x → x = 1) :
    let A : Subgroup H := (Subgroup.centralizer (P : Set X)).subgroupOf H
    A.index * classNum X = A.index * classNum H + (Nat.card P - 1) * classNum A := by
  intro A
  have hker_eq : (conjAction P H).ker = A := by
    ext h
    simp only [MonoidHom.mem_ker, A, Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_iff,
      SetLike.mem_coe]
    constructor
    · intro hh x hxP
      have := congrArg (fun φ : MulAut P => (φ ⟨x, hxP⟩ : X)) hh
      simp only [conjAction, cf_conjAutNormal, MulAut.one_apply, MonoidHom.coe_mk,
        OneHom.coe_mk, MulEquiv.coe_mk, Equiv.coe_fn_mk] at this
      calc x * (h : X) = (h : X) * x * (h : X)⁻¹ * (h : X) := by rw [this]
        _ = (h : X) * x := by group
    · intro hh
      ext ⟨x, hxP⟩
      change (h : X) * x * (h : X)⁻¹ = x
      rw [← hh x hxP]
      group
  have hfree' : ∀ h ∉ (conjAction P H).ker, ∀ z : P, (h : X) * (z : X) * (h : X)⁻¹ = z → z = 1 := by
    intro h hh z hz
    rw [hker_eq] at hh
    exact Subtype.ext (hfree h hh z.1 z.2 hz)
  have h7 := coprime_semidirect_single_free P H hcomp hcop hfree'
  rw [hker_eq] at h7
  rcases h7 with ⟨hd_dvd, hkeq⟩
  have hd_sub : A.index ∣ Nat.card P - 1 := dvd_trans hd_dvd (Nat.gcd_dvd_right _ _)
  calc A.index * classNum X
      = A.index * (classNum H + (Nat.card P - 1) / A.index * classNum A) := by rw [hkeq]
    _ = A.index * classNum H + (A.index * ((Nat.card P - 1) / A.index)) * classNum A := by ring
    _ = A.index * classNum H + (Nat.card P - 1) * classNum A := by
        rw [Nat.mul_div_cancel' hd_sub]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem isSolvable_of_odd_diff_262144
    (G : Type) [Group G] [Finite G]
    (hodd : Odd (Nat.card G)) (hdiff : Nat.card G = classNum G + 262144) :
    Group.IsSolvable G := by
  have h48 : ¬ (3 ∣ Nat.card G) → 48 ∣ Nat.card G - classNum G :=
    fortyeight_dvd_card_sub_classNum hodd
  obtain ⟨_, hgt, hle, h3, _, hcop⟩ := diff_262144_bounds hodd hdiff h48
  exact isSolvable_of_diff_262144 G hodd hdiff ⟨hgt, hle, h3, hcop⟩
    (fun S _ _ _ hnonab x hx p i hp =>
      not_prime_pow_conjClass_card_of_isSimpleGroup hnonab hx hp i)
    (fun X _ _ H Q _ _ f hf => section_commProb_mono H f hf)
    (fun X _ _ Z₀ hZ hdisj => card_dvd_classNum_of_central_disjoint_commutator Z₀ hZ hdisj)
    (fun X _ _ Y C _ p hp hidx hcop hcomp =>
      prime_index_coprime_complement_classNum X Y C p hp hidx hcop hcomp)
    (fun X _ _ P H _ hcomp hcop hPcomm hfree _ =>
      single_free_complement_classNum X P H hcomp hcop hPcomm hfree)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem order_mem_eight_residuals
    (G : Type) [Group G] [Finite G]
    (hodd : Odd (Nat.card G)) (hdiff : Nat.card G = classNum G + 262144) :
    Nat.card G ∈ ([263169, 263655, 264627, 266625, 268119, 269325, 273375, 299475] : List ℕ) := by
  have : Group.IsSolvable G := isSolvable_of_odd_diff_262144 G hodd hdiff
  exact order_mem_eight_residuals_of_solvable G hodd hdiff

end Kourovka2052
