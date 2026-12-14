import Conjectures.Goldbach.Ogp14FirstUnion13.Part9Node

open OAI.NumberTheory.Transcendence Arith
open Artin Artin.Actions ArtinLines IdealCount FiniteLevel Filter
open scoped Classical
noncomputable section
namespace SixFields.Bad
open Artin.DivisionAux WeierstrassCurve Local Polynomial IsLocalRing
variable {p : ℕ} [Fact p.Prime]

lemma monic_root (f : (O p)[X]) (hm : f.Monic) (hd : f.degree ≠ 0) :
    ∃ t, f.eval t = 0 := (splits_of_monic hm).exists_eval_eq_zero hd

lemma root12 (f : (O p)[X]) (hf : f.degree < 12) :
    ∃ t, t^12 + f.eval t = 0 := by
  have hd : f.degree < ↑(12:ℕ) := by simpa using hf
  obtain ⟨t,ht⟩ := monic_root (Polynomial.X^12 + f) (monic_X_pow_add hd)
    (by rw [degree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact hd),degree_X_pow]; norm_num)
  exact ⟨t,by simpa using ht⟩

/-- For integral j choose one of two families so that c₄ and Δ
have no common root even after reduction. -/
lemma good_model (j : O p) :
    ∃ E : WeierstrassCurve (O p), E.c₄^3 = j*E.Δ ∧ IsUnit E.Δ := by
  by_cases hp : p = 2
  · let f : (O p)[X] := -72 * Polynomial.X^9 + 1728 * Polynomial.X^6 -
      13824 * Polynomial.X^3 - C j * (Polynomial.X^3 - 27)
    obtain ⟨t,ht⟩ := root12 f (by unfold f; compute_degree!)
    let E : WeierstrassCurve (O p) := ⟨t,0,1,0,0⟩
    have hc : E.c₄ = t^4 - 24*t := by simp only [E,c₄,b₂,b₄]; ring
    have hd : E.Δ = t^3 - 27 := by simp only [E,Δ,b₂,b₄,b₆,b₈]; ring
    have he : E.c₄^3 = j*E.Δ := by
      rw [hc,hd]
      simp [f] at ht
      linear_combination ht
    refine ⟨E,he,?_⟩
    by_contra hn
    have h := (not_not.mp (mt (residue_ne_zero_iff_isUnit _).mp hn))
    have h₁ := congrArg (residue (O p)) he
    rw [map_pow,map_mul,h,mul_zero,pow_eq_zero_iff (by decide : 3 ≠ 0)] at h₁
    have h₂ : (2 : k p) = 0 := by
      simpa [hp] using (CharP.cast_eq_zero (k p) p)
    rw [hc,map_sub,map_pow,map_mul,map_ofNat] at h₁
    rw [show (24 : k p) = 0 by linear_combination 12*h₂,zero_mul,sub_zero,
      pow_eq_zero_iff (by decide : 4 ≠ 0)] at h₁
    rw [hd,map_sub,map_pow,h₁,map_ofNat] at h
    apply one_ne_zero (α := k p)
    linear_combination h + 14*h₂
  · let f : (O p)[X] := -144 * Polynomial.X^8 + 6912 * Polynomial.X^4 -
      110592 - C j * (Polynomial.X^4 - 64)
    obtain ⟨t,ht⟩ := root12 f (by unfold f; compute_degree!)
    let E : WeierstrassCurve (O p) := ⟨t,0,0,1,0⟩
    have hc : E.c₄ = t^4 - 48 := by simp only [E,c₄,b₂,b₄]; ring
    have hd : E.Δ = t^4 - 64 := by simp only [E,Δ,b₂,b₄,b₆,b₈]; ring
    have he : E.c₄^3 = j*E.Δ := by
      rw [hc,hd]
      simp [f] at ht
      linear_combination ht
    refine ⟨E,he,?_⟩
    by_contra hn
    have h := (not_not.mp (mt (residue_ne_zero_iff_isUnit _).mp hn))
    have h₁ := congrArg (residue (O p)) he
    rw [map_pow,map_mul,h,mul_zero,pow_eq_zero_iff (by decide : 3 ≠ 0)] at h₁
    have h₂ : (2 : k p) ≠ 0 := by
      have hne : ¬ p ∣ 2 := fun h => hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h)
      simpa using (mt (CharP.cast_eq_zero_iff (k p) p 2).mp hne)
    rw [hc,map_sub,map_pow,map_ofNat] at h₁
    rw [hd,map_sub,map_pow,map_ofNat] at h
    apply pow_ne_zero 4 h₂
    linear_combination h₁ - h

lemma node_model (r : O p) (hr : residue _ r = 0) :
    ∃ a : O p, residue _ a = 0 ∧ -a - 432*a^2 = r := by
  let f : (O p)[X] := Polynomial.X^2 + (Polynomial.X + C (432*r))
  have hm : f.Monic := monic_X_pow_add (by compute_degree!)
  obtain ⟨y,hy,hy'⟩ := lift_root (p := p) (f := f) (by rw [hm.leadingCoeff]; exact isUnit_one)
    (-1) (by simp [f,hr])
  have hu : IsUnit y := (residue_ne_zero_iff_isUnit _).mp (by rw [hy']; simp)
  obtain ⟨u,hu⟩ := hu
  let a := r*(u⁻¹ : (O p)ˣ).val
  have he : a*y = r := by rw [← hu]; unfold a; rw [mul_assoc, Units.inv_mul,mul_one]
  refine ⟨a,by unfold a; rw [map_mul,hr,zero_mul],?_⟩
  simp [f] at hy
  have hy₀ : y ≠ 0 := hu ▸ u.ne_zero
  apply mul_right_cancel₀ hy₀
  linear_combination -a*hy + (y - 432*a)*he

lemma model (j : K p) :
    ∃ E : WeierstrassCurve (O p), E.Δ ≠ 0 ∧ (E.c₄ : K p)^3 = j*(E.Δ : K p) ∧
      ∀ l : Nat.Primes, p ≠ l.val → Residual (E.map (residue (O p))) l.val := by
  by_cases hj : ‖j‖ ≤ 1
  · obtain ⟨E,he,hu⟩ := good_model (p := p) ⟨j,hj⟩
    have : (E.map (residue (O p))).IsElliptic :=
      ⟨by rw [map_Δ]; exact hu.map _⟩
    refine ⟨E,hu.ne_zero,?_,fun l h => residual_good _ l h⟩
    have h := congrArg (algebraMap (O p) (K p)) he
    rw [map_pow,map_mul] at h
    exact h
  have hj' := lt_of_not_ge hj
  have hn : j ≠ 0 := fun h => hj (by simp [h])
  have hi : ‖j⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hj'
  let r : O p := ⟨j⁻¹,hi.le⟩
  obtain ⟨a,ha,he⟩ := node_model r (residue_eq_zero_iff_norm.mpr hi)
  let E : WeierstrassCurve (O p) := ⟨1,0,0,0,a⟩
  have hc : E.c₄ = 1 := by simp [E,c₄,b₂,b₄]
  have hd : E.Δ = r := by
    simp only [E,Δ,b₂,b₄,b₆,b₈]
    linear_combination he
  have hm : E.map (residue (O p)) = node (k p) := by
    simp [E,node,WeierstrassCurve.map,ha]
  refine ⟨E,?_,?_,fun l h => by rw [hm]; exact residual_node l h⟩
  · rw [hd]
    exact fun h => inv_ne_zero hn (congrArg Subtype.val h)
  · rw [hc,hd]
    change (1 : K p)^3 = j*j⁻¹
    rw [one_pow,mul_inv_cancel₀ hn]

/-- After one finite extension of the base there is a smooth torsion point
at every level prime to the residue characteristic. -/
theorem fixed_at (W : WeierstrassCurve ℤ) [(Rational W).IsElliptic] (p : Nat.Primes) :
    LocalDifferent.FixedPointAt W p := by
  let F := W.baseChange (K p.val)
  have : F.IsElliptic := DivisionAux.elliptic
  obtain ⟨E,hd,hj,he⟩ := model (p := p.val) F.j
  let V := E.baseChange (K p.val)
  have hΔ : V.Δ = (E.Δ : K p.val) := map_Δ _ _
  have h₄ : V.c₄ = (E.c₄ : K p.val) := map_c₄ _ _
  have : V.IsElliptic :=
    ⟨isUnit_iff_ne_zero.mpr (by rw [hΔ]; exact fun h => hd (Subtype.ext h))⟩
  have hV : F.j = V.j := by
    change F.j = ((V.Δ'⁻¹ : (K p.val)ˣ) : K p.val) * V.c₄^3
    rw [Units.val_inv_eq_inv_val,coe_Δ',h₄,hΔ,hj,mul_left_comm,
      inv_mul_cancel₀ (show (E.Δ : K p.val) ≠ 0 from fun h => hd (Subtype.ext h)),mul_one]
  obtain ⟨C,hC⟩ := exists_variableChange_of_j_eq F V hV
  have : WeierstrassCurve.IsIntegral (O p.val) V := ⟨⟨E,rfl⟩⟩
  have hm : integralModel (O p.val) V = E :=
    WeierstrassCurve.map_injective (f := algebraMap (O p.val) (K p.val))
      Subtype.val_injective (baseChange_integralModel_eq _ _)
  apply of_model p C V hC
  rw [hm]
  exact he

end SixFields.Bad
