import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriBumpMass
import Conjectures.Goldbach.FixedEvenWideTwoSlopeGroupedPowerSaving.PhaseDefs
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriFiber

/- TriVaryDefs -/
section

/-! Variation of a first-completion weight. The elementary exponential
inequality adapts Goldbach-Proofs, FixedEvenWideTwoSlopeGroupedPowerSaving.OscSmooth
(Apache-2.0). -/

open scoped FourierTransform SchwartzMap
noncomputable section
namespace Tri

def vWeight (a b z : ℝ) : ℂ := Wh (z*a) * Slope.e (z*b)

private lemma phase_lip (x y : ℝ) : ‖Slope.e x - Slope.e y‖ ≤ 8 * |x-y| := by
  have hp : Slope.e x - Slope.e y = (Slope.e (x-y) - 1) * Slope.e y := by
    rw [sub_mul, one_mul]
    unfold Slope.e
    rw [← Complex.exp_add, Complex.ofReal_sub]
    congr 2
    ring
  have hn : ‖Slope.e y‖ = 1 := by simp [Slope.e, Complex.norm_exp]
  have hx : Slope.e (x-y) = Complex.exp (Complex.I * ((2 * Real.pi * (x-y) : ℝ) : ℂ)) := by
    unfold Slope.e
    congr 1
    push_cast
    ring
  rw [hp, norm_mul, hn, mul_one, hx]
  apply Real.norm_exp_I_mul_ofReal_sub_one_le.trans
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos zero_lt_two Real.pi_pos)]
  exact mul_le_mul_of_nonneg_right (by linarith only [Real.pi_lt_four]) (abs_nonneg _)

theorem Wh_lip : ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : ℝ, ‖Wh x - Wh y‖ ≤ C * |x-y| := by
  let f : 𝓢(ℝ,ℂ) := 𝓕 Wsch
  let C : ℝ := SchwartzMap.seminorm ℝ 0 0 (SchwartzMap.derivCLM ℝ ℂ f)
  have hb (x : ℝ) : ‖deriv (f : ℝ → ℂ) x‖ ≤ C := by
    rw [← SchwartzMap.derivCLM_apply ℝ]
    exact SchwartzMap.norm_le_seminorm ℝ _ _
  refine ⟨C, (norm_nonneg _).trans (hb 0), fun x y => ?_⟩
  rw [← Real.norm_eq_abs]
  exact (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_deriv_le (f := (f : ℝ → ℂ))
    (fun t _ => (f.hasDerivAt t).differentiableAt) (fun t _ => hb t)
    (Set.mem_univ y) (Set.mem_univ x)

theorem vWeight_norm_le (a b z : ℝ) : ‖vWeight a b z‖ ≤ 2 := by
  rw [vWeight, norm_mul, show ‖Slope.e (z*b)‖ = 1 by simp [Slope.e, Complex.norm_exp], mul_one]
  exact Wh_norm_le _

theorem vWeight_bound : ∃ C : ℝ, 0 < C ∧ ∀ a b : ℝ, |a| ≤ 2 → |b| ≤ 4 → ∀ z : ℝ,
    ‖vWeight a b z‖ ≤ C ∧ ∀ z' : ℝ, ‖vWeight a b z - vWeight a b z'‖ ≤ C * |z-z'| := by
  obtain ⟨A,hA,h⟩ := Wh_lip
  refine ⟨2*A + 64, by positivity, fun a b ha hb z =>
    ⟨(vWeight_norm_le _ _ _).trans (by linarith), fun y => ?_⟩⟩
  have hn : ‖Slope.e (z*b)‖ = 1 := by simp [Slope.e, Complex.norm_exp]
  have hx : ‖Wh (z*a) - Wh (y*a)‖ ≤ A * (|z-y| * 2) := by
    refine (h _ _).trans ?_
    rw [← sub_mul, abs_mul]
    gcongr
  have hy : ‖Slope.e (z*b) - Slope.e (y*b)‖ ≤ 8 * (|z-y| * 4) := by
    refine (phase_lip _ _).trans ?_
    rw [← sub_mul, abs_mul]
    gcongr
  rw [show vWeight a b z - vWeight a b y =
      (Wh (z*a) - Wh (y*a)) * Slope.e (z*b) +
        Wh (y*a) * (Slope.e (z*b) - Slope.e (y*b)) by unfold vWeight; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, hn, mul_one]
  refine (add_le_add hx (mul_le_mul (Wh_norm_le _) hy (norm_nonneg _) (by norm_num))).trans_eq ?_
  ring

end Tri
end

end

/- TriFrontDefs -/
section

/-! Fixed-shift sums after completion in the original long variable. -/
namespace Tri
open Finset
noncomputable section

def stripe (Q U p t j : ℕ) : Finset (ℕ × ℕ) :=
  Ico Q (2*Q) ×ˢ ((vs U p t j).filter fun v => U ≤ p*v ∧ p*v < 2*U)

def ratio (x D Q U s : ℕ) (h : ℤ) : ℝ := (h:ℝ)*D/((s:ℝ)*B x D Q U)

def front (x D Q U E p t j q v : ℕ) (R : ℝ) (S : Finset ℕ) (a : ℕ → ℂ) : ℂ :=
  ∑ z ∈ (S.erase t) ×ˢ modes x D Q U,
    vWeight (B x D Q U * R / ((D:ℝ)*q*t))
      (B x D Q U * (2*x) / ((D:ℝ)*q*t*(p*v))) (ratio x D Q U z.1 z.2) *
      (if z.1.Coprime (p*v) then
        (a z.1 * ((D:ℂ)/z.1)) * osc (E*(2*x)) (E*q) z.1 t p v j z.2 else 0)

def FrontAt (x D Q U E p t j : ℕ) : Prop :=
  ∀ {R : ℝ}, ValidR x U R → ∀ {S : Finset ℕ}, S ⊆ sset x D →
  ∀ (a : ℕ → ℂ), (∀ s ∈ S, ‖a s‖ ≤ 1) →
  ∑ z ∈ stripe Q U p t j, ‖front x D Q U E p t j z.1 z.2 R S a‖ ≤
    (E:ℝ)*Q*U*D / (L x)^170

end
end Tri

end

/- TriStripe -/
section

/-! Cauchy on the original progression strip. The two smooth cutoffs
are both one on the image of the strip under (q,v) ↦ (v,Eq). -/

open Finset
namespace Tri

private theorem stripe_size (Q U p t j : ℕ) (hp : 0 < p) :
    (stripe Q U p t j).card * p ≤ 2*Q*U := by
  have hsub : ((vs U p t j).filter fun v => U ≤ p*v ∧ p*v < 2*U) ⊆
      Icc 1 (2*U/p) := by
    intro v hv
    obtain ⟨hv', _, hv2⟩ := mem_filter.mp hv
    refine mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hv').1).1, ?_⟩
    exact (Nat.le_div_iff_mul_le hp).mpr (by rw [mul_comm]; exact hv2.le)
  have hsize := card_le_card hsub
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hsize
  rw [stripe, card_product, Nat.card_Ico, show 2*Q - Q = Q by omega, mul_assoc]
  exact (Nat.mul_le_mul_left Q
    ((Nat.mul_le_mul_right p hsize).trans (Nat.div_mul_le_self (2*U) p))).trans_eq
      (by ring)

private theorem stripe_square {x D Q U E p t j : ℕ} (hc : Cluster x D Q U E p t j)
    (I : Finset (ℕ × ℤ)) (b : ℕ → ℤ → ℂ) :
    (∑ z ∈ stripe Q U p t j, ‖arr (E*(2*x)) (E*z.1) t p z.2 j I b‖^2) ≤
      square x Q U E p t j I b := by
  let f : ℕ × ℕ → ℕ × ℕ := fun z => (z.2, E*z.1)
  let w : ℕ × ℕ → ℝ := fun z =>
    W ((p:ℝ)*z.1/U) * (W ((z.2:ℝ)/((E:ℝ)*Q)) * ‖arr (E*(2*x)) z.2 t p z.1 j I b‖^2)
  have hinj : Function.Injective f := by
    intro y z he
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hc.he (congrArg Prod.snd he))
      (congrArg Prod.fst he)
  have he : 0 < (E:ℝ) := Nat.cast_pos.mpr hc.he
  have hq : 0 < (Q:ℝ) := Nat.cast_pos.mpr hc.hq
  have hu : 0 < (U:ℝ) := Nat.cast_pos.mpr hc.hu
  have hsub : (stripe Q U p t j).image f ⊆ vs U p t j ×ˢ wide ((E:ℝ)*Q) := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
    obtain ⟨hzq, hzv⟩ := mem_product.mp hz
    obtain ⟨hlo, hhi⟩ := mem_Ico.mp hzq
    refine mem_product.mpr ⟨(mem_filter.mp hzv).1, mem_Icc.mpr ⟨?_, ?_⟩⟩
    · exact Nat.mul_pos hc.he (hc.hq.trans_le hlo)
    · apply Nat.le_floor
      change ((E*z.1:ℕ):ℝ) ≤ _
      rw [Nat.cast_mul]
      have hhi' : (z.1:ℝ) ≤ 2*Q := by exact_mod_cast hhi.le
      exact (mul_le_mul_of_nonneg_left hhi' he.le).trans (by nlinarith only [mul_pos he hq])
  calc
    _ = ∑ y ∈ (stripe Q U p t j).image f, w y := by
      rw [sum_image hinj.injOn]
      refine sum_congr rfl fun z hz => ?_
      obtain ⟨hzq, hzv⟩ := mem_product.mp hz
      obtain ⟨hlo, hhi⟩ := mem_Ico.mp hzq
      obtain ⟨_, hv, hv'⟩ := mem_filter.mp hzv
      have hwv : W ((p:ℝ)*z.2/U) = 1 := by
        apply W_one
        refine ⟨(one_le_div hu).mpr ?_, (div_le_iff₀ hu).mpr ?_⟩
        · exact_mod_cast hv
        · exact_mod_cast hv'.le
      have hwq : W (((E*z.1:ℕ):ℝ)/((E:ℝ)*Q)) = 1 := by
        rw [Nat.cast_mul, mul_div_mul_left _ _ he.ne']
        apply W_one
        refine ⟨(one_le_div hq).mpr ?_, (div_le_iff₀ hq).mpr ?_⟩
        · exact_mod_cast hlo
        · exact_mod_cast hhi.le
      simp only [w, f, hwv, hwq, one_mul]
    _ ≤ ∑ y ∈ vs U p t j ×ˢ wide ((E:ℝ)*Q), w y := by
      apply sum_le_sum_of_subset_of_nonneg hsub
      exact fun y _ _ => mul_nonneg (W_nonneg _) (mul_nonneg (W_nonneg _) (sq_nonneg _))
    _ = _ := by
      rw [sum_product]
      simp only [w, square, mul_sum]

theorem front_cs {x D Q U E p t j : ℕ} (hc : Cluster x D Q U E p t j)
    (hSq : SquareAt x D Q U E p t j) {I : Finset (ℕ × ℤ)} (hI : ValidI x D Q U t I)
    (b : ℕ → ℤ → ℂ) (hb : ∀ z ∈ I, ‖b z.1 z.2‖ ≤ 1) :
    (∑ z ∈ stripe Q U p t j, ‖arr (E*(2*x)) (E*z.1) t p z.2 j I b‖) ≤
      2*(E:ℝ)*Q*U*D / (L x)^175 := by
  have hcard : ((stripe Q U p t j).card:ℝ)*p ≤ 2*(Q:ℝ)*U := by
    exact_mod_cast stripe_size Q U p t j hc.hp
  have he : (1:ℝ) ≤ E := by exact_mod_cast hc.he
  have hL : 0 ≤ L x := Real.rpow_nonneg (Nat.cast_nonneg _) _
  apply le_of_sq_le_sq _ (by positivity)
  refine sq_sum_le_card_mul_sum_sq.trans ?_
  refine (mul_le_mul_of_nonneg_left
    ((stripe_square hc I b).trans (hSq I hI b hb)) (Nat.cast_nonneg _)).trans ?_
  rw [alloc, ← mul_div_assoc, div_pow, ← pow_mul]
  apply div_le_div_of_nonneg_right _ (pow_nonneg hL 350)
  calc
    _ = ((stripe Q U p t j).card:ℝ)*p * ((E:ℝ)*U*Q*D^2) := by ring
    _ ≤ 2*(Q:ℝ)*U * ((E:ℝ)*U*Q*D^2) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 1 * (2*(Q:ℝ)*U * ((E:ℝ)*U*Q*D^2)) := (one_mul _).symm
    _ ≤ (2*(E:ℝ)) * (2*(Q:ℝ)*U * ((E:ℝ)*U*Q*D^2)) :=
      mul_le_mul_of_nonneg_right (by linarith only [he]) (by positivity)
    _ = _ := by ring

end Tri

end
