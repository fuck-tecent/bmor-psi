import Mathlib

open Finset
namespace RadicalEstimate
noncomputable def w (e : ℝ) (p k : ℕ) : ℝ :=
  if k = 0 then 1 else (p : ℝ)⁻¹ * ((p : ℝ)^e)⁻¹ ^ k

lemma loc {e : ℝ} (he : 0 < e) {p : ℕ} (hp : 2 ≤ p) (X : ℕ) :
    (∑ k ∈ range (X+1), w e p k) ≤
    Real.exp ((1 - ((2:ℝ)^e)⁻¹)⁻¹ * (1 / (p : ℝ)^(1+e))) := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : 0 < (p : ℝ) := by linarith
  have ht : ((2:ℝ)^e)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) he)
  have hu : ((p:ℝ)^e)⁻¹ ≤ ((2:ℝ)^e)⁻¹ :=
    inv_anti₀ (by positivity) (Real.rpow_le_rpow (by norm_num) h he.le)
  have hs : (∑ k ∈ range X, ((p:ℝ)^e)⁻¹ ^ k) ≤ (1 - ((2:ℝ)^e)⁻¹)⁻¹ := by
    rw [← tsum_geometric_of_lt_one (by positivity) ht]
    exact le_trans (sum_le_sum (fun i _ => pow_le_pow_left₀ (by positivity) hu i))
      ((summable_geometric_of_lt_one (by positivity) ht).sum_le_tsum _ (by intros; positivity))
  apply le_trans _ (Real.add_one_le_exp _)
  rw [sum_range_succ']
  simp only [w, Nat.succ_ne_zero, ite_false, ite_true, pow_succ, ← mul_sum, ← sum_mul]
  rw [Real.rpow_add hp0, Real.rpow_one, one_div, mul_inv]
  exact add_le_add_left (by
    calc
      _ ≤ (p:ℝ)⁻¹ * ((1 - ((2:ℝ)^e)⁻¹)⁻¹ * ((p:ℝ)^e)⁻¹) := by gcongr
      _ = _ := by ring) _

lemma sub {n X : ℕ} (h : n ∈ Icc 1 X) : n.primeFactors ⊆ Icc 2 X := by
  intro p hp
  obtain ⟨hp,hd,hn⟩ := Nat.mem_primeFactors.mp hp
  exact mem_Icc.mpr ⟨hp.two_le, (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd).trans (mem_Icc.mp h).2⟩

lemma zero {n p : ℕ} (hp : p ∉ n.primeFactors) : n.factorization p = 0 := by
  simpa [← Nat.support_factorization, Finsupp.mem_support_iff] using hp

lemma wt (e : ℝ) {n X : ℕ} (hn : n ∈ Icc 1 X) :
    (∏ p ∈ Icc 2 X, w e p (n.factorization p)) =
      ((n.primeFactors.prod id : ℕ) : ℝ)⁻¹ * ((n:ℝ)^e)⁻¹ := by
  have h0 := (mem_Icc.mp hn).1
  rw [← prod_subset (sub hn) (f := fun p => w e p (n.factorization p))
    (by intro p _ hp; simp [w, zero hp])]
  calc
    _ = ∏ p ∈ n.primeFactors, (p:ℝ)⁻¹ * (((p:ℝ)^n.factorization p)^e)⁻¹ := by
      apply prod_congr rfl
      intro p hp
      have hh : n.factorization p ≠ 0 := by
        simpa [← Nat.support_factorization, Finsupp.mem_support_iff] using hp
      rw [w, ite_eq_right_of_eq_false _ _ (eq_false hh), inv_pow, ← Real.rpow_mul_natCast (by positivity), mul_comm e,
        Real.rpow_natCast_mul (by positivity)]
    _ = _ := by
      have hn' : (∏ p ∈ n.primeFactors, (p:ℝ)^n.factorization p) = n := by
        exact_mod_cast (Nat.prod_primeFactors_pow_factorization (by omega : n ≠ 0)).symm
      rw [prod_mul_distrib, prod_inv_distrib, prod_inv_distrib,
        Real.finsetProd_rpow _ _ (by intros; positivity), hn', Nat.cast_prod]
      simp

lemma bound {e : ℝ} (he : 0 < e) (X : ℕ) (s : Finset ℕ) (hs : s ⊆ Icc 1 X) :
    (∑ n ∈ s, ((n.primeFactors.prod id : ℕ) : ℝ)⁻¹ * ((n:ℝ)^e)⁻¹) ≤
      Real.exp (∑' p : ℕ, (1 - ((2:ℝ)^e)⁻¹)⁻¹ * (1 / (p:ℝ)^(1+e))) := by
  classical
  let S := Icc 2 X
  let f := fun (n : ℕ) (p : S) => n.factorization p.val
  let v := fun (g : S → ℕ) => ∏ p : S, w e p.val (g p)
  have hi : Set.InjOn f (s : Set ℕ) := by
    intro a ha b hb hab
    have ha' := (mem_Icc.mp (hs ha)).1
    have hb' := (mem_Icc.mp (hs hb)).1
    apply Nat.factorization_inj (show a ≠ 0 by omega) (show b ≠ 0 by omega)
    ext p
    by_cases hp : p ∈ S
    · exact congrFun hab ⟨p,hp⟩
    · rw [zero (mt (@sub a X (hs ha) p) hp), zero (mt (@sub b X (hs hb) p) hp)]
  have hsub : s.image f ⊆ Fintype.piFinset (fun _ : S => range (X+1)) := by
    intro g hg
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hg
    obtain ⟨hl,hr⟩ := mem_Icc.mp (hs hn)
    apply Fintype.mem_piFinset.mpr
    intro p
    exact mem_range.mpr ((Nat.factorization_lt p.val (by omega : n ≠ 0)).trans_le (by omega))
  let c := (1 - ((2:ℝ)^e)⁻¹)⁻¹
  have hc : 0 ≤ c := inv_nonneg.mpr (sub_nonneg.mpr
    (inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) he)).le)
  calc
    _ = ∑ g ∈ s.image f, v g := by
      rw [sum_image hi]
      apply sum_congr rfl
      intro n hn
      exact (wt e (hs hn)).symm.trans
        (prod_coe_sort S (fun p => w e p (n.factorization p))).symm
    _ ≤ ∑ g ∈ Fintype.piFinset (fun _ : S => range (X+1)), v g := by
      apply sum_le_sum_of_subset_of_nonneg hsub
      intro g _ _
      apply prod_nonneg
      intro p _
      unfold w
      split <;> positivity
    _ = ∏ p ∈ S, ∑ k ∈ range (X+1), w e p k := by
      rw [← prod_coe_sort S (fun p => ∑ k ∈ range (X+1), w e p k)]
      exact (prod_univ_sum (fun _ : S => range (X+1)) (fun p k => w e p.val k)).symm
    _ ≤ ∏ p ∈ S, Real.exp (c * (1 / (p:ℝ)^(1+e))) := by
      apply Finset.prod_le_prod₀
      · intro p _
        apply sum_nonneg
        intro k _
        unfold w
        split <;> positivity
      · exact fun p hp => loc he (mem_Icc.mp hp).1 X
    _ ≤ _ := by
      rw [← Real.exp_sum]
      apply Real.exp_le_exp.mpr
      exact ((Real.summable_one_div_nat_rpow.mpr (show 1 < 1 + e by linarith)).mul_left c).sum_le_tsum
        _ (fun p _ => mul_nonneg hc (by positivity))

end RadicalEstimate

theorem Conjectures.Goldbach.RedSmallRadicalWindowCount : (by
  classical
  exact
    let rad := fun n : ℕ => n.primeFactors.prod id
    ∀ η ε : ℝ, 0 < η → η < 1 → 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ X : ℕ, 1 ≤ X →
        (((Finset.Icc 1 X).filter fun n => (rad n : ℝ) ≤ (n : ℝ)^η).card : ℝ)
           ≤ C * (X : ℝ)^(η+ε)) := by
  classical
  dsimp only
  intro η ε hη _ hε
  refine ⟨Real.exp (∑' p : ℕ, (1 - ((2:ℝ)^ε)⁻¹)⁻¹ * (1 / (p:ℝ)^(1+ε))),
    Real.exp_pos _, ?_⟩
  intro X hX
  let s := (Icc (1:ℕ) X).filter fun n : ℕ => ((n.primeFactors.prod id : ℕ) : ℝ) ≤ (n:ℝ)^η
  have hxp : 0 < (X:ℝ) := by exact_mod_cast hX
  apply (div_le_iff₀ (by positivity : 0 < (X:ℝ)^(η+ε))).mp
  refine le_trans ?_ (RadicalEstimate.bound hε X s (filter_subset _ _))
  change (s.card : ℝ) / _ ≤ _
  rw [div_eq_mul_inv, ← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro n hn
  obtain ⟨hn,hr⟩ := mem_filter.mp hn
  obtain ⟨hn1,hnX⟩ := mem_Icc.mp hn
  have hnp : 0 < (n:ℝ) := by exact_mod_cast hn1
  have hrp : 0 < ((n.primeFactors.prod id : ℕ) : ℝ) := by
    exact_mod_cast prod_pos (fun p hp => (Nat.mem_primeFactors.mp hp).1.pos)
  rw [← mul_inv, Real.rpow_add hxp]
  apply inv_anti₀ (by positivity)
  have hnx : (n:ℝ) ≤ X := by exact_mod_cast hnX
  exact mul_le_mul (hr.trans (Real.rpow_le_rpow hnp.le hnx hη.le))
    (Real.rpow_le_rpow hnp.le hnx hε.le) (by positivity) (by positivity)
