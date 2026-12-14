import Conjectures.Goldbach.ZwsSharp.FixedPolynomial
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.Harmonic.Bounds

/- Adapted from Zhe Wei (nabla), Higgsinos/goldbach 8e970333, Apache-2.0.
   SpectralChen sources: FixedDyadic, CharacterConductor, CharacterInterval. Grouped and scoped for this proof. -/
/- FixedDyadic.lean -/
section
noncomputable section
namespace SpectralChen.LargeSieve
open Finset Real
open scoped Classical

theorem finite_fourth {α : Type*} (s : Finset α) (b : α → ℂ) :
    ‖∑ i ∈ s, b i‖^4 ≤ (s.card:ℝ)^3 * ∑ i ∈ s, ‖b i‖^4 := by
  have h := sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun i => ‖b i‖^2)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, ← pow_mul] at h
  calc
    _ = (‖∑ i ∈ s, b i‖^2)^2 := by ring
    _ ≤ ((s.card:ℝ) * ∑ i ∈ s, ‖b i‖^2)^2 :=
      pow_le_pow_left₀ (sq_nonneg _) (finite_cauchy s b) 2
    _ ≤ _ := by
      rw [mul_pow, show (s.card:ℝ)^3 = (s.card:ℝ)^2*s.card by ring, mul_assoc]
      exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

theorem fourth_blocks {α β : Type*} (s : Finset α) (t : Finset β)
    (b : α → β → ℂ) {C : ℝ}
    (h : ∀ i ∈ s, (∑ j ∈ t, ‖b i j‖^4) ≤ C) :
    (∑ j ∈ t, ‖∑ i ∈ s, b i j‖^4) ≤ (s.card:ℝ)^4 * C := by
  refine (sum_le_sum (fun j (_ : j ∈ t) => finite_fourth s (fun i => b i j))).trans ?_
  rw [← mul_sum, sum_comm, pow_succ _ 3, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((sum_le_sum h).trans_eq (by rw [sum_const, nsmul_eq_mul]))
    (by positivity)

theorem geometric_scale {r X T : ℝ} (hr : 0 < r) (hX : 0 < X)
    (hT : 0 < T) (hx : r ≤ X^2) :
    (r+(2*T)^2)*(2*T)^2*min X (r/T)^4 ≤ 20 * r^3 * X^2 := by
  let A := min X (r/T)
  have ha : 0 ≤ A := by unfold A; positivity
  have ht : T*A ≤ r := by
    rw [mul_comm]
    exact (le_div_iff₀ hT).mp (min_le_right _ _)
  have hb : T*A^2 ≤ r*X := by
    rw [sq, ← mul_assoc]
    exact mul_le_mul ht (min_le_left _ _) ha hr.le
  calc
    _ = 4*r*(T*A^2)^2 + 16*(T*A)^4 := by unfold A; ring
    _ ≤ 4*r*(r*X)^2 + 16*r^4 := by gcongr
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hx (show 0 ≤ r^3 by positivity)]

def frequencyLoss (r : ℕ) := (1+Real.log ((2*(r:ℝ))^2))^4

theorem dyadic_fourth (r : ℕ) [NeZero r] (s : Finset ℕ) (a : ℕ → ℂ)
    {X : ℝ} (hX : 0 < X) (hx : (r:ℝ) ≤ X^2) {T : ℕ} (hT : 0 < T) (ht : T ≤ r)
    (hs : s ⊆ Ico T (2*T)) (ha : ∀ j ∈ s, ‖a j‖ ≤ X ∧ ‖a j‖ ≤ (r:ℝ)/j) :
    (∑ χ ∈ primitiveChars r, ‖twisted s a χ‖^4) ≤
    20*(r:ℝ)^3*X^2*frequencyLoss r := by
  have hs' : s ⊆ Icc 1 (2*T) := fun j h => mem_Icc.mpr
    ⟨hT.trans_le (mem_Ico.mp (hs h)).1, (mem_Ico.mp (hs h)).2.le⟩
  have ha' : ∀ j ∈ s, ‖a j‖ ≤ min X ((r:ℝ)/T) := by
    intro j hj
    exact le_min (ha _ hj).1 ((ha _ hj).2.trans (div_le_div_of_nonneg_left
      (by positivity) (by positivity) (by exact_mod_cast (mem_Ico.mp (hs hj)).1)))
  have hdiv := fourpoly r s a hs' ha'
  push_cast at hdiv
  have hr : 0 < (r:ℝ) := by exact_mod_cast NeZero.pos r
  have hlog : (1+Real.log ((2*(T:ℝ))^2))^4 ≤ frequencyLoss r := by
    have hu : 1 ≤ (T:ℝ) := by exact_mod_cast hT
    have hp : 0 ≤ Real.log ((2*(T:ℝ))^2) := log_nonneg (one_le_pow₀ (by linarith))
    unfold frequencyLoss
    gcongr
  refine hdiv.trans ?_
  rw [mul_right_comm _ ((1+Real.log ((2*(T:ℝ))^2))^4)]
  exact mul_le_mul (geometric_scale hr hX (by positivity) hx) hlog
    (by positivity) (by positivity)

def dyadicLoss (r : ℕ) := (((Nat.log 2 r : ℕ):ℝ)+1)^4 * frequencyLoss r

theorem four_geometric (r : ℕ) [NeZero r] (s : Finset ℕ) (a : ℕ → ℂ)
    {X : ℝ} (hX : 0 < X) (hx : (r:ℝ) ≤ X^2)
    (hs : s ⊆ Icc 1 r) (ha : ∀ j ∈ s, ‖a j‖ ≤ X ∧ ‖a j‖ ≤ (r:ℝ)/j) :
    (∑ χ ∈ primitiveChars r, ‖twisted s a χ‖^4) ≤
    20*(r:ℝ)^3*X^2*dyadicLoss r := by
  let L := range (Nat.log 2 r + 1)
  let B (k : ℕ) := s.filter (fun j => Nat.log 2 j = k)
  have hm : ∀ j ∈ s, Nat.log 2 j ∈ L := fun j hj =>
    mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (mem_Icc.mp (hs hj)).2))
  have hp (k : ℕ) (hk : k ∈ L) : 2^k ≤ r :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_lt_succ (mem_range.mp hk))).trans
      (Nat.pow_log_le_self 2 (NeZero.ne r))
  have hB (k : ℕ) : B k ⊆ Ico (2^k) (2*2^k) := by
    intro j hj
    obtain ⟨hj',rfl⟩ := mem_filter.mp hj
    exact mem_Ico.mpr ⟨Nat.pow_log_le_self _ (Nat.ne_of_gt (mem_Icc.mp (hs hj')).1),
      by rw [← pow_succ']; exact Nat.lt_pow_succ_log_self (by decide) _⟩
  have he (χ : DirichletCharacter ℂ r) :
      twisted s a χ = ∑ k ∈ L, twisted (B k) a χ :=
    (sum_fiberwise_of_maps_to (g:=Nat.log 2) hm (fun j => a j * χ j)).symm
  simp_rw [he]
  have h := fourth_blocks L (primitiveChars r) (fun k χ => twisted (B k) a χ)
    (fun k hk => dyadic_fourth r (B k) a hX hx (by positivity) (hp k hk) (hB k)
      (fun j hj => ha j (mem_filter.mp hj).1))
  exact h.trans_eq (by simp only [L, card_range, Nat.cast_add, Nat.cast_one, dyadicLoss]; ring)

end SpectralChen.LargeSieve
end
end


/- CharacterConductor.lean -/
section
noncomputable section
namespace SpectralChen.LargeSieve
open DirichletCharacter
variable {r q : ℕ} [NeZero q]

omit [NeZero q] in
theorem induced_nat (ξ : DirichletCharacter ℂ r) {l : ℕ} (h : q = r*l)
    (n : ℕ) : changeLevel (show r ∣ q from ⟨l,h⟩) ξ (n : ZMod q) =
      if n.Coprime l then ξ n else 0 := by
  have hd : r ∣ q := ⟨l,h⟩
  by_cases hq : n.Coprime q
  · have hl : n.Coprime l := (Nat.coprime_mul_iff_right.mp (h ▸ hq : n.Coprime (r*l))).2
    have hu : IsUnit (n : ZMod q) := (ZMod.isUnit_iff_coprime _ _).mpr hq
    rw [ite_eq_left hl]
    have he := changeLevel_eq_cast_of_dvd ξ hd hu.unit
    rw [IsUnit.unit_spec, ZMod.cast_natCast hd] at he
    exact he
  · rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime _ _).mp hq)]
    split_ifs with hl
    · have hr : ¬n.Coprime r := fun hr =>
        hq (by rw [h]; exact Nat.coprime_mul_iff_right.mpr ⟨hr, hl⟩)
      exact (MulChar.map_nonunit ξ (mt (ZMod.isUnit_iff_coprime _ _).mp hr)).symm
    · rfl

theorem conductor_decomposition (χ : DirichletCharacter ℂ q) :
    0 < χ.conductor ∧ χ.conductor ∣ q ∧ χ.primitiveCharacter.IsPrimitive ∧
    (χ.primitiveCharacter = 1 ↔ χ = 1) ∧
    ∀ n : ℕ, χ n =
      if n.Coprime (q / χ.conductor) then χ.primitiveCharacter n else 0 := by
  refine ⟨Nat.pos_of_ne_zero χ.conductor_ne_zero, χ.conductor_dvd_level,
    χ.primitiveCharacter_isPrimitive, ?_, ?_⟩
  · rw [← changeLevel_eq_one_iff χ.conductor_dvd_level, changeLevel_primitiveCharacter]
  · intro n
    have he := induced_nat χ.primitiveCharacter (Nat.mul_div_cancel' χ.conductor_dvd_level).symm n
    rwa [changeLevel_primitiveCharacter] at he

theorem induced_conductor (ξ : DirichletCharacter ℂ r) (hξ : ξ.IsPrimitive) (h : r ∣ q) :
    (changeLevel h ξ).conductor = r := by
  rw [conductor_changeLevel]
  exact hξ

theorem conductor_sum {M : Type*} [AddCommMonoid M] (F : DirichletCharacter ℂ q → M) :
    (∑ χ, F χ) = ∑ d ∈ q.divisors.attach, ∑ ξ ∈ primitiveChars d.val,
      F (changeLevel (Nat.dvd_of_mem_divisors d.property) ξ) := by
  classical
  have hc (χ : DirichletCharacter ℂ q) : χ.conductor ∈ q.divisors :=
    Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level, NeZero.ne q⟩
  calc
    _ = ∑ χ, ∑ d ∈ q.divisors.attach,
        if d.val = χ.conductor then F χ else 0 := by
      apply Finset.sum_congr rfl
      intro χ _
      let d : {x // x ∈ q.divisors} := ⟨χ.conductor, hc χ⟩
      have he (k : {x // x ∈ q.divisors}) : k.val = χ.conductor ↔ k = d :=
        ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩
      simp [he]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d _
      have hd := Nat.dvd_of_mem_divisors d.property
      rw [← Finset.sum_filter]
      symm
      apply Finset.sum_bij (fun ξ _ => changeLevel hd ξ)
      · intro ξ hξ
        have hp : ξ.IsPrimitive := (Finset.mem_filter.mp hξ).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (induced_conductor ξ hp hd).symm⟩
      · exact fun _ _ _ _ he => changeLevel_injective hd he
      · intro χ hχ
        have he := (Finset.mem_filter.mp hχ).2
        obtain ⟨d,hd'⟩ := d
        dsimp only at he
        subst d
        exact ⟨χ.primitiveCharacter, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          χ.primitiveCharacter_isPrimitive⟩, χ.changeLevel_primitiveCharacter⟩
      · exact fun _ _ => rfl

end SpectralChen.LargeSieve
end
end


/- CharacterInterval.lean -/
section
noncomputable section
namespace SpectralChen.LargeSieve
open Real Finset
open scoped ComplexConjugate
variable {r : ℕ} [NeZero r]

theorem chord_bound {j : ℕ} (hj : j < r) :
    (4:ℝ) * (min j (r-j) : ℕ) / r ≤ ‖ZMod.stdAddChar (j : ZMod r) - 1‖ := by
  have hj' : (j:ℝ) ≤ r := by exact_mod_cast hj.le
  have hr : (0:ℝ) < r := by exact_mod_cast NeZero.pos r
  have hc := ZMod.stdAddChar_coe (N := r) (j:ℤ)
  push_cast at hc
  rw [hc, show 2 * (π:ℂ) * Complex.I * (j:ℂ) / r =
     Complex.I * ((2 * π * j / r : ℝ) : ℂ) by push_cast; ring,
     Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs]
  apply le_trans _ (le_abs_self _)
  rw [Nat.cast_min, Nat.cast_sub hj.le]
  rcases le_total (j:ℝ) (r-j) with h | h
  · rw [min_eq_left h]
    have hs := Real.le_sin_mul (x := 2 * j / r) (by positivity)
      ((div_le_one hr).mpr (by linarith))
    rw [show π / 2 * (2 * j / r) = 2 * π * j / r / 2 by ring] at hs
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 2))
    exact le_of_eq (by ring)
  · rw [min_eq_right h]
    have hs := Real.le_sin_mul (x := 2 * (r - j) / r)
      (div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hj')) hr.le)
      ((div_le_one hr).mpr (by linarith))
    rw [show π / 2 * (2 * (r - j) / r) = π - 2 * π * j / r / 2 by
      field_simp, Real.sin_pi_sub] at hs
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 2))
    exact le_of_eq (by ring)

def geometricCap (r j : ℕ) : ℝ := (r:ℝ) / (2 * (min j (r-j) : ℕ))

theorem geometric_interval {j : ℕ} (hj : j ∈ Ico 1 r) {m n : ℕ} (hmn : m ≤ n) :
    ‖additiveImage r (Ico m n) (fun _ => 1) j‖ ≤ geometricCap r j := by
  obtain ⟨hj₀,hj₁⟩ := mem_Ico.mp hj
  let z := ZMod.stdAddChar (j : ZMod r)
  have hz : ‖z‖ = 1 := by simp [z, ZMod.stdAddChar_apply]
  have hmin : 0 < min j (r-j) := by omega
  have hr : (0:ℝ) < r := by exact_mod_cast NeZero.pos r
  have hm : (0:ℝ) < (min j (r-j) : ℕ) := by exact_mod_cast hmin
  simp only [additiveImage, one_mul, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
  have hb : ‖∑ i ∈ Ico m n, z^i‖ * (4 * (min j (r-j) : ℕ) / r) ≤ 2 := by
    refine le_trans (mul_le_mul_of_nonneg_left (chord_bound hj₁) (norm_nonneg _)) ?_
    change ‖∑ i ∈ Ico m n, z^i‖ * ‖z-1‖ ≤ _
    rw [← norm_mul, geom_sum_Ico_mul _ hmn]
    refine (norm_sub_le _ _).trans ?_
    simp [norm_pow, hz]
    norm_num
  unfold geometricCap
  apply (le_div_iff₀ (by positivity)).mpr
  rw [← mul_div_assoc, div_le_iff₀ hr] at hb
  change ‖∑ i ∈ Ico m n, z^i‖ * _ ≤ _
  linarith

theorem sum_geometricCap (r : ℕ) :
    ∑ j ∈ Ico 1 r, geometricCap r j ≤ (r:ℝ) * (1 + log r) := by
  have hi : ∑ j ∈ Ico 1 r, ((r-j : ℕ):ℝ)⁻¹ = ∑ j ∈ Ico 1 r, (j:ℝ)⁻¹ := by
    apply sum_bij (fun i _ => r-i)
    · intro i h; simp only [mem_Ico] at h ⊢; omega
    · intro i h j k he; simp only [mem_Ico] at h k; omega
    · intro i h
      refine ⟨r-i, ?_, ?_⟩ <;> simp only [mem_Ico] at h ⊢ <;> omega
    · exact fun _ _ => rfl
  have hh : ∑ j ∈ Ico 1 r, (j:ℝ)⁻¹ ≤ 1 + log r := by
    have h := harmonic_le_one_add_log r
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at h
    exact le_trans (sum_le_sum_of_subset_of_nonneg Ico_subset_Icc_self
      (fun _ _ _ => by positivity)) h
  calc
    _ ≤ ∑ j ∈ Ico 1 r, (r:ℝ)/2 * ((j:ℝ)⁻¹ + ((r-j : ℕ):ℝ)⁻¹) := by
      refine sum_le_sum fun j _ => ?_
      unfold geometricCap
      rw [← div_div, div_eq_mul_inv _ ((min _ _ : ℕ) : ℝ)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rcases min_choice j (r-j) with h | h <;> rw [h]
      · exact le_add_of_nonneg_right (by positivity)
      · exact le_add_of_nonneg_left (by positivity)
    _ = (r:ℝ) * ∑ j ∈ Ico 1 r, (j:ℝ)⁻¹ := by
      rw [← mul_sum, sum_add_distrib, hi]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hh (by positivity)

theorem primitive_interval_geometric {χ : DirichletCharacter ℂ r}
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) {m n : ℕ} (hmn : m ≤ n) :
    ‖∑ i ∈ Ico m n, χ i‖ * √(r:ℝ) ≤ ∑ j ∈ Ico 1 r, geometricCap r j := by
  have hr : r ≠ 1 := fun e => hne (DirichletCharacter.level_one' χ e)
  let _ : Nontrivial (ZMod r) := ZMod.nontrivial_iff.mpr hr
  have hg : √(r:ℝ) = ‖gaussSum χ⁻¹ ZMod.stdAddChar‖ := by
    rw [← gauss_norm_sq hχ.inv, Real.sqrt_sq (norm_nonneg _)]
  have ht : (∑ i ∈ Ico m n, χ i) = twisted (Ico m n) (fun _ => 1) χ := by
    simp [twisted]
  rw [hg, ht, ← norm_mul, ← primitive_transform hχ, charCoeff]
  refine (norm_sum_le _ _).trans ?_
  apply sum_le_sum_of_injOn ZMod.val (ZMod.val_injective r).injOn
  · intro j hj
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hj
    have hu := (mem_filter.mp ha).2
    exact mem_Ico.mpr ⟨ZMod.val_pos.mpr hu.ne_zero, a.val_lt⟩
  · intro a ha
    have hu := (mem_filter.mp ha).2
    have he := geometric_interval (r := r) (j := a.val)
      (mem_Ico.mpr ⟨ZMod.val_pos.mpr hu.ne_zero, a.val_lt⟩) hmn
    rw [ZMod.natCast_zmod_val] at he
    rw [norm_mul, RCLike.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one a)).trans he
  · intro j _ _; unfold geometricCap; positivity

theorem primitive_interval {χ : DirichletCharacter ℂ r}
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (m n : ℕ) :
    ‖∑ i ∈ Ico m n, χ i‖ ≤ √(r:ℝ) * (1 + log r) := by
  have hr : (0:ℝ) < r := by exact_mod_cast NeZero.pos r
  rcases le_total m n with h | h
  · apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr hr)
    rw [mul_right_comm (√(r:ℝ)), Real.mul_self_sqrt hr.le]
    exact (primitive_interval_geometric hχ hne h).trans (sum_geometricCap r)
  · rw [Ico_eq_empty_of_le h, sum_empty, norm_zero]
    have hl : 0 ≤ log r := Real.log_nonneg (by exact_mod_cast (NeZero.one_le : 1 ≤ r))
    positivity

end SpectralChen.LargeSieve
end
end
