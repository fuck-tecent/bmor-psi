import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part001
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.NumberTheory.NumberField.House
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.MeanInequalities

-- SparseGrowth
section
namespace Seven

noncomputable section

variable {ι Γ E : Type*} [DecidableEq ι] [AddCommGroup Γ]

/-- A factor of two already forces the largest magnitude to dominate the rest. -/
theorem sparse_dominant (w : ι → ℝ) (s : Finset ι) (hne : s.Nonempty)
    (hw : ∀ i ∈ s, 0 < w i)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 2 * w i ≤ w j ∨ 2 * w j ≤ w i) :
    ∃ i ∈ s, (∑ j ∈ s.erase i, w j) < w i := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image s w hne
    refine ⟨i, hi, ?_⟩
    by_cases h : (s.erase i).Nonempty
    · have hsub := Finset.erase_subset i s
      obtain ⟨j, hj, hjlt⟩ := ih (s.erase i) (Finset.erase_ssubset hi) h
        (fun j hj => hw j (hsub hj))
        (fun j hj k hk => hsep j (hsub hj) k (hsub hk))
      have hi' := hw i hi
      have hj' := hmax j (hsub hj)
      have hji := hsep j (hsub hj) i hi (Finset.mem_erase.mp hj).1
      rw [← Finset.add_sum_erase (s.erase i) w hj]
      rcases hji with hji | hji <;> linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty]
      exact hw i hi

variable [NormedAddCommGroup E]

theorem sparse_signed_norm_ne (w : ι → E) (t : Finset ι) (hne : t.Nonempty)
    (hw : ∀ i ∈ t, 0 < ‖w i‖)
    (hsep : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → 2 * ‖w i‖ ≤ ‖w j‖ ∨ 2 * ‖w j‖ ≤ ‖w i‖)
    (p : Finset ι) (hp : p ⊆ t) :
    (∑ i ∈ p, w i) ≠ ∑ i ∈ t \ p, w i := by
  intro he
  let v := fun i => if i ∈ p then w i else -w i
  have hv (i : ι) : ‖v i‖ = ‖w i‖ := by
    unfold v
    split <;> simp
  have hn : (∑ i ∈ t \ p, v i) = -∑ i ∈ t \ p, w i := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i hi => ite_eq_right (Finset.mem_sdiff.mp hi).2
  have ha : (∑ i ∈ p, v i) = ∑ i ∈ p, w i :=
    Finset.sum_congr rfl fun i hi => ite_eq_left hi
  have hzero : ∑ i ∈ t, v i = 0 := by
    rw [← Finset.sum_sdiff hp, hn, ha, he, neg_add_cancel]
  obtain ⟨i, hi, hi'⟩ := sparse_dominant (fun j => ‖w j‖) t hne hw hsep
  rw [← Finset.add_sum_erase t v hi, add_eq_zero_iff_eq_neg] at hzero
  have hnorm := norm_sum_le (t.erase i) v
  simp_rw [hv] at hnorm
  have hi'' : ‖w i‖ = ‖∑ j ∈ t.erase i, v j‖ := by rw [← hv i, hzero, norm_neg]
  exact hi'.not_ge (hi''.trans_le hnorm)

/-- Only the implication from a finite relation to a lifted one is needed. -/
theorem sparse_free_of_norm_growth (s : Finset ι) (x : ι → Γ) (w : ι → E)
    (hw : ∀ i ∈ s, 0 < ‖w i‖)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 2 * ‖w i‖ ≤ ‖w j‖ ∨ 2 * ‖w j‖ ≤ ‖w i‖)
    (hinj : ∀ p ⊆ s, ∀ n ⊆ s, (∑ i ∈ p, x i) = ∑ i ∈ n, x i →
      (∑ i ∈ p, w i) = ∑ i ∈ n, w i) : sparseFree s x := by
  intro t ht hne p hp he
  refine sparse_signed_norm_ne w t hne (fun i hi => hw i (ht hi))
    (fun i hi j hj => hsep i (ht hi) j (ht hj)) p hp ?_
  exact hinj p (Finset.Subset.trans hp ht) (t \ p)
    (Finset.Subset.trans Finset.sdiff_subset ht) he

theorem sparse_free_of_growth (s : Finset ι) (x : ι → Γ) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 < |w i|)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 2 * |w i| ≤ |w j| ∨ 2 * |w j| ≤ |w i|)
    (hinj : ∀ p ⊆ s, ∀ n ⊆ s, (∑ i ∈ p, x i) = ∑ i ∈ n, x i →
      (∑ i ∈ p, w i) = ∑ i ∈ n, w i) : sparseFree s x :=
  sparse_free_of_norm_growth s x w (by simpa only [Real.norm_eq_abs] using hw)
    (by simpa only [Real.norm_eq_abs] using hsep) hinj

end

end Seven
end

-- UnitLayers
section
namespace Seven
noncomputable section
open scoped BigOperators

variable {ι : Type*} [DecidableEq ι]

def stripBin (s : Finset ι) (y : ι → ℝ) (b : ℤ) :=
  s.filter fun i => ⌊y i⌋ = b

private lemma floor_separated {x y : ℝ} (h : ⌊x⌋ + 2 ≤ ⌊y⌋) :
    2 * Real.exp x ≤ Real.exp y := by
  have h' : (⌊x⌋ : ℝ) + 2 ≤ ⌊y⌋ := by exact_mod_cast h
  have hx : x + 1 ≤ y := by linarith [Int.lt_floor_add_one x, Int.floor_le y]
  have he : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  calc
    _ ≤ Real.exp 1 * Real.exp x := mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
    _ ≤ Real.exp y := by rw [← Real.exp_add, add_comm]; exact Real.exp_le_exp.mpr hx

/-- Each occupied bin is numbered independently. Equal colors in different
bins of the same parity force a factor of two in the exponential weights. -/
theorem strip_bin_coloring (s : Finset ι) (y : ι → ℝ) {M : ℕ} (hM : 0 < M)
    (hbin : ∀ b, (stripBin s y b).card ≤ M) :
    ∃ c : ι → Fin 2 × Fin M, ∀ i ∈ s, ∀ j ∈ s, c i = c j → i ≠ j →
      2 * Real.exp (y i) ≤ Real.exp (y j) ∨ 2 * Real.exp (y j) ≤ Real.exp (y i) := by
  have he (b : ℤ) : Nonempty (stripBin s y b ↪ Fin M) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hbin b)
  let e (b : ℤ) := Classical.choice (he b)
  let slot (b : ℤ) (i : ι) :=
    if h : i ∈ stripBin s y b then e b ⟨i,h⟩ else (⟨0,hM⟩ : Fin M)
  let parity (b : ℤ) : Fin 2 := ⟨(b % 2).toNat, by omega⟩
  let c := fun i => (parity ⌊y i⌋, slot ⌊y i⌋ i)
  refine ⟨c, ?_⟩
  intro i hi j hj hc hij
  obtain ⟨hp, hn⟩ := Prod.mk.inj hc
  have hp' : (⌊y i⌋ % 2).toNat = (⌊y j⌋ % 2).toNat := congrArg Fin.val hp
  have hb : ⌊y i⌋ ≠ ⌊y j⌋ := by
    intro heq
    have hi' : i ∈ stripBin s y ⌊y j⌋ := Finset.mem_filter.mpr ⟨hi,heq⟩
    have hj' : j ∈ stripBin s y ⌊y j⌋ := Finset.mem_filter.mpr ⟨hj,rfl⟩
    change slot ⌊y i⌋ i = slot ⌊y j⌋ j at hn
    rw [heq] at hn
    simp only [slot, dite_eq_left hi', dite_eq_left hj'] at hn
    exact hij (congrArg Subtype.val ((e _).injective hn))
  rcases (show ⌊y i⌋ + 2 ≤ ⌊y j⌋ ∨ ⌊y j⌋ + 2 ≤ ⌊y i⌋ by omega) with h | h
  · exact Or.inl (floor_separated h)
  · exact Or.inr (floor_separated h)

omit [DecidableEq ι] in
lemma strip_bin_mem {s : Finset ι} {y : ι → ℝ} {b : ℤ} {i : ι}
    (hi : i ∈ stripBin s y b) : y i ∈ Set.Icc (b : ℝ) (b + 1) := by
  rw [← (Finset.mem_filter.mp hi).2]
  exact ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩

/-- Upper bound for the second-coordinate bins of a first-coordinate layer. -/
lemma unit_layer_bins {r : ℚ}
    (hr : |logBeta / logAlpha - (r : ℝ)| < 1 / (r.den : ℝ)^2)
    {m : ℕ} (hm : 0 < m) (s : Finset (ℤ × ℤ)) {a G : ℝ} (hG : 1 ≤ G)
    (h₁ : ∀ u ∈ s, uLog₁ m u ∈ Set.Icc a (a + G)) (b : ℤ) :
    ((stripBin s (uLog₂ m) b).card : ℝ) ≤ unitStripBound m r.den 1 G := by
  exact unitStrip_count₂ (a := a) (b := b) hr hm _ zero_le_one hG
    (fun u hu => h₁ u (Finset.mem_filter.mp hu).1) (fun _ hu => strip_bin_mem hu)

lemma unit_layer_bins_turn {r : ℚ}
    (hr : |logBeta / logAlpha - (r : ℝ)| < 1 / (r.den : ℝ)^2)
    {m : ℕ} (hm : 0 < m) (s : Finset (ℤ × ℤ)) {a G : ℝ} (hG : 1 ≤ G)
    (h₂ : ∀ u ∈ s, uLog₂ m u ∈ Set.Icc a (a + G)) (b : ℤ) :
    ((stripBin s (uLog₁ m) b).card : ℝ) ≤ unitStripBound m r.den 1 G := by
  exact unitStrip_count₁ (a := b) (b := a) hr hm _ zero_le_one hG
    (fun _ hu => strip_bin_mem hu) (fun u hu => h₂ u (Finset.mem_filter.mp hu).1)

lemma unit_layer_linear {m q : ℕ} (hm : 0 < m) (hq : 0 < q) {G : ℝ} (hG : 1 ≤ G) :
    unitStripBound m q 1 G ≤ 2 * unitStripC * (1 + q) * G := by
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hq' : 1 ≤ (q : ℝ) := by exact_mod_cast hq
  have hmq := one_le_mul_of_one_le_of_one_le hm' hq'
  have h₁ := div_le_self (Nat.cast_nonneg (α := ℝ) q) hm'
  have h₂ := div_le_self (zero_le_one.trans hG) hmq
  have hc := unitStripC_pos
  unfold unitStripBound
  rw [mul_one]
  calc
    _ ≤ unitStripC * (1 + q) * (2 * G) := mul_le_mul
      (mul_le_mul_of_nonneg_left (by linarith) hc.le) (by linarith) (by positivity) (by positivity)
    _ = _ := by ring

theorem unitScale_embedded₁ (m : ℕ) (i : ℤ × ℤ) :
    embedO (unitScale m i : O) = (↑(Real.exp (uLog₁ m i)) : ℂ) := by
  rw [uLog₁, unitScale, ← zpow_natCast, unitPair_zpow, unitPair_log₁, unitPair_embedded]

theorem unitScale_embedded₂ (m : ℕ) (i : ℤ × ℤ) :
    (embedO.comp periodRotate) (unitScale m i : O) = (↑(Real.exp (uLog₂ m i)) : ℂ) := by
  rw [uLog₂, unitScale, ← zpow_natCast, unitPair_zpow, unitPair_log₂, unitPair_embedded₂]

theorem unitScale_embedded₃ (m : ℕ) (i : ℤ × ℤ) :
    ((embedO.comp periodRotate).comp periodRotate) (unitScale m i : O) =
      (↑(Real.exp (uLog₃ m i)) : ℂ) := by
  rw [uLog₃, unitScale, ← zpow_natCast, unitPair_zpow, unitPair_log₃, unitPair_embedded₃]

private def layerApprox := Classical.choose (large_den logRatio_irrational 0)

private lemma layerApprox_good :
    |logBeta / logAlpha - (layerApprox : ℝ)| < 1 / (layerApprox.den : ℝ)^2 :=
  (Classical.choose_spec (large_den logRatio_irrational 0)).2

def unitLayerC := 2 * (2 * unitStripC * (1 + layerApprox.den) + 1)

lemma unitLayerC_pos : 0 < unitLayerC := by
  have hc := unitStripC_pos
  unfold unitLayerC
  positivity

lemma unitLayerC_bound {m : ℕ} (hm : 0 < m) {G : ℝ} (hG : 1 ≤ G) :
    2 * (unitStripBound m layerApprox.den 1 G + 1) ≤ unitLayerC * G := by
  unfold unitLayerC
  linarith only [unit_layer_linear hm layerApprox.pos hG, hG]

section Moments
variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]

/-- Arbitrary frequencies are allowed if equal sums on the layer also
give equal real sums at the place used to split it. -/
theorem strip_layer_moment (s : Finset ι) (y : ι → ℝ) {B J : ℝ}
    (hbin : ∀ b, ((stripBin s y b).card : ℝ) ≤ B) (hJ : 2 * (B + 1) ≤ J)
    (x : ι → Γ)
    (hinj : ∀ p ⊆ s, ∀ n ⊆ s, (∑ i ∈ p, x i) = ∑ i ∈ n, x i →
      (∑ i ∈ p, Real.exp (y i)) = ∑ i ∈ n, Real.exp (y i))
    (a : ι → ℂ) {A : ℝ} (ha : ∀ i ∈ s, ‖a i‖ ≤ A) (k : ℕ) :
    (𝔼 χ : AddChar Γ ℂ, sparseRe s x a χ ^ (2 * k)) ≤
      (48 * (k : ℝ) * (J * ((s.card : ℝ) * A ^ 2))) ^ k := by
  have hB : 0 ≤ B := (Nat.cast_nonneg _).trans (hbin 0)
  let M := ⌊B⌋₊ + 1
  have hp : 0 < M := Nat.succ_pos _
  have hsize : (Fintype.card (Fin 2 × Fin M) : ℝ) ≤ J := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    unfold M
    push_cast
    linarith only [Nat.floor_le hB, hJ]
  have hM (b : ℤ) : (stripBin s y b).card ≤ M :=
    (Nat.le_floor (hbin b)).trans (Nat.le_succ _)
  obtain ⟨c, hc⟩ := strip_bin_coloring s y hp hM
  have hf (j : Fin 2 × Fin M) : sparseFree (s.filter (fun i => c i = j)) x := by
    apply sparse_free_of_growth _ _ (fun i => Real.exp (y i))
    · intro i _
      exact abs_pos.mpr (Real.exp_pos _).ne'
    · intro i hi t ht hit
      obtain ⟨hi', hci⟩ := Finset.mem_filter.mp hi
      obtain ⟨ht', hct⟩ := Finset.mem_filter.mp ht
      simpa only [abs_of_pos (Real.exp_pos _)] using hc i hi' t ht' (hci.trans hct.symm) hit
    · exact fun p hp' n hn => hinj p (hp'.trans (Finset.filter_subset _ _))
        n (hn.trans (Finset.filter_subset _ _))
  let : Nonempty (Fin M) := ⟨⟨0, hp⟩⟩
  exact (sparse_layer_moment s x a c hf ha k).trans
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hsize (by positivity)) (by positivity)) k)

theorem unit_layer_moment {m : ℕ} (hm : 0 < m) (s : Finset (ℤ × ℤ))
    {b G : ℝ} (hG : 1 ≤ G)
    (h₁ : ∀ u ∈ s, uLog₁ m u ∈ Set.Icc b (b + G))
    (x : ℤ × ℤ → Γ)
    (hinj : ∀ p ⊆ s, ∀ n ⊆ s, (∑ i ∈ p, x i) = ∑ i ∈ n, x i →
      (∑ i ∈ p, Real.exp (uLog₂ m i)) = ∑ i ∈ n, Real.exp (uLog₂ m i))
    (a : ℤ × ℤ → ℂ) {A : ℝ} (ha : ∀ i ∈ s, ‖a i‖ ≤ A) (k : ℕ) :
    (𝔼 χ : AddChar Γ ℂ, sparseRe s x a χ ^ (2 * k)) ≤
      (48 * (k : ℝ) * (unitLayerC * G * ((s.card : ℝ) * A ^ 2))) ^ k :=
  strip_layer_moment s (uLog₂ m) (unit_layer_bins layerApprox_good hm s hG h₁)
    (unitLayerC_bound hm hG) x hinj a ha k

theorem unit_layer_moment_turn {m : ℕ} (hm : 0 < m) (s : Finset (ℤ × ℤ))
    {b G : ℝ} (hG : 1 ≤ G)
    (h₂ : ∀ u ∈ s, uLog₂ m u ∈ Set.Icc b (b + G))
    (x : ℤ × ℤ → Γ)
    (hinj : ∀ p ⊆ s, ∀ n ⊆ s, (∑ i ∈ p, x i) = ∑ i ∈ n, x i →
      (∑ i ∈ p, Real.exp (uLog₁ m i)) = ∑ i ∈ n, Real.exp (uLog₁ m i))
    (a : ℤ × ℤ → ℂ) {A : ℝ} (ha : ∀ i ∈ s, ‖a i‖ ≤ A) (k : ℕ) :
    (𝔼 χ : AddChar Γ ℂ, sparseRe s x a χ ^ (2 * k)) ≤
      (48 * (k : ℝ) * (unitLayerC * G * ((s.card : ℝ) * A ^ 2))) ^ k :=
  strip_layer_moment s (uLog₁ m) (unit_layer_bins_turn layerApprox_good hm s hG h₂)
    (unitLayerC_bound hm hG) x hinj a ha k

end Moments

end
end Seven
end

-- UnitRatio
section
open scoped BigOperators ComplexConjugate

namespace Seven

noncomputable section

/-- Differences of subset sums in a physical frequency window. -/
def sparseDifferences {ι R : Type*} [AddCommGroup R] (s : Finset ι)
    (x : ι → R) : Set R :=
  {y | ∃ p ⊆ s, ∃ n ⊆ s, y = (∑ i ∈ p, x i) - ∑ i ∈ n, x i}

theorem sparse_differences_finite {ι R : Type*} [AddCommGroup R]
    (s : Finset ι) (x : ι → R) : (sparseDifferences s x).Finite := by
  let f (t : Finset ι × Finset ι) := (∑ i ∈ t.1, x i) - ∑ i ∈ t.2, x i
  refine (((s.powerset ×ˢ s.powerset).finite_toSet).image f).subset ?_
  rintro y ⟨p, hp, n, hn, rfl⟩
  exact ⟨(p, n), Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr hp,
    Finset.mem_powerset.mpr hn⟩, rfl⟩

theorem sparse_subset_sum_mem {ι R : Type*} [AddCommGroup R]
    (s : Finset ι) (x : ι → R) (p : Finset ι) (hp : p ⊆ s) :
    (∑ i ∈ p, x i) ∈ sparseDifferences s x :=
  ⟨p, hp, ∅, Finset.empty_subset _, by rw [Finset.sum_empty, sub_zero]⟩

def unitFrequency (m : ℕ) (z : O) (i : ℤ × ℤ) : O := z * (unitScale m i : O)

/-- For a fixed nonzero exponent displacement the unit ratio is constant. -/
def unitRatioStarts (s : Finset (ℤ × ℤ)) (h : ℤ × ℤ) :=
  s.filter fun i => i + h ∈ s

theorem unit_ratio_frequency (m : ℕ) (z : O) (h i : ℤ × ℤ) :
    unitFrequency m z (i + h) - unitFrequency m z i =
      unitFrequency m (z * ((unitScale m h : O) - 1)) i := by
  rw [unitFrequency, unitFrequency, unitFrequency, unitScale_mul, Units.val_mul]
  ring

theorem unit_ratio_nonzero {m : ℕ} (hm : 0 < m) {z : O} (hz : z ≠ 0)
    {h : ℤ × ℤ} (hh : h ≠ 0) : z * ((unitScale m h : O) - 1) ≠ 0 := by
  refine mul_ne_zero hz (sub_ne_zero.mpr fun he => hh ?_)
  apply unitScale_injective hm
  rw [unitScale_zero]
  exact Units.ext he

theorem unit_ratio_subset_mem (m : ℕ) (z : O) (s : Finset (ℤ × ℤ)) (h : ℤ × ℤ)
    (p : Finset (ℤ × ℤ)) (hp : p ⊆ unitRatioStarts s h) :
    (∑ i ∈ p, unitFrequency m (z * ((unitScale m h : O) - 1)) i) ∈
        sparseDifferences s (unitFrequency m z) := by
  refine ⟨p.image (fun i => i + h), ?_, p, ?_, ?_⟩
  · intro v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    exact (Finset.mem_filter.mp (hp hi)).2
  · exact fun i hi => (Finset.mem_filter.mp (hp hi)).1
  · rw [Finset.sum_image (fun _ _ _ _ he => add_right_cancel he),
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => (unit_ratio_frequency m z h i).symm

variable {Γ : Type*} [AddCommGroup Γ]

theorem unit_frequency_subset_lift (q : O →+ Γ) (m : ℕ) {z : O} (hz : z ≠ 0)
    (W : Set O) (hq : Set.InjOn q W) (s : Finset (ℤ × ℤ))
    (hW : ∀ p ⊆ s, (∑ i ∈ p, unitFrequency m z i) ∈ W)
    (p : Finset (ℤ × ℤ)) (hp : p ⊆ s) (n : Finset (ℤ × ℤ)) (hn : n ⊆ s)
    (he : (∑ i ∈ p, q (unitFrequency m z i)) = ∑ i ∈ n, q (unitFrequency m z i)) :
    (∑ i ∈ p, (unitScale m i : O)) = ∑ i ∈ n, (unitScale m i : O) := by
  rw [← map_sum, ← map_sum] at he
  have h := hq (hW p hp) (hW n hn) he
  unfold unitFrequency at h
  rw [← Finset.mul_sum, ← Finset.mul_sum] at h
  exact mul_left_cancel₀ hz h

def unitAmplitude (q : O →+ Γ) (m : ℕ) (z : O) (a : ℤ × ℤ → ℂ)
    (χ : AddChar Γ ℂ) (i : ℤ × ℤ) : ℂ :=
  a i * χ (q (unitFrequency m z i))

def unitRatioSum (q : O →+ Γ) (m : ℕ) (z : O) (a : ℤ × ℤ → ℂ)
    (s : Finset (ℤ × ℤ)) (h : ℤ × ℤ) (χ : AddChar Γ ℂ) : ℝ :=
  ∑ i ∈ unitRatioStarts s h,
    (unitAmplitude q m z a χ (i + h) * conj (unitAmplitude q m z a χ i)).re

theorem unit_ratio_sum_as_sparse [Fintype Γ] (q : O →+ Γ) (m : ℕ) (z : O)
    (a : ℤ × ℤ → ℂ) (s : Finset (ℤ × ℤ)) (h : ℤ × ℤ) (χ : AddChar Γ ℂ) :
    unitRatioSum q m z a s h χ =
      sparseRe (unitRatioStarts s h)
        (fun i => q (unitFrequency m (z * ((unitScale m h : O) - 1)) i))
        (fun i => a (i + h) * conj (a i)) χ := by
  unfold unitRatioSum sparseRe
  refine Finset.sum_congr rfl fun i _ => ?_
  apply congrArg Complex.re
  unfold unitAmplitude
  dsimp only
  rw [← unit_ratio_frequency, map_sub, AddChar.map_sub_eq_div, div_eq_mul_inv,
    AddChar.inv_apply_eq_conj, map_mul]
  ac_rfl

theorem unit_ratio_sum_pairs (q : O →+ Γ) (m : ℕ) (z : O) (a : ℤ × ℤ → ℂ)
    (s : Finset (ℤ × ℤ)) (h : ℤ × ℤ) (χ : AddChar Γ ℂ) :
    unitRatioSum q m z a s h χ =
      ∑ p ∈ (s ×ˢ s).filter (fun p => p.1 - p.2 = h),
        (unitAmplitude q m z a χ p.1 * conj (unitAmplitude q m z a χ p.2)).re := by
  refine Finset.sum_bij (fun i _ => (i + h, i)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    obtain ⟨hi, hih⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hih, hi⟩, add_sub_cancel_left i h⟩
  · intro i _ j _ he
    exact congrArg Prod.snd he
  · rintro ⟨i, j⟩ hij
    obtain ⟨hmem, he⟩ := Finset.mem_filter.mp hij
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp hmem
    change i - j = h at he
    have hsum : j + h = i := by rw [← he, add_sub_cancel]
    exact ⟨j, Finset.mem_filter.mpr ⟨hj, by rw [hsum]; exact hi⟩, Prod.ext hsum rfl⟩

end

end Seven
end

-- UnitOrthogonality
section
open scoped BigOperators ComplexConjugate
namespace Seven
noncomputable section

variable {ι Γ : Type*} [AddCommGroup Γ]

/-- Preserving the projection of repeated sums up to a prescribed order. -/
def shortPreserves (S : Finset ι) (x : ι → Γ) (y : ι → ℝ) (D : ℕ) : Prop :=
  ∀ p n : Multiset ι, (∀ i ∈ p, i ∈ S) → (∀ i ∈ n, i ∈ S) →
    p.card ≤ D → n.card ≤ D →
    (p.map x).sum = (n.map x).sum → (p.map y).sum = (n.map y).sum

/-- The physical frequencies at which injectivity of the chosen quotient is used. -/
def shortWindow (S : Finset ι) (x : ι → Γ) (D : ℕ) : Set Γ :=
  {g | ∃ p : Multiset ι, (∀ i ∈ p, i ∈ S) ∧ p.card ≤ D ∧ (p.map x).sum = g}

lemma shortWindow_finite (S : Finset ι) (x : ι → Γ) (D : ℕ) :
    (shortWindow S x D).Finite := by
  induction D with
  | zero =>
    refine (Set.finite_singleton (0 : Γ)).subset ?_
    rintro g ⟨p, -, hp, rfl⟩
    rw [Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hp)]
    simp
  | succ D ih =>
    refine ((S.finite_toSet.prod ih).image (fun p => x p.1 + p.2) |>.insert 0).subset ?_
    rintro g ⟨p, hs, hp, rfl⟩
    induction p using Multiset.induction_on with
    | empty => simp
    | @cons i p _ =>
      refine Set.mem_insert_of_mem _ ⟨(i,(p.map x).sum), ⟨hs i (by simp), ?_⟩, ?_⟩
      · refine ⟨p, fun j hj => hs j (Multiset.mem_cons_of_mem hj), ?_, rfl⟩
        rw [Multiset.card_cons] at hp
        omega
      · simp

private lemma real_sum_bound (t : Finset ι) (y : ι → ℝ) {U : ℝ}
    (hy : ∀ i ∈ t, 0 ≤ y i ∧ y i ≤ U)
    (p : Multiset ι) (hp : ∀ i ∈ p, i ∈ t) :
    0 ≤ (p.map y).sum ∧ (p.map y).sum ≤ p.card * U := by
  constructor
  · apply Multiset.sum_nonneg
    intro z hz
    obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hz
    exact (hy i (hp i hi)).1
  · have ht := Multiset.sum_le_card_nsmul (p.map y) U (by
      intro z hz
      obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hz
      exact (hy i (hp i hi)).2)
    rwa [Multiset.card_map, nsmul_eq_mul] at ht

theorem lowFree_of_projection {S t : Finset ι} {x : ι → Γ} {y : ι → ℝ} {D d : ℕ}
    (hpres : shortPreserves S x y D) (ht : t ⊆ S)
    {U : ℝ} (hU : 0 ≤ U) (hy : ∀ i ∈ t, 0 ≤ y i ∧ y i ≤ U)
    (a b : Multiset ι) (ha : ∀ i ∈ a, i ∈ S) (hb : ∀ i ∈ b, i ∈ S)
    (had : a.card + d ≤ D) (hbd : b.card + d ≤ D)
    (hbig : d * U < |(a.map y).sum - (b.map y).sum|) :
    lowFree t x d ((a.map x).sum - (b.map x).sum) := by
  intro p n hp hn hd he
  have hf : ((a + p).map x).sum = ((b + n).map x).sum := by
    rw [Multiset.map_add, Multiset.map_add, Multiset.sum_add, Multiset.sum_add]
    rw [sub_add_eq_add_sub, sub_eq_iff_eq_add] at he
    exact he.trans (add_comm _ _)
  have hlow := hpres (a + p) (b + n)
    (fun i hi => (Multiset.mem_add.mp hi).elim (ha _) (fun h => ht (hp i h)))
    (fun i hi => (Multiset.mem_add.mp hi).elim (hb _) (fun h => ht (hn i h)))
    (by rw [Multiset.card_add]; omega) (by rw [Multiset.card_add]; omega) hf
  rw [Multiset.map_add, Multiset.map_add, Multiset.sum_add, Multiset.sum_add] at hlow
  obtain ⟨hp₁,hp₂⟩ := real_sum_bound t y hy p hp
  obtain ⟨hn₁,hn₂⟩ := real_sum_bound t y hy n hn
  have hpd : (p.card : ℝ) ≤ d := by exact_mod_cast (show p.card ≤ d by omega)
  have hnd : (n.card : ℝ) ≤ d := by exact_mod_cast (show n.card ≤ d by omega)
  apply hbig.not_ge
  exact abs_le.mpr ⟨by linarith [mul_le_mul_of_nonneg_right hpd hU],
    by linarith [mul_le_mul_of_nonneg_right hnd hU]⟩

private lemma map_unit_frequency (m : ℕ) (z : O) (p : Multiset (ℤ × ℤ)) :
    embedO (p.map (unitFrequency m z)).sum = embedO z *
      (↑(p.map (fun i => Real.exp (uLog₁ m i))).sum : ℂ) := by
  induction p using Multiset.induction_on with
  | empty => simp
  | @cons i p ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, map_add, ih, unitFrequency, map_mul,
      unitScale_embedded₁, Multiset.map_cons, Multiset.sum_cons, Complex.ofReal_add, mul_add]

theorem unit_preserves (q : O →+ Γ) (m : ℕ) {z : O} (hz : z ≠ 0)
    (S : Finset (ℤ × ℤ)) (D : ℕ) (hq : Set.InjOn q (shortWindow S (unitFrequency m z) D)) :
    shortPreserves S (fun i => q (unitFrequency m z i)) (fun i => Real.exp (uLog₁ m i)) D := by
  intro p n hp hn hpd hnd he
  have heq : q (p.map (unitFrequency m z)).sum = q (n.map (unitFrequency m z)).sum := by
    rw [map_multiset_sum, map_multiset_sum, Multiset.map_map, Multiset.map_map]
    exact he
  have h := congrArg embedO (hq ⟨p,hp,hpd,rfl⟩ ⟨n,hn,hnd,rfl⟩ heq)
  rw [map_unit_frequency, map_unit_frequency] at h
  have hz' : embedO z ≠ 0 := fun h₀ => hz (embedO_injective (h₀.trans (map_zero _).symm))
  exact Complex.ofReal_injective (mul_left_cancel₀ hz' h)

private lemma exp_leave {a b c w : ℝ} (hb : c ≤ b) (hw : 0 ≤ w)
    (hab : w < a - b) : w * Real.exp c ≤ Real.exp a - Real.exp b := by
  have he : (a - b + 1) * Real.exp b ≤ Real.exp a := by
    apply (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (Real.exp_pos b).le).trans
    rw [← Real.exp_add, sub_add_cancel]
  have h : w * Real.exp c ≤ (a - b) * Real.exp b :=
    mul_le_mul hab.le (Real.exp_le_exp.mpr hb) (Real.exp_pos _).le (hw.trans hab.le)
  linarith

private lemma exp_separated {a b c w : ℝ} (ha : c ≤ a) (hb : c ≤ b)
    (hw : 0 ≤ w) (hab : w < |a - b|) : w * Real.exp c ≤ |Real.exp a - Real.exp b| := by
  rcases lt_abs.mp hab with h | h
  · exact (exp_leave hb hw h).trans (le_abs_self _)
  · rw [abs_sub_comm]
    exact (exp_leave ha hw (by linarith)).trans (le_abs_self _)

theorem unit_layer_away {S s t : Finset (ℤ × ℤ)} {m D : ℕ} {x : ℤ × ℤ → Γ}
    (hpres : shortPreserves S x (fun i => Real.exp (uLog₁ m i)) (D + 2))
    (hs : s ⊆ S) (ht : t ⊆ S) {b G w : ℝ}
    (hh : ∀ i ∈ s, b ≤ uLog₁ m i) (hl : ∀ i ∈ t, uLog₁ m i ≤ b - G)
    (hw : w ≤ 1) (hgap : (D : ℝ) * Real.exp (-G) < w) :
    (∀ i ∈ s, lowFree t x D (x i)) ∧
    (∀ i ∈ s, ∀ j ∈ s, lowFree t x D (x i + x j)) ∧
    (∀ i ∈ s, ∀ j ∈ s, (i,j) ∉ unitNearPairs m s w → lowFree t x D (x i - x j)) := by
  have hw₀ : 0 ≤ w := le_trans (by positivity) hgap.le
  have hx (i) (hi : i ∈ t) :
      0 ≤ Real.exp (uLog₁ m i) ∧ Real.exp (uLog₁ m i) ≤ Real.exp (b - G) :=
    ⟨(Real.exp_pos _).le, Real.exp_le_exp.mpr (hl _ hi)⟩
  have h0 : (D : ℝ) * Real.exp (b - G) < w * Real.exp b := by
    rw [sub_eq_neg_add, Real.exp_add, ← mul_assoc]
    exact mul_lt_mul_of_pos_right hgap (Real.exp_pos b)
  have hb (i) (hi : i ∈ s) : (D : ℝ) * Real.exp (b - G) < Real.exp (uLog₁ m i) :=
    h0.trans_le ((mul_le_of_le_one_left (Real.exp_pos b).le hw).trans
      (Real.exp_le_exp.mpr (hh i hi)))
  have hu : 0 ≤ Real.exp (b - G) := (Real.exp_pos _).le
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    have hi' : ∀ j ∈ ({i} : Multiset (ℤ × ℤ)), j ∈ S := by simpa using hs hi
    simpa only [Multiset.map_singleton, Multiset.sum_singleton, Multiset.map_zero,
      Multiset.sum_zero, sub_zero] using
      lowFree_of_projection (d := D) hpres ht hu hx {i} 0 hi' (by simp)
        (by simp; omega) (by simp) (by simpa [abs_of_pos (Real.exp_pos _)] using hb i hi)
  · intro i hi j hj
    have hi' : ∀ l ∈ (i ::ₘ {j} : Multiset (ℤ × ℤ)), l ∈ S := by
      simp [hs hi, hs hj]
    have hbig : (D : ℝ) * Real.exp (b - G) <
        |Real.exp (uLog₁ m i) + Real.exp (uLog₁ m j)| :=
      ((hb i hi).trans (lt_add_of_pos_right _ (Real.exp_pos _))).trans_le (le_abs_self _)
    simpa only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_singleton,
      Multiset.sum_singleton, Multiset.map_zero, Multiset.sum_zero, sub_zero] using
      lowFree_of_projection (d := D) hpres ht hu hx (i ::ₘ {j}) 0 hi' (by simp)
        (by simp; omega) (by simp) (by simpa using hbig)
  · intro i hi j hj hne
    have hdist : w < |uLog₁ m i - uLog₁ m j| := lt_of_not_ge fun h =>
      hne (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi,hj⟩, h⟩)
    have hbig := h0.trans_le (exp_separated (hh i hi) (hh j hj) hw₀ hdist)
    simpa only [Multiset.map_singleton, Multiset.sum_singleton] using
      lowFree_of_projection (d := D) hpres ht hu hx {i} {j}
        (by simpa using hs hi) (by simpa using hs hj)
        (by simp; omega) (by simp; omega) (by simpa using hbig)

theorem unit_layer_mixed [Fintype Γ] {S s t : Finset (ℤ × ℤ)} {m k : ℕ}
    {x : ℤ × ℤ → Γ}
    (hpres : shortPreserves S x (fun i => Real.exp (uLog₁ m i)) (2 * k + 2))
    (hs : s ⊆ S) (ht : t ⊆ S) {b G w : ℝ}
    (hh : ∀ i ∈ s, b ≤ uLog₁ m i) (hl : ∀ i ∈ t, uLog₁ m i ≤ b - G)
    (hw : w ≤ 1) (hgap : (2 * k : ℝ) * Real.exp (-G) < w)
    (a c : ℤ × ℤ → ℂ) :
    (𝔼 χ : AddChar Γ ℂ, sparseRe s x a χ * sparseRe t x c χ ^ (2 * k - 1)) = 0 ∧
    (𝔼 χ : AddChar Γ ℂ, sparseRe s x a χ ^ 2 * sparseRe t x c χ ^ (2 * k - 2)) =
      1 / 2 * ∑ p ∈ unitNearPairs m s w, 𝔼 χ : AddChar Γ ℂ,
        ((a p.1 * χ (x p.1)) * conj (a p.2 * χ (x p.2))).re *
          sparseRe t x c χ ^ (2 * k - 2) := by
  obtain ⟨h₁,h₂,h₃⟩ := unit_layer_away hpres hs ht hh hl hw (by simpa using hgap)
  refine ⟨sparse_linear_vanish s t x a c _ (fun i hi => (h₁ _ hi).mono (Nat.sub_le _ _)),
    sparse_quadratic_reduce s t x a c _ _ (Finset.filter_subset _ _) ?_ ?_⟩
  · exact fun i hi j hj => (h₂ _ hi _ hj).mono (Nat.sub_le _ _)
  · exact fun i hi j hj h => (h₃ _ hi _ hj h).mono (Nat.sub_le _ _)

end
end Seven
end

-- ShortGrid
section
namespace Seven
noncomputable section

def principalGrid (n : ℕ) : Ideal O := Ideal.span {(n : O)}

def gridMap (n : ℕ) : O →+ (O ⧸ principalGrid n) :=
  (Ideal.Quotient.mk (principalGrid n)).toAddMonoidHom

theorem principal_grid_norm (n : ℕ) : (principalGrid n).absNorm = n ^ 6 := by
  let : IsCyclotomicExtension {7} ℚ K := CyclotomicField.isCyclotomicExtension 7 ℚ
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hf : Module.finrank ℚ K = 6 := by rw [IsCyclotomicExtension.Rat.finrank 7 K]; decide
  rw [principalGrid, Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank, hf]

/-- The next compatible side length has additive error at most the given norm. -/
theorem principal_grid_choose (J : Ideal O) (hJ : 0 < J.absNorm) {t : ℝ} (ht : 0 ≤ t) :
    ∃ n : ℕ, t < n ∧ (n : ℝ) ≤ t + J.absNorm ∧ principalGrid n ≤ J ∧
      Finite (O ⧸ principalGrid n) := by
  let b := ⌊t⌋₊
  let n := J.absNorm * (b / J.absNorm + 1)
  have hn : b < n ∧ n ≤ b + J.absNorm := by
    dsimp only [n]
    rw [Nat.mul_add, Nat.mul_one]
    have := Nat.mod_add_div b J.absNorm
    have := Nat.mod_lt b hJ
    omega
  have hlo : t < n := lt_of_lt_of_le (Nat.lt_floor_add_one t) (by
    exact_mod_cast (show ⌊t⌋₊ + 1 ≤ n from hn.1))
  refine ⟨n, hlo, ?_, ?_, ?_⟩
  · refine le_trans (b := (b : ℝ) + J.absNorm) (by exact_mod_cast hn.2) ?_
    exact add_le_add_left (Nat.floor_le ht) _
  · rw [principalGrid, Ideal.span_singleton_le_iff_mem]
    dsimp only [n]
    rw [Nat.cast_mul, mul_comm]
    exact J.mul_mem_left _ (Ideal.absNorm_mem J)
  · apply (Ideal.absNorm_ne_zero_iff _).mp
    rw [principal_grid_norm]
    exact pow_ne_zero _ (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le b) hn.1))

/-- Conjugate bounds certify injectivity without any choice of an integral basis. -/
theorem principal_grid_inj {n : ℕ} {S : Set O}
    (h : ∀ σ : K →+* ℂ, ∀ x ∈ S, ‖σ x‖ < (n : ℝ) / 2) :
    Set.InjOn (gridMap n) S := by
  intro x hx y hy he
  have hd : (n : O) ∣ x - y :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp he)
  obtain ⟨v, hv⟩ := hd
  by_contra hne
  have hv0 : v ≠ 0 := by
    intro hv0
    rw [hv0, mul_zero] at hv
    exact hne (sub_eq_zero.mp hv)
  obtain ⟨σ, hσ⟩ := NumberField.exists_conjugate_one_le_norm hv0
  let τ := σ.comp (algebraMap O K)
  have hτ : 1 ≤ ‖τ v‖ := hσ
  have hlo : (n : ℝ) ≤ ‖τ (x - y)‖ := by
    rw [hv, map_mul, norm_mul, map_natCast, Complex.norm_natCast]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) hτ
  rw [map_sub] at hlo
  have hx' : ‖τ x‖ < (n : ℝ) / 2 := h σ x hx
  have hy' : ‖τ y‖ < (n : ℝ) / 2 := h σ y hy
  linarith [hlo.trans (norm_sub_le _ _)]

variable {ι : Type*}

theorem principal_grid_moments {n D : ℕ} {S : Finset ι} {x : ι → O}
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ σ : K →+* ℂ, ∀ i ∈ S, ‖σ (x i)‖ ≤ B)
    (hD : 2 * D * B < n) (hS : 4 * S.card * B < n) :
    Set.InjOn (gridMap n) (shortWindow S x D ∪ sparseDifferences S x) := by
  apply principal_grid_inj
  intro σ y hy
  let τ := σ.comp (algebraMap O K)
  change ‖τ y‖ < (n : ℝ) / 2
  rcases hy with ⟨p, hp, hpd, rfl⟩ | ⟨p, hp, u, hu, rfl⟩
  · rw [map_multiset_sum, Multiset.map_map]
    have h := Multiset.sum_le_card_nsmul ((p.map (τ ∘ x)).map norm) B (by
      intro z hz
      obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hz
      obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hw
      exact hb σ i (hp i hi))
    rw [Multiset.card_map, Multiset.card_map, nsmul_eq_mul] at h
    refine (norm_multiset_sum_le _).trans_lt (h.trans_lt ?_)
    have hd : (p.card : ℝ) ≤ D := Nat.cast_le.mpr hpd
    linarith [mul_le_mul_of_nonneg_right hd hB]
  · have hsum (s : Finset ι) (hs : s ⊆ S) :
        ‖τ (∑ i ∈ s, x i)‖ ≤ S.card * B := by
      rw [map_sum]
      refine (norm_sum_le_of_le _ (fun i hi => hb σ i (hs hi))).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hs)) hB
    rw [map_sub]
    exact (norm_sub_le _ _).trans_lt (by linarith [hsum p hp, hsum u hu])


/-- One side length works for both orthogonality and all ratio sums. -/
theorem common_grid_moments (J : Ideal O) (hJ : 0 < J.absNorm) {t : ℝ} (ht : 0 ≤ t)
    {S : Finset ι} {x : ι → O} {D : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ σ : K →+* ℂ, ∀ i ∈ S, ‖σ (x i)‖ ≤ B)
    (hD : 2 * D * B ≤ t) (hS : 4 * S.card * B ≤ t) :
    ∃ n : ℕ, t < n ∧ (n : ℝ) ≤ t + J.absNorm ∧ principalGrid n ≤ J ∧
      Finite (O ⧸ principalGrid n) ∧
      Set.InjOn (gridMap n) (shortWindow S x D) ∧
      Set.InjOn (gridMap n) (sparseDifferences S x) := by
  obtain ⟨n, hn, hu, hj, hf⟩ := principal_grid_choose J hJ ht
  have hi := principal_grid_moments hB hb (hD.trans_lt hn) (hS.trans_lt hn)
  exact ⟨n, hn, hu, hj, hf, hi.mono Set.subset_union_left, hi.mono Set.subset_union_right⟩

/-- No wraparound for pairs in one integral cube, even with displacement. -/
theorem grid_exact_pair {n h r : ℕ} (b : Module.Basis ι ℤ O) {x y d : O}
    (hsize : h + r < n) (hxy : ∀ i, (b.repr (y - x) i).natAbs ≤ h)
    (hd : ∀ i, (b.repr d i).natAbs ≤ r)
    (he : gridMap n y = gridMap n (x + d)) : y = x + d := by
  obtain ⟨v, hv⟩ : (n : O) ∣ y - (x + d) :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp he)
  apply sub_eq_zero.mp
  apply b.repr.injective
  rw [map_zero]
  ext i
  change b.repr (y - (x + d)) i = 0
  have hdiv : (n : ℤ) ∣ b.repr (y - (x + d)) i := by
    rw [hv, ← nsmul_eq_mul, map_nsmul, Finsupp.smul_apply, nsmul_eq_mul]
    exact dvd_mul_right _ _
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv
  rw [← sub_sub, map_sub, Finsupp.sub_apply, Int.natAbs_natCast]
  exact lt_of_le_of_lt ((Int.natAbs_sub_le _ _).trans (Nat.add_le_add (hxy i) (hd i))) hsize

end
end Seven
end

-- MaskDifference
section
open scoped BigOperators ComplexConjugate
namespace Seven
noncomputable section

variable {ι Γ : Type*} [AddCommGroup Γ]

abbrev MaskWord (ι : Type*) (k : ℕ) := (Fin k → ι) × (Fin k → ι)

def maskWords (s : Finset ι) (k : ℕ) : Finset (MaskWord ι k) :=
  let W := Fintype.piFinset (fun _ : Fin k => s)
  W ×ˢ W

def maskDiff {k : ℕ} (x : ι → Γ) (w : MaskWord ι k) : Γ :=
  (∑ i, x (w.1 i)) - ∑ i, x (w.2 i)

lemma mem_maskWords {s : Finset ι} {k : ℕ} {w : MaskWord ι k} :
    w ∈ maskWords s k ↔ (∀ i, w.1 i ∈ s) ∧ ∀ i, w.2 i ∈ s := by
  simp only [maskWords, Finset.mem_product, Fintype.mem_piFinset]

lemma card_maskWords (s : Finset ι) (k : ℕ) :
    (maskWords s k).card = s.card ^ (2*k) := by
  rw [maskWords, Finset.card_product, Fintype.card_piFinset_const,
    mul_comm 2, pow_mul, sq]

variable [DecidableEq Γ]

/-- Number of ordered representations as a difference of equal-length sums. -/
def maskCount (s : Finset ι) (x : ι → Γ) (k : ℕ) (d : Γ) : ℝ :=
  ((maskWords s k).filter fun w => maskDiff x w = d).card

theorem mask_count_nonneg (s : Finset ι) (x : ι → Γ) (k : ℕ) (d : Γ) :
    0 ≤ maskCount s x k d := Nat.cast_nonneg _

theorem mask_count_support (s : Finset ι) (x : ι → Γ) (k : ℕ) :
    ((maskWords s k).image (maskDiff x)).card ≤ s.card ^ (2*k) := by
  rw [← card_maskWords]
  exact Finset.card_image_le

omit [DecidableEq Γ] in
private lemma mask_character_sum {α : Type*} (χ : AddChar Γ ℂ) (f : α → Γ)
    (s : Finset α) : χ (∑ i ∈ s, f i) = ∏ i ∈ s, χ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, AddChar.map_add_eq_mul, ih, Finset.prod_insert ha]

variable [Fintype Γ]

theorem mask_count_fourier (s : Finset ι) (x : ι → Γ) (k : ℕ) (χ : AddChar Γ ℂ) :
    fiberFourier (fun d => (maskCount s x k d : ℂ)) χ =
      ((‖∑ i ∈ s, χ (x i)‖ ^ (2*k) : ℝ) : ℂ) := by
  have hword (w : MaskWord ι k) : χ (maskDiff x w) =
      (∏ i, χ (x (w.1 i))) * conj (∏ i, χ (x (w.2 i))) := by
    rw [maskDiff, AddChar.map_sub_eq_div, div_eq_mul_inv, AddChar.inv_apply_eq_conj,
      mask_character_sum, mask_character_sum]
  have hsq (z : ℂ) : ((‖z‖ ^ (2*k) : ℝ) : ℂ) = z^k * conj (z^k) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, ← pow_mul, mul_comm 2]
  calc
    _ = ∑ w ∈ maskWords s k, χ (maskDiff x w) := by
      rw [← Finset.sum_fiberwise' (maskWords s k) (maskDiff x) χ]
      simp only [fiberFourier, maskCount, Complex.ofReal_natCast, Finset.sum_const, nsmul_eq_mul]
    _ = _ := by
      rw [hsq, Finset.sum_pow', map_sum, Finset.sum_mul, maskWords, Finset.sum_product]
      simp_rw [Finset.mul_sum, hword]

theorem mask_count_mass (s : Finset ι) (x : ι → Γ) (k : ℕ) :
    (∑ d, maskCount s x k d) = (s.card : ℝ) ^ (2*k) := by
  apply Complex.ofReal_injective
  simpa [fiberFourier, Complex.ofReal_sum] using
    mask_count_fourier s x k (0 : AddChar Γ ℂ)

theorem mask_count_diagonal (s : Finset ι) (x : ι → Γ) (k : ℕ) :
    maskCount s x k 0 = 𝔼 χ : AddChar Γ ℂ, ‖∑ i ∈ s, χ (x i)‖ ^ (2*k) := by
  apply Complex.ofReal_injective
  rw [Fintype.expect_eq_sum_div_card, Complex.ofReal_div, Complex.ofReal_natCast,
    Complex.ofReal_sum, ← Fintype.expect_eq_sum_div_card]
  simp_rw [← mask_count_fourier, fiberFourier]
  rw [Finset.expect_sum_comm]
  simp_rw [← Finset.mul_expect, AddChar.expect_apply_eq_ite]
  simp

theorem mask_count_squares (s : Finset ι) (x : ι → Γ) (k : ℕ) :
    (∑ d, maskCount s x k d ^ 2) =
      𝔼 χ : AddChar Γ ℂ, ‖∑ i ∈ s, χ (x i)‖ ^ (2*(2*k)) := by
  have h := fiber_fourier_parseval (fun d => (maskCount s x k d : ℂ))
  simp_rw [mask_count_fourier, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (mask_count_nonneg _ _ _ _), abs_of_nonneg (pow_nonneg (norm_nonneg _) _),
    ← pow_mul, mul_comm (2*k) 2] at h
  exact h.symm


def maskMove {k : ℕ} (φ : ι → ι) (w : MaskWord ι k) : MaskWord ι k :=
  (φ ∘ w.1, φ ∘ w.2)

lemma maskMove_mem {s t : Finset ι} {k : ℕ} {φ : ι → ι}
    (hφ : ∀ i ∈ s, φ i ∈ t) {w : MaskWord ι k} (hw : w ∈ maskWords s k) :
    maskMove φ w ∈ maskWords t k := by
  obtain ⟨hp, hn⟩ := mem_maskWords.mp hw
  exact mem_maskWords.mpr ⟨fun i => hφ _ (hp i), fun i => hφ _ (hn i)⟩

omit [Fintype Γ] in
theorem mask_count_move {s t : Finset ι} {x : ι → Γ} {k : ℕ} {d d' : Γ}
    (φ : ι → ι) (hi : Function.Injective φ) (ht : ∀ i ∈ s, φ i ∈ t)
    (he : ∀ w ∈ maskWords s k, maskDiff x w = d → maskDiff x (maskMove φ w) = d') :
    maskCount s x k d ≤ maskCount t x k d' := by
  apply Nat.cast_le.mpr
  refine Finset.card_le_card_of_injOn (maskMove φ) ?_ ?_
  · intro w hw
    obtain ⟨hw, heq⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨maskMove_mem ht hw, he w hw heq⟩
  · intro w _ v _ h
    exact Prod.ext (funext fun i => hi (congrFun (congrArg Prod.fst h) i))
      (funext fun i => hi (congrFun (congrArg Prod.snd h) i))

/-- Distinct translates of a nonzero difference share a single moment budget. -/
theorem mask_count_gain {s t : Finset ι} {x : ι → Γ} {k : ℕ} {d : Γ}
    {α : Type*} (U : Finset α) (δ : α → Γ) (hinj : Set.InjOn δ U)
    (he : ∀ a ∈ U, maskCount s x k d ≤ maskCount t x k (δ a)) :
    (U.card : ℝ) * maskCount s x k d ^ 2 ≤
      𝔼 χ : AddChar Γ ℂ, ‖∑ i ∈ t, χ (x i)‖ ^ (2*(2*k)) := by
  rw [← mask_count_squares]
  calc
    _ = ∑ _a ∈ U, maskCount s x k d ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ a ∈ U, maskCount t x k (δ a) ^ 2 :=
      Finset.sum_le_sum fun a ha => pow_le_pow_left₀ (mask_count_nonneg _ _ _ _) (he a ha) _
    _ = ∑ y ∈ U.image δ, maskCount t x k y ^ 2 := by rw [Finset.sum_image hinj]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _


variable {R : Type*} [AddCommGroup R]

private lemma mask_sum_mem {s : Finset ι} (x : ι → R) {k : ℕ}
    (p n : Fin k → ι) (hp : ∀ i, p i ∈ s) (hn : ∀ i, n i ∈ s) :
    (∑ i, x (p i)) + (∑ i, x (n i)) ∈ shortWindow s x (2*k) := by
  refine ⟨Finset.univ.val.map p + Finset.univ.val.map n, ?_, ?_, ?_⟩
  · intro a ha
    rcases Multiset.mem_add.mp ha with h | h
    · obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp h
      exact hp i
    · obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp h
      exact hn i
  · simp [two_mul]
  · rw [Multiset.map_add, Multiset.sum_add, Multiset.map_map, Multiset.map_map]
    rfl

omit [DecidableEq Γ] [Fintype Γ] in
theorem mask_diff_lift {s : Finset ι} {x : ι → R} {k : ℕ}
    (q : R →+ Γ) (hq : Set.InjOn q (shortWindow s x (2*k)))
    {w v : MaskWord ι k} (hw : w ∈ maskWords s k) (hv : v ∈ maskWords s k)
    (he : maskDiff (q ∘ x) w = maskDiff (q ∘ x) v) :
    maskDiff x w = maskDiff x v := by
  obtain ⟨hw₁, hw₂⟩ := mem_maskWords.mp hw
  obtain ⟨hv₁, hv₂⟩ := mem_maskWords.mp hv
  rw [maskDiff, maskDiff, sub_eq_sub_iff_add_eq_add] at he ⊢
  apply hq (mask_sum_mem x w.1 v.2 hw₁ hv₂) (mask_sum_mem x v.1 w.2 hv₁ hw₂)
  rw [map_add, map_sum, map_sum, map_add, map_sum, map_sum]
  exact he

omit [DecidableEq Γ] [Fintype Γ] in
lemma mask_diff_map (q : R →+ Γ) (x : ι → R) {k : ℕ} (w : MaskWord ι k) :
    maskDiff (q ∘ x) w = q (maskDiff x w) := by
  rw [maskDiff, maskDiff, map_sub, map_sum, map_sum]
  rfl

lemma mask_unit_move (m : ℕ) (z : O) (a : ℤ × ℤ) {k : ℕ} (w : MaskWord (ℤ × ℤ) k) :
    maskDiff (unitFrequency m z) (maskMove (fun i => i + a) w) =
      maskDiff (unitFrequency m z) w * unitScale m a := by
  simp only [maskDiff, maskMove, Function.comp_apply, unitFrequency, unitScale_mul, Units.val_mul,
    sub_mul, Finset.sum_mul, mul_assoc]

/-- The enlarged box contains all products.  Distinctness after reduction follows
from short sums of length twice the word length on that box. -/
theorem mask_unit_gain (q : O →+ Γ) {m : ℕ} (hm : 0 < m) (z : O)
    {s t U : Finset (ℤ × ℤ)} (hs : s ⊆ t) (hU : ∀ a ∈ U, ∀ i ∈ s, i + a ∈ t)
    {k : ℕ} (hq : Set.InjOn q (shortWindow t (unitFrequency m z) (2*k)))
    {d : Γ} (hd : d ≠ 0) :
    (U.card : ℝ) * maskCount s (q ∘ unitFrequency m z) k d ^ 2 ≤
      𝔼 χ : AddChar Γ ℂ, ‖∑ i ∈ t, χ (q (unitFrequency m z i))‖ ^ (2*(2*k)) := by
  let x := unitFrequency m z
  by_cases hw : ∃ w ∈ maskWords s k, maskDiff (q ∘ x) w = d
  case neg =>
    have hzero : maskCount s (q ∘ x) k d = 0 := by
      have hempty : ((maskWords s k).filter fun w => maskDiff (q ∘ x) w = d) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        exact fun w h => hw ⟨w, Finset.mem_filter.mp h⟩
      rw [maskCount, hempty, Finset.card_empty, Nat.cast_zero]
    change (U.card : ℝ) * maskCount s (q ∘ x) k d ^ 2 ≤ _
    rw [hzero, zero_pow (by decide : 2 ≠ 0), mul_zero]
    exact Finset.expect_nonneg fun _ _ => by positivity
  obtain ⟨w, hw, he⟩ := hw
  have hn : maskDiff x w ≠ 0 := by
    intro hz
    rw [mask_diff_map, hz, map_zero] at he
    exact hd he.symm
  let δ := fun a : ℤ × ℤ => maskDiff (q ∘ x) (maskMove (fun i => i + a) w)
  have hinj : Set.InjOn δ U := by
    intro a ha b hb hab
    have h := mask_diff_lift q hq (maskMove_mem (hU a ha) hw) (maskMove_mem (hU b hb) hw) hab
    rw [mask_unit_move, mask_unit_move] at h
    exact unitScale_injective hm (Units.ext (mul_left_cancel₀ hn h))
  have hext {v : MaskWord (ℤ × ℤ) k} (hv : v ∈ maskWords s k) : v ∈ maskWords t k := by
    obtain ⟨hp, hn⟩ := mem_maskWords.mp hv
    exact mem_maskWords.mpr ⟨fun i => hs (hp i), fun i => hs (hn i)⟩
  refine mask_count_gain U δ hinj ?_
  intro a ha
  refine mask_count_move (fun i => i + a) (fun _ _ h => add_right_cancel h) (hU a ha) ?_
  intro v hv he'
  have hvw := mask_diff_lift q hq (hext hv) (hext hw) (he'.trans he.symm)
  dsimp only [δ, x]
  rw [mask_diff_map, mask_diff_map, mask_unit_move, mask_unit_move, hvw]

end
end Seven
end

-- LayerRecursion
section
open scoped BigOperators
open Finset

namespace Seven
noncomputable section

variable {Ω : Type*} [Fintype Ω]

lemma mixed_moment_le_two {X Y : Ω → ℝ} {n j : ℕ} (hn : Even n) (hj : j ≤ n)
    (hX : (𝔼 w, X w ^ n) ≤ 1) (hY : (𝔼 w, Y w ^ n) ≤ 1) :
    (𝔼 w, Y w ^ j * X w ^ (n-j)) ≤ 2 := by
  have h (w : Ω) : Y w ^ j * X w ^ (n-j) ≤ Y w ^ n + X w ^ n := by
    calc
      _ ≤ |Y w ^ j * X w ^ (n-j)| := le_abs_self _
      _ = |Y w| ^ j * |X w| ^ (n-j) := by rw [abs_mul, abs_pow, abs_pow]
      _ ≤ max |Y w| |X w| ^ j * max |Y w| |X w| ^ (n-j) := by
        gcongr
        · exact le_max_left _ _
        · exact le_max_right _ _
      _ = max |Y w| |X w| ^ n := by rw [← pow_add, Nat.add_sub_of_le hj]
      _ ≤ _ := by
        rcases le_total |X w| |Y w| with hd|hd
        · rw [max_eq_left hd, hn.pow_abs]
          exact le_add_of_nonneg_right (hn.pow_nonneg _)
        · rw [max_eq_right hd, hn.pow_abs]
          exact le_add_of_nonneg_left (hn.pow_nonneg _)
  refine le_trans (expect_le_expect fun i _ => h i) ?_
  rw [expect_add_distrib]
  linarith

private lemma moment_tail {X Y : Ω → ℝ} {n : ℕ} (hn : Even n)
    (hX : (𝔼 w, X w ^ n) ≤ 1) (hY : (𝔼 w, Y w ^ n) ≤ 1)
    {r : ℝ} (hr : 0 ≤ r) (hsmall : (n : ℝ) * r ≤ 1/2) :
    (∑ j ∈ Ico 3 (n+1), (n.choose j : ℝ) * r^j *
      (𝔼 w, Y w ^ j * X w ^ (n-j))) ≤ 4 * ((n : ℝ)*r)^3 := by
  let t : ℝ := n * r
  have ht : 0 ≤ t := by unfold t; positivity
  have hs : t ≤ 1/2 := hsmall
  calc
    _ ≤ ∑ j ∈ Ico 3 (n+1), 2 * t^j := by
      refine sum_le_sum fun j hj => ?_
      have hjn : j ≤ n := Nat.le_of_lt_succ (mem_Ico.mp hj).2
      have hc : (n.choose j : ℝ) ≤ (n : ℝ)^j := by exact_mod_cast Nat.choose_le_pow n j
      rw [mul_comm 2, show t^j = (n : ℝ)^j * r^j by exact mul_pow _ _ _]
      exact (mul_le_mul_of_nonneg_left (mixed_moment_le_two hn hjn hX hY)
        (by positivity)).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hc (by positivity)) (by norm_num))
    _ ≤ 4 * t^3 := by
      rw [← mul_sum]
      have h := geom_sum_Ico_le_of_lt_one (m := 3) (n := n+1) ht
        (by linarith : t < 1)
      have hb : t^3 / (1-t) ≤ 2 * t^3 := by
        rw [div_le_iff₀ (by linarith : 0 < 1-t)]
        nlinarith [mul_nonneg (show 0 ≤ 1/2-t by linarith) (pow_nonneg ht 3)]
      linarith

lemma moment_step {X Y : Ω → ℝ} {n : ℕ} (hn : Even n) (hn2 : 2 ≤ n)
    (hX : (𝔼 w, X w ^ n) ≤ 1) (hY : (𝔼 w, Y w ^ n) ≤ 1)
    {r W : ℝ} (hr : 0 ≤ r) (hsmall : (n : ℝ)*r ≤ 1/2) (hW : 0 ≤ W)
    (h1 : (𝔼 w, Y w * X w ^ (n-1)) = 0)
    (h2 : (𝔼 w, Y w ^ 2 * X w ^ (n-2)) ≤ W) :
    (𝔼 w, (X w + r * Y w) ^ n) ≤ 1 + ((n : ℝ)*r)^2 * W + 4 * ((n : ℝ)*r)^3 := by
  let f (j : ℕ) := (n.choose j : ℝ) * r^j * (𝔼 w, Y w ^ j * X w ^ (n-j))
  have he : (𝔼 w, (X w + r * Y w) ^ n) = ∑ j ∈ range (n+1), f j := by
    simp_rw [add_comm (X _) (r * _), add_pow, mul_pow]
    rw [expect_sum_comm]
    refine sum_congr rfl fun j _ => ?_
    unfold f
    rw [mul_expect]
    exact expect_congr rfl fun w _ => by ring
  rw [he, ← sum_range_add_sum_Ico f (show 3 ≤ n+1 by omega)]
  apply add_le_add _ (moment_tail hn hX hY hr hsmall)
  have hf0 : f 0 ≤ 1 := by simpa [f] using hX
  have hf1 : f 1 = 0 := by simp [f, h1]
  have hf2 : f 2 ≤ ((n : ℝ)*r)^2 * W := by
    unfold f
    rw [mul_pow]
    have hch : (n.choose 2 : ℝ) ≤ (n : ℝ)^2 := by exact_mod_cast Nat.choose_le_pow n 2
    exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hch (sq_nonneg _)) hW)
  rw [sum_range_succ, sum_range_succ, sum_range_one, hf1, add_zero]
  exact add_le_add hf0 hf2

private lemma normalized_moment {X : Ω → ℝ} {n : ℕ} {H : ℝ} (hh : 0 < H)
    (hx : (𝔼 w, X w ^ n) ≤ H^n) : (𝔼 w, (X w / H)^n) ≤ 1 := by
  simp_rw [div_pow, ← expect_div]
  exact (div_le_one (by positivity)).mpr hx

private lemma mix_div (X B : Ω → ℝ) (F H : ℝ) (n j : ℕ) :
    (𝔼 w, (B w / F)^j * (X w / H)^(n-j)) =
      (𝔼 w, B w ^ j * X w ^ (n-j)) / (F^j * H^(n-j)) := by
  simp only [div_pow, div_mul_div_comm, expect_div]

private lemma step_budget {k : ℕ} {H F W : ℝ} (hh : 0 < H) (hf : 0 < F)
    (hw : 0 ≤ W) :
    (1 + (((2*k : ℕ) : ℝ) * (F/H))^2 * (W / F^2) +
      4 * (((2*k : ℕ) : ℝ) * (F/H))^3) * H^(2*k) ≤
      (H^2 + 4 * k * W + 32 * (k : ℝ)^2 * F^3 / H)^k := by
  let a := (4 * k * W + 32 * (k : ℝ)^2 * F^3 / H) / H^2
  have ha : 0 ≤ a := by unfold a; positivity
  have h := one_add_mul_le_pow (by linarith : -2 ≤ a) k
  have he : 1 + (((2*k : ℕ) : ℝ) * (F/H))^2 * (W / F^2) +
      4 * (((2*k : ℕ) : ℝ) * (F/H))^3 = 1 + k * a := by
    unfold a
    push_cast
    field_simp
    ring
  rw [he]
  apply le_trans (mul_le_mul_of_nonneg_right h (pow_nonneg hh.le _))
  rw [pow_mul, ← mul_pow]
  apply le_of_eq
  congr 1
  unfold a
  field_simp
  ring

theorem layer_step {k : ℕ} (hk : 0 < k) {X B : Ω → ℝ} {H F W : ℝ}
    (hh : 0 < H) (hf : 0 < F) (hw : 0 ≤ W) (hsmall : 4 * k * F ≤ H)
    (hx : (𝔼 w, X w ^ (2*k)) ≤ H^(2*k))
    (hb : (𝔼 w, B w ^ (2*k)) ≤ F^(2*k))
    (h1 : (𝔼 w, B w * X w ^ (2*k-1)) = 0)
    (h2 : (𝔼 w, B w ^ 2 * X w ^ (2*k-2)) ≤ W * H^(2*k-2)) :
    (𝔼 w, (X w + B w)^(2*k)) ≤
      (H^2 + 4 * k * W + 32 * (k : ℝ)^2 * F^3 / H)^k := by
  have he : Even (2*k) := even_two_mul k
  have hr : (((2*k : ℕ) : ℝ) * (F/H)) ≤ 1/2 := by
    push_cast
    rw [← mul_div_assoc, div_le_div_iff₀ hh (by norm_num)]
    linarith
  have h₁ := mix_div X B F H (2*k) 1
  simp only [pow_one, h1, zero_div] at h₁
  have h₂ : (𝔼 w, (B w / F)^2 * (X w / H)^(2*k-2)) ≤ W/F^2 := by
    rw [mix_div]
    apply le_trans (div_le_div_of_nonneg_right h2 (by positivity))
    exact le_of_eq (mul_div_mul_right _ _ (by positivity))
  have h := moment_step he (by omega) (normalized_moment hh hx) (normalized_moment hf hb)
    (by positivity) hr (by positivity) h₁ h₂
  have heq (w : Ω) : X w / H + F/H * (B w / F) = (X w + B w) / H := by
    field_simp
  simp_rw [heq, div_pow, ← expect_div] at h
  exact ((div_le_iff₀ (by positivity)).mp h).trans (step_budget hh hf hw)

def layerBudget (k : ℕ) (D F : ℝ) (W : ℕ → ℝ) (j : ℕ) : ℝ :=
  D^2 + 4 * k * (∑ i ∈ range j, W i) + j * (32 * (k : ℝ)^2 * F^3 / D)

theorem layer_accumulate {k : ℕ} (hk : 0 < k) (N : ℕ)
    (S B : ℕ → Ω → ℝ) (W : ℕ → ℝ) {D F : ℝ}
    (hd : 0 < D) (hf : 0 < F) (hsmall : 4 * k * F ≤ D)
    (hs : ∀ w, S 0 w = 0)
    (hadd : ∀ i < N, ∀ w, S (i+1) w = S i w + B i w)
    (hw : ∀ i < N, 0 ≤ W i)
    (hb : ∀ i < N, (𝔼 w, B i w ^ (2*k)) ≤ F^(2*k))
    (h1 : ∀ i < N, (𝔼 w, B i w * S i w ^ (2*k-1)) = 0)
    (h2 : ∀ i < N, ∀ H : ℝ, 0 < H → (𝔼 w, S i w ^ (2*k)) ≤ H^(2*k) →
      (𝔼 w, B i w ^ 2 * S i w ^ (2*k-2)) ≤ W i * H^(2*k-2)) :
    (𝔼 w, S N w ^ (2*k)) ≤ layerBudget k D F W N ^ k := by
  have hl (j : ℕ) (hj : j ≤ N) : D^2 ≤ layerBudget k D F W j := by
    have hm : 0 ≤ ∑ i ∈ range j, W i :=
      sum_nonneg fun i hi => hw i ((mem_range.mp hi).trans_le hj)
    unfold layerBudget
    exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  suffices hh : ∀ j ≤ N, (𝔼 w, S j w ^ (2*k)) ≤ layerBudget k D F W j ^ k from
    hh N le_rfl
  intro j
  induction j with
  | zero =>
    intro _
    rw [show (𝔼 w, S 0 w ^ (2*k)) = 0 by simp [hs, hk.ne']]
    exact pow_nonneg ((sq_nonneg D).trans (hl 0 (Nat.zero_le _))) _
  | succ j ih =>
    intro hj
    have hj' : j < N := hj
    let H := Real.sqrt (layerBudget k D F W j)
    have hh : D ≤ H := (Real.le_sqrt hd.le
      ((sq_nonneg D).trans (hl j hj'.le))).mpr (hl j hj'.le)
    have hh2 : H^2 = layerBudget k D F W j :=
      Real.sq_sqrt ((sq_nonneg D).trans (hl j hj'.le))
    have hprev : (𝔼 w, S j w ^ (2*k)) ≤ H^(2*k) := by
      rw [pow_mul, hh2]
      exact ih hj'.le
    have ht := layer_step hk (hd.trans_le hh) hf (hw j hj') (hsmall.trans hh)
      hprev (hb j hj') (h1 j hj') (h2 j hj' H (hd.trans_le hh) hprev)
    simp_rw [hadd j hj']
    apply ht.trans
    apply pow_le_pow_left₀
    · have := hw j hj'
      have := hd.trans_le hh
      positivity
    rw [hh2]
    have hv := div_le_div_of_nonneg_left
      (by positivity : 0 ≤ 32 * (k : ℝ)^2 * F^3) hd hh
    unfold layerBudget
    rw [sum_range_succ, Nat.cast_succ]
    linarith only [hv]

end
end Seven
end

-- Bands
section
open scoped BigOperators

namespace Seven
noncomputable section
variable {ι : Type*}

def levels (x : ι → ℝ) (b G : ℝ) (u : ι) : ℕ := ⌊(x u - b) / G⌋₊

def band (s : Finset ι) (l : ι → ℕ) (c j : ℕ) : Finset ι :=
  s.filter fun u => l u % 2 = c ∧ l u = j

def belowBand (s : Finset ι) (l : ι → ℕ) (c j : ℕ) : Finset ι :=
  s.filter fun u => l u % 2 = c ∧ l u < j

lemma levels_bound (s : Finset ι) (x : ι → ℝ) {b G : ℝ} (hg : 0 < G)
    (hx : ∀ u ∈ s, b ≤ x u) (u : ι) (hu : u ∈ s) :
    x u ∈ Set.Ico (b + levels x b G u * G) (b + (levels x b G u + 1) * G) := by
  have h1 := Nat.floor_le (div_nonneg (sub_nonneg.mpr (hx u hu)) hg.le)
  have h2 := Nat.lt_floor_add_one ((x u - b) / G)
  rw [le_div_iff₀ hg] at h1
  rw [div_lt_iff₀ hg] at h2
  unfold levels
  exact ⟨by linarith, by linarith⟩

lemma levels_limit (s : Finset ι) (x : ι → ℝ) {b G : ℝ} {N : ℕ}
    (hg : 0 < G) (hn : 0 < N) (hx : ∀ u ∈ s, x u < b + N * G)
    (u : ι) (hu : u ∈ s) : levels x b G u < N := by
  by_cases hb : b ≤ x u
  · have hd := Nat.floor_le (div_nonneg (sub_nonneg.mpr hb) hg.le)
    have h : (levels x b G u : ℝ) < N := hd.trans_lt
      ((div_lt_iff₀ hg).mpr (by linarith [hx u hu]))
    exact_mod_cast h
  unfold levels
  rw [Nat.floor_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (le_of_not_ge hb)) hg.le)]
  exact hn

lemma band_bounds (s : Finset ι) (x : ι → ℝ) {b G : ℝ} (hg : 0 < G)
    (hx : ∀ u ∈ s, b ≤ x u) (c j : ℕ) (u : ι)
    (hu : u ∈ band s (levels x b G) c j) :
    x u ∈ Set.Icc (b + j * G) (b + j * G + G) := by
  obtain ⟨hs, _, he⟩ := Finset.mem_filter.mp hu
  have hf := levels_bound s x hg hx u hs
  rw [he] at hf
  exact ⟨hf.1, by linarith [hf.2]⟩

lemma band_separation (s : Finset ι) (x : ι → ℝ) {b G : ℝ} (hg : 0 < G)
    (hx : ∀ u ∈ s, b ≤ x u) (c j : ℕ)
    (hne : (band s (levels x b G) c j).Nonempty) (u : ι)
    (hu : u ∈ belowBand s (levels x b G) c j) :
    x u ≤ b + j * G - G := by
  obtain ⟨v,hv⟩ := hne
  obtain ⟨_, ht, he⟩ := Finset.mem_filter.mp hv
  obtain ⟨hs, hmod, hlt⟩ := Finset.mem_filter.mp hu
  have hsep : (levels x b G u : ℝ) + 2 ≤ j := by
    exact_mod_cast (show levels x b G u + 2 ≤ j by omega)
  have hf := (levels_bound s x hg hx u hs).2
  linarith [mul_le_mul_of_nonneg_right hsep hg.le]

lemma band_sum_step (s : Finset ι) (l : ι → ℕ) (c j : ℕ) (f : ι → ℝ) :
    ∑ u ∈ belowBand s l c (j+1), f u =
      (∑ u ∈ belowBand s l c j, f u) + ∑ u ∈ band s l c j, f u := by
  unfold belowBand band
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs <;> first | omega | simp

lemma band_sum (s : Finset ι) (l : ι → ℕ) (c N : ℕ) (f : ι → ℝ) :
    (∑ j ∈ Finset.range N, ∑ u ∈ band s l c j, f u) =
      ∑ u ∈ belowBand s l c N, f u := by
  induction N with
  | zero => simp [belowBand]
  | succ N ih => rw [Finset.sum_range_succ, ih, band_sum_step]

lemma band_sum_colors (s : Finset ι) (l : ι → ℕ) {N : ℕ}
    (h : ∀ u ∈ s, l u < N) (f : ι → ℝ) :
    (∑ u ∈ s, f u) = (∑ u ∈ belowBand s l 0 N, f u) +
      ∑ u ∈ belowBand s l 1 N, f u := by
  unfold belowBand
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u hu => ?_
  have := h u hu
  split_ifs <;> first | omega | simp

lemma band_energy_le (s : Finset ι) (l : ι → ℕ) (c N : ℕ) (f : ι → ℝ)
    (h : ∀ u, 0 ≤ f u) :
    (∑ j ∈ Finset.range N, ∑ u ∈ band s l c j, f u) ≤ ∑ u ∈ s, f u := by
  rw [band_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun i _ _ => h i)

end
end Seven
end

-- BandMoment
section
open scoped BigOperators
open Finset
namespace Seven
noncomputable section

def bandBudget (k N : ℕ) (D F V R : ℝ) :=
  D^2 + 4 * k * (V + N * R) + N * (32 * (k : ℝ)^2 * F^3 / D)

lemma bandBudget_nonneg {k N : ℕ} {D F V R : ℝ}
    (hd : 0 < D) (hf : 0 < F) (hv : 0 ≤ V) (hr : 0 ≤ R) :
    0 ≤ bandBudget k N D F V R := by unfold bandBudget; positivity

lemma budget_le {ι : Type*} (s : Finset ι) (l : ι → ℕ) (k c N : ℕ) (D F R : ℝ)
    (a : ι → ℂ) :
    layerBudget k D F (fun j => (∑ u ∈ band s l c j, ‖a u‖^2) + R) N ≤
      bandBudget k N D F (∑ u ∈ s, ‖a u‖^2) R := by
  unfold layerBudget bandBudget
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  exact add_le_add_left (add_le_add_right (mul_le_mul_of_nonneg_left
    (add_le_add_left (band_energy_le s l c N _ fun _ => sq_nonneg _) _) (by positivity)) _) _

lemma add_two_moments {Ω : Type*} [Fintype Ω] {k : ℕ} (hk : 0 < k)
    {V : ℝ} (hv : 0 ≤ V) (X Y : Ω → ℝ)
    (hx : (𝔼 w, X w ^ (2*k)) ≤ V ^ k) (hy : (𝔼 w, Y w ^ (2*k)) ≤ V ^ k) :
    (𝔼 w, (X w + Y w) ^ (2*k)) ≤ (8 * V)^k := by
  have h (w : Ω) : (X w + Y w)^(2*k) ≤
      (2:ℝ)^(2*k) * (X w^(2*k) + Y w^(2*k)) := by
    have he : Even (2*k) := even_two_mul k
    calc
      _ = |X w + Y w|^(2*k) := (he.pow_abs _).symm
      _ ≤ (2 * max |X w| |Y w|)^(2*k) := by
        apply pow_le_pow_left₀ (abs_nonneg _)
        rw [two_mul]
        exact (abs_add_le _ _).trans (add_le_add (le_max_left _ _) (le_max_right _ _))
      _ ≤ _ := by
        rw [mul_pow]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rcases le_total |X w| |Y w| with hl|hl
        · rw [max_eq_right hl, he.pow_abs]
          exact le_add_of_nonneg_left (he.pow_nonneg _)
        rw [max_eq_left hl, he.pow_abs]
        exact le_add_of_nonneg_right (he.pow_nonneg _)
  apply le_trans (expect_le_expect fun i _ => h i)
  rw [← mul_expect, expect_add_distrib]
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add hx hy) (by positivity))
  have hk2 : (2 : ℝ) ≤ 2^k := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ k from hk)
  rw [← two_mul]
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hk2 (pow_nonneg hv _)) (by positivity))
  rw [pow_mul, ← mul_pow, ← mul_pow]
  exact le_of_eq (by congr 1; ring)

variable {ι Γ : Type*} [AddCommGroup Γ] [Fintype Γ]

theorem color_moment (s : Finset ι) (l : ι → ℕ) (x : ι → Γ) (a : ι → ℂ)
    {k : ℕ} (hk : 0 < k) (c N : ℕ) {D F R : ℝ} (hd : 0 < D) (hf : 0 < F)
    (hr : 0 ≤ R) (hsmall : 4 * k * F ≤ D)
    (hb : ∀ j < N, (𝔼 ξ, sparseRe (band s l c j) x a ξ ^ (2*k)) ≤ F^(2*k))
    (h1 : ∀ j < N, (𝔼 ξ, sparseRe (band s l c j) x a ξ *
      sparseRe (belowBand s l c j) x a ξ ^ (2*k-1)) = 0)
    (h2 : ∀ j < N, ∀ H : ℝ, 0 < H →
      (𝔼 ξ, sparseRe (belowBand s l c j) x a ξ ^ (2*k)) ≤ H^(2*k) →
      (𝔼 ξ, sparseRe (band s l c j) x a ξ ^ 2 *
        sparseRe (belowBand s l c j) x a ξ ^ (2*k-2)) ≤
      ((∑ i ∈ band s l c j, ‖a i‖^2) + R) * H^(2*k-2)) :
    (𝔼 ξ, sparseRe (belowBand s l c N) x a ξ ^ (2*k)) ≤
      bandBudget k N D F (∑ i ∈ s, ‖a i‖^2) R ^ k := by
  let W := fun j => (∑ i ∈ band s l c j, ‖a i‖^2) + R
  have hw (j : ℕ) : 0 ≤ W j := by unfold W; positivity
  have he := layer_accumulate hk N (fun j => sparseRe (belowBand s l c j) x a)
    (fun j => sparseRe (band s l c j) x a) W hd hf hsmall
    (by intro ξ; simp [sparseRe, belowBand])
    (fun j _ ξ => band_sum_step s l c j (fun i => (a i * ξ (x i)).re))
    (fun j _ => hw j) hb h1 h2
  have ht : 0 ≤ layerBudget k D F W N := by
    have hs : 0 ≤ ∑ i ∈ range N, W i := sum_nonneg fun i _ => hw i
    unfold layerBudget
    positivity
  exact he.trans (pow_le_pow_left₀ ht (budget_le s l k c N D F R a) k)

end
end Seven
end

-- UnitRatioMoment
section
open scoped BigOperators ComplexConjugate

namespace Seven

noncomputable section

variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]

/-- The same embedded frequency estimate works for any nonzero common factor. -/
theorem unit_common_moment (q : O →+ Γ) {m : ℕ} (hm : 0 < m)
    {z : O} (hz : z ≠ 0) (W : Set O) (hq : Set.InjOn q W) (s : Finset (ℤ × ℤ))
    (hW : ∀ p ⊆ s, (∑ i ∈ p, unitFrequency m z i) ∈ W)
    {b G : ℝ} (hG : 1 ≤ G) (h₁ : ∀ u ∈ s, uLog₁ m u ∈ Set.Icc b (b + G))
    (a : ℤ × ℤ → ℂ) {A : ℝ} (ha : ∀ i ∈ s, ‖a i‖ ≤ A) (k : ℕ) :
    (𝔼 χ : AddChar Γ ℂ, sparseRe s (fun i => q (unitFrequency m z i)) a χ ^ (2 * k)) ≤
      (48 * (k : ℝ) * (unitLayerC * G * ((s.card : ℝ) * A ^ 2))) ^ k := by
  refine unit_layer_moment hm s hG h₁ _ ?_ a ha k
  intro p hp n hn he
  have hs := unit_frequency_subset_lift q m hz W hq s hW p hp n hn he
  have h := congrArg (embedO.comp periodRotate) hs
  apply Complex.ofReal_injective
  simpa only [map_sum, unitScale_embedded₂, Complex.ofReal_sum] using h

theorem unit_quotient_moment (q : O →+ Γ) {m : ℕ} (hm : 0 < m)
    {z : O} (hz : z ≠ 0) (s : Finset (ℤ × ℤ))
    (hq : Set.InjOn q (sparseDifferences s (unitFrequency m z)))
    {b G : ℝ} (hG : 1 ≤ G) (h₁ : ∀ u ∈ s, uLog₁ m u ∈ Set.Icc b (b + G))
    (a : ℤ × ℤ → ℂ) {A : ℝ} (ha : ∀ i ∈ s, ‖a i‖ ≤ A) (k : ℕ) :
    (𝔼 χ : AddChar Γ ℂ, sparseRe s (fun i => q (unitFrequency m z i)) a χ ^ (2 * k)) ≤
      (48 * (k : ℝ) * (unitLayerC * G * ((s.card : ℝ) * A ^ 2))) ^ k :=
  unit_common_moment q hm hz _ hq s (sparse_subset_sum_mem s _) hG h₁ a ha k

/-- The common direction for a ratio r is z times r minus z. The original
    quotient hypothesis therefore covers all nonidentity ratios at once. -/
theorem unit_ratio_moment (q : O →+ Γ) {m : ℕ} (hm : 0 < m)
    {z : O} (hz : z ≠ 0) (s : Finset (ℤ × ℤ))
    (hq : Set.InjOn q (sparseDifferences s (unitFrequency m z)))
    {b G : ℝ} (hG : 1 ≤ G) (h₁ : ∀ u ∈ s, uLog₁ m u ∈ Set.Icc b (b + G))
    (a : ℤ × ℤ → ℂ) {A : ℝ} (ha : ∀ i ∈ s, ‖a i‖ ≤ A)
    {h : ℤ × ℤ} (hh : h ≠ 0) (k : ℕ) :
    (𝔼 χ : AddChar Γ ℂ, unitRatioSum q m z a s h χ ^ (2 * k)) ≤
      (48 * (k : ℝ) * (unitLayerC * G * ((s.card : ℝ) * (A ^ 2) ^ 2))) ^ k := by
  have ha' (i : ℤ × ℤ) (hi : i ∈ unitRatioStarts s h) :
      ‖a (i + h) * conj (a i)‖ ≤ A ^ 2 := by
    obtain ⟨hi, hj⟩ := Finset.mem_filter.mp hi
    rw [norm_mul, Complex.norm_conj, sq]
    exact mul_le_mul (ha _ hj) (ha _ hi) (norm_nonneg _) ((norm_nonneg _).trans (ha _ hi))
  have hsub : unitRatioStarts s h ⊆ s := Finset.filter_subset _ _
  simp_rw [unit_ratio_sum_as_sparse]
  refine (unit_common_moment q hm (unit_ratio_nonzero hm hz hh) _ hq _
    (unit_ratio_subset_mem m z s h) hG (fun i hi => h₁ i (hsub hi))
    (fun i => a (i + h) * conj (a i)) ha' k).trans ?_
  have hg : 0 < G := zero_lt_one.trans_le hG
  have hc := unitLayerC_pos
  refine pow_le_pow_left₀ (by positivity) ?_ k
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (by positivity)
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) (by positivity)

theorem unit_ratio_zero (q : O →+ Γ) (m : ℕ) (z : O) (a : ℤ × ℤ → ℂ)
    (s : Finset (ℤ × ℤ)) (χ : AddChar Γ ℂ) :
    unitRatioSum q m z a s 0 χ = ∑ i ∈ s, ‖a i‖ ^ 2 := by
  have hstarts : unitRatioStarts s 0 = s := by simp [unitRatioStarts]
  rw [unitRatioSum, hstarts]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [add_zero, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq,
    unitAmplitude, norm_mul, AddChar.norm_apply, mul_one]

theorem unit_near_filter (m : ℕ) (s : Finset (ℤ × ℤ)) (w : ℝ) :
    (s ×ˢ s).filter (fun p => p.1 - p.2 ∈ unitNearDiffs m s w) = unitNearPairs m s w := by
  ext p
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨hp, hd⟩
    obtain ⟨v, hv, he⟩ := Finset.mem_image.mp hd
    have hv' := (Finset.mem_filter.mp hv).2
    change v.1 - v.2 = p.1 - p.2 at he
    rw [← uLog₁_sub, he, uLog₁_sub] at hv'
    exact Finset.mem_filter.mpr ⟨hp, hv'⟩
  · intro hp
    exact ⟨(Finset.mem_filter.mp hp).1, Finset.mem_image_of_mem _ hp⟩

omit [Fintype Γ] in
theorem unit_near_decompose (q : O →+ Γ) (m : ℕ) (z : O) (a : ℤ × ℤ → ℂ)
    (s : Finset (ℤ × ℤ)) (w : ℝ) (χ : AddChar Γ ℂ) :
    (∑ p ∈ unitNearPairs m s w,
      (unitAmplitude q m z a χ p.1 * conj (unitAmplitude q m z a χ p.2)).re) =
      ∑ h ∈ unitNearDiffs m s w, unitRatioSum q m z a s h χ := by
  simp_rw [unit_ratio_sum_pairs]
  rw [Finset.sum_fiberwise_eq_sum_filter (s ×ˢ s) (unitNearDiffs m s w)
    (fun p => p.1 - p.2), unit_near_filter]

theorem unit_near_mixed (q : O →+ Γ) (m : ℕ) (z : O) (a : ℤ × ℤ → ℂ)
    (s : Finset (ℤ × ℤ)) (w : ℝ) (Y : AddChar Γ ℂ → ℝ) :
    (∑ p ∈ unitNearPairs m s w, 𝔼 χ : AddChar Γ ℂ,
      (unitAmplitude q m z a χ p.1 * conj (unitAmplitude q m z a χ p.2)).re * Y χ) =
      ∑ h ∈ unitNearDiffs m s w, 𝔼 χ, unitRatioSum q m z a s h χ * Y χ := by
  rw [← Finset.expect_sum_comm, ← Finset.expect_sum_comm]
  simp_rw [← Finset.sum_mul, unit_near_decompose]

end

end Seven
end

-- UnitQuadratic
section
open scoped BigOperators ComplexConjugate

namespace Seven

noncomputable section

section Products

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]

theorem sparse_product_unit (Y X : Ω → ℝ) {n : ℕ} (hn : 0 < n) (he : Even n)
    (p q : ℕ) (hpq : p + q ≤ n) (hY : (𝔼 i, Y i ^ n) ≤ 1)
    (hX : (𝔼 i, X i ^ n) ≤ 1) :
    (𝔼 i, Y i ^ p * X i ^ q) ≤ 1 := by
  have hpos : 0 < (n : ℝ) := by exact_mod_cast hn
  have hr : ∀ (z : ℝ) (k : ℕ), (z ^ n) ^ ((k : ℝ) / n) = |z| ^ k := by
    intro z k
    have hmul : (n : ℝ) * (k / (n : ℝ)) = k := by field_simp
    rw [← he.pow_abs z, ← Real.rpow_natCast |z| n, ← Real.rpow_mul (abs_nonneg _),
      hmul, Real.rpow_natCast]
  let a := (p : ℝ) / n
  let b := (q : ℝ) / n
  let c := 1 - (a + b)
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have hc : 0 ≤ c := by
    unfold c a b
    rw [sub_nonneg, ← add_div, div_le_one hpos]
    exact_mod_cast hpq
  have hadd : a + b + c = 1 := by unfold c; ring
  have h (i : Ω) : Y i ^ p * X i ^ q ≤ a * Y i ^ n + b * X i ^ n + c := by
    have h' := Real.geom_mean_le_arith_mean3_weighted ha hb hc
      (he.pow_nonneg (Y i)) (he.pow_nonneg (X i)) zero_le_one hadd
    rw [Real.one_rpow, mul_one, mul_one, show a = (p : ℝ) / n from rfl,
      show b = (q : ℝ) / n from rfl, hr, hr] at h'
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_pow, abs_pow]
    exact h'
  refine (Finset.expect_le_expect fun i _ => h i).trans ?_
  rw [Finset.expect_add_distrib, Finset.expect_add_distrib, ← Finset.mul_expect,
    ← Finset.mul_expect, Fintype.expect_const]
  exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hY ha)
    (mul_le_mul_of_nonneg_left hX hb)) le_rfl).trans_eq (by rw [mul_one, mul_one, hadd])

theorem sparse_mixed_product (Y X : Ω → ℝ) {n : ℕ} (hn : 0 < n) (he : Even n)
    (p q : ℕ) (hpq : p + q ≤ n) {F H : ℝ} (hF : 0 < F) (hH : 0 < H)
    (hY : (𝔼 i, Y i ^ n) ≤ F ^ n) (hX : (𝔼 i, X i ^ n) ≤ H ^ n) :
    (𝔼 i, Y i ^ p * X i ^ q) ≤ F ^ p * H ^ q := by
  have hnorm (V : Ω → ℝ) {R : ℝ} (hR : 0 < R) (hV : (𝔼 i, V i ^ n) ≤ R ^ n) :
      (𝔼 i, (V i / R) ^ n) ≤ 1 := by
    simp_rw [div_pow]
    rw [← Finset.expect_div, div_le_one (pow_pos hR _)]
    exact hV
  have h := sparse_product_unit (fun i => Y i / F) (fun i => X i / H)
    hn he p q hpq (hnorm _ hF hY) (hnorm _ hH hX)
  simp_rw [div_pow, div_mul_div_comm] at h
  rwa [← Finset.expect_div, div_le_one (by positivity)] at h

end Products

variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]

/-- Diagonal and off-diagonal parts of the mixed quadratic term.
    Each nonzero displacement pays one factor F, regardless of the number of pairs. -/
theorem unit_near_le (q : O →+ Γ) (m : ℕ) (z : O) (a : ℤ × ℤ → ℂ)
    (s : Finset (ℤ × ℤ)) (w : ℝ) (k : ℕ) (hk : 0 < k)
    (X : AddChar Γ ℂ → ℝ) (H : ℝ) (hH : 0 < H)
    (hX : (𝔼 χ, X χ ^ (2*k)) ≤ H ^ (2*k)) (F : ℝ) (hF : 0 < F)
    (hY : ∀ h ≠ 0, (𝔼 χ, unitRatioSum q m z a s h χ ^ (2*k)) ≤ F ^ (2*k)) :
    (∑ p ∈ unitNearPairs m s w, 𝔼 χ : AddChar Γ ℂ,
      (unitAmplitude q m z a χ p.1 * conj (unitAmplitude q m z a χ p.2)).re *
        X χ ^ (2*k-2)) ≤
      ((∑ i ∈ s, ‖a i‖ ^ 2) + ((unitNearDiffs m s w).card : ℝ) * F) * H ^ (2*k-2) := by
  let V := ∑ i ∈ s, ‖a i‖ ^ 2
  have hV : 0 ≤ V := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hn : 0 < 2*k := by omega
  have hdiag : (𝔼 χ, X χ ^ (2*k-2)) ≤ H ^ (2*k-2) := by
    simpa using sparse_mixed_product X X hn (even_two_mul k) 0 (2*k-2)
      (by omega) hH hH hX hX
  have hpt (h : ℤ × ℤ) : (𝔼 χ, unitRatioSum q m z a s h χ * X χ ^ (2*k-2)) ≤
      ((if h = 0 then V else 0) + F) * H ^ (2*k-2) := by
    by_cases he : h = 0
    · subst h
      simp_rw [unit_ratio_zero, ← Finset.mul_expect]
      rw [ite_eq_left True.intro]
      exact (mul_le_mul_of_nonneg_left hdiag hV).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hF.le) (pow_pos hH _).le)
    · rw [ite_eq_right he, zero_add]
      simpa only [pow_one] using sparse_mixed_product (unitRatioSum q m z a s h) X hn
        (even_two_mul k) 1 (2*k-2) (by omega) hF hH (hY h he) hX
  rw [unit_near_mixed q m z a s w (fun χ => X χ ^ (2*k-2))]
  refine (Finset.sum_le_sum fun h _ => hpt h).trans ?_
  rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right (add_le_add ?_ le_rfl) (pow_pos hH _).le
  rw [Finset.sum_ite_eq']
  split
  · exact le_rfl
  · exact hV

abbrev unitQ (q : O →+ Γ) (m : ℕ) (z : O) (i : ℤ × ℤ) : Γ :=
  q (unitFrequency m z i)

/-- The quadratic input to the layer recurrence, with the variance term kept exact. -/
theorem unit_quadratic_le (q : O →+ Γ) {m : ℕ} (hm : 0 < m)
    {z : O} (hz : z ≠ 0) (s t : Finset (ℤ × ℤ))
    (hq : Set.InjOn q (sparseDifferences s (unitFrequency m z)))
    {b₀ G : ℝ} (hG : 1 ≤ G) (h₁ : ∀ u ∈ s, uLog₁ m u ∈ Set.Icc b₀ (b₀ + G))
    (a : ℤ × ℤ → ℂ) {A : ℝ} (ha : ∀ i ∈ s, ‖a i‖ ≤ A)
    (b : ℤ × ℤ → ℂ) (k : ℕ) (hk : 0 < k) (w : ℝ)
    (hadd : ∀ i ∈ s, ∀ j ∈ s,
      lowFree t (unitQ q m z) (2*k-2) (unitQ q m z i + unitQ q m z j))
    (hsub : ∀ i ∈ s, ∀ j ∈ s, (i,j) ∉ unitNearPairs m s w →
      lowFree t (unitQ q m z) (2*k-2) (unitQ q m z i - unitQ q m z j))
    (H : ℝ) (hH : 0 < H)
    (hX : (𝔼 χ : AddChar Γ ℂ, sparseRe t (unitQ q m z) b χ ^ (2*k)) ≤ H ^ (2*k))
    (F : ℝ) (hF : 0 < F)
    (hFbound : 48 * (k : ℝ) * (unitLayerC * G * ((s.card : ℝ) * (A ^ 2) ^ 2)) ≤ F ^ 2) :
    (𝔼 χ : AddChar Γ ℂ, sparseRe s (unitQ q m z) a χ ^ 2 *
        sparseRe t (unitQ q m z) b χ ^ (2*k-2)) ≤
      (1 / 2 * ((∑ i ∈ s, ‖a i‖ ^ 2) + ((unitNearDiffs m s w).card : ℝ) * F)) *
        H ^ (2*k-2) := by
  rw [sparse_quadratic_reduce s t (unitQ q m z) a b _ (unitNearPairs m s w)
    (Finset.filter_subset _ _) hadd hsub, mul_assoc]
  refine mul_le_mul_of_nonneg_left (unit_near_le q m z a s w k hk (sparseRe t (unitQ q m z) b)
    H hH hX F hF ?_) (by norm_num)
  intro h hh
  have hg : 0 < G := zero_lt_one.trans_le hG
  have hc := unitLayerC_pos
  rw [pow_mul F]
  exact (unit_ratio_moment q hm hz s hq hG h₁ a ha hh k).trans
    (pow_le_pow_left₀ (by positivity) hFbound k)

end

end Seven
end

-- UnitLayerBounds
section
open scoped BigOperators
namespace Seven
noncomputable section

/-- Use a fixed good rational approximation here. Narrower layers can instead
use the growing denominator in the two strip estimates. -/
lemma unit_rectangle_card {m : ℕ} (hm : 0 < m) (s : Finset (ℤ × ℤ)) {a b G H : ℝ}
    (hG : 1 ≤ G) (hGH : G ≤ H)
    (h₁ : ∀ i ∈ s, uLog₁ m i ∈ Set.Icc a (a + G))
    (h₂ : ∀ i ∈ s, uLog₂ m i ∈ Set.Icc b (b + H)) :
    (s.card : ℝ) ≤ unitLayerC * G * H := by
  let r := Classical.choose (large_den logRatio_irrational 0)
  have hr : |logBeta / logAlpha - (r : ℝ)| < 1 / (r.den : ℝ)^2 :=
    (Classical.choose_spec (large_den logRatio_irrational 0)).2
  have hc := unitStripC_pos
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hq' : 1 ≤ (r.den : ℝ) := by exact_mod_cast r.pos
  have hG₀ : 0 ≤ G := zero_le_one.trans hG
  have hH₀ : 0 ≤ H := hG₀.trans hGH
  have hA : 1 + r.den * G / m ≤ (1 + r.den) * G := by
    linarith only [hG, div_le_self (by positivity : 0 ≤ r.den * G) hm']
  have hB : 1 + H / (m * r.den) ≤ 2 * H := by
    linarith only [hG, hGH, div_le_self hH₀ (one_le_mul_of_one_le_of_one_le hm' hq')]
  have hC : 2 * unitStripC * (1 + r.den) ≤ unitLayerC := by
    change 2 * unitStripC * (1 + r.den) ≤ 2 * (2 * unitStripC * (1 + r.den) + 1)
    linarith [show 0 ≤ unitStripC * (1 + r.den) by positivity]
  calc
    _ ≤ unitStripBound m r.den G H := unitStrip_count₁ hr hm s hG₀ hGH h₁ h₂
    _ ≤ unitStripC * ((1 + r.den) * G) * (2 * H) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hA hc.le) hB (by positivity) (by positivity)
    _ = 2 * unitStripC * (1 + r.den) * G * H := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hG₀) hH₀

theorem unit_layer_card {m : ℕ} (hm : 0 < m) (s : Finset (ℤ × ℤ)) {b G H : ℝ}
    (hG : 1 ≤ G) (hGH : G ≤ 3 * H)
    (h₁ : ∀ i ∈ s, uLog₁ m i ∈ Set.Icc b (b + G))
    (hH : ∀ i ∈ s, cubicHeight (unitScale m i) ≤ Real.exp H) :
    (s.card : ℝ) ≤ 3 * unitLayerC * G * H := by
  rw [show 3 * unitLayerC * G * H = unitLayerC * G * (3 * H) by ring]
  apply unit_rectangle_card (b := -2 * H) hm s hG hGH h₁
  intro i hi
  rw [show -2 * H + 3 * H = H by ring]
  exact (cubicHeight_box (hH _ hi)).2

/-- On sufficiently long layers the number of colors gains both powers of
the sublattice spacing m. Only the minimum length depends on m. -/
theorem unit_layer_moment_dense {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]
    {m : ℕ} (hm : 0 < m) :
    ∃ G₀ : ℝ, ∀ G ≥ G₀, ∀ (s : Finset (ℤ × ℤ)) (b : ℝ),
    (∀ u ∈ s, uLog₁ m u ∈ Set.Icc b (b + G)) →
    ∀ (x : ℤ × ℤ → Γ),
    (∀ p ⊆ s, ∀ n ⊆ s, (∑ i ∈ p, x i) = ∑ i ∈ n, x i →
      (∑ i ∈ p, Real.exp (uLog₂ m i)) = ∑ i ∈ n, Real.exp (uLog₂ m i)) →
    ∀ (a : ℤ × ℤ → ℂ) {A : ℝ}, (∀ i ∈ s, ‖a i‖ ≤ A) → ∀ k : ℕ,
    (𝔼 χ : AddChar Γ ℂ, sparseRe s x a χ ^ (2 * k)) ≤
      (48 * (k : ℝ) * ((8 * unitStripC + 2) * G / (m : ℝ) ^ 2 * ((s.card : ℝ) * A ^ 2))) ^ k := by
  obtain ⟨G₀, h₀⟩ := unitStrip_long hm
  refine ⟨max G₀ ((m : ℝ) ^ 2), ?_⟩
  intro G hG s b h₁ x hx a A ha k
  obtain ⟨hGG, hGm⟩ := max_le_iff.mp hG
  have hbin (j : ℤ) : ((stripBin s (uLog₂ m) j).card : ℝ) ≤
      4 * unitStripC * G / (m : ℝ) ^ 2 :=
    h₀ G hGG _ b j (Or.inr ⟨(fun i hi => h₁ i (Finset.mem_filter.mp hi).1),
      (fun _ hi => strip_bin_mem hi)⟩)
  have hC : 2 * (4 * unitStripC * G / (m : ℝ) ^ 2 + 1) ≤
      (8 * unitStripC + 2) * G / (m : ℝ) ^ 2 := by
    field_simp
    linarith
  exact strip_layer_moment s (uLog₂ m) hbin hC x hx a ha k

end
end Seven
end

-- UnitMoments
section
open scoped BigOperators
namespace Seven
noncomputable section
variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]

lemma sparseDifferences_mono {ι R : Type*} [AddCommGroup R]
    {s t : Finset ι} (hst : s ⊆ t) (x : ι → R) :
    sparseDifferences s x ⊆ sparseDifferences t x := by
  rintro y ⟨p,hp,n,hn,he⟩
  exact ⟨p,hp.trans hst,n,hn.trans hst,he⟩

lemma unitNearDiffs_mono {s t : Finset (ℤ × ℤ)} (hst : s ⊆ t) (m : ℕ) (w : ℝ) :
    unitNearDiffs m s w ⊆ unitNearDiffs m t w := by
  apply Finset.image_mono
  intro v hv
  obtain ⟨h,hv⟩ := Finset.mem_filter.mp hv
  obtain ⟨h1,h2⟩ := Finset.mem_product.mp h
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hst h1, hst h2⟩, hv⟩

set_option maxHeartbeats 800000 in
lemma unit_one_color (q : O →+ Γ) {m : ℕ} (hm : 0 < m)
    {z : O} (hz : z ≠ 0) (s : Finset (ℤ × ℤ))
    (hq : Set.InjOn q (sparseDifferences s (unitFrequency m z)))
    {k : ℕ} (hk : 0 < k) (c N : ℕ)
    (ht : Set.InjOn q (shortWindow s (unitFrequency m z) (2*k+2)))
    {G w b : ℝ} (hG : 1 ≤ G) (hw : w ≤ 1) (hgap : (2*k:ℝ) * Real.exp (-G) < w)
    (hx : ∀ u ∈ s, b ≤ uLog₁ m u)
    (a : ℤ × ℤ → ℂ) {A : ℝ} (hA : 1 ≤ A) (ha : ∀ u ∈ s, ‖a u‖ ≤ A)
    {D F : ℝ} (hd : 0 < D) (hf : 0 < F) (hsmall : 4*k*F ≤ D)
    (hF : ∀ t ⊆ s, ∀ e : ℝ, (∀ u ∈ t, uLog₁ m u ∈ Set.Icc e (e+G)) →
      48 * (k:ℝ) * (unitLayerC * G * ((t.card : ℝ) * (A^2)^2)) ≤ F^2) :
    (𝔼 ξ, sparseRe (belowBand s (levels (uLog₁ m) b G) c N) (unitQ q m z) a ξ ^ (2*k)) ≤
      bandBudget k N D F (∑ u ∈ s, ‖a u‖^2) ((unitNearDiffs m s w).card * F) ^ k := by
  let l := levels (uLog₁ m) b G
  let T := band s l c
  let P := belowBand s l c
  have hs (j) : T j ⊆ s := Finset.filter_subset _ _
  have hp (j) : P j ⊆ s := Finset.filter_subset _ _
  have hg : 0 < G := zero_lt_one.trans_le hG
  have hu (j) (u) (h : u ∈ T j) :
      uLog₁ m u ∈ Set.Icc (b + j * G) (b + j * G + G) :=
    band_bounds s _ hg hx c j u h
  have hmixed (j : ℕ) (hne : (T j).Nonempty) :=
    unit_layer_away (unit_preserves q m hz s (2*k+2) ht) (hs j) (hp j)
      (fun i hi => (hu j i hi).1) (band_separation s _ hg hx c j hne)
      hw (by simpa using hgap)
  have hq' (j : ℕ) := hq.mono (sparseDifferences_mono (hs j) (unitFrequency m z))
  apply color_moment _ _ _ _ hk c N hd hf (by positivity) hsmall
  · intro j _
    have hc := unitLayerC_pos
    have ha2 : A^2 ≤ (A^2)^2 := by
      have : 1 ≤ A^2 := one_le_pow₀ hA
      nlinarith
    rw [pow_mul F]
    refine (unit_quotient_moment q hm hz (T j) (hq' j) hG (hu j) a
      (fun i hi => ha i (hs j hi)) k).trans (pow_le_pow_left₀ (by positivity) ?_ k)
    exact le_trans (by gcongr) (hF _ (hs j) _ (hu j))
  · intro j _
    by_cases hne : (T j).Nonempty
    · exact sparse_linear_vanish (T j) (P j) _ _ _ _
        (fun i hi => ((hmixed j hne).1 i hi).mono (Nat.sub_le _ _))
    change (𝔼 ξ, sparseRe (T j) (unitQ q m z) a ξ * _ ) = 0
    simp [sparseRe, Finset.not_nonempty_iff_eq_empty.mp hne]
  · intro j _ H hH hprev
    by_cases hne : (T j).Nonempty
    · obtain ⟨_,hadd,hsub⟩ := hmixed j hne
      have he := unit_quadratic_le q hm hz (T j) (P j) (hq' j) hG (hu j) a
        (fun i hi => ha i (hs j hi)) a k hk w
        (fun i hi t ht => (hadd i hi t ht).mono (Nat.sub_le _ _))
        (fun i hi t ht h => (hsub i hi t ht h).mono (Nat.sub_le _ _))
        H hH hprev F hf (hF _ (hs j) _ (hu j))
      apply he.trans
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply le_trans (mul_le_of_le_one_left (by positivity) (by norm_num : (1:ℝ)/2 ≤ 1))
      exact add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
        (Finset.card_le_card (unitNearDiffs_mono (hs j) m w))) hf.le) _
    have hzero : band s (levels (uLog₁ m) b G) c j = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp hne
    simp only [hzero, sparseRe, Finset.sum_empty, zero_pow (by decide : 2 ≠ 0),
      zero_mul, Finset.expect_const_zero, zero_add]
    positivity

lemma bandBudget_bound {k N : ℕ} {D F V R : ℝ} (hd : 0 < D)
    (hbig : 32 * N * (k : ℝ)^2 * F^3 ≤ D^3) :
    8 * bandBudget k N D F V R ≤ 16 * D^2 + 32 * k * (V + N * R) := by
  have he : N * (32 * (k : ℝ)^2 * F^3 / D) ≤ D^2 := by
    rw [← mul_div_assoc, div_le_iff₀ hd]
    linarith only [hbig]
  unfold bandBudget
  linarith only [he]

set_option maxHeartbeats 800000 in
theorem unit_moment (q : O →+ Γ) {m : ℕ} (hm : 0 < m)
    {z : O} (hz : z ≠ 0) (s : Finset (ℤ × ℤ))
    (hq : Set.InjOn q (sparseDifferences s (unitFrequency m z)))
    {k N : ℕ} (hk : 0 < k) (hn : 0 < N)
    (ht : Set.InjOn q (shortWindow s (unitFrequency m z) (2*k+2)))
    {G w H : ℝ} (hG : 1 ≤ G) (hGH : G ≤ 3 * H) (hnG : 3 * H < N * G)
    (hw : w ≤ 1) (hgap : (2*k:ℝ) * Real.exp (-G) < w)
    (hx : ∀ u ∈ s, cubicHeight (unitScale m u) ≤ Real.exp H)
    (a : ℤ × ℤ → ℂ) {A : ℝ} (hA : 1 ≤ A) (ha : ∀ u ∈ s, ‖a u‖ ≤ A)
    {D F : ℝ} (hd : 0 < D) (hf : 0 < F) (hsmall : 4*k*F ≤ D)
    (hbig : 32 * N * (k:ℝ)^2 * F^3 ≤ D^3)
    (hF : 144 * k * unitLayerC^2 * G^2 * H * A^4 ≤ F^2) :
    (𝔼 ξ, sparseRe s (unitQ q m z) a ξ ^ (2*k)) ≤
      (16 * D^2 + 32 * k * ((∑ u ∈ s, ‖a u‖^2) +
        N * ((unitNearDiffs m s w).card * F)))^k := by
  have hg := zero_lt_one.trans_le hG
  have hC := unitLayerC_pos
  have hlo (u) (hu : u ∈ s) := (cubicHeight_box (hx u hu)).1.1
  have hF' (t : Finset (ℤ × ℤ)) (hs : t ⊆ s) (e : ℝ)
      (hv : ∀ u ∈ t, uLog₁ m u ∈ Set.Icc e (e+G)) :
      48 * (k:ℝ) * (unitLayerC * G * ((t.card : ℝ) * (A^2)^2)) ≤ F^2 := by
    have hcard := unit_layer_card hm t hG hGH hv (fun i hi => hx i (hs hi))
    apply le_trans _ hF
    calc
      _ ≤ 48 * (k:ℝ) * (unitLayerC * G * ((3 * unitLayerC * G * H) *
          (A^2)^2)) := by gcongr
      _ = _ := by ring
  have hb (c : ℕ) := unit_one_color q hm hz s hq hk c N ht hG hw hgap
    hlo a hA ha hd hf hsmall hF'
  have hu := levels_limit s (uLog₁ m) (b := -2 * H) hg hn (fun i hi => by
    linarith only [(cubicHeight_box (hx i hi)).1.2, hnG])
  have he (ξ : AddChar Γ ℂ) :
      sparseRe s (unitQ q m z) a ξ =
        sparseRe (belowBand s (levels (uLog₁ m) (-2*H) G) 0 N) (unitQ q m z) a ξ +
        sparseRe (belowBand s (levels (uLog₁ m) (-2*H) G) 1 N) (unitQ q m z) a ξ :=
    band_sum_colors s _ hu (fun i => (a i * ξ (unitQ q m z i)).re)
  simp_rw [he]
  have hv : 0 ≤ ∑ u ∈ s, ‖a u‖^2 := by positivity
  have hr : 0 ≤ (unitNearDiffs m s w).card * F := by positivity
  have hp := bandBudget_nonneg (k := k) (N := N) hd hf hv hr
  exact (add_two_moments hk hp _ _ (hb 0) (hb 1)).trans
    (pow_le_pow_left₀ (by positivity) (bandBudget_bound hd hbig) k)

end
end Seven
end

