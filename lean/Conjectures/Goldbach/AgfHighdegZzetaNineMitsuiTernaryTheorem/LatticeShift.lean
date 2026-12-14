import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.LatticePlan
import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.WeightSupport
import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.WeightRegular

/- Lattice translation estimate for a family of dilates. The cutoff
radius for the inner cube is the square root of the natural length.
On its complement the relative displacement is small. -/
open NumberField Finset
open scoped Classical
noncomputable section
namespace CMGoldNine

variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]

omit [IsTotallyComplex K] in
private lemma count_cube (K : Type) [Field K] [NumberField K] {R : ℝ} (hR : 1 ≤ R) :
    ((cube K ⌈R⌉₊).card : ℝ) ≤ (5 * R) ^ deg K := by
  rw [card_cube]
  push_cast
  exact pow_le_pow_left₀ (by positivity) (by linarith [Nat.ceil_lt_add_one (show 0 ≤ R by linarith)])
    (deg K)

private lemma shift_large (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {ψ : Arch K → ℂ} {L : ℝ}, GoodMode ψ L →
      ∀ {a t y : 𝓞 K} {r H S : ℝ}, 0 < r → 1 ≤ H → 1 ≤ S →
        (∀ v, r ≤ ‖emb a v‖) → ht t ≤ H*r → S ≤ ht y →
      ∀ M : ℕ, 1 ≤ M →
        ‖smWeight ψ M (a*y+t) - smWeight ψ M (a*y)‖ ≤ A * L * H / S := by
  obtain ⟨B,hB,hb⟩ := smWeight_lipschitz K
  have hg := one_le_geoConst K
  have hg0 := geoConst_pos K
  refine ⟨B * geoConst K ^ 4, one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ hg), ?_⟩
  intro ψ L hψ a t y r H S hr hH hS ha ht0 hy M hM
  have hB0 := zero_lt_one.trans_le hB
  have hL0 := zero_lt_one.trans_le hψ.one_le
  have hH0 := zero_lt_one.trans_le hH
  have hS0 := zero_lt_one.trans_le hS
  have hlow : r*S ≤ (geoConst K)^3 * ‖emb (a*y)‖ := by
    calc
      r*S ≤ r*ht y := mul_le_mul_of_nonneg_left hy hr.le
      _ ≤ _ := ht_mul_inverse hr.le ha
      _ ≤ (geoConst K)^2 * (geoConst K * ‖emb (a*y)‖) :=
        mul_le_mul_of_nonneg_left (ht_le_norm_emb _) (sq_nonneg _)
      _ = _ := by ring
  have hpos : 0 < ‖emb (a*y)‖ := pos_of_mul_pos_right
    ((mul_pos hr hS0).trans_le hlow) (by positivity)
  have hxy : a*y ≠ 0 := by intro he; rw [he, emb_zero, norm_zero] at hpos; exact lt_irrefl _ hpos
  rw [norm_sub_rev]
  refine (hb hψ M hM (a*y) (a*y+t) hxy).trans ?_
  rw [show a*y - (a*y+t) = -t by ring, div_le_div_iff₀ hpos hS0]
  have hu : ‖emb (-t)‖ ≤ geoConst K * (H*r) := by
    refine (norm_emb_le _).trans ?_
    rw [ht_neg]
    exact mul_le_mul_of_nonneg_left ht0 hg0.le
  calc
    _ ≤ B * L * (geoConst K * (H*r)) * S := by gcongr
    _ = B * L * geoConst K * H * (r*S) := by ring
    _ ≤ B * L * geoConst K * H * ((geoConst K)^3 * ‖emb (a*y)‖) := by gcongr
    _ = _ := by ring

omit [IsTotallyComplex K] in
private lemma grid_sum_bound (K : Type) [Field K] [NumberField K]
    (f : 𝓞 K → ℝ) {S B C H : ℝ} (hS : 1 ≤ S) (hB : 0 ≤ B) (hC : 1 ≤ C) (hH : 1 ≤ H)
    (hSupp : ∀ y, f y ≠ 0 → ht y ≤ C * H * S^2)
    (hTiny : ∀ y, f y ≤ 2)
    (hBig : ∀ y, S ≤ ht y → f y ≤ B) :
    (∑ᶠ y, f y) ≤ 2 * (5*S) ^ deg K + (5 * (C*H*S^2)) ^ deg K * B := by
  let R := C*H*S^2
  let s := cube K ⌈S⌉₊
  let t := cube K ⌈R⌉₊
  have hR : 1 ≤ R := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hC hH) (one_le_pow₀ hS)
  have hs : Function.support f ⊆ (t : Set (𝓞 K)) := by
    intro y hy
    exact mem_cube.mpr ((hSupp y hy).trans (Nat.le_ceil R))
  rw [finsum_eq_sum_of_support_subset _ hs]
  have hh (y : 𝓞 K) : f y ≤ (if y ∈ s then (2:ℝ) else 0) + B := by
    split_ifs with hy
    · exact (hTiny y).trans (le_add_of_nonneg_right hB)
    · rw [zero_add]
      exact hBig y (le_of_not_ge (fun hl => hy (mem_cube.mpr (hl.trans (Nat.le_ceil S)))))
  refine (sum_le_sum (fun y _ => hh y)).trans ?_
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  apply add_le_add
  · rw [mul_comm]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (count_cube K hS)) (by norm_num)
    exact Nat.cast_le.mpr (card_le_card (fun _ h => (mem_filter.mp h).2))
  · exact mul_le_mul_of_nonneg_right (count_cube K hR) hB


private lemma grid_arith {n : ℕ} (hn : 1 ≤ n)
    {S A C L H : ℝ} (hS : 1 ≤ S) (hL : 1 ≤ L) (hH : 1 ≤ H) :
    2 * (5*S) ^ n + (5 * (C*H*S^2)) ^ n * (A*L*H/S) ≤
    (2 * 5^n + (5*C)^n * A) * L * H^(n+1) * (S^(2*n) / S) := by
  have hs := zero_lt_one.trans_le hS
  have hh : 1 ≤ L * H^(n+1) :=
    one_le_mul_of_one_le_of_one_le hL (one_le_pow₀ hH)
  have hi : S ^ n * S ≤ S ^ (2*n) := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ hS (by omega)
  rw [add_mul, add_mul, add_mul]
  apply add_le_add
  · calc
      _ = (2 * 5^n) * S^n := by rw [mul_pow]; ring
      _ ≤ (2 * 5^n) * (S^(2*n) / S) :=
        mul_le_mul_of_nonneg_left ((le_div_iff₀ hs).mpr hi) (by positivity)
      _ ≤ (2 * 5^n) * (S^(2*n) / S) * (L * H^(n+1)) :=
        le_mul_of_one_le_right (by positivity) hh
      _ = _ := by ring
  · exact le_of_eq (by simp only [mul_pow, pow_mul, pow_succ]; ring)


/-- The inner cube can be discarded at the cost of a power of the volume.
The complement admits a relative displacement estimate of the same strength. -/
theorem grid_bound (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] :
    ∃ δ C : ℝ, ∃ k : ℕ, 0 < δ ∧ δ ≤ 1/2 ∧ 1 ≤ C ∧ 1 ≤ k ∧ GridBound K δ C k := by
  obtain ⟨A,hA,hlarge⟩ := shift_large K
  obtain ⟨C,hC,hsupp⟩ := smWeight_support K
  have hn := deg_pos K
  have hn' : 0 < (deg K : ℝ) := Nat.cast_pos.mpr hn
  let δ : ℝ := 1 / ((2 * deg K : ℕ) : ℝ)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ ≤ 1/2 := one_div_le_one_div_of_le (by norm_num)
    (by exact_mod_cast (show 2 ≤ 2 * deg K by omega))
  have hA0 := zero_lt_one.trans_le hA
  have hC0 := zero_lt_one.trans_le hC
  refine ⟨δ, 2 * 5 ^ deg K + (5*C)^deg K * A, deg K + 1, hδ, hδ', ?_, by omega, ?_⟩
  · exact (one_le_mul_of_one_le_of_one_le (by norm_num : (1:ℝ) ≤ 2)
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 5))).trans (le_add_of_nonneg_right (by positivity))
  intro ψ L hψ a t r H hr hH ha ht0 N hN
  have hL0 := zero_lt_one.trans_le hψ.one_le
  have hH0 := zero_lt_one.trans_le hH
  have hN' : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hN0 := zero_lt_one.trans_le hN'
  have han : 0 < nrm a := Nat.cast_pos.mp
    ((pow_pos hr (deg K)).trans_le (nrm_lower_of_le_emb hr.le (fun v => (ha v).1)))
  let S := (N:ℝ)^δ
  have hS : 1 ≤ S := Real.one_le_rpow hN' hδ.le
  have hS0 := zero_lt_one.trans_le hS
  have hs2 : S^2 = (N:ℝ)^(1/(deg K:ℝ)) := by
    unfold S δ
    rw [← Real.rpow_mul_natCast hN0.le]
    congr 1
    push_cast
    field_simp
  have hsN : S^(2*deg K) = (N:ℝ) := by
    rw [pow_mul, hs2, one_div, Real.rpow_inv_natCast_pow hN0.le hn.ne']
  let f := fun y : 𝓞 K => ‖smWeight ψ (nrm a*N) (a*y+t) - smWeight ψ (nrm a*N) (a*y)‖
  have hsupp' (y : 𝓞 K) (hy : f y ≠ 0) : ht y ≤ C * H * S^2 := by
    rw [hs2]
    by_cases h : smWeight ψ (nrm a*N) (a*y+t) = 0
    · apply hsupp (t := 0) (ψ := ψ) hr hH ha (by rw [ht_zero]; positivity) hN
      rw [add_zero]
      exact fun h' => hy (by simp [f,h,h'])
    exact hsupp hr hH ha ht0 hN h
  have htiny (y : 𝓞 K) : f y ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    linarith only [norm_smWeight_le_one hψ (nrm a*N) (a*y+t),
      norm_smWeight_le_one hψ (nrm a*N) (a*y)]
  have hbig (y : 𝓞 K) (hy : S ≤ ht y) : f y ≤ A*L*H/S :=
    hlarge hψ hr hH hS (fun v => (ha v).1) ht0 hy _ (Nat.mul_pos han hN)
  refine (grid_sum_bound K f hS (by positivity : 0 ≤ A*L*H/S) hC hH hsupp' htiny hbig).trans ?_
  have har := grid_arith (A := A) (C := C) hn hS hψ.one_le hH
  rw [hsN] at har
  rw [Real.rpow_sub hN0, Real.rpow_one]
  exact har

end CMGoldNine
end
