import Conjectures.Goldbach.LiuPcApowers

-- The exceptional set estimate is LiuPcApowers.
-- The logarithmic comparison follows LiuSmoothAeventual.
private lemma liuTdSmall (C : ℝ) (hc : 0 < C) :
    ∀ᶠ k : ℕ in Filter.atTop,
      2 * C * Real.sqrt k * Real.log k ^ 3 ≤ (k : ℝ) / 16 := by
  have ha := (isLittleO_log_rpow_rpow_atTop ((3:ℕ):ℝ)
    (by norm_num : 0 < (1:ℝ)/2)).bound (show 0 < 1 / (32 * C) by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ha,
    Filter.eventually_ge_atTop 1] with k hlog hk
  have h1 : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  rw [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg (Real.log_nonneg h1) _),
    ← Real.sqrt_eq_rpow, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hlog
  calc
    _ ≤ 2 * C * Real.sqrt k * (1 / (32 * C) * Real.sqrt k) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = (Real.sqrt k)^2 / 16 := by field_simp; ring
    _ = _ := by rw [Real.sq_sqrt (by positivity)]

set_option maxHeartbeats 800000 in
theorem Conjectures.Goldbach.LiuLinkTdensity : (by
  classical
  exact
    let V := fun n : ℕ => ArithmeticFunction.vonMangoldt n
    let R := fun (W : ℝ → ℂ) (X : ℝ) (h : ℕ) => ∑ m ∈ Finset.Icc 1 (h-1), (V m:ℂ)*V (h-m)*W (m/X)*star (W ((h-m:ℕ)/X))
    let w := fun u : ℝ => Real.smoothTransition (6*u-1)*Real.smoothTransition (5-6*u)
    let W := fun u : ℝ => (w u:ℂ)
    let T := fun n : ℕ => ∑ m ∈ Finset.range n, (V (m+2):ℂ)*V m*W ((m+2:ℕ)/(n:ℝ))*star (W (m/(n:ℝ)))
    let Q := fun n : ℕ => ∑ m ∈ Finset.range n, if m.Prime ∧ (m+2).Prime then
      (V (m+2):ℂ)*V m*W ((m+2:ℕ)/(n:ℝ))*star (W (m/(n:ℝ))) else 0
    (∃ M : ℕ, ∀ n : ℕ, M≤n → (n:ℝ)/4 ≤ ‖T n‖) → ∃ M : ℕ, ∀ n : ℕ, M≤n →
     let A := (Finset.range n).filter fun m => n<6*m ∧ 6*m<5*n ∧ m.Prime ∧ (m+2).Prime
     (n:ℝ) ≤ 8*(Real.log ((n:ℝ)+2))^2*A.card) := by
  classical
  intro V R w W T Q hT
  obtain ⟨M,hM⟩ := hT
  obtain ⟨C,hc,hC⟩ := Conjectures.Goldbach.LiuPcApowers
  obtain ⟨K,hK⟩ := Filter.eventually_atTop.1 (liuTdSmall C hc)
  refine ⟨max M (max K 2), ?_⟩
  intro n hn A
  obtain ⟨hm, hk, hn2⟩ := (show M ≤ n ∧ K ≤ n ∧ 2 ≤ n by simpa using hn)
  have hn0 : (0:ℝ) < n := by positivity
  let L := Real.log ((n:ℝ)+2)
  have hl : 0 ≤ L := Real.log_nonneg (by linarith)
  let f := fun m : ℕ => (V (m+2):ℂ)*V m*W ((m+2:ℕ)/(n:ℝ))*star (W (m/(n:ℝ)))
  let S := (Finset.range n).filter fun m => f m ≠ 0
  let B := (Finset.Icc 1 (n+2)).filter fun i => ¬ i.Prime ∧ V i ≠ 0
  have hw (x : ℝ) : ‖W x‖ ≤ 1 := by
    unfold W w
    rw [Complex.norm_real, Real.norm_of_nonneg
      (mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _))]
    exact mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)
  have hs : S ⊆ A ∪ (B ∪ B.image (fun i => i - 2)) := by
    intro m h
    obtain ⟨hr,hf⟩ := Finset.mem_filter.mp h
    have hmn := Finset.mem_range.mp hr
    have hw0 : W (m/(n:ℝ)) ≠ 0 := by
      intro hz
      exact hf (by simp [f,hz])
    have hleft : n < 6*m := by
      by_contra! he
      have he' : 6 * (m:ℝ) ≤ n := by exact_mod_cast he
      have hz : 6 * ((m:ℝ)/n) - 1 ≤ 0 := by
        rw [← mul_div_assoc, sub_nonpos, div_le_iff₀ hn0, one_mul]
        exact he'
      exact hw0 (by simp only [W,w,Real.smoothTransition.zero_of_nonpos hz,zero_mul,
        Complex.ofReal_zero])
    have hright : 6*m < 5*n := by
      by_contra! he
      have he' : 5 * (n:ℝ) ≤ 6 * (m:ℝ) := by exact_mod_cast he
      have hz : 5 - 6 * ((m:ℝ)/n) ≤ 0 := by
        rw [← mul_div_assoc, sub_nonpos, le_div_iff₀ hn0]
        exact he'
      exact hw0 (by simp only [W,w,Real.smoothTransition.zero_of_nonpos hz,mul_zero,
        Complex.ofReal_zero])
    by_cases hp : m.Prime
    · by_cases hq : (m+2).Prime
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hr,hleft,hright,hp,hq⟩)
      · apply Finset.mem_union_right
        apply Finset.mem_union_right
        refine Finset.mem_image.mpr ⟨m+2, Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,hq,?_⟩,by omega⟩
        intro hz
        exact hf (by simp [f,hz])
    · apply Finset.mem_union_right
      apply Finset.mem_union_left
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,hp,?_⟩
      intro hz
      exact hf (by simp [f,hz])
  have hcard : S.card ≤ A.card + (B.card + B.card) :=
    (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_left Finset.card_image_le _)) _))
  have hv (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ n+2) : ‖(V i:ℂ)‖ ≤ L := by
    rw [Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ V i from ArithmeticFunction.vonMangoldt_nonneg)]
    exact ArithmeticFunction.vonMangoldt_le_log.trans
      (Real.log_le_log (by positivity) (by exact_mod_cast hi'))
  have ht : ‖T n‖ ≤ (S.card:ℝ) * L^2 := by
    have he : T n = ∑ m ∈ S, f m := by
      exact (Finset.sum_subset (Finset.filter_subset _ _) (fun i hi h =>
        by_contra fun hne => h (Finset.mem_filter.mpr ⟨hi,hne⟩))).symm
    rw [he]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _m ∈ S, L^2 := by
        refine Finset.sum_le_sum fun m h => ?_
        obtain ⟨hr,hf⟩ := Finset.mem_filter.mp h
        have hmn := Finset.mem_range.mp hr
        have hm0 : 1 ≤ m := by
          by_contra! he
          have hz : m = 0 := by omega
          subst m
          exact hf (by simp [f,V])
        unfold f
        rw [norm_mul,norm_mul,norm_mul,norm_star,sq]
        apply le_trans (mul_le_of_le_one_right (by positivity) (hw _))
        apply le_trans (mul_le_of_le_one_right (by positivity) (hw _))
        exact mul_le_mul (hv _ (by omega) (by omega)) (hv _ hm0 (by omega))
          (norm_nonneg _) hl
      _ = _ := by simp
  have hb : (B.card:ℝ) ≤ C * Real.sqrt ((n:ℝ)+2) * L := by
    simpa only [Nat.cast_add, Nat.cast_ofNat] using hC (n+2) (by omega)
  have he : 2 * (B.card:ℝ) * L^2 ≤ (n:ℝ)/8 := by
    have hh := hK (n+2) (by omega)
    push_cast at hh
    calc
      _ ≤ 2 * (C * Real.sqrt ((n:ℝ)+2) * L) * L^2 := by gcongr
      _ = 2 * C * Real.sqrt ((n:ℝ)+2) * L^3 := by ring
      _ ≤ ((n:ℝ)+2)/16 := hh
      _ ≤ _ := by linarith [show (2:ℝ) ≤ n by exact_mod_cast hn2]
  have hd : (S.card:ℝ) ≤ (A.card:ℝ) + ((B.card:ℝ) + B.card) := by exact_mod_cast hcard
  change (n:ℝ) ≤ 8 * L^2 * A.card
  linarith only [he, (hM n hm).trans ht, mul_le_mul_of_nonneg_right hd (sq_nonneg L)]
