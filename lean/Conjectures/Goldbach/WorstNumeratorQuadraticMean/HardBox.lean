import Conjectures.Goldbach.WorstNumeratorQuadraticMean.Goldbach19.GroupSizes
import Conjectures.Goldbach.WorstNumeratorQuadraticMean.Goldbach19.LabelSieve

/-! # A single hard-cutoff box and its positive collision counts

All observations have the same endpoint `N`. The signed pairing fixes the
row phases before selecting a shape. In any grouping, the product cutoff is
an antitone weight in the short variable, so no twist is needed. -/

namespace Worst23.HardBox

open AddCircle Finset WnqmGoldbach19.Boxes WnqmGoldbach19.Collision

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {N j : ℕ} {Q : Finset ℕ} {θ : ℕ → (AddCircle (1:ℝ))} {V C : ℝ} {s : Shape (4*N) j}

noncomputable def prime (N : ℕ) (x : (AddCircle (1:ℝ))) : ℂ :=
  ∑ n ∈ range N, (ArithmeticFunction.vonMangoldt n : ℂ) * fourier (n : ℤ) x

noncomputable def rowPhase (N : ℕ) (θ : ℕ → (AddCircle (1:ℝ))) (q : ℕ) : ℂ :=
  direction (prime N (θ q))

theorem rowPhase_le (N : ℕ) (θ : ℕ → (AddCircle (1:ℝ))) (q : ℕ) : ‖rowPhase N θ q‖ ≤ 1 := by
  unfold rowPhase
  by_cases h : prime N (θ q) = 0
  · simp [h, direction]
  exact (direction_unit h).le

noncomputable def test (N : ℕ) (Q : Finset ℕ) (θ : ℕ → (AddCircle (1:ℝ))) (n : ℕ) : ℂ :=
  if n < N then ∑ q ∈ Q, rowPhase N θ q * fourier (n : ℤ) (θ q) else 0

theorem evaluate_test (N : ℕ) (Q : Finset ℕ) (θ : ℕ → (AddCircle (1:ℝ))) (f : ℕ → ℝ) :
    evaluate (4*N) (test N Q θ) f =
      ∑ n ∈ range N, (f n : ℂ) * ∑ q ∈ Q, rowPhase N θ q * fourier (n : ℤ) (θ q) := by
  have hsub : range N ⊆ range (4*N) := range_mono (by omega)
  unfold evaluate
  rw [← sum_subset hsub (f := fun n => (f n : ℂ) * test N Q θ n)
    (fun n _ hn => by simp [test, mt mem_range.mpr hn])]
  exact sum_congr rfl fun n hn => by rw [test, ite_eq_left (mem_range.mp hn)]

theorem prime_pair (N : ℕ) (Q : Finset ℕ) (θ : ℕ → (AddCircle (1:ℝ))) :
    evaluate (4*N) (test N Q θ) (fun n => ArithmeticFunction.vonMangoldt n) =
      ((∑ q ∈ Q, ‖prime N (θ q)‖ : ℝ) : ℂ) := by
  rw [evaluate_test, Complex.ofReal_sum]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [← direction_mul, prime, mul_sum]
  exact sum_congr rfl fun n _ => by unfold rowPhase prime; ring

/-- The shape does not depend on the subsequent choice of a group of factors. -/
structure Selected (N : ℕ) (Q : Finset ℕ) (θ : ℕ → (AddCircle (1:ℝ))) (V : ℝ)
    (j : ℕ) (s : Shape (4*N) j) : Prop where
  order : j ∈ Icc 1 40
  rows : Q.Nonempty
  height : 0 < V
  large : (Q.card : ℝ) * V ≤ loss (4*N) * ‖evaluate (4*N) (test N Q θ) (piece (4*N) j s)‖
  upper : length s < N
  restricted : ∀ i : Fin j, ((2^(s.1 i).val : ℕ) : ℝ) ≤
    (⌊Real.sqrt (4*N : ℕ)⌋₊ : ℝ)^(1/16 : ℝ)

theorem select (hN : 4 ≤ N) (hQ : Q.Nonempty) (hV : 0 < V)
    (h : ∀ q ∈ Q, V ≤ ‖prime N (θ q)‖) :
    ∃ j, ∃ s : Shape (4*N) j, Selected N Q θ V j s := by
  have hp : 0 < (Q.card : ℝ) * V := mul_pos (Nat.cast_pos.mpr (card_pos.mpr hQ)) hV
  have ht : (Q.card : ℝ) * V ≤
      ‖evaluate (4*N) (test N Q θ) (fun n => ArithmeticFunction.vonMangoldt n)‖ := by
    rw [prime_pair, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sum_nonneg fun _ _ => norm_nonneg _)]
    simpa only [sum_const, nsmul_eq_mul] using sum_le_sum h
  obtain ⟨j, hj, s, hs⟩ := select_piece (show 16 ≤ 4*N by omega) _ hp ht
  have hz : evaluate (4*N) (test N Q θ) (piece (4*N) j s) ≠ 0 := by
    intro he
    rw [he, norm_zero, mul_zero] at hs
    exact hp.not_ge hs
  rw [evaluate_test] at hz
  obtain ⟨n, hn, hnz⟩ := exists_ne_zero_of_sum_ne_zero hz
  have hw : piece (4*N) j s n ≠ 0 := fun he => hnz (by simp [he])
  exact ⟨j, s, hj, hQ, hV, hs, (piece_support (mem_Icc.mp hj).1 hw).1.trans_lt
    (mem_range.mp hn), restricted_width hw⟩

noncomputable def cut (N m k : ℕ) : ℝ := if k*m < N then 1 else 0

theorem cut_bounds (N m : ℕ) : Antitone (cut N m) ∧
    (∀ k, 0 ≤ cut N m k) ∧ (∀ k, cut N m k ≤ 1) := by
  refine ⟨?_, fun k => by unfold cut; split <;> norm_num,
    fun k => by unfold cut; split <;> norm_num⟩
  intro a b hab
  by_cases h : b*m < N
  · simp [cut, h, (Nat.mul_le_mul_right m hab).trans_lt h]
  simp only [cut, ite_eq_right h]
  split <;> norm_num

/-- Reindex a Dirichlet convolution by a rectangle containing all contributing
pairs. The truncation is kept on the product, including the excluded endpoint. -/
theorem convolution (N : ℕ) (S E : Finset ℕ) (f g : ArithmeticFunction ℝ) (w : ℕ → ℂ)
    (hs : ∀ k ∈ S, 0 < k) (he : ∀ m ∈ E, 0 < m)
    (hsub : ∀ k m, k*m < N → f k ≠ 0 → g m ≠ 0 → k ∈ S ∧ m ∈ E) :
    (∑ n ∈ range N, (((f*g) n : ℝ) : ℂ) * w n) =
      ∑ m ∈ E, (g m : ℂ) * ∑ k ∈ S, (cut N m k : ℂ) * ((f k : ℂ) * w (k*m)) := by
  let R := S ×ˢ E
  let P (p : ℕ × ℕ) := p.1 * p.2
  let F (p : ℕ × ℕ) := ((f p.1 * g p.2 : ℝ) : ℂ) * w (P p)
  calc
    _ = ∑ n ∈ range N, ∑ p ∈ R with P p = n, F p := by
      refine sum_congr rfl fun n hn => ?_
      rw [ArithmeticFunction.mul_apply, Complex.ofReal_sum, sum_mul]
      trans ∑ p ∈ n.divisorsAntidiagonal, F p
      · refine sum_congr rfl fun p hp => ?_
        have hpn : P p = n := (Nat.mem_divisorsAntidiagonal.mp hp).1
        simp only [F, hpn]
      symm
      apply sum_subset
      · intro p hp
        obtain ⟨hpR, hpn⟩ := mem_filter.mp hp
        obtain ⟨hk, hm⟩ := mem_product.mp hpR
        have hpos : 0 < P p := Nat.mul_pos (hs _ hk) (he _ hm)
        exact Nat.mem_divisorsAntidiagonal.mpr ⟨hpn, hpn ▸ hpos.ne'⟩
      · intro p hp hmiss
        by_cases hf : f p.1 = 0
        · simp [F, hf]
        by_cases hg : g p.2 = 0
        · simp [F, hg]
        have hpn := (Nat.mem_divisorsAntidiagonal.mp hp).1
        have hR := hsub _ _ (hpn.trans_lt (mem_range.mp hn)) hf hg
        exact (hmiss (mem_filter.mpr ⟨mem_product.mpr hR, hpn⟩)).elim
    _ = ∑ p ∈ R with P p ∈ range N, F p := sum_fiberwise_eq_sum_filter R (range N) P F
    _ = _ := by
      rw [sum_filter, sum_product_right]
      refine sum_congr rfl fun m _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      simp only [P, F, mem_range, cut, Complex.ofReal_mul]
      split <;> simp
      ring

theorem hard_rectangle (Q : Finset ℕ) (θ : ℕ → (AddCircle (1:ℝ))) (s : Shape (4*N) j)
    (A : Finset (Part j)) (hj : j ∈ Icc 1 40) :
    evaluate (4*N) (test N Q θ) (piece (4*N) j s) =
      weighted Q (groupShort N s A) (Icc 1 (groupEnd N s A)) θ (rowPhase N θ)
        (fun k => (side s A k : ℂ)) (fun m => (side s Aᶜ m : ℂ)) (cut N) := by
  have hs (k : ℕ) (hk : k ∈ groupShort N s A) : 0 < k :=
    (mass_pos s A).trans_le (mem_Icc.mp hk).1
  have hsub (k m : ℕ) (hkm : k*m < N) (hf : side s A k ≠ 0) (hg : side s Aᶜ m ≠ 0) :
      k ∈ groupShort N s A ∧ m ∈ Icc 1 (groupEnd N s A) := by
    obtain ⟨hk, hk'⟩ := side_support s A hj hf
    obtain ⟨hm, hm'⟩ := side_support s Aᶜ hj hg
    have hm0 := (mass_pos s Aᶜ).trans_le hm
    have hy : k*m ≤ 4*N := by omega
    have hmx : m ≤ 4*N / mass s A := by
      rw [Nat.le_div_iff_mul_le (mass_pos s A), Nat.mul_comm m]
      exact (Nat.mul_le_mul_right m hk).trans hy
    exact ⟨mem_Icc.mpr ⟨hk, le_min ((Nat.le_mul_of_pos_right k hm0).trans hy) hk'⟩,
      mem_Icc.mpr ⟨hm0, le_min hmx hm'⟩⟩
  rw [evaluate_test, side_split s A]
  apply (convolution _ _ _ _ _ _ hs (fun _ h => (mem_Icc.mp h).1) hsub).trans
  unfold weighted
  refine sum_congr rfl fun m _ => ?_
  congr 1
  refine sum_congr rfl fun k _ => ?_
  congr 1
  rw [mul_sum, phase]
  refine sum_congr rfl fun q _ => ?_
  have hphase : fourier ((k*m : ℕ) : ℤ) (θ q) = fourier (m : ℤ) (k • θ q) := by
    rw [fourier_apply, fourier_apply, Nat.mul_comm k m, natCast_zsmul, natCast_zsmul, mul_smul]
  rw [hphase]
  ring

/-- The same ordered pairs for the cell argument and the orbit-pair estimate. -/
theorem closePairs_eq_relations (Q S : Finset ℕ) (θ : ℕ → (AddCircle (1:ℝ))) (B : ℝ) :
    closePairs (Q ×ˢ S) (fun p => p.2 • θ p.1) B =
      ∑ q ∈ Q, ∑ r ∈ Q, ((relations S (θ q) (θ r) B).card : ℝ) :=
  relation_sum Q S θ B

/-- Explicit version of (6) for an arbitrary rectangle. The short labels
and all the rows in the count are the original ones, including the diagonal. -/
theorem cut_energy {S : Finset ℕ} {B d : ℕ} {ρ a : ℕ → ℂ} (b : ℕ → ℂ)
    (hB : 1 ≤ B) (hρ : ∀ i ∈ Q, ‖ρ i‖ ≤ 1) (ha : ∀ k ∈ S, ‖a k‖ ≤ C)
    (hb : ∀ m ∈ Icc 1 B, ‖b m‖ ≤ C) (hs : ∀ k ∈ S, k < 2^d) :
    ‖weighted Q S (Icc 1 B) θ ρ a b (cut N)‖^2 ≤
      32 * (C^2 * ((d : ℝ) + 1))^2 * (B : ℝ)^2 *
        closePairs (Q ×ˢ S) (fun p => p.2 • θ p.1) B := by
  have hm (m : ℕ) (h : m ∈ Icc 1 B) : (m : ℝ) ≤ B := by
    exact_mod_cast (mem_Icc.mp h).2
  have hs' (k : ℕ) (h : k ∈ S) : 0 ≤ k ∧ k < 0 + 2^d :=
    ⟨Nat.zero_le _, by simpa only [zero_add] using hs k h⟩
  have hw (m : ℕ) : AntitoneOn (cut N m) (S : Set ℕ) ∧
      (∀ k ∈ S, 0 ≤ cut N m k) ∧ (∀ k ∈ S, cut N m k ≤ 1) := by
    obtain ⟨h1,h2,h3⟩ := cut_bounds N m
    exact ⟨h1.antitoneOn _, fun k _ => h2 k, fun k _ => h3 k⟩
  have hE : (∑ m ∈ Icc 1 B, ‖b m‖^2) ≤ (B : ℝ)*C^2 := by
    apply (sum_le_sum (s := Icc 1 B) fun m h =>
      pow_le_pow_left₀ (norm_nonneg _) (hb m h) 2).trans_eq
    simp only [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
  have h := weighted_energy θ b (show 1 ≤ (B : ℝ) by exact_mod_cast hB) hρ ha hm hs' hw
  rw [charge_sum] at h
  rw [closePairs_eq_relations]
  apply h.trans
  apply (mul_le_mul_of_nonneg_right hE (by positivity)).trans_eq
  ring

theorem Selected.limits (h : Selected N Q θ V j s) (A : Finset (Part j)) :
    mass s Aᶜ ≤ groupEnd N s A ∧ groupEnd N s A ≤ 2^80 * mass s Aᶜ ∧
    groupEnd N s A * mass s A ≤ 4*N := by
  have hL := h.upper
  have hl : length s < 4*N := by omega
  refine ⟨le_min ((Nat.le_div_iff_mul_le (mass_pos s A)).mpr ?_)
    (Nat.le_mul_of_pos_left _ (by positivity)), min_le_right _ _, (group_limits A hl).2.2.1⟩
  rw [Nat.mul_comm, mass_split]
  exact hl.le

/-- The finite bound, before absorbing the coefficient and logarithmic losses. -/
theorem Selected.grouped_energy (h : Selected N Q θ V j s)
    (hc : ∀ E : Finset (Part j), ∀ k ≤ 4*N, |side s E k| ≤ C) (A : Finset (Part j)) :
    ((Q.card : ℝ) * V)^2 ≤
      32 * (loss (4*N) * (C^2 * ((depth (4*N) : ℝ) + 1)))^2 *
        (groupEnd N s A : ℝ)^2 *
        closePairs (Q ×ˢ groupShort N s A) (fun p => p.2 • θ p.1) (groupEnd N s A) := by
  have hL := h.upper
  obtain ⟨hz,hz',_,_⟩ := group_limits A (show length s < 4*N by omega)
  have ha (k : ℕ) (hk : k ∈ groupShort N s A) : ‖(side s A k : ℂ)‖ ≤ C := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hc A k ((mem_Icc.mp hk).2.trans (min_le_left _ _))
  have hb (m : ℕ) (hm : m ∈ Icc 1 (groupEnd N s A)) : ‖(side s Aᶜ m : ℂ)‖ ≤ C := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hc Aᶜ m ((mem_Icc.mp hm).2.trans hz')
  have hd (k : ℕ) (hk : k ∈ groupShort N s A) : k < 2^depth (4*N) :=
    lt_of_le_of_lt ((mem_Icc.mp hk).2.trans (min_le_left _ _))
      (Nat.lt_pow_succ_log_self (by decide) _)
  have hh := cut_energy (N := N) (θ := θ) (Q := Q) (fun m => (side s Aᶜ m : ℂ))
    hz (fun i _ => rowPhase_le N θ i) ha hb hd
  apply (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) h.height.le) h.large 2).trans
  rw [mul_pow, hard_rectangle Q θ s A h.order]
  apply (mul_le_mul_of_nonneg_left hh (sq_nonneg (loss (4*N)))).trans_eq
  ring

/-- Real dimensions for the orbit bound, using the lower short length in
the constraint on the product and the upper one in the label bound. -/
theorem Selected.dimensions (h : Selected N Q θ V j s) (A : Finset (Part j)) :
    1 ≤ (mass s A : ℝ) ∧ (mass s A : ℝ) ≤ groupHeight s A ∧
    1 ≤ (groupEnd N s A : ℝ) ∧ (mass s A : ℝ) * groupEnd N s A ≤ 4*(N : ℝ) ∧
    ∀ k ∈ groupShort N s A, 0 < k ∧ (k : ℝ) ≤ groupHeight s A := by
  obtain ⟨hb, _, hm⟩ := h.limits A
  rw [Nat.mul_comm] at hm
  refine ⟨by exact_mod_cast mass_pos s A, le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num),
    by exact_mod_cast (mass_pos s Aᶜ).trans_le hb, by exact_mod_cast hm, ?_⟩
  intro k hk
  obtain ⟨hlo, hhi⟩ := mem_Icc.mp hk
  refine ⟨(mass_pos s A).trans_le hlo, ?_⟩
  unfold groupHeight
  exact_mod_cast hhi.trans (min_le_right _ _)

theorem Selected.closePairs_pos (h : Selected N Q θ V j s) (A : Finset (Part j)) :
    0 < closePairs (Q ×ˢ groupShort N s A) (fun p => p.2 • θ p.1) (groupEnd N s A) := by
  obtain ⟨q, hq⟩ := h.rows
  have hA := (Nat.le_mul_of_pos_right (mass s A) (mass_pos s Aᶜ)).trans_eq (mass_split s A)
  have hL := h.upper
  have hk : mass s A ∈ groupShort N s A :=
    mem_Icc.mpr ⟨le_rfl, le_min (by omega) (Nat.le_mul_of_pos_left _ (by positivity))⟩
  have hp : (q, mass s A) ∈ Q ×ˢ groupShort N s A := mem_product.mpr ⟨hq, hk⟩
  unfold closePairs
  refine sum_pos' (fun _ _ => Nat.cast_nonneg _) ⟨_, hp, Nat.cast_pos.mpr (card_pos.mpr ?_)⟩
  refine ⟨_, mem_filter.mpr ⟨hp, ?_⟩⟩
  rw [sub_self, norm_zero]
  positivity

private theorem piece_sum_sq (hj : j ∈ Icc 1 40)
    (hc : ∀ E : Finset (Part j), ∀ k ≤ 4*N, |side s E k| ≤ C) :
    (∑ n ∈ range N, ‖(piece (4*N) j s n : ℂ)‖^2) ≤ 2^80 * (length s : ℝ) * C^2 := by
  let S := (range N).filter fun k => k < 2^80 * length s
  have hcard : (S.card : ℝ) ≤ 2^80 * (length s : ℝ) := by
    have hi : S ⊆ range (2^80 * length s) := fun _ hk => mem_range.mpr (mem_filter.mp hk).2
    exact_mod_cast (card_le_card hi).trans_eq (card_range _)
  have hz (k : ℕ) (hk : k ∈ range N) (he : k ∉ S) : ‖(piece (4*N) j s k : ℂ)‖^2 = 0 := by
    have hzero : piece (4*N) j s k = 0 := by
      by_contra hn
      have ho := mem_Icc.mp hj
      apply he
      apply mem_filter.mpr
      refine ⟨hk, (piece_support ho.1 hn).2.trans_le ?_⟩
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
    simp [hzero]
  rw [← sum_subset (show S ⊆ range N from filter_subset _ _) hz]
  apply le_trans _ (mul_le_mul_of_nonneg_right hcard (sq_nonneg C))
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun k hk => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  have hkN := mem_range.mp (mem_filter.mp hk).1
  rw [Complex.norm_real, Real.norm_eq_abs, piece_eq_prod]
  simpa only [side, mem_univ, ite_true] using hc univ k (by omega)

/-- Spacing is used only for the length bound. With `Z` comparable to `N`,
this yields the upper bound on the length deficit in section 2. -/
theorem Selected.length_energy (h : Selected N Q θ V j s)
    (hc : ∀ E : Finset (Part j), ∀ k ≤ 4*N, |side s E k| ≤ C) {Z : ℝ}
    (hZ : (N : ℝ) ≤ Z) (hsep : ∀ q ∈ Q, ∀ r ∈ Q, q ≠ r → 1/(8*Z) < ‖θ q - θ r‖) :
    (Q.card : ℝ) * V^2 ≤ 32 * 2^80 * (loss (4*N) * C)^2 * Z * (length s : ℝ) := by
  have hN : 1 ≤ N := Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt h.upper)
  have hz : 1 ≤ Z := (show 1 ≤ (N : ℝ) by exact_mod_cast hN).trans hZ
  have hcount : closePairs Q θ Z ≤ (Q.card : ℝ) := by
    calc
      _ ≤ ∑ _q ∈ Q, (1 : ℝ) := by
        refine sum_le_sum fun q hq => ?_
        have hsub : (Q.filter fun r => ‖θ q - θ r‖ ≤ 1/(8*Z)) ⊆ {q} := by
          intro r hr
          obtain ⟨hr, he⟩ := mem_filter.mp hr
          exact mem_singleton.mpr (by_contra fun hn => (hsep q hq r hr (Ne.symm hn)).not_ge he)
        exact_mod_cast (card_le_card hsub).trans_eq (card_singleton q)
      _ = _ := by simp
  have hm (n : ℕ) (hn : n ∈ range N) : (n : ℝ) ≤ Z :=
    (Nat.cast_le.mpr (mem_range.mp hn).le).trans hZ
  have hh := signed_collision Q θ (rowPhase N θ) (range N)
    (fun n => (piece (4*N) j s n : ℂ)) hz (fun q _ => rowPhase_le N θ q) hm
  have hz' := zero_lt_one.trans_le hz
  have hh' := hh.trans (mul_le_mul (piece_sum_sq h.order hc)
    (mul_le_mul_of_nonneg_left hcount (by positivity)) (by positivity) (by positivity))
  have hQ : 0 < (Q.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr h.rows)
  apply le_of_mul_le_mul_left _ hQ
  rw [← mul_assoc, ← sq, ← mul_pow]
  apply (pow_le_pow_left₀ (mul_nonneg hQ.le h.height.le) h.large 2).trans
  rw [mul_pow, evaluate_test]
  apply (mul_le_mul_of_nonneg_left hh' (sq_nonneg (loss (4*N)))).trans_eq
  ring

set_option maxRecDepth 4096 in
/-- A common coefficient bound and loss budget for every admissible shape. -/
theorem subpower {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∃ C : ℝ, 1 ≤ C ∧
      (∀ j ∈ Icc 1 40, ∀ s : Shape (4*N) j, ∀ A : Finset (Part j),
        ∀ k ≤ 4*N, |side s A k| ≤ C) ∧
      32 * 2^80 * (loss (4*N) * C)^2 ≤ (N : ℝ)^ε ∧
      32 * (loss (4*N) * (C^2 * ((depth (4*N) : ℝ) + 1)))^2 ≤ (N : ℝ)^ε := by
  obtain ⟨D, hD, hside⟩ := side_bound (show 0 < ε/2/16 by positivity)
  obtain ⟨N₀, h₀⟩ := flat_budget (show 0 < ε/2 by positivity)
    (show 0 < (D+1)^2 by positivity) (show (0 : ℝ) < 2^44 by positivity)
  refine ⟨max 1 N₀, ?_⟩
  intro N hN
  have hy : 0 < 4*N := by omega
  have hy' : 1 ≤ (↑(4*N : ℕ) : ℝ) := by exact_mod_cast hy
  let C := (D+1) * (↑(4*N : ℕ) : ℝ)^(ε/2/16)
  have hC : 1 ≤ C := one_le_mul_of_one_le_of_one_le (by linarith)
    (Real.one_le_rpow hy' (by positivity))
  refine ⟨C, hC, ?_, ?_⟩
  · intro j hj s A k hk
    exact (hside _ _ s A hj k hk).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right one_pos.le) (by positivity))
  have hd := depth_ge (4*N)
  have hl := loss_pos (4*N)
  have hlog : 1 ≤ logCost (4*N) :=
    le_add_of_nonneg_right (Real.log_nonneg (by linarith only [hy'] : (1 : ℝ) ≤ 2*↑(4*N : ℕ)))
  have hdepth : (depth (4*N) : ℝ) + 1 ≤ 2 * logCost (4*N) * (depth (4*N) : ℝ) := by
    linarith only [hd, mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg (depth (4*N)))]
  have hbudget : loss (4*N) * (C^2 * ((depth (4*N) : ℝ) + 1)) * 2^43 ≤ (N : ℝ)^(ε/2) := by
    unfold C
    rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg _),
      show ε/2/16 * (↑(2 : ℕ) : ℝ) = ε/2/8 by push_cast; ring]
    refine le_trans ?_ (h₀ N (by omega))
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hdepth (by positivity : 0 ≤ (D+1)^2 * (↑(4*N : ℕ) : ℝ)^(ε/2/8)))
        hl.le) (by positivity : (0 : ℝ) ≤ 2^43)).trans_eq
    ring
  have hsq := pow_le_pow_left₀ (by positivity) hbudget 2
  rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg _),
    show ε/2 * (↑(2 : ℕ) : ℝ) = ε by push_cast; ring, mul_comm _ (((2 : ℝ)^43)^2)] at hsq
  have hsmall : C ≤ C^2 * ((depth (4*N) : ℝ) + 1) := by
    rw [sq]
    exact (le_mul_of_one_le_right (zero_le_one.trans hC) hC).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_left (Nat.cast_nonneg _)))
  constructor
  · exact le_trans (mul_le_mul (by norm_num : (32 : ℝ)*2^80 ≤ (2^43)^2)
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hsmall hl.le) 2)
        (sq_nonneg _) (by positivity)) hsq
  exact le_trans (mul_le_mul_of_nonneg_right (by norm_num : (32 : ℝ) ≤ (2^43)^2)
    (sq_nonneg _)) hsq

/-- The hard-cutoff front end of (6). One selection works simultaneously
for all groupings, and the spacing hypothesis is only needed for length. -/
theorem hard_box {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ (Q : Finset ℕ) (θ : ℕ → (AddCircle (1:ℝ))) (V : ℝ),
      Q.Nonempty → 0 < V → (∀ q ∈ Q, V ≤ ‖∑ n ∈ range N,
        (ArithmeticFunction.vonMangoldt n : ℂ) * fourier (n : ℤ) (θ q)‖) →
      ∃ j, ∃ s : Shape (4*N) j, Selected N Q θ V j s ∧
        (∀ Z : ℝ, (N : ℝ) ≤ Z → (∀ q ∈ Q, ∀ r ∈ Q, q ≠ r → 1/(8*Z) < ‖θ q - θ r‖) →
          (Q.card : ℝ) * V^2 ≤ (N : ℝ)^ε * Z * (length s : ℝ)) ∧
        ∀ A : Finset (Part j), ((Q.card : ℝ) * V)^2 ≤
          (N : ℝ)^ε * (groupEnd N s A : ℝ)^2 *
            closePairs (Q ×ˢ groupShort N s A) (fun p => p.2 • θ p.1) (groupEnd N s A) := by
  obtain ⟨N₀, h₀⟩ := subpower hε
  refine ⟨max 4 N₀, ?_⟩
  intro N hN Q θ V hQ hV hh
  obtain ⟨j, s, h⟩ := select (N := N) (θ := θ) (by omega) hQ hV hh
  obtain ⟨C, _, hc, hl, hg⟩ := h₀ N (by omega)
  have hs := hc j h.order s
  refine ⟨j, s, h, ?_, ?_⟩
  · intro Z hZ hsep
    exact (h.length_energy hs hZ hsep).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hl ((Nat.cast_nonneg _).trans hZ)) (Nat.cast_nonneg _))
  intro A
  apply (h.grouped_energy hs A).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hg (sq_nonneg _))
    (sum_nonneg fun _ _ => Nat.cast_nonneg _)


end Worst23.HardBox
