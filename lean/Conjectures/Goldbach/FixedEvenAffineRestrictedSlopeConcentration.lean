import Mathlib

namespace Slope

lemma pair {p m : ℕ} (hp : 0 < p) (hm : m ≤ p) (q : ℕ) (V : ℕ → ℕ → ℝ) :
    let T := Finset.univ.filter (fun x : Fin 4 → Fin p => (x 0).val < m ∧ (x 2).val < m)
    (∑ x ∈ T, V (((x 0).val*q + (x 1).val) % p) (((x 2).val*q + (x 3).val) % p)) =
      (m:ℝ)^2 * ∑ r ∈ Finset.range p, ∑ s ∈ Finset.range p, V r s := by
  intro T
  haveI : NeZero p := ⟨hp.ne'⟩
  let d (a : ℕ) : Fin p := ⟨a*q % p, Nat.mod_lt _ hp⟩
  let enc (x : Fin 4 → Fin p) (hx : x ∈ T) : Fin m × Fin m × Fin p × Fin p :=
    (⟨(x 0).val, (Finset.mem_filter.mp hx).2.1⟩,
     ⟨(x 2).val, (Finset.mem_filter.mp hx).2.2⟩,
     d (x 0).val + x 1, d (x 2).val + x 3)
  let dec (y : Fin m × Fin m × Fin p × Fin p) : Fin 4 → Fin p :=
    ![Fin.castLE hm y.1, y.2.2.1 - d y.1.val, Fin.castLE hm y.2.1, y.2.2.2 - d y.2.1.val]
  calc
    _ = ∑ y : Fin m × Fin m × Fin p × Fin p, V y.2.2.1.val y.2.2.2.val := by
      refine Finset.sum_bij' enc (fun y _ => dec y) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_ ?_
      · intro y _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.1.isLt, y.2.1.isLt⟩
      · intro x hx
        funext i
        fin_cases i
        · rfl
        · exact add_sub_cancel_left (d (x 0).val) (x 1)
        · rfl
        · exact add_sub_cancel_left (d (x 2).val) (x 3)
      · intro y hy
        refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
        · exact add_sub_cancel (d y.1.val) y.2.2.1
        · exact add_sub_cancel (d y.2.1.val) y.2.2.2
      · intro x hx
        simp only [enc, Fin.val_add, d, Nat.mod_add_mod]
    _ = _ := by
      simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Fin.sum_univ_eq_sum_range, pow_two, mul_assoc]

end Slope

namespace Slope

lemma cut {Q p : ℕ} {σ D : ℝ} (hQ : 1 ≤ Q) (hp : 2*Q ≤ p) (hs : 0 < σ) (hu : σ < 1/2) :
    let m := Nat.floor ((p : ℝ) * Real.rpow Q (-1/2+σ))
    0 < m ∧ m ≤ p ∧
    ((p:ℝ)^4 * (D^2/Q)) / ((m:ℝ)^2 * (p:ℝ)^2) ≤ 4*D^2*Real.rpow Q (-2*σ) := by
  have hq : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hq0 : (0 : ℝ) < Q := by linarith
  have hpp : 2 * (Q : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  let r := (Q : ℝ) ^ (-1/2+σ)
  let m := Nat.floor ((p : ℝ) * r)
  have hr : (Q : ℝ)⁻¹ ≤ r := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hq (by linarith)
  have hx : 2 ≤ (p : ℝ) * r := by
    calc
      2 ≤ (p : ℝ) * (Q : ℝ)⁻¹ := by rw [← div_eq_mul_inv]; exact (le_div_iff₀ hq0).2 hpp
      _ ≤ _ := mul_le_mul_of_nonneg_left hr hp0.le
  have hm : 0 < m := Nat.floor_pos.mpr (by linarith)
  refine ⟨hm, Nat.floor_le_of_le ?_, ?_⟩
  · exact mul_le_of_le_one_right hp0.le
      (Real.rpow_le_one_of_one_le_of_nonpos hq (by linarith))
  have hfm : (p : ℝ) * r < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hsq : ((p : ℝ) * r)^2 ≤ (2 * (m : ℝ))^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  have hid : (Q : ℝ)^(-2*σ) * r^2 = (Q : ℝ)⁻¹ := by
    unfold r
    rw [sq, ← Real.rpow_add hq0, ← Real.rpow_add hq0,
      show -2*σ + (-1/2+σ + (-1/2+σ)) = -1 by ring, Real.rpow_neg_one]
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  apply (div_le_iff₀ (show 0 < (m : ℝ)^2 * (p : ℝ)^2 by positivity)).2
  calc
    (p : ℝ)^4 * (D^2/Q) = D^2 * (p : ℝ)^2 * (Q : ℝ)^(-2*σ) * ((p : ℝ) * r)^2 := by
      rw [div_eq_mul_inv, ← hid]
      ring
    _ ≤ D^2 * (p : ℝ)^2 * (Q : ℝ)^(-2*σ) * (2 * (m : ℝ))^2 :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = 4*D^2*(Q : ℝ)^(-2*σ) * ((m : ℝ)^2 * (p : ℝ)^2) := by ring

end Slope

namespace Slope

lemma mink {n l : ℕ} (μ : Fin n → ℝ) (Y : Fin l → Fin n → ℝ) (d : Fin l → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (hd : ∀ r, 0 ≤ d r) (hy : ∀ r, (∑ i, μ i * (Y r i)^2) ≤ (d r)^2) :
    (∑ i, μ i * (∑ r, Y r i)^2) ≤ (∑ r, d r)^2 := by
  let f (r : Fin l) (i : Fin n) := Real.sqrt (μ i) * Y r i
  have hf (r : Fin l) : Real.sqrt (∑ i, (f r i)^2) ≤ d r := by
    apply (Real.sqrt_le_iff).2
    refine ⟨hd r, ?_⟩
    simpa only [f, mul_pow, Real.sq_sqrt (hμ _)] using hy r
  have expand (g : Fin l → ℝ) :
      (∑ r, g r)^2 = ∑ r, ∑ s, g r * g s := by
    rw [pow_two, Finset.sum_mul]
    simp only [Finset.mul_sum]
  calc
    _ = ∑ i, (∑ r, f r i)^2 := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [f, ← Finset.mul_sum, mul_pow, Real.sq_sqrt (hμ i)]
    _ = ∑ r, ∑ s, ∑ i, f r i * f s i := by
      simp only [expand]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ ≤ ∑ r, ∑ s, d r * d s := by
      refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s _ => ?_
      exact (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (f r) (f s)).trans
        (mul_le_mul (hf r) (hf s) (Real.sqrt_nonneg _) (hd r))
    _ = _ := (expand d).symm

end Slope

namespace Slope

lemma dyad (l : ℕ) {N a D σ : ℝ} (hN : 1 ≤ N) (ha : 0 < a) (hD : 0 ≤ D) (hs : 0 < σ) :
    let K := 2*D*Real.rpow 2 σ / (1-Real.rpow 2 (-σ))
    ∃ d : Fin l → ℝ, (∀ r, 0 ≤ d r) ∧
      (∀ r, 4*D^2*Real.rpow ((Real.rpow N a / 2) * (2 : ℝ)^r.val) (-2*σ) ≤ (d r)^2) ∧
      (∑ r, d r)^2 ≤ K^2*Real.rpow N (-2*a*σ) := by
  intro K
  have hN0 : 0 ≤ N := zero_le_one.trans hN
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  let q := (2 : ℝ) ^ (-σ)
  let c := 2 * D * (2 : ℝ) ^ σ * N ^ (-a * σ)
  have hq : 0 ≤ q := Real.rpow_nonneg h2 _
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hs)
  have hc : 0 ≤ c := by unfold c; positivity
  refine ⟨fun r => c * q ^ r.val, fun r => mul_nonneg hc (pow_nonneg hq _), ?_, ?_⟩
  · intro r
    have he : (N ^ a / 2 * (2 : ℝ)^r.val) ^ (-σ) =
        N ^ (-a * σ) * (2 : ℝ) ^ σ * q ^ r.val := by
      rw [Real.mul_rpow (by positivity) (by positivity), Real.div_rpow (by positivity) h2,
        ← Real.rpow_mul hN0, ← Real.rpow_pow_comm h2, Real.rpow_neg h2 σ,
        div_inv_eq_mul, show a * -σ = -a * σ by ring]
      unfold q
      rw [Real.rpow_neg h2 σ]
    change 4 * D^2 * (N ^ a / 2 * (2 : ℝ)^r.val) ^ (-2*σ) ≤ (c * q ^ r.val)^2
    rw [show -2 * σ = -σ * (2 : ℝ) by ring, Real.rpow_mul (by positivity), Real.rpow_two, he]
    unfold c
    exact le_of_eq (by ring)
  · have hsum : (∑ r : Fin l, q ^ r.val) ≤ 1 / (1 - q) := by
      rw [Fin.sum_univ_eq_sum_range (fun i => q ^ i)]
      simpa only [Nat.Ico_zero_eq_range, pow_zero] using
        (geom_sum_Ico_le_of_lt_one (m := 0) (n := l) hq hq1)
    change (∑ r : Fin l, c * q ^ r.val)^2 ≤ K^2 * N ^ (-2*a*σ)
    rw [← Finset.mul_sum, show -2 * a * σ = -a * σ * (2 : ℝ) by ring,
      Real.rpow_mul hN0, Real.rpow_two, ← mul_pow]
    apply pow_le_pow_left₀ (mul_nonneg hc (Finset.sum_nonneg fun i _ => pow_nonneg hq _))
    refine (mul_le_mul_of_nonneg_left hsum hc).trans_eq ?_
    change c * (1 / (1 - q)) = 2 * D * (2 : ℝ)^σ / (1 - q) * N ^ (-a * σ)
    unfold c
    ring

end Slope

namespace Slope

lemma markov {n : ℕ} (μ y : Fin n → ℝ) {N a σ K : ℝ} (hN : 1 ≤ N)
    (hμ : ∀ i, 0 ≤ μ i)
    (hy : (∑ i, μ i * (y i)^2) ≤ K^2*N ^ (-2*a*σ)) :
    (∑ i ∈ Finset.univ.filter (fun i => N ^ (-a*σ/2) < |y i|), μ i) ≤
      K^2*N ^ (-a*σ) := by
  have hn : 0 < N := by linarith
  have hpos := Real.rpow_pos_of_pos hn (-a*σ/2)
  apply le_of_mul_le_mul_right _ (pow_pos hpos 2)
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ i ∈ Finset.univ.filter (fun i => N ^ (-a*σ/2) < |y i|), μ i * (y i)^2 := by
      refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hμ i)
      exact (pow_le_pow_left₀ hpos.le (Finset.mem_filter.mp hi).2.le 2).trans_eq (sq_abs _)
    _ ≤ ∑ i, μ i * (y i)^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
        mul_nonneg (hμ i) (sq_nonneg _)
    _ ≤ _ := hy.trans_eq (by
      rw [← Real.rpow_mul_natCast (le_of_lt hn), mul_assoc (K^2), ← Real.rpow_add hn]
      congr 2
      push_cast
      ring)

end Slope

theorem Conjectures.Goldbach.FixedEvenAffineRestrictedSlopeConcentration : (by
  classical
  exact ∀ (Q p : ℕ) (S : Finset ℕ) (B : ℝ) (b : ℕ → ℝ)
    (F : ℕ → ℕ → ℝ), 1 ≤ Q → p.Prime → 2*Q ≤ p →
    (∀ q ∈ S, Q ≤ q ∧ q < 2*Q) →
    let X := Fin 4 → Fin p
    let k := fun (x : X) q => ((x 0).val*q + (x 1).val) % p
    let j := fun (x : X) q => ((x 2).val*q + (x 3).val) % p
    let V := fun q r s => if r = s then 0 else F q r * F q s / (B * b q)
    let J := ∑ q ∈ S, ∑ r ∈ Finset.range p, ∑ s ∈ Finset.range p, V q r s
    let Z := fun x : X => ∑ q ∈ S, (p : ℝ)^2 * V q (k x q) (j x q)
    let E := fun (R : Finset X) (f : X → ℝ) => (∑ x ∈ R, f x) / (R.card : ℝ)
    ∀ σ D : ℝ, 0 < σ → σ < 1/2 → 0 ≤ D →
    E Finset.univ (fun x => (Z x-J)^2) ≤ D^2/Q →
    let m := Nat.floor ((p : ℝ) * Real.rpow Q (-1/2+σ))
    let T := Finset.univ.filter (fun x : X => (x 0).val < m ∧ (x 2).val < m)
    T.Nonempty ∧ E T Z = J ∧
    E T (fun x => (Z x-J)^2) ≤ 4*D^2*Real.rpow Q (-2*σ) ∧
    (∀ (n l : ℕ) (μ : Fin n → ℝ) (Y : Fin l → Fin n → ℝ) (N a : ℝ),
      1 ≤ N → 0 < a → (∀ i, 0 ≤ μ i) → (∑ i, μ i) = 1 →
      (∀ r, (∑ i, μ i * (Y r i)^2) ≤
        4*D^2*Real.rpow ((Real.rpow N a / 2) * (2 : ℝ)^r.val) (-2*σ)) →
      let K := 2*D*Real.rpow 2 σ / (1-Real.rpow 2 (-σ))
      (∑ i, μ i * (∑ r, Y r i)^2) ≤ K^2*Real.rpow N (-2*a*σ) ∧
      (∑ i ∈ Finset.univ.filter (fun i => Real.rpow N (-a*σ/2) < |∑ r, Y r i|), μ i) ≤
        K^2*Real.rpow N (-a*σ))) := by
  classical
  intro Q p S B b F hQ hp hQp _ X k j V J Z E σ D hs hu hd hv m T
  have hpp : 0 < p := hp.pos
  obtain ⟨hmp, hmp', hcut⟩ := Slope.cut (D := D) hQ hQp hs hu
  have hm : 0 < m := hmp
  have hcard : (T.card : ℝ) = (m : ℝ)^2 * (p : ℝ)^2 := by
    simpa only [Finset.sum_const, nsmul_eq_mul, Finset.card_range, mul_one, pow_two]
      using Slope.pair hpp (show m ≤ p from hmp') 0 (fun _ _ => (1 : ℝ))
  have hpos : (0 : ℝ) < T.card := by rw [hcard]; positivity
  refine ⟨Finset.card_pos.mp (by exact_mod_cast hpos), ?_, ?_, ?_⟩
  · apply (div_eq_iff hpos.ne').mpr
    rw [hcard]
    unfold Z J
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← Finset.mul_sum]
    have he : (∑ x ∈ T, V q (k x q) (j x q)) =
        (m:ℝ)^2 * ∑ r ∈ Finset.range p, ∑ s ∈ Finset.range p, V q r s :=
      Slope.pair hpp (show m ≤ p from hmp') q (V q)
    rw [he]
    ring
  · have hall : ((Finset.univ : Finset X).card : ℝ) = (p:ℝ)^4 := by
      simp only [X, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    unfold E at hv ⊢
    rw [hall, div_le_iff₀ (by positivity : 0 < (p:ℝ)^4), mul_comm (D^2/Q)] at hv
    rw [hcard]
    refine le_trans (div_le_div_of_nonneg_right (le_trans ?_ hv) (by positivity)) hcut
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => sq_nonneg _
  · intro n l μ Y N a hN ha hμ _ hY K
    obtain ⟨d,hd',hdY,hK⟩ := Slope.dyad l hN ha hd hs
    have h := (Slope.mink μ Y d hμ hd' (fun r => (hY r).trans (hdY r))).trans hK
    exact ⟨h, Slope.markov μ (fun i => ∑ r, Y r i) (K := K) (a := a) (σ := σ) hN hμ h⟩
