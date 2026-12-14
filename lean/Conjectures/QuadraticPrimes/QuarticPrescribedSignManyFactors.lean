import Mathlib
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul
import Conjectures.Erdos.P145.AbcAP

open Polynomial Filter Finset Erdos145
open scoped Topology

namespace QuarticPrescribedSign

private theorem abc_product_bound
    (abc : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
      ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
      (c : ℝ) < K * (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (1 + ε))
    (H : ℚ[X]) (F : ℕ → ℕ) (heval : ∀ n : ℕ, H.eval (n : ℚ) = (F n : ℚ))
    (hsep : H.Separable) :
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ p : ℕ,
      1 ≤ p → rad (F n) * p ≤ F n → (p : ℝ) ≤ C * (n : ℝ) ^ 2 := by
  classical
  let L := AlgebraicClosure ℚ
  let S : Finset L := (H.aroots L).toFinset
  obtain ⟨R, E, hR, hE, -, hdvd, hS⟩ := exists_belyi S
  set m := (R * (R - 1)).natDegree with hm
  have hEne : E ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  have hdiv : H ∣ E := by
    let φ := algebraMap ℚ L
    have hH' : (H.map φ).Separable := hsep.map
    have he' : E.map φ ≠ 0 := by simpa using hEne
    have hsub : (H.map φ).roots ≤ (E.map φ).roots := by
      apply (Multiset.le_iff_subset (nodup_roots hH')).mpr
      intro x hx
      rw [mem_roots he', IsRoot.def, eval_map]
      exact hS x (Multiset.mem_toFinset.mpr hx)
    apply (map_dvd_map' φ).mp
    exact (IsAlgClosed.splits _).dvd_of_roots_le_roots hH'.ne_zero hsub
  obtain ⟨W, hW⟩ := hdiv
  obtain ⟨Q, hQ⟩ := hdvd
  obtain ⟨N, hN, hNR⟩ := int_clear R
  obtain ⟨q₀, hq₀, hq₀Q⟩ := int_clear Q
  obtain ⟨e, he, heW⟩ := int_clear W
  obtain ⟨cR, -, xR, hxR⟩ := poly_growth R
  obtain ⟨cE, hcE, xE, hxE⟩ := poly_growth E
  set D := R.natDegree with hD
  set ε : ℝ := 1 / ((D : ℝ) + 1) with hε
  obtain ⟨K, hK0, hK⟩ := abc_diff abc (ε := ε) (by positivity)
  have hR0 : R ≠ 0 := ne_zero_of_natDegree_gt hR
  have hE0 : E ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  set c₁ : ℝ := |(R.leadingCoeff : ℝ)| / 2 with hc₁
  have hc₁0 : 0 < c₁ := by
    have : (R.leadingCoeff : ℝ) ≠ 0 := by exact_mod_cast leadingCoeff_ne_zero.mpr hR0
    positivity
  have hcEl : 0 < |(E.leadingCoeff : ℝ)| / 2 := by
    have : (E.leadingCoeff : ℝ) ≠ 0 := by exact_mod_cast leadingCoeff_ne_zero.mpr hE0
    positivity
  set B : ℝ := N * q₀ * e * cE with hBdef
  have hB : 0 ≤ B := mul_nonneg (by positivity) hcE
  refine ⟨K * B ^ (1 + ε) / c₁, max (max ⌈xR⌉₊ ⌈xE⌉₊) (max ⌈2 / c₁⌉₊ 1),
    fun n hn p hP1nat hp => ?_⟩
  simp only [max_le_iff] at hn
  obtain ⟨⟨hnR, hnE⟩, hn2, hn1⟩ := hn
  have hxRn : xR ≤ n := Nat.ceil_le.mp hnR
  have hxEn : xE ≤ n := Nat.ceil_le.mp hnE
  have h2n : 2 / c₁ ≤ n := Nat.ceil_le.mp hn2
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hRlow := (hxR n hxRn).2
  obtain ⟨hEup, hElow⟩ := hxE n hxEn
  rw [hE] at hEup hElow
  have hEn0 : E.eval (n : ℚ) ≠ 0 := by
    intro h0
    have : 0 < |(E.leadingCoeff : ℝ)| / 2 * (n : ℝ) ^ (D + 1) := by positivity
    rw [h0, Rat.cast_zero, abs_zero] at hElow
    linarith
  have hRn2 : 2 ≤ |((R.eval (n : ℚ) : ℚ) : ℝ)| := by
    have h1 : (n : ℝ) ≤ (n : ℝ) ^ D := by
      calc (n : ℝ) = (n : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (n : ℝ) ^ D := pow_le_pow_right₀ (by exact_mod_cast hn1) hR
    have h2 : 2 ≤ c₁ * n := by rw [div_le_iff₀ hc₁0] at h2n; linarith
    have h3 := mul_le_mul_of_nonneg_left h1 hc₁0.le
    linarith
  obtain ⟨u, hu⟩ := hNR n
  obtain ⟨w, hw⟩ := hq₀Q n
  obtain ⟨y, hy⟩ := heW n
  simp only [Int.cast_natCast] at hu hw hy
  set Pn : ℕ := F n with hPn
  have hEval : E.eval (n : ℚ) = (Pn : ℚ) * W.eval (n : ℚ) := by
    rw [hW, eval_mul, heval, hPn]
  set z : ℤ := Pn * y with hzdef
  have hz : (e : ℚ) * E.eval (n : ℚ) = (z : ℚ) := by
    rw [hEval, hzdef]
    push_cast
    rw [← hy]
    ring
  have hEm : E.eval (n : ℚ) ^ m = R.eval (n : ℚ) * (R.eval (n : ℚ) - 1) * Q.eval (n : ℚ) := by
    have := congrArg (eval (n : ℚ)) hQ
    rw [eval_pow, eval_mul, eval_mul, eval_sub, eval_one] at this
    exact this
  have hid : u * (u - N) * (w * e ^ m) = N ^ 2 * q₀ * z ^ m := by
    have : (u : ℚ) * (u - N) * (w * e ^ m) = N ^ 2 * q₀ * (z : ℚ) ^ m := by
      rw [← hu, ← hw, ← hz]
      linear_combination (-(N : ℚ) ^ 2 * q₀ * e ^ m) * hEm
    exact_mod_cast this
  have huR : (u : ℝ) = N * ((R.eval (n : ℚ) : ℚ) : ℝ) := by
    have := congrArg (fun q : ℚ => (q : ℝ)) hu
    push_cast at this
    linarith
  have hu2 : 2 * (N : ℤ) ≤ |u| := by
    have hN' : (0 : ℝ) ≤ N := by positivity
    have : (2 * N : ℝ) ≤ |(u : ℝ)| := by
      rw [huR, abs_mul, Nat.abs_cast]
      nlinarith
    exact_mod_cast this
  obtain ⟨A, hA, hAeq, hAu⟩ := split_pair u N hN hu2
  have hT : A * (A + N) = (u * (u - N)).natAbs := by
    have : ((A * (A + N) : ℕ) : ℤ) = ((u * (u - N)).natAbs : ℤ) := by
      rw [hAeq, Int.natCast_natAbs]
    exact_mod_cast this
  have hzne : z ≠ 0 := by
    intro h0
    have : (e : ℚ) * E.eval (n : ℚ) = 0 := by rw [hz, h0]; simp
    rcases mul_eq_zero.mp this with h | h
    · exact (show (e : ℚ) ≠ 0 by exact_mod_cast he.ne') h
    · exact hEn0 h
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact hzne (by rw [hzdef, mul_zero])
  have hNq : N * q₀ ≠ 0 := (Nat.mul_pos hN hq₀).ne'
  have hsub : (A * N * (A + N)).primeFactors ⊆ (N * q₀ * z.natAbs).primeFactors := by
    intro r hr
    rw [Nat.mem_primeFactors] at hr ⊢
    obtain ⟨hr, hrd, -⟩ := hr
    refine ⟨hr, ?_, mul_ne_zero hNq (Int.natAbs_ne_zero.mpr hzne)⟩
    have hrd' : r ∣ N * (A * (A + N)) := by
      have : A * N * (A + N) = N * (A * (A + N)) := by ring
      rwa [this] at hrd
    rcases (Nat.Prime.dvd_mul hr).mp hrd' with h | h
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _
    · rw [hT] at h
      have h2 : r ∣ (N ^ 2 * q₀ * z ^ m : ℤ).natAbs := by
        rw [← hid, Int.natAbs_mul]
        exact dvd_mul_of_dvd_left h _
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow,
        Int.natAbs_natCast, Int.natAbs_natCast] at h2
      rcases (Nat.Prime.dvd_mul hr).mp h2 with h3 | h3
      · rcases (Nat.Prime.dvd_mul hr).mp h3 with h4 | h4
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hr.dvd_of_dvd_pow h4) _) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h4 _) _
      · exact dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow h3) _
  have hzabs : z.natAbs = Pn * y.natAbs := by
    rw [hzdef, Int.natAbs_mul, Int.natAbs_natCast]
  have hradN : rad (A * N * (A + N)) * p ≤ N * q₀ * z.natAbs := by
    calc rad (A * N * (A + N)) * p
        ≤ rad (N * q₀ * z.natAbs) * p :=
          Nat.mul_le_mul_right _ (rad_le_of_subset hsub)
      _ ≤ (N * q₀ * (rad Pn * y.natAbs)) * p := by
          apply Nat.mul_le_mul_right
          calc rad (N * q₀ * z.natAbs) ≤ rad (N * q₀) * rad z.natAbs := rad_mul_le _ _
            _ ≤ (N * q₀) * (rad Pn * y.natAbs) := by
              apply Nat.mul_le_mul (rad_le_self hNq)
              rw [hzabs]
              exact (rad_mul_le _ _).trans
                (Nat.mul_le_mul_left _ (rad_le_self (Int.natAbs_ne_zero.mpr hy0)))
      _ = N * q₀ * y.natAbs * (rad Pn * p) := by ring
      _ ≤ N * q₀ * y.natAbs * Pn :=
          Nat.mul_le_mul_left _ hp
      _ = N * q₀ * z.natAbs := by rw [hzabs]; ring
  have hzR : (z.natAbs : ℝ) = e * |((E.eval (n : ℚ) : ℚ) : ℝ)| := by
    have h1 : ((z : ℚ) : ℝ) = (e : ℝ) * ((E.eval (n : ℚ) : ℚ) : ℝ) := by
      rw [← hz]; push_cast; ring
    rw [Nat.cast_natAbs, Int.cast_abs, show ((z : ℤ) : ℝ) = ((z : ℚ) : ℝ) by norm_cast, h1,
      abs_mul, Nat.abs_cast]
  have hP1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hP1nat
  have hρP : (rad (A * N * (A + N)) : ℝ) * (p : ℝ) ≤
      B * (n : ℝ) ^ (D + 1) := by
    have h1 : ((rad (A * N * (A + N)) * p : ℕ) : ℝ) ≤
        ((N * q₀ : ℕ) : ℝ) * (z.natAbs : ℝ) := by
      rw [← Nat.cast_mul]
      exact_mod_cast hradN
    rw [hzR] at h1
    push_cast at h1
    calc _ ≤ _ := h1
      _ ≤ (N : ℝ) * q₀ * (e * (cE * (n : ℝ) ^ (D + 1))) := by
          gcongr
      _ = _ := by rw [hBdef]; ring
  have hc : c₁ * (n : ℝ) ^ D ≤ K * (rad (A * N * (A + N)) : ℝ) ^ (1 + ε) := by
    have h1 := hK A N hA hN
    have h2 : (|u| : ℝ) ≤ ((A + N : ℕ) : ℝ) := by exact_mod_cast hAu
    have h3 : |(u : ℝ)| = N * |((R.eval (n : ℚ) : ℚ) : ℝ)| := by
      rw [huR, abs_mul, Nat.abs_cast]
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have h4 : (N : ℝ) * (c₁ * (n : ℝ) ^ D) ≤ N * (K * (rad (A * N * (A + N)) : ℝ) ^ (1 + ε)) := by
      calc (N : ℝ) * (c₁ * (n : ℝ) ^ D) ≤ N * |((R.eval (n : ℚ) : ℚ) : ℝ)| :=
            mul_le_mul_of_nonneg_left hRlow hN'.le
        _ = |(u : ℝ)| := h3.symm
        _ ≤ _ := h2
        _ ≤ _ := h1
        _ = _ := by ring
    exact le_of_mul_le_mul_left h4 hN'
  exact final_ineq D hc₁0 hK0 hB (by positivity) hP1 hnpos hc hρP

private def g (t : ℕ) : ℕ := 16 * t ^ 4 + 1
private noncomputable def shift (i : ℕ) : ℚ[X] := (2 * (X + C (i : ℚ))) ^ 4 + 1

private theorem shift_sep (i : ℕ) : (shift i).Separable := by
  refine ⟨1, -(X + C (i : ℚ)) * C (1 / 4 : ℚ), ?_⟩
  simp only [shift, derivative_add, derivative_pow, derivative_mul, derivative_X,
    derivative_C, derivative_one, derivative_ofNat, Nat.cast_ofNat]
  have h : C (4 : ℚ) * C (1 / 4 : ℚ) = 1 := by rw [← map_mul]; norm_num
  linear_combination -16 * (X + C (i : ℚ)) ^ 4 * h

private theorem pair_poly {R : Type*} [CommRing R] (x y : R)
    (h : IsUnit ((x - y) * ((x - y) ^ 4 + 16) * ((x - y) ^ 4 - 4))) :
    IsCoprime (x ^ 4 + 1) (y ^ 4 + 1) := by
  let u := -((x - y) ^ 3 + (x - y) ^ 2 * (2 * x) + (x - y) * (2 * x) ^ 2 + (2 * x) ^ 3)
  let v := 5 * x ^ 2 - 4 * x * y + y ^ 2
  let a := u * v + (x - y) * (16 * ((x - y) ^ 4 - 4) - 4 * (x + y) * u)
  obtain ⟨w, hw⟩ := h.exists_right_inv
  refine ⟨w * a, -(w * (u * v)), ?_⟩
  apply Eq.trans _ hw
  dsimp [a, u, v]
  ring

private theorem shift_coprime (i j : ℕ) (hij : i ≠ j) : IsCoprime (shift i) (shift j) := by
  apply pair_poly
  let d : ℚ := 2 * ((i : ℚ) - j)
  rw [show 2 * (X + C (i : ℚ)) - 2 * (X + C (j : ℚ)) = C d by
    simp [d, C_ofNat]; ring]
  have hd : 2 ≤ |d| := by
    rcases lt_or_gt_of_ne hij with h | h
    · rw [le_abs]
      right
      have : (i : ℚ) + 1 ≤ j := by exact_mod_cast h
      dsimp [d]; linarith
    · rw [le_abs]
      left
      have : (j : ℚ) + 1 ≤ i := by exact_mod_cast h
      dsimp [d]; linarith
  have h4 : 16 ≤ d ^ 4 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℚ) ≤ 2) hd 4
    rw [show |d| ^ 4 = d ^ 4 by rw [← abs_pow, abs_of_nonneg (by positivity)]] at h
    norm_num at h
    exact h
  have hd0 : d ≠ 0 := by rintro hh; rw [hh] at hd; norm_num at hd
  have hu : IsUnit (d * (d ^ 4 + 16) * (d ^ 4 - 4)) :=
    isUnit_iff_ne_zero.mpr (mul_ne_zero (mul_ne_zero hd0 (by linarith)) (by linarith))
  simpa [C_ofNat] using hu.map (C : ℚ →+* ℚ[X])

private theorem tripleBound
    (abc : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
      ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
      (c : ℝ) < K * (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (1 + ε))
    (i j k : ℕ) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    ∃ C : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ p q r : ℕ,
      p.Prime → q.Prime → r.Prime →
      p ^ 2 ∣ g (n + i) → q ^ 2 ∣ g (n + j) → r ^ 2 ∣ g (n + k) →
      (p : ℝ) * q * r ≤ C * (n : ℝ) ^ 2 := by
  let H := shift i * shift j * shift k
  let F := fun n => g (n + i) * g (n + j) * g (n + k)
  have heval : ∀ n : ℕ, H.eval (n : ℚ) = (F n : ℚ) := by
    intro n
    simp [H, F, shift, g]
    ring
  have hs : H.Separable := by
    apply Separable.mul
    · exact Separable.mul (shift_sep i) (shift_sep j) (shift_coprime _ _ hij)
    · exact shift_sep k
    · exact (shift_coprime i k hik).mul_left (shift_coprime j k hjk)
  obtain ⟨C, N, h⟩ := abc_product_bound abc H F heval hs
  refine ⟨C, N, fun n hn p q r hp hq hr hp' hq' hr' => ?_⟩
  have hmul : rad (F n) * (p * q * r) ≤ F n := by
    dsimp only [F]
    calc
      _ ≤ (rad (g (n + i)) * rad (g (n + j)) * rad (g (n + k))) * (p * q * r) :=
        Nat.mul_le_mul_right _ ((rad_mul_le _ _).trans (Nat.mul_le_mul_right _ (rad_mul_le _ _)))
      _ = (rad (g (n + i)) * p) * (rad (g (n + j)) * q) * (rad (g (n + k)) * r) := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (rad_mul_prime_le hp hp' (by simp [g]))
        (rad_mul_prime_le hq hq' (by simp [g]))) (rad_mul_prime_le hr hr' (by simp [g]))
  have h1 : 1 ≤ p * q * r := Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos
  simpa only [Nat.cast_mul] using h n hn _ h1 hmul

private def bigBad (B t : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ g t ∧ t < B * p

private theorem blocks
    (abc : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
      ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
      (c : ℝ) < K * (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (1 + ε))
    (B : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ i j k : Fin B, i ≠ j → j ≠ k → i ≠ k →
      bigBad B (n + i) → bigBad B (n + j) → ¬ bigBad B (n + k) := by
  classical
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  apply eventually_all.mpr
  intro k
  by_cases h : i ≠ j ∧ j ≠ k ∧ i ≠ k
  · obtain ⟨C, N, hc⟩ := tripleBound abc i j k (Fin.val_ne_of_ne h.1)
      (Fin.val_ne_of_ne h.2.1) (Fin.val_ne_of_ne h.2.2)
    filter_upwards [eventually_ge_atTop N, eventually_gt_atTop ⌈C * (B : ℝ) ^ 3⌉₊] with n hn hn'
    rintro _ _ _ ⟨p, hp, dp, ep⟩ ⟨q, hq, dq, eq⟩ ⟨r, hr, dr, er⟩
    have h1 : C * (B : ℝ) ^ 3 < n := (Nat.le_ceil _).trans_lt (by exact_mod_cast hn')
    have h2 : n ^ 3 ≤ B ^ 3 * (p * q * r) := by
      rw [show B ^ 3 * (p * q * r) = B * p * (B * q) * (B * r) by ring, pow_succ, sq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    have h3 : (n : ℝ) ^ 3 ≤ (B : ℝ) ^ 3 * ((p : ℝ) * q * r) := by exact_mod_cast h2
    have hn0 : 0 < n := by omega
    have ha := mul_le_mul_of_nonneg_left (hc n hn p q r hp hq hr dp dq dr)
      (by positivity : (0 : ℝ) ≤ (B : ℝ) ^ 3)
    have hb := mul_lt_mul_of_pos_right h1 (by positivity : (0 : ℝ) < (n : ℝ) ^ 2)
    linarith
  · exact Eventually.of_forall fun _ hij hjk hik => (h ⟨hij, hjk, hik⟩).elim

open scoped Classical in
private theorem large
    (abc : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
      ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
      (c : ℝ) < K * (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (1 + ε))
    (B : ℕ) (hB : 0 < B) :
    ∃ M : ℕ, ∀ T : ℕ, ((Icc 1 T).filter (bigBad B)).card ≤ M + (T / B + 1) * 2 := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (blocks abc B)
  let A (n : ℕ) := (Ico n (n + B)).filter (bigBad B)
  have hb (n : ℕ) (hn : N ≤ n) : (A n).card ≤ 2 := by
    have hf (t : ℕ) (ht : t ∈ A n) : ∃ i : Fin B, t = n + i := by
      obtain ⟨ha, hb⟩ := mem_Ico.mp (mem_filter.mp ht).1
      exact ⟨⟨t - n, by omega⟩, by simp; omega⟩
    by_contra! h
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (A n).card by omega)
    obtain ⟨y, hy, hy'⟩ := Finset.not_subset.mp (show ¬ A n ⊆ {x} from fun hs => by
      have := card_le_card hs; simp at this; omega)
    obtain ⟨z, hz, hz'⟩ := Finset.not_subset.mp (show ¬ A n ⊆ {x, y} from fun hs => by
      have := (card_le_card hs).trans (card_insert_le _ _); simp at this; omega)
    simp only [mem_insert, mem_singleton, not_or] at hy' hz'
    obtain ⟨i, rfl⟩ := hf x hx
    obtain ⟨j, rfl⟩ := hf y hy
    obtain ⟨k, rfl⟩ := hf z hz
    exact hN n hn i j k (by rintro rfl; exact hy' rfl)
      (by rintro rfl; exact hz'.2 rfl) (by rintro rfl; exact hz'.1 rfl)
      (mem_filter.mp hx).2 (mem_filter.mp hy).2 (mem_filter.mp hz).2
  refine ⟨N + B, fun T => ?_⟩
  let s := (range (T / B + 1)).filter fun m => N ≤ m * B
  have hsub : (Icc 1 T).filter (bigBad B) ⊆
      range (N + B) ∪ s.biUnion (fun m => A (m * B)) := by
    intro t ht
    obtain ⟨hT, h⟩ := mem_filter.mp ht
    have h₁ := Nat.div_mul_le_self t B
    have h₂ := Nat.mod_add_div t B
    rw [Nat.mul_comm B] at h₂
    have h₃ := Nat.mod_lt t hB
    by_cases hn : N ≤ t / B * B
    · exact mem_union_right _ (mem_biUnion.mpr ⟨t / B, mem_filter.mpr
        ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Icc.mp hT).2)), hn⟩,
        mem_filter.mpr ⟨mem_Ico.mpr ⟨h₁, by omega⟩, h⟩⟩)
    · exact mem_union_left _ (mem_range.mpr (by omega))
  apply (card_le_card hsub).trans
  apply (card_union_le _ _).trans
  rw [card_range]
  apply Nat.add_le_add_left
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _m ∈ s, 2 := sum_le_sum fun m hm => hb _ (mem_filter.mp hm).2
    _ = s.card * 2 := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ ((card_filter_le _ _).trans_eq (card_range _))

private def rootUnit {R : Type*} [CommRing R] (x : R) (h : x ^ 4 = -1) : Rˣ :=
  Units.mkOfMulEqOne x (-(x ^ 3)) (by calc
    x * -(x ^ 3) = -(x ^ 4) := by ring
    _ = 1 := by rw [h, neg_neg])

private def rootsEquiv (q : ℕ) [NeZero q] (hc : Nat.Coprime 2 q) :
    {t // t ∈ (Finset.range q).filter (fun t => q ∣ g t)} ≃
    {u : (ZMod q)ˣ // u ^ 4 = -1} := by
  let e := ZMod.unitOfCoprime 2 hc
  have he : (e : ZMod q) = 2 := by norm_num [e]
  have hf (t : ℕ) : q ∣ g t ↔ (2 * (t : ZMod q)) ^ 4 = -1 := by
    have hv : ((g t : ℕ) : ZMod q) = (2 * (t : ZMod q)) ^ 4 + 1 := by
      simp [g]; ring
    rw [← ZMod.natCast_eq_zero_iff, hv, add_eq_zero_iff_eq_neg]
  let T := {t // t ∈ (Finset.range q).filter (fun t => q ∣ g t)}
  let U := {u : (ZMod q)ˣ // u ^ 4 = -1}
  let f : T → U := fun t => by
    have ht := (hf t.val).mp (Finset.mem_filter.mp t.property).2
    refine ⟨rootUnit _ ht, Units.ext ?_⟩
    simpa [rootUnit] using ht
  let back (u : U) := ((↑(e⁻¹) : ZMod q) * (u.val : ZMod q)).val
  have hm (u : U) : 2 * (back u : ZMod q) = (u.val : ZMod q) := by
    dsimp [back]
    rw [ZMod.natCast_zmod_val, ← he, ← mul_assoc, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, one_mul]
  let j : U → T := fun u => by
    refine ⟨back u, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _), (hf _).mpr ?_⟩⟩
    rw [hm]
    simpa using congrArg (fun u : (ZMod q)ˣ => (u : ZMod q)) u.property
  refine ⟨f, j, ?_, ?_⟩
  · intro t
    apply Subtype.ext
    change ((↑(e⁻¹) : ZMod q) * (2 * (t.val : ZMod q))).val = _
    rw [← he, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul,
       ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp t.property).1)]
  · intro u
    apply Subtype.ext
    apply Units.ext
    exact hm u

private theorem cyclicCount (G : Type*) [Group G] [Fintype G] [IsCyclic G] (n : ℕ) :
    Nat.card {u : G // orderOf u = n} = if n ∣ Nat.card G then n.totient else 0 := by
  classical
  split_ifs with h
  · rw [Nat.card_eq_fintype_card] at h
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact IsCyclic.card_orderOf_eq_totient h
  · have : IsEmpty {u : G // orderOf u = n} :=
      ⟨fun ⟨u, hu⟩ => h (by simpa only [hu] using orderOf_dvd_natCard u)⟩
    simp

private theorem rootIffOrder (q : ℕ) [NeZero q] [IsCyclic (ZMod q)ˣ] (hq : 2 < q)
    (u : (ZMod q)ˣ) : u ^ 4 = -1 ↔ orderOf u = 8 := by
  classical
  let G := (ZMod q)ˣ
  have hne : (-1 : G) ≠ 1 := by
    intro h
    have hh : (-1 : ZMod q) = 1 := by
      simpa [G] using congrArg (fun x : G => (x : ZMod q)) h
    have h0 : (2 : ZMod q) = 0 := by linear_combination -hh
    have hd : q ∣ 2 := by rw [← ZMod.natCast_eq_zero_iff]; exact_mod_cast h0
    exact (not_le_of_gt hq) (Nat.le_of_dvd (by decide) hd)
  have hnegpow : (-1 : G) ^ 2 = 1 := by apply Units.ext; norm_num
  have hord2 (v : G) (hv : v ^ 2 = 1) (hv' : v ≠ 1) : orderOf v = 2 := by
    have hd := orderOf_dvd_of_pow_eq_one hv
    have hb := Nat.le_of_dvd (by decide : 0 < 2) hd
    have ho : orderOf v ≠ 1 := fun h => hv' (by simpa [h] using pow_orderOf_eq_one v)
    interval_cases hh : orderOf v <;> (first | rfl | solve | norm_num [hh] at hd | norm_num [hh] at ho)
  have hno := hord2 (-1) hnegpow hne
  have hdiv : 2 ∣ Nat.card G := by simpa only [hno] using orderOf_dvd_natCard (-1 : G)
  let V := {v : G // orderOf v = 2}
  have hcard : Fintype.card V = 1 := by
    rw [← Nat.card_eq_fintype_card]
    change Nat.card {v : G // orderOf v = 2} = 1
    rw [cyclicCount, ite_eq_left hdiv]; decide
  have huniq (a b : V) : a = b := by
    by_contra h
    have hb := Finset.card_le_univ ({a, b} : Finset V)
    simp [h, hcard] at hb
  constructor
  · intro h
    have h8 : u ^ 8 = 1 := by rw [show 8 = 4 * 2 by decide, pow_mul, h]; exact hnegpow
    have hd := orderOf_dvd_of_pow_eq_one h8
    have hb := Nat.le_of_dvd (by decide : 0 < 8) hd
    have hn : ¬ orderOf u ∣ 4 := by
      rintro ⟨k, hk⟩
      apply hne
      rw [← h, hk, pow_mul, pow_orderOf_eq_one, one_pow]
    interval_cases hh : orderOf u <;> (first | rfl | solve | norm_num [hh] at hd | norm_num [hh] at hn)
  · intro h
    have h8 : u ^ 8 = 1 := by simpa [h] using pow_orderOf_eq_one u
    have h4 : u ^ 4 ≠ 1 := by
      intro h4
      have hd := orderOf_dvd_of_pow_eq_one h4
      norm_num [h] at hd
    have h42 : (u ^ 4) ^ 2 = 1 := by rw [← pow_mul]; exact h8
    exact congrArg Subtype.val (huniq ⟨u ^ 4, hord2 _ h42 h4⟩ ⟨-1, hno⟩)

private theorem localCount (p : ℕ) (hp : p.Prime) :
    ((Finset.range (p ^ 2)).filter fun t => p ^ 2 ∣ g t).card = if p % 8 = 1 then 4 else 0 := by
  classical
  by_cases hn : p = 2
  · subst p
    decide
  have : Fact p.Prime := ⟨hp⟩
  have hcp : Nat.Coprime 2 p := by
    rw [Nat.prime_two.coprime_iff_not_dvd]
    intro hd
    rcases (Nat.dvd_prime hp).mp hd with h | h
    · norm_num at h
    · exact hn h.symm
  let q := p ^ 2
  have hq : 2 < q := by dsimp [q]; nlinarith [hp.two_le]
  have : NeZero q := ⟨by omega⟩
  have : IsCyclic (ZMod q)ˣ := ZMod.isCyclic_units_of_prime_pow p hp hn 2
  let e' : {u : (ZMod q)ˣ // u ^ 4 = -1} ≃ {u : (ZMod q)ˣ // orderOf u = 8} :=
    ⟨fun u => ⟨u.val, (rootIffOrder q hq u.val).mp u.property⟩,
      fun u => ⟨u.val, (rootIffOrder q hq u.val).mpr u.property⟩,
      by intro u; rfl, by intro u; rfl⟩
  have hc : Nat.card (ZMod q)ˣ = p * (p - 1) := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
    dsimp [q]
    simpa using Nat.totient_prime_pow_succ hp 1
  have h₈ : 8 ∣ Nat.card (ZMod q)ˣ ↔ p % 8 = 1 := by
    rw [hc]
    have hcop : Nat.Coprime 8 p := by simpa using hcp.pow_left 3
    rw [hcop.dvd_mul_left, Nat.dvd_iff_mod_eq_zero]
    have := hp.two_le
    omega
  change ((Finset.range q).filter fun t => q ∣ g t).card = _
  calc
    _ = Nat.card {t // t ∈ (Finset.range q).filter (fun t => q ∣ g t)} := by
      change _ = Nat.card ↥((range q).filter fun t => q ∣ g t)
      rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    _ = Nat.card {u : (ZMod q)ˣ // orderOf u = 8} := Nat.card_congr ((rootsEquiv q (hcp.pow_right 2)).trans e')
    _ = _ := by rw [cyclicCount]; simp only [h₈, show Nat.totient 8 = 4 by decide]

private theorem localRootPrime (p : ℕ) (hp : p.Prime) (hp8 : p % 8 = 1) :
    ∃ r : ℕ, p ∣ g r := by
  classical
  have hn : p ≠ 2 := by omega
  have hp2 : 2 < p := by have := hp.two_le; omega
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hcp : Nat.Coprime 2 p := by
    rw [Nat.prime_two.coprime_iff_not_dvd]
    intro hd
    rcases (Nat.dvd_prime hp).mp hd with h | h
    · norm_num at h
    · exact hn h.symm
  let e' : {u : (ZMod p)ˣ // u ^ 4 = -1} ≃ {u : (ZMod p)ˣ // orderOf u = 8} :=
    ⟨fun u => ⟨u.val, (rootIffOrder p hp2 u.val).mp u.property⟩,
      fun u => ⟨u.val, (rootIffOrder p hp2 u.val).mpr u.property⟩,
      by intro u; rfl, by intro u; rfl⟩
  have hc : Nat.card (ZMod p)ˣ = p - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp]
  have h₈ : 8 ∣ Nat.card (ZMod p)ˣ := by
    rw [hc, Nat.dvd_iff_mod_eq_zero]
    omega
  have hcard : ((Finset.range p).filter fun t => p ∣ g t).card = 4 := by
    calc
      _ = Nat.card {t // t ∈ (Finset.range p).filter (fun t => p ∣ g t)} := by
        change _ = Nat.card ↥((range p).filter fun t => p ∣ g t)
        rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      _ = Nat.card {u : (ZMod p)ˣ // orderOf u = 8} := Nat.card_congr ((rootsEquiv p hcp).trans e')
      _ = 4 := by rw [cyclicCount, ite_eq_left h₈]; decide
  obtain ⟨r, hr⟩ := Finset.card_pos.mp (by omega : 0 < ((Finset.range p).filter fun t => p ∣ g t).card)
  exact ⟨r, (Finset.mem_filter.mp hr).2⟩

private theorem gmod {d a b : ℕ} (h : Nat.ModEq d a b) : d ∣ g a ↔ d ∣ g b :=
  (((Nat.ModEq.refl 16).mul (h.pow 4)).add (Nat.ModEq.refl 1)).dvd_iff (dvd_refl d)

private theorem stepmod (d t : ℕ) : d ∣ g (t + d) ↔ d ∣ g t :=
  gmod (show (t + d) % d = t % d by simp)

private theorem exists_simple_root (p : ℕ) (hp : p.Prime) (hp8 : p % 8 = 1) :
    ∃ r : ℕ, p ∣ g r ∧ ¬ p ^ 2 ∣ g r := by
  obtain ⟨r, hr⟩ := localRootPrime p hp hp8
  by_cases h2 : p ^ 2 ∣ g r
  · refine ⟨r + p, (stepmod p r).mpr hr, fun h2' => ?_⟩
    have hsum : g (r + p) = (g r + p ^ 2 * (96 * r ^ 2 + 64 * r * p + 16 * p ^ 2)) + p * (64 * r ^ 3) := by
      simp only [g]; ring
    have hd1 : p ^ 2 ∣ g r + p ^ 2 * (96 * r ^ 2 + 64 * r * p + 16 * p ^ 2) :=
      dvd_add h2 (dvd_mul_right _ _)
    rw [hsum] at h2'
    have hd2 : p ^ 2 ∣ p * (64 * r ^ 3) := (Nat.dvd_add_right hd1).mp h2'
    rw [sq] at hd2
    have hd3 : p ∣ 64 * r ^ 3 := Nat.dvd_of_mul_dvd_mul_left hp.pos hd2
    rcases hp.dvd_mul.mp hd3 with h64 | hr3
    · have h2p : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 6 by norm_num; exact h64)
      have := Nat.le_of_dvd (by decide) h2p
      have := hp.two_le
      omega
    · have hpr : p ∣ r := hp.dvd_of_dvd_pow hr3
      have hd4 : p ∣ 16 * r ^ 4 := dvd_mul_of_dvd_right (dvd_pow hpr (by decide)) 16
      have h1 : p ∣ 1 := (Nat.dvd_add_right hd4).mp hr
      exact hp.not_dvd_one h1
  · exact ⟨r, hr, h2⟩

private theorem exists_res_229 (e : ℕ) (he : e = 1 ∨ e = 228) :
    ∃ t : ℕ, (g t) ^ 114 % 229 = e := by
  rcases he with rfl | rfl
  · exact ⟨0, by decide⟩
  · refine ⟨2, ?_⟩
    have hz : ((g 2 ^ 114 : ℕ) : ZMod 229) = (228 : ZMod 229) := by
      have h1 : ((g 2 : ℕ) : ZMod 229) = (28 : ZMod 229) := by decide
      rw [Nat.cast_pow, h1]
      decide
    have hv := congrArg ZMod.val hz
    rw [ZMod.val_natCast] at hv
    exact hv.trans (by decide)

private theorem exists_primes_mod8 (N s : ℕ) :
    ∃ P : Finset ℕ, P.card = s ∧ ∀ p ∈ P, N < p ∧ p.Prime ∧ p % 8 = 1 := by
  induction s with
  | zero => exact ⟨∅, by simp, by simp⟩
  | succ s ih =>
    obtain ⟨P, hcard, hP⟩ := ih
    let M := max N (P.sup id)
    obtain ⟨p, hpM, hpPrime, hpMod⟩ :=
      Nat.forall_exists_prime_gt_and_modEq M (q := 8) (a := 1) (by decide) (by decide)
    have hpNotMem : p ∉ P := by
      intro hmem
      have hle : p ≤ P.sup id := Finset.le_sup (f := id) hmem
      have : P.sup id < p := lt_of_le_of_lt (le_max_right _ _) hpM
      omega
    refine ⟨insert p P, by rw [Finset.card_insert_of_notMem hpNotMem, hcard], ?_⟩
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq'
    · exact ⟨lt_of_le_of_lt (le_max_left _ _) hpM, hpPrime, hpMod⟩
    · exact hP q hq'

private theorem crt_primes_aux (m₀ t₀ : ℕ) (r : ℕ → ℕ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ Nat.Coprime p m₀) :
    ∃ t : ℕ, Nat.ModEq m₀ t t₀ ∧ ∀ p ∈ S, Nat.ModEq (p ^ 2) t (r p) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨t₀, Nat.ModEq.refl _, by simp⟩
  | insert p S hpNot ih =>
    have hS' : ∀ q ∈ S, q.Prime ∧ Nat.Coprime q m₀ := fun q hq => hS q (mem_insert_of_mem hq)
    obtain ⟨t₁, ht₁m, ht₁S⟩ := ih hS'
    obtain ⟨hpPrime, hpCop⟩ := hS p (mem_insert_self _ _)
    let m₁ := m₀ * ∏ q ∈ S, q ^ 2
    have hcop : Nat.Coprime (p ^ 2) m₁ := by
      apply Nat.Coprime.pow_left
      apply Nat.Coprime.mul_right hpCop
      apply Nat.Coprime.prod_right
      intro q hq
      apply Nat.Coprime.pow_right
      have hne : p ≠ q := fun h => hpNot (h ▸ hq)
      exact (Nat.coprime_primes hpPrime (hS' q hq).1).mpr hne
    obtain ⟨t₂, ht₂p, ht₂m₁⟩ := Nat.chineseRemainder hcop (r p) t₁
    refine ⟨t₂, (ht₂m₁.of_dvd (dvd_mul_right _ _)).trans ht₁m, ?_⟩
    intro q hq
    rcases mem_insert.mp hq with rfl | hq'
    · exact ht₂p
    · have hqdvd : q ^ 2 ∣ m₁ :=
        dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun v : ℕ => v ^ 2) hq') _
      exact (ht₂m₁.of_dvd hqdvd).trans (ht₁S q hq')

private theorem prime_dvd_prod {q : ℕ} (hq : q.Prime) (S : Finset ℕ) (f : ℕ → ℕ)
    (h : q ∣ ∏ x ∈ S, f x) : ∃ x ∈ S, q ∣ f x := by
  classical
  induction S using Finset.induction_on with
  | empty => exact (hq.not_dvd_one (by simpa using h)).elim
  | insert a S ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases hq.dvd_mul.mp h with h1 | h2
    · exact ⟨a, mem_insert_self _ _, h1⟩
    · obtain ⟨x, hx, hqx⟩ := ih h2
      exact ⟨x, mem_insert_of_mem hx, hqx⟩

private theorem exists_good_ap (B s e : ℕ) (he : e = 1 ∨ e = 228) :
    ∃ m t₀ : ℕ, 0 < m ∧ ∀ t : ℕ, t % m = t₀ % m →
      (g t) ^ 114 % 229 = e ∧
      (∀ q ∈ (g t).primeFactors, B < q) ∧
      s ≤ (g t).primeFactors.card ∧
      ∀ q : ℕ, q.Prime → q ∣ m → ¬ q ^ 2 ∣ g t := by
  classical
  obtain ⟨t₂₂₉, ht₂₂₉⟩ := exists_res_229 e he
  obtain ⟨P, hPcard, hP⟩ := exists_primes_mod8 (max B 229) s
  let r : ℕ → ℕ := fun p =>
    if h : p.Prime ∧ p % 8 = 1 then (exists_simple_root p h.1 h.2).choose else 0
  have hr (p : ℕ) (hp : p ∈ P) : p ∣ g (r p) ∧ ¬ p ^ 2 ∣ g (r p) := by
    have h := hP p hp
    have hcond : p.Prime ∧ p % 8 = 1 := ⟨h.2.1, h.2.2⟩
    simpa [r, hcond] using (exists_simple_root p h.2.1 h.2.2).choose_spec
  let Qsmall := ((Finset.Icc 2 (max B 229)).filter Nat.Prime).erase 229
  let Msmall := ∏ q ∈ Qsmall, q
  have h229p : Nat.Prime 229 := by norm_num
  have hQprime : ∀ q ∈ Qsmall, q.Prime := fun q hq => (mem_filter.mp (mem_erase.mp hq).2).2
  have hcop229 : Nat.Coprime 229 Msmall := by
    apply Nat.Coprime.prod_right
    intro q hq
    exact (Nat.coprime_primes h229p (hQprime q hq)).mpr (Ne.symm (mem_erase.mp hq).1)
  obtain ⟨tbase, htbase229, htbaseSmall⟩ := Nat.chineseRemainder hcop229 t₂₂₉ 0
  let m₀ := 229 * Msmall
  have hPcop : ∀ p ∈ P, p.Prime ∧ Nat.Coprime p m₀ := by
    intro p hp
    obtain ⟨hpGt, hpPrime, -⟩ := hP p hp
    refine ⟨hpPrime, Nat.Coprime.mul_right ?_ ?_⟩
    · exact (Nat.coprime_primes hpPrime h229p).mpr (by omega)
    · apply Nat.Coprime.prod_right
      intro q hq
      have hqLe : q ≤ max B 229 := (mem_Icc.mp (mem_filter.mp (mem_erase.mp hq).2).1).2
      exact (Nat.coprime_primes hpPrime (hQprime q hq)).mpr (by omega)
  obtain ⟨t₀, ht₀m₀, ht₀P⟩ := crt_primes_aux m₀ tbase r P hPcop
  let m := m₀ * ∏ p ∈ P, p ^ 2
  have hm_pos : 0 < m := by
    refine Nat.mul_pos (Nat.mul_pos (by decide) ?_) ?_
    · exact Finset.prod_pos fun q hq => (hQprime q hq).pos
    · exact Finset.prod_pos fun p hp => pow_pos (hP p hp).2.1.pos 2
  refine ⟨m, t₀, hm_pos, fun t ht => ?_⟩
  have hmodm : Nat.ModEq m t t₀ := ht
  have hmod229 : Nat.ModEq 229 t t₂₂₉ :=
    ((hmodm.of_dvd (dvd_mul_right _ _)).trans ht₀m₀).of_dvd (dvd_mul_right _ _) |>.trans htbase229
  have hgt229 : Nat.ModEq 229 (g t) (g t₂₂₉) :=
    ((Nat.ModEq.refl 16).mul (hmod229.pow 4)).add (Nat.ModEq.refl 1)
  have heq : (g t) ^ 114 % 229 = e := Eq.trans (hgt229.pow 114) ht₂₂₉
  have hnd229 : ¬ 229 ∣ g t := by
    intro hd
    have h0 : (g t) ^ 114 % 229 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow hd (by decide))
    omega
  have hndQ (q : ℕ) (hq : q ∈ Qsmall) : ¬ q ∣ g t := by
    have hqdvd : q ∣ Msmall := Finset.dvd_prod_of_mem id hq
    have hqm : q ∣ m := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hqdvd 229) _
    have hmodq : Nat.ModEq q t 0 :=
      (((hmodm.of_dvd hqm).trans (ht₀m₀.of_dvd (dvd_mul_of_dvd_right hqdvd 229))).trans
        (htbaseSmall.of_dvd hqdvd))
    intro hd
    have h1 : q ∣ g 0 := (gmod hmodq).mp hd
    exact (hQprime q hq).not_dvd_one h1
  have hPgood (p : ℕ) (hp : p ∈ P) : p ∣ g t ∧ ¬ p ^ 2 ∣ g t := by
    have hpm : p ^ 2 ∣ m :=
      dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun v : ℕ => v ^ 2) hp) _
    have hmodp2 : Nat.ModEq (p ^ 2) t (r p) := (hmodm.of_dvd hpm).trans (ht₀P p hp)
    have hmodp : Nat.ModEq p t (r p) := hmodp2.of_dvd (dvd_pow_self p (by decide))
    exact ⟨(gmod hmodp).mpr (hr p hp).1, mt (gmod hmodp2).mp (hr p hp).2⟩
  refine ⟨heq, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨hqPrime, hqdvd, -⟩ := Nat.mem_primeFactors.mp hq
    by_contra! hle
    by_cases h229 : q = 229
    · exact hnd229 (h229 ▸ hqdvd)
    · have hmem : q ∈ Qsmall :=
        mem_erase.mpr ⟨h229, mem_filter.mpr ⟨mem_Icc.mpr ⟨hqPrime.two_le, hle.trans (le_max_left _ _)⟩, hqPrime⟩⟩
      exact hndQ q hmem hqdvd
  · have hsub : P ⊆ (g t).primeFactors := by
      intro p hp
      exact Nat.mem_primeFactors.mpr ⟨(hP p hp).2.1, (hPgood p hp).1, by simp [g]⟩
    exact hPcard ▸ Finset.card_le_card hsub
  · intro q hqPrime hqm
    have hqm' : q ∣ 229 ∨ q ∣ Msmall ∨ q ∣ ∏ p ∈ P, p ^ 2 := by
      rcases hqPrime.dvd_mul.mp hqm with h1 | h2
      · rcases hqPrime.dvd_mul.mp h1 with h3 | h4
        · exact Or.inl h3
        · exact Or.inr (Or.inl h4)
      · exact Or.inr (Or.inr h2)
    rcases hqm' with h1 | h2 | h3
    · have hq229 : q = 229 := (Nat.prime_dvd_prime_iff_eq hqPrime h229p).mp h1
      subst q
      exact fun h => hnd229 ((dvd_pow_self 229 (by decide)).trans h)
    · obtain ⟨q', hq'mem, hqq'⟩ := prime_dvd_prod hqPrime Qsmall id h2
      have hqeq : q = q' := (Nat.prime_dvd_prime_iff_eq hqPrime (hQprime q' hq'mem)).mp hqq'
      subst q
      exact fun h => hndQ q' hq'mem ((dvd_pow_self q' (by decide)).trans h)
    · obtain ⟨p, hpMem, hqp2⟩ := prime_dvd_prod hqPrime P (fun v : ℕ => v ^ 2) h3
      have hqp : q ∣ p := hqPrime.dvd_of_dvd_pow hqp2
      have hqeq : q = p := (Nat.prime_dvd_prime_iff_eq hqPrime (hP p hpMem).2.1).mp hqp
      subst q
      exact (hPgood p hpMem).2

private theorem per_bounds (P : ℕ → Prop) [DecidablePred P] {m : ℕ}
    (hm : 0 < m) (per : ∀ i, P (i + m) ↔ P i) (T : ℕ) :
    let K := ((range m).filter P).card
    let C := ((Icc 1 T).filter P).card
    T / m * K ≤ C + 1 ∧ C ≤ (T / m + 1) * K := by
  let K := ((range m).filter P).card
  have hsum (i : ℕ) : ((range i).filter P).card =
      ∑ a ∈ range i, if P a then (1 : ℕ) else 0 := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  have hper (k i : ℕ) : P (k * m + i) ↔ P i := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, show k * m + m + i = k * m + i + m by omega, per, ih]
  have hblock (k : ℕ) : ((range (k * m)).filter P).card = k * K := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, hsum, Finset.sum_range_add, ← hsum, ih, Nat.succ_mul]
      congr 1
      dsimp only [K]
      rw [hsum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [hper]
  have h₁ : T / m * m ≤ T := Nat.div_mul_le_self T m
  have h₂ : T < (T / m + 1) * m := by
    rw [Nat.add_mul, Nat.one_mul]
    have ha := Nat.mod_add_div T m
    have hb := Nat.mod_lt T hm
    rw [Nat.mul_comm m] at ha
    omega
  constructor
  · have hsub : ((range (T / m * m)).filter P) ⊆ insert 0 ((Icc 1 T).filter P) := by
      intro i hi
      rcases mem_filter.mp hi with ⟨hi, hPi⟩
      by_cases hzero : i = 0
      · simp [hzero]
      · apply mem_insert_of_mem
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by have := mem_range.mp hi; omega⟩, hPi⟩
    have hcc := card_le_card hsub
    rw [hblock] at hcc
    exact hcc.trans (Finset.card_insert_le _ _)
  · have hsub : ((Icc 1 T).filter P) ⊆ (range ((T / m + 1) * m)).filter P := by
      intro i hi
      rcases mem_filter.mp hi with ⟨hi, hPi⟩
      exact mem_filter.mpr ⟨mem_range.mpr (lt_of_le_of_lt (mem_Icc.mp hi).2 h₂), hPi⟩
    exact (card_le_card hsub).trans_eq (hblock _)

private theorem residues (m : ℕ) [NeZero m] (P : ℕ → Prop) [DecidablePred P] :
    Nat.card {a : ZMod m // P a.val} = ((range m).filter P).card := by
  let e : {a : ZMod m // P a.val} ≃ ↥((range m).filter P) :=
    { toFun := fun x => ⟨x.val.val, mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _), x.property⟩⟩
      invFun := fun x => ⟨(x.val : ZMod m), by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp x.property).1)]
        exact (mem_filter.mp x.property).2⟩
      left_inv := by intro x; apply Subtype.ext; exact ZMod.natCast_zmod_val _
      right_inv := by
        intro x
        apply Subtype.ext
        exact (ZMod.val_natCast _ _).trans (Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp x.property).1)) }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

private theorem crt_count (m n : ℕ) [NeZero m] [NeZero n] (h : Nat.Coprime m n)
    (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    (hp : ∀ x, P (x % m) ↔ P x) (hq : ∀ x, Q (x % n) ↔ Q x) :
    ((range (m * n)).filter fun t => P t ∧ Q t).card =
      ((range m).filter P).card * ((range n).filter Q).card := by
  let e := ZMod.chineseRemainder h
  have he (x : ZMod (m * n)) : e x = ((x.val : ZMod m), (x.val : ZMod n)) := by
    have h' := map_natCast e x.val
    rw [ZMod.natCast_zmod_val] at h'
    exact h'
  have hiff (x : ZMod (m * n)) :
      (P x.val ∧ Q x.val) ↔ P (e x).1.val ∧ Q (e x).2.val := by
    simp only [he, ZMod.val_natCast, hp, hq]
  let e' : {x : ZMod (m * n) // P x.val ∧ Q x.val} ≃
      ({a : ZMod m // P a.val} × {b : ZMod n // Q b.val}) :=
    { toFun := fun x =>
        (⟨(e x.val).1, ((hiff x.val).mp x.property).1⟩,
         ⟨(e x.val).2, ((hiff x.val).mp x.property).2⟩)
      invFun := fun y => ⟨e.symm (y.1.val, y.2.val), (hiff _).mpr (by
        rw [e.apply_symm_apply]; exact ⟨y.1.property, y.2.property⟩)⟩
      left_inv := by intro x; apply Subtype.ext; simp
      right_inv := by intro y; apply Prod.ext <;> apply Subtype.ext <;> simp }
  rw [← residues (m * n), ← residues m, ← residues n, Nat.card_congr e', Nat.card_prod]

private def ok (s : Finset ℕ) (t : ℕ) : Prop := ∀ p ∈ s, ¬ p ^ 2 ∣ g t
private def modulus (s : Finset ℕ) := ∏ p ∈ s, p ^ 2

private theorem okmod (s : Finset ℕ) (x : ℕ) : ok s (x % modulus s) ↔ ok s x := by
  unfold ok
  apply forall_congr'
  intro p
  apply forall_congr'
  intro hp
  apply not_congr
  exact gmod (show Nat.ModEq (p ^ 2) (x % modulus s) x from
    Nat.mod_mod_of_dvd x (Finset.dvd_prod_of_mem (fun v : ℕ => v ^ 2) hp))

private theorem modulus_pos (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    0 < modulus s := Finset.prod_pos fun _ hp => pow_pos (hs _ hp).pos _

open scoped Classical in
private theorem crt_all (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    ((range (modulus s)).filter (ok s)).card =
      ∏ p ∈ s, ((range (p ^ 2)).filter fun t => ¬ p ^ 2 ∣ g t).card := by
  induction s using Finset.induction_on with
  | empty => simp [ok, modulus, Finset.filter_singleton]
  | insert p s hnot ih =>
    have hp := hs p (mem_insert_self _ _)
    have hs' : ∀ q ∈ s, Nat.Prime q := fun q hq => hs q (mem_insert_of_mem hq)
    have : NeZero (p ^ 2) := ⟨pow_ne_zero _ hp.ne_zero⟩
    have : NeZero (modulus s) := ⟨(modulus_pos s hs').ne'⟩
    have hco : Nat.Coprime (p ^ 2) (modulus s) := by
      apply Nat.Coprime.prod_right
      intro q hq
      have hne : p ≠ q := by rintro rfl; exact hnot hq
      exact (((Nat.coprime_primes hp (hs' _ hq)).mpr hne).pow_left _).pow_right _
    have heq : ok (insert p s) = (fun t => ¬ p ^ 2 ∣ g t ∧ ok s t) := by
      ext t
      simp [ok]
    have hm : modulus (insert p s) = p ^ 2 * modulus s := prod_insert hnot
    rw [hm, prod_insert hnot, ← ih hs']
    have hg (x : ℕ) : (¬ p ^ 2 ∣ g (x % (p ^ 2))) ↔ ¬ p ^ 2 ∣ g x :=
      not_congr (gmod (show Nat.ModEq (p ^ 2) (x % (p ^ 2)) x by
        exact Nat.mod_mod _ _))
    apply Eq.trans _ (crt_count _ _ hco (fun t => ¬ p ^ 2 ∣ g t) (ok s) hg (okmod s))
    congr 1
    ext t
    simp only [mem_filter, heq]

private theorem invsqBound (s : Finset ℕ) (B : ℕ) (hB : 0 < B) (hs : ∀ p ∈ s, B < p) :
    ∑ p ∈ s, (4 : ℝ) / (p : ℝ) ^ 2 ≤ 4 / (B : ℝ) := by
  classical
  let M := max B (s.sup id)
  have hsub : s ⊆ Ico (B + 1) (M + 1) := by
    intro p hp
    have h : p ≤ s.sup id := le_sup (f := id) hp
    exact mem_Ico.mpr ⟨hs p hp, Nat.lt_succ_of_le (h.trans (le_max_right _ _))⟩
  have hm : B + 1 ≤ M + 1 := Nat.succ_le_succ (le_max_left _ _)
  let f (n : ℕ) := -(4 : ℝ) / ((n : ℝ) - 1)
  calc
    _ ≤ ∑ p ∈ Ico (B + 1) (M + 1), (4 : ℝ) / (p : ℝ) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
    _ ≤ ∑ p ∈ Ico (B + 1) (M + 1), (f (p + 1) - f p) := by
      refine sum_le_sum fun p hp => ?_
      have h : 1 < p := by have := (mem_Ico.mp hp).1; omega
      have hp' : (1 : ℝ) < p := by exact_mod_cast h
      have h0 : 0 < (p : ℝ) - 1 := by linarith
      dsimp only [f]
      push_cast
      rw [add_sub_cancel_right]
      field_simp
      nlinarith
    _ = f (M + 1) - f (B + 1) := sum_Ico_sub f hm
    _ ≤ _ := by
      simp only [f, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, neg_div]
      linarith [show (0 : ℝ) ≤ 4 / (M : ℝ) by positivity]

private theorem one_sub_mass (s : Finset ℕ) (hs : ∀ p ∈ s, 2 ≤ p) :
    1 - ∑ p ∈ s, (4 : ℝ) / (p : ℝ) ^ 2 ≤ ∏ p ∈ s, (1 - (4 : ℝ) / (p : ℝ) ^ 2) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hnot ih =>
    have hi := ih (fun q hq => hs q (mem_insert_of_mem hq))
    have hp : (2 : ℝ) ≤ p := by exact_mod_cast hs p (mem_insert_self _ _)
    have h0 : (0 : ℝ) ≤ 1 - 4 / (p : ℝ) ^ 2 := by
      rw [sub_nonneg, div_le_one (by positivity)]
      nlinarith
    rw [sum_insert hnot, prod_insert hnot]
    apply le_trans _ (mul_le_mul_of_nonneg_left hi h0)
    have h1 : (0 : ℝ) ≤ (4 / (p : ℝ) ^ 2) * (∑ q ∈ s, (4 : ℝ) / (q : ℝ) ^ 2) :=
      mul_nonneg (by positivity) (sum_nonneg (by intros; positivity))
    linarith

private theorem prod_lower_three_fourths (s : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ p % 8 = 1) :
    (3 : ℝ) / 4 ≤ ∏ p ∈ s, (1 - (4 : ℝ) / (p : ℝ) ^ 2) := by
  classical
  have h₁ (p : ℕ) (hp : p ∈ s) : 17 ≤ p := by
    obtain ⟨hq, hr⟩ := hs p hp
    have := hq.two_le
    by_contra! h
    have h9 : p = 9 := by omega
    subst p
    exact (by decide : ¬ Nat.Prime 9) hq
  have hbound := invsqBound (s.erase 17) 17 (by decide) (by
    intro p hp
    have hh := h₁ p (mem_erase.mp hp).2
    have := (mem_erase.mp hp).1
    omega)
  have hsum : (∑ p ∈ s, (4 : ℝ) / (p : ℝ) ^ 2) ≤ 4 / (17 : ℝ) ^ 2 + 4 / 17 := by
    by_cases ht : 17 ∈ s
    · rw [← add_sum_erase _ _ ht]
      push_cast
      exact add_le_add_right hbound _
    · rw [erase_eq_of_notMem ht] at hbound
      norm_num at hbound ⊢
      linarith
  have hmass := one_sub_mass s (fun p hp => le_trans (by decide : 2 ≤ 17) (h₁ p hp))
  linarith [show (3 : ℝ) / 4 ≤ 1 - (4 / (17 : ℝ) ^ 2 + 4 / 17) by norm_num]

private def ps (L : ℕ) := (Icc 2 L).filter Nat.Prime
private def midPrimes (L T : ℕ) := (Ioc L (T / L)).filter Nat.Prime
private def hits (T p : ℕ) := (Icc 1 T).filter fun t => p ^ 2 ∣ g t
private def mid (L T : ℕ) := (midPrimes L T).biUnion (hits T)

private theorem hit_nat (T p : ℕ) (hp : Nat.Prime p) :
    (hits T p).card ≤ (T / (p ^ 2) + 1) * 4 := by
  have h := (per_bounds (fun t => p ^ 2 ∣ g t) (pow_pos hp.pos 2) (stepmod _) T).2
  apply h.trans
  apply Nat.mul_le_mul_left
  rw [localCount p hp]
  split <;> decide

private theorem hit_real (T p : ℕ) (hp : Nat.Prime p) :
    ((hits T p).card : ℝ) ≤ (T : ℝ) * (4 / (p : ℝ) ^ 2) + 4 := by
  have hc : ((hits T p).card : ℝ) ≤ (((T / (p ^ 2) : ℕ) : ℝ) + 1) * 4 := by
    exact_mod_cast hit_nat T p hp
  have hh : ((T / (p ^ 2) : ℕ) : ℝ) ≤ (T : ℝ) / (p : ℝ) ^ 2 := by
    rw [← Nat.cast_pow]
    exact Nat.cast_div_le
  calc
    _ ≤ ((T : ℝ) / (p : ℝ) ^ 2 + 1) * 4 := hc.trans (by gcongr)
    _ = _ := by ring

private theorem mid_bound (L T : ℕ) (hL : 0 < L) :
    ((mid L T).card : ℝ) ≤ (T : ℝ) * (8 / (L : ℝ)) := by
  let s := midPrimes L T
  have h₁ (p : ℕ) (hp : p ∈ s) :
      ((hits T p).card : ℝ) ≤ (T : ℝ) * (4 / (p : ℝ) ^ 2) + 4 :=
    hit_real T p (mem_filter.mp hp).2
  have h₂ : (s.card : ℝ) ≤ (T : ℝ) / L := by
    have h : s.card ≤ T / L := by
      apply (card_filter_le _ _).trans
      rw [Nat.card_Ioc]
      exact Nat.sub_le _ _
    exact (Nat.cast_le.mpr h).trans Nat.cast_div_le
  have h₃ := invsqBound s L hL (fun _ h => (mem_Ioc.mp (mem_filter.mp h).1).1)
  calc
    _ ≤ ((∑ p ∈ s, (hits T p).card : ℕ) : ℝ) :=
      Nat.cast_le.mpr card_biUnion_le
    _ = ∑ p ∈ s, ((hits T p).card : ℝ) := Nat.cast_sum _ _
    _ ≤ ∑ p ∈ s, ((T : ℝ) * (4 / (p : ℝ) ^ 2) + 4) := sum_le_sum h₁
    _ = (T : ℝ) * (∑ p ∈ s, (4 : ℝ) / (p : ℝ) ^ 2) + (s.card : ℝ) * 4 := by
      rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    _ ≤ (T : ℝ) * (4 / L) + ((T : ℝ) / L) * 4 := by gcongr
    _ = _ := by ring

open scoped Classical in
theorem main (B s e : ℕ) (he : e = 1 ∨ e = 228) :
    ∃ c : ℝ, 0 < c ∧ ∃ T₀ : ℕ, ∀ T ≥ T₀, c * (T : ℝ) ≤
      (((Finset.Icc 1 T).filter fun t =>
        Squarefree (g t) ∧ (∀ p ∈ (g t).primeFactors, B < p) ∧
        s ≤ (g t).primeFactors.card ∧ (g t) ^ 114 % 229 = e).card : ℝ) := by
  obtain ⟨m, t₀, hm, hgood⟩ := exists_good_ap B s e he
  let L := 40 * m
  have hL : 0 < L := by omega
  let Sout := (ps L).filter fun p => ¬ p ∣ m
  have hSoutP : ∀ p ∈ Sout, Nat.Prime p := fun p hp => (mem_filter.mp (mem_filter.mp hp).1).2
  have hMout_pos : 0 < modulus Sout := modulus_pos Sout hSoutP
  have hcop : Nat.Coprime m (modulus Sout) := by
    apply Nat.Coprime.prod_right
    intro p hp
    apply Nat.Coprime.pow_right
    exact ((hSoutP p hp).coprime_iff_not_dvd.mpr (mem_filter.mp hp).2).symm
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero (modulus Sout) := ⟨hMout_pos.ne'⟩
  let Mtot := m * modulus Sout
  have hMtot_pos : 0 < Mtot := Nat.mul_pos hm hMout_pos
  let Pap (t : ℕ) : Prop := t % m = t₀ % m ∧ ok Sout t
  have hPap_per : ∀ i, Pap (i + Mtot) ↔ Pap i := by
    intro i
    dsimp only [Pap]
    have h1 : (i + Mtot) % m = i % m := by
      dsimp only [Mtot]
      rw [Nat.add_mul_mod_self_left]
    have h2 : ok Sout (i + Mtot) ↔ ok Sout i := by
      rw [← okmod Sout (i + Mtot), show Mtot = modulus Sout * m by dsimp [Mtot]; ring,
        Nat.add_mul_mod_self_left, okmod]
    rw [h1, h2]
  have hKcard : ((range Mtot).filter Pap).card =
      ((range (modulus Sout)).filter (ok Sout)).card := by
    have hcrt := crt_count m (modulus Sout) hcop
      (fun t => t % m = t₀ % m) (ok Sout)
      (fun x => by rw [Nat.mod_mod]) (okmod Sout)
    have h1 : ((range m).filter fun t => t % m = t₀ % m).card = 1 := by
      have heq : (range m).filter (fun t => t % m = t₀ % m) = {t₀ % m} := by
        ext x
        simp only [mem_filter, mem_range, mem_singleton]
        constructor
        · rintro ⟨hx, hxm⟩
          rw [← Nat.mod_eq_of_lt hx, hxm]
        · rintro rfl
          exact ⟨Nat.mod_lt t₀ hm, Nat.mod_mod t₀ m⟩
      rw [heq, card_singleton]
    dsimp only [Mtot, Pap]
    rw [hcrt, h1, one_mul]
  let K := ((range Mtot).filter Pap).card
  have hratio : (3 : ℝ) / (4 * (m : ℝ)) ≤ (K : ℝ) / (Mtot : ℝ) := by
    have hprod : (((range (modulus Sout)).filter (ok Sout)).card : ℝ) / (modulus Sout : ℝ) =
        ∏ p ∈ Sout.filter (fun p => p % 8 = 1), (1 - (4 : ℝ) / (p : ℝ) ^ 2) := by
      rw [crt_all _ hSoutP, Finset.prod_filter (s := Sout) (p := fun p => p % 8 = 1),
        modulus, Nat.cast_prod, Nat.cast_prod, ← prod_div_distrib]
      refine prod_congr rfl fun p h => ?_
      have hh := card_filter_add_card_filter_not (s := range (p ^ 2)) (fun t => p ^ 2 ∣ g t)
      rw [localCount p (hSoutP p h), card_range] at hh
      have hc := congrArg Nat.cast (α := ℕ) (β := ℝ) hh
      have h0 := (hSoutP p h).pos
      have hp0 : (0 : ℝ) < p := by positivity
      split_ifs at * <;> push_cast at hc ⊢ <;> field_simp <;> linarith
    have h34 : (3 : ℝ) / 4 ≤ (((range (modulus Sout)).filter (ok Sout)).card : ℝ) / (modulus Sout : ℝ) := by
      rw [hprod]
      exact prod_lower_three_fourths _ fun p hp =>
        ⟨hSoutP p (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩
    have hmR : (0 : ℝ) < m := by positivity
    have hdiv := div_le_div_of_nonneg_right h34 hmR.le
    dsimp only [K, Mtot]
    rw [hKcard, Nat.cast_mul]
    calc
      (3 : ℝ) / (4 * (m : ℝ)) = (3 / 4 : ℝ) / (m : ℝ) := by ring
      _ ≤ ((((range (modulus Sout)).filter (ok Sout)).card : ℝ) / (modulus Sout : ℝ)) / (m : ℝ) := hdiv
      _ = (((range (modulus Sout)).filter (ok Sout)).card : ℝ) / ((m : ℝ) * (modulus Sout : ℝ)) := by ring
  obtain ⟨Mbig, hMbig⟩ := large Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul L hL
  let C₀ : ℕ := K + 1 + Mbig + 2
  refine ⟨1 / (4 * (m : ℝ)), by positivity, 4 * m * C₀, fun T hT => ?_⟩
  let A := (Icc 1 T).filter Pap
  let E := (Icc 1 T).filter fun t =>
    Squarefree (g t) ∧ (∀ p ∈ (g t).primeFactors, B < p) ∧
    s ≤ (g t).primeFactors.card ∧ (g t) ^ 114 % 229 = e
  let D := (Icc 1 T).filter (bigBad L)
  have hAsub : A ⊆ E ∪ mid L T ∪ D := by
    intro t ht
    obtain ⟨htIcc, htMod, htOk⟩ := mem_filter.mp ht
    obtain ⟨heq, hgtB, hcard, hndm⟩ := hgood t htMod
    by_cases hsq : Squarefree (g t)
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨htIcc, hsq, hgtB, hcard, heq⟩))
    · rw [Nat.squarefree_iff_prime_squarefree] at hsq
      push Not at hsq
      obtain ⟨p, hp, hd⟩ := hsq
      rw [← sq] at hd
      have hLp : L < p := by
        by_contra! hle
        by_cases hpm : p ∣ m
        · exact hndm p hp hpm hd
        · exact htOk p (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le, hle⟩, hp⟩, hpm⟩) hd
      by_cases hbig : t < L * p
      · exact mem_union_right _ (mem_filter.mpr ⟨htIcc, p, hp, hd, hbig⟩)
      · have hle : p ≤ T / L := (Nat.le_div_iff_mul_le hL).mpr (by
          rw [mul_comm]
          exact le_trans (le_of_not_gt hbig) (mem_Icc.mp htIcc).2)
        exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
          ⟨p, mem_filter.mpr ⟨mem_Ioc.mpr ⟨hLp, hle⟩, hp⟩, mem_filter.mpr ⟨htIcc, hd⟩⟩))
  have hAcard : A.card ≤ E.card + (mid L T).card + (Mbig + (T / L + 1) * 2) :=
    (card_le_card hAsub).trans ((card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) (hMbig T)))
  have hAcardR : (A.card : ℝ) ≤ (E.card : ℝ) + (T : ℝ) * (8 / (L : ℝ)) +
      ((Mbig : ℝ) + ((T : ℝ) / (L : ℝ) + 1) * 2) := by
    have h1 : (A.card : ℝ) ≤ (E.card : ℝ) + ((mid L T).card : ℝ) +
        ((Mbig : ℝ) + (((T / L : ℕ) : ℝ) + 1) * 2) := by exact_mod_cast hAcard
    have h2 := mid_bound L T hL
    have h3 : ((T / L : ℕ) : ℝ) ≤ (T : ℝ) / (L : ℝ) := Nat.cast_div_le
    linarith
  have hAlow : (T : ℝ) * ((K : ℝ) / (Mtot : ℝ)) - ((K : ℝ) + 1) ≤ (A.card : ℝ) := by
    have hpb := (per_bounds Pap hMtot_pos hPap_per T).1
    have hpbR : ((T / Mtot : ℕ) : ℝ) * (K : ℝ) ≤ (A.card : ℝ) + 1 := by exact_mod_cast hpb
    have hdiv : (T : ℝ) / (Mtot : ℝ) - 1 ≤ ((T / Mtot : ℕ) : ℝ) := by
      have ha := Nat.mod_add_div T Mtot
      have hb := Nat.mod_lt T hMtot_pos
      have hc : T < (T / Mtot + 1) * Mtot := by
        rw [Nat.add_mul, Nat.one_mul]
        rw [Nat.mul_comm Mtot] at ha
        omega
      have hcR : (T : ℝ) ≤ (((T / Mtot : ℕ) : ℝ) + 1) * (Mtot : ℝ) := by exact_mod_cast hc.le
      have hMpos : (0 : ℝ) < Mtot := by positivity
      rw [sub_le_iff_le_add, div_le_iff₀ hMpos]
      linarith
    have hKnonneg : (0 : ℝ) ≤ (K : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hdiv hKnonneg
    have hEq : (T : ℝ) / (Mtot : ℝ) * (K : ℝ) = (T : ℝ) * ((K : ℝ) / (Mtot : ℝ)) := by ring
    linarith
  have hLval : (L : ℝ) = 40 * (m : ℝ) := by exact_mod_cast rfl
  have hmR : (0 : ℝ) < m := by positivity
  have hT_bound : (C₀ : ℝ) ≤ (1 / (4 * (m : ℝ))) * (T : ℝ) := by
    have hTR : (4 * (m : ℝ)) * (C₀ : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    rw [one_div_mul_eq_div, le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (m : ℝ))]
    linarith
  have hC₀ : (C₀ : ℝ) = (K : ℝ) + 1 + (Mbig : ℝ) + 2 := by exact_mod_cast rfl
  have h34T : (3 : ℝ) / (4 * (m : ℝ)) * (T : ℝ) ≤ (T : ℝ) * ((K : ℝ) / (Mtot : ℝ)) := by
    have := mul_le_mul_of_nonneg_right hratio (Nat.cast_nonneg T)
    linarith
  have h10L : (T : ℝ) * (8 / (L : ℝ)) + ((T : ℝ) / (L : ℝ)) * 2 = (1 / (4 * (m : ℝ))) * (T : ℝ) := by
    rw [hLval]
    field_simp
    ring
  have h3eq : (3 : ℝ) / (4 * (m : ℝ)) * (T : ℝ) = 3 * ((1 / (4 * (m : ℝ))) * (T : ℝ)) := by ring
  change (1 / (4 * (m : ℝ))) * (T : ℝ) ≤ (E.card : ℝ)
  linarith

end QuarticPrescribedSign

theorem Conjectures.QuadraticPrimes.QuarticPrescribedSignManyFactors : (by
  classical
  exact
    let g := fun t : ℕ => 16*t^4+1

    ∀ B s : ℕ, ∀ e : ℕ, e = 1 ∨ e = 228 →
    ∃ c : ℝ, 0 < c ∧ ∃ T₀ : ℕ, ∀ T ≥ T₀, c * (T : ℝ) ≤

      (((Finset.Icc 1 T).filter fun t =>
        Squarefree (g t) ∧ (∀ p ∈ (g t).primeFactors, B < p) ∧
        s ≤ (g t).primeFactors.card ∧ (g t)^114 % 229 = e).card : ℝ)) := by
  exact QuarticPrescribedSign.main
