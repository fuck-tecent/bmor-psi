import Mathlib
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul
import Conjectures.Erdos.P145.AbcAP

open Polynomial Filter Finset Erdos145
open scoped Topology
namespace WaveSix

-- Generalize the Belyi argument of Conjectures.Erdos.P145.AbcAP to a marked polynomial.
theorem abc_product_bound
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
  obtain ⟨W,hW⟩ := hdiv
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
  have hρP : (rad (A * N * (A + N)) : ℝ) * ((p : ℝ)) ≤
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


def g (t : ℕ) : ℕ := 16*t^4+1
private noncomputable def shift (i : ℕ) : ℚ[X] := (2 * (X + C (i : ℚ))) ^ 4 + 1

private theorem shift_sep (i : ℕ) : (shift i).Separable := by
  refine ⟨1, -(X + C (i : ℚ)) * C (1/4 : ℚ), ?_⟩
  simp only [shift, derivative_add, derivative_pow, derivative_mul, derivative_X,
    derivative_C, derivative_one, derivative_ofNat, Nat.cast_ofNat]
  have h : C (4:ℚ) * C (1/4 : ℚ) = 1 := by rw [← map_mul]; norm_num
  linear_combination -16 * (X + C (i : ℚ)) ^ 4 * h

private theorem pair_poly {R : Type*} [CommRing R] (x y : R)
    (h : IsUnit ((x-y) * ((x-y)^4+16) * ((x-y)^4-4))) :
    IsCoprime (x^4+1) (y^4+1) := by
  let u := -((x-y)^3+(x-y)^2*(2*x)+(x-y)*(2*x)^2+(2*x)^3)
  let v := 5*x^2 - 4*x*y + y^2
  let a := u*v + (x-y)*(16*((x-y)^4-4)-4*(x+y)*u)
  obtain ⟨w,hw⟩ := h.exists_right_inv
  refine ⟨w*a, -(w*(u*v)), ?_⟩
  apply Eq.trans _ hw
  dsimp [a,u,v]
  ring

private theorem shift_coprime (i j : ℕ) (hij : i ≠ j) : IsCoprime (shift i) (shift j) := by
  apply pair_poly
  let d : ℚ := 2 * ((i : ℚ) - j)
  rw [show 2 * (X + C (i : ℚ)) - 2 * (X + C (j : ℚ)) = C d by
    simp [d,C_ofNat]; ring]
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
  have hu : IsUnit (d * (d^4+16) * (d^4-4)) :=
    isUnit_iff_ne_zero.mpr (mul_ne_zero (mul_ne_zero hd0 (by linarith)) (by linarith))
  simpa [C_ofNat] using hu.map (C : ℚ →+* ℚ[X])

private theorem tripleBound
    (abc : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
      ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
      (c : ℝ) < K * (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (1 + ε))
    (i j k : ℕ) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    ∃ C : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ p q r : ℕ,
      p.Prime → q.Prime → r.Prime →
      p^2 ∣ g (n+i) → q^2 ∣ g (n+j) → r^2 ∣ g (n+k) →
      (p : ℝ) * q * r ≤ C * (n : ℝ)^2 := by
  let H := shift i * shift j * shift k
  let F := fun n => g (n+i) * g (n+j) * g (n+k)
  have heval : ∀ n : ℕ, H.eval (n : ℚ) = (F n : ℚ) := by
    intro n
    simp [H,F,shift,g]
    ring
  have hs : H.Separable := by
    apply Separable.mul
    · exact Separable.mul (shift_sep i) (shift_sep j) (shift_coprime _ _ hij)
    · exact shift_sep k
    · exact (shift_coprime i k hik).mul_left (shift_coprime j k hjk)
  obtain ⟨C,N,h⟩ := abc_product_bound abc H F heval hs
  refine ⟨C,N,fun n hn p q r hp hq hr hp' hq' hr' => ?_⟩
  have hmul : rad (F n) * (p*q*r) ≤ F n := by
    dsimp only [F]
    calc
      _ ≤ (rad (g (n+i)) * rad (g (n+j)) * rad (g (n+k))) * (p*q*r) :=
        Nat.mul_le_mul_right _ ((rad_mul_le _ _).trans (Nat.mul_le_mul_right _ (rad_mul_le _ _)))
      _ = (rad (g (n+i)) * p) * (rad (g (n+j)) * q) * (rad (g (n+k)) * r) := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (rad_mul_prime_le hp hp' (by simp [g]))
        (rad_mul_prime_le hq hq' (by simp [g]))) (rad_mul_prime_le hr hr' (by simp [g]))
  have h1 : 1 ≤ p*q*r := Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos
  simpa only [Nat.cast_mul] using h n hn _ h1 hmul

private def bigBad (B t : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ g t ∧ t < B*p

private theorem blocks
    (abc : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
      ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
      (c : ℝ) < K * (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (1 + ε))
    (B : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ i j k : Fin B, i ≠ j → j ≠ k → i ≠ k →
      bigBad B (n+i) → bigBad B (n+j) → ¬ bigBad B (n+k) := by
  classical
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  apply eventually_all.mpr
  intro k
  by_cases h : i ≠ j ∧ j ≠ k ∧ i ≠ k
  · obtain ⟨C,N,hc⟩ := tripleBound abc i j k (Fin.val_ne_of_ne h.1)
      (Fin.val_ne_of_ne h.2.1) (Fin.val_ne_of_ne h.2.2)
    filter_upwards [eventually_ge_atTop N, eventually_gt_atTop ⌈C*(B:ℝ)^3⌉₊] with n hn hn'
    rintro _ _ _ ⟨p,hp,dp,ep⟩ ⟨q,hq,dq,eq⟩ ⟨r,hr,dr,er⟩
    have h1 : C*(B:ℝ)^3 < n := (Nat.le_ceil _).trans_lt (by exact_mod_cast hn')
    have h2 : n^3 ≤ B^3*(p*q*r) := by
      rw [show B^3*(p*q*r) = B*p*(B*q)*(B*r) by ring, pow_succ, sq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    have h3 : (n:ℝ)^3 ≤ (B:ℝ)^3*((p:ℝ)*q*r) := by exact_mod_cast h2
    have hn0 : 0 < n := by omega
    have ha := mul_le_mul_of_nonneg_left (hc n hn p q r hp hq hr dp dq dr)
      (by positivity : (0:ℝ) ≤ (B:ℝ)^3)
    have hb := mul_lt_mul_of_pos_right h1 (by positivity : (0:ℝ) < (n:ℝ)^2)
    linarith
  · exact Eventually.of_forall fun _ hij hjk hik => (h ⟨hij,hjk,hik⟩).elim

open scoped Classical in
private theorem large
    (abc : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
      ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
      (c : ℝ) < K * (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (1 + ε))
    (B : ℕ) (hB : 0 < B) :
    ∃ M : ℕ, ∀ T : ℕ, ((Icc 1 T).filter (bigBad B)).card ≤ M + (T/B+1)*2 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (blocks abc B)
  let A (n : ℕ) := (Ico n (n+B)).filter (bigBad B)
  have hb (n : ℕ) (hn : N ≤ n) : (A n).card ≤ 2 := by
    have hf (t : ℕ) (ht : t ∈ A n) : ∃ i : Fin B, t = n + i := by
      obtain ⟨ha,hb⟩ := mem_Ico.mp (mem_filter.mp ht).1
      exact ⟨⟨t-n,by omega⟩, by simp; omega⟩
    by_contra! h
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (A n).card by omega)
    obtain ⟨y,hy,hy'⟩ := Finset.not_subset.mp (show ¬ A n ⊆ {x} from fun hs => by
      have := card_le_card hs; simp at this; omega)
    obtain ⟨z,hz,hz'⟩ := Finset.not_subset.mp (show ¬ A n ⊆ {x,y} from fun hs => by
      have := (card_le_card hs).trans (card_insert_le _ _); simp at this; omega)
    simp only [mem_insert, mem_singleton, not_or] at hy' hz'
    obtain ⟨i,rfl⟩ := hf x hx
    obtain ⟨j,rfl⟩ := hf y hy
    obtain ⟨k,rfl⟩ := hf z hz
    exact hN n hn i j k (by rintro rfl; exact hy' rfl)
      (by rintro rfl; exact hz'.2 rfl) (by rintro rfl; exact hz'.1 rfl)
      (mem_filter.mp hx).2 (mem_filter.mp hy).2 (mem_filter.mp hz).2
  refine ⟨N+B,fun T => ?_⟩
  let s := (range (T/B+1)).filter fun m => N ≤ m*B
  have hsub : (Icc 1 T).filter (bigBad B) ⊆
      range (N+B) ∪ s.biUnion (fun m => A (m*B)) := by
    intro t ht
    obtain ⟨hT,h⟩ := mem_filter.mp ht
    have h₁ := Nat.div_mul_le_self t B
    have h₂ := Nat.mod_add_div t B
    rw [Nat.mul_comm B] at h₂
    have h₃ := Nat.mod_lt t hB
    by_cases hn : N ≤ t/B*B
    · exact mem_union_right _ (mem_biUnion.mpr ⟨t/B, mem_filter.mpr
        ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Icc.mp hT).2)), hn⟩,
        mem_filter.mpr ⟨mem_Ico.mpr ⟨h₁,by omega⟩, h⟩⟩)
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

end WaveSix

namespace WaveSix
private def rootUnit {R : Type*} [CommRing R] (x : R) (h : x^4 = -1) : Rˣ :=
  Units.mkOfMulEqOne x (-(x^3)) (by calc
    x * -(x^3) = -(x^4) := by ring
    _ = 1 := by rw [h, neg_neg])

private def rootsEquiv (q : ℕ) [NeZero q] (hc : Nat.Coprime 2 q) :
    {t // t ∈ (Finset.range q).filter (fun t => q ∣ g t)} ≃
    {u : (ZMod q)ˣ // u ^ 4 = -1} := by
  let e := ZMod.unitOfCoprime 2 hc
  have he : (e : ZMod q) = 2 := by norm_num [e]
  have hf (t : ℕ) : q ∣ g t ↔ (2 * (t : ZMod q)) ^ 4 = -1 := by
    have hv : ((g t : ℕ) : ZMod q) = (2 * (t : ZMod q))^4 + 1 := by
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
    rw [ZMod.natCast_zmod_val, ← he, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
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
  have hnegpow : (-1 : G)^2 = 1 := by apply Units.ext; norm_num
  have hord2 (v : G) (hv : v^2 = 1) (hv' : v ≠ 1) : orderOf v = 2 := by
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
    have h8 : u^8 = 1 := by rw [show 8 = 4*2 by decide, pow_mul, h]; exact hnegpow
    have hd := orderOf_dvd_of_pow_eq_one h8
    have hb := Nat.le_of_dvd (by decide : 0 < 8) hd
    have hn : ¬ orderOf u ∣ 4 := by
      rintro ⟨k, hk⟩
      apply hne
      rw [← h, hk, pow_mul, pow_orderOf_eq_one, one_pow]
    interval_cases hh : orderOf u <;> (first | rfl | solve | norm_num [hh] at hd | norm_num [hh] at hn)
  · intro h
    have h8 : u^8 = 1 := by simpa [h] using pow_orderOf_eq_one u
    have h4 : u^4 ≠ 1 := by
      intro h4
      have hd := orderOf_dvd_of_pow_eq_one h4
      norm_num [h] at hd
    have h42 : (u^4)^2 = 1 := by rw [← pow_mul]; exact h8
    exact congrArg Subtype.val (huniq ⟨u^4, hord2 _ h42 h4⟩ ⟨-1, hno⟩)

theorem localCount (p : ℕ) (hp : p.Prime) :
    ((Finset.range (p^2)).filter fun t => p^2 ∣ g t).card = if p % 8 = 1 then 4 else 0 := by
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
  let q := p^2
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
      rw [Nat.card_eq_fintype_card,Fintype.card_coe]
    _ = Nat.card {u : (ZMod q)ˣ // orderOf u = 8} := Nat.card_congr ((rootsEquiv q (hcp.pow_right 2)).trans e')
    _ = _ := by rw [cyclicCount]; simp only [h₈, show Nat.totient 8 = 4 by decide]
end WaveSix

open Finset Filter
open scoped Topology
namespace WaveSix

private theorem per_bounds (P : ℕ → Prop) [DecidablePred P] {m : ℕ}
    (hm : 0 < m) (per : ∀ i, P (i + m) ↔ P i) (T : ℕ) :
    let K := ((range m).filter P).card
    let C := ((Icc 1 T).filter P).card
    T/m*K ≤ C+1 ∧ C ≤ (T/m+1)*K := by
  let K := ((range m).filter P).card
  have hsum (i : ℕ) : ((range i).filter P).card =
      ∑ a ∈ range i, if P a then (1 : ℕ) else 0 := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  have hper (k i : ℕ) : P (k*m+i) ↔ P i := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, show k*m+m+i=k*m+i+m by omega, per, ih]
  have hblock (k : ℕ) : ((range (k*m)).filter P).card = k*K := by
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
  have h₁ : T/m*m ≤ T := Nat.div_mul_le_self T m
  have h₂ : T < (T/m+1)*m := by
    rw [Nat.add_mul, Nat.one_mul]
    have ha := Nat.mod_add_div T m
    have hb := Nat.mod_lt T hm
    rw [Nat.mul_comm m] at ha
    omega
  constructor
  · have hsub : ((range (T/m*m)).filter P) ⊆ insert 0 ((Icc 1 T).filter P) := by
      intro i hi
      rcases mem_filter.mp hi with ⟨hi,hPi⟩
      by_cases hzero : i=0
      · simp [hzero]
      · apply mem_insert_of_mem
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by have := mem_range.mp hi; omega⟩, hPi⟩
    have hcc := card_le_card hsub
    rw [hblock] at hcc
    exact hcc.trans (Finset.card_insert_le _ _)
  · have hsub : ((Icc 1 T).filter P) ⊆ (range ((T/m+1)*m)).filter P := by
      intro i hi
      rcases mem_filter.mp hi with ⟨hi,hPi⟩
      exact mem_filter.mpr ⟨mem_range.mpr (lt_of_le_of_lt (mem_Icc.mp hi).2 h₂), hPi⟩
    exact (card_le_card hsub).trans_eq (hblock _)

private theorem zero_ratio (x : ℝ) : Tendsto (fun T : ℕ => x / (T : ℝ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

private theorem per_density (P : ℕ → Prop) [DecidablePred P] {m : ℕ}
    (hm : 0 < m) (per : ∀ i, P (i + m) ↔ P i) :
    Tendsto (fun T : ℕ => (((Icc 1 T).filter P).card : ℝ) / T)
      atTop (𝓝 ((((range m).filter P).card : ℝ) / m)) := by
  let K := ((range m).filter P).card
  let C (T : ℕ) := ((Icc 1 T).filter P).card
  change Tendsto (fun T : ℕ => (C T : ℝ) / T) atTop (𝓝 ((K : ℝ) / m))
  have hmr : (0 : ℝ) < m := by positivity
  have hb : ∀ᶠ T : ℕ in atTop,
      (K:ℝ)/m - ((K:ℝ)+1)/T ≤ (C T:ℝ)/T ∧ (C T:ℝ)/T ≤ (K:ℝ)/m + (K:ℝ)/T := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with T hT
    have htr : (0:ℝ) < T := by positivity
    let q := T/m
    obtain ⟨l,u⟩ := per_bounds P hm per T
    have a : (m:ℝ)*q ≤ T := by exact_mod_cast Nat.mul_div_le T m
    have b : (T:ℝ) ≤ m*((q:ℝ)+1) := by
      have ha := Nat.mod_add_div T m
      have hb := Nat.mod_lt T hm
      have h : T ≤ m*(q+1) := by dsimp [q]; rw [Nat.mul_add,Nat.mul_one]; omega
      exact_mod_cast h
    have L : (q:ℝ)*K ≤ (C T:ℝ)+1 := by exact_mod_cast l
    have U : (C T:ℝ) ≤ ((q:ℝ)+1)*K := by exact_mod_cast u
    have h₁ := mul_le_mul_of_nonneg_right b (Nat.cast_nonneg K : (0:ℝ)≤K)
    have h₂ := mul_le_mul_of_nonneg_right a (Nat.cast_nonneg K : (0:ℝ)≤K)
    have h₃ := mul_le_mul_of_nonneg_left L hmr.le
    have h₄ := mul_le_mul_of_nonneg_left U hmr.le
    constructor <;> field_simp <;> linarith
  have hconst : Tendsto (fun _ : ℕ => (K:ℝ)/m) atTop (𝓝 ((K:ℝ)/m)) := tendsto_const_nhds
  have h1 := hconst.sub (zero_ratio ((K:ℝ)+1))
  have h2 := hconst.add (zero_ratio K)
  rw [sub_zero] at h1
  rw [add_zero] at h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2
    (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2)

private theorem gmod {d a b : ℕ} (h : Nat.ModEq d a b) : d ∣ g a ↔ d ∣ g b :=
  (((Nat.ModEq.refl 16).mul (h.pow 4)).add (Nat.ModEq.refl 1)).dvd_iff (dvd_refl d)

private theorem stepmod (d t : ℕ) : d ∣ g (t+d) ↔ d ∣ g t :=
  gmod (show (t+d) % d = t % d by simp)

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
    ((range (m*n)).filter fun t => P t ∧ Q t).card =
      ((range m).filter P).card * ((range n).filter Q).card := by
  let e := ZMod.chineseRemainder h
  have he (x : ZMod (m*n)) : e x = ((x.val : ZMod m), (x.val : ZMod n)) := by
    have h' := map_natCast e x.val
    rw [ZMod.natCast_zmod_val] at h'
    exact h'
  have hiff (x : ZMod (m*n)) :
      (P x.val ∧ Q x.val) ↔ P (e x).1.val ∧ Q (e x).2.val := by
    simp only [he, ZMod.val_natCast, hp, hq]
  let e' : {x : ZMod (m*n) // P x.val ∧ Q x.val} ≃
      ({a : ZMod m // P a.val} × {b : ZMod n // Q b.val}) :=
    { toFun := fun x =>
        (⟨(e x.val).1, ((hiff x.val).mp x.property).1⟩,
         ⟨(e x.val).2, ((hiff x.val).mp x.property).2⟩)
      invFun := fun y => ⟨e.symm (y.1.val,y.2.val), (hiff _).mpr (by
        rw [e.apply_symm_apply]; exact ⟨y.1.property,y.2.property⟩)⟩
      left_inv := by intro x; apply Subtype.ext; simp
      right_inv := by intro y; apply Prod.ext <;> apply Subtype.ext <;> simp }
  rw [← residues (m*n), ← residues m, ← residues n, Nat.card_congr e', Nat.card_prod]

def ok (s : Finset ℕ) (t : ℕ) : Prop := ∀ p ∈ s, ¬p^2 ∣ g t
private def modulus (s : Finset ℕ) := ∏ p ∈ s, p^2

private theorem okmod (s : Finset ℕ) (x : ℕ) : ok s (x % modulus s) ↔ ok s x := by
  unfold ok
  apply forall_congr'
  intro p
  apply forall_congr'
  intro hp
  apply not_congr
  exact gmod (show Nat.ModEq (p^2) (x % modulus s) x from
    Nat.mod_mod_of_dvd x (Finset.dvd_prod_of_mem (fun v : ℕ => v^2) hp))

private theorem modulus_pos (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    0 < modulus s := Finset.prod_pos fun _ hp => pow_pos (hs _ hp).pos _

open scoped Classical in
private theorem crt_all (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    ((range (modulus s)).filter (ok s)).card =
      ∏ p ∈ s, ((range (p^2)).filter fun t => ¬p^2 ∣ g t).card := by
  induction s using Finset.induction_on with
  | empty => simp [ok,modulus, Finset.filter_singleton]
  | insert p s hnot ih =>
    have hp := hs p (mem_insert_self _ _)
    have hs' : ∀ q ∈ s, Nat.Prime q := fun q hq => hs q (mem_insert_of_mem hq)
    have : NeZero (p^2) := ⟨pow_ne_zero _ hp.ne_zero⟩
    have : NeZero (modulus s) := ⟨(modulus_pos s hs').ne'⟩
    have hco : Nat.Coprime (p^2) (modulus s) := by
      apply Nat.Coprime.prod_right
      intro q hq
      have hne : p ≠ q := by rintro rfl; exact hnot hq
      exact (((Nat.coprime_primes hp (hs' _ hq)).mpr hne).pow_left _).pow_right _
    have heq : ok (insert p s) = (fun t => ¬p^2 ∣ g t ∧ ok s t) := by
      ext t
      simp [ok]
    have hm : modulus (insert p s) = p^2 * modulus s := prod_insert hnot
    rw [hm, prod_insert hnot, ← ih hs']
    have hg (x : ℕ) : (¬p^2 ∣ g (x % (p^2))) ↔ ¬p^2 ∣ g x :=
      not_congr (gmod (show Nat.ModEq (p^2) (x % (p^2)) x by
        exact Nat.mod_mod _ _))
    apply Eq.trans _ (crt_count _ _ hco (fun t => ¬p^2 ∣ g t) (ok s) hg (okmod s))
    congr 1
    ext t
    simp only [mem_filter, heq]

noncomputable def c (B : ℕ) : ℝ :=
  ∏ p ∈ (Icc 2 B).filter (fun p => Nat.Prime p ∧ p % 8=1), (1 - 4/(p : ℝ)^2)
def ps (B : ℕ) := (Icc 2 B).filter Nat.Prime
open scoped Classical in
noncomputable def rough (B T : ℕ) : ℝ :=
  (((Icc 1 T).filter (ok (ps B))).card : ℝ) / T

private theorem fixed (B : ℕ) : Tendsto (rough B) atTop (𝓝 (c B)) := by
  classical
  have hp : ∀ p ∈ ps B, Nat.Prime p := fun _ h => (mem_filter.mp h).2
  have hper : ∀ i, ok (ps B) (i + modulus (ps B)) ↔ ok (ps B) i := by
    intro i
    rw [← okmod (ps B) (i + modulus (ps B)), Nat.add_mod_right, okmod]
  have ht := per_density (ok (ps B)) (modulus_pos _ hp) hper
  have hprod : (((range (modulus (ps B))).filter (ok (ps B))).card : ℝ) / modulus (ps B) =
      c B := by
    rw [crt_all _ hp]
    have he : (Icc 2 B).filter (fun p => Nat.Prime p ∧ p % 8=1) = (ps B).filter (fun p => p % 8=1) := by
      rw [ps,filter_filter]
    rw [c, he, prod_filter, modulus, Nat.cast_prod, Nat.cast_prod, ← prod_div_distrib]
    refine prod_congr rfl fun p h => ?_
    have hh := card_filter_add_card_filter_not (s := range (p^2)) (fun t => p^2 ∣ g t)
    rw [localCount p (hp p h),card_range] at hh
    have hc := congrArg Nat.cast (α := ℕ) (β := ℝ) hh
    have h0 := (hp p h).pos
    have hp0 : (0:ℝ) < p := by positivity
    split_ifs at * <;> push_cast at hc ⊢ <;> field_simp <;> linarith
  rw [hprod] at ht
  exact ht

private theorem invsqBound (s : Finset ℕ) (B : ℕ) (hB : 0 < B) (hs : ∀ p ∈ s, B < p) :
    ∑ p ∈ s, (4 : ℝ)/(p:ℝ)^2 ≤ 4/(B:ℝ) := by
  classical
  let M := max B (s.sup id)
  have hsub : s ⊆ Ico (B+1) (M+1) := by
    intro p hp
    have h : p ≤ s.sup id := le_sup (f := id) hp
    exact mem_Ico.mpr ⟨hs p hp,Nat.lt_succ_of_le (h.trans (le_max_right _ _))⟩
  have hm : B+1 ≤ M+1 := Nat.succ_le_succ (le_max_left _ _)
  let f (n : ℕ) := -(4 : ℝ)/((n:ℝ)-1)
  calc
    _ ≤ ∑ p ∈ Ico (B+1) (M+1), (4:ℝ)/(p:ℝ)^2 :=
      sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
    _ ≤ ∑ p ∈ Ico (B+1) (M+1), (f (p+1) - f p) := by
      refine sum_le_sum fun p hp => ?_
      have h : 1 < p := by have := (mem_Ico.mp hp).1; omega
      have hp' : (1:ℝ) < p := by exact_mod_cast h
      have h0 : 0 < (p:ℝ)-1 := by linarith
      dsimp only [f]
      push_cast
      rw [add_sub_cancel_right]
      field_simp
      nlinarith
    _ = f (M+1) - f (B+1) := sum_Ico_sub f hm
    _ ≤ _ := by
      simp only [f,Nat.cast_add,Nat.cast_one, add_sub_cancel_right,neg_div]
      linarith [show (0:ℝ) ≤ 4/(M:ℝ) by positivity]

private theorem one_sub_mass (s : Finset ℕ) (hs : ∀ p ∈ s, 2 ≤ p) :
    1 - ∑ p ∈ s, (4:ℝ)/(p:ℝ)^2 ≤ ∏ p ∈ s, (1 - (4:ℝ)/(p:ℝ)^2) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hnot ih =>
    have hi := ih (fun q hq => hs q (mem_insert_of_mem hq))
    have hp : (2:ℝ) ≤ p := by exact_mod_cast hs p (mem_insert_self _ _)
    have h0 : (0:ℝ) ≤ 1 - 4/(p:ℝ)^2 := by
      rw [sub_nonneg, div_le_one (by positivity)]
      nlinarith
    rw [sum_insert hnot,prod_insert hnot]
    apply le_trans _ (mul_le_mul_of_nonneg_left hi h0)
    have h1 : (0:ℝ) ≤ (4/(p:ℝ)^2) * (∑ q ∈ s, (4:ℝ)/(q:ℝ)^2) :=
      mul_nonneg (by positivity) (sum_nonneg (by intros; positivity))
    linarith

private theorem productLimit : ∃ d : ℝ, 3/4 < d ∧ Tendsto c atTop (𝓝 d) := by
  let S (B : ℕ) := (Icc 2 B).filter (fun p => Nat.Prime p ∧ p % 8=1)
  have h₁ (B : ℕ) (p : ℕ) (hp : p ∈ S B) : 17 ≤ p := by
    obtain ⟨hp,hq,hr⟩ := mem_filter.mp hp
    have := (mem_Icc.mp hp).1
    by_contra! h
    have h9 : p = 9 := by omega
    subst p
    exact (by decide : ¬ Nat.Prime 9) hq
  have hlo (B : ℕ) : 1 - 4/(17:ℝ)^2 - 4/17 ≤ c B := by
    let s := S B
    have hbound := invsqBound (s.erase 17) 17 (by decide) (by
      intro p hp
      have hh := h₁ B p (mem_erase.mp hp).2
      have := (mem_erase.mp hp).1
      omega)
    have h : (∑ p ∈ s, (4:ℝ)/(p:ℝ)^2) ≤ 4/(17:ℝ)^2+4/17 := by
      by_cases ht : 17 ∈ s
      · rw [← add_sum_erase _ _ ht]
        push_cast
        exact add_le_add_right hbound _
      · rw [erase_eq_of_notMem ht] at hbound
        norm_num at hbound ⊢
        linarith
    apply le_trans _ (one_sub_mass s (by
      intro p hp
      exact le_trans (by decide : 2 ≤ 17) (h₁ B p hp)))
    linarith
  have hanti : Antitone c := by
    intro a b hab
    have hsub : S a ⊆ S b := by
      intro p hp
      obtain ⟨hp,hq⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hp).1, (mem_Icc.mp hp).2.trans hab⟩, hq⟩
    apply prod_le_prod_of_subset_of_le_one₀ hsub
    · intro p hp
      have h : (17:ℝ) ≤ p := by exact_mod_cast h₁ b p hp
      rw [sub_nonneg,div_le_one (by positivity)]
      nlinarith
    · intro p _ _
      exact sub_le_self _ (by positivity)
  refine ⟨⨅ B, c B, lt_of_lt_of_le ?_ (le_ciInf hlo), tendsto_atTop_ciInf hanti ?_⟩
  · norm_num
  · exact ⟨_, by rintro _ ⟨B,rfl⟩; exact hlo B⟩

private def midPrimes (B T : ℕ) := (Ioc B (T/B)).filter Nat.Prime
private def hits (T p : ℕ) := (Icc 1 T).filter fun t => p^2 ∣ g t
private def mid (B T : ℕ) := (midPrimes B T).biUnion (hits T)

private theorem hit_nat (T p : ℕ) (hp : Nat.Prime p) :
    (hits T p).card ≤ (T/(p^2)+1)*4 := by
  have h := (per_bounds (fun t => p^2 ∣ g t) (pow_pos hp.pos 2) (stepmod _) T).2
  apply h.trans
  apply Nat.mul_le_mul_left
  rw [localCount p hp]
  split <;> decide

private theorem hit_real (T p : ℕ) (hp : Nat.Prime p) :
    ((hits T p).card : ℝ) ≤ (T:ℝ)*(4/(p:ℝ)^2)+4 := by
  have hc : ((hits T p).card : ℝ) ≤ (((T/(p^2):ℕ):ℝ)+1)*4 := by
    exact_mod_cast hit_nat T p hp
  have hh : ((T/(p^2) : ℕ):ℝ) ≤ (T:ℝ)/(p:ℝ)^2 := by
    rw [← Nat.cast_pow]
    exact Nat.cast_div_le
  calc
    _ ≤ ((T:ℝ)/(p:ℝ)^2+1)*4 := hc.trans (by gcongr)
    _ = _ := by ring

private theorem mid_bound (B T : ℕ) (hB : 0 < B) :
    ((mid B T).card : ℝ) ≤ (T:ℝ)*(8/B) := by
  let s := midPrimes B T
  have h₁ (p : ℕ) (hp : p ∈ s) :
      ((hits T p).card : ℝ) ≤ (T:ℝ)*(4/(p:ℝ)^2)+4 :=
    hit_real T p (mem_filter.mp hp).2
  have h₂ : (s.card:ℝ) ≤ (T:ℝ)/B := by
    have h : s.card ≤ T/B := by
      apply (card_filter_le _ _).trans
      rw [Nat.card_Ioc]
      exact Nat.sub_le _ _
    exact (Nat.cast_le.mpr h).trans Nat.cast_div_le
  have h₃ := invsqBound s B hB (fun _ h => (mem_Ioc.mp (mem_filter.mp h).1).1)
  calc
    _ ≤ ((∑ p ∈ s, (hits T p).card : ℕ) : ℝ) :=
      Nat.cast_le.mpr card_biUnion_le
    _ = ∑ p ∈ s, ((hits T p).card:ℝ) := Nat.cast_sum _ _
    _ ≤ ∑ p ∈ s, ((T:ℝ)*(4/(p:ℝ)^2)+4) := sum_le_sum h₁
    _ = (T:ℝ)*(∑ p ∈ s, (4:ℝ)/(p:ℝ)^2) + (s.card:ℝ)*4 := by
      rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    _ ≤ (T:ℝ)*(4/B) + ((T:ℝ)/B)*4 := by gcongr
    _ = _ := by ring

open scoped Classical in
noncomputable def sqratio (T : ℕ) : ℝ :=
  (((Icc 1 T).filter fun t => Squarefree (g t)).card : ℝ) / T

private theorem ratioBounds (B : ℕ) (hB : 0 < B) :
    ∃ M : ℝ, ∀ T : ℕ, 0 < T →
      rough B T - 10/(B:ℝ) - M/T ≤ sqratio T ∧ sqratio T ≤ rough B T := by
  classical
  obtain ⟨M,hM⟩ := large Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul B hB
  refine ⟨(M:ℝ)+2, fun T hT => ?_⟩
  let A := (Icc 1 T).filter (ok (ps B))
  let E := (Icc 1 T).filter fun t => Squarefree (g t)
  let D := (Icc 1 T).filter (bigBad B)
  have hE : E ⊆ A := by
    intro t ht
    obtain ⟨ht,hs⟩ := mem_filter.mp ht
    refine mem_filter.mpr ⟨ht,fun p hp => ?_⟩
    rw [sq]
    exact (Nat.squarefree_iff_prime_squarefree.mp hs) p (mem_filter.mp hp).2
  have hA : A ⊆ E ∪ mid B T ∪ D := by
    intro t ht
    obtain ⟨ht,hclean⟩ := mem_filter.mp ht
    by_cases hs : Squarefree (g t)
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨ht,hs⟩))
    rw [Nat.squarefree_iff_prime_squarefree] at hs
    push Not at hs
    obtain ⟨p,hp,hd⟩ := hs
    rw [← sq] at hd
    have hBp : B < p := lt_of_not_ge fun hh => hclean p
      (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le,hh⟩,hp⟩) hd
    by_cases h : t < B*p
    · exact mem_union_right _ (mem_filter.mpr ⟨ht,p,hp,hd,h⟩)
    · have hle : p ≤ T/B := (Nat.le_div_iff_mul_le hB).mpr (by
        rw [mul_comm]
        exact le_trans (le_of_not_gt h) (mem_Icc.mp ht).2)
      exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
        ⟨p,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hBp,hle⟩,hp⟩,mem_filter.mpr ⟨ht,hd⟩⟩))
  have ha : A.card ≤ E.card + (mid B T).card + (M+(T/B+1)*2) :=
    (card_le_card hA).trans ((card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) (hM T)))
  have har := (Nat.cast_le (α := ℝ)).mpr ha
  push_cast at har
  have ha' : (A.card:ℝ) ≤ (E.card:ℝ) + (T:ℝ)*(8/B) + ((M:ℝ)+((T:ℝ)/B+1)*2) := by
    apply har.trans
    have hm := mid_bound B T hB
    have hd : ((T/B:ℕ):ℝ) ≤ (T:ℝ)/B := Nat.cast_div_le
    gcongr
  change (A.card:ℝ)/T - 10/(B:ℝ) - ((M:ℝ)+2)/T ≤ (E.card:ℝ)/T ∧
      (E.card:ℝ)/T ≤ (A.card:ℝ)/T
  constructor
  · have htr : (0:ℝ) < T := by positivity
    have htr' : (T:ℝ) ≠ 0 := htr.ne'
    rw [sub_le_iff_le_add, sub_le_iff_le_add, div_le_iff₀ htr]
    rw [add_mul, add_mul, div_mul_cancel₀ _ htr', div_mul_cancel₀ _ htr']
    convert ha' using 1
    ring
  · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card hE)) (by positivity)

theorem density : ∃ d : ℝ, 3/4 < d ∧ Tendsto c atTop (𝓝 d) ∧ Tendsto sqratio atTop (𝓝 d) := by
  obtain ⟨d,hd,hc⟩ := productLimit
  refine ⟨d,hd,hc,tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro a ha
    have hl := hc.sub (zero_ratio 10)
    rw [sub_zero] at hl
    obtain ⟨B,hB,h⟩ := ((eventually_gt_atTop (0:ℕ)).and (hl.eventually (lt_mem_nhds ha))).exists
    obtain ⟨M,hM⟩ := ratioBounds B hB
    have hB' : Tendsto (fun T : ℕ => rough B T - 10/(B:ℝ) - M/T) atTop
        (𝓝 (c B - 10/(B:ℝ))) := by
      simpa using ((fixed B).sub_const (10/(B:ℝ))).sub (zero_ratio M)
    filter_upwards [eventually_gt_atTop (0:ℕ),hB'.eventually (lt_mem_nhds h)] with T hT hT'
    exact hT'.trans_le (hM T hT).1
  · intro a ha
    obtain ⟨B,hB,h⟩ := ((eventually_gt_atTop (0:ℕ)).and (hc.eventually (gt_mem_nhds ha))).exists
    obtain ⟨M,hM⟩ := ratioBounds B hB
    filter_upwards [eventually_gt_atTop (0:ℕ),(fixed B).eventually (gt_mem_nhds h)] with T hT hT'
    exact (hM T hT).2.trans_lt hT'
end WaveSix

open Finset Filter
open scoped Topology

namespace QuarticWindow

private def g (t : ℕ) : ℕ := 16 * t ^ 4 + 1

/-! ### Part 1: Elementary Mertens upper bound for primes `p ≡ 1 (mod 4)` -/

private def chi4 (n : ℕ) : ℤ :=
  if n % 2 = 0 then 0 else if n % 4 = 1 then 1 else -1

private lemma chi4_mul (a b : ℕ) : chi4 (a * b) = chi4 a * chi4 b := by
  unfold chi4
  have ha : a % 4 < 4 := Nat.mod_lt a (by decide)
  have hb : b % 4 < 4 := Nat.mod_lt b (by decide)
  have h1 : (a * b) % 4 = ((a % 4) * (b % 4)) % 4 := Nat.mul_mod a b 4
  have h2 : (a * b) % 2 = ((a * b) % 4) % 2 := by omega
  have ha2 : a % 2 = (a % 4) % 2 := by omega
  have hb2 : b % 2 = (b % 4) % 2 := by omega
  rw [h2, h1, ha2, hb2]
  generalize a % 4 = x at ha ⊢
  generalize b % 4 = y at hb ⊢
  interval_cases x <;> interval_cases y <;> decide

private lemma abs_chi4_le_one (n : ℕ) : |(chi4 n : ℝ)| ≤ 1 := by
  unfold chi4
  split_ifs <;> norm_num

private lemma sum_chi4_four_block (q : ℕ) :
    ∑ j ∈ Finset.range (4 * q), (chi4 j : ℝ) = 0 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show 4 * (q + 1) = 4 * q + 4 by omega, Finset.sum_range_add, ih, zero_add]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have h0 : chi4 (4 * q + 0) = 0 := by unfold chi4; split_ifs <;> omega
    have h1 : chi4 (4 * q + 1) = 1 := by unfold chi4; split_ifs <;> omega
    have h2 : chi4 (4 * q + 2) = 0 := by unfold chi4; split_ifs <;> omega
    have h3 : chi4 (4 * q + 3) = -1 := by unfold chi4; split_ifs <;> omega
    rw [h0, h1, h2, h3]
    norm_num

private lemma abs_sum_chi4_range (N : ℕ) :
    |∑ j ∈ Finset.range N, (chi4 j : ℝ)| ≤ 1 := by
  have hdiv : N = 4 * (N / 4) + N % 4 := (Nat.div_add_mod N 4).symm
  have hlt : N % 4 < 4 := Nat.mod_lt N (by decide)
  conv_lhs => rw [hdiv]
  rw [Finset.sum_range_add, sum_chi4_four_block, zero_add]
  have h0 : chi4 (4 * (N / 4) + 0) = 0 := by unfold chi4; split_ifs <;> omega
  have h1 : chi4 (4 * (N / 4) + 1) = 1 := by unfold chi4; split_ifs <;> omega
  have h2 : chi4 (4 * (N / 4) + 2) = 0 := by unfold chi4; split_ifs <;> omega
  generalize N % 4 = r at hlt ⊢
  interval_cases r
  · simp
  · rw [Finset.sum_range_one, h0]; norm_num
  · rw [Finset.sum_range_succ, Finset.sum_range_one, h0, h1]; norm_num
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, h0, h1, h2]; norm_num

private noncomputable def altSum (K : ℕ) : ℝ :=
  ∑ k ∈ Finset.range K, (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1)

private noncomputable def chi4Harmonic (M : ℕ) : ℝ :=
  ∑ m ∈ Finset.Ioc 0 M, (chi4 m : ℝ) / (m : ℝ)

private lemma chi4Harmonic_eq_altSum (M : ℕ) :
    chi4Harmonic M = altSum ((M + 1) / 2) := by
  induction M with
  | zero => simp [chi4Harmonic, altSum]
  | succ M ih =>
    have hIoc : Finset.Ioc 0 (M + 1) = insert (M + 1) (Finset.Ioc 0 M) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hnot : M + 1 ∉ Finset.Ioc 0 M := by simp
    unfold chi4Harmonic at ih ⊢
    rw [hIoc, Finset.sum_insert hnot, ih]
    rcases Nat.even_or_odd (M + 1) with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hchi : chi4 (M + 1) = 0 := by unfold chi4; split_ifs <;> omega
      have hdiv : (M + 1 + 1) / 2 = (M + 1) / 2 := by omega
      rw [hchi, hdiv]; simp
    · have hdiv1 : (M + 1) / 2 = k := by omega
      have hdiv2 : (M + 1 + 1) / 2 = k + 1 := by omega
      rw [hdiv1, hdiv2]
      dsimp only [altSum]
      rw [Finset.sum_range_succ, add_comm]
      congr 1
      have hchi : (chi4 (M + 1) : ℝ) = (-1 : ℝ) ^ k := by
        rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
        · have hc : chi4 (M + 1) = 1 := by unfold chi4; split_ifs <;> omega
          rw [hc, show j + j = 2 * j by omega]; simp [pow_mul]
        · have hc : chi4 (M + 1) = -1 := by unfold chi4; split_ifs <;> omega
          rw [hc]; simp [pow_succ, pow_mul]
      rw [hchi]
      congr 1
      exact_mod_cast hk

private lemma altSum_even_mono : Monotone (fun m : ℕ => altSum (2 * m)) := by
  refine monotone_nat_of_le_succ fun m => ?_
  dsimp only [altSum]
  rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
  have h1 : (-1 : ℝ) ^ (2 * m) = 1 := by simp [pow_mul]
  have h2 : (-1 : ℝ) ^ (2 * m + 1) = -1 := by simp [pow_succ, pow_mul]
  rw [h1, h2]
  have ha : (0 : ℝ) < 2 * ((2 * m : ℕ) : ℝ) + 1 := by positivity
  have hb : (0 : ℝ) < 2 * ((2 * m + 1 : ℕ) : ℝ) + 1 := by positivity
  have hle : 1 / (2 * ((2 * m + 1 : ℕ) : ℝ) + 1) ≤ 1 / (2 * ((2 * m : ℕ) : ℝ) + 1) := by
    apply one_div_le_one_div_of_le ha
    push_cast; linarith
  linarith [show (-1 : ℝ) / (2 * ((2 * m + 1 : ℕ) : ℝ) + 1) =
    -(1 / (2 * ((2 * m + 1 : ℕ) : ℝ) + 1)) by ring]

private lemma altSum_odd_anti : Antitone (fun m : ℕ => altSum (2 * m + 1)) := by
  refine antitone_nat_of_succ_le fun m => ?_
  dsimp only [altSum]
  rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by omega,
    Finset.sum_range_succ, Finset.sum_range_succ]
  have h1 : (-1 : ℝ) ^ (2 * m + 1) = -1 := by simp [pow_succ, pow_mul]
  have h2 : (-1 : ℝ) ^ (2 * m + 1 + 1) = 1 := by
    rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega]; simp [pow_mul]
  rw [h1, h2]
  have ha : (0 : ℝ) < 2 * ((2 * m + 1 : ℕ) : ℝ) + 1 := by positivity
  have hle : 1 / (2 * ((2 * m + 1 + 1 : ℕ) : ℝ) + 1) ≤ 1 / (2 * ((2 * m + 1 : ℕ) : ℝ) + 1) := by
    apply one_div_le_one_div_of_le ha
    push_cast; linarith
  linarith [show (-1 : ℝ) / (2 * ((2 * m + 1 : ℕ) : ℝ) + 1) =
    -(1 / (2 * ((2 * m + 1 : ℕ) : ℝ) + 1)) by ring]

private lemma altSum_even_le_odd (m k : ℕ) : altSum (2 * m) ≤ altSum (2 * k + 1) := by
  let r := max m k
  have h1 : altSum (2 * m) ≤ altSum (2 * r) := altSum_even_mono (le_max_left m k)
  have h2 : altSum (2 * r + 1) ≤ altSum (2 * k + 1) := altSum_odd_anti (le_max_right m k)
  have h3 : altSum (2 * r) ≤ altSum (2 * r + 1) := by
    dsimp only [altSum]
    rw [Finset.sum_range_succ]
    have hpow : (-1 : ℝ) ^ (2 * r) = 1 := by simp [pow_mul]
    rw [hpow]
    linarith [show (0 : ℝ) ≤ 1 / (2 * ((2 * r : ℕ) : ℝ) + 1) by positivity]
  exact h1.trans (h3.trans h2)

private noncomputable def L4 : ℝ := ⨆ m : ℕ, altSum (2 * m)

private lemma L4_ge_two_thirds : (2 : ℝ) / 3 ≤ L4 := by
  have hbdd : BddAbove (Set.range fun m : ℕ => altSum (2 * m)) :=
    ⟨altSum 1, by rintro _ ⟨m, rfl⟩; exact altSum_even_le_odd m 0⟩
  have h1 : altSum 2 ≤ L4 := le_ciSup hbdd 1
  have h2 : altSum 2 = 2 / 3 := by
    dsimp only [altSum]
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    norm_num
  linarith

private lemma L4_pos : 0 < L4 := lt_of_lt_of_le (by norm_num) L4_ge_two_thirds

private lemma abs_altSum_sub_L4 (K : ℕ) :
    |altSum K - L4| ≤ 3 / ((2 * K : ℝ) + 1) := by
  have hbdd : BddAbove (Set.range fun m : ℕ => altSum (2 * m)) :=
    ⟨altSum 1, by rintro _ ⟨m, rfl⟩; exact altSum_even_le_odd m 0⟩
  rcases Nat.even_or_odd K with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [show m + m = 2 * m by omega]
    have hlo : altSum (2 * m) ≤ L4 := le_ciSup hbdd m
    have hhi : L4 ≤ altSum (2 * m + 1) := ciSup_le fun j => altSum_even_le_odd j m
    have hdiff : altSum (2 * m + 1) - altSum (2 * m) = 1 / (4 * (m : ℝ) + 1) := by
      dsimp only [altSum]
      rw [Finset.sum_range_succ, add_sub_cancel_left]
      have hpow : (-1 : ℝ) ^ (2 * m) = 1 := by simp [pow_mul]
      rw [hpow]; push_cast; ring
    rw [abs_of_nonpos (sub_nonpos.mpr hlo), neg_sub]
    calc L4 - altSum (2 * m) ≤ altSum (2 * m + 1) - altSum (2 * m) := by linarith
      _ = 1 / (4 * (m : ℝ) + 1) := hdiff
      _ ≤ 3 / ((2 * ((2 * m : ℕ) : ℝ)) + 1) := by
        push_cast
        have hpos : (0 : ℝ) < 4 * (m : ℝ) + 1 := by positivity
        rw [div_le_div_iff₀ hpos (by linarith)]
        linarith
  · have hlo : altSum (2 * m) ≤ L4 := le_ciSup hbdd m
    have hhi : L4 ≤ altSum (2 * m + 1) := ciSup_le fun j => altSum_even_le_odd j m
    have hdiff : altSum (2 * m + 1) - altSum (2 * m) = 1 / (4 * (m : ℝ) + 1) := by
      dsimp only [altSum]
      rw [Finset.sum_range_succ, add_sub_cancel_left]
      have hpow : (-1 : ℝ) ^ (2 * m) = 1 := by simp [pow_mul]
      rw [hpow]; push_cast; ring
    rw [abs_of_nonneg (sub_nonneg.mpr hhi)]
    calc altSum (2 * m + 1) - L4 ≤ altSum (2 * m + 1) - altSum (2 * m) := by linarith
      _ = 1 / (4 * (m : ℝ) + 1) := hdiff
      _ ≤ 3 / ((2 * ((2 * m + 1 : ℕ) : ℝ)) + 1) := by
        push_cast
        have hpos1 : (0 : ℝ) < 4 * (m : ℝ) + 1 := by positivity
        have hpos2 : (0 : ℝ) < 2 * (2 * (m : ℝ) + 1) + 1 := by positivity
        rw [div_le_div_iff₀ hpos1 hpos2]
        linarith

private lemma abs_chi4Harmonic_sub_L4 (M : ℕ) :
    |chi4Harmonic M - L4| ≤ 4 / ((M : ℝ) + 1) := by
  rw [chi4Harmonic_eq_altSum]
  refine (abs_altSum_sub_L4 ((M + 1) / 2)).trans ?_
  have h1 : M + 1 ≤ 2 * ((M + 1) / 2) + 1 := by omega
  have h1r : (M : ℝ) + 1 ≤ 2 * (((M + 1) / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h1
  have hpos2 : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  calc 3 / (2 * (((M + 1) / 2 : ℕ) : ℝ) + 1)
      ≤ 3 / ((M : ℝ) + 1) := div_le_div_of_nonneg_left (by norm_num) hpos2 h1r
    _ ≤ 4 / ((M : ℝ) + 1) := div_le_div_of_nonneg_right (by norm_num) hpos2.le

private lemma abs_sum_chi4_log_div (N : ℕ) :
    |∑ a ∈ Finset.Ioc 0 N, (chi4 a : ℝ) * Real.log (a : ℝ) / (a : ℝ)| ≤ 2 := by
  let w (a : ℕ) : ℝ := Real.log (a : ℝ) / (a : ℝ)
  let f (a : ℕ) : ℝ := (chi4 a : ℝ)
  let G (a : ℕ) : ℝ := ∑ j ∈ Finset.range a, f j
  have h₁ : (chi4 1 : ℝ) * Real.log (1 : ℝ) / (1 : ℝ) = 0 := by norm_num
  have h₂ : (chi4 2 : ℝ) * Real.log (2 : ℝ) / (2 : ℝ) = 0 := by
    norm_num [show chi4 2 = 0 by decide]
  have hset₁ : Finset.Ioc (0 : ℕ) 1 = {1} := by decide
  have hset₂ : Finset.Ioc (0 : ℕ) 2 = {1, 2} := by decide
  by_cases hN : 3 ≤ N
  · have hw0 (a : ℕ) : 0 ≤ w a :=
      div_nonneg (Real.log_natCast_nonneg a) (Nat.cast_nonneg _)
    have hwm (a : ℕ) (ha : 3 ≤ a) : w (a + 1) ≤ w a := by
      have haR : (3 : ℝ) ≤ a := by exact_mod_cast ha
      have he3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
      exact Real.log_div_self_antitoneOn (he3.trans haR)
        (he3.trans (haR.trans (by push_cast; linarith))) (by push_cast; linarith)
    have hwone : w 3 ≤ 1 := by
      change Real.log (3 : ℝ) / 3 ≤ 1
      refine (div_le_iff₀ (by norm_num : (0 : ℝ) < 3)).mpr ?_
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
    have hsmall : ∑ a ∈ Finset.Ioc 0 2, (chi4 a : ℝ) * Real.log (a : ℝ) / (a : ℝ) = 0 := by
      simp [hset₂, h₂]
    have hsplit := Finset.sum_Ioc_consecutive
      (fun a : ℕ => (chi4 a : ℝ) * Real.log (a : ℝ) / (a : ℝ))
      (by decide : 0 ≤ (2 : ℕ)) (show 2 ≤ N by omega)
    rw [hsmall, zero_add] at hsplit
    rw [← hsplit]
    have hrange : Finset.Ioc 2 N = Finset.Ico 3 (N + 1) := by
      ext a; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega
    rw [hrange]
    have hcolumn : (∑ a ∈ Finset.Ico 3 (N + 1), (chi4 a : ℝ) * Real.log (a : ℝ) / (a : ℝ)) =
        ∑ a ∈ Finset.Ico 3 (N + 1), w a • f a := by
      apply Finset.sum_congr rfl
      intro a _
      simp only [w, f, smul_eq_mul]; ring
    have hparts := Finset.sum_Ico_by_parts w f (show 3 < N + 1 by omega)
    simp only [smul_eq_mul, Nat.add_sub_cancel] at hparts
    change (∑ a ∈ Finset.Ico 3 (N + 1), w a * f a) =
      w N * G (N + 1) - w 3 * G 3 - ∑ a ∈ Finset.Ico 3 N, (w (a + 1) - w a) * G (a + 1) at hparts
    rw [hcolumn]
    simp only [smul_eq_mul]
    rw [hparts]
    have hp (a : ℕ) : |G a| ≤ 1 := abs_sum_chi4_range a
    have hbound (a b : ℕ) : |w a * G b| ≤ w a := by
      rw [abs_mul, abs_of_nonneg (hw0 a)]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hp b) (hw0 a)
    have hvariation : |∑ a ∈ Finset.Ico 3 N, (w (a + 1) - w a) * G (a + 1)| ≤ w 3 - w N := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ a ∈ Finset.Ico 3 N, (w a - w (a + 1)) := by
          apply Finset.sum_le_sum
          intro a ha
          have hle := hwm a (Finset.mem_Ico.mp ha).1
          rw [abs_mul, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
          simpa only [mul_one] using mul_le_mul_of_nonneg_left (hp (a + 1)) (sub_nonneg.mpr hle)
        _ = -(∑ a ∈ Finset.Ico 3 N, (w (a + 1) - w a)) := by
          simp only [← Finset.sum_neg_distrib, neg_sub]
        _ = _ := by rw [Finset.sum_Ico_sub w hN, neg_sub]
    have hsum := (abs_sub (w N * G (N + 1) - w 3 * G 3) _).trans
      (add_le_add ((abs_sub _ _).trans (add_le_add (hbound N (N + 1)) (hbound 3 3))) hvariation)
    exact hsum.trans (by linarith)
  · rcases (show N = 0 ∨ N = 1 ∨ N = 2 by omega) with rfl | rfl | rfl
    · simp
    · simp [hset₁]
    · simp [hset₂, h₂]

private lemma sum_Ioc_divisors_swap (N : ℕ) (F : ℕ → ℕ → ℝ) :
    ∑ n ∈ Finset.Ioc 0 N, ∑ d ∈ n.divisors, F d (n / d) =
      ∑ d ∈ Finset.Ioc 0 N, ∑ m ∈ Finset.Ioc 0 (N / d), F d m := by
  have hL : ∑ n ∈ Finset.Ioc 0 N, ∑ d ∈ n.divisors, F d (n / d) =
      ∑ x ∈ (Finset.Ioc 0 N).sigma Nat.divisors, F x.2 (x.1 / x.2) :=
    Finset.sum_sigma' (Finset.Ioc 0 N) Nat.divisors (fun n d => F d (n / d))
  have hR : ∑ d ∈ Finset.Ioc 0 N, ∑ m ∈ Finset.Ioc 0 (N / d), F d m =
      ∑ y ∈ (Finset.Ioc 0 N).sigma (fun d => Finset.Ioc 0 (N / d)), F y.1 y.2 :=
    Finset.sum_sigma' (Finset.Ioc 0 N) (fun d => Finset.Ioc 0 (N / d)) (fun d m => F d m)
  rw [hL, hR]
  refine Finset.sum_bij (fun x _ => ⟨x.2, x.1 / x.2⟩) ?_ ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_sigma, Finset.mem_Ioc, Nat.mem_divisors] at hx
    obtain ⟨⟨hn0, hnN⟩, hdvd, hne⟩ := hx
    have hd0 : 0 < x.2 := Nat.pos_of_dvd_of_pos hdvd hn0
    have hdN : x.2 ≤ N := (Nat.le_of_dvd hn0 hdvd).trans hnN
    have hm0 : 0 < x.1 / x.2 := Nat.div_pos (Nat.le_of_dvd hn0 hdvd) hd0
    have hmN : x.1 / x.2 ≤ N / x.2 := Nat.div_le_div_right hnN
    rw [Finset.mem_sigma, Finset.mem_Ioc, Finset.mem_Ioc]
    exact ⟨⟨hd0, hdN⟩, ⟨hm0, hmN⟩⟩
  · intro x hx y hy hxy
    rw [Finset.mem_sigma, Finset.mem_Ioc, Nat.mem_divisors] at hx hy
    have h2 : x.2 = y.2 := congrArg Sigma.fst hxy
    have hq : x.1 / x.2 = y.1 / y.2 := by
      have := congrArg Sigma.snd hxy
      simpa using this
    have hx1 : x.1 = x.2 * (x.1 / x.2) := (Nat.mul_div_cancel' hx.2.1).symm
    have hy1 : y.1 = y.2 * (y.1 / y.2) := (Nat.mul_div_cancel' hy.2.1).symm
    rcases x with ⟨a, b⟩
    rcases y with ⟨c, d⟩
    dsimp only at h2 hq hx1 hy1
    subst h2
    have : a = c := by rw [hx1, hy1, hq]
    subst this; rfl
  · intro y hy
    rw [Finset.mem_sigma, Finset.mem_Ioc, Finset.mem_Ioc] at hy
    obtain ⟨⟨hd0, hdN⟩, ⟨hm0, hmN⟩⟩ := hy
    refine ⟨⟨y.1 * y.2, y.1⟩, ?_, ?_⟩
    · rw [Finset.mem_sigma, Finset.mem_Ioc, Nat.mem_divisors]
      have hprod0 : 0 < y.1 * y.2 := Nat.mul_pos hd0 hm0
      have hprodN : y.1 * y.2 ≤ N := (Nat.mul_le_mul_left y.1 hmN).trans (Nat.mul_div_le N y.1)
      exact ⟨⟨hprod0, hprodN⟩, dvd_mul_right y.1 y.2, hprod0.ne'⟩
    · simp [Nat.mul_div_cancel_left _ hd0]
  · intro _ _; rfl

private lemma sum_chi4_log_div_eq (N : ℕ) :
    ∑ n ∈ Finset.Ioc 0 N, (chi4 n : ℝ) * Real.log (n : ℝ) / (n : ℝ) =
      ∑ d ∈ Finset.Ioc 0 N,
        ((chi4 d : ℝ) * ArithmeticFunction.vonMangoldt d / (d : ℝ)) * chi4Harmonic (N / d) := by
  have h1 : ∀ n ∈ Finset.Ioc 0 N,
      (chi4 n : ℝ) * Real.log (n : ℝ) / (n : ℝ) =
        ∑ d ∈ n.divisors,
          ((chi4 d : ℝ) * ArithmeticFunction.vonMangoldt d / (d : ℝ)) *
            ((chi4 (n / d) : ℝ) / ((n / d : ℕ) : ℝ)) := by
    intro n hn
    rw [← ArithmeticFunction.vonMangoldt_sum (n := n), Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun d hd => ?_
    obtain ⟨hdvd, _⟩ := Nat.mem_divisors.mp hd
    have hmul : n = d * (n / d) := (Nat.mul_div_cancel' hdvd).symm
    have hchi : (chi4 n : ℝ) = (chi4 d : ℝ) * (chi4 (n / d) : ℝ) := by
      conv_lhs => rw [hmul]
      rw [chi4_mul]; push_cast; rfl
    have hcast : (n : ℝ) = (d : ℝ) * ((n / d : ℕ) : ℝ) := by
      conv_lhs => rw [hmul]
      exact Nat.cast_mul d (n / d)
    rw [hchi, hcast]
    ring
  rw [Finset.sum_congr rfl h1,
    sum_Ioc_divisors_swap N (fun d m =>
      ((chi4 d : ℝ) * ArithmeticFunction.vonMangoldt d / (d : ℝ)) * ((chi4 m : ℝ) / (m : ℝ)))]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← Finset.mul_sum, chi4Harmonic]

private lemma abs_sum_chi4_vonMangoldt_div (N : ℕ) :
    |∑ d ∈ Finset.Ioc 0 N, (chi4 d : ℝ) * ArithmeticFunction.vonMangoldt d / (d : ℝ)| ≤
      (2 + 4 * (Real.log 4 + 4)) / L4 := by
  by_cases hN : N = 0
  · subst N
    simp only [Finset.Ioc_self, Finset.sum_empty, abs_zero]
    exact div_nonneg (by positivity) L4_pos.le
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
  let T (d : ℕ) : ℝ := (chi4 d : ℝ) * ArithmeticFunction.vonMangoldt d / (d : ℝ)
  let E : ℝ := ∑ d ∈ Finset.Ioc 0 N, T d * (chi4Harmonic (N / d) - L4)
  have hsplit : (∑ n ∈ Finset.Ioc 0 N, (chi4 n : ℝ) * Real.log (n : ℝ) / (n : ℝ)) =
      (∑ d ∈ Finset.Ioc 0 N, T d) * L4 + E := by
    rw [sum_chi4_log_div_eq]
    dsimp only [E, T]
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => by ring
  have hpoint (d : ℕ) (hd : d ∈ Finset.Ioc 0 N) :
      |T d * (chi4Harmonic (N / d) - L4)| ≤ (4 / (N : ℝ)) * ArithmeticFunction.vonMangoldt d := by
    have hd0 : 0 < d := (Finset.mem_Ioc.mp hd).1
    have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd0
    have hlo : (N : ℝ) / (d : ℝ) ≤ ((N / d : ℕ) : ℝ) + 1 := by
      have hnat : N < (N / d + 1) * d := by
        have h1 := Nat.mod_add_div N d
        have h2 := Nat.mod_lt N hd0
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (N / d) d]
        omega
      have hr : (N : ℝ) ≤ (((N / d : ℕ) : ℝ) + 1) * (d : ℝ) := by exact_mod_cast hnat.le
      exact (div_le_iff₀ hdR).mpr hr
    have herr : |chi4Harmonic (N / d) - L4| ≤ 4 / ((N : ℝ) / (d : ℝ)) :=
      (abs_chi4Harmonic_sub_L4 (N / d)).trans
        (div_le_div_of_nonneg_left (by norm_num) (div_pos hN0 hdR) hlo)
    have hT : |T d| ≤ ArithmeticFunction.vonMangoldt d / (d : ℝ) := by
      dsimp only [T]
      rw [abs_div, abs_mul, abs_of_nonneg (ArithmeticFunction.vonMangoldt_nonneg (n := d)),
        abs_of_nonneg hdR.le]
      have hnum : |(chi4 d : ℝ)| * ArithmeticFunction.vonMangoldt d ≤
          ArithmeticFunction.vonMangoldt d := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (abs_chi4_le_one d)
          (ArithmeticFunction.vonMangoldt_nonneg (n := d))
      exact div_le_div_of_nonneg_right hnum hdR.le
    rw [abs_mul]
    calc |T d| * |chi4Harmonic (N / d) - L4|
        ≤ (ArithmeticFunction.vonMangoldt d / (d : ℝ)) * (4 / ((N : ℝ) / (d : ℝ))) :=
          mul_le_mul hT herr (abs_nonneg _) (by positivity)
      _ = (4 / (N : ℝ)) * ArithmeticFunction.vonMangoldt d := by
          field_simp [hN0.ne', hdR.ne']
  have hE : |E| ≤ 4 * (Real.log 4 + 4) := by
    dsimp only [E]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hpoint).trans ?_)
    rw [← Finset.mul_sum]
    have hψ : (∑ d ∈ Finset.Ioc 0 N, ArithmeticFunction.vonMangoldt d) = Chebyshev.psi (N : ℝ) := by
      rw [Chebyshev.psi, Nat.floor_natCast]
    rw [hψ]
    calc 4 / (N : ℝ) * Chebyshev.psi (N : ℝ)
        ≤ 4 / (N : ℝ) * ((Real.log 4 + 4) * (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (Chebyshev.psi_le_const_mul_self hN0.le) (by positivity)
      _ = 4 * (Real.log 4 + 4) := by field_simp [hN0.ne']
  have heq : (∑ d ∈ Finset.Ioc 0 N, T d) * L4 =
      (∑ n ∈ Finset.Ioc 0 N, (chi4 n : ℝ) * Real.log (n : ℝ) / (n : ℝ)) - E := by linarith
  refine (le_div_iff₀ L4_pos).mpr ?_
  rw [← abs_of_nonneg L4_pos.le, ← abs_mul]
  change |(∑ d ∈ Finset.Ioc 0 N, T d) * L4| ≤ _
  rw [heq]
  exact (abs_sub _ _).trans (add_le_add (abs_sum_chi4_log_div N) hE)

private lemma sum_vonMangoldt_div_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ d ∈ Finset.Ioc 0 N, ArithmeticFunction.vonMangoldt d / (d : ℝ) ≤
      Real.log (N : ℝ) + (Real.log 4 + 4) := by
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have h1 : ∑ n ∈ Finset.Ioc 0 N, Real.log (n : ℝ) =
      ∑ d ∈ Finset.Ioc 0 N, ArithmeticFunction.vonMangoldt d * ((N / d : ℕ) : ℝ) := by
    have hlog : ∀ n ∈ Finset.Ioc 0 N,
        Real.log (n : ℝ) = ∑ d ∈ n.divisors, ArithmeticFunction.vonMangoldt d := fun n _ =>
      (ArithmeticFunction.vonMangoldt_sum (n := n)).symm
    rw [Finset.sum_congr rfl hlog,
      sum_Ioc_divisors_swap N (fun d _ => ArithmeticFunction.vonMangoldt d)]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul, mul_comm]
  have h2 : ∑ n ∈ Finset.Ioc 0 N, Real.log (n : ℝ) ≤ (N : ℝ) * Real.log (N : ℝ) := by
    calc ∑ n ∈ Finset.Ioc 0 N, Real.log (n : ℝ)
        ≤ ∑ _n ∈ Finset.Ioc 0 N, Real.log (N : ℝ) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hn).1
          have hnN : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hn).2
          exact Real.log_le_log hn0 hnN
      _ = (N : ℝ) * Real.log (N : ℝ) := by
          rw [Finset.sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul]
  have h3 : (N : ℝ) * (∑ d ∈ Finset.Ioc 0 N, ArithmeticFunction.vonMangoldt d / (d : ℝ)) -
      ∑ d ∈ Finset.Ioc 0 N, ArithmeticFunction.vonMangoldt d ≤
      ∑ d ∈ Finset.Ioc 0 N, ArithmeticFunction.vonMangoldt d * ((N / d : ℕ) : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun d hd => ?_
    have hd0 : 0 < d := (Finset.mem_Ioc.mp hd).1
    have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd0
    have hlo : (N : ℝ) / (d : ℝ) - 1 ≤ ((N / d : ℕ) : ℝ) := by
      have hnat : N < (N / d + 1) * d := by
        have ha := Nat.mod_add_div N d
        have hb := Nat.mod_lt N hd0
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (N / d) d]
        omega
      have hr : (N : ℝ) ≤ (((N / d : ℕ) : ℝ) + 1) * (d : ℝ) := by exact_mod_cast hnat.le
      have := (div_le_iff₀ hdR).mpr hr
      linarith
    have hΛ : 0 ≤ ArithmeticFunction.vonMangoldt d := ArithmeticFunction.vonMangoldt_nonneg
    have hmul := mul_le_mul_of_nonneg_left hlo hΛ
    linarith [show (N : ℝ) * (ArithmeticFunction.vonMangoldt d / (d : ℝ)) -
        ArithmeticFunction.vonMangoldt d =
        ArithmeticFunction.vonMangoldt d * ((N : ℝ) / (d : ℝ) - 1) by ring]
  have hψ : ∑ d ∈ Finset.Ioc 0 N, ArithmeticFunction.vonMangoldt d ≤ (Real.log 4 + 4) * (N : ℝ) := by
    have : (∑ d ∈ Finset.Ioc 0 N, ArithmeticFunction.vonMangoldt d) = Chebyshev.psi (N : ℝ) := by
      rw [Chebyshev.psi, Nat.floor_natCast]
    rw [this]
    exact Chebyshev.psi_le_const_mul_self hN0.le
  have hcomb : (N : ℝ) * (∑ d ∈ Finset.Ioc 0 N, ArithmeticFunction.vonMangoldt d / (d : ℝ)) ≤
      (N : ℝ) * (Real.log (N : ℝ) + (Real.log 4 + 4)) := by linarith
  exact le_of_mul_le_mul_left hcomb hN0

private lemma mertens_mod8_upper :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
      ∑ p ∈ (Finset.Icc 2 N).filter (fun p => p.Prime ∧ p % 8 = 1),
        Real.log (p : ℝ) / (p : ℝ) ≤ (1 / 2) * Real.log (N : ℝ) + C := by
  let C0 : ℝ := (Real.log 4 + 4) + (2 + 4 * (Real.log 4 + 4)) / L4
  refine ⟨C0 / 2, div_nonneg (add_nonneg (by positivity) (div_nonneg (by positivity) L4_pos.le))
    (by norm_num), fun N hN => ?_⟩
  let P8 := (Finset.Icc 2 N).filter (fun p => p.Prime ∧ p % 8 = 1)
  have hsub : P8 ⊆ Finset.Ioc 0 N := by
    intro p hp
    have hIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
    exact Finset.mem_Ioc.mpr ⟨by omega, hIcc.2⟩
  have htwo : 2 * (∑ p ∈ P8, Real.log (p : ℝ) / (p : ℝ)) ≤
      ∑ d ∈ Finset.Ioc 0 N, (1 + (chi4 d : ℝ)) * ArithmeticFunction.vonMangoldt d / (d : ℝ) := by
    rw [Finset.mul_sum]
    have hterm : ∀ p ∈ P8,
        2 * (Real.log (p : ℝ) / (p : ℝ)) =
          (1 + (chi4 p : ℝ)) * ArithmeticFunction.vonMangoldt p / (p : ℝ) := by
      intro p hp
      obtain ⟨_, hpr, hmod⟩ := Finset.mem_filter.mp hp
      have hchi : chi4 p = 1 := by unfold chi4; split_ifs <;> omega
      rw [hchi, ArithmeticFunction.vonMangoldt_apply_prime hpr]
      push_cast; ring
    rw [Finset.sum_congr rfl hterm]
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun d _ _ => ?_
    have h1 : (0 : ℝ) ≤ 1 + (chi4 d : ℝ) := by
      have := (abs_le.mp (abs_chi4_le_one d)).1; linarith
    exact div_nonneg (mul_nonneg h1 ArithmeticFunction.vonMangoldt_nonneg) (Nat.cast_nonneg d)
  have hsplit : (∑ d ∈ Finset.Ioc 0 N,
      (1 + (chi4 d : ℝ)) * ArithmeticFunction.vonMangoldt d / (d : ℝ)) =
      (∑ d ∈ Finset.Ioc 0 N, ArithmeticFunction.vonMangoldt d / (d : ℝ)) +
      (∑ d ∈ Finset.Ioc 0 N, (chi4 d : ℝ) * ArithmeticFunction.vonMangoldt d / (d : ℝ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => by ring
  have hchi_le : ∑ d ∈ Finset.Ioc 0 N, (chi4 d : ℝ) * ArithmeticFunction.vonMangoldt d / (d : ℝ) ≤
      (2 + 4 * (Real.log 4 + 4)) / L4 :=
    (le_abs_self _).trans (abs_sum_chi4_vonMangoldt_div N)
  have hplain := sum_vonMangoldt_div_le N hN
  dsimp only [C0]
  linarith

/-! ### Part 2: Local root count mod `p` for `g(t) = 16 t^4 + 1` -/

private lemma prime_dvd_g_mod8 {p t : ℕ} (hp : p.Prime) (hdvd : p ∣ g t) : p % 8 = 1 := by
  have hp2 : p ≠ 2 := by
    rintro rfl
    have : g t % 2 = 1 := by dsimp only [g]; omega
    omega
  have : Fact p.Prime := ⟨hp⟩
  have hmod : ((g t : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff (g t) p).mpr hdvd
  have hpow4 : (2 * (t : ZMod p)) ^ 4 = -1 := by
    have hv : ((g t : ℕ) : ZMod p) = (2 * (t : ZMod p)) ^ 4 + 1 := by simp [g]; ring
    rw [hv] at hmod
    exact add_eq_zero_iff_eq_neg.mp hmod
  let x : ZMod p := 2 * (t : ZMod p)
  have hx0 : x ≠ 0 := by
    intro h0
    change x ^ 4 = -1 at hpow4
    rw [h0] at hpow4
    norm_num at hpow4
  let u : (ZMod p)ˣ := Units.mk0 x hx0
  have hu4 : u ^ 4 = -1 := by
    apply Units.ext
    simpa [u] using hpow4
  have hne : (-1 : (ZMod p)ˣ) ≠ 1 := by
    intro h
    have hh : (-1 : ZMod p) = 1 := by simpa using congrArg Units.val h
    have h20 : (2 : ZMod p) = 0 := by linear_combination -hh
    have hd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h20)
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hd2
    have := hp.two_le
    omega
  have hu8 : u ^ 8 = 1 := by
    rw [show 8 = 4 * 2 by decide, pow_mul, hu4]
    apply Units.ext; norm_num
  have hd8 : orderOf u ∣ 8 := orderOf_dvd_of_pow_eq_one hu8
  have hnd4 : ¬ orderOf u ∣ 4 := by
    rintro ⟨k, hk⟩
    apply hne
    rw [← hu4, hk, pow_mul, pow_orderOf_eq_one, one_pow]
  have hord : orderOf u = 8 := by
    have hle := Nat.le_of_dvd (by decide : 0 < 8) hd8
    interval_cases h : orderOf u <;> simp_all
  have hdiv : 8 ∣ Fintype.card (ZMod p)ˣ := by
    rw [← hord]
    exact orderOf_dvd_card
  rw [ZMod.card_units_eq_totient, Nat.totient_prime hp] at hdiv
  have := hp.two_le
  omega

private lemma card_roots_mod_prime (p : ℕ) (hp : p.Prime) :
    ((Finset.range p).filter fun t => p ∣ g t).card ≤ 4 := by
  have : Fact p.Prime := ⟨hp⟩
  let P : Polynomial (ZMod p) := Polynomial.C 16 * Polynomial.X ^ 4 + 1
  by_cases h2 : p = 2
  · subst p
    decide
  have hP0 : P ≠ 0 := by
    intro h0
    have hev := congrArg (Polynomial.eval 0) h0
    simp [P] at hev
  have hdeg : P.natDegree ≤ 4 := by
    refine (Polynomial.natDegree_add_le _ _).trans ?_
    simp only [Polynomial.natDegree_one, max_le_iff, Nat.zero_le, and_true]
    exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  have hinj : Set.InjOn (fun t : ℕ => (t : ZMod p))
      ↑((Finset.range p).filter fun t => p ∣ g t) := by
    intro a ha b hb hab
    have ha' : a < p := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    have hb' : b < p := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
    have := congrArg ZMod.val hab
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] using this
  have himg : ((Finset.range p).filter fun t => p ∣ g t).image (fun t : ℕ => (t : ZMod p)) ⊆
      P.roots.toFinset := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    have hdvd : p ∣ g t := (Finset.mem_filter.mp ht).2
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def]
    have hmod : ((g t : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff (g t) p).mpr hdvd
    simpa [P, g] using hmod
  calc ((Finset.range p).filter fun t => p ∣ g t).card
      = (((Finset.range p).filter fun t => p ∣ g t).image (fun t : ℕ => (t : ZMod p))).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ P.roots.toFinset.card := Finset.card_le_card himg
    _ ≤ P.roots.card := Multiset.toFinset_card_le P.roots
    _ ≤ P.natDegree := Polynomial.card_roots' P
    _ ≤ 4 := hdeg

private lemma card_Ioc_dvd_g_le (T p : ℕ) (hp : p.Prime) :
    ((Finset.Ioc T (2 * T)).filter fun t => p ∣ g t).card ≤ (T / p + 1) * 4 := by
  have hblock (a : ℕ) : ((Finset.Ioc a (a + p)).filter fun t => p ∣ g t).card ≤ 4 := by
    have hinj : Set.InjOn (fun t : ℕ => t % p) ↑((Finset.Ioc a (a + p)).filter fun t => p ∣ g t) := by
      intro x hx y hy hxy
      dsimp only at hxy
      have hx' := Finset.mem_Ioc.mp (Finset.mem_filter.mp hx).1
      have hy' := Finset.mem_Ioc.mp (Finset.mem_filter.mp hy).1
      have hdx := Nat.div_add_mod x p
      have hdy := Nat.div_add_mod y p
      have hq : x / p = y / p := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · have hmul : p * (x / p) + p ≤ p * (y / p) := by
            have := Nat.mul_le_mul_left p h
            rwa [Nat.mul_succ] at this
          omega
        · have hmul : p * (y / p) + p ≤ p * (x / p) := by
            have := Nat.mul_le_mul_left p h
            rwa [Nat.mul_succ] at this
          omega
      rw [← hdx, ← hdy, hq, hxy]
    have himg : ((Finset.Ioc a (a + p)).filter fun t => p ∣ g t).image (fun t : ℕ => t % p) ⊆
        (Finset.range p).filter fun t => p ∣ g t := by
      intro r hr
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hr
      have hdvd : p ∣ g t := (Finset.mem_filter.mp ht).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt t hp.pos), ?_⟩
      have hmod : Nat.ModEq p (t % p) t := Nat.mod_mod t p
      exact ((((Nat.ModEq.refl 16).mul (hmod.pow 4)).add
        (Nat.ModEq.refl 1)).dvd_iff (dvd_refl p)).mpr hdvd
    calc ((Finset.Ioc a (a + p)).filter fun t => p ∣ g t).card
        = (((Finset.Ioc a (a + p)).filter fun t => p ∣ g t).image (fun t : ℕ => t % p)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ ((Finset.range p).filter fun t => p ∣ g t).card := Finset.card_le_card himg
      _ ≤ 4 := card_roots_mod_prime p hp
  have hsub : (Finset.Ioc T (2 * T)).filter (fun t => p ∣ g t) ⊆
      (Finset.range (T / p + 1)).biUnion
        (fun k => (Finset.Ioc (T + k * p) (T + k * p + p)).filter fun t => p ∣ g t) := by
    intro t ht
    obtain ⟨hIoc, hdvd⟩ := Finset.mem_filter.mp ht
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hIoc
    let k := (t - T - 1) / p
    have hk : k < T / p + 1 := by
      have : t - T - 1 ≤ T := by omega
      exact Nat.lt_succ_of_le (Nat.div_le_div_right this)
    refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk, Finset.mem_filter.mpr ⟨?_, hdvd⟩⟩
    have hdiv := Nat.div_add_mod (t - T - 1) p
    have hmod := Nat.mod_lt (t - T - 1) hp.pos
    rw [Nat.mul_comm p k] at hdiv
    exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
  calc ((Finset.Ioc T (2 * T)).filter fun t => p ∣ g t).card
      ≤ ∑ k ∈ Finset.range (T / p + 1),
          ((Finset.Ioc (T + k * p) (T + k * p + p)).filter fun t => p ∣ g t).card :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _k ∈ Finset.range (T / p + 1), 4 := Finset.sum_le_sum fun k _ => hblock (T + k * p)
    _ = (T / p + 1) * 4 := by simp

/-! ### Part 3: Window lower bound from squarefree density -/

theorem window_from_density
    (hden : ∃ d : ℝ, 3 / 4 < d ∧
      Filter.Tendsto (fun T : ℕ =>
        (((Finset.Icc 1 T).filter fun t => Squarefree (g t)).card : ℝ) / T)
        Filter.atTop (nhds d)) :
    ∃ c : ℝ, 0 < c ∧ ∃ T₀ : ℕ, ∀ T ≥ T₀, c * (T : ℝ) ≤
      (((Finset.Ioc T (2 * T)).filter fun t =>
        Squarefree (g t) ∧ ∃ p ∈ (g t).primeFactors, T < p).card : ℝ) := by
  classical
  obtain ⟨d, hd, hsq⟩ := hden
  obtain ⟨C, hC0, hMert⟩ := mertens_mod8_upper
  -- Step 1: Squarefree count in (T, 2T] is eventually ≥ (3/4) * T
  have hsq_Ioc : Filter.Tendsto (fun T : ℕ =>
      (((Finset.Ioc T (2 * T)).filter fun t => Squarefree (g t)).card : ℝ) / T)
      Filter.atTop (nhds d) := by
    have h2 : Filter.Tendsto (fun T : ℕ =>
        2 * ((((Finset.Icc 1 (2 * T)).filter fun t => Squarefree (g t)).card : ℝ) / (2 * T : ℕ)) -
          (((Finset.Icc 1 T).filter fun t => Squarefree (g t)).card : ℝ) / T)
        Filter.atTop (nhds (2 * d - d)) := by
      have hmul : Filter.Tendsto (fun T : ℕ => 2 * T) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_mono (fun T => by omega : ∀ T : ℕ, T ≤ 2 * T) Filter.tendsto_id
      exact ((hsq.comp hmul).const_mul 2).sub hsq
    rw [show 2 * d - d = d by ring] at h2
    refine h2.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℕ)] with T hT
    have hTr : (0 : ℝ) < (T : ℝ) := by positivity
    have hsplit : (Finset.Icc 1 (2 * T)).filter (fun t => Squarefree (g t)) =
        (Finset.Icc 1 T).filter (fun t => Squarefree (g t)) ∪
        (Finset.Ioc T (2 * T)).filter (fun t => Squarefree (g t)) := by
      ext t
      by_cases hsf : Squarefree (g t)
      · simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc, hsf,
          and_true]
        omega
      · simp [hsf]
    have hdisj : Disjoint
        ((Finset.Icc 1 T).filter (fun t => Squarefree (g t)))
        ((Finset.Ioc T (2 * T)).filter (fun t => Squarefree (g t))) := by
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp ht1).1).2
      have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp ht2).1).1
      omega
    have hcard : (((Finset.Icc 1 (2 * T)).filter (fun t => Squarefree (g t))).card : ℝ) =
        (((Finset.Icc 1 T).filter (fun t => Squarefree (g t))).card : ℝ) +
        (((Finset.Ioc T (2 * T)).filter (fun t => Squarefree (g t))).card : ℝ) := by
      rw [hsplit, Finset.card_union_of_disjoint hdisj, Nat.cast_add]
    rw [hcard]
    push_cast
    field_simp [hTr.ne']
    ring
  obtain ⟨T₁, hT₁⟩ := Filter.eventually_atTop.mp (hsq_Ioc.eventually (lt_mem_nhds hd))
  -- Step 2: Pick T₂ so that the O(1 / log T) error is ≤ 1 / 20
  let K : ℝ := C + Real.log 4
  have hK0 : 0 ≤ K := add_nonneg hC0 (Real.log_nonneg (by norm_num))
  let T₂ : ℕ := max 2 ⌈Real.exp (20 * K)⌉₊ + 1
  refine ⟨1 / 5, by norm_num, max T₁ T₂, fun T hT => ?_⟩
  have hT_ge1 : T₁ ≤ T := (le_max_left _ _).trans hT
  have hT_ge2 : T₂ ≤ T := (le_max_right _ _).trans hT
  have hT2 : 2 ≤ T := by dsimp only [T₂] at hT_ge2; omega
  have hTr : (0 : ℝ) < (T : ℝ) := by positivity
  have hlogT_pos : 0 < Real.log (T : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < T by omega))
  -- Lower bound on S_sqf
  let S_sqf := (Finset.Ioc T (2 * T)).filter fun t => Squarefree (g t)
  let S_good := (Finset.Ioc T (2 * T)).filter fun t =>
    Squarefree (g t) ∧ ∃ p ∈ (g t).primeFactors, T < p
  let S_bad := (Finset.Ioc T (2 * T)).filter fun t =>
    Squarefree (g t) ∧ ∀ p ∈ (g t).primeFactors, p ≤ T
  have hpart : S_sqf.card = S_good.card + S_bad.card := by
    have hunion : S_sqf = S_good ∪ S_bad := by
      ext t
      simp only [S_sqf, S_good, S_bad, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases h : ∃ p ∈ (g t).primeFactors, T < p
        · exact Or.inl ⟨h1, h2, h⟩
        · push Not at h
          exact Or.inr ⟨h1, h2, h⟩
      · rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) <;> exact ⟨h1, h2⟩
    have hdisj : Disjoint S_good S_bad := by
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      obtain ⟨_, _, p, hp, hlt⟩ := Finset.mem_filter.mp ht1
      have hle := (Finset.mem_filter.mp ht2).2.2 p hp
      omega
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hsqf_lb : (3 / 4 : ℝ) * (T : ℝ) ≤ (S_sqf.card : ℝ) := by
    have := hT₁ T hT_ge1
    exact (le_div_iff₀ hTr).mp this.le
  -- Lower bound on ∑_{t ∈ S_bad} log(g t)
  have hbad_log_lb : (S_bad.card : ℝ) * (4 * Real.log (T : ℝ)) ≤
      ∑ t ∈ S_bad, Real.log (g t : ℝ) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun t ht => ?_
    have ht_gt : T < t := (Finset.mem_Ioc.mp (Finset.mem_filter.mp ht).1).1
    have hpow : (T : ℝ) ^ 4 ≤ (g t : ℝ) := by
      have hnat : T ^ 4 ≤ g t := by
        have h1 : T ^ 4 ≤ t ^ 4 := Nat.pow_le_pow_left ht_gt.le 4
        dsimp only [g]; omega
      exact_mod_cast hnat
    calc 4 * Real.log (T : ℝ) = Real.log ((T : ℝ) ^ 4) := by rw [Real.log_pow]; norm_num
      _ ≤ Real.log (g t : ℝ) := Real.log_le_log (pow_pos hTr 4) hpow
  -- Upper bound on ∑_{t ∈ S_bad} log(g t)
  let P8 := (Finset.Icc 2 T).filter fun p => p.Prime ∧ p % 8 = 1
  have hbad_log_ub : ∑ t ∈ S_bad, Real.log (g t : ℝ) ≤
      4 * (T : ℝ) * (∑ p ∈ P8, Real.log (p : ℝ) / (p : ℝ)) +
      4 * (∑ p ∈ P8, Real.log (p : ℝ)) := by
    have h1 : ∑ t ∈ S_bad, Real.log (g t : ℝ) =
        ∑ t ∈ S_bad, ∑ p ∈ (g t).primeFactors, Real.log (p : ℝ) := by
      refine Finset.sum_congr rfl fun t ht => ?_
      have hsf : Squarefree (g t) := (Finset.mem_filter.mp ht).2.1
      have hprod : ∏ p ∈ (g t).primeFactors, p = g t := Nat.prod_primeFactors_of_squarefree hsf
      have hprodR : (g t : ℝ) = ∏ p ∈ (g t).primeFactors, (p : ℝ) := by
        rw [← Nat.cast_prod, hprod]
      rw [hprodR, Real.log_prod]
      intro p hp
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    have h2 : ∑ t ∈ S_bad, ∑ p ∈ (g t).primeFactors, Real.log (p : ℝ) ≤
        ∑ t ∈ S_bad, ∑ p ∈ P8, if p ∣ g t then Real.log (p : ℝ) else 0 := by
      refine Finset.sum_le_sum fun t ht => ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => Real.log_natCast_nonneg p)
      intro p hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hdvd := Nat.dvd_of_mem_primeFactors hp
      have hle := (Finset.mem_filter.mp ht).2.2 p hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hpr.two_le, hle⟩, hpr, prime_dvd_g_mod8 hpr hdvd⟩, hdvd⟩
    have h3 : ∑ t ∈ S_bad, ∑ p ∈ P8, (if p ∣ g t then Real.log (p : ℝ) else 0) =
        ∑ p ∈ P8, ((S_bad.filter fun t => p ∣ g t).card : ℝ) * Real.log (p : ℝ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have h4 : ∑ p ∈ P8, ((S_bad.filter fun t => p ∣ g t).card : ℝ) * Real.log (p : ℝ) ≤
        ∑ p ∈ P8, (4 * ((T : ℝ) / (p : ℝ) + 1)) * Real.log (p : ℝ) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hpr : p.Prime := (Finset.mem_filter.mp hp).2.1
      have hsub : S_bad.filter (fun t => p ∣ g t) ⊆
          (Finset.Ioc T (2 * T)).filter fun t => p ∣ g t := by
        intro t ht
        exact Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1, (Finset.mem_filter.mp ht).2⟩
      have hcard_nat : (S_bad.filter fun t => p ∣ g t).card ≤ (T / p + 1) * 4 :=
        (Finset.card_le_card hsub).trans (card_Ioc_dvd_g_le T p hpr)
      have hcard_real : ((S_bad.filter fun t => p ∣ g t).card : ℝ) ≤
          4 * ((T : ℝ) / (p : ℝ) + 1) := by
        have hcast : ((S_bad.filter fun t => p ∣ g t).card : ℝ) ≤ (((T / p : ℕ) : ℝ) + 1) * 4 := by
          exact_mod_cast hcard_nat
        have hdiv : ((T / p : ℕ) : ℝ) ≤ (T : ℝ) / (p : ℝ) := Nat.cast_div_le
        linarith
      exact mul_le_mul_of_nonneg_right hcard_real (Real.log_natCast_nonneg p)
    have h5 : ∑ p ∈ P8, (4 * ((T : ℝ) / (p : ℝ) + 1)) * Real.log (p : ℝ) =
        4 * (T : ℝ) * (∑ p ∈ P8, Real.log (p : ℝ) / (p : ℝ)) +
        4 * (∑ p ∈ P8, Real.log (p : ℝ)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => by ring
    linarith [h1, h2, h3, h4, h5]
  -- Apply Mertens mod 8 and Chebyshev theta
  have hMert_T : ∑ p ∈ P8, Real.log (p : ℝ) / (p : ℝ) ≤ (1 / 2) * Real.log (T : ℝ) + C :=
    hMert T (by omega)
  have htheta_T : ∑ p ∈ P8, Real.log (p : ℝ) ≤ Real.log 4 * (T : ℝ) := by
    have hsub : P8 ⊆ (Finset.Ioc 0 T).filter Nat.Prime := by
      intro p hp
      obtain ⟨hIcc, hpr, _⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, (Finset.mem_Icc.mp hIcc).2⟩, hpr⟩
    have hle : ∑ p ∈ P8, Real.log (p : ℝ) ≤ Chebyshev.theta (T : ℝ) := by
      rw [Chebyshev.theta, Nat.floor_natCast]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => Real.log_natCast_nonneg p
    exact hle.trans (Chebyshev.theta_le_log4_mul_x hTr.le)
  have hcomb : (S_bad.card : ℝ) * (4 * Real.log (T : ℝ)) ≤
      2 * (T : ℝ) * Real.log (T : ℝ) + 4 * K * (T : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hMert_T (by positivity : (0 : ℝ) ≤ 4 * (T : ℝ))
    have h2 := mul_le_mul_of_nonneg_left htheta_T (by norm_num : (0 : ℝ) ≤ 4)
    dsimp only [K]
    linarith [hbad_log_lb, hbad_log_ub]
  have hlogT_ge : 20 * K ≤ Real.log (T : ℝ) := by
    have hceil : ⌈Real.exp (20 * K)⌉₊ ≤ T := by dsimp only [T₂] at hT_ge2; omega
    have hexp : Real.exp (20 * K) ≤ (T : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hceil)
    calc 20 * K = Real.log (Real.exp (20 * K)) := (Real.log_exp _).symm
      _ ≤ Real.log (T : ℝ) := Real.log_le_log (Real.exp_pos _) hexp
  have hbad_ub : (S_bad.card : ℝ) ≤ (11 / 20 : ℝ) * (T : ℝ) := by
    have h4K : 4 * K * (T : ℝ) ≤ (1 / 5 : ℝ) * (T : ℝ) * Real.log (T : ℝ) := by
      have := mul_le_mul_of_nonneg_left hlogT_ge (by positivity : (0 : ℝ) ≤ (1 / 5 : ℝ) * (T : ℝ))
      linarith
    have hmul : (S_bad.card : ℝ) * (4 * Real.log (T : ℝ)) ≤
        ((11 / 20 : ℝ) * (T : ℝ)) * (4 * Real.log (T : ℝ)) := by linarith
    exact le_of_mul_le_mul_right hmul (by positivity)
  have hpartR : (S_sqf.card : ℝ) = (S_good.card : ℝ) + (S_bad.card : ℝ) := by
    exact_mod_cast hpart
  change (1 / 5 : ℝ) * (T : ℝ) ≤ (S_good.card : ℝ)
  linarith

end QuarticWindow


theorem Conjectures.Erdos.QuarticSquarefreeFactorBeyondWindow : (by
  classical
  exact
    let g := fun t : ℕ => 16*t^4+1
    ∃ c : ℝ, 0 < c ∧ ∃ T₀ : ℕ, ∀ T ≥ T₀, c * (T : ℝ) ≤

      (((Finset.Ioc T (2*T)).filter fun t =>
        Squarefree (g t) ∧ ∃ p ∈ (g t).primeFactors, T < p).card : ℝ)) := by
  exact QuarticWindow.window_from_density (by
    obtain ⟨d, hd, -, hsq⟩ := WaveSix.density
    exact ⟨d, hd, hsq⟩)
