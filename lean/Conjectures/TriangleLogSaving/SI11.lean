import Mathlib

open Finset

open Finset

private lemma telescope_bound (D : ℕ → ℝ) (b : ℕ) (B : ℝ)
    (h : ∀ k, k ≤ b → |D (k+1) - D k| ≤ B) :
    |D (b+1) - D 0| ≤ ((b:ℝ)+1)*B := by
  induction b with
  | zero =>
      have h0 := h 0 (le_rfl)
      simpa using h0
  | succ b ih =>
      have hprev : ∀ k, k ≤ b → |D (k+1) - D k| ≤ B := by
        intro k hk; exact h k (by omega)
      have hih := ih hprev
      have hnext := h (b+1) (le_rfl)
      have hsplit : D (b+1+1) - D 0 = (D (b+1+1) - D (b+1)) + (D (b+1)-D 0) := by ring
      calc
        |D (b+1+1) - D 0| = |(D (b+1+1) - D (b+1)) + (D (b+1)-D 0)| := by rw [hsplit]
        _ ≤ |D (b+1+1) - D (b+1)| + |D (b+1)-D 0| := abs_add_le _ _
        _ ≤ B + ((b:ℝ)+1)*B := add_le_add hnext hih
        _ = (((b+1 : ℕ):ℝ)+1)*B := by push_cast; ring

private lemma norm_one_sub_sq {z : ℂ} (hz : ‖z‖ = 1) :
    ‖1 - z‖ ^ 2 = 2 * (1 - z.re) := by
  have hzsq : Complex.normSq z = 1 := by
    rw [Complex.normSq_eq_norm_sq, hz]
    norm_num
  rw [Complex.sq_norm, Complex.normSq_apply]
  rw [Complex.normSq_apply] at hzsq
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    sub_zero, zero_sub]
  nlinarith [hzsq]

private lemma mul_star_eq_one {a : ℂ} (ha : ‖a‖ = 1) : a * star a = 1 := by
  change a * (starRingEnd ℂ) a = 1
  rw [Complex.mul_conj', ha]
  norm_num

private lemma star_mul_self_eq_one {a : ℂ} (ha : ‖a‖ = 1) : star a * a = 1 := by
  rw [mul_comm]
  exact mul_star_eq_one ha

theorem Conjectures.TriangleLogSaving.SI11 :
∀ a : ℕ → ℂ, (∀ n : ℕ, 1 ≤ n → ‖a n‖ = 1) →
 (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → a (m*n) = a m*a n) →
∀ (z : ℕ → ℂ) (w : ℕ → ℝ) (K u v : ℕ) (J : Finset ℕ) (r h : ℝ),
  1 ≤ u → u < v → 0 < r → 0 < h → J.Nonempty →
  (∀ k ∈ Finset.Icc 1 K, ‖z k‖ = 1 ∧ 0 ≤ w k) →
  (∀ m ∈ J, 1 ≤ m ∧ v*m ≤ K ∧ r ≤ w (u*m) ∧ r ≤ w (v*m)) →
  let E := ∑ k ∈ Finset.Icc 1 K, w k * ‖z k-a k‖^2
  let bad := J.filter (fun m => h < ‖z (u*m)-a (u*m)‖ ∨ h < ‖z (v*m)-a (v*m)‖)
  2*r*((J.card:ℝ)-‖∑ m ∈ J, z (v*m)*star (z (u*m))‖) ≤ 4*E ∧
  r*h^2*(bad.card:ℝ) ≤ 2*E ∧
  ∀ (D : ℕ → ℝ) (b : ℕ) (B η c : ℝ) (i j : ℤ),
    (∀ k ≤ b, |D (k+1)-D k| ≤ B) → ((b:ℝ)+1)*B+2*η < 2*Real.pi →
    |D 0-c-2*Real.pi*(i:ℝ)| ≤ η → |D (b+1)-c-2*Real.pi*(j:ℝ)| ≤ η → i = j := by
  intro a ha hMul z w K u v J r h hu huv hr hh hJne hz hwJ E bad
  classical
  have hu_pos : 0 < u := by omega
  have hv_pos : 0 < v := by omega
  have hu_ge1 : 1 ≤ u := by omega
  have hv_ge1 : 1 ≤ v := by omega
  have huI : ∀ m ∈ J, u * m ∈ Finset.Icc 1 K := by
    intro m hm
    have hmdata := hwJ m hm
    have hm1 : 1 ≤ m := hmdata.1
    have hvmK : v * m ≤ K := hmdata.2.1
    have hum1 : 1 ≤ u * m := by
      have := Nat.mul_pos hu_pos (by omega : 0 < m)
      omega
    have hum_le_v : u * m ≤ v * m :=
      Nat.mul_le_mul_right m (le_of_lt huv)
    exact Finset.mem_Icc.mpr ⟨hum1, by omega⟩
  have hvI : ∀ m ∈ J, v * m ∈ Finset.Icc 1 K := by
    intro m hm
    have hmdata := hwJ m hm
    have hm1 : 1 ≤ m := hmdata.1
    have hvmK : v * m ≤ K := hmdata.2.1
    have hvm1 : 1 ≤ v * m := by
      have := Nat.mul_pos hv_pos (by omega : 0 < m)
      omega
    exact Finset.mem_Icc.mpr ⟨hvm1, hvmK⟩
  let err : ℕ → ℝ := fun k => ‖z k - a k‖
  let e1 : ℕ → ℝ := fun m => err (u * m)
  let e2 : ℕ → ℝ := fun m => err (v * m)
  have hE_u : r * (∑ m ∈ J, (e1 m) ^ 2) ≤ E := by
    dsimp only [E, e1, err]
    calc
      r * ∑ m ∈ J, ‖z (u * m) - a (u * m)‖ ^ 2
          = ∑ m ∈ J, r * ‖z (u * m) - a (u * m)‖ ^ 2 := by
              rw [Finset.mul_sum]
      _ ≤ ∑ m ∈ J, w (u * m) * ‖z (u * m) - a (u * m)‖ ^ 2 := by
            apply Finset.sum_le_sum
            intro m hm
            have hw := (hwJ m hm).2.2.1
            exact mul_le_mul_of_nonneg_right hw (sq_nonneg _)
      _ = ∑ k ∈ J.image (fun m => u * m),
            w k * ‖z k - a k‖ ^ 2 := by
            rw [Finset.sum_image]
            intro x hx y hy hxy
            exact Nat.mul_left_cancel hu_pos hxy
      _ ≤ ∑ k ∈ Finset.Icc 1 K, w k * ‖z k - a k‖ ^ 2 := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro k hk
              rcases Finset.mem_image.mp hk with ⟨m, hm, rfl⟩
              exact huI m hm
            · intro k hk hknot
              have hw0 : 0 ≤ w k := (hz k hk).2
              exact mul_nonneg hw0 (sq_nonneg _)
  have hE_v : r * (∑ m ∈ J, (e2 m) ^ 2) ≤ E := by
    dsimp only [E, e2, err]
    calc
      r * ∑ m ∈ J, ‖z (v * m) - a (v * m)‖ ^ 2
          = ∑ m ∈ J, r * ‖z (v * m) - a (v * m)‖ ^ 2 := by
              rw [Finset.mul_sum]
      _ ≤ ∑ m ∈ J, w (v * m) * ‖z (v * m) - a (v * m)‖ ^ 2 := by
            apply Finset.sum_le_sum
            intro m hm
            have hw := (hwJ m hm).2.2.2
            exact mul_le_mul_of_nonneg_right hw (sq_nonneg _)
      _ = ∑ k ∈ J.image (fun m => v * m),
            w k * ‖z k - a k‖ ^ 2 := by
            rw [Finset.sum_image]
            intro x hx y hy hxy
            exact Nat.mul_left_cancel hv_pos hxy
      _ ≤ ∑ k ∈ Finset.Icc 1 K, w k * ‖z k - a k‖ ^ 2 := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro k hk
              rcases Finset.mem_image.mp hk with ⟨m, hm, rfl⟩
              exact hvI m hm
            · intro k hk hknot
              have hw0 : 0 ≤ w k := (hz k hk).2
              exact mul_nonneg hw0 (sq_nonneg _)
  let wterm : ℕ → ℂ := fun m => z (v * m) * star (z (u * m))
  let c0 : ℂ := a v * star (a u)
  let rterm : ℕ → ℂ := fun m => wterm m * star c0
  have hc0norm : ‖c0‖ = 1 := by
    dsimp only [c0]
    rw [norm_mul, norm_star, ha v hv_ge1, ha u hu_ge1]
    norm_num
  have hc0_star_mul : star c0 * c0 = 1 := star_mul_self_eq_one hc0norm
  have hwterm_eq : ∀ m : ℕ, wterm m = rterm m * c0 := by
    intro m
    dsimp only [rterm]
    rw [mul_assoc, hc0_star_mul, mul_one]
  have hsum_w_eq : (∑ m ∈ J, wterm m) = (∑ m ∈ J, rterm m) * c0 := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro m hm
    exact hwterm_eq m
  have hrm_norm : ∀ m ∈ J, ‖rterm m‖ = 1 := by
    intro m hm
    have humI := huI m hm
    have hvmI := hvI m hm
    have hzum : ‖z (u * m)‖ = 1 := (hz (u * m) humI).1
    have hzvm : ‖z (v * m)‖ = 1 := (hz (v * m) hvmI).1
    have hwterm_norm : ‖wterm m‖ = 1 := by
      dsimp only [wterm]
      rw [norm_mul, hzvm, norm_star, hzum, mul_one]
    dsimp only [rterm]
    rw [norm_mul, hwterm_norm, norm_star, hc0norm, mul_one]
  have hc0_eq : ∀ m ∈ J, a (v * m) * star (a (u * m)) = c0 := by
    intro m hm
    have hm1 := (hwJ m hm).1
    have hav : a (v * m) = a v * a m := hMul v m hv_ge1 hm1
    have hau : a (u * m) = a u * a m := hMul u m hu_ge1 hm1
    have hconj : star (a (u * m)) = star (a m) * star (a u) := by
      rw [hau, star_mul]
    have hmul : a m * star (a m) = 1 := mul_star_eq_one (ha m hm1)
    calc
      a (v * m) * star (a (u * m))
          = (a v * a m) * (star (a m) * star (a u)) := by rw [hav, hconj]
      _ = a v * star (a u) := by
            calc
              (a v * a m) * (star (a m) * star (a u))
                  = a v * (a m * star (a m)) * star (a u) := by ring
              _ = a v * star (a u) := by rw [hmul]; ring
      _ = c0 := rfl
  have hrterm_diff_norm : ∀ m ∈ J,
      ‖1 - rterm m‖ = ‖c0 - wterm m‖ := by
    intro m hm
    have h : 1 - rterm m = (c0 - wterm m) * star c0 := by
      have hc0star : c0 * star c0 = 1 := mul_star_eq_one hc0norm
      dsimp only [rterm]
      rw [sub_mul, hc0star]
    rw [h, norm_mul, norm_star, hc0norm, mul_one]
  have hc0_sub_w : ∀ m ∈ J,
      ‖c0 - wterm m‖ ≤ e1 m + e2 m := by
    intro m hm
    have humI := huI m hm
    have hvmI := hvI m hm
    have hm1 := (hwJ m hm).1
    have hnorm_a_v : ‖a (v * m)‖ = 1 := by
      apply ha
      have hpos : 0 < v * m := Nat.mul_pos hv_pos (by omega : 0 < m)
      omega
    have hnorm_z_v : ‖z (v * m)‖ = 1 := (hz (v * m) hvmI).1
    have hnorm_a_u : ‖a (u * m)‖ = 1 := by
      apply ha
      have hpos : 0 < u * m := Nat.mul_pos hu_pos (by omega : 0 < m)
      omega
    have hnorm_z_u : ‖z (u * m)‖ = 1 := (hz (u * m) humI).1
    have hdiff_v : ‖a (v * m) - z (v * m)‖ = e2 m := by
      rw [norm_sub_rev]
    have hstar_diff : ‖star (a (u * m)) - star (z (u * m))‖ = e1 m := by
      rw [← star_sub, norm_star]
      change ‖a (u * m) - z (u * m)‖ = ‖z (u * m) - a (u * m)‖
      rw [norm_sub_rev]
    have hdecomp : c0 - wterm m =
        (a (v * m) - z (v * m)) * star (a (u * m)) +
        z (v * m) * (star (a (u * m)) - star (z (u * m))) := by
      rw [← hc0_eq m hm]
      dsimp only [wterm]
      ring
    rw [hdecomp]
    calc
      ‖(a (v * m) - z (v * m)) * star (a (u * m)) +
          z (v * m) * (star (a (u * m)) - star (z (u * m)))‖
          ≤ ‖(a (v * m) - z (v * m)) * star (a (u * m))‖ +
            ‖z (v * m) * (star (a (u * m)) - star (z (u * m)))‖ :=
              norm_add_le _ _
      _ = e2 m + e1 m := by
            rw [norm_mul, norm_mul, norm_star, hnorm_a_u, hnorm_z_v,
              hdiff_v, hstar_diff]
            ring
      _ = e1 m + e2 m := by ring
  have hrm_error : ∀ m ∈ J, ‖1 - rterm m‖ ≤ e1 m + e2 m := by
    intro m hm
    rw [hrterm_diff_norm m hm]
    exact hc0_sub_w m hm
  have hcard_sub_r : (J.card : ℝ) - ‖∑ m ∈ J, rterm m‖ ≤
      ∑ m ∈ J, ((e1 m) ^ 2 + (e2 m) ^ 2) := by
    have hre := Complex.re_le_norm (∑ m ∈ J, rterm m)
    have hstep1 : (J.card : ℝ) - ‖∑ m ∈ J, rterm m‖ ≤
        (J.card : ℝ) - (∑ m ∈ J, rterm m).re := by linarith
    have hcard_sum : (J.card : ℝ) = ∑ m ∈ J, (1 : ℝ) := by simp
    have hstep2 : (J.card : ℝ) - (∑ m ∈ J, rterm m).re =
        ∑ m ∈ J, (1 - (rterm m).re) := by
      rw [hcard_sum, Complex.re_sum, Finset.sum_sub_distrib]
    have hstep3 : (∑ m ∈ J, (1 - (rterm m).re)) =
        ∑ m ∈ J, (1 / 2) * ‖1 - rterm m‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro m hm
      have hsq := norm_one_sub_sq (hrm_norm m hm)
      linarith
    have hstep4 : (∑ m ∈ J, (1 / 2) * ‖1 - rterm m‖ ^ 2) ≤
        ∑ m ∈ J, ((e1 m) ^ 2 + (e2 m) ^ 2) := by
      apply Finset.sum_le_sum
      intro m hm
      have hle := hrm_error m hm
      have he1 : 0 ≤ e1 m := by
        dsimp only [e1, err]; exact norm_nonneg _
      have he2 : 0 ≤ e2 m := by
        dsimp only [e2, err]; exact norm_nonneg _
      have hnormnonneg : 0 ≤ ‖1 - rterm m‖ := norm_nonneg _
      have hsqle : ‖1 - rterm m‖ ^ 2 ≤ (e1 m + e2 m) ^ 2 :=
        pow_le_pow_left₀ hnormnonneg hle 2
      have hpt : (e1 m + e2 m) ^ 2 ≤ 2 * ((e1 m) ^ 2 + (e2 m) ^ 2) := by
        nlinarith [sq_nonneg (e1 m - e2 m)]
      nlinarith [hsqle, hpt]
    calc
      (J.card : ℝ) - ‖∑ m ∈ J, rterm m‖
          ≤ (J.card : ℝ) - (∑ m ∈ J, rterm m).re := hstep1
      _ = ∑ m ∈ J, (1 - (rterm m).re) := hstep2
      _ = ∑ m ∈ J, (1 / 2) * ‖1 - rterm m‖ ^ 2 := hstep3
      _ ≤ ∑ m ∈ J, ((e1 m) ^ 2 + (e2 m) ^ 2) := hstep4
  have hpart1 : 2 * r *
      ((J.card : ℝ) - ‖∑ m ∈ J, z (v * m) * star (z (u * m))‖) ≤ 4 * E := by
    have hnorm_sum_eq : ‖∑ m ∈ J, wterm m‖ = ‖∑ m ∈ J, rterm m‖ := by
      rw [hsum_w_eq, norm_mul, hc0norm, mul_one]
    have hcard_sub_w : (J.card : ℝ) - ‖∑ m ∈ J, wterm m‖ ≤
        ∑ m ∈ J, ((e1 m) ^ 2 + (e2 m) ^ 2) := by
      rw [hnorm_sum_eq]
      exact hcard_sub_r
    have hsum_split : (∑ m ∈ J, ((e1 m) ^ 2 + (e2 m) ^ 2)) =
        (∑ m ∈ J, (e1 m) ^ 2) + (∑ m ∈ J, (e2 m) ^ 2) :=
      Finset.sum_add_distrib
    calc
      2 * r * ((J.card : ℝ) - ‖∑ m ∈ J, z (v * m) * star (z (u * m))‖)
          = 2 * r * ((J.card : ℝ) - ‖∑ m ∈ J, wterm m‖) := by
              dsimp only [wterm]
      _ ≤ 2 * r * (∑ m ∈ J, ((e1 m) ^ 2 + (e2 m) ^ 2)) :=
            mul_le_mul_of_nonneg_left hcard_sub_w (by positivity)
      _ = 2 * (r * (∑ m ∈ J, (e1 m) ^ 2) +
            r * (∑ m ∈ J, (e2 m) ^ 2)) := by
            rw [hsum_split]
            ring
      _ ≤ 2 * E + 2 * E := by
            have h1 := mul_le_mul_of_nonneg_left hE_u (by norm_num : (0:ℝ) ≤ 2)
            have h2 := mul_le_mul_of_nonneg_left hE_v (by norm_num : (0:ℝ) ≤ 2)
            linarith
      _ = 4 * E := by ring
  have hpart2 : r * h ^ 2 * (bad.card : ℝ) ≤ 2 * E := by
    have hconst : r * h ^ 2 * (bad.card : ℝ) = ∑ m ∈ bad, r * h ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
      ring
    have hpt : ∀ m ∈ bad, r * h ^ 2 ≤ r * ((e1 m) ^ 2 + (e2 m) ^ 2) := by
      intro m hm
      have hmb := Finset.mem_filter.mp hm
      have hcond := hmb.2
      have he1 : 0 ≤ e1 m := by
        dsimp only [e1, err]; exact norm_nonneg _
      have he2 : 0 ≤ e2 m := by
        dsimp only [e2, err]; exact norm_nonneg _
      have hsq : h ^ 2 ≤ (e1 m) ^ 2 + (e2 m) ^ 2 := by
        rcases hcond with hlt | hlt
        · have hle : h ≤ e1 m := le_of_lt hlt
          have h1 := pow_le_pow_left₀ (le_of_lt hh) hle 2
          nlinarith [h1, sq_nonneg (e2 m)]
        · have hle : h ≤ e2 m := le_of_lt hlt
          have h2 := pow_le_pow_left₀ (le_of_lt hh) hle 2
          nlinarith [h2, sq_nonneg (e1 m)]
      exact mul_le_mul_of_nonneg_left hsq (by positivity)
    have hsub : bad ⊆ J := by
      intro m hm
      exact (Finset.mem_filter.mp hm).1
    have hnonneg : ∀ m ∈ J, m ∉ bad → 0 ≤ r * ((e1 m) ^ 2 + (e2 m) ^ 2) := by
      intro m hm hmn
      have he1 : 0 ≤ e1 m := by
        dsimp only [e1, err]; exact norm_nonneg _
      have he2 : 0 ≤ e2 m := by
        dsimp only [e2, err]; exact norm_nonneg _
      positivity
    calc
      r * h ^ 2 * (bad.card : ℝ) = ∑ m ∈ bad, r * h ^ 2 := hconst
      _ ≤ ∑ m ∈ bad, r * ((e1 m) ^ 2 + (e2 m) ^ 2) := by
            apply Finset.sum_le_sum
            intro m hm
            exact hpt m hm
      _ ≤ ∑ m ∈ J, r * ((e1 m) ^ 2 + (e2 m) ^ 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub hnonneg
      _ = r * ((∑ m ∈ J, (e1 m) ^ 2) +
            (∑ m ∈ J, (e2 m) ^ 2)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ = r * (∑ m ∈ J, (e1 m) ^ 2) +
            r * (∑ m ∈ J, (e2 m) ^ 2) := by ring
      _ ≤ E + E := by linarith [hE_u, hE_v]
      _ = 2 * E := by ring
  have hpart3 : ∀ (D : ℕ → ℝ) (b : ℕ) (B η c : ℝ) (i j : ℤ),
      (∀ k ≤ b, |D (k+1) - D k| ≤ B) → ((b:ℝ)+1)*B+2*η < 2*Real.pi →
      |D 0-c-2*Real.pi*(i:ℝ)| ≤ η →
      |D (b+1)-c-2*Real.pi*(j:ℝ)| ≤ η → i = j := by
    intro D b B η c i j hdiff hlt h0 h1
    have htel := telescope_bound D b B hdiff
    let e0 : ℝ := D 0 - c - 2*Real.pi*(i:ℝ)
    let e1r : ℝ := D (b+1) - c - 2*Real.pi*(j:ℝ)
    have h0e : |e0| ≤ η := by simpa [e0] using h0
    have h1e : |e1r| ≤ η := by simpa [e1r] using h1
    have hkey : 2*Real.pi*((j:ℝ)-(i:ℝ)) =
        (D (b+1)-D 0) - e1r + e0 := by
      dsimp only [e0, e1r]; ring
    have habs : 2*Real.pi*|(j:ℝ)-(i:ℝ)| ≤
        |D (b+1)-D 0| + |e1r| + |e0| := by
      have hleft : 2*Real.pi*|(j:ℝ)-(i:ℝ)| =
          |2*Real.pi*((j:ℝ)-(i:ℝ))| := by
        rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2*Real.pi)]
      rw [hleft, hkey]
      have htri1 := abs_add_le ((D (b+1)-D 0) - e1r) e0
      have htri2 := abs_sub (D (b+1)-D 0) e1r
      linarith
    have hbound : 2*Real.pi*|(j:ℝ)-(i:ℝ)| < 2*Real.pi := by
      have h2eta : |e1r| + |e0| ≤ η + η := add_le_add h1e h0e
      have hsum : |D (b+1)-D 0| + |e1r| + |e0| ≤
          ((b:ℝ)+1)*B + 2*η := by linarith
      linarith
    have hlt1 : |(j:ℝ)-(i:ℝ)| < 1 := by
      by_contra hnot
      have hge : (1:ℝ) ≤ |(j:ℝ)-(i:ℝ)| := by linarith
      have hmul : 2*Real.pi*1 ≤ 2*Real.pi*|(j:ℝ)-(i:ℝ)| :=
        mul_le_mul_of_nonneg_left hge (by positivity)
      linarith
    have hcast_abs : |(j:ℝ)-(i:ℝ)| = |((j-i : ℤ):ℝ)| := by
      rw [← Int.cast_sub]
    have hk_abs_real : |((j-i : ℤ):ℝ)| < 1 := by
      rw [← hcast_abs]
      exact hlt1
    have hk_zero : j - i = 0 := by
      by_contra hne
      have hge : (1:ℝ) ≤ |((j-i : ℤ):ℝ)| := by
        have hint : (1:ℤ) ≤ |j-i| := Int.one_le_abs hne
        have hreal : ((1:ℤ):ℝ) ≤ ((|j-i| : ℤ) : ℝ) := by
          exact_mod_cast hint
        rw [Int.cast_abs] at hreal
        simpa using hreal
      linarith
    have hji : j = i := sub_eq_zero.mp hk_zero
    exact hji.symm
  exact ⟨hpart1, hpart2, hpart3⟩
