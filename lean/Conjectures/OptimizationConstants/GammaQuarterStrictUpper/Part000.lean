import Mathlib

-- 来源单元：GammaMeasure
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
section
namespace GammaMeasure
open Finset

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem consecutive_nonneg (j : ℤ) : 0 ≤ j * (j + 1) := by
  rcases le_or_gt 0 j with hj | hj
  · exact mul_nonneg hj (by omega)
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem square_shift (j n : ℤ) : 0 ≤ j^2 + j + n^2 := by
  nlinarith [consecutive_nonneg j, sq_nonneg n]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hex_shift (j n : ℤ) : 0 ≤ j^2 - j*n + n^2 + j := by
  nlinarith [consecutive_nonneg j, consecutive_nonneg (j-n), consecutive_nonneg n]


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem factor_budget {ι : Type*} (I : Finset ι) (e x y : ι → ℕ) (ν M a₀ a b : ℕ)
    (hx : a₀ + ∑ i ∈ I, e i * x i ≤ a) (hy : ∑ i ∈ I, e i * y i ≤ b) :
    ν*M*a₀ + ∑ i ∈ I, e i*(4*x i*y i + 2*y i + min M (y i)) ≤ a*max (ν*M) (4*b) + 3*b := by
  let C := max (ν*M) (4*b)
  have hi (i : ι) (h : i ∈ I) :
      e i*(4*x i*y i + 2*y i + min M (y i)) ≤ C*(e i*x i) + 3*(e i*y i) := by
    by_cases he : e i = 0
    · simp [he]
    have hyi : e i*y i ≤ b := (single_le_sum (f := fun l ↦ e l*y l)
      (fun _ _ ↦ Nat.zero_le _) h).trans hy
    have hy' : y i ≤ b := (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero he)).trans hyi
    have hm : 4*y i ≤ C := (Nat.mul_le_mul_left 4 hy').trans (le_max_right _ _)
    calc
      _ ≤ e i*(4*x i*y i + 2*y i + y i) := by gcongr; exact min_le_right _ _
      _ = (4*y i)*(e i*x i) + 3*(e i*y i) := by ring
      _ ≤ _ := by gcongr
  have hsum := sum_le_sum hi
  simp only [sum_add_distrib, ← mul_sum] at hsum
  calc
    _ ≤ C*a₀ + (C*(∑ i ∈ I, e i*x i) + 3*(∑ i ∈ I, e i*y i)) :=
      Nat.add_le_add (Nat.mul_le_mul_right _ (le_max_left _ _)) hsum
    _ = C*(a₀ + ∑ i ∈ I, e i*x i) + 3*(∑ i ∈ I, e i*y i) := by ring
    _ ≤ C*a + 3*b := by gcongr
    _ = _ := by rw [Nat.mul_comm C a]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Accepts (D K U c m : ℕ) : Prop := 208*D*m > 625*(U*D + c*K*m + 1)
deriving Decidable

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem quarter_conversion :
    let D := 51798194527
    let K := 3269750364
    let U := K+(10*K+20+999999)/1000000
    let m := 40719172165
    Accepts D K U 4 m ∧ ¬ Accepts D K U 4 (m-1) ∧
      U*D+4*K*m+1 = 701934971139715373915 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem third_conversion :
    let D := 30285331547
    let K := 2547390562
    let U := K+(10*K+20+999999)/1000000
    let m := 31660276516
    Accepts D K U 3 m ∧ ¬ Accepts D K U 3 (m-1) ∧
      U*D+3*K*m+1 = 319102607999910413669 := by decide



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem integration_denominator {b t : ℕ} (n : Fin b → ℕ) (h : ∑ i, n i ≤ t) :
    (∏ i, max 1 (n i)) ∣ ∏ j : Fin b, (Icc 1 (t/(j.val+1))).lcm id := by
  let σ := Tuple.sortDesc n
  have hs : ∑ i, n (σ i) ≤ t := by rwa [Equiv.sum_comp σ n]
  rw [← Equiv.prod_comp σ (fun i ↦ max 1 (n i))]
  apply prod_dvd_prod_of_dvd
  intro i _
  have hsum : (i.val+1)*n (σ i) ≤ t := calc
    _ = ∑ _j ∈ Iic i, n (σ i) := by simp [Fin.card_Iic]
    _ ≤ ∑ j ∈ Iic i, n (σ j) :=
      sum_le_sum (fun j hj ↦ Tuple.antitone_sortDesc n (mem_Iic.mp hj))
    _ ≤ ∑ j, n (σ j) := sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)
    _ ≤ t := hs
  by_cases hn : n (σ i) = 0
  · simp [hn]
  have hpos : 1 ≤ n (σ i) := Nat.pos_of_ne_zero hn
  rw [max_eq_right hpos]
  apply dvd_lcm (f := id) (b := n (σ i))
  exact mem_Icc.mpr ⟨hpos, (Nat.le_div_iff_mul_le (by omega)).mpr
    (by rwa [Nat.mul_comm])⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem blaschke_log_lower (w : ℂ) (hw : ‖w‖ < 1) :
    -w.re - ‖w‖^2 / (2*(1-‖w‖)) ≤ Real.log ‖1-w‖ := by
  have h := Complex.norm_log_one_add_sub_self_le (z := -w) (by simpa)
  let z := Complex.log (1 + -w) - -w
  have hr := (neg_le_abs z.re).trans (Complex.abs_re_le_norm z)
  dsimp [z] at hr
  simp only [Complex.log_re, ← sub_eq_add_neg] at hr
  rw [norm_neg, ← sub_eq_add_neg] at h
  have he : ‖w‖^2 * (1-‖w‖)⁻¹ / 2 = ‖w‖^2 / (2*(1-‖w‖)) := by
    simp [div_eq_mul_inv, mul_comm, mul_assoc]
  rw [he] at h
  linarith


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem disk_product {ι : Type*} (I : Finset ι) (hI : I.Nonempty) (z : ℂ)
    (nodes : ι → ℂ) (V : ℝ)
    (h : ∑ i ∈ I, ‖z - nodes i‖ ^ 2 ≤ I.card * V) :
    ∏ i ∈ I, ‖z-nodes i‖ ≤ V^((I.card : ℝ)/2) := by
  have hc : (0 : ℝ) < I.card := by exact_mod_cast card_pos.mpr hI
  have hg := Real.geom_mean_le_arith_mean I (fun _ ↦ (1 : ℝ))
    (fun i ↦ ‖z-nodes i‖^2) (by simp) (by simpa) (fun _ _ ↦ sq_nonneg _)
  simp only [Real.rpow_one, sum_const, nsmul_eq_mul, mul_one, one_mul] at hg
  have hg' := hg.trans ((div_le_iff₀ hc).mpr (show ∑ i ∈ I, ‖z - nodes i‖^2 ≤ V * I.card by
    linarith))
  rw [prod_pow] at hg'
  have hp : 0 ≤ ∏ i ∈ I, ‖z-nodes i‖ := prod_nonneg (fun _ _ ↦ norm_nonneg _)
  have hh := Real.rpow_le_rpow (Real.rpow_nonneg (sq_nonneg _) _) hg' (by positivity : 0 ≤
      (I.card:ℝ)/2)
  rwa [← Real.rpow_natCast, ← Real.rpow_mul hp, ← Real.rpow_mul hp,
    show (↑(2:ℕ):ℝ)*(I.card:ℝ)⁻¹*((I.card:ℝ)/2) = 1 by push_cast; field_simp,
    Real.rpow_one] at hh



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem determinant_comparison (L r d Φ₀ Φ ρ C Δ B q : ℝ)
    (hL : r < L) (hd : 0 ≤ d) (hΦ₀ : 0 ≤ Φ₀)
    (hρ : 0 ≤ ρ) (hC : 0 ≤ C) (hB : 0 < B) (hq : r ≤ q * (L - r))
    (lower : -d * (r * Φ₀ + (L - r) * Φ) - d / 2 * L * C ≤ Δ)
    (upper : Δ ≤ L / 2 * C + r * ρ + (L - r) * Real.log B) :
    Real.exp (-(d*(Φ+q*Φ₀)+q*ρ+(1+q)*(d+1)/2*C)) ≤ B := by
  rw [← Real.exp_log hB]
  apply Real.exp_le_exp.mpr
  apply le_of_mul_le_mul_right ?_ (sub_pos.mpr hL)
  nlinarith [lower.trans upper, mul_nonneg (sub_nonneg.mpr hq)
    (show 0 ≤ d*Φ₀ + ρ + (d+1)/2*C by positivity)]

open scoped ComplexConjugate in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem disk_second_moment {ι : Type*} (I : Finset ι) (nodes : ι → ℂ) (z : ℂ) :
    ∑ i ∈ I, ‖z-nodes i‖^2 ≤ I.card * ‖z‖^2 + (∑ i ∈ I, ‖nodes i‖^2) +
      2*‖z‖*‖∑ i ∈ I, nodes i‖ := by
  simp_rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, sum_sub_distrib,
    sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← Complex.re_sum,
    ← mul_sum, ← map_sum]
  have h := (neg_le_abs (z * conj (∑ i ∈ I, nodes i)).re).trans
    (Complex.abs_re_le_norm _)
  rw [norm_mul, Complex.norm_conj] at h
  linarith




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem summed_diaz {ι : Type*} (I : Finset ι) (e d τ w B : ι → ℝ)
    (D t β C : ℝ) (hD : 1 ≤ D)
    (he : ∀ i ∈ I, 0 ≤ e i) (hd : ∀ i ∈ I, 1 ≤ d i ∧ d i ≤ D)
    (hτ : ∀ i ∈ I, 0 ≤ τ i)
    (deg : ∑ i ∈ I, e i * d i ≤ D) (mass : ∑ i ∈ I, e i * τ i ≤ t)
    (cost : ∑ i ∈ I, e i * B i ≤ C) (weight : β * D * t ≤ ∑ i ∈ I, e i * w i)
    (root : ∀ i ∈ I, w i ≤ d i * τ i / 3 + 2 * B i + d i * Real.log 2 + d i * Real.log (d i) / 6) :
    β*D*t ≤ D*t/3 + 2*C + D*(Real.log 2 + Real.log D/6) := by
  let l := Real.log 2 + Real.log D/6
  have hl : 0 ≤ l := by dsimp [l]; positivity [Real.log_nonneg hD]
  have hi (i : ι) (h : i ∈ I) :
      e i*w i ≤ (D/3)*(e i*τ i) + 2*(e i*B i) + l*(e i*d i) := by
    have hlog := Real.log_le_log (by linarith [(hd i h).1]) (hd i h).2
    have ht := mul_le_mul_of_nonneg_right (hd i h).2 (hτ i h)
    have hs := mul_le_mul_of_nonneg_left hlog (show 0 ≤ d i by linarith [(hd i h).1])
    apply (mul_le_mul_of_nonneg_left (root i h) (he i h)).trans
    dsimp [l]
    nlinarith [mul_nonneg (he i h) (sub_nonneg.mpr ht),
      mul_nonneg (he i h) (sub_nonneg.mpr hs)]
  have total := weight.trans (sum_le_sum hi)
  simp only [sum_add_distrib, ← mul_sum] at total
  calc
    _ ≤ _ := total
    _ ≤ (D/3)*t + 2*C + l*D := by gcongr
    _ = _ := by dsimp [l]; ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conversion_contradiction {D m h β U c K η ℓ : ℝ}
    (hD : 0 < D) (hm : 0 < m) (hh : 0 < h)
    (accept : U * D + c * K * m + 1 < η * D * m)
    (margin : 2 * η < β - 1 / 3 - ℓ / (m * h)) :
    ¬ β*D*(m*h) ≤ D*(m*h)/3 + 2*((U*D+c*K*m)*h) + D*ℓ := by
  have hmh := mul_pos hm hh
  have hbudget : ℓ/(m*h) < β-1/3-2*η := by linarith
  have hlog := (div_lt_iff₀ hmh).mp hbudget
  nlinarith [mul_lt_mul_of_pos_left hlog hD, mul_lt_mul_of_pos_right accept hh]



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jet_vandermonde {K R : Type*} [Field K] [CommRing R] (φ : K →+* R)
    {n : ℕ} (c : Fin n → K) (hc : Function.Injective c) (y : R) (u : Fin n → R)
    (h : ∀ i, ∑ j : Fin n, (φ (c i) + y) ^ j.val * u j = 0) : u = 0 := by
  let V := Matrix.vandermonde fun i ↦ φ (c i) + y
  have hd : IsUnit V.det := by
    dsimp [V]; rw [Matrix.det_vandermonde_add, Matrix.det_vandermonde]
    simpa [Matrix.det_vandermonde] using
      (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hc)).map φ
  apply Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr hd)
  simpa only [Matrix.mulVec_zero] using (funext h : V.mulVec u = 0)

open PowerSeries in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem horizontal_contact {K : Type*} [Field K] (x : K⟦X⟧) (u : K) (ν : ℕ)
    (hx : constantCoeff x = u) (hν : (x - C u).order = ν)
    (p : Polynomial K) (hp : p ≠ 0) :
    (p.eval₂ C x).order = (p.rootMultiplicity u * ν : ℕ) := by
  obtain ⟨q, he, hq⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp u
  have hq' : q.eval u ≠ 0 := fun h ↦ hq (Polynomial.dvd_iff_isRoot.mpr h)
  have hconst : constantCoeff (q.eval₂ C x) = q.eval u := by
    clear he hq hq'
    induction q using Polynomial.induction_on' with
    | add a b ha hb => simp [ha,hb]
    | monomial n a => simp [Polynomial.eval₂_monomial, hx]
  have hu : IsUnit (q.eval₂ C x) := isUnit_iff_constantCoeff.mpr (hconst ▸
      isUnit_iff_ne_zero.mpr hq')
  conv_lhs => rw [he]
  simp [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_sub,
    order_mul, order_pow, order_zero_of_isUnit hu, hν, nsmul_eq_mul]

open PowerSeries in



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem many_rows_full_rank {K : Type*} [Field K] (x y : K⟦X⟧) (u : K) (ν a b M T : ℕ)
    (hx : constantCoeff x = u) (hν : (x - C u).order = ν)
    (hm : b < M) (ht : ν * a < T) (c : Fin M → K) (hc : Function.Injective c)
    (p : Fin (b + 1) → Polynomial K) (hp : ∀ j, (p j).natDegree ≤ a)
    (jets : ∀ i, X ^ T ∣ ∑ j : Fin (b + 1), (C (c i) + y) ^ j.val * (p j).eval₂ C x) :
    p = 0 := by
  classical
  let I : Ideal K⟦X⟧ := Ideal.span {X^T}
  let ψ := Ideal.Quotient.mk I
  let pick := Fin.castLEEmb hm
  let c' := c ∘ pick
  have hzero := jet_vandermonde (ψ.comp C) c' (hc.comp pick.injective) (ψ y)
    (fun j ↦ ψ ((p j).eval₂ C x)) (by
      intro i
      have hmem : ψ (∑ j : Fin (b+1), (C (c (pick i))+y)^j.val * (p j).eval₂ C x) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (jets (pick i)))
      simpa [map_sum, map_mul, map_add, map_pow, c'] using hmem)
  funext j
  by_contra h
  change p j ≠ 0 at h
  have hmem := Ideal.Quotient.eq_zero_iff_mem.mp (congrFun hzero j)
  have hdvd : X^T ∣ (p j).eval₂ C x := Ideal.mem_span_singleton.mp hmem
  have horder := nat_le_order_iff.mpr (X_pow_dvd_iff.mp hdvd)
  rw [horizontal_contact x u ν hx hν (p j) h] at horder
  have hmult : (p j).rootMultiplicity u ≤ (p j).natDegree := by
    simpa using Polynomial.natDegree_le_of_dvd ((p j).pow_rootMultiplicity_dvd u) h
  have hT : T ≤ (p j).rootMultiplicity u * ν := by exact_mod_cast horder
  exact (not_le.mpr ht) (hT.trans (by rw [Nat.mul_comm]; gcongr; exact hmult.trans (hp j)))



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem column_denominator {b t : ℕ} (n d : Fin b → ℕ) (hn : ∑ i, n i ≤ t)
    (hd : ∀ i, d i ∣ 3 * max 1 (n i)) :
    (∏ i, d i) ∣ 3^b * ∏ j : Fin b, (Icc 1 (t/(j.val+1))).lcm id := by
  apply (prod_dvd_prod_of_dvd d (fun i ↦ 3*max 1 (n i)) (fun i _ ↦ hd i)).trans
  simp only [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  exact Nat.mul_dvd_mul_left _ (integration_denominator n hn)


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem separation_cost {ι : Type*} (I : Finset ι) (e d τ : ι → ℝ)
    (D m K U c h : ℝ) (hK : 0 ≤ K) (hc : 0 ≤ c) (hh : 0 ≤ h)
    (degree : ∑ i ∈ I, e i * d i ≤ D) (height : ∑ i ∈ I, e i * τ i ≤ m * h)
    (number : ∑ i ∈ I, e i ≤ D) (margin : 10 * K + Real.log 100 ≤ (U - K) * h)
    (hD : 0 ≤ D) :
    ∑ i ∈ I, e i*(K*d i*(h+10)+c*K*τ i+Real.log 100) ≤ (U*D+c*K*m)*h := by
  calc
    _ = (K*(h+10))*(∑ i ∈ I, e i*d i) + (c*K)*(∑ i ∈ I, e i*τ i) +
        Real.log 100*(∑ i ∈ I, e i) := by
      simp only [mul_sum, ← sum_add_distrib]; apply sum_congr rfl; intros; ring
    _ ≤ (K*(h+10))*D + c*K*(m*h) + Real.log 100*D := by gcongr
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right margin hD]




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem height_to_denominator (x : ℝ) (hx : |x| < 4) (H₀ J ε : ℝ)
    (hJ : 0 ≤ J) (hε : 0 < ε) (a : ℤ) (q : ℕ) (hq : 1 < q)
    (large : H₀ ≤ Real.log q) (loss : J * Real.log 5 < ε * Real.log q)
    (estimate : let h := Real.log (max |(a : ℝ)| (q : ℝ))
                H₀ ≤ h → Real.exp (-J * h) < |x - (a : ℝ) / q|) :
    (q:ℝ)^(-(J+ε)) < |x-(a:ℝ)/q| := by
  have hq1 : (1:ℝ) < q := by exact_mod_cast hq
  have hq0 : (0:ℝ) < q := zero_lt_one.trans hq1
  have bound := estimate (large.trans (Real.log_le_log hq0 (le_max_right _ _)))
  rw [Real.rpow_def_of_pos hq0]
  by_cases close : |x-(a:ℝ)/q| ≤ 1
  · have hratio : |(a:ℝ)/q| < 5 := by
      have := abs_sub_le ((a:ℝ)/q) x 0
      rw [sub_zero,sub_zero,abs_sub_comm] at this
      linarith
    rw [abs_div, abs_of_pos hq0] at hratio
    have hmax : max |(a:ℝ)| (q:ℝ) ≤ 5*q :=
      max_le (le_of_lt ((div_lt_iff₀ hq0).mp hratio)) (by linarith)
    have hlog := Real.log_le_log (hq0.trans_le (le_max_right _ _)) hmax
    rw [Real.log_mul (by norm_num) hq0.ne'] at hlog
    apply lt_trans _ bound
    apply Real.exp_lt_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hlog hJ]
  · apply (Real.exp_lt_one_iff.mpr ?_).trans (lt_of_not_ge close)
    exact mul_neg_of_pos_of_neg (Real.log_pos hq1) (by linarith)



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem diaz_log_weight (d : ℕ) (hd : 0 < d) (v R B τ : ℝ)
    (hv : 0 ≤ v) (far : Real.exp (-B) ≤ R)
    (diaz : R ^ 6 ≤ v ^ 3 * (2 : ℝ) ^ (3 * d) * (d : ℝ) ^ ((d : ℝ) / 2) * Real.exp (τ * d)) :
    0 < v ∧ -Real.log v ≤ (d:ℝ)*τ/3 + 2*B + d*Real.log 2 + d*Real.log d/6 := by
  have hR := (Real.exp_pos _).trans_le far
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hv' : 0 < v := by
    rcases hv.eq_or_lt with he|h
    · rw [← he] at diaz
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] at diaz
      exact False.elim ((not_le.mpr (pow_pos hR 6)) diaz)
    · exact h
  have hl := Real.log_le_log (pow_pos hR 6) diaz
  have hlR := Real.log_le_log (Real.exp_pos _) far
  rw [Real.log_exp] at hlR
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,Real.log_rpow hd',Real.log_exp] at hl
  push_cast at hl
  exact ⟨hv', by linarith⟩



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem three_term_exclusion {a b c P : ℝ} (ha : a < Real.exp (-P) / 3)
    (hb : b < Real.exp (-P) / 3) (hc : c < Real.exp (-P) / 3) :
    ¬ Real.exp (-P) ≤ a+b+c := by linarith


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem interval_pigeonhole {ι : Type*} [Fintype ι] (f : ι → ℝ) (W : ℝ)
    (hW : 0 < W) (n : ℕ) (hn : 0 < n) (hc : n + 1 < Fintype.card ι)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ W) :
    ∃ i j, i ≠ j ∧ |f i-f j| < W/n := by
  let g (i : ι) := (n:ℝ)*f i/W
  have h₀ i : 0 ≤ g i := div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hf i).1) hW.le
  have h₁ i : g i ≤ n := (div_le_iff₀ hW).mpr (by gcongr; exact (hf i).2)
  let bin (i : ι) : Fin (n+1) := ⟨⌊g i⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le (h₁ i))⟩
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt bin (by simpa)
  have he : ⌊g i⌋₊ = ⌊g j⌋₊ := congrArg Fin.val eq
  have a := Nat.floor_le (h₀ i)
  have b := Nat.floor_le (h₀ j)
  have c := Nat.lt_floor_add_one (g i)
  have d := Nat.lt_floor_add_one (g j)
  rw [he] at a c
  have hdist : |g i-g j| < 1 := abs_lt.mpr ⟨by linarith,by linarith⟩
  dsimp [g] at hdist
  rw [← sub_div, ← mul_sub, abs_div, abs_mul, abs_of_pos hW, abs_of_nonneg (Nat.cast_nonneg n),
    div_lt_one hW] at hdist
  exact ⟨i,j,ne,(lt_div_iff₀ (by exact_mod_cast hn : (0:ℝ) < n)).mpr (by linarith)⟩




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dirichlet_box (D H : ℕ) (hD : 0 < D) (hH : 0 < H) (x : ℝ)
    (hx : 0 ≤ x) (hx' : x ≤ 1) :
    ∃ a : Fin (D+1) → ℤ, a ≠ 0 ∧ (∀ i, |a i| ≤ (H:ℤ)) ∧
      |∑ i, (a i:ℝ)*x^i.val| < (D+1:ℝ)/(H:ℝ)^D := by
  let f (w : Fin (D+1) → Fin (H+1)) := ∑ i, (w i : ℝ)*x^i.val
  have hH' : (0:ℝ) < H := by exact_mod_cast hH
  have size : H^(D+1)+1 < (H+1)^(D+1) := by
    have hl : H^D < (H+1)^D := Nat.pow_lt_pow_left (Nat.lt_succ_self H) (Nat.ne_of_gt hD)
    have hpow : 1 ≤ H^D := Nat.one_le_pow _ _ hH
    rw [pow_succ,pow_succ]
    nlinarith [Nat.mul_le_mul_right H (Nat.succ_le_of_lt hl)]
  obtain ⟨u,v,hne,hclose⟩ := interval_pigeonhole f ((D+1:ℝ)*H) (by positivity) (H^(D+1))
    (by positivity) (by simpa using size) (by
      intro w; constructor
      · exact sum_nonneg (fun _ _ ↦ by positivity)
      · calc
          _ ≤ ∑ _i : Fin (D+1), (H:ℝ)*1 := sum_le_sum (fun i _ ↦
            mul_le_mul (by exact_mod_cast Nat.le_of_lt_succ (w i).isLt)
              (pow_le_one₀ hx hx') (pow_nonneg hx _) (Nat.cast_nonneg _))
          _ = _ := by simp)
  refine ⟨fun i ↦ ((u i).val:ℤ)-(v i).val, ?_, ?_, ?_⟩
  · intro he
    apply hne
    funext i; apply Fin.ext
    have h := congrFun he i
    change ((u i).val:ℤ)-(v i).val = 0 at h
    omega
  · intro i
    have hu := (u i).isLt
    have hv := (v i).isLt
    change |((u i).val : ℤ)-(v i).val| ≤ (H:ℤ)
    rw [abs_le]; omega
  · push_cast
    simp_rw [sub_mul,sum_sub_distrib]
    apply hclose.trans_le
    push_cast; rw [pow_succ]
    field_simp
    exact le_rfl




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem separated_factors_impossible {ι : Type*} (I : Finset ι)
    (e : ι → ℝ) (deg : ι → ℕ) (τ value dist : ι → ℝ)
    (D m K U c h β η : ℝ) (hD : 1 ≤ D) (hm : 0 < m) (hh : 0 < h)
    (hK : 0 ≤ K) (hc : 0 ≤ c)
    (he : ∀ i ∈ I, 0 ≤ e i) (hd : ∀ i ∈ I, 0 < deg i ∧ (deg i : ℝ) ≤ D)
    (hτ : ∀ i ∈ I, 0 ≤ τ i) (hv : ∀ i ∈ I, 0 ≤ value i)
    (totalDeg : ∑ i ∈ I, e i * deg i ≤ D) (totalMass : ∑ i ∈ I, e i * τ i ≤ m * h)
    (weight : β * D * (m * h) ≤ ∑ i ∈ I, e i * (-Real.log (value i)))
    (far : ∀ i ∈ I, Real.exp (-(K * deg i * (h + 10) + c * K * τ i + Real.log 100)) ≤ dist i)
    (diaz : ∀ i ∈ I, (dist i) ^ 6 ≤ (value i) ^ 3 * (2 : ℝ) ^ (3 * deg i) *
           (deg i : ℝ) ^ ((deg i : ℝ) / 2) * Real.exp (τ i * deg i))
    (heightBudget : 10 * K + Real.log 100 ≤ (U - K) * h)
    (accept : U * D + c * K * m + 1 < η * D * m)
    (margin : 2 * η < β - 1 / 3 - (Real.log 2 + Real.log D / 6) / (m * h)) : False := by
  let B (i : ι) := K*deg i*(h+10)+c*K*τ i+Real.log 100
  have hdeg (i : ι) (hi : i ∈ I) : (1:ℝ) ≤ deg i := by exact_mod_cast (hd i hi).1
  have number : ∑ i ∈ I, e i ≤ D := (sum_le_sum (fun i hi ↦
    le_mul_of_one_le_right (he i hi) (hdeg i hi))).trans totalDeg
  have cost := separation_cost I e (fun i ↦ (deg i:ℝ)) τ D m K U c h hK hc hh.le
    totalDeg totalMass number heightBudget (by linarith)
  have weighted := summed_diaz I e (fun i ↦ (deg i:ℝ)) τ (fun i ↦ -Real.log (value i))
    B D (m*h) β ((U*D+c*K*m)*h) hD he (fun i hi ↦ ⟨hdeg i hi,(hd i hi).2⟩) hτ
    totalDeg totalMass cost weight (fun i hi ↦ (diaz_log_weight (deg i) (hd i hi).1
      (value i) (dist i) (B i) (τ i) (hv i hi) (far i hi) (diaz i hi)).2)
  exact conversion_contradiction (by linarith) hm hh accept margin weighted

open Polynomial in


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem auxiliary_polynomial (D H : ℕ) (hD : 0 < D) (hH : 0 < H) (x : ℝ)
    (hx : 0 ≤ x) (hx' : x ≤ 1) :
    ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ D ∧
      (P.map (Int.castRingHom ℂ)).mahlerMeasure ≤ Real.sqrt (D+1) * H ∧
      |P.eval₂ (Int.castRingHom ℝ) x| < (D+1:ℝ)/(H:ℝ)^D := by
  obtain ⟨a, ha, hab, hsmall⟩ := dirichlet_box D H hD hH x hx hx'
  let P := ofFn (D+1) a
  have hdeg : P.natDegree ≤ D := Nat.le_of_lt_succ (ofFn_natDegree_lt (by omega) a)
  refine ⟨P, fun hp ↦ ha (injective_ofFn _ (hp.trans (ofFn_zero _).symm)), hdeg, ?_, ?_⟩
  · let Q := P.map (Int.castRingHom ℂ)
    have hqdeg : Q.natDegree ≤ D := natDegree_map_le.trans hdeg
    obtain ⟨i,hi⟩ := Q.exists_eq_supNorm
    have hn : Q.supNorm ≤ H := by
      rw [hi]
      dsimp only [Q, P]; rw [coeff_map]
      by_cases hlt : i < D+1
      · rw [ofFn_coeff_eq_val_of_lt a hlt]
        change ‖((a ⟨i,hlt⟩ : ℤ):ℂ)‖ ≤ H
        rw [Complex.norm_intCast]; exact_mod_cast hab ⟨i,hlt⟩
      · simp [ofFn_coeff_eq_zero_of_ge a (Nat.le_of_not_gt hlt)]
    apply Q.mahlerMeasure_le_sqrt_natDegree_add_one_mul_supNorm.trans
    gcongr
    exact Q.supNorm_nonneg
  · simpa [P,ofFn_eq_sum_monomial, eval₂_finsetSum,eval₂_monomial] using hsmall

open InnerProductSpace in



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem projected_determinant {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {n : ℕ} (b : OrthonormalBasis (Fin n) ℂ E)
    (f : Fin n → E) (hd : Module.finrank ℂ E = Fintype.card (Fin n))
    (budget : Fin n → ℝ)
    (proj : ∀ i, ‖inner ℂ ((gramSchmidtOrthonormalBasis hd f) i) (f i)‖ ≤ budget i) :
    ‖b.toBasis.det f‖ ≤ ∏ i, budget i := by
  let g := gramSchmidtOrthonormalBasis hd f
  have changeBasis : b.toBasis.det f = b.toBasis.det g * g.toBasis.det f := by
    conv_lhs => rw [b.toBasis.det.eq_smul_basis_det g.toBasis]
    rfl
  rw [changeBasis, norm_mul, OrthonormalBasis.det_to_matrix_orthonormalBasis,one_mul]
  change ‖(gramSchmidtOrthonormalBasis hd f).toBasis.det f‖ ≤ _
  rw [gramSchmidtOrthonormalBasis_det, norm_prod]
  exact prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ proj i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem quarter_minimum (m : ℕ) :
    Accepts 51798194527 3269750364 3269783062 4 m ↔ 40719172165 ≤ m := by
  unfold Accepts
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem third_minimum (m : ℕ) :
    Accepts 30285331547 2547390562 2547416036 3 m ↔ 31660276516 ≤ m := by
  unfold Accepts
  omega



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem eventual_exponent {x H₀ J : ℝ} (hx : |x| < 4) (hJ : 0 ≤ J)
    (estimate : ∀ (a : ℤ) (q : ℕ), a.natAbs.Coprime q → 0 < q → H₀ ≤
        Real.log (max |(a : ℝ)| (q : ℝ)) →
      Real.exp (-J * Real.log (max |(a : ℝ)| (q : ℝ))) < |x - (a : ℝ) / q|)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : ℕ, ∀ q ≥ Q, ∀ a : ℤ, a.natAbs.Coprime q → (q:ℝ)^(-(J+ε)) < |x-(a:ℝ)/q| := by
  let L := max H₀ (J*Real.log 5/ε)
  obtain ⟨N,hN⟩ := exists_nat_gt (Real.exp L)
  refine ⟨N+2,fun q hq a hred ↦ ?_⟩
  have hq' : 1 < q := by omega
  have hq₀ : (0:ℝ) < q := by exact_mod_cast Nat.zero_lt_of_lt hq'
  have hlog : L < Real.log q := by
    rw [← Real.exp_lt_exp, Real.exp_log hq₀]
    exact hN.trans_le (by exact_mod_cast (show N ≤ q by omega))
  apply height_to_denominator x hx H₀ J ε hJ hε a q hq'
    ((le_max_left _ _).trans hlog.le)
  · have h := (div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt hlog)
    linarith
  · exact estimate a q hred (by omega)



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finite_height_polynomial (D : ℕ) (hD : 0 < D) (x t β : ℝ)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hβ : 0 ≤ β) (ht : 0 ≤ t)
    (margin : Real.log (2 * Real.sqrt (D + 1)) + Real.log (D + 1) / D < (1 - β) * t) :
    ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ D ∧
      (P.map (Int.castRingHom ℂ)).mahlerMeasure ≤ Real.exp t ∧
      |P.eval₂ (Int.castRingHom ℝ) x| < Real.exp (-β*D*t) := by
  let R := Real.sqrt ((D:ℝ)+1)
  have hR : 0 < R := by dsimp [R]; positivity
  have hd : (0:ℝ) < D := by exact_mod_cast hD
  have hlog : 0 ≤ Real.log ((D:ℝ)+1) := Real.log_nonneg (by linarith)
  change Real.log (2*R) + _ < _ at margin
  have h2 : 2*R < Real.exp t := by
    rw [← Real.exp_log (show 0 < 2*R by positivity), Real.exp_lt_exp]
    nlinarith [div_nonneg hlog hd.le, mul_nonneg hβ ht]
  let H := ⌊Real.exp t/R⌋₊
  have floor_lo := Nat.lt_floor_add_one (Real.exp t/R)
  change Real.exp t/R < (H:ℝ)+1 at floor_lo
  have hratio : 2 < Real.exp t/R := (lt_div_iff₀ hR).mpr h2
  have hH : 0 < H := by
    by_contra! h
    have hz : H = 0 := by omega
    rw [hz, Nat.cast_zero, zero_add] at floor_lo
    linarith
  have hHr : (0:ℝ) < H := by exact_mod_cast hH
  have hhalf : Real.exp t/(2*R) ≤ H := by
    rw [div_mul_eq_div_div_swap]
    linarith [show (1:ℝ) ≤ H by exact_mod_cast hH]
  obtain ⟨P,hP,hdeg,hM,hval⟩ := auxiliary_polynomial D H hD hH x hx hx'
  refine ⟨P,hP,hdeg,hM.trans ?_,hval.trans_le ?_⟩
  · have hh := Nat.floor_le (show 0 ≤ Real.exp t/R by positivity)
    exact (mul_comm R (H:ℝ)) ▸ (le_div_iff₀ hR).mp hh
  · have lower := Real.log_le_log (show 0 < Real.exp t/(2*R) by positivity) hhalf
    rw [Real.log_div (Real.exp_ne_zero _) (by positivity), Real.log_exp] at lower
    rw [← Real.log_le_iff_le_exp (by positivity), Real.log_div (by positivity) (by positivity),
      Real.log_pow]
    nlinarith [(div_lt_iff₀ hd).mp (show Real.log ((D:ℝ)+1)/D < (1-β)*t-Real.log (2*R) by linarith),
      mul_le_mul_of_nonneg_left lower hd.le]



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chart_power (z x : ℂ) (hz : ‖z‖ ≤ 2) (hx : ‖x‖ ≤ 1) (n : ℕ) :
    ‖z^n-x^n‖ ≤ ((2:ℝ)^n-1)*‖z-x‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h₁ := norm_add_le (z*(z^n-x^n)) ((z-x)*x^n)
    rw [← show z*z^n+x^n*(-x) = z*(z^n-x^n)+(z-x)*x^n by ring] at h₁
    simp only [norm_mul,norm_pow] at h₁
    have h₂ := mul_le_mul hz ih (norm_nonneg _) (by norm_num)
    have h₃ := mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hx (n :=
      n)) (norm_nonneg (z-x))
    rw [show z^(n+1)-x^(n+1) = z*z^n+x^n*(-x) by ring,pow_succ (2:ℝ)]
    linarith


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conversion_charts (z x v y : ℂ) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 4)
    (near : ‖z - x‖ ≤ 1) :
    let R := 100*max ‖z-x‖ ‖v-y‖
    (‖z^3*v-x^3*y‖ ≤ R ∧ ‖2*z^4-2*x^4‖ ≤ R) ∧
    (‖2*z^2*v/3-2*x^2*y/3‖ ≤ R ∧ ‖8*z^3/9-8*x^3/9‖ ≤ R) := by
  have hz : ‖z‖ ≤ 2 := by linarith [show ‖z‖ ≤ ‖z-x‖ + ‖x‖ by simpa using norm_add_le (z-x) x]
  let R := max ‖z-x‖ ‖v-y‖
  have hr₁ : ‖z-x‖ ≤ R := le_max_left _ _
  have hr₂ : ‖v-y‖ ≤ R := le_max_right _ _
  have hr : 0 ≤ R := (norm_nonneg _).trans hr₁
  have prod (n : ℕ) : ‖z^n*v-x^n*y‖ ≤ (2:ℝ)^n*R+((2:ℝ)^n-1)*R*4 := by
    rw [show z^n*v-x^n*y = z^n*(v-y)+(z^n-x^n)*y by ring]
    apply (norm_add_le _ _).trans
    simp only [norm_mul,norm_pow]
    have hp : 0 ≤ (2:ℝ)^n-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
    exact add_le_add (mul_le_mul (pow_le_pow_left₀ (norm_nonneg z) hz n) hr₂ (norm_nonneg _) (by
        positivity))
      (mul_le_mul ((chart_power z x hz hx n).trans (mul_le_mul_of_nonneg_left hr₁ hp)) hy
          (norm_nonneg _) (mul_nonneg hp hr))
  have p₂ := prod 2; have p₃ := prod 3
  have d₃ := chart_power z x hz hx 3; have d₄ := chart_power z x hz hx 4
  change (_ ≤ 100*R ∧ _ ≤ 100*R) ∧ (_ ≤ 100*R ∧ _ ≤ 100*R)
  rw [show 2*z^4-2*x^4 = 2*(z^4-x^4) by ring,
      show 2*z^2*v/3-2*x^2*y/3 = 2*(z^2*v-x^2*y)/3 by ring,
      show 8*z^3/9-8*x^3/9 = 8*(z^3-x^3)/9 by ring]
  norm_num [norm_div,norm_mul] at *
  constructor <;> constructor <;> linarith




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem integer_factor_separation (x A B : ℝ) (hB : 0 ≤ B) (D : ℕ) (P : Polynomial ℤ)
    (factor : ∀ Q : Polynomial ℤ, Q ∣ P → Irreducible Q → 0 < Q.natDegree → Q.natDegree ≤ D →
      Real.exp (-(A*Q.natDegree+B*Real.log ((Q.map (Int.castRingHom ℂ)).mahlerMeasure))) ≤
        |Q.eval₂ (Int.castRingHom ℝ) x|) (hp : P ≠ 0) (hd : P.natDegree ≤ D) :
    Real.exp (-(A*P.natDegree+B*Real.log ((P.map (Int.castRingHom ℂ)).mahlerMeasure))) ≤
      |P.eval₂ (Int.castRingHom ℝ) x| := by
  let good (Q : Polynomial ℤ) := Real.exp (-(A*Q.natDegree+
      B*Real.log ((Q.map (Int.castRingHom ℂ)).mahlerMeasure))) ≤ |Q.eval₂ (Int.castRingHom ℝ) x|
  have const (Q : Polynomial ℤ) (nz : Q ≠ 0) (deg : Q.natDegree = 0) : good Q := by
    have h₁ := Polynomial.one_le_mahlerMeasure_of_ne_zero nz
    have hv : 1 ≤ |Q.eval₂ (Int.castRingHom ℝ) x| := by
      obtain ⟨c, hc⟩ : ∃ c : ℤ, Q = Polynomial.C c :=
        ⟨_,Polynomial.eq_C_of_natDegree_eq_zero deg⟩
      have hn : c ≠ 0 := by intro h; simp [hc,h] at nz
      rw [hc,Polynomial.eval₂_C]
      change (1:ℝ) ≤ |(c:ℝ)|
      exact_mod_cast (Int.one_le_abs hn)
    change Real.exp _ ≤ _
    apply le_trans _ hv
    rw [deg,Nat.cast_zero,mul_zero,zero_add]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hB (Real.log_nonneg h₁)))
  change good P
  induction P using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hp rfl).elim
  | h₂ Q h => exact const Q hp (Polynomial.natDegree_eq_zero_of_isUnit h)
  | h₃ Q R nz pr ih =>
    have de := Polynomial.natDegree_mul pr.ne_zero nz
    rw [de] at hd
    have hQ := ih (fun F hf ↦ factor F (dvd_mul_of_dvd_right hf R)) nz (by omega)
    have hR : good R := by
      by_cases h : R.natDegree = 0
      · exact const R pr.ne_zero h
      · exact factor R (dvd_mul_right R Q) pr.irreducible (Nat.pos_of_ne_zero h) (by omega)
    have pos (F : Polynomial ℤ) (hne : F ≠ 0) : 0 < (F.map (Int.castRingHom ℂ)).mahlerMeasure :=
      lt_of_lt_of_le zero_lt_one (Polynomial.one_le_mahlerMeasure_of_ne_zero hne)
    dsimp only [good] at *
    rw [de,Nat.cast_add,Polynomial.map_mul,Polynomial.mahlerMeasure_mul,Real.log_mul (pos R
        pr.ne_zero).ne' (pos Q nz).ne',
      Polynomial.eval₂_mul,abs_mul]
    rw [show -(A*((R.natDegree:ℝ)+Q.natDegree)+B*(Real.log ((R.map (Int.castRingHom
        ℂ)).mahlerMeasure)+
      Real.log ((Q.map (Int.castRingHom ℂ)).mahlerMeasure))) =
      -(A*R.natDegree+B*Real.log ((R.map (Int.castRingHom ℂ)).mahlerMeasure)) +
      -(A*Q.natDegree+B*Real.log ((Q.map (Int.castRingHom ℂ)).mahlerMeasure)) by ring,Real.exp_add]
    exact mul_le_mul hR hQ (Real.exp_pos _).le (abs_nonneg _)



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem small_irreducible (D : ℕ) (hD : 0 < D) (x t β A B : ℝ)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hβ : 0 ≤ β) (ht : 0 ≤ t)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (box : Real.log (2 * Real.sqrt (D + 1)) + Real.log (D + 1) / D < (1 - β) * t)
    (budget : A * D + B * t ≤ β * D * t) :
    ∃ Q : Polynomial ℤ, Irreducible Q ∧ 0 < Q.natDegree ∧ Q.natDegree ≤ D ∧
      Real.log ((Q.map (Int.castRingHom ℂ)).mahlerMeasure) ≤ t ∧
      |Q.eval₂ (Int.castRingHom ℝ) x| <
        Real.exp (-(A*Q.natDegree+B*Real.log ((Q.map (Int.castRingHom ℂ)).mahlerMeasure))) := by
  obtain ⟨P,hp,hd,hm,hv⟩ := finite_height_polynomial D hD x t β hx hx' hβ ht box
  let τ (Q : Polynomial ℤ) := Real.log ((Q.map (Int.castRingHom ℂ)).mahlerMeasure)
  have pos (Q : Polynomial ℤ) (nz : Q ≠ 0) : 0 < (Q.map (Int.castRingHom ℂ)).mahlerMeasure :=
    zero_lt_one.trans_le (Polynomial.one_le_mahlerMeasure_of_ne_zero nz)
  have mass : τ P ≤ t := (Real.log_le_iff_le_exp (pos P hp)).mpr hm
  by_contra! none
  have allFactors (Q : Polynomial ℤ) (div : Q ∣ P) (irr : Irreducible Q) (h₁ : 0 < Q.natDegree)
      (h₂ : Q.natDegree ≤ D) : Real.exp (-(A*Q.natDegree+B*τ Q)) ≤ |Q.eval₂ (Int.castRingHom ℝ)
          x| := by
    apply none Q irr h₁ h₂
    apply le_trans _ mass
    obtain ⟨R,eq⟩ := div
    have nz : R ≠ 0 := by intro hz; simp [eq,hz] at hp
    dsimp [τ]; rw [eq,Polynomial.map_mul,Polynomial.mahlerMeasure_mul,
      Real.log_mul (pos Q irr.ne_zero).ne' (pos R nz).ne']
    linarith [Real.log_nonneg (Polynomial.one_le_mahlerMeasure_of_ne_zero nz)]
  have bound := integer_factor_separation x A B hB D P allFactors hp hd
  apply (not_lt_of_ge bound) (hv.trans_le ?_)
  apply Real.exp_le_exp.mpr
  have hd' : (P.natDegree:ℝ) ≤ D := by exact_mod_cast hd
  change -β*D*t ≤ -(A*P.natDegree+B*τ P)
  linarith [mul_le_mul_of_nonneg_left hd' hA,mul_le_mul_of_nonneg_left mass hB]




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conversion_root (D : ℕ) (x m h β η U K c : ℝ)
    (hD : 0 < D) (hx : 0 ≤ x) (hx' : x ≤ 1) (hm : 0 < m) (hh : 0 < h)
    (hβ : 0 ≤ β) (hK : 0 ≤ K) (hc : 0 ≤ c) (hU : 0 ≤ U)
    (box : Real.log (2 * Real.sqrt (D + 1)) + Real.log (D + 1) / D < (1 - β) * (m * h))
    (heightBudget : 10 * K + Real.log 100 ≤ (U - K) * h)
    (accept : U * D + c * K * m + 1 < η * D * m)
    (margin : 2 * η < β - 1 / 3 - (Real.log 2 + Real.log D / 6) / (m * h))
    (diaz : ∀ Q : Polynomial ℤ, Irreducible Q → 0 < Q.natDegree →
      |Q.eval₂ (Int.castRingHom ℝ) x| ≤ 1 → ∃ z : ℂ, Q.eval₂ (Int.castRingHom ℂ) z = 0 ∧
      ‖(x:ℂ)-z‖^6 ≤ |Q.eval₂ (Int.castRingHom ℝ) x|^3*(2:ℝ)^(3*Q.natDegree)*
        (Q.natDegree:ℝ)^((Q.natDegree:ℝ)/2)*
        Real.exp (Real.log ((Q.map (Int.castRingHom ℂ)).mahlerMeasure)*Q.natDegree)) :
    ∃ (Q : Polynomial ℤ) (z : ℂ), Irreducible Q ∧ 0 < Q.natDegree ∧ Q.natDegree ≤ D ∧
      Real.log ((Q.map (Int.castRingHom ℂ)).mahlerMeasure) ≤ m*h ∧ Q.eval₂ (Int.castRingHom ℂ) z
          = 0 ∧
      ‖(x:ℂ)-z‖ < Real.exp (-(K*Q.natDegree*(h+10)+c*K*
        Real.log ((Q.map (Int.castRingHom ℂ)).mahlerMeasure)+Real.log 100)) := by
  let ℓ := Real.log 2+Real.log D/6
  let A := 2*U*h+ℓ
  let B := (D:ℝ)/3+2*c*K
  have hd : (1:ℝ) ≤ D := by exact_mod_cast hD
  have hl : 0 ≤ ℓ := by dsimp [ℓ]; positivity [Real.log_nonneg hd]
  have ha : 0 ≤ A := by dsimp [A]; positivity
  have hb : 0 ≤ B := by dsimp [B]; positivity
  have cost := lt_of_not_ge (conversion_contradiction (by linarith : 0 < (D:ℝ)) hm hh accept margin)
  have bud : A*D+B*(m*h) ≤ β*D*(m*h) := by dsimp [A,B,ℓ]; nlinarith [cost]
  obtain ⟨Q,irr,hq,hqd,mass,small⟩ := small_irreducible D hD x (m*h) β A B hx hx' hβ
    (mul_pos hm hh).le ha hb box bud
  let d : ℝ := Q.natDegree
  let τ := Real.log ((Q.map (Int.castRingHom ℂ)).mahlerMeasure)
  let v := |Q.eval₂ (Int.castRingHom ℝ) x|
  let C := K*d*(h+10)+c*K*τ+Real.log 100
  have hτ : 0 ≤ τ := Real.log_nonneg (Polynomial.one_le_mahlerMeasure_of_ne_zero irr.ne_zero)
  have hq' : 1 ≤ d := by dsimp [d]; exact_mod_cast hq
  have hqd' : d ≤ D := by dsimp [d]; exact_mod_cast hqd
  change v < Real.exp (-(A*d+B*τ)) at small
  obtain ⟨z,hz,dz⟩ := diaz Q irr hq (small.le.trans (Real.exp_le_one_iff.mpr (by
    exact neg_nonpos.mpr (add_nonneg (mul_nonneg ha (by linarith)) (mul_nonneg hb hτ)))))
  refine ⟨Q,z,irr,hq,hqd,mass,hz,?_⟩
  by_contra! far
  obtain ⟨vp,w⟩ := diaz_log_weight Q.natDegree hq v _ C τ (abs_nonneg _) far dz
  have hs := (Real.log_lt_iff_lt_exp vp).mpr small
  change -Real.log v ≤ d*τ/3+2*C+d*Real.log 2+d*Real.log d/6 at w
  have boundC : C ≤ U*d*h+c*K*τ := by
    dsimp [C]
    nlinarith [mul_le_mul_of_nonneg_left heightBudget (show 0 ≤ d by linarith),
      mul_nonneg (sub_nonneg.mpr hq') (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 100))]
  have logBound := Real.log_le_log (by linarith : 0 < d) hqd'
  dsimp [A,B,ℓ] at hs
  nlinarith [mul_le_mul_of_nonneg_right hqd' hτ,
    mul_le_mul_of_nonneg_left logBound (show 0 ≤ d by linarith)]


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def chartDistance (square : Bool) (z x v y : ℂ) : ℝ :=
  if square then max ‖z^3*v-x^3*y‖ ‖2*z^4-2*x^4‖
  else max ‖2*z^2*v/3-2*x^2*y/3‖ ‖8*z^3/9-8*x^3/9‖



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chart_separation (square : Bool) (z x v y : ℂ) (d τ K c U D m h : ℝ)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 4) (hh : 0 < h) (hK : 0 ≤ K)
    (hc : 0 ≤ c) (hU : 0 ≤ U) (hd : 1 ≤ d) (hD : d ≤ D) (hτ : 0 ≤ τ) (mass : τ ≤ m * h)
    (height : 10 * K + Real.log 100 ≤ (U - K) * h)
    (close : ‖x - z‖ < Real.exp (-(K * d * (h + 10) + c * K * τ + Real.log 100)))
    (sep : Real.exp (-(K * d * (h + 10) + c * K * τ)) ≤ chartDistance square z x v y) :
    Real.exp (-((U*D+c*K*m+1)*h)) < ‖v-y‖ := by
  let C := K*d*(h+10)+c*K*τ+Real.log 100
  have hlg : 0 ≤ Real.log 100 := Real.log_nonneg (by norm_num)
  have hd₀ : 0 ≤ d := by linarith
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hbudget : C < (U*D+c*K*m+1)*h := by
    dsimp [C]
    nlinarith [mul_le_mul_of_nonneg_left height hd₀, mul_nonneg (sub_nonneg.mpr hd) hlg,
      mul_nonneg (mul_nonneg hU hh.le) (sub_nonneg.mpr hD),
      mul_le_mul_of_nonneg_left mass (mul_nonneg hc hK)]
  by_contra! hv
  have nearv : ‖v-y‖ < Real.exp (-C) := hv.trans_lt (Real.exp_lt_exp.mpr (by linarith))
  rw [norm_sub_rev] at close
  change ‖z-x‖ < Real.exp (-C) at close
  have ch := conversion_charts z x v y hx hy (close.le.trans (Real.exp_le_one_iff.mpr (by
      linarith)))
  have upper : chartDistance square z x v y ≤ 100*max ‖z-x‖ ‖v-y‖ := by
    cases square <;> simp only [chartDistance, Bool.false_eq_true, ite_false, ite_true,
        max_le_iff] <;> tauto
  have strict := (sep.trans upper).trans_lt (mul_lt_mul_of_pos_left (max_lt close nearv) (by
      norm_num : (0:ℝ) < 100))
  have eqn : 100*Real.exp (-C) = Real.exp (-(K*d*(h+10)+c*K*τ)) := by
    calc
      _ = Real.exp (Real.log 100+(-C)) := by rw [Real.exp_add,Real.exp_log (by norm_num :
          (0:ℝ)<100)]
      _ = _ := by congr 1; dsimp [C]; ring
  exact (lt_irrefl _) (strict.trans_eq eqn)



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem separation_to_approximation (D : ℕ) (square : Bool) (x y v m h β η U K c : ℝ) (hy : |y| ≤ 4)
    (hD : 0 < D) (hx : 0 ≤ x) (hx' : x ≤ 1) (hm : 0 < m) (hh : 0 < h)
    (hβ : 0 ≤ β) (hK : 0 ≤ K) (hc : 0 ≤ c) (hU : 0 ≤ U)
    (box : Real.log (2 * Real.sqrt (D + 1)) + Real.log (D + 1) / D < (1 - β) * (m * h))
    (heightBudget : 10 * K + Real.log 100 ≤ (U - K) * h)
    (accept : U * D + c * K * m + 1 < η * D * m)
    (margin : 2 * η < β - 1 / 3 - (Real.log 2 + Real.log D / 6) / (m * h))
    (diaz : ∀ Q : Polynomial ℤ, Irreducible Q → 0 < Q.natDegree →
      |Q.eval₂ (Int.castRingHom ℝ) x| ≤ 1 → ∃ z : ℂ, Q.eval₂ (Int.castRingHom ℂ) z = 0 ∧
      ‖(x:ℂ)-z‖^6 ≤ |Q.eval₂ (Int.castRingHom ℝ) x|^3*(2:ℝ)^(3*Q.natDegree)*
        (Q.natDegree:ℝ)^((Q.natDegree:ℝ)/2)*
        Real.exp (Real.log ((Q.map (Int.castRingHom ℂ)).mahlerMeasure)*Q.natDegree))
    (separation : ∀ (Q : Polynomial ℤ) (z : ℂ), Irreducible Q → 0 < Q.natDegree → Q.natDegree ≤ D →
      Real.log ((Q.map (Int.castRingHom ℂ)).mahlerMeasure) ≤ m*h → Q.eval₂ (Int.castRingHom ℂ) z
          = 0 →
      Real.exp (-(K*Q.natDegree*(h+10)+c*K*Real.log ((Q.map (Int.castRingHom ℂ)).mahlerMeasure))) ≤
        chartDistance square z x v y) :
    Real.exp (-((U*D+c*K*m+1)*h)) < |v-y| := by
  obtain ⟨Q,z,irr,dpos,dbound,mass,hroot,close⟩ :=
    conversion_root D x m h β η U K c hD hx hx' hm hh hβ hK hc hU box heightBudget accept margin
        diaz
  have h := chart_separation square z (x:ℂ) (v:ℂ) (y:ℂ) _ _ K c U D m h
    (by simpa [abs_of_nonneg hx]) (by simpa using hy) hh hK hc hU (by exact_mod_cast dpos)
    (by exact_mod_cast dbound) (Real.log_nonneg (Polynomial.one_le_mahlerMeasure_of_ne_zero
        irr.ne_zero)) mass
    heightBudget close (separation Q z irr dpos dbound mass hroot)
  simpa only [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using h




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_exclusion {t tmin H b S P Pbar g O G V₀ V₁ δ M₁ G₀ E₀ E₁ : ℝ}
    (tm : 0 < tmin) (ht : tmin ≤ t) (hb : 0 < b) (scale : t ≤ b * H) (slope : 0 ≤ S)
    (pcost : P ≤ Pbar * t) (outer : M₁ ≤ Real.exp (O * t))
    (hg : G₀ ≤ Real.exp (G * t)) (he₀ : E₀ ≤ Real.exp (V₀ * t)) (he₁ : E₁ ≤ Real.exp (V₁ * t))
    (e₀pos : 0 ≤ E₀) (δpos : 0 ≤ δ)
    (det : Real.exp (-P) ≤ Real.exp (-g * t) * M₁ + δ * (G₀ * E₀ + E₁))
    (cell₁ : Pbar + O + Real.log 3 / tmin < g)
    (cell₂ : Pbar + max (G + V₀) V₁ + Real.log 3 / tmin < S / b) :
    Real.exp (-S*H) < δ := by
  by_contra! close
  have tp := tm.trans_le ht
  have lpos := Real.log_pos (by norm_num : (1:ℝ)<3)
  have lg : Real.log 3 ≤ Real.log 3/tmin*t := by
    rw [div_mul_eq_mul_div]; apply (le_div_iff₀ tm).mpr
    exact mul_le_mul_of_nonneg_left ht lpos.le
  have sh : S/b*t ≤ S*H := by
    rw [div_mul_eq_mul_div]; apply (div_le_iff₀ hb).mpr
    nlinarith [mul_le_mul_of_nonneg_left scale slope]
  have e₁ : -g*t+O*t < -P-Real.log 3 := by
    nlinarith [mul_lt_mul_of_pos_right cell₁ tp]
  have e₂ : -S*H+G*t+V₀*t < -P-Real.log 3 := by
    nlinarith [mul_lt_mul_of_pos_right cell₂ tp, mul_le_mul_of_nonneg_right (le_max_left (G+V₀)
        V₁) tp.le]
  have e₃ : -S*H+V₁*t < -P-Real.log 3 := by
    nlinarith [mul_lt_mul_of_pos_right cell₂ tp, mul_le_mul_of_nonneg_right (le_max_right (G+V₀)
        V₁) tp.le]
  have split : Real.exp (-P-Real.log 3) = Real.exp (-P)/3 := by
    rw [Real.exp_sub,Real.exp_log (by norm_num : (0:ℝ)<3)]
  have a : Real.exp (-g*t)*M₁ < Real.exp (-P)/3 := by
    apply (mul_le_mul_of_nonneg_left outer (Real.exp_pos _).le).trans_lt
    rw [← Real.exp_add,← split]; exact Real.exp_lt_exp.mpr e₁
  have bterm : δ*(G₀*E₀) < Real.exp (-P)/3 := by
    apply ((mul_le_mul_of_nonneg_left (mul_le_mul hg he₀ e₀pos (Real.exp_pos _).le) δpos).trans
        (mul_le_mul_of_nonneg_right close (by positivity))).trans_lt
    rw [← Real.exp_add,← Real.exp_add,← split]; apply Real.exp_lt_exp.mpr; linarith
  have cterm : δ*E₁ < Real.exp (-P)/3 := by
    apply ((mul_le_mul_of_nonneg_left he₁ δpos).trans (mul_le_mul_of_nonneg_right close
        (Real.exp_pos _).le)).trans_lt
    rw [← Real.exp_add,← split]; exact Real.exp_lt_exp.mpr e₃
  nlinarith
open scoped Classical in
open NumberField in



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem distinguished_place_lower {K : Type*} [Field K] [NumberField K]
    (w : InfinitePlace K) (x : K) (hx : x ≠ 0) (H : ℝ) (hH : 0 ≤ H)
    (other : (∏ v ∈ (univ.erase w), v x ^ InfinitePlace.mult v) *
      (∏ᶠ v : FinitePlace K, v x) ≤ Real.exp H) : -H ≤ Real.log (w x) := by
  classical
  have prod := NumberField.prod_abs_eq_one hx
  have hsplit := prod_erase_mul (univ : Finset (InfinitePlace K))
    (fun v ↦ v x ^ InfinitePlace.mult v) (mem_univ w)
  rw [← hsplit] at prod
  have combined : (w x ^ InfinitePlace.mult w)*((∏ v ∈ univ.erase w, v x ^ InfinitePlace.mult v)*
      (∏ᶠ v : FinitePlace K, v x)) = 1 := by convert prod using 1; ring
  have wp : 0 < w x := by
    rw [← InfinitePlace.norm_embedding_eq]; exact norm_pos_iff.mpr ((map_ne_zero _).mpr hx)
  have hle := mul_le_mul_of_nonneg_left other (pow_nonneg wp.le (InfinitePlace.mult w))
  rw [combined] at hle
  have hlog := Real.log_le_log zero_lt_one hle
  rw [Real.log_one,Real.log_mul (pow_ne_zero _ wp.ne') (Real.exp_ne_zero _),
    Real.log_pow,Real.log_exp] at hlog
  by_cases pos : 0 ≤ Real.log (w x)
  · linarith
  · have mult : (1:ℝ) ≤ InfinitePlace.mult w := InfinitePlace.one_le_mult
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr mult) (le_of_not_ge pos)]

end GammaMeasure

end
end

-- 来源单元：LSG.LemniscateIndep.Integral
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
section
noncomputable section

open MeasureTheory Set Real

namespace LSG.LemniscateIndep


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def varpi : ℝ := Real.Gamma (1 / 4) ^ 2 / (2 * Real.sqrt (2 * π))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def lemInt (t : ℝ) : ℝ := 1 / Real.sqrt (1 - t ^ 4)


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def betaInt (u : ℝ) : ℝ := u ^ (-(3 / 4 : ℝ)) * (1 - u) ^ (-(1 / 2 : ℝ))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma image_pow_four_Ioo : (fun t : ℝ => t ^ 4) '' Ioo 0 1 = Ioo 0 1 := by
  ext u
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨pow_pos ht.1 4, pow_lt_one₀ ht.1.le ht.2 (by norm_num)⟩
  · intro hu
    refine ⟨u ^ (1 / 4 : ℝ), ⟨Real.rpow_pos_of_pos hu.1 _,
      Real.rpow_lt_one hu.1.le hu.2 (by norm_num)⟩, ?_⟩
    dsimp only
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu.1.le]
    norm_num


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma setIntegral_betaInt :
    ∫ u in Ioo (0 : ℝ) 1, betaInt u = 4 * ∫ t in Ioo (0 : ℝ) 1, lemInt t := by
  have hinj : InjOn (fun t : ℝ => t ^ 4) (Ioo 0 1) := fun a ha b hb h =>
    (pow_left_inj₀ ha.1.le hb.1.le (by norm_num)).mp h
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun t _ => (hasDerivAt_pow 4 t).hasDerivWithinAt) hinj betaInt
  rw [image_pow_four_Ioo] at h
  rw [h, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo (fun t ht => ?_)
  have ht0 : 0 < t := ht.1
  have h1 : 0 < 1 - t ^ 4 := sub_pos.2 (pow_lt_one₀ ht.1.le ht.2 (by norm_num))
  have hpow : (t ^ 4) ^ (-(3 / 4 : ℝ)) = (t ^ 3)⁻¹ := by
    rw [← Real.rpow_natCast t 4, ← Real.rpow_mul ht0.le,
      show ((4 : ℕ) : ℝ) * (-(3 / 4 : ℝ)) = -((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg ht0.le, Real.rpow_natCast]
  have hsq : (1 - t ^ 4) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (1 - t ^ 4))⁻¹ := by
    rw [Real.rpow_neg h1.le, Real.sqrt_eq_rpow]
  simp only [betaInt, smul_eq_mul, hpow, hsq, lemInt]
  rw [abs_of_pos (by positivity)]
  have : (t ^ 3) ≠ 0 := by positivity
  field_simp
  ring


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma betaIntegral_quarter_half' :
    Complex.betaIntegral (1 / 4) (1 / 2) = ((∫ u in Ioo (0 : ℝ) 1, betaInt u : ℝ) : ℂ) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_ofReal, Complex.betaIntegral]
  refine intervalIntegral.integral_congr (fun x hx => ?_)
  rw [uIcc_of_le zero_le_one] at hx
  simp only [betaInt, Complex.ofReal_mul]
  rw [Complex.ofReal_cpow hx.1, Complex.ofReal_cpow (sub_nonneg.2 hx.2)]
  push_cast
  norm_num


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem varpi_eq_integral : varpi = 2 * ∫ t in (0 : ℝ)..1, lemInt t := by
  
  have hBG := Complex.Gamma_mul_Gamma_eq_betaIntegral
    (s := 1 / 4) (t := 1 / 2) (by norm_num) (by norm_num)
  rw [betaIntegral_quarter_half', setIntegral_betaInt] at hBG
  have hc : ∀ x : ℝ, Complex.Gamma (x : ℂ) = (Real.Gamma x : ℂ) := Complex.Gamma_ofReal
  have hBG' : Real.Gamma (1 / 4) * Real.Gamma (1 / 2) =
      Real.Gamma (3 / 4) * (4 * ∫ t in Ioo (0 : ℝ) 1, lemInt t) := by
    have e1 : (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) := by push_cast; ring
    have e2 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
    have e3 : (1 / 4 + 1 / 2 : ℂ) = ((3 / 4 : ℝ) : ℂ) := by push_cast; ring
    rw [e3, e1, e2, hc, hc, hc] at hBG
    exact_mod_cast hBG
  
  have hrefl := Real.Gamma_mul_Gamma_one_sub (1 / 4)
  rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num, show π * (1 / 4) = π / 4 by ring,
    Real.sin_pi_div_four] at hrefl
  rw [Real.Gamma_one_half_eq] at hBG'
  have hI : ∫ t in (0 : ℝ)..1, lemInt t = ∫ t in Ioo (0 : ℝ) 1, lemInt t := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  set J := ∫ t in Ioo (0 : ℝ) 1, lemInt t
  set g1 := Real.Gamma (1 / 4)
  set g3 := Real.Gamma (3 / 4)
  have hs : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  have hq : 0 < √2 := by positivity
  have hq2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2 : √π ^ 2 = π := Real.sq_sqrt Real.pi_pos.le
  have h2π : √(2 * π) = √2 * √π := Real.sqrt_mul (by norm_num) π
  have hg3 : 0 < g3 := Real.Gamma_pos_of_pos (by norm_num)
  unfold varpi
  rw [hI, h2π]
  have hrefl' : g1 * g3 * √2 = 2 * π := by
    rw [hrefl]; field_simp
  rw [← hs2] at hrefl'
  have key : 2 * J * (2 * √2 * √π) * g3 = g1 ^ 2 * g3 := by
    have h4 : 4 * g3 * J = g1 * √π := by linarith [hBG']
    have hL : 2 * J * (2 * √2 * √π) * g3 * √2 = 2 * g1 * √π ^ 2 := by
      calc _ = (4 * g3 * J) * √π * √2 ^ 2 := by ring
        _ = _ := by rw [h4, hq2]; ring
    have hR : g1 ^ 2 * g3 * √2 = 2 * g1 * √π ^ 2 := by
      calc _ = g1 * (g1 * g3 * √2) := by ring
        _ = _ := by rw [hrefl']; ring
    exact mul_right_cancel₀ hq.ne' (hL.trans hR.symm)
  have hJ : 2 * J * (2 * √2 * √π) = g1 ^ 2 := mul_right_cancel₀ hg3.ne' key
  field_simp
  linarith [hJ]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma varpi_pos : 0 < varpi := by
  unfold varpi
  have := Real.Gamma_pos_of_pos (show (0 : ℝ) < 1 / 4 by norm_num)
  positivity


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma intervalIntegrable_lemInt : IntervalIntegrable lemInt volume 0 1 := by
  by_contra h
  have h0 := intervalIntegral.integral_undef h
  have := varpi_eq_integral
  rw [h0] at this
  linarith [varpi_pos]


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def lemF (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, lemInt t

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lemF_zero : lemF 0 = 0 := by simp [lemF]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lemF_one : lemF 1 = varpi / 2 := by
  rw [lemF, varpi_eq_integral]; ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma continuousOn_lemF : ContinuousOn lemF (Icc 0 1) := by
  have := intervalIntegral.continuousOn_primitive_interval' intervalIntegrable_lemInt
    (left_mem_uIcc (a := (0 : ℝ)) (b := 1))
  rwa [uIcc_of_le zero_le_one] at this

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma continuousOn_lemInt : ContinuousOn lemInt (Ioo 0 1) := by
  refine continuousOn_const.div (by fun_prop) (fun t ht => ?_)
  have : t ^ 4 < 1 := pow_lt_one₀ ht.1.le ht.2 (by norm_num)
  exact (Real.sqrt_pos.2 (by linarith)).ne'

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hasDerivAt_lemF {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : HasDerivAt lemF (lemInt x) x := by
  have hint : IntervalIntegrable lemInt volume 0 x :=
    intervalIntegrable_lemInt.mono_set (by
      rw [uIcc_of_le hx.1.le, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc le_rfl hx.2.le)
  exact intervalIntegral.integral_hasDerivAt_right hint
    (continuousOn_lemInt.stronglyMeasurableAtFilter isOpen_Ioo x hx)
    (continuousOn_lemInt.continuousAt (isOpen_Ioo.mem_nhds hx))

end LSG.LemniscateIndep

end
end
end

-- 来源单元：LSG.Weierstrass.ZetaDef
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
section

open Module Filter
open scoped Topology

noncomputable section

namespace LSG.Weierstrass

open PeriodPair

variable (L : PeriodPair)



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def zetaSummand (l z : ℂ) : ℂ := 1 / (z - l) + 1 / l + z / l ^ 2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zetaSummand_eq (l z : ℂ) (hl : l ≠ 0) (hz : z ≠ l) :
    zetaSummand l z = z ^ 2 / (l ^ 2 * (z - l)) := by
  have : z - l ≠ 0 := sub_ne_zero.mpr hz
  unfold zetaSummand
  field_simp
  ring


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zetaSummand_bound (r : ℝ) (hr : 0 < r) (z : ℂ) (hz : ‖z‖ < r) (l : ℂ)
    (h : 2 * r ≤ ‖l‖) : ‖zetaSummand l z‖ ≤ 2 * r ^ 2 * ‖l‖ ^ (-3 : ℝ) := by
  have hl0 : 0 < ‖l‖ := by linarith
  have hl : l ≠ 0 := norm_pos_iff.mp hl0
  have hzl : z ≠ l := by rintro rfl; linarith
  have hzl' : ‖l‖ / 2 ≤ ‖z - l‖ := by
    rw [norm_sub_rev]
    have := norm_sub_norm_le l z
    linarith
  rw [zetaSummand_eq l z hl hzl, Real.rpow_neg hl0.le, norm_div, norm_mul, norm_pow, norm_pow]
  have h3 : ‖l‖ ^ (3 : ℝ) = ‖l‖ ^ 3 := by norm_cast
  rw [h3, div_le_iff₀ (mul_pos (by positivity) (by linarith))]
  have hz2 : ‖z‖ ^ 2 ≤ r ^ 2 := by gcongr
  calc ‖z‖ ^ 2 ≤ r ^ 2 := hz2
    _ = 2 * r ^ 2 * (‖l‖ ^ 3)⁻¹ * (‖l‖ ^ 2 * (‖l‖ / 2)) := by field_simp
    _ ≤ 2 * r ^ 2 * (‖l‖ ^ 3)⁻¹ * (‖l‖ ^ 2 * ‖z - l‖) := by gcongr


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def zeta (z : ℂ) : ℂ := ∑' l : L.lattice, zetaSummand l z

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hasSumLocallyUniformly_zeta :
    HasSumLocallyUniformly (fun (l : L.lattice) (z : ℂ) ↦ zetaSummand l z) (zeta L) := by
  refine PeriodPair.hasSumLocallyUniformly_aux L (u := fun r l ↦ 2 * r ^ 2 * ‖(l : ℂ)‖ ^ (-3 : ℝ)) _
    (fun _ _ ↦ (ZLattice.summable_norm_rpow _ _ (by simp; norm_num)).mul_left _) fun r hr ↦
    Filter.eventually_atTop.mpr ⟨2 * r, ?_⟩
  rintro _ h s hs l rfl
  exact zetaSummand_bound r hr s hs l h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hasSum_zeta (z : ℂ) : HasSum (fun l : L.lattice ↦ zetaSummand l z) (zeta L z) :=
  (hasSumLocallyUniformly_zeta L).hasSum

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma summable_zetaSummand (z : ℂ) : Summable (fun l : L.lattice ↦ zetaSummand l z) :=
  (hasSum_zeta L z).summable

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma isOpen_compl_coe_lattice : IsOpen (L.latticeᶜ : Set ℂ) :=
  L.isClosed_lattice.isOpen_compl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hasDerivAt_zetaSummand (l x : ℂ) (hxl : x - l ≠ 0) :
    HasDerivAt (zetaSummand l) (-(1 / (x - l) ^ 2 - 1 / l ^ 2)) x := by
  have h1 : HasDerivAt (fun y : ℂ ↦ y - l) 1 x := (hasDerivAt_id x).sub_const _
  have h2 : HasDerivAt (fun y : ℂ ↦ 1 / (y - l)) (-(1 : ℂ) / (x - l) ^ 2) x := by
    have := h1.inv hxl
    simp only [one_div]
    convert this using 1
  have h3 : HasDerivAt (fun y : ℂ ↦ y / l ^ 2) (1 / l ^ 2) x :=
    (hasDerivAt_id x).div_const _
  have h4 : HasDerivAt (fun y ↦ 1 / (y - l) + 1 / l + y / l ^ 2)
      (-(1 : ℂ) / (x - l) ^ 2 + 0 + 1 / l ^ 2) x :=
    (h2.add (hasDerivAt_const x (1 / l))).add h3
  have : zetaSummand l = fun y ↦ 1 / (y - l) + 1 / l + y / l ^ 2 := rfl
  rw [this]
  convert h4 using 1
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_coe_ne_zero {x : ℂ} (hx : x ∉ L.lattice) (l : L.lattice) : x - l ≠ 0 :=
  fun e ↦ hx (by rw [sub_eq_zero.mp e]; exact l.property)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma differentiableOn_zetaSummand (l : L.lattice) :
    DifferentiableOn ℂ (zetaSummand l) L.latticeᶜ := fun x hx ↦
  (hasDerivAt_zetaSummand l x (sub_coe_ne_zero L hx l)).differentiableAt.differentiableWithinAt

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma deriv_zetaSummand (l : L.lattice) (x : ℂ) (hx : x ∉ L.lattice) :
    deriv (zetaSummand l) x = -(1 / (x - l) ^ 2 - 1 / (l : ℂ) ^ 2) :=
  (hasDerivAt_zetaSummand l x (sub_coe_ne_zero L hx l)).deriv


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma differentiableOn_zeta : DifferentiableOn ℂ (zeta L) L.latticeᶜ := by
  refine (hasSumLocallyUniformly_zeta L).hasSumLocallyUniformlyOn.differentiableOn
    (.of_forall fun s ↦ .fun_sum fun i _ ↦ differentiableOn_zetaSummand L i)
    (isOpen_compl_coe_lattice L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hasSumLocallyUniformly_neg_weierstrassP :
    HasSumLocallyUniformly (fun (l : L.lattice) (z : ℂ) ↦ -(1 / (z - l) ^ 2 - 1 / (l : ℂ) ^ 2))
      (fun z ↦ -℘[L] z) := by
  have := PeriodPair.hasSumLocallyUniformly_aux L
    (fun (l : L.lattice) (z : ℂ) ↦ -(1 / (z - l) ^ 2 - 1 / (l : ℂ) ^ 2))
    (u := fun r l ↦ 10 * r * ‖(l : ℂ)‖ ^ (-3 : ℝ))
    (fun _ _ ↦ (ZLattice.summable_norm_rpow _ _ (by simp; norm_num)).mul_left _) fun r hr ↦
    Filter.eventually_atTop.mpr ⟨2 * r, by
      rintro _ h s hs l rfl
      rw [norm_neg]
      exact PeriodPair.weierstrassP_bound r hr s hs l h⟩
  convert this using 2 with z
  rw [tsum_neg, PeriodPair.weierstrassP]


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eqOn_deriv_zeta : Set.EqOn (deriv (zeta L)) (fun z ↦ -℘[L] z) L.latticeᶜ := by
  refine ((hasSumLocallyUniformly_zeta L).tendstoLocallyUniformlyOn.deriv
    (.of_forall fun s ↦ ?_) (isOpen_compl_coe_lattice L)).unique ?_
  · exact .fun_sum fun i _ ↦ differentiableOn_zetaSummand L i
  · have := (hasSumLocallyUniformly_neg_weierstrassP L).tendstoLocallyUniformlyOn
      (s := L.latticeᶜ)
    refine this.congr ?_
    intro s x hx
    simp only [Function.comp_apply]
    rw [deriv_fun_sum (fun i _ ↦ (differentiableOn_zetaSummand L i x hx).differentiableAt
      ((isOpen_compl_coe_lattice L).mem_nhds hx))]
    exact Finset.sum_congr rfl fun i _ ↦ (deriv_zetaSummand L i x hx).symm


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hasDerivAt_zeta {z : ℂ} (hz : z ∉ L.lattice) : HasDerivAt (zeta L) (-℘[L] z) z := by
  have hd : DifferentiableAt ℂ (zeta L) z :=
    (differentiableOn_zeta L z hz).differentiableAt ((isOpen_compl_coe_lattice L).mem_nhds hz)
  have := hd.hasDerivAt
  rwa [eqOn_deriv_zeta L hz] at this

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zetaSummand_neg (l z : ℂ) : zetaSummand (-l) (-z) = -zetaSummand l z := by
  unfold zetaSummand
  have h1 : -z - -l = -(z - l) := by ring
  rw [h1]
  simp only [one_div, inv_neg, neg_sq, neg_div]
  ring


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zeta_neg (z : ℂ) : zeta L (-z) = -zeta L z := by
  calc zeta L (-z) = ∑' l : L.lattice, zetaSummand ((Equiv.neg L.lattice l : L.lattice) : ℂ) (-z) :=
        ((Equiv.neg L.lattice).tsum_eq (fun l : L.lattice ↦ zetaSummand (l : ℂ) (-z))).symm
    _ = ∑' l : L.lattice, -zetaSummand (l : ℂ) z := by
        congr 1 with l
        simp only [Equiv.neg_apply, NegMemClass.coe_neg, zetaSummand_neg]
    _ = -zeta L z := tsum_neg

end LSG.Weierstrass

end
end
end

-- 来源单元：LSG.Weierstrass.SigmaDef
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
section

open Module Filter Complex
open scoped Topology

noncomputable section

namespace LSG.Weierstrass

open PeriodPair




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def weierstrassFactor (u : ℂ) : ℂ := (1 - u) * exp (u + u ^ 2 / 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
@[simp] lemma weierstrassFactor_zero : weierstrassFactor 0 = 1 := by
  simp [weierstrassFactor]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
@[simp] lemma weierstrassFactor_one : weierstrassFactor 1 = 0 := by
  simp [weierstrassFactor]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma weierstrassFactor_eq_zero_iff {u : ℂ} : weierstrassFactor u = 0 ↔ u = 1 := by
  rw [weierstrassFactor, mul_eq_zero, sub_eq_zero, or_iff_left (exp_ne_zero _), eq_comm]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma differentiable_weierstrassFactor : Differentiable ℂ weierstrassFactor := by
  unfold weierstrassFactor; fun_prop


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hasDerivAt_weierstrassFactor (u : ℂ) :
    HasDerivAt weierstrassFactor (-u ^ 2 * exp (u + u ^ 2 / 2)) u := by
  have h1 : HasDerivAt (fun v : ℂ ↦ v + v ^ 2 / 2) (1 + u) u :=
    ((hasDerivAt_id' u).add ((hasDerivAt_pow 2 u).div_const 2)).congr_deriv (by norm_num)
  have h2 : HasDerivAt (fun v : ℂ ↦ (1 - v) * exp (v + v ^ 2 / 2))
      ((0 - 1) * exp (u + u ^ 2 / 2) + (1 - u) * (exp (u + u ^ 2 / 2) * (1 + u))) u :=
    ((hasDerivAt_const u (1 : ℂ)).sub (hasDerivAt_id' u)).mul h1.cexp
  exact h2.congr_deriv (by ring)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma logTaylor_three (z : ℂ) : logTaylor 3 z = z - z ^ 2 / 2 := by
  simp [logTaylor, Finset.sum_range_succ]
  ring


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma norm_weierstrassFactor_sub_one_le {u : ℂ} (hu : ‖u‖ ≤ 1 / 2) :
    ‖weierstrassFactor u - 1‖ ≤ 2 * ‖u‖ ^ 3 := by
  have hu1 : ‖-u‖ < 1 := by rw [norm_neg]; linarith
  have hne : (1 : ℂ) - u ≠ 0 := by
    intro h
    have : u = 1 := by linear_combination -h
    rw [this] at hu; norm_num at hu
  set w := log (1 + -u) - logTaylor (2 + 1) (-u) with hw
  have hwb := norm_log_sub_logTaylor_le 2 hu1
  rw [← hw, norm_neg] at hwb
  have hw' : w = log (1 - u) + (u + u ^ 2 / 2) := by
    rw [hw, show (2 + 1 : ℕ) = 3 from rfl, logTaylor_three, ← sub_eq_add_neg]; ring
  have hinv : (1 - ‖u‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hwle : ‖w‖ ≤ ‖u‖ ^ 3 := by
    calc ‖w‖ ≤ ‖u‖ ^ (2 + 1) * (1 - ‖u‖)⁻¹ / (2 + 1) := by exact_mod_cast hwb
      _ ≤ ‖u‖ ^ 3 * 2 / 3 := by
          norm_num
          gcongr
      _ ≤ ‖u‖ ^ 3 := by nlinarith [pow_nonneg (norm_nonneg u) 3]
  have hu3 : ‖u‖ ^ 3 ≤ 1 := by
    calc ‖u‖ ^ 3 ≤ (1 / 2) ^ 3 := by gcongr
      _ ≤ 1 := by norm_num
  have hexp : weierstrassFactor u = exp w := by
    rw [hw', exp_add, exp_log hne, weierstrassFactor]
  rw [hexp]
  calc ‖exp w - 1‖ ≤ 2 * ‖w‖ := norm_exp_sub_one_le (hwle.trans hu3)
    _ ≤ 2 * ‖u‖ ^ 3 := by gcongr



variable (L : PeriodPair)


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eventually_le_norm (R : ℝ) : ∀ᶠ l : L.lattice in cofinite, R ≤ ‖(l : ℂ)‖ := by
  rw [Filter.eventually_cofinite]
  refine (isCompact_iff_finite.mp (isCompact_closedBall (0 : L.lattice) R)).subset ?_
  intro l hl
  simp only [Set.mem_ofPred_eq, not_le] at hl
  simp only [Metric.mem_closedBall, dist_zero_right]
  exact hl.le

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma summable_norm_rpow_neg_three :
    Summable (fun l : L.lattice ↦ ‖(l : ℂ)‖ ^ (-3 : ℝ)) :=
  ZLattice.summable_norm_rpow _ _ (by simp; norm_num)


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma norm_weierstrassFactor_div_sub_one_le {r : ℝ} (hr : 0 < r) {z l : ℂ} (hz : ‖z‖ ≤ r)
    (hl : 2 * r ≤ ‖l‖) : ‖weierstrassFactor (z / l) - 1‖ ≤ 2 * r ^ 3 * ‖l‖ ^ (-3 : ℝ) := by
  have hl0 : 0 < ‖l‖ := by linarith
  have hzl : ‖z / l‖ ≤ r / ‖l‖ := by rw [norm_div]; gcongr
  have hrl : r / ‖l‖ ≤ 1 / 2 := by rw [div_le_iff₀ hl0]; linarith
  refine (norm_weierstrassFactor_sub_one_le (hzl.trans hrl)).trans ?_
  rw [Real.rpow_neg hl0.le, show ‖l‖ ^ (3 : ℝ) = ‖l‖ ^ 3 by norm_cast]
  calc 2 * ‖z / l‖ ^ 3 ≤ 2 * (r / ‖l‖) ^ 3 := by gcongr
    _ = 2 * r ^ 3 * (‖l‖ ^ 3)⁻¹ := by field_simp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma summable_norm_weierstrassFactor_div_sub_one (z : ℂ) :
    Summable (fun l : L.lattice ↦ ‖weierstrassFactor (z / l) - 1‖) := by
  set r := ‖z‖ + 1
  have hr : 0 < r := by positivity
  refine ((summable_norm_rpow_neg_three L).mul_left (2 * r ^ 3)).of_norm_bounded_eventually ?_
  filter_upwards [eventually_le_norm L (2 * r)] with l hl
  rw [norm_norm]
  exact norm_weierstrassFactor_div_sub_one_le hr (by simp [r]) hl




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sigmaProd (z : ℂ) : ℂ := ∏' l : L.lattice, weierstrassFactor (z / l)


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sigma (z : ℂ) : ℂ := z * sigmaProd L z

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hasProdLocallyUniformlyOn_sigmaProd :
    HasProdLocallyUniformlyOn (fun (l : L.lattice) (z : ℂ) ↦ weierstrassFactor (z / l))
      (sigmaProd L) Set.univ := by
  have key : HasProdLocallyUniformlyOn
      (fun (l : L.lattice) (z : ℂ) ↦ 1 + (weierstrassFactor (z / l) - 1))
      (fun z ↦ ∏' l : L.lattice, (1 + (weierstrassFactor (z / l) - 1))) Set.univ := by
    refine hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ fun K _ hK ↦ ?_
    obtain ⟨r₀, hr₀⟩ := hK.isBounded.subset_closedBall 0
    set r := max r₀ 1
    have hr : 0 < r := lt_of_lt_of_le one_pos (le_max_right _ _)
    refine Summable.hasProdUniformlyOn_one_add hK
      ((summable_norm_rpow_neg_three L).mul_left (2 * r ^ 3)) ?_ fun l ↦ ?_
    · filter_upwards [eventually_le_norm L (2 * r)] with l hl x hx
      refine norm_weierstrassFactor_div_sub_one_le hr ?_ hl
      have := hr₀ hx
      rw [Metric.mem_closedBall, dist_zero_right] at this
      exact this.trans (le_max_left _ _)
    · exact ((differentiable_weierstrassFactor.comp (differentiable_id.div_const _)).sub_const
        _).continuous.continuousOn
  rw [show sigmaProd L = fun z ↦ ∏' l : L.lattice, weierstrassFactor (z / l) from rfl]
  simpa only [add_sub_cancel] using key


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma differentiable_sigmaProd : Differentiable ℂ (sigmaProd L) := by
  have := (hasProdLocallyUniformlyOn_sigmaProd L).differentiableOn
    (.of_forall fun s ↦ ?_) isOpen_univ
  · exact fun x ↦ (this x (Set.mem_univ x)).differentiableAt (isOpen_univ.mem_nhds trivial)
  · simpa [Finset.prod_fn] using DifferentiableOn.finsetProd (fun i _ ↦
      (differentiable_weierstrassFactor.comp (differentiable_id.div_const _)).differentiableOn)


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma differentiable_sigma : Differentiable ℂ (sigma L) :=
  differentiable_id.mul (differentiable_sigmaProd L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma weierstrassFactor_div_ne_zero {z : ℂ} (hz : z ∉ L.lattice) (l : L.lattice) :
    weierstrassFactor (z / l) ≠ 0 := by
  rw [Ne, weierstrassFactor_eq_zero_iff]
  intro h
  have hl : (l : ℂ) ≠ 0 := by rintro h'; rw [h', div_zero] at h; exact zero_ne_one h
  rw [div_eq_one_iff_eq hl] at h
  exact hz (h ▸ l.property)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sigmaProd_ne_zero {z : ℂ} (hz : z ∉ L.lattice) : sigmaProd L z ≠ 0 := by
  have := tprod_one_add_ne_zero_of_summable
    (f := fun l : L.lattice ↦ weierstrassFactor (z / l) - 1)
    (fun l ↦ by simpa using weierstrassFactor_div_ne_zero L hz l)
    (summable_norm_weierstrassFactor_div_sub_one L z)
  simpa only [add_sub_cancel, sigmaProd] using this

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sigmaProd_coe (l : L.lattice) (hl : (l : ℂ) ≠ 0) : sigmaProd L l = 0 :=
  tprod_of_exists_eq_zero ⟨l, by simp [div_self hl]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
@[simp] lemma sigmaProd_zero : sigmaProd L 0 = 1 := by
  simp [sigmaProd]


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sigma_eq_zero_iff {z : ℂ} : sigma L z = 0 ↔ z ∈ L.lattice := by
  constructor
  · intro h
    by_contra hz
    have hz0 : z ≠ 0 := fun h0 ↦ hz (h0 ▸ L.lattice.zero_mem)
    exact mul_ne_zero hz0 (sigmaProd_ne_zero L hz) h
  · intro hz
    by_cases hz0 : z = 0
    · simp [sigma, hz0]
    · simp [sigma, sigmaProd_coe L ⟨z, hz⟩ hz0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sigma_ne_zero {z : ℂ} (hz : z ∉ L.lattice) : sigma L z ≠ 0 :=
  fun h ↦ hz ((sigma_eq_zero_iff L).mp h)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
@[simp] lemma sigma_zero : sigma L 0 = 0 := by simp [sigma]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sigma_coe (l : L.lattice) : sigma L l = 0 := (sigma_eq_zero_iff L).mpr l.property

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sigmaProd_neg (z : ℂ) : sigmaProd L (-z) = sigmaProd L z := by
  unfold sigmaProd
  rw [← (Equiv.neg L.lattice).tprod_eq (fun l : L.lattice ↦ weierstrassFactor (z / (l : ℂ)))]
  apply tprod_congr
  intro l
  simp only [Equiv.neg_apply, Submodule.coe_neg, div_neg, neg_div]


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sigma_neg (z : ℂ) : sigma L (-z) = -sigma L z := by
  simp [sigma, sigmaProd_neg]


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hasDerivAt_sigma_zero : HasDerivAt (sigma L) 1 0 := by
  have := (hasDerivAt_id' (0 : ℂ)).mul (differentiable_sigmaProd L 0).hasDerivAt
  convert this using 1
  · rfl
  · simp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma deriv_sigma_zero : deriv (sigma L) 0 = 1 := (hasDerivAt_sigma_zero L).deriv



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hasDerivAt_weierstrassFactor_div (l x : ℂ) :
    HasDerivAt (fun z ↦ weierstrassFactor (z / l))
      (-(x / l) ^ 2 * exp (x / l + (x / l) ^ 2 / 2) * (1 / l)) x := by
  have h := (hasDerivAt_weierstrassFactor (x / l)).comp x ((hasDerivAt_id' x).div_const l)
  exact h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma logDeriv_weierstrassFactor_div (l x : ℂ) (hx : x ≠ l) :
    logDeriv (fun z ↦ weierstrassFactor (z / l)) x = if l = 0 then 0 else zetaSummand l x := by
  rw [logDeriv_apply, (hasDerivAt_weierstrassFactor_div l x).deriv]
  split_ifs with hl
  · simp [hl]
  · rw [zetaSummand_eq l x hl hx, weierstrassFactor]
    have h1 : (1 : ℂ) - x / l ≠ 0 := by
      rw [sub_ne_zero, ne_eq, eq_div_iff hl, one_mul]; exact fun h ↦ hx h.symm
    have h2 : x - l ≠ 0 := sub_ne_zero.mpr hx
    have h3 : (1 : ℂ) - x / l = -(x - l) / l := by field_simp; ring
    rw [h3]
    field_simp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma summable_logDeriv_weierstrassFactor_div {x : ℂ} (hx : x ∉ L.lattice) :
    Summable fun l : L.lattice ↦ logDeriv (fun z ↦ weierstrassFactor (z / l)) x := by
  have hxl : ∀ l : L.lattice, x ≠ l := fun l h ↦ hx (h ▸ l.property)
  simp_rw [logDeriv_weierstrassFactor_div _ _ (hxl _)]
  refine (summable_zetaSummand L x).congr_cofinite ?_
  filter_upwards [eventually_le_norm L 1] with l hl
  have : (l : ℂ) ≠ 0 := by rintro h; rw [h, norm_zero] at hl; norm_num at hl
  simp [this]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tsum_logDeriv_weierstrassFactor_div {x : ℂ} (hx : x ∉ L.lattice) :
    ∑' l : L.lattice, logDeriv (fun z ↦ weierstrassFactor (z / l)) x = zeta L x - 1 / x := by
  have hxl : ∀ l : L.lattice, x ≠ l := fun l h ↦ hx (h ▸ l.property)
  simp_rw [logDeriv_weierstrassFactor_div _ _ (hxl _)]
  have hs := summable_zetaSummand L x
  have e : ∀ l : L.lattice, (if (l : ℂ) = 0 then 0 else zetaSummand l x) =
      zetaSummand l x - if l = 0 then 1 / x else 0 := by
    intro l
    by_cases hl : l = 0
    · simp [hl, zetaSummand]
    · have : (l : ℂ) ≠ 0 := fun h ↦ hl (Subtype.ext h)
      simp [hl, this]
  simp_rw [e]
  rw [hs.tsum_sub (summable_of_hasFiniteSupport ((Set.finite_singleton 0).subset (by
    intro l hl; by_contra h; simp_all))), tsum_ite_eq]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma logDeriv_sigmaProd {x : ℂ} (hx : x ∉ L.lattice) :
    logDeriv (sigmaProd L) x = zeta L x - 1 / x := by
  have h := logDeriv_tprod_eq_tsum (isOpen_compl_coe_lattice L) hx
    (f := fun (l : L.lattice) (z : ℂ) ↦ weierstrassFactor (z / l))
    (weierstrassFactor_div_ne_zero L hx)
    (fun l ↦
      (differentiable_weierstrassFactor.comp (differentiable_id.div_const _)).differentiableOn)
    (summable_logDeriv_weierstrassFactor_div L hx)
    ((hasProdLocallyUniformlyOn_sigmaProd L).multipliableLocallyUniformlyOn.mono
      (Set.subset_univ _))
    (sigmaProd_ne_zero L hx)
  rw [← tsum_logDeriv_weierstrassFactor_div L hx, ← h]
  rfl


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma logDeriv_sigma {x : ℂ} (hx : x ∉ L.lattice) : logDeriv (sigma L) x = zeta L x := by
  have hx0 : x ≠ 0 := fun h ↦ hx (h ▸ L.lattice.zero_mem)
  have := logDeriv_mul (f := id) (g := sigmaProd L) x hx0 (sigmaProd_ne_zero L hx)
    differentiableAt_id (differentiable_sigmaProd L x)
  rw [show sigma L = id * sigmaProd L from rfl, this, logDeriv_id, logDeriv_sigmaProd L hx]
  ring


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma deriv_sigma {x : ℂ} (hx : x ∉ L.lattice) : deriv (sigma L) x = zeta L x * sigma L x := by
  have := logDeriv_sigma L hx
  rw [logDeriv_apply, div_eq_iff (sigma_ne_zero L hx)] at this
  exact this

end LSG.Weierstrass

end
end
end

-- 来源单元：LSG.Weierstrass.SigmaQuasiPeriod
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
section

open Module Filter Complex
open scoped Topology

noncomputable section

namespace LSG.Weierstrass

open PeriodPair

variable (L : PeriodPair)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma countable_lattice : (L.lattice : Set ℂ).Countable := by
  have : Countable L.lattice := L.latticeEquivProd.injective.countable
  exact Set.countable_coe_iff.mp this


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma isConnected_compl_lattice : IsConnected (L.lattice : Set ℂ)ᶜ :=
  Set.Countable.isConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)
    (countable_lattice L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma add_notMem_lattice {z ω : ℂ} (hz : z ∉ L.lattice) (hω : ω ∈ L.lattice) :
    z + ω ∉ L.lattice := fun h ↦ hz ((Submodule.add_mem_iff_left _ hω).mp h)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zero_mem_lattice : (0 : ℂ) ∈ L.lattice := L.lattice.zero_mem

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ne_zero_of_notMem_lattice {z : ℂ} (hz : z ∉ L.lattice) : z ≠ 0 :=
  fun h ↦ hz (h ▸ zero_mem_lattice L)


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eq_of_hasDerivAt_zero {g : ℂ → ℂ} (hg : ∀ z ∉ L.lattice, HasDerivAt g 0 z) {z w : ℂ}
    (hz : z ∉ L.lattice) (hw : w ∉ L.lattice) : g z = g w :=
  (isOpen_compl_coe_lattice L).is_const_of_deriv_eq_zero
    (isConnected_compl_lattice L).isPreconnected
    (fun x hx ↦ (hg x hx).differentiableAt.differentiableWithinAt) (fun x hx ↦ (hg x hx).deriv)
    hz hw





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def eta (ω : ℂ) : ℂ := zeta L (L.ω₁ / 2 + ω) - zeta L (L.ω₁ / 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hasDerivAt_zeta_add_sub {ω : ℂ} (hω : ω ∈ L.lattice) {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt (fun z ↦ zeta L (z + ω) - zeta L z) 0 z := by
  have h1 := (hasDerivAt_zeta L (add_notMem_lattice L hz hω)).comp_add_const z ω
  have h2 : HasDerivAt (fun z ↦ zeta L (z + ω) - zeta L z) (-℘[L] (z + ω) - -℘[L] z) z :=
    h1.sub (hasDerivAt_zeta L hz)
  have hp : ℘[L] (z + ω) = ℘[L] z := L.weierstrassP_add_coe z ⟨ω, hω⟩
  rwa [hp, sub_self] at h2


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zeta_add_eta {ω : ℂ} (hω : ω ∈ L.lattice) {z : ℂ} (hz : z ∉ L.lattice) :
    zeta L (z + ω) = zeta L z + eta L ω := by
  have : zeta L (z + ω) - zeta L z = zeta L (L.ω₁ / 2 + ω) - zeta L (L.ω₁ / 2) :=
    eq_of_hasDerivAt_zero L (g := fun z ↦ zeta L (z + ω) - zeta L z)
      (fun x hx ↦ hasDerivAt_zeta_add_sub L hω hx) hz L.ω₁_div_two_notMem_lattice
  rw [eta]
  linear_combination this

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
@[simp] lemma eta_zero : eta L 0 = 0 := by simp [eta]


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eta_add {ω ω' : ℂ} (hω : ω ∈ L.lattice) (hω' : ω' ∈ L.lattice) :
    eta L (ω + ω') = eta L ω + eta L ω' := by
  have h0 := L.ω₁_div_two_notMem_lattice
  have h1 := zeta_add_eta L (add_mem hω hω') h0
  have h2 := zeta_add_eta L hω' (add_notMem_lattice L h0 hω)
  have h3 := zeta_add_eta L hω h0
  rw [← add_assoc, h2, h3] at h1
  linear_combination -h1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eta_neg {ω : ℂ} (hω : ω ∈ L.lattice) : eta L (-ω) = -eta L ω := by
  have := eta_add L hω (neg_mem hω)
  rw [add_neg_cancel, eta_zero] at this
  linear_combination -this

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eta_sub {ω ω' : ℂ} (hω : ω ∈ L.lattice) (hω' : ω' ∈ L.lattice) :
    eta L (ω - ω') = eta L ω - eta L ω' := by
  rw [sub_eq_add_neg, eta_add L hω (neg_mem hω'), eta_neg L hω', sub_eq_add_neg]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eta_zsmul {ω : ℂ} (hω : ω ∈ L.lattice) (n : ℤ) : eta L (n * ω) = n * eta L ω := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have hn : (n : ℂ) * ω ∈ L.lattice := by
      simpa [zsmul_eq_mul] using L.lattice.smul_mem (n : ℤ) hω
    push_cast at ih ⊢
    rw [add_mul, one_mul, eta_add L hn hω, ih]; ring
  | pred n ih =>
    have hn : (-(n : ℂ)) * ω ∈ L.lattice := by
      simpa [zsmul_eq_mul] using L.lattice.smul_mem (-(n : ℤ)) hω
    push_cast at ih ⊢
    rw [sub_mul, one_mul, eta_sub L hn hω, ih]; ring


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eta_eq_two_mul_zeta_half {ω : ℂ} (hω : ω ∈ L.lattice) (hω2 : ω / 2 ∉ L.lattice) :
    eta L ω = 2 * zeta L (ω / 2) := by
  have hm : -(ω / 2) ∉ L.lattice := fun h ↦ hω2 (by simpa using neg_mem h)
  have := zeta_add_eta L hω hm
  rw [show -(ω / 2) + ω = ω / 2 by ring, zeta_neg] at this
  linear_combination -this



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hasDerivAt_sigma (z : ℂ) : HasDerivAt (sigma L) (deriv (sigma L) z) z :=
  (differentiable_sigma L z).hasDerivAt


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma exists_sigma_add {ω : ℂ} (hω : ω ∈ L.lattice) :
    ∃ c : ℂ, ∀ z, sigma L (z + ω) = c * exp (eta L ω * z) * sigma L z := by
  let G : ℂ → ℂ := fun z ↦ sigma L (z + ω) * exp (-(eta L ω * z)) / sigma L z
  have hG : ∀ z ∉ L.lattice, HasDerivAt G 0 z := by
    intro z hz
    have hz' := add_notMem_lattice L hz hω
    have h1 := (hasDerivAt_sigma L (z + ω)).comp_add_const z ω
    have h2 : HasDerivAt (fun z ↦ exp (-(eta L ω * z))) (exp (-(eta L ω * z)) * -(eta L ω * 1))
        z := ((hasDerivAt_id' z).const_mul (eta L ω)).neg.cexp
    have h3 := (h1.mul h2).div (hasDerivAt_sigma L z) (sigma_ne_zero L hz)
    refine h3.congr_deriv ?_
    rw [deriv_sigma L hz', deriv_sigma L hz, zeta_add_eta L hω hz]
    simp only [Pi.mul_apply]
    ring
  refine ⟨G (L.ω₁ / 2), fun z ↦ ?_⟩
  by_cases hz : z ∈ L.lattice
  · rw [sigma_coe L ⟨z, hz⟩, sigma_coe L ⟨z + ω, add_mem hz hω⟩, mul_zero]
  · have := eq_of_hasDerivAt_zero L hG hz L.ω₁_div_two_notMem_lattice
    have h1 := sigma_ne_zero L hz
    have h2 : exp (-(eta L ω * z)) * exp (eta L ω * z) = 1 := by rw [← exp_add]; simp
    have h3 : sigma L (z + ω) * exp (-(eta L ω * z)) = G (L.ω₁ / 2) * sigma L z := by
      rw [← this]; simp only [G]; rw [div_mul_cancel₀ _ h1]
    calc sigma L (z + ω) = sigma L (z + ω) * (exp (-(eta L ω * z)) * exp (eta L ω * z)) := by
          rw [h2, mul_one]
      _ = (sigma L (z + ω) * exp (-(eta L ω * z))) * exp (eta L ω * z) := by ring
      _ = _ := by rw [h3]; ring


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sigma_add_of_half_notMem {ω : ℂ} (hω : ω ∈ L.lattice) (hω2 : ω / 2 ∉ L.lattice) (z : ℂ) :
    sigma L (z + ω) = -exp (eta L ω * (z + ω / 2)) * sigma L z := by
  obtain ⟨c, hc⟩ := exists_sigma_add L hω
  set e := eta L ω
  have hs := sigma_ne_zero L hω2
  have h := hc (-(ω / 2))
  rw [show -(ω / 2) + ω = ω / 2 by ring, sigma_neg] at h
  have he : exp (e * -(ω / 2)) * exp (e * (ω / 2)) = 1 := by rw [← exp_add]; ring_nf; simp
  have hce : c * exp (e * -(ω / 2)) = -1 := by
    have : sigma L (ω / 2) * (c * exp (e * -(ω / 2)) + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' hs
    · linear_combination h'
  have hc' : c = -exp (e * (ω / 2)) := by linear_combination exp (e * (ω / 2)) * hce - c * he
  rw [hc z, hc', mul_add, exp_add]
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sigma_add_ω₁ (z : ℂ) :
    sigma L (z + L.ω₁) = -exp (eta L L.ω₁ * (z + L.ω₁ / 2)) * sigma L z :=
  sigma_add_of_half_notMem L L.ω₁_mem_lattice L.ω₁_div_two_notMem_lattice z

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sigma_add_ω₂ (z : ℂ) :
    sigma L (z + L.ω₂) = -exp (eta L L.ω₂ * (z + L.ω₂ / 2)) * sigma L z :=
  sigma_add_of_half_notMem L L.ω₂_mem_lattice L.ω₂_div_two_notMem_lattice z


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sigma_sub_of_half_notMem {ω : ℂ} (hω : ω ∈ L.lattice) (hω2 : ω / 2 ∉ L.lattice) (z : ℂ) :
    sigma L (z - ω) = -exp (-(eta L ω * (z - ω / 2))) * sigma L z := by
  have h := sigma_add_of_half_notMem L hω hω2 (z - ω)
  rw [sub_add_cancel, show z - ω + ω / 2 = z - ω / 2 by ring] at h
  have : exp (-(eta L ω * (z - ω / 2))) * exp (eta L ω * (z - ω / 2)) = 1 := by
    rw [← exp_add]; simp
  linear_combination exp (-(eta L ω * (z - ω / 2))) * h - sigma L (z - ω) * this

end LSG.Weierstrass

end
end
end

-- 来源单元：LSG.Weierstrass.ZetaQuasiPeriod
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
section

open Module Filter Complex
open scoped Topology

noncomputable section

namespace LSG.Weierstrass

open PeriodPair

variable (L : PeriodPair)


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def zetaExcept (l₀ : L.lattice) (z : ℂ) : ℂ :=
  ∑' l : L.lattice, if l = l₀ then 0 else zetaSummand l z

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hasSumLocallyUniformly_zetaExcept (l₀ : L.lattice) :
    HasSumLocallyUniformly (fun (l : L.lattice) (z : ℂ) ↦ if l = l₀ then 0 else zetaSummand l z)
      (zetaExcept L l₀) := by
  refine PeriodPair.hasSumLocallyUniformly_aux L (u := fun r l ↦ 2 * r ^ 2 * ‖(l : ℂ)‖ ^ (-3 : ℝ))
    _ (fun _ _ ↦ (ZLattice.summable_norm_rpow _ _ (by simp; norm_num)).mul_left _) fun r hr ↦
    Filter.eventually_atTop.mpr ⟨2 * r, ?_⟩
  rintro _ h s hs l rfl
  split_ifs
  · rw [norm_zero]; positivity
  · exact zetaSummand_bound r hr s hs l h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zeta_eq_zetaExcept_add (l₀ : L.lattice) (z : ℂ) :
    zeta L z = zetaExcept L l₀ z + zetaSummand l₀ z := by
  have h := ((hasSumLocallyUniformly_zetaExcept L l₀).hasSum (x := z)).add
    (hasSum_ite_eq l₀ (zetaSummand l₀ z))
  refine (hasSum_zeta L z).unique ?_
  convert h using 1
  funext l
  by_cases hl : l = l₀
  · simp [hl]
  · simp [hl]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma continuousAt_zetaExcept (l₀ : L.lattice) : ContinuousAt (zetaExcept L l₀) l₀ := by
  have hU : IsOpen (L.lattice \ {(l₀ : ℂ)} : Set ℂ)ᶜ := L.isOpen_compl_lattice_sdiff
  have hd : DifferentiableOn ℂ (zetaExcept L l₀) (L.lattice \ {(l₀ : ℂ)} : Set ℂ)ᶜ := by
    refine (hasSumLocallyUniformly_zetaExcept L l₀).tendstoLocallyUniformlyOn.differentiableOn
      (.of_forall fun s ↦ .fun_sum fun l _ ↦ ?_) hU
    intro x hx
    split_ifs with hl
    · exact differentiableWithinAt_const _
    · have hxl : x - l ≠ 0 := by
        intro e
        have hxe : x = l := sub_eq_zero.mp e
        apply hx
        refine ⟨hxe ▸ l.property, ?_⟩
        rw [Set.mem_singleton_iff, hxe]
        exact fun h' ↦ hl (Subtype.ext h')
      exact (hasDerivAt_zetaSummand l x hxl).differentiableAt.differentiableWithinAt
  exact ((hd _ (by simp)).differentiableAt (hU.mem_nhds (by simp))).continuousAt



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zeta_add {ω : ℂ} (hω : ω ∈ L.lattice) (z : ℂ) :
    zeta L (z + ω) = zeta L z + eta L ω := by
  by_cases hz : z ∉ L.lattice
  · exact zeta_add_eta L hω hz
  replace hz := not_not.mp hz
  set l₀ : L.lattice := ⟨z, hz⟩
  set l₁ : L.lattice := ⟨z + ω, add_mem hz hω⟩
  let G : ℂ → ℂ := fun w ↦ zetaExcept L l₁ (w + ω) - zetaExcept L l₀ w +
    (1 / (z + ω) + (w + ω) / (z + ω) ^ 2 - 1 / z - w / z ^ 2) - eta L ω
  have hG : ∀ w, zeta L (w + ω) - zeta L w - eta L ω = G w := by
    intro w
    rw [zeta_eq_zetaExcept_add L l₁ (w + ω), zeta_eq_zetaExcept_add L l₀ w]
    simp only [G, zetaSummand, l₀, l₁]
    rw [show w + ω - (z + ω) = w - z by ring]
    ring
  have hc : ContinuousAt G z := by
    have h1 : ContinuousAt (fun w ↦ zetaExcept L l₁ (w + ω)) z :=
      (continuousAt_zetaExcept L l₁).comp (f := fun w ↦ w + ω) (continuousAt_id.add_const ω)
    have h2 : ContinuousAt (zetaExcept L l₀) z := continuousAt_zetaExcept L l₀
    exact ((h1.sub h2).add (by fun_prop)).sub continuousAt_const
  have hev : G =ᶠ[𝓝[≠] z] fun _ ↦ 0 := by
    have := L.compl_lattice_sdiff_singleton_mem_nhds z
    filter_upwards [nhdsWithin_le_nhds this, self_mem_nhdsWithin] with w hw hwz
    have hw' : w ∉ L.lattice := fun h ↦ hw ⟨h, hwz⟩
    rw [← hG, zeta_add_eta L hω hw']
    ring
  have hlim : Tendsto G (𝓝[≠] z) (𝓝 (G z)) := hc.tendsto.mono_left nhdsWithin_le_nhds
  have h0 : G z = 0 := tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hev.symm)
  have := hG z
  rw [h0] at this
  linear_combination this

end LSG.Weierstrass

end
end
end

-- 来源单元：LSG.Weierstrass.RectInv
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
section

open Complex MeasureTheory intervalIntegral Set
open scoped Real ComplexConjugate Interval

noncomputable section

namespace LSG.Weierstrass



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rectIntegral (F : ℂ → ℂ) (z w : ℂ) : ℂ :=
  (∫ x : ℝ in z.re..w.re, F (x + z.im * I)) - (∫ x : ℝ in z.re..w.re, F (x + w.im * I)) +
    I • (∫ y : ℝ in z.im..w.im, F (w.re + y * I)) - I • (∫ y : ℝ in z.im..w.im, F (z.re + y * I))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rectIntegral_eq_zero {F : ℂ → ℂ} {z w : ℂ}
    (H : DifferentiableOn ℂ F ([[z.re, w.re]] ×ℂ [[z.im, w.im]])) : rectIntegral F z w = 0 :=
  Complex.integral_boundary_rect_eq_zero_of_differentiableOn F z w H

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma intervalIntegrable_comp {F : ℂ → ℂ} {s t : ℝ} {g : ℝ → ℂ} (hg : Continuous g)
    (hF : ∀ x ∈ [[s, t]], ContinuousAt F (g x)) :
    IntervalIntegrable (fun x => F (g x)) volume s t :=
  ContinuousOn.intervalIntegrable fun x hx => ((hF x hx).comp hg.continuousAt).continuousWithinAt


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rectIntegral_add {F₁ F₂ : ℂ → ℂ} {z w : ℂ}
    (h₁ : ∀ p ∈ [[z.re, w.re]] ×ℂ [[z.im, w.im]],
      (p.re = z.re ∨ p.re = w.re ∨ p.im = z.im ∨ p.im = w.im) → ContinuousAt F₁ p)
    (h₂ : ∀ p ∈ [[z.re, w.re]] ×ℂ [[z.im, w.im]],
      (p.re = z.re ∨ p.re = w.re ∨ p.im = z.im ∨ p.im = w.im) → ContinuousAt F₂ p) :
    rectIntegral (fun p => F₁ p + F₂ p) z w = rectIntegral F₁ z w + rectIntegral F₂ z w := by
  have hz : z.im ∈ [[z.im, w.im]] := left_mem_uIcc
  have hw : w.im ∈ [[z.im, w.im]] := right_mem_uIcc
  have hz' : z.re ∈ [[z.re, w.re]] := left_mem_uIcc
  have hw' : w.re ∈ [[z.re, w.re]] := right_mem_uIcc
  have hor : ∀ (F : ℂ → ℂ), (∀ p ∈ [[z.re, w.re]] ×ℂ [[z.im, w.im]],
      (p.re = z.re ∨ p.re = w.re ∨ p.im = z.im ∨ p.im = w.im) → ContinuousAt F p) →
      ∀ c ∈ ({z.im, w.im} : Set ℝ),
      IntervalIntegrable (fun x : ℝ => F (x + c * I)) volume z.re w.re := by
    intro F hF c hc
    refine intervalIntegrable_comp (g := fun x : ℝ => (x : ℂ) + c * I) (by fun_prop) ?_
    intro x hx
    rcases hc with rfl | rfl
    · exact hF _ (by simp [mem_reProdIm, hx, hz]) (by simp)
    · exact hF _ (by simp [mem_reProdIm, hx, hw]) (by simp)
  have ver : ∀ (F : ℂ → ℂ), (∀ p ∈ [[z.re, w.re]] ×ℂ [[z.im, w.im]],
      (p.re = z.re ∨ p.re = w.re ∨ p.im = z.im ∨ p.im = w.im) → ContinuousAt F p) →
      ∀ c ∈ ({z.re, w.re} : Set ℝ),
      IntervalIntegrable (fun y : ℝ => F (c + y * I)) volume z.im w.im := by
    intro F hF c hc
    refine intervalIntegrable_comp (g := fun y : ℝ => (c : ℂ) + y * I) (by fun_prop) ?_
    intro y hy
    rcases hc with rfl | rfl
    · exact hF _ (by simp [mem_reProdIm, hy, hz']) (by simp)
    · exact hF _ (by simp [mem_reProdIm, hy, hw']) (by simp)
  unfold rectIntegral
  rw [integral_add (hor F₁ h₁ _ (by simp)) (hor F₂ h₂ _ (by simp)),
    integral_add (hor F₁ h₁ _ (by simp)) (hor F₂ h₂ _ (by simp)),
    integral_add (ver F₁ h₁ _ (by simp)) (ver F₂ h₂ _ (by simp)),
    integral_add (ver F₁ h₁ _ (by simp)) (ver F₂ h₂ _ (by simp))]
  simp only [smul_add]
  ring



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hasDerivAt_log_line {c d : ℂ} {x : ℝ} (h : c + x * d ∈ slitPlane) :
    HasDerivAt (fun t : ℝ => log (c + t * d)) ((c + x * d)⁻¹ * d) x := by
  have h1 : HasDerivAt (fun w : ℂ => log (c + w * d)) ((c + x * d)⁻¹ * d) (x : ℂ) := by
    have := (hasDerivAt_log h).comp (x : ℂ) (((hasDerivAt_id (x : ℂ)).mul_const d).const_add c)
    simpa [Function.comp_def] using this
  exact h1.comp_ofReal

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma integral_inv_line {c d : ℂ} {s t : ℝ} (hd : d ≠ 0)
    (h : ∀ x ∈ [[s, t]], c + x * d ∈ slitPlane) :
    ∫ x : ℝ in s..t, (c + x * d)⁻¹ = d⁻¹ * (log (c + t * d) - log (c + s * d)) := by
  have hcont : ∀ x ∈ [[s, t]], c + x * d ≠ 0 := fun x hx => slitPlane_ne_zero (h x hx)
  have := integral_eq_sub_of_hasDerivAt (fun x hx => hasDerivAt_log_line (h x hx))
    (ContinuousOn.intervalIntegrable (u := fun x : ℝ => (c + x * d)⁻¹ * d) (by
      refine ContinuousOn.mul ?_ continuousOn_const
      exact ContinuousOn.inv₀ (by fun_prop) hcont))
  rw [intervalIntegral.integral_mul_const] at this
  rw [← this, mul_comm _ d, ← mul_assoc, inv_mul_cancel₀ hd, one_mul]


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rectIntegral_inv {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    rectIntegral (fun z => z⁻¹) ⟨-a, -b⟩ ⟨a, b⟩ = 2 * π * I := by
  unfold rectIntegral
  simp only
  
  have hB : ∫ x : ℝ in (-a)..a, ((x : ℂ) + ((-b : ℝ) : ℂ) * I)⁻¹ =
      log (((-b : ℝ) : ℂ) * I + a) - log (((-b : ℝ) : ℂ) * I + (-a : ℝ)) := by
    have := integral_inv_line (c := ((-b : ℝ) : ℂ) * I) (d := 1) (s := -a) (t := a) one_ne_zero
      (fun x _ => by rw [mem_slitPlane_iff]; right; simp; linarith)
    simpa [add_comm] using this
  have hT : ∫ x : ℝ in (-a)..a, ((x : ℂ) + (b : ℂ) * I)⁻¹ =
      log ((b : ℂ) * I + a) - log ((b : ℂ) * I + (-a : ℝ)) := by
    have := integral_inv_line (c := (b : ℂ) * I) (d := 1) (s := -a) (t := a) one_ne_zero
      (fun x _ => by rw [mem_slitPlane_iff]; right; simp; linarith)
    simpa [add_comm] using this
  have hR : ∫ y : ℝ in (-b)..b, ((a : ℂ) + y * I)⁻¹ =
      I⁻¹ * (log ((a : ℂ) + b * I) - log ((a : ℂ) + (-b : ℝ) * I)) :=
    integral_inv_line I_ne_zero (fun x _ => by rw [mem_slitPlane_iff]; left; simpa using ha)
  have hL : ∫ y : ℝ in (-b)..b, (((-a : ℝ) : ℂ) + y * I)⁻¹ =
      I⁻¹ * (log ((a : ℂ) + (-b : ℝ) * I) - log ((a : ℂ) + b * I)) := by
    have := integral_inv_line (c := (a : ℂ)) (d := -I) (s := -b) (t :=
      b) (neg_ne_zero.mpr I_ne_zero)
      (fun x _ => by rw [mem_slitPlane_iff]; left; simpa using ha)
    have e : ∀ y : ℝ, (((-a : ℝ) : ℂ) + y * I)⁻¹ = -((a : ℂ) + y * -I)⁻¹ := by
      intro y; rw [← inv_neg]; congr 1; push_cast; ring
    simp_rw [e, intervalIntegral.integral_neg, this]
    push_cast
    rw [inv_neg]
    ring_nf
  rw [hB, hT, hR, hL]
  
  set p : ℂ := (a : ℂ) + b * I with hp
  have hpre : p.re = a := by simp [hp]
  have hpim : p.im = b := by simp [hp]
  have e1 : ((-b : ℝ) : ℂ) * I + a = conj p := by
    apply Complex.ext <;> simp [hp]
  have e2 : ((-b : ℝ) : ℂ) * I + (-a : ℝ) = -p := by
    apply Complex.ext <;> simp [hp]
  have e3 : (b : ℂ) * I + a = p := by rw [hp]; ring
  have e4 : (b : ℂ) * I + (-a : ℝ) = -conj p := by
    apply Complex.ext <;> simp [hp]
  have e5 : (a : ℂ) + (-b : ℝ) * I = conj p := by
    apply Complex.ext <;> simp [hp]
  rw [e1, e2, e3, e4, e5]
  have hargp : arg p ≠ π := by
    intro h
    have := Complex.arg_eq_pi_iff.mp h
    linarith [this.2, hpim]
  have harg1 : arg (conj p) = -arg p := by rw [arg_conj, ite_eq_right_iff.mpr (fun h =>
    absurd h hargp)]
  have harg2 : arg (-p) = arg p - π := arg_neg_eq_arg_sub_pi_of_im_pos (by rw [hpim]; exact hb)
  have harg3 : arg (-conj p) = -arg p + π := by
    rw [arg_neg_eq_arg_add_pi_of_im_neg (by simp [hpim, hb]), harg1]
  have hn1 : ‖conj p‖ = ‖p‖ := Complex.norm_conj p
  have hn2 : ‖-p‖ = ‖p‖ := norm_neg p
  have hn3 : ‖-conj p‖ = ‖p‖ := by rw [norm_neg, hn1]
  have key : log (-conj p) - log (-p) + log p - log (conj p) = 2 * π * I := by
    apply Complex.ext
    · simp only [sub_re, add_re, log_re, hn1, hn2, hn3]
      simp
    · simp only [sub_im, add_im, log_im, harg1, harg2, harg3]
      simp
      ring
  simp only [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ I_ne_zero, one_mul]
  linear_combination key

end LSG.Weierstrass

end
end
end

-- 来源单元：LSG.Weierstrass.Basic
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
section

open Complex Filter Topology PeriodPair Real

namespace LSG.Weierstrass

variable (L : PeriodPair)



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma intCast_mul_mem {ω : ℂ} (hω : ω ∈ L.lattice) (k : ℤ) : (k : ℂ) * ω ∈ L.lattice := by
  simpa [zsmul_eq_mul] using L.lattice.smul_mem k hω

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma natCast_mul_mem {ω : ℂ} (hω : ω ∈ L.lattice) (k : ℕ) : (k : ℂ) * ω ∈ L.lattice := by
  simpa using (intCast_mul_mem L) hω k

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ω₁_ne_zero : L.ω₁ ≠ 0 := by simpa using L.indep.ne_zero 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ω₂_ne_zero : L.ω₂ ≠ 0 := by simpa using L.indep.ne_zero 1


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma int_coords_eq {a b c d : ℤ} (h : (a : ℂ) * L.ω₁ + b * L.ω₂ = c * L.ω₁ + d * L.ω₂) :
    a = c ∧ b = d := by
  have := LinearIndependent.pair_iff.mp L.indep ((a : ℝ) - c) ((b : ℝ) - d)
    (by simp only [Complex.real_smul]; push_cast; linear_combination h)
  constructor
  · have h1 := this.1; rw [sub_eq_zero] at h1; exact_mod_cast h1
  · have h2 := this.2; rw [sub_eq_zero] at h2; exact_mod_cast h2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lattice_countable : (L.lattice : Set ℂ).Countable := by
  have : (L.lattice : Set ℂ) ⊆ Set.range (fun p : ℤ × ℤ => (p.1 : ℂ) * L.ω₁ + p.2 * L.ω₂) := by
    intro x hx
    obtain ⟨m, n, h⟩ := PeriodPair.mem_lattice.mp hx
    exact ⟨(m, n), h⟩
  exact (Set.countable_range _).mono this

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma isPreconnected_compl_lattice : IsPreconnected (L.lattice : Set ℂ)ᶜ :=
  ((lattice_countable L).isConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num)).isPreconnected

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma isOpen_compl_lattice : IsOpen (L.lattice : Set ℂ)ᶜ := L.isClosed_lattice.isOpen_compl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma add_mem_lattice_iff {z ω : ℂ} (hω : ω ∈ L.lattice) : z + ω ∈ L.lattice ↔ z ∈ L.lattice :=
  L.lattice.add_mem_iff_left hω




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma exists_norm_weierstrassP_gt (M : ℝ) : ∃ z, z ∉ L.lattice ∧ M < ‖℘[L] z‖ := by
  have hc : ContinuousAt (L.weierstrassPExcept 0) 0 :=
    (L.analyticAt_weierstrassPExcept 0).continuousAt
  obtain ⟨δ₁, hδ₁, hb⟩ := Metric.continuousAt_iff.mp hc 1 one_pos
  obtain ⟨δ₂, hδ₂, hball⟩ := Metric.mem_nhds_iff.mp (L.compl_lattice_sdiff_singleton_mem_nhds 0)
  set B := ‖(L.weierstrassPExcept 0) 0‖ + 1
  have hB : 0 ≤ B := by positivity
  set A := |M| + B + 2
  have hA : 2 ≤ A := by have := abs_nonneg M; linarith
  set t : ℝ := min (min δ₁ δ₂ / 2) (1 / A)
  have hδ : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
  have ht0 : 0 < t := lt_min (by positivity) (by positivity)
  have htδ : t < min δ₁ δ₂ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have htA : t ≤ 1 / A := min_le_right _ _
  have htn : ‖(t : ℂ)‖ = t := by simp [abs_of_pos ht0]
  have ht1 : ‖(t : ℂ)‖ < δ₁ := by rw [htn]; exact lt_of_lt_of_le htδ (min_le_left _ _)
  have ht2 : ‖(t : ℂ)‖ < δ₂ := by rw [htn]; exact lt_of_lt_of_le htδ (min_le_right _ _)
  have hnot : (t : ℂ) ∉ L.lattice := by
    have := hball (show (t : ℂ) ∈ Metric.ball 0 δ₂ by
      rw [Metric.mem_ball, dist_zero_right]; exact ht2)
    simp only [Set.mem_compl_iff, Set.mem_sdiff, Set.mem_singleton_iff, not_and, not_not] at this
    intro hm
    have := this hm
    exact (ne_of_gt ht0) (by exact_mod_cast this)
  refine ⟨t, hnot, ?_⟩
  have hbd : ‖(L.weierstrassPExcept 0) t‖ ≤ B := by
    have := hb (x := (t : ℂ)) (by rw [dist_zero_right]; exact ht1)
    rw [dist_eq_norm] at this
    have := norm_le_norm_add_norm_sub' (L.weierstrassPExcept 0 t) (L.weierstrassPExcept 0 0)
    simp only [B]
    linarith
  have hdecomp : ℘[L] t = (L.weierstrassPExcept 0) t + 1 / (t : ℂ) ^ 2 := by
    rw [← L.weierstrassPExcept_add ⟨0, L.lattice.zero_mem⟩]; simp
  have hinv : A ≤ 1 / t ^ 2 := by
    have h1 : A * t ≤ 1 := by rw [le_div_iff₀ (by linarith)] at htA; linarith
    have ht1' : t ≤ 1 := by
      have : 1 / A ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hnorm : ‖1 / (t : ℂ) ^ 2‖ = 1 / t ^ 2 := by
    simp [norm_pow, abs_of_pos ht0]
  rw [hdecomp]
  have := norm_sub_norm_le (1 / (t : ℂ) ^ 2) (-(L.weierstrassPExcept 0) t)
  rw [sub_neg_eq_add, norm_neg, hnorm, add_comm] at this
  have hM := le_abs_self M
  linarith

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma infinite_image_weierstrassP : (℘[L] '' (L.lattice : Set ℂ)ᶜ).Infinite := by
  intro hfin
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hfin.isBounded
  obtain ⟨z, hz, hM⟩ := (exists_norm_weierstrassP_gt L) R
  exact absurd (hR _ ⟨z, hz, rfl⟩) (not_le.mpr hM)



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hasDerivAt_weierstrassP {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt ℘[L] (℘'[L] z) z := by
  have := (L.differentiableOn_weierstrassP.differentiableAt
    ((isOpen_compl_lattice L).mem_nhds hz)).hasDerivAt
  rwa [L.deriv_weierstrassP] at this

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma differentiableAt_derivWeierstrassP {z : ℂ} (hz : z ∉ L.lattice) :
    DifferentiableAt ℂ ℘'[L] z :=
  L.differentiableOn_derivWeierstrassP.differentiableAt ((isOpen_compl_lattice L).mem_nhds hz)


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma derivWeierstrassP_not_eventually_zero {z₀ : ℂ} (hz₀ : z₀ ∉ L.lattice) :
    ¬ (℘'[L] =ᶠ[𝓝 z₀] 0) := by
  intro h
  have hEq := L.analyticOnNhd_derivWeierstrassP.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (isPreconnected_compl_lattice L) hz₀ h
  have hconst : ∀ x ∈ (L.lattice : Set ℂ)ᶜ, ℘[L] x = ℘[L] z₀ := fun x hx =>
    (isOpen_compl_lattice L).is_const_of_deriv_eq_zero (isPreconnected_compl_lattice L)
      L.differentiableOn_weierstrassP (by intro y hy; simp [hEq hy]) hx hz₀
  obtain ⟨z, hz, hM⟩ := (exists_norm_weierstrassP_gt L) ‖℘[L] z₀‖
  rw [hconst z hz] at hM
  exact lt_irrefl _ hM


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hasDerivAt_derivWeierstrassP {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt ℘'[L] (6 * ℘[L] z ^ 2 - L.g₂ / 2) z := by
  
  have key : ∀ w, w ∉ L.lattice →
      ℘'[L] w * (deriv ℘'[L] w - (6 * ℘[L] w ^ 2 - L.g₂ / 2)) = 0 := by
    intro w hw
    have h1 : HasDerivAt (fun x => ℘'[L] x ^ 2) (↑2 * ℘'[L] w ^ (2 - 1) * deriv ℘'[L] w) w :=
      ((differentiableAt_derivWeierstrassP L) hw).hasDerivAt.pow 2
    have hP := (hasDerivAt_weierstrassP L) hw
    have h2 : HasDerivAt (fun x => 4 * ℘[L] x ^ 3 - L.g₂ * ℘[L] x - L.g₃)
        (4 * (↑3 * ℘[L] w ^ (3 - 1) * ℘'[L] w) - L.g₂ * ℘'[L] w) w :=
      (((hP.pow 3).const_mul 4).sub (hP.const_mul L.g₂)).sub_const L.g₃
    have hev : (fun x => ℘'[L] x ^ 2) =ᶠ[𝓝 w] (fun x => 4 * ℘[L] x ^ 3 - L.g₂ * ℘[L] x - L.g₃) := by
      filter_upwards [(isOpen_compl_lattice L).mem_nhds hw] with x hx
      exact L.derivWeierstrassP_sq x hx
    have := h1.unique (h2.congr_of_eventuallyEq hev)
    norm_num at this
    linear_combination this / 2
  set F : ℂ → ℂ := fun w => deriv ℘'[L] w - (6 * ℘[L] w ^ 2 - L.g₂ / 2) with hF
  have hFa : AnalyticAt ℂ F z := by
    have h1 := (L.analyticOnNhd_derivWeierstrassP z hz).deriv
    have h2 := L.analyticOnNhd_weierstrassP z hz
    exact h1.sub ((analyticAt_const.mul (h2.pow 2)).sub analyticAt_const)
  have hne : ∀ᶠ w in 𝓝[≠] z, ℘'[L] w ≠ 0 :=
    (L.analyticOnNhd_derivWeierstrassP z hz).eventually_eq_zero_or_eventually_ne_zero.resolve_left
      ((derivWeierstrassP_not_eventually_zero L) hz)
  have hU : ∀ᶠ w in 𝓝[≠] z, w ∉ L.lattice :=
    nhdsWithin_le_nhds ((isOpen_compl_lattice L).mem_nhds hz)
  have hfreq : ∃ᶠ w in 𝓝[≠] z, F w = 0 := by
    refine (hne.and hU).mono ?_ |>.frequently
    rintro w ⟨h1, h2⟩
    exact (mul_eq_zero.mp (key w h2)).resolve_left h1
  have hFz : F z = 0 := (hFa.frequently_zero_iff_eventually_zero.mp hfreq).self_of_nhds
  have hd := ((differentiableAt_derivWeierstrassP L) hz).hasDerivAt
  rwa [sub_eq_zero.mp hFz] at hd




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma derivWeierstrassP_half {ω : ℂ} (hω : ω ∈ L.lattice) : ℘'[L] (ω / 2) = 0 := by
  have h1 : ℘'[L] (ω / 2) = ℘'[L] (-(ω / 2)) := by
    rw [← L.derivWeierstrassP_sub_coe (ω / 2) ⟨ω, hω⟩]
    congr 1; ring
  rw [L.derivWeierstrassP_neg] at h1
  linear_combination h1 / 2


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma weierstrassP_half_cubic {ω : ℂ} (hω : ω ∈ L.lattice) (h2 : ω / 2 ∉ L.lattice) :
    4 * ℘[L] (ω / 2) ^ 3 - L.g₂ * ℘[L] (ω / 2) - L.g₃ = 0 := by
  have := L.derivWeierstrassP_sq (ω / 2) h2
  rw [(derivWeierstrassP_half L) hω] at this
  linear_combination -this


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma isAlgebraic_weierstrassP_half (hg₂ : IsAlgebraic ℚ L.g₂) (hg₃ : IsAlgebraic ℚ L.g₃)
    {ω : ℂ} (hω : ω ∈ L.lattice) (h2 : ω / 2 ∉ L.lattice) : IsAlgebraic ℚ (℘[L] (ω / 2)) := by
  set F := IntermediateField.adjoin ℚ ({L.g₂, L.g₃} : Set ℂ)
  have : FiniteDimensional ℚ F := IntermediateField.finiteDimensional_adjoin (by
    rintro x (rfl | rfl)
    · exact hg₂.isIntegral
    · exact hg₃.isIntegral)
  have m₂ : L.g₂ ∈ F := IntermediateField.subset_adjoin _ _ (by simp)
  have m₃ : L.g₃ ∈ F := IntermediateField.subset_adjoin _ _ (by simp)
  have hF : IsAlgebraic F (℘[L] (ω / 2)) := by
    refine ⟨4 * Polynomial.X ^ 3 - Polynomial.C ⟨L.g₂, m₂⟩ * Polynomial.X
      - Polynomial.C ⟨L.g₃, m₃⟩, ?_, ?_⟩
    · intro hp
      have := congrArg (fun p : Polynomial F ↦ p.coeff 3) hp
      simp at this
    · simpa [map_ofNat] using (weierstrassP_half_cubic L) hω h2
  exact hF.restrictScalars (R := ℚ)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma half_add_mul_notMem {ω : ℂ} (hω : ω ∈ L.lattice) (h2 : ω / 2 ∉ L.lattice) (k : ℤ) :
    ω / 2 + k * ω ∉ L.lattice := by
  rwa [(add_mem_lattice_iff L) ((intCast_mul_mem L) hω k)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma weierstrassP_half_add_mul {ω : ℂ} (hω : ω ∈ L.lattice) (k : ℤ) :
    ℘[L] (ω / 2 + k * ω) = ℘[L] (ω / 2) :=
  L.weierstrassP_add_coe (ω / 2) ⟨_, (intCast_mul_mem L) hω k⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma derivWeierstrassP_half_add_mul {ω : ℂ} (hω : ω ∈ L.lattice) (k : ℤ) :
    ℘'[L] (ω / 2 + k * ω) = 0 := by
  rw [L.derivWeierstrassP_add_coe (ω / 2) ⟨_, intCast_mul_mem L hω k⟩,
    derivWeierstrassP_half L hω]




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exists_primitive {ω : ℂ} (hω : ω ∈ L.lattice) (h0 : ω ≠ 0) :
    ∃ (m : ℕ) (ω₀ : ℂ), 1 ≤ m ∧ ω₀ ∈ L.lattice ∧ ω = (m : ℂ) * ω₀ ∧ ω₀ / 2 ∉ L.lattice := by
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp hω
  set g := Int.gcd a b with hg
  have hg0 : 0 < g := by
    rw [Nat.pos_iff_ne_zero]
    intro h
    obtain ⟨rfl, rfl⟩ := Int.gcd_eq_zero_iff.mp h
    exact h0 (by simp [← hab])
  set a' := a / g
  set b' := b / g
  have ha : a = a' * g := (Int.ediv_mul_cancel (Int.gcd_dvd_left a b)).symm
  have hb : b = b' * g := (Int.ediv_mul_cancel (Int.gcd_dvd_right a b)).symm
  have hcop : Int.gcd a' b' = 1 := Int.gcd_div_gcd_div_gcd hg0
  refine ⟨g, a' * L.ω₁ + b' * L.ω₂, hg0, ?_, ?_, ?_⟩
  · exact add_mem (intCast_mul_mem L L.ω₁_mem_lattice a') (intCast_mul_mem L L.ω₂_mem_lattice b')
  · rw [← hab, ha, hb]; push_cast; ring
  · intro hmem
    obtain ⟨c, d, hcd⟩ := PeriodPair.mem_lattice.mp hmem
    have := int_coords_eq L (show ((2 * c : ℤ) : ℂ) * L.ω₁ + ((2 * d : ℤ) : ℂ) * L.ω₂ =
      (a' : ℂ) * L.ω₁ + (b' : ℂ) * L.ω₂ by push_cast; linear_combination 2 * hcd)
    have h2 : (2 : ℤ) ∣ (Int.gcd a' b' : ℤ) :=
      Int.dvd_coe_gcd ⟨c, this.1.symm⟩ ⟨d, this.2.symm⟩
    rw [hcop] at h2
    norm_num at h2



section AlgIndep

variable {K : Type*} [Field K] [Algebra K ℂ]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mvPoly_one_eq_zero (c : MvPolynomial (Fin 1) ℂ) {Y : Set ℂ} (hY : Y.Infinite)
    (h : ∀ y ∈ Y, MvPolynomial.eval ![y] c = 0) : c = 0 := by
  obtain ⟨t, ht, htc⟩ := hY.exists_subset_card_eq (c.degreeOf 0 + 1)
  refine MvPolynomial.eq_zero_of_eval_zero_at_prod_finset c (fun _ => t) ?_ ?_
  · intro i
    fin_cases i
    simp [htc]
  · intro x hx
    have hx' : x = ![x 0] := by ext i; fin_cases i; rfl
    rw [hx']
    exact h _ (ht (hx 0))




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mvPoly_eq_zero_of_infinite_fibres (P : MvPolynomial (Fin 2) K) {Y : Set ℂ}
    (hY : Y.Infinite) (hfib : ∀ y ∈ Y, {x : ℂ | MvPolynomial.aeval ![x, y] P = 0}.Infinite) :
    P = 0 := by
  set P' := MvPolynomial.map (algebraMap K ℂ) P
  have hP' : ∀ v : Fin 2 → ℂ, MvPolynomial.aeval v P = MvPolynomial.eval v P' := by
    intro v
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq_eval_map]
  suffices hP0 : P' = 0 by
    exact MvPolynomial.map_injective _ (algebraMap K ℂ).injective (hP0.trans (map_zero _).symm)
  set Q := MvPolynomial.finSuccEquiv ℂ 1 P'
  have hQy : ∀ y ∈ Y, Polynomial.map (MvPolynomial.eval ![y]) Q = 0 := by
    intro y hy
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine (hfib y hy).mono ?_
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [hP'] at hx
    rw [Polynomial.IsRoot, ← MvPolynomial.eval_eq_eval_mv_eval']
    exact hx
  have hQ : Q = 0 := by
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro j
    simp only [Polynomial.coeff_zero]
    refine mvPoly_one_eq_zero _ hY fun y hy => ?_
    have := congrArg (fun p : Polynomial ℂ ↦ p.coeff j) (hQy y hy)
    simpa [Polynomial.coeff_map] using this
  exact (MvPolynomial.finSuccEquiv ℂ 1).injective (hQ.trans (map_zero _).symm)


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mvPoly_eq_zero_of_infinite_fibres' (P : MvPolynomial (Fin 2) K) {X : Set ℂ}
    (hX : X.Infinite) (hfib : ∀ x ∈ X, {y : ℂ | MvPolynomial.aeval ![x, y] P = 0}.Infinite) :
    P = 0 := by
  set σ := Equiv.swap (0 : Fin 2) 1
  have hsw : ∀ x y : ℂ, MvPolynomial.aeval ![y, x] (MvPolynomial.rename σ P) =
      MvPolynomial.aeval ![x, y] P := by
    intro x y
    rw [MvPolynomial.aeval_rename]
    congr 2
    funext i
    fin_cases i <;> rfl
  have : MvPolynomial.rename σ P = 0 :=
    mvPoly_eq_zero_of_infinite_fibres _ hX fun x hx => by simpa [hsw] using hfib x hx
  exact MvPolynomial.rename_injective σ σ.injective (by rw [this, map_zero])


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem algIndep_id_weierstrassP (P : MvPolynomial (Fin 2) K)
    (hP : ∀ z, z ∉ L.lattice → MvPolynomial.aeval ![z, ℘[L] z] P = 0) : P = 0 := by
  refine mvPoly_eq_zero_of_infinite_fibres P (infinite_image_weierstrassP L) ?_
  rintro _ ⟨z₀, hz₀, rfl⟩
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℤ => z₀ + k * L.ω₁) ?_ ?_
  · intro k l hkl
    have := (ω₁_ne_zero L)
    simp only [add_right_inj] at hkl
    exact_mod_cast mul_right_cancel₀ this hkl
  · intro k
    have hmem := (intCast_mul_mem L) L.ω₁_mem_lattice k
    have hz : z₀ + k * L.ω₁ ∉ L.lattice := by rwa [(add_mem_lattice_iff L) hmem]
    have := hP _ hz
    rwa [L.weierstrassP_add_coe z₀ ⟨_, hmem⟩] at this


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma exists_norm_exp_ne_one {ω : ℂ} (h0 : ω ≠ 0) :
    ∃ ω' ∈ L.lattice, ‖cexp (2 * π * I / ω * ω')‖ ≠ 1 := by
  by_contra! H
  have him : ∀ ω' ∈ L.lattice, (ω' / ω).im = 0 := by
    intro ω' hω'
    have := H ω' hω'
    rw [Complex.norm_exp, Real.exp_eq_one_iff] at this
    have he : 2 * π * I / ω * ω' = 2 * π * I * (ω' / ω) := by field_simp
    rw [he] at this
    generalize ω' / ω = u at this ⊢
    have hu : (2 * (π : ℂ) * I * u).re = -(2 * π) * u.im := by simp [Complex.mul_re]
    rw [hu] at this
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h (by have := Real.pi_pos; linarith)
    · exact h
  have hre : ∀ ω' ∈ L.lattice, ω' = ((ω' / ω).re : ℂ) * ω := by
    intro ω' hω'
    have : ((ω' / ω).re : ℂ) = ω' / ω := Complex.ext (by simp) (by simp [him ω' hω'])
    rw [this]; field_simp
  obtain ⟨s, hs1⟩ : ∃ s : ℝ, L.ω₁ = s * ω := ⟨_, hre _ L.ω₁_mem_lattice⟩
  obtain ⟨t, ht2⟩ : ∃ t : ℝ, L.ω₂ = t * ω := ⟨_, hre _ L.ω₂_mem_lattice⟩
  have := LinearIndependent.pair_iff.mp L.indep t (-s)
    (by simp only [Complex.real_smul]; rw [hs1, ht2]; push_cast; ring)
  have hs : s = 0 := by simpa using this.2
  exact (ω₁_ne_zero L) (by rw [hs1, hs]; simp)



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem algIndep_weierstrassP_exp {ω : ℂ} (h0 : ω ≠ 0) (P : MvPolynomial (Fin 2) K)
    (hP : ∀ z, z ∉ L.lattice → MvPolynomial.aeval ![℘[L] z, cexp (2 * π * I / ω * z)] P = 0) :
    P = 0 := by
  obtain ⟨ω', hω', hc⟩ := (exists_norm_exp_ne_one L) h0
  set c := cexp (2 * π * I / ω * ω')
  refine mvPoly_eq_zero_of_infinite_fibres' P (infinite_image_weierstrassP L) ?_
  rintro _ ⟨z₀, hz₀, rfl⟩
  have hexp : ∀ k : ℕ,
      cexp (2 * π * I / ω * (z₀ + k * ω')) = cexp (2 * π * I / ω * z₀) * c ^ k := by
    intro k
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1; ring
  refine Set.infinite_of_injective_forall_mem
    (f := fun k : ℕ => cexp (2 * π * I / ω * (z₀ + k * ω'))) ?_ ?_
  · intro k l hkl
    simp only [hexp] at hkl
    have h' := congrArg norm hkl
    simp only [norm_mul, norm_pow] at h'
    have hn : ‖cexp (2 * π * I / ω * z₀)‖ ≠ 0 := by simp [Complex.exp_ne_zero]
    have h'' := mul_left_cancel₀ hn h'
    exact pow_right_injective₀ (norm_pos_iff.mpr (Complex.exp_ne_zero _)) hc h''
  · intro k
    have hmem := (natCast_mul_mem L) hω' k
    have hz : z₀ + k * ω' ∉ L.lattice := by rwa [(add_mem_lattice_iff L) hmem]
    have := hP _ hz
    rwa [L.weierstrassP_add_coe z₀ ⟨_, hmem⟩] at this

end AlgIndep

end LSG.Weierstrass

end
end

