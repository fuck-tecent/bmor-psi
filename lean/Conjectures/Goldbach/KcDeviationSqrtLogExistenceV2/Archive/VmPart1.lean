import Mathlib

/- Source: KcDeviationWindowPowerManyPairs.VmPart1, caciniep. -/

/- The low powers use Hua differencing. The higher moments use a finite
prime-power form of the bilinear iteration of Guo, Li, Yung and Zorin-Kranich
(arXiv 1912.09798), with orthogonality in a finite frequency group. -/

section PPScalar
namespace PrimePowerVM

lemma scalar_four {p s : ℕ} (hp : 17 ≤ p) (hs : 3 ≤ s) :
    (4 : ℝ)^s * p / (p : ℝ)^s ≤ 1 / 2 := by
  have hp' : (17 : ℝ) ≤ p := by exact_mod_cast hp
  have hp₀ : 0 < (p : ℝ) := by linarith
  have hbase : (4 : ℝ)^3 * p ≤ (1 / 2 : ℝ) * (p : ℝ)^3 := by
    calc
      (4 : ℝ)^3 * p ≤ ((1 / 2 : ℝ) * (p : ℝ)^2) * p :=
        mul_le_mul_of_nonneg_right (by nlinarith) hp₀.le
      _ = _ := by ring
  apply (div_le_iff₀ (pow_pos hp₀ s)).mpr
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [pow_add, pow_add]
  calc
    (4 : ℝ)^3 * 4^k * p = (4^3 * (p : ℝ)) * 4^k := by ring
    _ ≤ ((1 / 2 : ℝ) * (p : ℝ)^3) * (p : ℝ)^k :=
      mul_le_mul hbase
        (pow_le_pow_left₀ (by norm_num) (by linarith) k)
        (by positivity) (by positivity)
    _ = _ := by ring

lemma scalar_tail {p s u b : ℕ} (hp : 17 ≤ p)
    (hu : u < s) (hb : 5 * s + 4 ≤ b) :
    (p : ℝ)^(2*s + 2*u) * p * p * s / (p : ℝ)^b ≤ 1 / 2 := by
  have hp' : (17 : ℝ) ≤ p := by exact_mod_cast hp
  have hp₀ : 0 < (p : ℝ) := by linarith
  have hp₁ : 1 ≤ (p : ℝ) := by linarith
  have hs : (s : ℝ) ≤ (1 / 2 : ℝ) * (p : ℝ)^s := by
    have h := one_add_mul_le_pow (a := (p : ℝ) - 1) (by linarith) s
    rw [show 1 + ((p : ℝ) - 1) = (p : ℝ) by ring] at h
    nlinarith [mul_le_mul_of_nonneg_right hp'
      (show 0 ≤ (s : ℝ) by positivity)]
  apply (div_le_iff₀ (pow_pos hp₀ b)).mpr
  calc
    (p : ℝ)^(2*s + 2*u) * p * p * s =
        (s : ℝ) * (p : ℝ)^(2*s + 2*u + 2) := by
      rw [pow_add (p : ℝ) (2*s + 2*u) 2]
      ring
    _ ≤ ((1 / 2 : ℝ) * (p : ℝ)^s) * (p : ℝ)^(2*s + 2*u + 2) :=
      mul_le_mul_of_nonneg_right hs (by positivity)
    _ = (1 / 2 : ℝ) * (p : ℝ)^(s + (2*s + 2*u + 2)) := by
      rw [pow_add (p : ℝ) s (2*s + 2*u + 2), mul_assoc]
    _ ≤ (1 / 2 : ℝ) * (p : ℝ)^b :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hp₁ (by omega)) (by norm_num)

lemma scalar_gain {p d s u a b : ℕ} {g : ℝ}
    (hp : 17 ≤ p) (hd : 2 ≤ d)
    (hab : a ≤ d * b) (hu : u ≤ s)
    (hg : (d : ℝ) * s + 1 ≤ g) :
    (p : ℝ)^((a - 1) * u) *
      (p : ℝ)^((b - 1) * (s - u)) *
      (p : ℝ)^(-g * (b : ℝ)) ≤ 1 / (p : ℝ)^b := by
  have hp₁ : 1 ≤ (p : ℝ) := by
    exact_mod_cast (show 1 ≤ p by omega)
  have hp₀ : 0 < (p : ℝ) := by linarith
  have hb' : b - 1 ≤ d * b :=
    (Nat.sub_le b 1).trans (Nat.le_mul_of_pos_left _ (by omega))
  have hnat : (a - 1) * u + (b - 1) * (s - u) ≤ d * s * b := by
    calc
      (a - 1) * u + (b - 1) * (s - u) ≤
          d * b * u + d * b * (s - u) :=
        Nat.add_le_add
          (Nat.mul_le_mul_right u ((Nat.sub_le a 1).trans hab))
          (Nat.mul_le_mul_right (s - u) hb')
      _ = d * s * b := by
        rw [← Nat.mul_add, Nat.add_sub_of_le hu]
        ring
  have hreal :
      (((a - 1) * u + (b - 1) * (s - u) : ℕ) : ℝ) ≤
        (d : ℝ) * s * b := by
    exact_mod_cast hnat
  rw [← pow_add, one_div,
      ← Real.rpow_natCast (p : ℝ) ((a - 1) * u + (b - 1) * (s - u)),
      ← Real.rpow_natCast (p : ℝ) b,
      ← Real.rpow_neg hp₀.le, ← Real.rpow_add hp₀]
  apply Real.rpow_le_rpow_of_exponent_le hp₁
  linarith only [hreal,
    mul_le_mul_of_nonneg_right hg (show 0 ≤ (b : ℝ) by positivity)]

end PrimePowerVM
end PPScalar

section PPPhase
open Finset Polynomial
open scoped Classical
noncomputable section
namespace PrimePowerVM

abbrev PolynomialFamily (d : ℕ) := Fin d → Polynomial ℤ
def regular {d : ℕ} (p : ℕ) (φ : PolynomialFamily d) : Prop :=
  ∃ u : ZMod p, u ≠ 0 ∧ ∀ j, (φ j).map (Int.castRingHom (ZMod p)) = C u * X^(j.val+1)

def scalePoly (p a l j : ℕ) (v : ℤ) (H : Polynomial ℤ) : Polynomial ℤ :=
  C v * X^(j+1) + C ((p:ℤ)^(a*(l-j))) * X^(l+1) * H.comp (C ((p:ℤ)^a)*X)

lemma scale_mod {p a l j : ℕ} (ha : 1 ≤ a) (hj : j < l) (v : ℤ) (H : Polynomial ℤ) :
    (scalePoly p a l j v H).map (Int.castRingHom (ZMod p)) =
      C (v : ZMod p) * X^(j+1) := by
  have hp : a*(l-j) ≠ 0 := by have := Nat.sub_pos_of_lt hj; positivity
  simp [scalePoly, hp, ZMod.natCast_self]

lemma scale_eq {p a l j : ℕ} (hj : j < l) {x v : ℤ} {G H : Polynomial ℤ}
    (hg : taylor x G = C (G.eval x) + C v * X^(j+1) + X^(l+1)*H)
    (z : ℤ) :
    G.eval (x+(p:ℤ)^a*z) - G.eval x =
      (p:ℤ)^(a*(j+1)) * (scalePoly p a l j v H).eval z := by
  rw [add_comm x, ← taylor_eval, hg]
  simp only [scalePoly, eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_comp, mul_pow]
  rw [← pow_mul, ← pow_mul,
    show a*(l+1) = a*(j+1)+a*(l-j) by rw [← Nat.left_distrib]; congr 1;omega, pow_add]
  ring

lemma other_center {p b l d : ℕ} {y t : ℤ} {G K : Polynomial ℤ}
    (hg : taylor y G = C (G.eval y) + X^(d-l+1)*K)
    (ht : (p:ℤ)^b ∣ t-y) : (p:ℤ)^(b*(d-l+1)) ∣ G.eval t - G.eval y := by
  have he := taylor_eval_sub y G t
  rw [hg, eval_add, eval_C, eval_mul, eval_pow, eval_X] at he
  rw [← he, add_sub_cancel_left, pow_mul]
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd ht _) _

abbrev RingP (p R : ℕ) := ZMod (p^R)
abbrev Freq (p R d : ℕ) := Fin d → RingP p R

def phase {p R d : ℕ} (n : ℕ) (φ : PolynomialFamily d) (t : ℤ) (α : Freq p R d) : RingP p R :=
  (p:RingP p R)^(R-d*n) * ∑ i, α i * (↑((φ i).eval t) : RingP p R)

def delta {p R d l : ℕ} (n a c : ℕ) (U : Fin l → Fin d → ℤ)
    (β : Freq p R l) : Freq p R d :=
  fun i => ∑ j, β j * (p:RingP p R)^(d*n - l*(c-a) - a*(j.val+1)) * (U j i : RingP p R)

def comb {d : ℕ} (φ : PolynomialFamily d) (v : Fin d → ℤ) : Polynomial ℤ :=
  ∑ i, C (v i) * φ i

lemma phase_add {p R d : ℕ} (n : ℕ) (φ : PolynomialFamily d) (t : ℤ) (α β : Freq p R d) :
    phase n φ t (α+β) = phase n φ t α + phase n φ t β := by
  simp only [phase, Pi.add_apply, add_mul, sum_add_distrib, mul_add]

lemma delta_expand {p R d l : ℕ} (n a c : ℕ) (φ : PolynomialFamily d) (t x : ℤ)
    (U : Fin l → Fin d → ℤ) (β : Freq p R l) :
    phase n φ t (delta n a c U β) - phase n φ x (delta n a c U β) =
      ∑ j, β j * ((p:RingP p R)^(R-d*n) * (p:RingP p R)^(d*n-l*(c-a)-a*(j.val+1))) *
        (((comb φ (U j)).eval t - (comb φ (U j)).eval x : ℤ) : RingP p R) := by
  unfold phase delta
  rw [← mul_sub, ← sum_sub_distrib, mul_sum]
  simp only [sum_mul, ← sum_sub_distrib, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl (fun j _ => ?_)
  simp only [comb, eval_finsetSum, eval_mul, eval_C, Int.cast_sub, Int.cast_sum,
    Int.cast_mul, ← sum_sub_distrib, mul_sum]
  exact sum_congr rfl fun i _ => by ring

end PrimePowerVM
end
end PPPhase

section PPJets
open Polynomial Finset

namespace PrimePowerVM

lemma jet_dvd {K : Type*} [Field K] (f : K[X]) (a : K) (m : ℕ)
    (h : ∀ j < m, (taylor a f).coeff (j + 1) = 0) :
    (X - C a)^m ∣ derivative f := by
  have h' : X^m ∣ taylor a (derivative f) := by
    apply X_pow_dvd_iff.mpr
    intro j hj
    rw [taylor_derivative, coeff_derivative, h j hj, zero_mul]
  obtain ⟨g, hg⟩ := h'
  refine ⟨taylor (-a) g, ?_⟩
  apply taylor_injective a
  rw [taylor_mul, taylor_pow, taylor_X_sub_C, taylor_taylor, add_neg_cancel, taylor_zero]
  exact hg

lemma two_jet_zero {p d l : ℕ} [Fact p.Prime]
    (hd : d < p) (hl₀ : 1 ≤ l) (hl : l ≤ d)
    (ξ η : ZMod p) (hne : ξ ≠ η) (f : Polynomial (ZMod p))
    (hf : f.natDegree ≤ d) (hc : f.coeff 0 = 0)
    (hξ : ∀ j < l, (taylor ξ f).coeff (j + 1) = 0)
    (hη : ∀ j < d-l, (taylor η f).coeff (j + 1) = 0) : f = 0 := by
  have hcop : IsCoprime ((X - C ξ)^l) ((X - C η)^(d-l)) :=
    (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hne).isUnit).pow
  have hdiv := hcop.mul_dvd (jet_dvd f ξ l hξ) (jet_dvd f η (d-l) hη)
  have hder : derivative f = 0 := by
    by_contra hn
    have hbd := natDegree_le_of_dvd hdiv hn
    rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero ξ))
      (pow_ne_zero _ (X_sub_C_ne_zero η)), natDegree_pow, natDegree_pow,
      natDegree_X_sub_C, natDegree_X_sub_C, Nat.mul_one, Nat.mul_one] at hbd
    have hlt := natDegree_derivative_le f
    omega
  ext j
  rw [coeff_zero]
  cases j with
  | zero => exact hc
  | succ j =>
    by_cases hj : j + 1 ≤ d
    · have hno : (j : ZMod p) + 1 ≠ 0 := by
        rw [← Nat.cast_succ]
        intro hzero
        have hpj := (ZMod.natCast_eq_zero_iff (j + 1) p).mp hzero
        have := Nat.le_of_dvd (Nat.succ_pos j) hpj
        omega
      have h : (derivative f).coeff j = 0 := by rw [hder, coeff_zero]
      rw [coeff_derivative] at h
      exact (mul_eq_zero.mp h).resolve_right hno
    · exact coeff_eq_zero_of_natDegree_lt (by omega)

lemma jet_det_ne_zero {p d l : ℕ} [Fact p.Prime]
    (hd : d < p) (hl₀ : 1 ≤ l) (hl : l ≤ d)
    (x y : ℤ) (hne : (x : ZMod p) ≠ (y : ZMod p))
    (φ : Fin d → Polynomial ℤ) (u : ZMod p) (hu : u ≠ 0)
    (hφ : ∀ j, (φ j).map (Int.castRingHom (ZMod p)) = C u * X^(j.val+1))
    (A : Matrix (Fin d) (Fin d) ℤ)
    (hA : ∀ i j, A i j = if i.val < l then (taylor x (φ j)).coeff (i.val+1)
                         else (taylor y (φ j)).coeff (i.val-l+1)) :
    (A.det : ZMod p) ≠ 0 := by
  classical
  let ι : ℤ →+* ZMod p := Int.castRingHom _
  change ι A.det ≠ 0
  rw [RingHom.map_det]
  intro hdet
  obtain ⟨v, hv, hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let f : Polynomial (ZMod p) := ∑ i : Fin d, C (v i) * (φ i).map ι
  have hφ' (i : Fin d) : (φ i).map ι = C u * X^(i.val+1) := hφ i
  have hcoeff (j : ℕ) : f.coeff j =
      ∑ i : Fin d, v i * (if j = i.val+1 then u else 0) := by
    unfold f
    rw [finsetSum_coeff]
    apply Finset.sum_congr rfl
    intro i _
    rw [coeff_C_mul, hφ', coeff_C_mul_X_pow]
  have hdeg : f.natDegree ≤ d := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [hcoeff]
    apply Finset.sum_eq_zero
    intro i _
    have hi := i.isLt
    rw [if_neg (show j ≠ i.val+1 by omega), mul_zero]
  have h0 : f.coeff 0 = 0 := by simp [hcoeff]
  have hjet (z : ℤ) (k : ℕ) : (taylor (ι z) f).coeff k =
      ∑ j : Fin d, ι ((taylor z (φ j)).coeff k) * v j := by
    unfold f
    rw [map_sum, finsetSum_coeff]
    apply Finset.sum_congr rfl
    intro j _
    rw [taylor_mul, taylor_C, coeff_C_mul, ← Polynomial.map_taylor,
      Polynomial.coeff_map, mul_comm]
  have row (i : Fin d) : (if i.val < l then (taylor (ι x) f).coeff (i.val+1)
      else (taylor (ι y) f).coeff (i.val-l+1)) = 0 := by
    have hz := congrFun hker i
    change (∑ j : Fin d, ι (A i j) * v j) = 0 at hz
    by_cases hi : i.val < l
    · rw [if_pos hi, hjet]
      simpa only [hA, if_pos hi] using hz
    · rw [if_neg hi, hjet]
      simpa only [hA, if_neg hi] using hz
  have hx (j : ℕ) (hj : j < l) : (taylor (ι x) f).coeff (j+1) = 0 := by
    simpa [hj] using row ⟨j, by omega⟩
  have hy (j : ℕ) (hj : j < d-l) : (taylor (ι y) f).coeff (j+1) = 0 := by
    have hn : ¬ j+l < l := by omega
    simpa [hn] using row ⟨j+l, by omega⟩
  have hf := two_jet_zero hd hl₀ hl (ι x) (ι y) hne f hdeg h0 hx hy
  apply hv
  funext i
  have hi : f.coeff (i.val+1) = v i * u := by
    rw [hcoeff, Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      have hij : i.val+1 ≠ j.val+1 := fun he => hji (Fin.ext (by omega))
      rw [if_neg hij, mul_zero]
    · simp
  rw [hf, coeff_zero] at hi
  exact (mul_eq_zero.mp hi.symm).resolve_right hu

end PrimePowerVM
end PPJets

section PPProjection
open Polynomial Finset

namespace PrimePowerVM

private lemma jet_remainder
    (G R : Polynomial ℤ) (z : ℤ) (m : ℕ)
    (h0 : R.coeff 0 = G.eval z)
    (hs : ∀ k < m, (taylor z G).coeff (k + 1) = R.coeff (k + 1)) :
    ∃ H : Polynomial ℤ, taylor z G = R + X^(m + 1) * H := by
  have hd : X^(m + 1) ∣ taylor z G - R := by
    apply X_pow_dvd_iff.mpr
    intro n hn
    rw [coeff_sub, sub_eq_zero]
    cases n with
    | zero =>
      rw [taylor_coeff_zero, h0]
    | succ k =>
      exact hs k (by omega)
  obtain ⟨H, hH⟩ := hd
  exact ⟨H, (sub_eq_iff_eq_add.mp hH).trans (add_comm _ _)⟩

theorem jet_projection {p d l : ℕ} [Fact p.Prime]
    (hd : d < p) (hl₀ : 1 ≤ l) (hl : l ≤ d)
    (x y : ℤ) (hne : (x : ZMod p) ≠ (y : ZMod p))
    (φ : Fin d → Polynomial ℤ) (u : ZMod p) (hu : u ≠ 0)
    (hφ : ∀ j, (φ j).map (Int.castRingHom (ZMod p)) =
      C u * X^(j.val + 1)) :
    ∃ U : Fin l → Fin d → ℤ, ∃ v : ℤ,
      (v : ZMod p) ≠ 0 ∧
      ∀ j : Fin l,
        let G : Polynomial ℤ := ∑ i : Fin d, C (U j i) * φ i
        (∃ H : Polynomial ℤ, taylor x G =
          C (G.eval x) + C v * X^(j.val + 1) + X^(l + 1) * H) ∧
        (∃ K : Polynomial ℤ, taylor y G =
          C (G.eval y) + X^(d - l + 1) * K) := by
  classical
  let A : Matrix (Fin d) (Fin d) ℤ :=
    Matrix.of fun r i =>
      if r.val < l then (taylor x (φ i)).coeff (r.val + 1)
      else (taylor y (φ i)).coeff (r.val - l + 1)
  have hA (r i : Fin d) :
      A r i = if r.val < l then (taylor x (φ i)).coeff (r.val + 1)
              else (taylor y (φ i)).coeff (r.val - l + 1) := by
    rfl
  have hdet : (A.det : ZMod p) ≠ 0 :=
    jet_det_ne_zero hd hl₀ hl x y hne φ u hu hφ A hA
  let emb : Fin l → Fin d := fun j => ⟨j.val, lt_of_lt_of_le j.isLt hl⟩
  let U : Fin l → Fin d → ℤ := fun j i => A.adjugate i (emb j)
  refine ⟨U, A.det, hdet, ?_⟩
  intro j
  let G : Polynomial ℤ := ∑ i : Fin d, C (U j i) * φ i
  have hit (r : Fin d) :
      (∑ i : Fin d, A r i * U j i) =
        if r.val = j.val then A.det else 0 := by
    change (A * A.adjugate) r (emb j) =
      if r.val = j.val then A.det else 0
    rw [Matrix.mul_adjugate, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, mul_boole]
    by_cases he : r = emb j
    · subst r
      simp [emb]
    · have hv : r.val ≠ j.val := by
        intro h
        apply he
        exact Fin.ext h
      rw [if_neg he, if_neg hv]
  have row_sum (z : ℤ) (k : ℕ) :
      (taylor z G).coeff k =
        ∑ i : Fin d, (taylor z (φ i)).coeff k * U j i := by
    unfold G
    rw [map_sum, finsetSum_coeff]
    apply Finset.sum_congr rfl
    intro i _
    rw [taylor_mul, taylor_C, coeff_C_mul, mul_comm]
  have hx (k : ℕ) (hk : k < l) :
      (taylor x G).coeff (k + 1) =
        if k = j.val then A.det else 0 := by
    let r : Fin d := ⟨k, lt_of_lt_of_le hk hl⟩
    have hr : r.val = k := rfl
    rw [row_sum]
    simpa only [hA, hr, if_pos hk] using hit r
  have hy (k : ℕ) (hk : k < d - l) :
      (taylor y G).coeff (k + 1) = 0 := by
    let r : Fin d := ⟨k + l, by omega⟩
    have hr : r.val = k + l := rfl
    have hn : ¬ k + l < l := by omega
    have hj := j.isLt
    have hneq : k + l ≠ j.val := by omega
    rw [row_sum]
    simpa only [hA, hr, if_neg hn, if_neg hneq, Nat.add_sub_cancel]
      using hit r
  constructor
  · refine jet_remainder G (C (G.eval x) + C A.det * X^(j.val + 1)) x l ?_ ?_
    · rw [coeff_add, coeff_C_zero, coeff_C_mul_X_pow,
        if_neg (show 0 ≠ j.val + 1 by omega), add_zero]
    · intro k hk
      rw [hx k hk, coeff_add, coeff_C,
        if_neg (show k + 1 ≠ 0 by omega), zero_add, coeff_C_mul_X_pow]
      by_cases he : k = j.val
      · simp [he]
      · rw [if_neg he, if_neg (show k + 1 ≠ j.val + 1 by omega)]
  · refine jet_remainder G (C (G.eval y)) y (d - l) ?_ ?_
    · exact coeff_C_zero
    · intro k hk
      rw [hy k hk, coeff_C, if_neg (show k + 1 ≠ 0 by omega)]

end PrimePowerVM
end PPProjection

section PPBlocks
open Finset
open scoped Classical

noncomputable section
namespace PrimePowerVM

def block (p a : ℕ) (x t : ℤ) : Prop :=
  (p : ℤ)^a ∣ t-x

def center (p a : ℕ) (x : ℤ) (i : ℕ) : ℤ :=
  x + (p : ℤ)^a * i

private lemma scaled_dvd_iff {A B y j : ℤ} (hA : A ≠ 0) :
    A*B ∣ y-A*j ↔ A ∣ y ∧ B ∣ y/A-j := by
  constructor
  · rintro ⟨v,hv⟩
    have hy : y = A*(j+B*v) := by
      calc
        y = (y-A*j)+A*j := (sub_add_cancel _ _).symm
        _ = _ := by rw [hv]; ring
    refine ⟨⟨j+B*v,hy⟩,?_⟩
    rw [hy,Int.mul_ediv_cancel_left _ hA]
    exact ⟨v,by ring⟩
  · rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩
    rw [hu,Int.mul_ediv_cancel_left _ hA] at hv
    refine ⟨v,?_⟩
    rw [hu,← mul_sub,hv,mul_assoc]

lemma block_center_iff {p a c : ℕ} (hp : 2 ≤ p) (hac : a ≤ c)
    (x t : ℤ) (j : ℕ) :
    block p c (center p a x j) t ↔
      block p a x t ∧
      block p (c-a) (j : ℤ) ((t-x)/(p : ℤ)^a) := by
  have hp0 : 0 < p := by omega
  have hc : (p : ℤ)^c = (p : ℤ)^a * (p : ℤ)^(c-a) := by
    rw [← pow_add,Nat.add_sub_of_le hac]
  have he : t - center p a x j = (t-x) - (p : ℤ)^a*j := by
    unfold center
    ring
  unfold block
  rw [hc,he]
  exact scaled_dvd_iff (by positivity)

/-- The canonical digit uses Euclidean remainder before conversion to ℕ. -/
def blockDigit (p e : ℕ) (u : ℤ) : ℕ :=
  (u % (p : ℤ)^e).toNat

lemma blockDigit_mem {p : ℕ} (hp : 2 ≤ p) (e : ℕ) (u : ℤ) :
    blockDigit p e u ∈ range (p^e) := by
  have hp0 : 0 < p := by omega
  have hpow : (0 : ℤ) < (p : ℤ)^e := by positivity
  have hn := Int.emod_nonneg u hpow.ne'
  have hl := Int.emod_lt_of_pos u hpow
  have hc : (blockDigit p e u : ℤ) < (p : ℤ)^e := by
    unfold blockDigit
    rw [Int.toNat_of_nonneg hn]
    exact hl
  exact mem_range.mpr (by exact_mod_cast hc)

lemma block_digit_iff {p e j : ℕ} (hp : 2 ≤ p) (u : ℤ)
    (hj : j ∈ range (p^e)) :
    block p e (j : ℤ) u ↔ j = blockDigit p e u := by
  have hp0 : 0 < p := by omega
  have hpow : (0 : ℤ) < (p : ℤ)^e := by positivity
  have hju : (j : ℤ) < (p : ℤ)^e := by
    exact_mod_cast (mem_range.mp hj)
  have hn := Int.emod_nonneg u hpow.ne'
  unfold block
  rw [← Int.modEq_iff_dvd]
  change (j : ℤ) % (p : ℤ)^e = u % (p : ℤ)^e ↔
    j = blockDigit p e u
  rw [Int.emod_eq_of_lt (by positivity : (0 : ℤ) ≤ (j : ℤ)) hju]
  unfold blockDigit
  omega

lemma block_center_digit {p a c j : ℕ}
    (hp : 2 ≤ p) (hac : a ≤ c) (x t : ℤ)
    (hj : j ∈ range (p^(c-a))) :
    block p c (center p a x j) t ↔
      block p a x t ∧ j = blockDigit p (c-a) ((t-x)/(p : ℤ)^a) := by
  rw [block_center_iff hp hac x t j,
    block_digit_iff hp ((t-x)/(p : ℤ)^a) hj]

variable {V : Type*} [AddCommMonoid V]

lemma block_weight {p a c : ℕ} (hp : 2 ≤ p) (hac : a ≤ c)
    (x t : ℤ) (v : V) :
    (if block p a x t then v else 0) =
      ∑ j ∈ range (p^(c-a)),
        if block p c (center p a x j) t then v else 0 := by
  classical
  let d := blockDigit p (c-a) ((t-x)/(p : ℤ)^a)
  have hd : d ∈ range (p^(c-a)) :=
    blockDigit_mem hp (c-a) ((t-x)/(p : ℤ)^a)
  symm
  calc
    _ = ∑ j ∈ range (p^(c-a)),
        if j = d then (if block p a x t then v else 0) else 0 := by
      refine sum_congr rfl ?_
      intro j hj
      rw [block_center_digit hp hac x t hj]
      by_cases hb : block p a x t <;> by_cases hjd : j = blockDigit p (c-a) ((t-x)/(p:ℤ)^a) <;> simp [d,hb,hjd]
    _ = _ := by simp [hd]

lemma block_sum_finset {ι : Type*} {p a c : ℕ}
    (hp : 2 ≤ p) (hac : a ≤ c) (x : ℤ)
    (I : Finset ι) (t : ι → ℤ) (w : ι → V) :
    (∑ i ∈ I, if block p a x (t i) then w i else 0) =
      ∑ j ∈ range (p^(c-a)), ∑ i ∈ I,
        if block p c (center p a x j) (t i) then w i else 0 := by
  classical
  rw [Finset.sum_comm]
  exact sum_congr rfl (fun i _ => block_weight hp hac x (t i) (w i))

lemma block_sum {ι : Type*} [Fintype ι] {p a c : ℕ}
    (hp : 2 ≤ p) (hac : a ≤ c) (x : ℤ)
    (t : ι → ℤ) (w : ι → V) :
    (∑ i, if block p a x (t i) then w i else 0) =
      ∑ j ∈ range (p^(c-a)), ∑ i,
        if block p c (center p a x j) (t i) then w i else 0 :=
  block_sum_finset hp hac x univ t w

/-- The low digit i varies inside each length-m interval. -/
lemma sum_radix (m n : ℕ) (f : ℕ → V) :
    (∑ t ∈ range (m*n), f t) =
      ∑ i ∈ range m, ∑ j ∈ range n, f (i+m*j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,Finset.sum_range_add,ih]
    simp_rw [Finset.sum_range_succ]
    rw [Finset.sum_add_distrib]
    exact congrArg
      (fun v => (∑ i ∈ range m, ∑ j ∈ range n, f (i+m*j)) + v)
      (sum_congr rfl (fun i _ => congrArg f (Nat.add_comm (m*n) i)))

lemma center_comp {p a c : ℕ} (hac : a ≤ c)
    (x : ℤ) (i j : ℕ) :
    center p a x (i + p^(c-a)*j) =
      center p c (center p a x i) j := by
  have hc : (p : ℤ)^c = (p : ℤ)^a * (p : ℤ)^(c-a) := by
    rw [← pow_add,Nat.add_sub_of_le hac]
  unfold center
  push_cast
  rw [hc]
  ring

def L (p n : ℕ) (f : ℤ → V) (a : ℕ) (x : ℤ) : V :=
  ∑ j ∈ range (p^(n-a)), f (center p a x j)

lemma L_split {p n a c : ℕ} (hac : a ≤ c) (hcn : c ≤ n)
    (f : ℤ → V) (x : ℤ) :
    L p n f a x =
      ∑ i ∈ range (p^(c-a)), L p n f c (center p a x i) := by
  have hrad : p^(n-a) = p^(c-a)*p^(n-c) := by
    rw [← pow_add,show c-a+(n-c)=n-a by omega]
  unfold L
  rw [hrad,sum_radix]
  refine sum_congr rfl ?_
  intro i _
  refine sum_congr rfl ?_
  intro j _
  exact congrArg f (center_comp hac x i j)

end PrimePowerVM
end
end PPBlocks

section PPTransport
open Finset Polynomial
open scoped Classical
noncomputable section
namespace PrimePowerVM

lemma project_phase {p R d n l a c : ℕ} [Fact p.Prime]
    (hd : d < p) (hl₀ : 1 ≤ l) (hl : l ≤ d) (hR : d*n ≤ R)
    (ha : 1 ≤ a) (hac : a ≤ c) (hcn : c ≤ n)
    (x y : ℤ) (hne : (x : ZMod p) ≠ (y : ZMod p))
    (φ : PolynomialFamily d) (hφ : regular p φ) :
    ∃ ψ : PolynomialFamily l, regular p ψ ∧ ∃ τ : Freq p R l → Freq p R d,
    ∀ β, (∀ t : ℤ, block p a x t →
      phase n φ t (τ β) - phase n φ x (τ β) =
        phase (c-a) ψ ((t-x)/(p:ℤ)^a) β) ∧
      (∀ b : ℕ, l*c ≤ (d-l+1)*b → ∀ t : ℤ, block p b y t →
        phase n φ t (τ β) = phase n φ y (τ β)) := by
  obtain ⟨u,hu,hφ⟩ := hφ
  obtain ⟨U,v,hv,hUV⟩ := jet_projection hd hl₀ hl x y hne φ u hu hφ
  let G (j : Fin l) := comb φ (U j)
  have hex (j : Fin l) : ∃ H : Polynomial ℤ, taylor x (G j) =
      C ((G j).eval x) + C v * X^(j.val+1) + X^(l+1)*H := (hUV j).1
  choose H hH using hex
  let ψ : PolynomialFamily l := fun j => scalePoly p a l j.val v (H j)
  refine ⟨ψ, ⟨(v:ZMod p), hv, fun j => scale_mod ha j.isLt v (H j)⟩, delta n a c U, ?_⟩
  have hb (j : Fin l) : l*(c-a) + a*(j.val+1) ≤ l*c := by
    rw [Nat.mul_sub, mul_comm a (j.val+1)]
    have h1 := Nat.mul_le_mul_right a (show j.val+1 ≤ l by omega)
    have h2 := Nat.mul_le_mul_left l hac
    omega
  have hc : l*c ≤ d*n := Nat.mul_le_mul hl hcn
  intro β
  constructor
  · intro t ht
    let z := (t-x)/(p:ℤ)^a
    have htz : t = x+(p:ℤ)^a*z := by
      dsimp only [z]
      rw [Int.mul_ediv_cancel' ht]; ring
    have hs (j : Fin l) : (G j).eval t - (G j).eval x =
        (p:ℤ)^(a*(j.val+1)) * (ψ j).eval z := by
      conv_lhs => lhs; rw [htz]
      exact scale_eq j.isLt (hH j) z
    rw [delta_expand]
    conv_rhs => unfold phase; rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    change β j * ((p:RingP p R)^(R-d*n) * (p:RingP p R)^(d*n-l*(c-a)-a*(j.val+1))) *
        (((G j).eval t - (G j).eval x : ℤ) : RingP p R) = _
    have he : R-l*(c-a) = R-d*n + (d*n-l*(c-a)-a*(j.val+1)) + a*(j.val+1) := by
      have := hb j
      omega
    rw [hs, Int.cast_mul, Int.cast_pow, Int.cast_natCast, he, pow_add, pow_add]
    dsimp only [z]
    ring
  · intro b hbc t ht
    apply sub_eq_zero.mp
    rw [delta_expand]
    refine sum_eq_zero fun j _ => ?_
    obtain ⟨K,hK⟩ := (hUV j).2
    have hv := other_center (G:=G j) (b:=b) (p:=p) (l:=l) (d:=d) hK ht
    obtain ⟨q,hq⟩ := hv
    have hs : R ≤ R-d*n + (d*n-l*(c-a)-a*(j.val+1)) + b*(d-l+1) := by
      have := hb j
      rw [mul_comm b]
      omega
    have hz : (p:RingP p R)^(R-d*n + (d*n-l*(c-a)-a*(j.val+1)) + b*(d-l+1)) = 0 := by
      obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hs
      rw [hr, pow_add, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]
    rw [pow_add, pow_add] at hz
    change β j * ((p:RingP p R)^(R-d*n) * (p:RingP p R)^(d*n-l*(c-a)-a*(j.val+1))) *
        (((G j).eval t - (G j).eval y : ℤ) : RingP p R) = 0
    rw [hq, Int.cast_mul, Int.cast_pow, Int.cast_natCast, ← mul_assoc, mul_assoc (β j), hz,
      mul_zero, zero_mul]

end PrimePowerVM
end
end PPTransport

section PPModel
open Finset
open scoped Classical
noncomputable section
namespace PrimePowerVM

structure Packet (ι : Type) (d : ℕ) where
  φ : PolynomialFamily d
  t : ι → ℤ
  w : ι → ℂ

variable {p R n d l : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι]

def amp (n : ℕ) (D : Packet ι d) (a : ℕ) (x : ℤ) (α : Freq p R d) : ℂ :=
  ∑ i, if block p a x (D.t i) then
    D.w i * ZMod.stdAddChar (phase n D.φ (D.t i) α) else 0

def val (n : ℕ) (D : Packet ι d) (a : ℕ) (x : ℤ) (α : Freq p R d) : ℝ :=
  ‖amp n D a x α‖^2 / (p:ℝ)^(n-a)

lemma val_nonneg (n : ℕ) (D : Packet ι d) (a : ℕ) (x : ℤ) (α : Freq p R d) :
    0 ≤ val n D a x α := by unfold val; positivity

lemma amp_split (n : ℕ) (D : Packet ι d) {a c : ℕ} (hac : a ≤ c)
    (x : ℤ) (α : Freq p R d) :
    amp n D a x α =
      ∑ j ∈ range (p^(c-a)), amp n D c (center p a x j) α := by
  unfold amp
  exact block_sum (Fact.out : p.Prime).two_le hac x D.t _

lemma phase_unit (z : RingP p R) : ‖ZMod.stdAddChar z‖ = 1 := by
  change ‖(ZMod.toCircle z : ℂ)‖ = 1
  exact Circle.norm_coe _

def zoom (n : ℕ) (D : Packet ι d) (ψ : PolynomialFamily l) (α : Freq p R d)
    (a : ℕ) (x : ℤ) : Packet ι l where
  φ := ψ
  t i := (D.t i-x)/(p:ℤ)^a
  w i := if block p a x (D.t i)
    then D.w i * ZMod.stdAddChar (phase n D.φ (D.t i) α) else 0

lemma flat_phase (D : Packet ι d) (b : ℕ) (y : ℤ) (α δ : Freq p R d)
    (h : ∀ t : ℤ, block p b y t → phase n D.φ t δ = phase n D.φ y δ) :
    val n D b y (α+δ) = val n D b y α := by
  have he : amp n D b y (α+δ) = amp n D b y α * ZMod.stdAddChar (phase n D.φ y δ) := by
    unfold amp
    rw [sum_mul]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : block p b y (D.t i)
    · rw [if_pos hi, if_pos hi, phase_add, h _ hi, AddChar.map_add_eq_mul, mul_assoc]
    · simp [hi]
  unfold val
  rw [he, norm_mul, phase_unit, mul_one]

lemma zoom_norm (D : Packet ι d) (ψ : PolynomialFamily l) (a c : ℕ) (x : ℤ)
    (α δ : Freq p R d) (β : Freq p R l)
    (h : ∀ t : ℤ, block p a x t → phase n D.φ t δ - phase n D.φ x δ =
      phase (c-a) ψ ((t-x)/(p:ℤ)^a) β)
    (j : ℕ) (b : ℕ) (hab : a ≤ b) :
    ‖amp n D b (center p a x j) (α+δ)‖ =
      ‖amp (c-a) (zoom n D ψ α a x) (b-a) j β‖ := by
  have he : amp n D b (center p a x j) (α+δ) =
      amp (c-a) (zoom n D ψ α a x) (b-a) j β * ZMod.stdAddChar (phase n D.φ x δ) := by
    simp only [amp, zoom, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [block_center_iff (Fact.out : p.Prime).two_le hab]
    by_cases hi : block p a x (D.t i)
    · simp only [hi,true_and,ite_true,phase_add,sub_eq_iff_eq_add.mp (h _ hi),
        AddChar.map_add_eq_mul]
      split <;> simp [mul_assoc]
    · simp [hi]
  rw [he, norm_mul, phase_unit, mul_one]

lemma zoom_val (D : Packet ι d) (ψ : PolynomialFamily l) {a c : ℕ} (hac : a ≤ c) (hcn : c ≤ n)
    (x : ℤ) (α δ : Freq p R d) (β : Freq p R l)
    (h : ∀ t : ℤ, block p a x t → phase n D.φ t δ - phase n D.φ x δ =
      phase (c-a) ψ ((t-x)/(p:ℤ)^a) β)
    (j : ℕ) (b : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
    val n D b (center p a x j) (α+δ) =
      val (c-a) (zoom n D ψ α a x) (b-a) j β / (p:ℝ)^(n-c) := by
  unfold val
  rw [zoom_norm D ψ a c x α δ β h j b hab,
    show n-b = c-a-(b-a)+(n-c) by omega, pow_add]
  exact (div_div _ _ _).symm

def tri (d : ℕ) := d*(d+1)/2

def mass (p R n : ℕ) [Fact p.Prime] (D : Packet ι d) (a : ℕ) (x : ℤ) : ℝ :=
  L p n (fun y => ∑ α : Freq p R d, val n D n y α ^ tri d) a x / (p:ℝ)^(n-a)

def Linear (p d n : ℕ) [Fact p.Prime] (K : ℝ) : Prop :=
  ∀ (R : ℕ), d*n ≤ R → ∀ {ι : Type} [Fintype ι] (D : Packet ι d), regular p D.φ →
    (∑ α : Freq p R d, val n D 0 0 α ^ tri d) ≤ K * mass p R n D 0 0

end PrimePowerVM
end
end PPModel

section PPInterp
open Finset

noncomputable section
namespace PrimePowerVM



def hmono (d l : ℕ) (X Y : ℝ) : ℝ :=
  X ^ (tri l) * Y ^ (tri d - tri l)

lemma interp_tri_cast (n : ℕ) :
    (tri n : ℝ) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  apply (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).mpr
  have h : tri n * 2 = n * (n + 1) :=
    Nat.div_mul_cancel (Nat.two_dvd_mul_add_one n)
  exact_mod_cast h

lemma interp_tri_mono {a b : ℕ} (h : a ≤ b) :
    tri a ≤ tri b := by
  unfold tri
  exact Nat.div_le_div_right
    (Nat.mul_le_mul h (Nat.succ_le_succ h))

lemma hmono_indices {d l : ℕ} (hl₀ : 1 ≤ l) (hl : l < d) :
    tri l * (d - l + 1) =
      (tri d - tri (d - l)) + tri (l - 1) * (d - l) ∧
    (tri d - tri l) * (d - l + 1) =
      tri (d - l) + (tri d - tri (l - 1)) * (d - l) := by
  have ha := interp_tri_mono (show d - l ≤ d by omega)
  have hb := interp_tri_mono hl.le
  have hc := interp_tri_mono (show l - 1 ≤ d by omega)
  constructor <;>
    apply Nat.cast_injective (R := ℝ) <;>
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Nat.cast_sub ha, Nat.cast_sub hb, Nat.cast_sub hc,
      interp_tri_cast, Nat.cast_sub hl.le, Nat.cast_sub hl₀] <;>
    ring

lemma hmono_power {d l : ℕ} (hl₀ : 1 ≤ l) (hl : l < d)
    (X Y : ℝ) :
    hmono d l X Y ^ (d - l + 1) =
      hmono d (d - l) Y X * hmono d (l - 1) X Y ^ (d - l) := by
  obtain ⟨h₁, h₂⟩ := hmono_indices hl₀ hl
  unfold hmono
  rw [mul_pow, ← pow_mul, ← pow_mul, h₁, h₂,
      pow_add, pow_add, mul_pow, ← pow_mul, ← pow_mul]
  ring

private lemma interp_amgm {n : ℕ} (hn : 0 < n) {x y z : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : z ^ (n + 1) = x * y ^ n) :
    ((n : ℝ) + 1) * z ≤ x + (n : ℝ) * y := by
  rcases eq_or_lt_of_le hy with h0 | hy'
  · subst y
    rw [zero_pow hn.ne', mul_zero] at h
    have hz0 := eq_zero_of_pow_eq_zero h
    simpa [hz0] using hx
  have hB := pow_add_mul_le_add_pow (a := y) (b := z - y)
    hy (by linarith) (n + 1)
  rw [show y + (z - y) = z by ring, h, Nat.add_sub_cancel,
      Nat.cast_add, Nat.cast_one, pow_succ] at hB
  apply le_of_mul_le_mul_right _ (pow_pos hy' n)
  linarith only [hB]

lemma hmono_pointwise {d l : ℕ} (hl₀ : 1 ≤ l) (hl : l < d)
    {X Y P Q K : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hP : 0 < P) (hQ : 0 < Q) (hK : 0 < K)
    (hpow : K ^ (d - l + 1) = P * Q ^ (d - l)) :
    (((d - l : ℕ) : ℝ) + 1) * (hmono d l X Y / K) ≤
      hmono d (d - l) Y X / P +
      ((d - l : ℕ) : ℝ) * (hmono d (l - 1) X Y / Q) := by
  apply interp_amgm (n := d - l) (by omega)
  · unfold hmono
    positivity
  · unfold hmono
    positivity
  · unfold hmono
    positivity
  · rw [div_pow, hpow, hmono_power hl₀ hl,
        div_pow, div_mul_div_comm]

theorem hmono_interp {Ω : Type*} [Fintype Ω]
    {d l : ℕ} (hl₀ : 1 ≤ l) (hl : l < d)
    (X Y : Ω → ℝ) (hX : ∀ ω, 0 ≤ X ω) (hY : ∀ ω, 0 ≤ Y ω)
    {A B P Q K : ℝ}
    (hP : 0 < P) (hQ : 0 < Q) (hK : 0 < K)
    (hpow : K ^ (d - l + 1) = P * Q ^ (d - l))
    (h₁ : (∑ ω, hmono d (d - l) (Y ω) (X ω)) ≤
      P * (((tri d - tri (d - l) : ℕ) : ℝ) * A +
           (tri (d - l) : ℝ) * B))
    (h₂ : (∑ ω, hmono d (l - 1) (X ω) (Y ω)) ≤
      Q * ((tri (l - 1) : ℝ) * A +
           ((tri d - tri (l - 1) : ℕ) : ℝ) * B)) :
    (∑ ω, hmono d l (X ω) (Y ω)) ≤
      K * ((tri l : ℝ) * A + ((tri d - tri l : ℕ) : ℝ) * B) := by
  classical
  have h₁' : (∑ ω, hmono d (d - l) (Y ω) (X ω)) / P ≤
      ((tri d - tri (d - l) : ℕ) : ℝ) * A +
      (tri (d - l) : ℝ) * B := by
    apply (div_le_iff₀ hP).mpr
    rw [mul_comm _ P]
    exact h₁
  have h₂' : (∑ ω, hmono d (l - 1) (X ω) (Y ω)) / Q ≤
      (tri (l - 1) : ℝ) * A +
      ((tri d - tri (l - 1) : ℕ) : ℝ) * B := by
    apply (div_le_iff₀ hQ).mpr
    rw [mul_comm _ Q]
    exact h₂
  obtain ⟨hi₁, hi₂⟩ := hmono_indices hl₀ hl
  have hr₁ := congrArg (fun t : ℕ => (t : ℝ)) hi₁
  have hr₂ := congrArg (fun t : ℕ => (t : ℝ)) hi₂
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hr₁ hr₂
  rw [mul_comm K]
  apply (div_le_iff₀ hK).mp
  apply le_of_mul_le_mul_left _
    (show 0 < ((d - l : ℕ) : ℝ) + 1 by positivity)
  calc
    (((d - l : ℕ) : ℝ) + 1) *
        ((∑ ω, hmono d l (X ω) (Y ω)) / K)
        ≤ (∑ ω, hmono d (d - l) (Y ω) (X ω)) / P +
          ((d - l : ℕ) : ℝ) *
            ((∑ ω, hmono d (l - 1) (X ω) (Y ω)) / Q) := by
      rw [Finset.sum_div, Finset.sum_div, Finset.sum_div,
          Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro ω _
      exact hmono_pointwise hl₀ hl (hX ω) (hY ω) hP hQ hK hpow
    _ ≤ (((tri d - tri (d - l) : ℕ) : ℝ) * A +
           (tri (d - l) : ℝ) * B) +
          ((d - l : ℕ) : ℝ) *
            ((tri (l - 1) : ℝ) * A +
             ((tri d - tri (l - 1) : ℕ) : ℝ) * B) :=
      by exact add_le_add h₁' (mul_le_mul_of_nonneg_left h₂' (by positivity))
    _ = (((d - l : ℕ) : ℝ) + 1) *
          ((tri l : ℝ) * A + ((tri d - tri l : ℕ) : ℝ) * B) := by
      linear_combination (-A) * hr₁ - B * hr₂

end PrimePowerVM
end
end PPInterp

section PPRefine
open Finset
open scoped Classical
noncomputable section
namespace PrimePowerVM

variable {p R n d l a b c : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι]

lemma shift_sums {A B : Type} [Fintype A] [Fintype B] [Nonempty B] [AddGroup A]
    (τ : B → A) (f g : A → ℝ)
    (h : ∀ α, (∑ β, f (α+τ β)) ≤ ∑ β, g (α+τ β)) :
    (∑ α, f α) ≤ ∑ α, g α := by
  have he (v : A → ℝ) : ∑ α, ∑ β, v (α+τ β) = (Fintype.card B:ℝ) * ∑ α, v α := by
    rw [sum_comm]
    have hi (β : B) : ∑ α, v (α+τ β) = ∑ α, v α :=
      Equiv.sum_comp (Equiv.addRight (τ β)) v
    simp_rw [hi]
    simp
  have hh := sum_le_sum (s:=univ) (fun α _ => h α)
  rw [he,he] at hh
  exact le_of_mul_le_mul_left hh (by exact_mod_cast Fintype.card_pos)

lemma zoom_average {K : ℝ} (hlin : Linear p l (c-a) K)
    (hR : l*(c-a) ≤ R) (hac : a ≤ c) (hcn : c ≤ n)
    (D : Packet ι d) (ψ : PolynomialFamily l) (hψ : regular p ψ) (x : ℤ)
    (α : Freq p R d) (τ : Freq p R l → Freq p R d)
    (h : ∀ β t, block p a x t → phase n D.φ t (τ β) - phase n D.φ x (τ β) =
      phase (c-a) ψ ((t-x)/(p:ℤ)^a) β) :
    (∑ β, val n D a x (α+τ β) ^ tri l) ≤
     K * ((∑ j ∈ range (p^(c-a)), ∑ β,
       val n D c (center p a x j) (α+τ β) ^ tri l) / (p:ℝ)^(c-a)) := by
  let B := zoom n D ψ α a x
  have hroot (β : Freq p R l) :
      val n D a x (α+τ β) = val (c-a) B 0 0 β / (p:ℝ)^(n-c) := by
    simpa only [B,center,Nat.cast_zero,mul_zero,add_zero,Nat.sub_self]
      using zoom_val D ψ hac hcn x α (τ β) β (h β) 0 a le_rfl hac
  have hchild (j : ℕ) (β : Freq p R l) :
      val n D c (center p a x j) (α+τ β) =
        val (c-a) B (c-a) (j:ℤ) β / (p:ℝ)^(n-c) :=
    zoom_val D ψ hac hcn x α (τ β) β (h β) j c hac le_rfl
  have hl := hlin R hR B hψ
  simp only [mass,L,center,pow_zero,one_mul,zero_add,Nat.sub_zero] at hl
  simp only [hroot,hchild,div_pow, ← sum_div]
  exact (div_le_div_of_nonneg_right hl (by positivity : 0 ≤ ((p:ℝ)^(n-c))^tri l)).trans_eq
    (by ring)

lemma lift_bound {K : ℝ} (hlin : Linear p l (c-a) K) (hd : d < p)
    (hl₀ : 1 ≤ l) (hl : l ≤ d) (hR : d*n ≤ R)
    (ha : 1 ≤ a) (hac : a ≤ c) (hcn : c ≤ n) (hbc : l*c ≤ (d-l+1)*b)
    (x y : ℤ) (hne : (x : ZMod p) ≠ (y : ZMod p))
    (D : Packet ι d) (hD : regular p D.φ)
    (F : Freq p R d → ℝ) (hf : ∀ α, 0 ≤ F α)
    (hinv : ∀ δ : Freq p R d, (∀ t : ℤ, block p b y t →
      phase n D.φ t δ = phase n D.φ y δ) → ∀ α, F (α+δ) = F α) :
    (∑ α, val n D a x α ^ tri l * F α) ≤ K *
      ((∑ j ∈ range (p^(c-a)), ∑ α, val n D c (center p a x j) α ^ tri l * F α)
      / (p:ℝ)^(c-a)) := by
  obtain ⟨ψ,hψ,τ,hτ⟩ := project_phase hd hl₀ hl hR ha hac hcn x y hne D.φ hD
  have hR' : l*(c-a) ≤ R := (Nat.mul_le_mul hl (by omega : c-a ≤ n)).trans hR
  let G (j : ℕ) (α : Freq p R d) := val n D c (center p a x j) α ^ tri l
  let g (α : Freq p R d) := K * ((∑ j ∈ range (p^(c-a)), G j α * F α) / (p:ℝ)^(c-a))
  have he : ∑ α, g α = K * ((∑ j ∈ range (p^(c-a)), ∑ α, G j α * F α) / (p:ℝ)^(c-a)) := by
    unfold g
    rw [← mul_sum, ← sum_div, sum_comm]
  refine le_trans ?_ he.le
  apply shift_sums τ
  intro α
  have hi (β : Freq p R l) : F (α+τ β) = F α :=
    hinv (τ β) ((hτ β).2 b hbc) α
  have hh := zoom_average hlin hR' hac hcn D ψ hψ x α τ (fun β => (hτ β).1)
  simp only [g,hi, ← sum_mul, ← mul_sum, ← sum_div]
  refine (mul_le_mul_of_nonneg_right hh (hf α)).trans_eq ?_
  unfold G
  rw [sum_comm (s:=range _)]
  ring

lemma local_linear {K : ℝ} (hlin : Linear p d (n-a) K)
    (hd : d < p) (hd₀ : 1 ≤ d) (hR : d*n ≤ R) (ha : 1 ≤ a) (han : a ≤ n)
    (D : Packet ι d) (hD : regular p D.φ) (x : ℤ) :
    (∑ α : Freq p R d, val n D a x α ^ tri d) ≤ K * mass p R n D a x := by
  have hne : (x : ZMod p) ≠ ((x+1:ℤ) : ZMod p) := by simp
  have he := lift_bound hlin hd hd₀ le_rfl hR ha han le_rfl
    (b:=d*n) (by simp) x (x+1) hne D hD (fun _ => 1) (by simp) (by simp)
  simpa only [mass,L,mul_one] using he

end PrimePowerVM
end
end PPRefine

section PPBill
open Finset
open scoped Classical
noncomputable section
namespace PrimePowerVM

variable {p R n d l a b c : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι]

def bill (d l : ℕ) (A B : ℝ) := (tri l:ℝ)*A + ((tri d-tri l:ℕ):ℝ)*B

def bil (p R n l : ℕ) [Fact p.Prime] (D : Packet ι d) (a b : ℕ) (x y : ℤ) : ℝ :=
  ∑ α : Freq p R d, hmono d l (val n D a x α) (val n D b y α)

def Mixed (p d n l a b : ℕ) [Fact p.Prime] (K : ℝ) : Prop :=
  ∀ (R : ℕ), d*n ≤ R → ∀ {ι : Type} [Fintype ι] (D : Packet ι d), regular p D.φ →
    ∀ x y : ℤ, (x:ZMod p) ≠ (y:ZMod p) →
    bil p R n l D a b x y ≤ K * bill d l (mass p R n D a x) (mass p R n D b y)

lemma mass_nonneg (p R n : ℕ) [Fact p.Prime] (D : Packet ι d) (a : ℕ) (x : ℤ) :
    0 ≤ mass p R n D a x :=
  div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    pow_nonneg (val_nonneg _ _ _ _ _) _) (by positivity)

lemma mass_mean (p R : ℕ) [Fact p.Prime] (D : Packet ι d) (x : ℤ) (hac : a ≤ c) (hcn : c ≤ n) :
    (∑ j ∈ range (p^(c-a)), mass p R n D c (center p a x j)) / (p:ℝ)^(c-a) =
      mass p R n D a x := by
  unfold mass
  rw [← sum_div,div_div,← L_split hac hcn,← pow_add, show n-c+(c-a)=n-a by omega]

lemma mass_bill (p R : ℕ) [Fact p.Prime] (D : Packet ι d) (x : ℤ) (B : ℝ) (l : ℕ)
    (hac : a ≤ c) (hcn : c ≤ n) :
    (∑ j ∈ range (p^(c-a)), bill d l (mass p R n D c (center p a x j)) B)
      / (p:ℝ)^(c-a) = bill d l (mass p R n D a x) B := by
  have hp := (Fact.out : p.Prime).pos
  unfold bill
  rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul,
    Nat.cast_pow, add_div, mul_div_assoc, mass_mean p R D x hac hcn, mul_div_cancel_left₀ _ (by positivity)]

lemma lift_mixed {K T : ℝ} (hd : d < p) (hl₀ : 1 ≤ l) (hl : l ≤ d)
    (ha : 1 ≤ a) (hac : a ≤ c) (hcn : c ≤ n) (hbc : l*c ≤ (d-l+1)*b)
    (hT : 0 ≤ T) (hlin : Linear p l (c-a) T) (hmix : Mixed p d n l c b K) :
    Mixed p d n l a b (T*K) := by
  intro R hR ι inst D hD x y hxy
  have h := lift_bound hlin hd hl₀ hl hR ha hac hcn hbc x y hxy D hD
    (fun α => val n D b y α ^ (tri d-tri l))
    (fun α => pow_nonneg (val_nonneg _ _ _ _ _) _)
    (fun δ he α => by rw [flat_phase D b y α δ he])
  refine h.trans ?_
  have hout (j : ℕ) : (center p a x j : ZMod p) ≠ (y : ZMod p) := by
    simpa [center,zero_pow (show a ≠ 0 by omega)] using hxy
  have hh := sum_le_sum (s:=range (p^(c-a))) (fun j _ =>
    hmix R hR D hD _ y (hout j))
  rw [← mul_sum] at hh
  refine (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hh (by positivity : 0 ≤ (p:ℝ)^(c-a))) hT).trans_eq ?_
  rw [mul_div_assoc, mass_bill p R D x _ l hac hcn, mul_assoc]

lemma mixed_mono {K T : ℝ} (h : Mixed p d n l a b K) (hk : K ≤ T) :
    Mixed p d n l a b T := by
  intro R hR ι inst D hD x y hxy
  refine (h R hR D hD x y hxy).trans (mul_le_mul_of_nonneg_right hk ?_)
  unfold bill
  exact add_nonneg (mul_nonneg (by positivity) (mass_nonneg _ _ _ _ _ _))
    (mul_nonneg (by positivity) (mass_nonneg _ _ _ _ _ _))

lemma mixed_combine {P Q K : ℝ} (hl₀ : 1 ≤ l) (hl : l < d)
    (hP : 0 < P) (hQ : 0 < Q) (hK : 0 < K)
    (hpow : K ^ (d-l+1) = P * Q ^ (d-l))
    (h₁ : Mixed p d n (d-l) b a P) (h₂ : Mixed p d n (l-1) a b Q) :
    Mixed p d n l a b K := by
  intro R hR ι inst D hD x y hxy
  apply hmono_interp hl₀ hl (val n D a x) (val n D b y)
    (val_nonneg _ _ _ _) (val_nonneg _ _ _ _) hP hQ hK hpow
  · simpa only [bil,bill,add_comm] using h₁ R hR D hD y x hxy.symm
  · exact h₂ R hR D hD x y hxy

end PrimePowerVM
end
end PPBill

section PPGain
open Finset

namespace PrimePowerVM

noncomputable def gain (d : ℕ) (e : ℝ) : ℕ → ℕ → ℝ
  | 0, l => if l = 0 then e else 0
  | r+1, l =>
      if l = 0 then e
      else gain d e r (d-l) / (l : ℝ)
        + ((d-l : ℕ) : ℝ) / (((d-l : ℕ) : ℝ) + 1) *
            gain d e r (l-1)
        - e / (2*d)

private lemma gain_at_zero (d r : ℕ) (e : ℝ) :
    gain d e r 0 = e := by
  cases r <;> simp [gain]

private lemma gain_sum_step (n r : ℕ) (e : ℝ) :
    (∑ i ∈ range n, gain (n+1) e (r+1) (i+1)) =
      (∑ i ∈ range n, gain (n+1) e r (i+1)) +
        (n : ℝ) * (e / (2 * ((n : ℝ) + 1))) := by
  let F : ℕ → ℝ := gain (n+1) e r
  let U : ℕ → ℝ := fun i =>
    F (n-i) / ((i : ℝ) + 1)
  let V : ℕ → ℝ := fun i =>
    ((n-i : ℕ) : ℝ) / (((n-i : ℕ) : ℝ) + 1) * F i

  have hflip :
      (∑ i ∈ range n, U i) =
        ∑ i ∈ range n, (F (i+1) - V (i+1)) := by
    rw [← Finset.sum_range_reflect U n]
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    have he₁ : n - (n - 1 - i) = i + 1 := by omega
    have he₂ : n - 1 - i = n - (i + 1) := by omega
    dsimp only [U, V]
    rw [he₁, he₂]
    have hden : 0 < ((n - (i+1) : ℕ) : ℝ) + 1 := by
      positivity
    field_simp <;> ring

  have hv₀ : V 0 = (n : ℝ) / ((n : ℝ) + 1) * e := by
    simp [V, F, gain_at_zero]
  have hvn : V n = 0 := by
    simp [V]
  have htel := Finset.sum_range_sub' V n
  rw [Finset.sum_sub_distrib, hv₀, hvn] at htel
  have hc :
      (n : ℝ) / ((n : ℝ) + 1) * e =
        2 * (n : ℝ) * (e / (2 * ((n : ℝ) + 1))) := by
    have hn : 0 < (n : ℝ) + 1 := by positivity
    field_simp <;> ring
  rw [hc] at htel

  calc
    _ = ∑ i ∈ range n,
        (U i + V i - e / (2 * ((n : ℝ) + 1))) := by
      apply sum_congr rfl
      intro i hi
      simp [gain, U, V, F, Nat.succ_sub_succ_eq_sub]
    _ = (∑ i ∈ range n, F (i+1)) +
          (n : ℝ) * (e / (2 * ((n : ℝ) + 1))) := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
        hflip, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      linarith only [htel]
    _ = _ := rfl

lemma gain_sum (n r : ℕ) (e : ℝ) :
    (∑ i ∈ range n, gain (n+1) e r (i+1)) =
      (n : ℝ) * ((r : ℝ) * (e / (2 * ((n : ℝ) + 1)))) := by
  induction r with
  | zero =>
    simp [gain]
  | succ r ih =>
    rw [gain_sum_step, ih, Nat.cast_succ]
    ring

theorem gain_large {d : ℕ} (hd : 2 ≤ d)
    {e : ℝ} (he : 0 < e) (T : ℝ) :
    ∃ r l, 1 ≤ l ∧ l < d ∧ T < gain d e r l := by
  cases d with
  | zero => omega
  | succ n =>
    have hn : 0 < n := by omega
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have hstep : 0 < e / (2 * ((n : ℝ) + 1)) := by
      positivity
    obtain ⟨r, hr⟩ :=
      exists_nat_gt (T / (e / (2 * ((n : ℝ) + 1))))
    have hr' : T < (r : ℝ) * (e / (2 * ((n : ℝ) + 1))) :=
      (div_lt_iff₀ hstep).mp hr
    have hsum :
        (n : ℝ) * T < ∑ i ∈ range n, gain (n+1) e r (i+1) := by
      rw [gain_sum]
      exact mul_lt_mul_of_pos_left hr' hn'
    by_contra h
    have hub :
        (∑ i ∈ range n, gain (n+1) e r (i+1)) ≤ (n : ℝ) * T := by
      calc
        _ ≤ ∑ _i ∈ range n, T := by
          apply sum_le_sum
          intro i hi
          have hi' := mem_range.mp hi
          exact le_of_not_gt fun ht =>
            h ⟨r, i+1, by omega, by omega, ht⟩
        _ = _ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact (not_lt_of_ge hub) hsum

end PrimePowerVM
end PPGain

section PPStart
open Finset
open scoped Classical
noncomputable section
namespace PrimePowerVM

variable {p R n d l a b c : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι]

lemma tri_strict : StrictMono tri := by
  apply strictMono_nat_of_lt_succ
  intro i
  apply Nat.cast_lt (α:=ℝ) |>.mp
  rw [interp_tri_cast,interp_tri_cast,Nat.cast_succ]
  nlinarith [Nat.cast_nonneg (α:=ℝ) i]

lemma tri_pos (h : 1 ≤ l) : 1 ≤ tri l :=
  interp_tri_mono h

lemma mixed_start {K : ℝ} (hd : d < p) (hl₀ : 1 ≤ l) (hl : l < d)
    (ha : 1 ≤ a) (han : a ≤ n) (hb : 1 ≤ b) (hbn : b ≤ n)
    (hK : 0 ≤ K) (h₁ : Linear p d (n-a) K) (h₂ : Linear p d (n-b) K) :
    Mixed p d n l a b K := by
  have hd1 := hl₀.trans hl.le
  have hs := interp_tri_mono hl.le
  intro R hR ι inst D hD x y _
  have hpt (α : Freq p R d) :
      hmono d l (val n D a x α) (val n D b y α) ≤
      val n D a x α ^ tri d + val n D b y α ^ tri d := by
    let X := val n D a x α
    let Y := val n D b y α
    have hx : 0 ≤ X := val_nonneg _ _ _ _ _
    have hy : 0 ≤ Y := val_nonneg _ _ _ _ _
    change X^tri l * Y^(tri d-tri l) ≤ X^tri d + Y^tri d
    rcases le_total X Y with h | h
    · apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx h _) (pow_nonneg hy _))
      rw [← pow_add, Nat.add_sub_of_le hs]
      exact le_add_of_nonneg_left (by positivity)
    · apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy h _) (pow_nonneg hx _))
      rw [← pow_add, Nat.add_sub_of_le hs]
      exact le_add_of_nonneg_right (by positivity)
  refine (sum_le_sum (s:=univ) (fun α _ => hpt α)).trans ?_
  rw [sum_add_distrib]
  refine (add_le_add (local_linear h₁ hd hd1 hR ha han D hD x)
    (local_linear h₂ hd hd1 hR hb hbn D hD y)).trans ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ hK
  exact add_le_add
    (le_mul_of_one_le_left (mass_nonneg _ _ _ _ _ _) (by exact_mod_cast tri_pos hl₀))
    (le_mul_of_one_le_left (mass_nonneg _ _ _ _ _ _) (by
      exact_mod_cast Nat.sub_pos_of_lt (tri_strict hl)))

lemma mixed_zero {K : ℝ} (hd : d < p) (hd₀ : 1 ≤ d)
    (hb : 1 ≤ b) (hbn : b ≤ n) (hK : 0 ≤ K)
    (h₂ : Linear p d (n-b) K) : Mixed p d n 0 a b K := by
  intro R hR ι inst D hD x y _
  have hz : tri 0 = 0 := rfl
  simp only [bil,hmono,bill,hz,pow_zero,one_mul,tsub_zero,Nat.cast_zero,zero_mul,zero_add]
  exact (local_linear h₂ hd hd₀ hR hb hbn D hD y).trans
    (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (mass_nonneg _ _ _ _ _ _) (by exact_mod_cast tri_pos hd₀)) hK)

def charge (p d : ℕ) (e C : ℝ) (n r l b : ℕ) :=
  C * (p:ℝ)^(e*n - gain d e r l * b)

def fee (p d : ℕ) (e : ℝ) (b : ℕ) := (p:ℝ)^(e/(2*d)*b)

lemma charge_pos (d : ℕ) (e : ℝ) {C : ℝ} (hC : 0<C) (n r l b : ℕ) :
    0 < charge p d e C n r l b := by
  have := (Fact.out : p.Prime).pos
  unfold charge
  positivity

lemma fee_pos (d : ℕ) (e : ℝ) (b : ℕ) : 0 < fee p d e b := by
  have := (Fact.out : p.Prime).pos
  unfold fee
  positivity

lemma charge_step (n r : ℕ) (e C : ℝ)
    (hl₀ : 1 ≤ l) (hl : l < d) (ha : l*a = (d-l+1)*b) :
    charge p d e C n (r+1) l b ^ (d-l+1) =
      (fee p d e b * charge p d e C n r (d-l) a) *
        (fee p d e b * charge p d e C n r (l-1) b)^(d-l) := by
  have hp : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have he : (l:ℝ)*a = (((d-l:ℕ):ℝ)+1)*b := by exact_mod_cast ha
  have h₀ : 0 < (l:ℝ) := by positivity
  have h₁ : 0 < ((d-l:ℕ):ℝ)+1 := by positivity
  have hu : (gain d e r (d-l) / l) * b * (((d-l:ℕ):ℝ)+1) =
      gain d e r (d-l) * a := by
    field_simp
    linear_combination (gain d e r (d-l)) * (-he)
  have hv : ((d-l:ℕ):ℝ) / (((d-l:ℕ):ℝ)+1) * gain d e r (l-1) * b *
      (((d-l:ℕ):ℝ)+1) = ((d-l:ℕ):ℝ) * gain d e r (l-1) * b := by field_simp
  have hx : (e*n-gain d e (r+1) l*b)*((d-l+1:ℕ):ℝ) =
      (e/(2*d)*b + (e*n-gain d e r (d-l)*a)) +
      (e/(2*d)*b + (e*n-gain d e r (l-1)*b))*((d-l:ℕ):ℝ) := by
    rw [gain, if_neg (show l≠0 by omega), Nat.cast_add, Nat.cast_one]
    linear_combination -hu - hv
  unfold charge fee
  rw [mul_pow, ← Real.rpow_mul_natCast hp.le, hx,
    Real.rpow_add hp, Real.rpow_mul_natCast hp.le, Real.rpow_add hp, Real.rpow_add hp,
    pow_succ C]
  ring

end PrimePowerVM
end
end PPStart

section PPPairSum
open Finset
open scoped Classical

noncomputable section
namespace PrimePowerVM

variable {p R n d l : ℕ} [Fact p.Prime]
  {ι : Type} [Fintype ι]

lemma mixed_root_sum {K : ℝ}
    (hn : 1 ≤ n) (_hl₀ : 1 ≤ l) (hl : l < d)
    (hK : 0 ≤ K) (hM : Mixed p d n l 1 1 K)
    (hR : d * n ≤ R) (D : Packet ι d) (hD : regular p D.φ) :
    (∑ i ∈ range p, ∑ j ∈ range p,
      if i ≠ j then bil p R n l D 1 1 i j else 0) ≤
      K * ((p : ℝ) * p * tri d * mass p R n D 0 0) := by
  let m (i : ℕ) := mass p R n D 1 (i : ℤ)
  let m₀ := mass p R n D 0 0
  have hp : (0 : ℝ) < p := by
    exact_mod_cast (Fact.out : p.Prime).pos
  have hm (i : ℕ) : 0 ≤ m i :=
    mass_nonneg p R n D 1 i
  have hsum : (∑ i ∈ range p, m i) = m₀ * (p : ℝ) := by
    have h := mass_mean (a := 0) (c := 1) (n := n)
      p R D 0 (by omega) hn
    have h' : (∑ i ∈ range p, m i) / (p : ℝ) = m₀ := by
      simpa only [m, m₀, center, Nat.sub_zero, pow_zero, pow_one,
        one_mul, zero_add] using h
    exact (div_eq_iff hp.ne').mp h'
  have hrow (i : ℕ) :
      (∑ j ∈ range p, bill d l (m i) (m j)) =
        (p : ℝ) * ((tri l : ℝ) * m i) +
        ((tri d - tri l : ℕ) : ℝ) * (m₀ * p) := by
    unfold bill
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
      ← mul_sum, hsum]
  have hbill :
      (∑ i ∈ range p, ∑ j ∈ range p, bill d l (m i) (m j)) =
        (p : ℝ) * p * tri d * m₀ := by
    simp_rw [hrow]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, hsum,
      sum_const, card_range, nsmul_eq_mul,
      Nat.cast_sub (interp_tri_mono hl.le)]
    ring
  calc
    (∑ i ∈ range p, ∑ j ∈ range p,
        if i ≠ j then bil p R n l D 1 1 i j else 0)
        ≤ ∑ i ∈ range p, ∑ j ∈ range p,
            K * bill d l (m i) (m j) := by
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro j hj
      by_cases hij : i ≠ j
      · rw [if_pos hij]
        apply hM R hR D hD (i : ℤ) (j : ℤ)
        intro he
        rw [Int.cast_natCast, Int.cast_natCast] at he
        have hv := congrArg (fun z : ZMod p => z.val) he
        change (i : ZMod p).val = (j : ZMod p).val at hv
        rw [ZMod.val_natCast_of_lt (mem_range.mp hi),
            ZMod.val_natCast_of_lt (mem_range.mp hj)] at hv
        exact hij hv
      · rw [if_neg hij]
        apply mul_nonneg hK
        unfold bill
        exact add_nonneg
          (mul_nonneg (Nat.cast_nonneg _) (hm i))
          (mul_nonneg (Nat.cast_nonneg _) (hm j))
    _ = K * ((p : ℝ) * p * tri d * m₀) := by
      rw [← hbill, mul_sum]
      apply sum_congr rfl
      intro i _
      rw [mul_sum]

end PrimePowerVM
end
end PPPairSum

section PPMoment
open Finset MeasureTheory
open scoped BigOperators ComplexConjugate Classical

noncomputable section

namespace PrimePowerMoment

abbrev Vec (A : Finset ℕ) (s : ℕ) := Fin s → ↥A

def score (A : Finset ℕ) (k s : ℕ) (x : Vec A s) : ℕ :=
  ∑ i, (x i : ℕ)^k

def solutions (A : Finset ℕ) (k s : ℕ) :
    Finset (Vec A s × Vec A s) :=
  univ.filter fun z => score A k s z.1 = score A k s z.2

def wave (m : ℤ) (t : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * (m : ℝ) * t : ℝ) : ℂ) * Complex.I)

def powerSum (A : Finset ℕ) (k : ℕ) (t : ℝ) : ℂ :=
  ∑ m ∈ A.image (fun n => -((n^k : ℕ) : ℤ)), wave m t

lemma wave_continuous (m : ℤ) : Continuous (wave m) := by
  unfold wave
  fun_prop

lemma wave_orth (m : ℤ) :
    intervalIntegral (wave m) (0 : ℝ) 1 volume =
      if m = 0 then (1 : ℂ) else 0 := by
  by_cases hm : m = 0
  · subst m
    rw [show wave 0 = fun _ => 1 by ext t; simp [wave]]
    simp
  · have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm
    have hpi : (Real.pi : ℂ) ≠ 0 := by
      simpa only [Ne, Complex.ofReal_eq_zero] using Real.pi_ne_zero
    have hc : (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero hmc
        (mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero)
    have he (t : ℝ) :
        wave m t =
          Complex.exp (((m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) * t) := by
      unfold wave
      congr 1
      push_cast
      ring
    have hi :
        intervalIntegral (wave m) (0 : ℝ) 1 volume =
          ∫ t in (0 : ℝ)..1,
            Complex.exp (((m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) * t) :=
      intervalIntegral.integral_congr fun t _ => he t
    rw [hi, integral_exp_mul_complex hc]
    simp [hm, Complex.exp_int_mul_two_pi_mul_I]

lemma neg_wave_prod {ι : Type*}
    (T : Finset ι) (n : ι → ℕ) (t : ℝ) :
    (∏ i ∈ T, wave (-(n i : ℤ)) t) =
      wave (-((∑ i ∈ T, n i : ℕ) : ℤ)) t := by
  induction T using Finset.induction_on with
  | empty => simp [wave]
  | @insert i T hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih]
    unfold wave
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring

lemma wave_pair (a b : ℕ) (t : ℝ) :
    wave (-(a : ℤ)) t * conj (wave (-(b : ℤ)) t) =
      wave ((b : ℤ) - (a : ℤ)) t := by
  unfold wave
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

lemma powerSum_pow (A : Finset ℕ) (k s : ℕ) (hk : 1 ≤ k) (t : ℝ) :
    powerSum A k t ^ s =
      ∑ x : Vec A s, wave (-(score A k s x : ℤ)) t := by
  have hinj : Function.Injective (fun n : ℕ => -((n^k : ℕ) : ℤ)) := by
    intro a b hab
    change -((a^k : ℕ) : ℤ) = -((b^k : ℕ) : ℤ) at hab
    exact Nat.pow_left_injective (show k ≠ 0 by omega)
      (Int.ofNat_inj.mp (neg_inj.mp hab))
  have he :
      powerSum A k t =
        ∑ a : ↥A, wave (-(((a : ℕ)^k : ℕ) : ℤ)) t := by
    unfold powerSum
    rw [Finset.sum_image hinj.injOn]
    exact (Finset.sum_coe_sort A
      (fun n : ℕ => wave (-((n^k : ℕ) : ℤ)) t)).symm
  rw [he, Fintype.sum_pow]
  refine Finset.sum_congr rfl fun x _ => ?_
  exact neg_wave_prod univ (fun i : Fin s => (x i : ℕ)^k) t

lemma square_point {ι : Type*} [Fintype ι]
    (m : ι → ℕ) (t : ℝ) :
    ((‖∑ i, wave (-(m i : ℤ)) t‖^2 : ℝ) : ℂ) =
      ∑ z : ι × ι, wave ((m z.2 : ℤ) - (m z.1 : ℤ)) t := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum,
    Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  exact wave_pair (m i) (m j) t

lemma ofReal_cancel {x y : ℝ} (h : (x : ℂ) = (y : ℂ)) :
    x = y := by
  simpa only [Complex.ofReal_re] using congrArg Complex.re h

lemma square_integral_eq {ι : Type*} [Fintype ι] (m : ι → ℕ) :
    intervalIntegral
      (fun t : ℝ => ‖∑ i, wave (-(m i : ℤ)) t‖^2)
      (0 : ℝ) 1 volume =
    (((univ : Finset (ι × ι)).filter
      (fun z => m z.1 = m z.2)).card : ℝ) := by
  let d : ι × ι → ℤ := fun z => (m z.2 : ℤ) - (m z.1 : ℤ)
  have hi : ∀ z ∈ (univ : Finset (ι × ι)),
      IntervalIntegrable (wave (d z)) volume (0 : ℝ) 1 :=
    fun z _ => (wave_continuous (d z)).intervalIntegrable 0 1
  have hterm (z : ι × ι) :
      intervalIntegral (wave (d z)) (0 : ℝ) 1 volume =
        if m z.1 = m z.2 then (1 : ℂ) else 0 := by
    rw [wave_orth]
    have hd : d z = 0 ↔ m z.1 = m z.2 := by
      unfold d
      omega
    simp only [hd]
  apply ofReal_cancel
  rw [← intervalIntegral.integral_ofReal, Complex.ofReal_natCast]
  calc
    _ = intervalIntegral
          (fun t : ℝ => ∑ z : ι × ι, wave (d z) t)
          (0 : ℝ) 1 volume := by
      exact intervalIntegral.integral_congr fun t _ => square_point m t
    _ = ∑ z : ι × ι,
          intervalIntegral (wave (d z)) (0 : ℝ) 1 volume := by
      exact intervalIntegral.integral_finsetSum
        (f := fun z => wave (d z)) hi
    _ = _ := by
      simp_rw [hterm]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

theorem powerMoment_eq (A : Finset ℕ) (k s : ℕ) (hk : 1 ≤ k) :
    intervalIntegral
      (fun α : ℝ =>
        ‖Finset.sum (A.image (fun x => -((x^k : ℕ) : ℤ)))
          (fun m => Complex.exp
            (((2 * Real.pi * (m : ℝ) * α : ℝ) : ℂ) * Complex.I))‖ ^ (2*s))
      (0 : ℝ) 1 MeasureTheory.volume =
      ((solutions A k s).card : ℝ) := by
  change intervalIntegral
    (fun α : ℝ => ‖powerSum A k α‖ ^ (2*s))
    (0 : ℝ) 1 volume = _
  calc
    _ = intervalIntegral
          (fun α : ℝ =>
            ‖∑ x : Vec A s, wave (-(score A k s x : ℤ)) α‖^2)
          (0 : ℝ) 1 volume := by
      refine intervalIntegral.integral_congr fun α _ => ?_
      rw [Nat.mul_comm 2 s, pow_mul, ← norm_pow,
        powerSum_pow A k s hk α]
    _ = _ := square_integral_eq (score A k s)

end PrimePowerMoment
end
end PPMoment

section PPCollisions
open Finset
open scoped Classical

noncomputable section

namespace PrimePowerMoment

def vectorScore (A : Finset ℕ) (k s : ℕ)
    (x : Vec A s) (i : Fin k) : ℕ :=
  score A (i.val+1) s x

def fullSolutions (A : Finset ℕ) (k s : ℕ) :
    Finset (Vec A s × Vec A s) :=
  univ.filter fun z =>
    vectorScore A k s z.1 = vectorScore A k s z.2

private lemma collision_count {X Y : Type*} [Fintype X] [DecidableEq Y]
    (f : X → Y) (T : Finset Y) (hf : ∀ x, f x ∈ T) :
    ((univ : Finset (X × X)).filter
      (fun z => f z.1 = f z.2)).card =
    ∑ b ∈ T, ((univ : Finset X).filter (fun x => f x = b)).card ^ 2 := by
  let R := (univ : Finset (X × X)).filter
    (fun z => f z.1 = f z.2)
  have hm : Set.MapsTo (fun z : X × X => f z.1) (↑R : Set (X × X))
      (↑T : Set Y) := fun z _ => hf z.1
  change R.card = _
  rw [Finset.card_eq_sum_card_fiberwise hm]
  refine Finset.sum_congr rfl fun b _ => ?_
  have he :
      R.filter (fun z => f z.1 = b) =
      ((univ : Finset X).filter (fun x => f x = b)) ×ˢ
      ((univ : Finset X).filter (fun x => f x = b)) := by
    ext z
    simp only [R, mem_filter, mem_univ, true_and, mem_product]
    constructor
    · rintro ⟨heq, hx⟩
      exact ⟨hx, heq.symm.trans hx⟩
    · rintro ⟨hx, hy⟩
      exact ⟨hx.trans hy.symm, hx⟩
  rw [he, Finset.card_product, pow_two]

private lemma collision_refinement
    {X Y Z : Type*} [Fintype X] [DecidableEq Y] [DecidableEq Z]
    (f : X → Y) (g : X → Z)
    (B : Finset Z) (hg : ∀ x, g x ∈ B) :
    ((univ : Finset (X × X)).filter
      (fun z => f z.1 = f z.2)).card ≤
    B.card * ((univ : Finset (X × X)).filter
      (fun z => (f z.1, g z.1) = (f z.2, g z.2))).card := by
  let T := (univ : Finset X).image f
  have hf (x : X) : f x ∈ T := mem_image_of_mem f (mem_univ x)
  have hfg (x : X) : (f x, g x) ∈ T ×ˢ B :=
    mem_product.mpr ⟨hf x, hg x⟩
  rw [collision_count f T hf,
      collision_count (fun x => (f x, g x)) (T ×ˢ B) hfg,
      Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  let S := (univ : Finset X).filter (fun x => f x = b)
  have hs : S.card = ∑ c ∈ B, (S.filter (fun x => g x = c)).card :=
    Finset.card_eq_sum_card_fiberwise (s := S) (t := B) (f := g)
      (fun x _ => hg x)
  have hc := Finset.sum_mul_sq_le_sq_mul_sq (R := ℕ) B
    (fun _ => 1) (fun c => (S.filter (fun x => g x = c)).card)
  have hbound :
      S.card ^ 2 ≤
        B.card * ∑ c ∈ B, (S.filter (fun x => g x = c)).card ^ 2 := by
    rw [hs]
    simpa only [one_mul, one_pow, Finset.sum_const,
      Nat.nsmul_eq_mul, mul_one] using hc
  simpa only [S, Finset.filter_filter, Prod.mk.injEq] using hbound

private lemma lower_degree_sum (k : ℕ) (hk : 1 ≤ k) :
    (∑ i : Fin (k-1), (i.val+1)) = k*(k-1)/2 := by
  calc
    _ = ∑ i ∈ range (k-1), (i+1) :=
      Fin.sum_univ_eq_sum_range (fun i => i+1) (k-1)
    _ = ∑ i ∈ range k, i := by
      have he := Finset.sum_range_succ' (fun i : ℕ => i) (k-1)
      simpa only [show k-1+1 = k by omega, add_zero] using he.symm
    _ = _ := Finset.sum_range_id k

private def lowerBox (M k s : ℕ) : Finset (Fin (k-1) → ℕ) :=
  Fintype.piFinset fun i : Fin (k-1) =>
    range ((s+1) * M^(i.val+1))

private lemma lowerBox_card (M k s : ℕ) (hk : 1 ≤ k) :
    (lowerBox M k s).card = (s+1)^(k-1) * M^(k*(k-1)/2) := by
  simp only [lowerBox, Fintype.card_piFinset, Finset.card_range]
  rw [Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin,
      Finset.prod_pow_eq_pow_sum, lower_degree_sum k hk]

private lemma score_upper {A : Finset ℕ} {M : ℕ}
    (hA : A ⊆ Icc 1 M) (j s : ℕ) (x : Vec A s) :
    score A j s x ≤ s * M^j := by
  unfold score
  calc
    _ ≤ ∑ _i : Fin s, M^j := by
      refine Finset.sum_le_sum fun i _ => ?_
      exact Nat.pow_le_pow_left (mem_Icc.mp (hA (x i).property)).2 j
    _ = s * M^j := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          Nat.nsmul_eq_mul]

theorem solutions_le_full_strong {A : Finset ℕ} {M : ℕ}
    (hA : A ⊆ Icc 1 M) (hM : 1 ≤ M)
    (k s : ℕ) (hk : 1 ≤ k) :
    (solutions A k s).card ≤
      (s+1)^(k-1) * M^(k*(k-1)/2) * (fullSolutions A k s).card := by
  let lo : Vec A s → Fin (k-1) → ℕ :=
    fun x i => score A (i.val+1) s x
  have hlo (x : Vec A s) : lo x ∈ lowerBox M k s := by
    unfold lowerBox
    apply Fintype.mem_piFinset.mpr
    intro i
    apply mem_range.mpr
    have hpos : 0 < M^(i.val+1) :=
      pow_pos (show 0 < M by omega) _
    have hscore := score_upper hA (i.val+1) s x
    change score A (i.val+1) s x < (s+1)*M^(i.val+1)
    rw [Nat.add_mul, one_mul]
    omega
  let R := (univ : Finset (Vec A s × Vec A s)).filter
    (fun z => (score A k s z.1, lo z.1) =
              (score A k s z.2, lo z.2))
  have hR : R ⊆ fullSolutions A k s := by
    intro z hz
    have he : (score A k s z.1, lo z.1) =
        (score A k s z.2, lo z.2) := (mem_filter.mp hz).2
    have htop : score A k s z.1 = score A k s z.2 :=
      congrArg Prod.fst he
    have hlow : lo z.1 = lo z.2 := congrArg Prod.snd he
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    funext i
    by_cases hi : i.val < k-1
    · exact congrFun hlow ⟨i.val, hi⟩
    · have hi' : i.val+1 = k := by omega
      simpa only [vectorScore, hi'] using htop
  have hcount : (solutions A k s).card ≤ (lowerBox M k s).card * R.card :=
    collision_refinement (score A k s) lo (lowerBox M k s) hlo
  rw [lowerBox_card M k s hk] at hcount
  exact hcount.trans (Nat.mul_le_mul_left _ (Finset.card_le_card hR))

end PrimePowerMoment
end
end PPCollisions

section PPResidue
open Finset
open scoped BigOperators ComplexConjugate Classical

noncomputable section

namespace PrimePowerMoment

def residueScore (A : Finset ℕ) (k s Q : ℕ) (x : Vec A s) :
    Fin k → ZMod Q :=
  fun i => (vectorScore A k s x i : ZMod Q)

def residueSolutions (A : Finset ℕ) (k s Q : ℕ) :
    Finset (Vec A s × Vec A s) :=
  univ.filter fun z =>
    residueScore A k s Q z.1 = residueScore A k s Q z.2

def residueDot {k Q : ℕ} (α v : Fin k → ZMod Q) : ZMod Q :=
  ∑ i, v i * α i

def residueSum (A : Finset ℕ) {k Q : ℕ} [NeZero Q]
    (α : Fin k → ZMod Q) : ℂ :=
  ∑ x : ↥A, ZMod.stdAddChar
    (∑ i, α i * ((x : ℕ) : ZMod Q)^(i.val+1))

private lemma stdChar_sum {ι : Type*} {Q : ℕ} [NeZero Q]
    (T : Finset ι) (f : ι → ZMod Q) :
    ZMod.stdAddChar (∑ i ∈ T, f i) =
      ∏ i ∈ T, ZMod.stdAddChar (f i) := by
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.prod_empty,
      AddChar.map_zero_eq_one]
  | @insert i T hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi,
        AddChar.map_add_eq_mul, ih]

private lemma stdChar_conj {Q : ℕ} [NeZero Q] (x : ZMod Q) :
    conj (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  change conj (↑(ZMod.toCircle x) : ℂ) =
    (↑(ZMod.toCircle (-x)) : ℂ)
  rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]

lemma residue_orth {k Q : ℕ} [NeZero Q] (v : Fin k → ZMod Q) :
    (∑ α : Fin k → ZMod Q, ZMod.stdAddChar (residueDot α v)) =
      if v = 0 then (Fintype.card (Fin k → ZMod Q) : ℂ) else 0 := by
  by_cases hv : v = 0
  · subst v
    simp [residueDot, AddChar.map_zero_eq_one]
  · rw [ite_eq_right hv]
    have hex : ∃ i : Fin k, v i ≠ 0 := by
      by_contra h
      apply hv
      funext i
      by_contra hi
      exact h ⟨i, hi⟩
    obtain ⟨i, hi⟩ := hex
    have hz : (∑ a : ZMod Q, ZMod.stdAddChar (v i * a)) = 0 :=
      AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar Q hi)
    calc
      _ = ∏ j : Fin k, ∑ a : ZMod Q, ZMod.stdAddChar (v j * a) := by
        rw [Fintype.prod_sum (κ := fun _ : Fin k => ZMod Q)
          (fun j : Fin k => fun a : ZMod Q => ZMod.stdAddChar (v j * a))]
        refine Finset.sum_congr rfl fun α _ => ?_
        exact stdChar_sum univ (fun j => v j * α j)
      _ = 0 := Finset.prod_eq_zero (mem_univ i) hz

lemma residueSum_pow (A : Finset ℕ) (s : ℕ) {k Q : ℕ}
    [NeZero Q] (α : Fin k → ZMod Q) :
    residueSum A α ^ s =
      ∑ x : Vec A s, ZMod.stdAddChar
        (residueDot α (residueScore A k s Q x)) := by
  unfold residueSum
  rw [Fintype.sum_pow]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← stdChar_sum, Finset.sum_comm]
  apply congrArg (fun z : ZMod Q => ZMod.stdAddChar z)
  unfold residueDot
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold residueScore vectorScore score
  rw [Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Nat.cast_pow, mul_comm]

lemma residue_pair {k Q : ℕ} [NeZero Q]
    (α u v : Fin k → ZMod Q) :
    ZMod.stdAddChar (residueDot α u) *
      conj (ZMod.stdAddChar (residueDot α v)) =
      ZMod.stdAddChar (residueDot α (u-v)) := by
  rw [stdChar_conj, ← AddChar.map_add_eq_mul, ← sub_eq_add_neg]
  simp only [residueDot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma residue_point (A : Finset ℕ) (s : ℕ) {k Q : ℕ}
    [NeZero Q] (α : Fin k → ZMod Q) :
    ((‖residueSum A α‖^(2*s) : ℝ) : ℂ) =
      ∑ z : Vec A s × Vec A s,
        ZMod.stdAddChar (residueDot α
          (residueScore A k s Q z.1 - residueScore A k s Q z.2)) := by
  rw [Nat.mul_comm 2 s, pow_mul, ← norm_pow,
      Complex.ofReal_pow, ← Complex.mul_conj',
      residueSum_pow, map_sum, Finset.sum_mul_sum,
      Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  refine Finset.sum_congr rfl fun y _ => ?_
  exact residue_pair α
    (residueScore A k s Q x) (residueScore A k s Q y)

theorem residueMoment_eq (A : Finset ℕ) (k s Q : ℕ) [NeZero Q] :
    (∑ α : Fin k → ZMod Q, ‖residueSum A α‖^(2*s)) /
      (Fintype.card (Fin k → ZMod Q) : ℝ) =
    ((residueSolutions A k s Q).card : ℝ) := by
  have hpos : 0 < (Fintype.card (Fin k → ZMod Q) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  apply (div_eq_iff hpos.ne').mpr
  apply ofReal_cancel
  simp only [Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_natCast]
  simp_rw [residue_point A s]
  rw [Finset.sum_comm]
  simp_rw [residue_orth, sub_eq_zero]
  unfold residueSolutions
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

lemma fullSolutions_subset_residueSolutions
    (A : Finset ℕ) (k s Q : ℕ) :
    fullSolutions A k s ⊆ residueSolutions A k s Q := by
  intro z hz
  have he : vectorScore A k s z.1 = vectorScore A k s z.2 :=
    (Finset.mem_filter.mp hz).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  funext i
  exact congrArg (fun n : ℕ => (n : ZMod Q)) (congrFun he i)

theorem fullSolutions_le_residueMoment
    (A : Finset ℕ) (k s Q : ℕ) [NeZero Q] :
    ((fullSolutions A k s).card : ℝ) ≤
      (∑ α : Fin k → ZMod Q,
        ‖∑ x : ↥A, ZMod.stdAddChar
          (∑ i, α i * ((x : ℕ) : ZMod Q)^(i.val+1))‖^(2*s)) /
      (Fintype.card (Fin k → ZMod Q) : ℝ) := by
  change ((fullSolutions A k s).card : ℝ) ≤
    (∑ α : Fin k → ZMod Q, ‖residueSum A α‖^(2*s)) /
      (Fintype.card (Fin k → ZMod Q) : ℝ)
  rw [residueMoment_eq]
  exact_mod_cast Finset.card_le_card
    (fullSolutions_subset_residueSolutions A k s Q)

end PrimePowerMoment

end
end PPResidue

section PPRoot
open Finset
open scoped BigOperators Classical

noncomputable section

namespace PrimePowerMoment

lemma coarse_split {ι : Type*} (T : Finset ι) (F : ι → ℂ)
    {r : ℕ} (hr : 1 ≤ r) :
    ‖∑ i ∈ T, F i‖ ^ (2*r) ≤
      (T.card : ℝ) ^ (2*r-1) * ∑ i ∈ T, ‖F i‖ ^ (2*r) := by
  have hn : 1 ≤ 2*r := by omega
  have h := Real.rpow_sum_le_const_mul_sum_rpow T
    (fun i => ‖F i‖) (p := ((2*r : ℕ) : ℝ))
    (by exact_mod_cast hn)
  have he : ((2*r : ℕ) : ℝ) - 1 = ((2*r-1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hn, Nat.cast_one]
  rw [he] at h
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le T F) (2*r)).trans ?_
  simpa only [abs_norm, Real.rpow_natCast] using h

lemma root_split (F : ℕ → ℂ) {p s u : ℕ}
    (hp : 17 ≤ p) (_hs : 3 ≤ s) (_hu : 0 < u) (hus : u < s) :
    ‖∑ i ∈ range p, F i‖ ^ (2*s) ≤
      (4 : ℝ)^s * (∑ i ∈ range p, ‖F i‖ ^ (2*s)) +
      (p : ℝ)^(2*s+2*u) *
        (∑ i ∈ range p, ∑ j ∈ range p,
          if i ≠ j then ‖F i‖^(2*u) * ‖F j‖^(2*(s-u)) else 0) := by
  have hp0 : 0 < p := by omega
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp0
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (range p)
    (fun i => ‖F i‖) ⟨0, mem_range.mpr hp0⟩
  let c : ℕ → ℕ → ℝ := fun a b =>
    if a ≠ b then ‖F a‖^(2*u) * ‖F b‖^(2*(s-u)) else 0
  have hc (a b : ℕ) : 0 ≤ c a b := by
    dsimp only [c]
    split <;> positivity
  have hC : 0 ≤ ∑ a ∈ range p, ∑ b ∈ range p, c a b :=
    sum_nonneg fun a _ => sum_nonneg fun b _ => hc a b
  have hd : 0 ≤ (4 : ℝ)^s * (∑ i ∈ range p, ‖F i‖^(2*s)) :=
    mul_nonneg (by positivity) (sum_nonneg fun _ _ => by positivity)
  change ‖∑ i ∈ range p, F i‖ ^ (2*s) ≤
    (4 : ℝ)^s * (∑ i ∈ range p, ‖F i‖^(2*s)) +
    (p : ℝ)^(2*s+2*u) * (∑ a ∈ range p, ∑ b ∈ range p, c a b)
  by_cases h : ∃ i ∈ range p, i ≠ j ∧ ‖F j‖ < (p : ℝ) * ‖F i‖
  · obtain ⟨i, hi, hij, hlarge⟩ := h
    have ht : ‖∑ a ∈ range p, F a‖ ≤ (p : ℝ) * ‖F j‖ := by
      calc
        _ ≤ ∑ a ∈ range p, ‖F a‖ := norm_sum_le _ _
        _ ≤ ∑ _a ∈ range p, ‖F j‖ := sum_le_sum hmax
        _ = _ := by simp
    have hpair :
        ‖F i‖^(2*u) * ‖F j‖^(2*(s-u)) ≤
          ∑ a ∈ range p, ∑ b ∈ range p, c a b := by
      calc
        _ = c i j := by simp [c, hij]
        _ ≤ ∑ b ∈ range p, c i b :=
          single_le_sum (f := c i) (fun b _ => hc i b) hj
        _ ≤ ∑ a ∈ range p, ∑ b ∈ range p, c a b :=
          single_le_sum (f := fun a => ∑ b ∈ range p, c a b)
            (fun a _ => sum_nonneg fun b _ => hc a b) hi
    refine le_trans ?_ (le_add_of_nonneg_left hd)
    calc
      _ ≤ ((p : ℝ) * ‖F j‖)^(2*s) :=
        pow_le_pow_left₀ (norm_nonneg _) ht _
      _ = (p : ℝ)^(2*s) * (‖F j‖^(2*u) * ‖F j‖^(2*(s-u))) := by
        rw [mul_pow, ← pow_add, show 2*u + 2*(s-u) = 2*s by omega]
      _ ≤ (p : ℝ)^(2*s) *
          (((p : ℝ) * ‖F i‖)^(2*u) * ‖F j‖^(2*(s-u))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) hlarge.le _) (by positivity))
          (by positivity)
      _ = (p : ℝ)^(2*s+2*u) *
          (‖F i‖^(2*u) * ‖F j‖^(2*(s-u))) := by
        rw [mul_pow, pow_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpair (by positivity)
  · have hrest :
        (p : ℝ) * (∑ a ∈ (range p).erase j, ‖F a‖) ≤
          (p : ℝ) * ‖F j‖ := by
      rw [mul_sum]
      calc
        _ ≤ ∑ _a ∈ (range p).erase j, ‖F j‖ := by
          refine sum_le_sum fun a ha => ?_
          obtain ⟨haj, ha'⟩ := mem_erase.mp ha
          exact le_of_not_gt fun hlt => h ⟨a, ha', haj, hlt⟩
        _ ≤ ∑ _a ∈ range p, ‖F j‖ :=
          sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
            (fun _ _ _ => norm_nonneg _)
        _ = _ := by simp
    have hr : (∑ a ∈ (range p).erase j, ‖F a‖) ≤ ‖F j‖ :=
      le_of_mul_le_mul_left hrest hpR
    have ht : ‖∑ a ∈ range p, F a‖ ≤ 2 * ‖F j‖ := by
      calc
        _ ≤ ∑ a ∈ range p, ‖F a‖ := norm_sum_le _ _
        _ = ‖F j‖ + ∑ a ∈ (range p).erase j, ‖F a‖ :=
          (add_sum_erase (range p) (fun a => ‖F a‖) hj).symm
        _ ≤ ‖F j‖ + ‖F j‖ := add_le_add_right hr _
        _ = _ := (two_mul _).symm
    have hsingle : ‖F j‖^(2*s) ≤ ∑ a ∈ range p, ‖F a‖^(2*s) :=
      single_le_sum (f := fun a => ‖F a‖^(2*s)) (fun _ _ => by positivity) hj
    refine le_trans ?_ (le_add_of_nonneg_right
      (mul_nonneg (by positivity) hC))
    calc
      _ ≤ (2 * ‖F j‖)^(2*s) :=
        pow_le_pow_left₀ (norm_nonneg _) ht _
      _ = (4 : ℝ)^s * ‖F j‖^(2*s) := by
        rw [mul_pow, pow_mul (2 : ℝ) 2 s]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hsingle (by positivity)

end PrimePowerMoment
end
end PPRoot
