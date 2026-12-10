import Conjectures.Goldbach.KcDeviationSqrtLogExistenceV2.BilinearBox

namespace KcSqrtLogBilinear

private theorem grid_bound {S m k q L H : ℝ} (hS : 1 ≤ S) (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hq : 0 < q) (hL : 1 ≤ L) (hH : 0 < H) (hHq : H ≤ q) (hHm : H ≤ m)
    (hHk : H ≤ k) (hlarge : q*H ≤ m*k) :
    (2*(S*m)/q+1)*(2*(S*k)+4*q*L) ≤ 18*S^2*L*(m*k)/H := by
  apply (le_div_iff₀ hH).2
  have hh : H/q ≤ 1 := (div_le_one hq).2 hHq
  have hs0 : 0 ≤ S := by linarith
  have hs2 : S ≤ S^2 := by nlinarith
  have hmk : 0 ≤ m*k := by positivity
  calc
    _ = 4*S^2*(m*k)*(H/q) + 8*S*L*(m*H) + 2*S*(H*k) + 4*L*(q*H) := by field_simp; ring
    _ ≤ 4*S^2*(m*k)*1 + 8*S*L*(m*k) + 2*S*(m*k) + 4*L*(m*k) := by
      gcongr
    _ = (4*S^2+8*S*L+2*S+4*L)*(m*k) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hmk
      nlinarith only [mul_nonneg (sq_nonneg S) (sub_nonneg.mpr hL),
        mul_nonneg (sub_nonneg.mpr hs2) (by linarith : 0 ≤ L),
        mul_nonneg (by nlinarith : 0 ≤ S^2-1) (by linarith : 0 ≤ L), hs2]

theorem budget_normalized {d s M K q : ℕ} (hs : 1 ≤ s) (hM : 1 ≤ M) (hK : 1 ≤ K)
    (hq : 0 < q) {A B X H : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hX : 0 ≤ X) (hH : 0 < H)
    (hHq : H ≤ q) (hHM : H ≤ (M : ℝ)^d) (hHK : H ≤ (K : ℝ)^d)
    (hlarge : (q : ℝ)*H ≤ (M : ℝ)^d*(K : ℝ)^d)
    (ha : A*(K : ℝ)^d ≤ X*(K : ℝ)^(2*s))
    (hb : B*(M : ℝ)^d ≤ X*(M : ℝ)^(2*s)) :
    rectangleBudget d s M K q A B ≤
      ((M : ℝ)*K)^((2*s)*(2*s)) *
        (18*(2*(s : ℝ)+1)^2*(1+Real.log (2*(q : ℝ)))*X^2)/H := by
  let p := 2*s
  let S := 2*(s : ℝ)+1
  let L := 1+Real.log (2*(q : ℝ))
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hS : 1 ≤ S := by dsimp [S]; linarith [Nat.cast_nonneg s (α:=ℝ)]
  have hL : 1 ≤ L := by
    dsimp only [L]
    linarith [Real.log_nonneg (by linarith : (1:ℝ) ≤ 2*q)]
  have hm : (1:ℝ) ≤ (M:ℝ)^d := one_le_pow₀ (by exact_mod_cast hM)
  have hk : (1:ℝ) ≤ (K:ℝ)^d := one_le_pow₀ (by exact_mod_cast hK)
  have msize : ((2*(s*M^d)+1 : ℕ) : ℝ) ≤ S*(M:ℝ)^d := by
    dsimp only [S]
    push_cast
    nlinarith
  have ksize : ((2*(s*K^d)+1 : ℕ) : ℝ) ≤ S*(K:ℝ)^d := by
    dsimp only [S]
    push_cast
    nlinarith
  have hg := grid_bound hS hm hk (by linarith : 0<(q:ℝ)) hL hH hHq hHM hHK hlarge
  have hg' : (2*((2*(s*M^d)+1 : ℕ) : ℝ)/q+1)*
      (2*((2*(s*K^d)+1 : ℕ) : ℝ)+4*(q : ℝ)*L) ≤
      18*S^2*L*((M : ℝ)^d*(K : ℝ)^d)/H := by
    apply le_trans _ hg
    gcongr
  have hprod := mul_le_mul ha hb (mul_nonneg hB (by positivity))
    (mul_nonneg hX (pow_nonneg (Nat.cast_nonneg _) _))
  have join (x : ℝ) : (x^(p-1))^p*x^p = x^(p*p) := by
    rw [← pow_mul,← pow_add]
    congr 1
    have hp : 1 ≤ p := by dsimp [p]; omega
    obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
    rw [ha]
    simp only [Nat.succ_eq_add_one, Nat.add_one_sub_one]
    ring
  have join' (x : ℝ) : (x^p)^(p-1)*x^p = x^(p*p) := by
    rw [← pow_mul, mul_comm p (p-1), pow_mul, join]
  unfold rectangleBudget
  calc
    _ ≤ ((M : ℝ)^(p-1))^p *
        (((K : ℝ)^p)^(p-1) * (A*(B*(18*S^2*L*((M : ℝ)^d*(K : ℝ)^d)/H)))) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg' hB) hA) (by positivity)) (by positivity)
    _ = ((((M : ℝ)^(p-1))^p*((K : ℝ)^p)^(p-1))*(18*S^2*L))*
        ((A*(K : ℝ)^d)*(B*(M : ℝ)^d))/H := by ring
    _ ≤ ((((M : ℝ)^(p-1))^p*((K : ℝ)^p)^(p-1))*(18*S^2*L))*
        ((X*(K : ℝ)^p)*(X*(M : ℝ)^p))/H := by
      have hL0 : 0 ≤ L := zero_le_one.trans hL
      gcongr
    _ = (((M : ℝ)^(p-1))^p*(M : ℝ)^p) * (((K : ℝ)^p)^(p-1)*(K : ℝ)^p) *
        (18*S^2*L*X^2)/H := by ring
    _ = _ := by rw [join,join',← mul_pow]

end KcSqrtLogBilinear
