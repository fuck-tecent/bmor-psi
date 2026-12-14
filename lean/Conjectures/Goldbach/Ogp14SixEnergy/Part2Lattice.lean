import Mathlib
import Conjectures.Goldbach.Anon14Lower
import Conjectures.Goldbach.Anon14Summable

-- Adapted from the local rank-six calculation 1018, Canonical.
section
open Filter Topology WeierstrassCurve Affine

noncomputable section
namespace SixEnergy
variable {E : WeierstrassCurve ℚ}

def hx (T : E.toAffine.Point) : ℝ :=
  sSup {y : ℝ | ∃ (x z : ℚ) (h : E.toAffine.Nonsingular x z),
    T = Point.some x z h ∧ y = Real.log (max (x.num.natAbs : ℝ) x.den)}

def seq (T : E.toAffine.Point) (n : ℕ) :=
  hx ((2^n : ℕ) • T)/(2*4^n)

def ht (T : E.toAffine.Point) := limUnder atTop (seq T)

theorem hx_eq (T : E.toAffine.Point) : hx T = T.naiveHeight := by
  rw [Point.naiveHeight_eq_logHeight₁, Rat.logHeight₁_eq_log_max]
  cases T with
  | zero =>
    simp [hx, Point.xRep, Real.sSup_empty]
  | some x z h =>
    have hm : {y : ℝ | ∃ (a b : ℚ) (h' : E.toAffine.Nonsingular a b),
        Point.some x z h = Point.some a b h' ∧
        y = Real.log (max (a.num.natAbs : ℝ) a.den)} =
        {Real.log (max (x.num.natAbs : ℝ) x.den)} := by
      ext y
      constructor
      · rintro ⟨a, b, h', he, rfl⟩
        cases he
        rfl
      · intro hy
        exact ⟨x,z,h,rfl,hy⟩
    unfold hx
    rw [hm, csSup_singleton]
    simp [Point.xRep, Nat.cast_max]

theorem hx_zero : hx (0 : E.toAffine.Point) = 0 := by
  simp [hx, Real.sSup_empty]

variable [E.IsElliptic]

theorem approx (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ C : ℝ, ∀ P Q : E.toAffine.Point,
      |hx (P+Q) + hx (P-Q) - 2*(hx P + hx Q)| ≤ C := by
  simp_rw [hx_eq]
  exact approx_parallelogram_law E.toAffine

theorem converges (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ K : ℝ, ∀ T : E.toAffine.Point, Tendsto (seq T) atTop (𝓝 (ht T)) ∧
      |hx T / 2 - ht T| ≤ K := by
  obtain ⟨C,hC⟩ := approx E
  refine ⟨(C/8)/(1-1/4),fun T => ?_⟩
  have jump (n : ℕ) : dist (seq T n) (seq T (n+1)) ≤ C/8 * (1/4)^n := by
    let U := (2^n : ℕ) • T
    have hh : |hx (U+U) - 4 * hx U| ≤ C := by
      have h := hC U U
      rw [sub_self, hx_zero, add_zero] at h
      convert h using 2
      ring
    have he : (2^(n+1) : ℕ) • T = U+U := by
      rw [pow_succ', mul_smul, two_smul]
    rw [dist_comm, Real.dist_eq, seq, seq, he, pow_succ]
    change |hx (U+U) / (2*(4^n*4)) - hx U / (2*4^n)| ≤ _
    rw [show hx (U+U) / (2*(4^n*4)) - hx U / (2*4^n) =
        (hx (U+U) - 4 * hx U)/(8*4^n) by ring,
      abs_div, abs_of_pos (by positivity : (0:ℝ) < 8*4^n)]
    convert div_le_div_of_nonneg_right hh (by positivity : (0:ℝ) ≤ 8*4^n) using 1
    rw [div_pow, one_pow]
    ring
  have htend : Tendsto (seq T) atTop (𝓝 (ht T)) :=
    (cauchySeq_of_le_geometric _ _ (by norm_num) jump).tendsto_limUnder
  refine ⟨htend, ?_⟩
  simpa [seq, Real.dist_eq] using
    dist_le_of_le_geometric_of_tendsto₀ _ _ (by norm_num) jump htend

theorem ht_law (P Q : E.toAffine.Point) :
    ht (P+Q) + ht (P-Q) = 2 * (ht P + ht Q) := by
  obtain ⟨C,hC⟩ := approx E
  obtain ⟨K,hK⟩ := converges E
  have h := (((hK (P+Q)).1.add (hK (P-Q)).1).sub
    (((hK P).1.add (hK Q).1).const_mul 2)).abs
  have h0 : Tendsto (fun n : ℕ => C/(2*4^n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop (by norm_num : (0:ℝ) < 2)
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 4)))
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  apply le_antisymm _ (abs_nonneg _)
  refine le_of_tendsto_of_tendsto' h h0 ?_
  intro n
  dsimp [seq]
  rw [nsmul_add, nsmul_sub, ← add_div, ← add_div, ← mul_div_assoc,
    ← sub_div, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 * 4^n)]
  exact div_le_div_of_nonneg_right (hC _ _) (by positivity)

end SixEnergy
end
end

-- Adapted from the local rank-six calculation 6891, Pairing.
section
open Filter Topology WeierstrassCurve Affine
noncomputable section
namespace SixEnergy
variable {E : WeierstrassCurve ℚ} [E.IsElliptic]

theorem ht_zero : ht (0 : E.toAffine.Point) = 0 := by
  have h := ht_law (0 : E.toAffine.Point) 0
  rw [zero_add, sub_zero] at h
  linarith

def pair (P Q : E.toAffine.Point) := (ht (P+Q) - ht P - ht Q)/2

omit [E.IsElliptic] in
theorem pair_symm (P Q : E.toAffine.Point) : pair P Q = pair Q P := by
  unfold pair
  rw [add_comm P Q]
  ring

theorem pair_self (P : E.toAffine.Point) : pair P P = ht P := by
  have h := ht_law P P
  rw [sub_self, ht_zero] at h
  unfold pair
  linarith

theorem pair_jensen (P Q T : E.toAffine.Point) :
    pair (P+Q) T + pair (P-Q) T = 2 * pair P T := by
  have h := ht_law (P+T) Q
  rw [show P+T+Q = P+Q+T by abel, show P+T-Q = P-Q+T by abel] at h
  unfold pair
  linarith [ht_law P Q]

theorem pair_double (P T : E.toAffine.Point) : pair (P+P) T = 2 * pair P T := by
  have h := pair_jensen P P T
  rw [sub_self, show pair (0 : E.toAffine.Point) T = 0 by
    simp [pair, ht_zero], add_zero] at h
  exact h

theorem pair_add (P Q T : E.toAffine.Point) :
    pair (P+Q) T = pair P T + pair Q T := by
  have h := pair_jensen (P+Q) (P-Q) T
  rw [show P+Q+(P-Q) = P+P by abel, show P+Q-(P-Q) = Q+Q by abel,
    pair_double, pair_double] at h
  linarith

def pairHom (T : E.toAffine.Point) : E.toAffine.Point →+ ℝ where
  toFun P := pair P T
  map_zero' := by simp [pair,ht_zero]
  map_add' P Q := pair_add P Q T

theorem expand {r : ℕ} (P : Fin r → E.toAffine.Point) (z : Fin r → ℤ) :
    ht (∑ i, z i • P i) =
      ∑ i, ∑ j, (z i : ℝ) * ((z j : ℝ) * ((ht (P i + P j) - ht (P i) - ht (P j))/2)) := by
  let T := ∑ i, z i • P i
  change ht T = _
  rw [← pair_self]
  change pairHom T (∑ i, z i • P i) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, zsmul_eq_mul]
  change (z i : ℝ) * pair (P i) T = _
  rw [pair_symm]
  change (z i : ℝ) * pairHom (P i) (∑ j, z j • P j) = _
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul, zsmul_eq_mul, show pairHom (P i) (P j) = pair (P i) (P j) from pair_symm _ _]
  rfl

end SixEnergy
end
end

-- Adapted from the local rank-six calculation 1018, Denominator.
section
open WeierstrassCurve Affine Finset
open scoped Classical
noncomputable section
namespace SixEnergy.Denominator

lemma copr (x : ℚ) : IsCoprime x.num (x.den : ℤ) := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  simpa [Int.gcd, Nat.Coprime] using x.reduced

lemma integral (t : ℚ) (a b : ℤ) (h : t^2 + a*t = b) :
    ∃ k : ℤ, (k : ℚ) = t := by
  have hn := (Rat.mul_den_eq_num t).symm
  have he : (t.num : ℚ)^2 + a*t.num*t.den = b*(t.den : ℚ)^2 := by
    rw [hn]
    linear_combination (t.den : ℚ)^2 * h
  have he' : t.num^2 + a*t.num*t.den = b*(t.den : ℤ)^2 := by exact_mod_cast he
  have hd : (t.den : ℤ) ∣ t.num^2 :=
    ⟨b*t.den-a*t.num,by linear_combination he'⟩
  have h1 : (t.den : ℤ) ∣ 1 :=
    (copr t).symm.pow_right.dvd_of_dvd_mul_left (by simpa using hd : (t.den : ℤ) ∣ t.num^2 * 1)
  refine ⟨t.num,(Rat.den_eq_one_iff _).mp ?_⟩
  apply Nat.dvd_one.mp
  exact_mod_cast h1

lemma square {X d Y a b : ℤ} (he : Y^2 + d*a*Y = X^3*d + d^2*b)
    (hc : IsCoprime X d) {p : ℤ} (hp : Prime p) (hd : p ∣ d) : p^2 ∣ d := by
  have hY : p ∣ Y := hp.dvd_of_dvd_pow (n := 2) (hd.trans
    ⟨X^3 + d*b - a*Y,by linear_combination he⟩)
  apply (hc.symm.of_isCoprime_of_dvd_left hd).pow_left.pow_right.dvd_of_dvd_mul_left
    (y := X^3)
  obtain ⟨u,hu⟩ := hd
  obtain ⟨w,hw⟩ := hY
  rw [hu,hw] at he
  rw [hu]
  exact ⟨w^2 + u*a*w - u^2*b, by linear_combination -he⟩

variable (W : WeierstrassCurve ℤ)
abbrev curve := (W.map (Int.castRingHom ℚ)).toAffine

set_option maxHeartbeats 600000 in
theorem prime_sq {x y : ℚ} (h : (curve W).Nonsingular x y)
    {p : ℕ} (hp : Nat.Prime p) (hd : p ∣ x.den) : p^2 ∣ x.den := by
  have he := (equation_iff x y).mp h.1
  change y^2 + (W.a₁ : ℚ)*x*y + W.a₃*y = x^3 + W.a₂*x^2 + W.a₄*x + W.a₆ at he
  let a : ℤ := W.a₁*x.num + W.a₃*x.den
  let b : ℤ := W.a₂*x.num^2 + W.a₄*x.num*x.den + W.a₆*(x.den : ℤ)^2
  have heq : (y*(x.den:ℚ)^2)^2 + (↑((x.den:ℤ)*a):ℚ)*(y*(x.den:ℚ)^2) =
      ↑(x.num^3*x.den + (x.den:ℤ)^2*b) := by
    unfold a b
    push_cast
    rw [← Rat.mul_den_eq_num x]
    linear_combination (x.den:ℚ)^4 * he
  obtain ⟨Y,hY⟩ := integral _ _ _ heq
  rw [← hY] at heq
  have hz : Y^2 + x.den*a*Y = x.num^3*x.den + (x.den:ℤ)^2*b := by exact_mod_cast heq
  have hd' : (p:ℤ) ∣ (x.den:ℤ) := by exact_mod_cast hd
  exact_mod_cast square hz (copr x) (Nat.prime_iff_prime_int.mp hp) hd'

theorem log_den {x y : ℚ} (h : (curve W).Nonsingular x y)
    (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p ∧ p ∣ x.den) :
    ∑ p ∈ P, Real.log p ≤ hx (E := W.map (Int.castRingHom ℚ)) (Point.some x y h) / 2 := by
  have hd : (∏ p ∈ P, (p:ℤ)^2) ∣ (x.den : ℤ) := by
    refine prod_dvd_of_coprime ?_ (fun p h' => ?_)
    · intro p h₁ q h₂ hn
      have hc := (Nat.coprime_primes (hp p h₁).1 (hp q h₂).1).mpr hn
      have hi : IsCoprime (p:ℤ) (q:ℤ) := by
        rw [Int.isCoprime_iff_gcd_eq_one]
        simpa [Int.gcd,Nat.Coprime] using hc
      exact hi.pow_left.pow_right
    exact_mod_cast prime_sq W h (hp p h').1 (hp p h').2
  rw [Finset.prod_pow, ← Nat.cast_prod] at hd
  have hn : (∏ p ∈ P, p)^2 ∣ x.den := by exact_mod_cast hd
  have hle := Nat.le_of_dvd x.den_pos hn
  have hr : (∏ p ∈ P, (p:ℝ))^2 ≤ (x.den:ℝ) := by rw [← Nat.cast_prod]; exact_mod_cast hle
  have hpos : ∀ p ∈ P, (0:ℝ) < p := fun p h' => by exact_mod_cast (hp p h').1.pos
  have hl := Real.log_le_log (pow_pos (prod_pos hpos) 2)
    (hr.trans (le_max_right (x.num.natAbs:ℝ) _))
  rw [Real.log_pow,Real.log_prod (fun p h' => (hpos p h').ne')] at hl
  rw [hx_eq,Point.naiveHeight_eq_logHeight₁, Rat.logHeight₁_eq_log_max]
  simp [Point.xRep,Nat.cast_max]
  norm_num at hl
  linarith

def vanishes (p : ℕ) (T : (curve W).Point) : Prop :=
  T = 0 ∨ ∃ x y : ℚ, ∃ h : (curve W).Nonsingular x y, T = Point.some x y h ∧ p ∣ x.den

theorem incidence [(W.map (Int.castRingHom ℚ)).IsElliptic] :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ T : (curve W).Point, T ≠ 0 →
      ∀ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p) →
        ∑ p ∈ P with vanishes W p T, Real.log p ≤
          ht (E := W.map (Int.castRingHom ℚ)) T + K := by
  obtain ⟨K,hK⟩ := converges (W.map (Int.castRingHom ℚ))
  refine ⟨K,(abs_nonneg _).trans (hK 0).2,?_⟩
  intro T hn P hp
  have hh := (le_abs_self _).trans (hK T).2
  apply le_trans _ (sub_le_iff_le_add'.mp hh)
  cases T with
  | zero => exact (hn rfl).elim
  | some x y h =>
    refine log_den W h _ ?_
    intro p h'
    obtain ⟨hm,hv⟩ := mem_filter.mp h'
    refine ⟨hp p hm,?_⟩
    rcases hv with hzero|⟨x',y',h',eq,hd⟩
    · exact (hn hzero).elim
    cases eq
    exact hd

end SixEnergy.Denominator
end
end

-- Adapted from the local rank-six calculation 1018, Lattice.
section
open Finset
open scoped Classical
noncomputable section
namespace SixEnergy.Radial

abbrev Z := Fin 6 → ℤ
abbrev M := Matrix (Fin 6) (Fin 6) ℝ
def v (z : Z) : Fin 6 → ℝ := fun j => (z j : ℝ)
def q (B : M) (z : Z) := ∑ i, (B.mulVec (v z) i)^2
def energy (B : M) (z : Z) := ((q B z)^4)⁻¹
def total (B : M) := ∑' z, energy B z
def m := sInf {t : ℝ | ∃ B : M, |B.det| = 1 ∧ t = total B}

variable {B : M} (hB : |B.det| = 1)

lemma nn (B : M) (z : Z) : 0 ≤ energy B z := by unfold energy; positivity

include hB in
lemma qs {z : Z} (hz : z ≠ 0) : 0 < q B z := by
  have hdet : B.det ≠ 0 := fun h => by simp [h] at hB
  have hu : IsUnit B := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  have hi : B.mulVec (v z) ≠ 0 := by
    intro h
    have he : v z = 0 := (B.toLinearEquiv' hu.invertible).injective
      (show B.mulVec (v z) = B.mulVec 0 by rw [h, Matrix.mulVec_zero])
    apply hz
    ext i
    exact_mod_cast (show (z i : ℝ) = 0 from congrFun he i)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hi
  exact sum_pos' (fun _ _ => sq_nonneg _) ⟨i,mem_univ i,sq_pos_of_ne_zero hi⟩

def residue (N : ℕ) (y : Z) : Fin 6 → ZMod N := fun i => (y i : ZMod N)

lemma difference {N : ℕ} {x y : Z} (h : residue N y = residue N x) :
    ∃ z : Z, y - x = (N : ℤ) • z := by
  have hd (i : Fin 6) : (N : ℤ) ∣ y i - x i := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
    exact congrFun h i
  choose z hz using hd
  exact ⟨z, funext hz⟩

lemma control (B : M) {N : ℕ} {x y z : Z} (hd : y - x = (N:ℤ) • z)
    (hl : q B x ≤ q B y) : (N:ℝ)^2 * q B z ≤ 4 * q B y := by
  have he : v y - v x = (N:ℝ) • v z := by
    ext i
    have : y i - x i = (N:ℤ) * z i := congrFun hd i
    simp only [v,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    exact_mod_cast this
  have ht : (N:ℝ)^2 * q B z ≤ 2 * q B y + 2 * q B x := by
    unfold q
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have hv := congrArg (fun w => B.mulVec w i) he
    simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul] at hv
    rw [← mul_pow, ← hv]
    nlinarith [sq_nonneg (B.mulVec (v y) i + B.mulVec (v x) i)]
  linarith

include hB in
lemma fibre {N : ℕ} (s : Finset Z)
    (hc : ∀ x ∈ s, ∀ y ∈ s, residue N y = residue N x)
    (hr : ∀ y ∈ s, (N:ℝ)^2 < q B y) :
    (N:ℝ)^8 * ∑ y ∈ s, energy B y ≤ 1 + 256 * total B := by
  have ht : 0 ≤ total B := tsum_nonneg (nn B)
  rcases s.eq_empty_or_nonempty with rfl|hs
  · simp only [sum_empty, mul_zero]; positivity
  obtain ⟨x,hx,hl⟩ := exists_min_image s (q B) hs
  have hx1 : (N:ℝ)^8 * energy B x ≤ 1 := by
    have hp : 0 < q B x := lt_of_le_of_lt (sq_nonneg _) (hr x hx)
    unfold energy
    rw [← div_eq_mul_inv, div_le_one (by positivity), show (N:ℝ)^8 = ((N:ℝ)^2)^4 by ring]
    exact pow_le_pow_left₀ (sq_nonneg _) (hr x hx).le _
  have hd (y) (hy : y ∈ s.erase x) := difference (hc x hx y (mem_of_mem_erase hy))
  choose! z hz using hd
  have hin : Set.InjOn z ↑(s.erase x) := by
    intro a ha b hb e
    exact sub_left_injective ((hz a ha).trans (by rw [e, ← hz b hb]))
  have hi (y) (hy : y ∈ s.erase x) : (N:ℝ)^8 * energy B y ≤ 256 * energy B (z y) := by
    have hne : z y ≠ 0 := by
      intro he
      have := hz y hy
      rw [he,smul_zero,sub_eq_zero] at this
      exact (mem_erase.mp hy).1 this
    have hp := qs hB hne
    have hy' := mem_of_mem_erase hy
    have hyq : 0 < q B y := lt_of_le_of_lt (sq_nonneg _) (hr y hy')
    have hu := pow_le_pow_left₀ (by positivity) (control B (hz y hy) (hl y hy')) 4
    unfold energy
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    convert hu using 1 <;> ring
  rw [← add_sum_erase _ _ hx, mul_add]
  apply add_le_add hx1
  rw [mul_sum]
  refine (sum_le_sum hi).trans ?_
  rw [← mul_sum, ← sum_image hin]
  exact mul_le_mul_of_nonneg_left
    ((Conjectures.Goldbach.Anon14Summable B hB).sum_le_tsum _ (fun y _ => nn B y))
    (by norm_num)

include hB in
lemma tail {N : ℕ} (hN : 0 < N) :
    (N:ℝ)^2 * (∑' y, if (N:ℝ)^2 < q B y then energy B y else 0) ≤ 1 + 256 * total B := by
  let : NeZero N := ⟨hN.ne'⟩
  have hp : (0:ℝ) < N := by exact_mod_cast hN
  rw [← tsum_mul_left]
  apply Real.tsum_le_of_sum_le
  · intro y
    change 0 ≤ (N:ℝ)^2 * (if (N:ℝ)^2 < q B y then energy B y else 0)
    split <;> exact mul_nonneg (sq_nonneg _) (by first | apply nn | exact le_rfl)
  intro s
  rw [← mul_sum, ← sum_filter]
  let u := s.filter fun y => (N:ℝ)^2 < q B y
  have hc (c : Fin 6 → ZMod N) :
      (N:ℝ)^8 * ∑ y ∈ u with residue N y = c, energy B y ≤ 1 + 256 * total B := by
    apply fibre hB
    · intro x hx y hy
      exact (mem_filter.mp hy).2.trans (mem_filter.mp hx).2.symm
    · intro y hy
      exact (mem_filter.mp (mem_filter.mp hy).1).2
  have H := sum_le_sum (s := univ) (fun c _ => hc c)
  rw [← mul_sum, sum_fiberwise, sum_const, nsmul_eq_mul, card_univ,
    Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow] at H
  apply le_of_mul_le_mul_left _ (show 0 < (N:ℝ)^6 by positivity)
  rw [← mul_assoc, ← pow_add]
  exact H

def trunc (B : M) (N : ℕ) (C : ℝ) (z : Z) : ℝ :=
  if (N:ℝ)^2 < q B z then 0 else min C (energy B z)

lemma m_nn : 0 ≤ m := by
  refine le_csInf ⟨total 1,1,by simp,rfl⟩ ?_
  rintro t ⟨B,_,rfl⟩
  exact tsum_nonneg (nn B)

lemma m_le (hB : |B.det| = 1) : m ≤ total B := by
  refine csInf_le ⟨0,?_⟩ ⟨B,hB,rfl⟩
  rintro t ⟨A,_,rfl⟩
  exact tsum_nonneg (nn A)

set_option maxRecDepth 3000 in
include hB in
theorem uniform {N : ℕ} (hN : 16 ≤ N) {C : ℝ} (hC : m ≤ C) :
    ((N:ℝ)^2 - 256) * m - 1 ≤ (N:ℝ)^2 * ∑' z, trunc B N C z := by
  have hnn := m_nn.trans hC
  have he : Summable (energy B) := Conjectures.Goldbach.Anon14Summable B hB
  have ht (z) : 0 ≤ trunc B N C z := by
    unfold trunc
    split
    · exact le_rfl
    exact le_min hnn (nn B z)
  have hs : Summable (trunc B N C) := Summable.of_nonneg_of_le ht (fun z => by
    unfold trunc
    split
    · exact nn B z
    exact min_le_right _ _) he
  by_cases hc : ∃ z, (N:ℝ)^2 ≥ q B z ∧ C ≤ energy B z
  · obtain ⟨z,hz,hz'⟩ := hc
    have hl := hs.le_tsum z (fun x _ => ht x)
    rw [trunc, ite_eq_right (not_lt.mpr hz), min_eq_left hz'] at hl
    linarith only [m_nn, mul_le_mul_of_nonneg_left (hC.trans hl) (sq_nonneg (N:ℝ))]
  have heq : total B = (∑' z, trunc B N C z) +
      ∑' z, if (N:ℝ)^2 < q B z then energy B z else 0 := by
    have hu : Summable (fun z => if (N:ℝ)^2 < q B z then energy B z else 0) :=
      Summable.of_nonneg_of_le (fun z => by split <;> simp [nn])
        (fun z => by split <;> simp [nn]) he
    rw [← hs.tsum_add hu]
    apply tsum_congr
    intro z
    unfold trunc
    split
    · simp
    next hz =>
      have hz' : energy B z < C := lt_of_not_ge (fun h => hc ⟨z,le_of_not_gt hz,h⟩)
      simp [min_eq_right hz'.le]
  have hp : (16:ℝ) ≤ N := by exact_mod_cast hN
  have hl := mul_le_mul_of_nonneg_left (m_le hB) (show 0 ≤ (N:ℝ)^2 - 256 by nlinarith only [hp, sq_nonneg ((N:ℝ)-16)])
  linarith only [hl,tail hB (show 0 < N by omega),congrArg ((N:ℝ)^2 * ·) heq]

end SixEnergy.Radial
end
end

-- Adapted from the local rank-six calculation 1018, Shell.
section
open MeasureTheory Metric Module Filter Finset
open scoped Classical Topology
noncomputable section
namespace SixEnergy.Shell

abbrev E := EuclideanSpace ℝ (Fin 6)
def height (x : E) := ‖x‖^2
def ballL (L : Submodule ℤ E) (c : ℝ) :=
  {x : E | x ∈ Set.univ ∧ (height x)^3 ≤ c} ∩ (L : Set E)

variable (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]

def leading := Real.pi^3 / 6 / ZLattice.covolume L volume

theorem density :
    Tendsto (fun c : ℝ => ((ballL L c).ncard : ℝ) / c) atTop (𝓝 (leading L)) := by
  have dim : finrank ℝ E = 2 * 3 := by simp [E]
  have he : {x : E | x ∈ Set.univ ∧ (height x)^3 ≤ 1} = closedBall (0 : E) 1 := by
    ext x
    simp [height, mem_closedBall, ← pow_mul, pow_le_one_iff_of_nonneg (norm_nonneg _)]
  have vol : volume.real (closedBall (0 : E) 1) = Real.pi^3 / 6 := by
    rw [measureReal_def, InnerProductSpace.volume_closedBall_of_dim_even dim]
    norm_num [Nat.factorial]; positivity
  have h := ZLattice.covolume.tendsto_card_le_div' L (X := Set.univ)
    (F := fun x => (height x)^3) (by simp)
    (by
      intro x r hr
      simp only [height, norm_smul, Real.norm_of_nonneg hr, dim, mul_pow]
      ring)
    (by rw [he]; exact isBounded_closedBall)
    (by rw [he]; exact measurableSet_closedBall)
    (by rw [he, frontier_closedBall _ one_ne_zero]; exact Measure.addHaar_sphere _ _ _)
  rw [he, vol] at h
  exact h

theorem count {C : ℝ} (hc : leading L < C) :
    ∀ᶠ a : ℝ in atTop, ∀ t ≥ a,
      (ballL L (t^3)).Finite ∧ ((ballL L (t^3)).ncard : ℝ) ≤ C * t^3 := by
  have hpos : 0 < leading L := by
    unfold leading
    have := ZLattice.covolume_pos L volume
    positivity
  have h := (density L).eventually (Ioo_mem_nhds hpos hc)
  have hh := (tendsto_pow_atTop (by decide : 3 ≠ 0)).eventually h
  obtain ⟨a,ha⟩ := eventually_atTop.1 hh
  filter_upwards [eventually_ge_atTop a, eventually_gt_atTop 0] with b hb hb' t ht
  obtain ⟨h₁,h₂⟩ := ha t (hb.trans ht)
  have ht' := hb'.trans_le ht
  refine ⟨?_, ((div_lt_iff₀ (by positivity : 0 < t^3)).mp h₂).le⟩
  by_contra hi
  rw [Set.Infinite.ncard hi, Nat.cast_zero, zero_div] at h₁
  exact lt_irrefl _ h₁

lemma decay {n t b C : ℝ} (ht : 0 < t) (hb : t ≤ b) (hC : 0 ≤ C)
    (hn : n ≤ C * t^3) :
    n / t^3 ≤ n / b^3 + 3*C*(Real.log b - Real.log t) := by
  have hp := ht.trans_le hb
  have hl := Real.log_le_sub_one_of_pos (show 0 < t^3 / b^3 by positivity)
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hl
  norm_num at hl
  have h₁ : n/t^3 ≤ C := (div_le_iff₀ (by positivity)).mpr hn
  have h₂ : 0 ≤ 1 - t^3/b^3 :=
    sub_nonneg.mpr ((div_le_one (by positivity)).mpr (pow_le_pow_left₀ ht.le hb _))
  calc
    n/t^3 = n/b^3 + n/t^3 * (1 - t^3/b^3) := by field_simp; ring
    _ ≤ n/b^3 + C * (1 - t^3/b^3) := by gcongr
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hl hC]

omit [DiscreteTopology L] [IsZLattice ℝ L] in
theorem sum_bound {a b C : ℝ} (ha : 0 < a) (hab : a ≤ b) (hC : 0 ≤ C)
    (hc : ∀ t ≥ a, (ballL L (t^3)).Finite ∧ ((ballL L (t^3)).ncard : ℝ) ≤ C * t^3)
    (s : Finset E) (hs : ∀ x ∈ s, x ∈ L ∧ height x ≤ b) :
    ∑ x ∈ s, 1 / (max a (height x))^3 ≤ (s.card : ℝ)/b^3 + 3*C*(Real.log b - Real.log a) := by
  induction s using Finset.strongInductionOn generalizing b
  rename_i s ih
  rcases s.eq_empty_or_nonempty with rfl|hne
  · simp only [sum_empty,card_empty,Nat.cast_zero,zero_div,zero_add]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (Real.log_le_log ha hab))
  obtain ⟨x,hx,hmax⟩ := exists_max_image s height hne
  let t := max a (height x)
  have hat : a ≤ t := le_max_left _ _
  have htb : t ≤ b := max_le hab (hs x hx).2
  have sub : (s : Set E) ⊆ ballL L (t^3) := by
    intro y hy
    exact ⟨⟨Set.mem_univ _,pow_le_pow_left₀ (sq_nonneg ‖y‖)
      ((hmax y hy).trans (le_max_right _ _)) _⟩,(hs y hy).1⟩
  have hcard := Set.ncard_le_ncard sub (hc t hat).1
  rw [Set.ncard_coe_finset] at hcard
  have hd := decay (ha.trans_le hat) htb hC
    ((Nat.cast_le.mpr hcard).trans (hc t hat).2)
  have hi := ih (s.erase x) (erase_ssubset hx) hat (fun y hy =>
    ⟨(hs y (mem_of_mem_erase hy)).1,(hmax y (mem_of_mem_erase hy)).trans (le_max_right _ _)⟩)
  have he : ((s.erase x).card : ℝ) + 1 = s.card := by
    exact_mod_cast card_erase_add_one hx
  rw [← add_sum_erase _ _ hx]
  change 1/t^3 + _ ≤ _
  rw [← he, add_div] at hd
  rw [he] at hd
  linarith only [hi,hd]

end SixEnergy.Shell
end
end

-- Adapted from the local rank-six calculation 1018, Moment.
section
open MeasureTheory Filter Finset
open scoped Classical Topology
noncomputable section
namespace SixEnergy.Shell
open Radial

def lower (N : ℕ) := (((N:ℝ)^2-256)*m - 1)/(N:ℝ)^2

lemma envelope {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hcap : m * a^4 ≤ r^4) (B : M) (N : ℕ) (z : Z) (x : E)
    (hx : height x ≤ r * q B z) :
    trunc B N m z / r^4 ≤ 1 / (max a (height x))^4 := by
  unfold trunc
  split
  · rw [zero_div]
    have : 0 < max a (height x) := ha.trans_le (le_max_left _ _)
    positivity
  rcases le_total (height x) a with h|h
  · rw [max_eq_left h, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans hcap
  have hp := ha.trans_le h
  have hq : 0 < q B z := pos_of_mul_pos_right (hp.trans_le hx) hr.le
  rw [max_eq_right h]
  apply le_trans (div_le_div_of_nonneg_right (min_le_right _ _) (by positivity))
  rw [energy, ← one_div, ← div_mul_eq_div_div]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  convert pow_le_pow_left₀ hp.le hx 4 using 1 <;> ring

lemma kernel {a b r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hcap : m * a^4 ≤ r^4) (B : M) (hB : |B.det| = 1)
    (N : ℕ) (hN : 16 ≤ N) (hb : r * (N:ℝ)^2 ≤ b)
    (f : Z → E) (hf : Function.Injective f)
    (hx : ∀ z, height (f z) ≤ r * q B z)
    (s : Finset E) (hs : ∀ z, z ≠ 0 → height (f z) ≤ b → f z ∈ s) :
    lower N / r^4 ≤ ∑ x ∈ s, 1 / (max a (height x))^4 := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have h := uniform hB hN (le_refl m)
  rw [mul_comm ((N:ℝ)^2) (∑' z, trunc B N m z)] at h
  have hl : lower N ≤ ∑' z, trunc B N m z :=
    (div_le_iff₀ (by positivity)).mpr h
  apply le_trans (div_le_div_of_nonneg_right hl (by positivity))
  rw [← tsum_div_const]
  apply Real.tsum_le_of_sum_le
  · intro z
    apply div_nonneg _ (by positivity)
    unfold trunc
    split
    · exact le_rfl
    exact le_min m_nn (nn _ _)
  intro u
  let t := u.filter (fun z => z ≠ 0 ∧ q B z ≤ (N:ℝ)^2)
  have sub : t.image f ⊆ s := by
    intro x hx'
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx'
    obtain ⟨_,hz',hzq⟩ := mem_filter.mp hz
    exact hs z hz' ((hx z).trans ((mul_le_mul_of_nonneg_left hzq hr.le).trans hb))
  have hu : ∑ z ∈ u, trunc B N m z / r^4 = ∑ z ∈ t, trunc B N m z / r^4 := by
    symm
    refine sum_subset (filter_subset _ _) ?_
    intro z hz hz'
    by_cases hz0 : z = 0
    · subst z
      have hzero : q B 0 = 0 := by simp [q, show v 0 = 0 by ext; simp [v]]
      simp [trunc, energy, hzero, min_eq_right m_nn]
    have hzq : (N:ℝ)^2 < q B z :=
      lt_of_not_ge (fun hle => hz' (mem_filter.mpr ⟨hz,hz0,hle⟩))
    simp [trunc,hzq]
  rw [hu]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (f := fun x => 1 / (max a (height x))^4)
    (fun _ _ _ => by positivity))
  rw [sum_image hf.injOn]
  exact sum_le_sum fun z _ => envelope ha hr hcap B N z _ (hx z)

end SixEnergy.Shell
end
end

-- Adapted from the local rank-six calculation 1018, Family.
section
open MeasureTheory Filter Finset
open scoped Classical Topology
noncomputable section
namespace SixEnergy.Shell
open Radial

lemma charge {u a K n : ℝ} (ha : 0 < a) (hK : 0 ≤ K)
    (hn : n ≤ u + K) :
    n * (1 / (max a u)^4) ≤ (1+K/a)*(1/(max a u)^3) := by
  let t := max a u
  have hat : a ≤ t := le_max_left _ _
  have ht := ha.trans_le hat
  have h : n ≤ (1+K/a)*t := by
    have h' := mul_le_mul_of_nonneg_left hat (show 0 ≤ K/a by positivity)
    rw [div_mul_cancel₀ _ ha.ne'] at h'
    linarith only [hn,h',show u ≤ t from le_max_right _ _]
  change n*(1/t^4) ≤ (1+K/a)*(1/t^3)
  field_simp at h ⊢
  linarith only [h]

variable (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]

set_option maxHeartbeats 800000 in
theorem positiveMoment {C : ℝ} (hc : leading L < C) :
    ∀ᶠ a : ℝ in atTop, ∀ b ≥ a, ∀ (K : ℝ), 0 ≤ K →
      ∀ (N : ℕ), 16 ≤ N → ∀ (P : Finset ℕ) (r : ℕ → ℝ)
        (B : ℕ → M) (f : ℕ → Z → E) (rel : ℕ → E → Prop),
        (∀ p ∈ P, 0 < r p ∧ m*a^4 ≤ (r p)^4 ∧ r p * (N:ℝ)^2 ≤ b ∧
          |(B p).det| = 1 ∧ Function.Injective (f p) ∧ f p 0 = 0 ∧
          ∀ z, f p z ∈ L ∧ rel p (f p z) ∧ height (f p z) ≤ r p * q (B p) z) →
        (∀ x ∈ L, x ≠ 0 → (∑ p ∈ P with rel p x, Real.log p) ≤ height x + K) →
        lower N * (∑ p ∈ P, Real.log p / (r p)^4) ≤
          (1+K/a)*(C + 3*C*(Real.log b - Real.log a)) := by
  filter_upwards [count L hc, eventually_gt_atTop 0] with a hcount ha
  intro b hab K hK N hN P r B f rel hp hrel
  have hb := ha.trans_le hab
  have hC : 0 ≤ C := le_trans (by
    unfold leading
    have := ZLattice.covolume_pos L volume
    positivity) hc.le
  let S := (hcount b hab).1.toFinset.erase 0
  have hS (x) (hx : x ∈ S) : x ∈ L ∧ height x ≤ b ∧ x ≠ 0 := by
    obtain ⟨hn,hm⟩ := mem_erase.mp hx
    have h := ((hcount b hab).1.mem_toFinset).mp hm
    refine ⟨h.2,?_,hn⟩
    exact le_of_not_gt fun he =>
      (not_lt_of_ge h.1.2) (pow_lt_pow_left₀ he hb.le (by decide))
  have hcard : (S.card : ℝ) / b^3 ≤ C := by
    apply (div_le_iff₀ (by positivity)).mpr
    apply le_trans _ (hcount b hab).2
    rw [Nat.cast_le, Set.ncard_eq_toFinset_card _ (hcount b hab).1]
    exact card_le_card (erase_subset _ _)
  let g := fun x : E => 1 / (max a (height x))^4
  have hloc (p) (h : p ∈ P) :
      lower N * (Real.log p / (r p)^4) ≤
        ∑ x ∈ S with rel p x, Real.log p * g x := by
    obtain ⟨hr,hcap,hb',hB,hf,hf0,hx⟩ := hp p h
    have hk := kernel ha hr hcap (B p) hB N hN hb' (f p) hf (fun z => (hx z).2.2)
      (S.filter (rel p)) (by
        intro z hz hq
        refine mem_filter.mpr ⟨mem_erase.mpr ⟨?_,((hcount b hab).1.mem_toFinset).mpr ?_⟩,(hx z).2.1⟩
        · exact fun he => hz (hf (he.trans hf0.symm))
        exact ⟨⟨Set.mem_univ _,pow_le_pow_left₀ (sq_nonneg _) hq _⟩,(hx z).1⟩)
    have hlog : 0 ≤ Real.log p := by
      rcases Nat.eq_zero_or_pos p with rfl|hpos
      · simp
      exact Real.log_nonneg (by exact_mod_cast hpos)
    rw [← mul_sum, show lower N * (Real.log p / (r p)^4) =
      Real.log p * (lower N / (r p)^4) by ring]
    exact mul_le_mul_of_nonneg_left hk hlog
  rw [mul_sum]
  apply le_trans (sum_le_sum hloc)
  simp_rw [sum_filter]
  rw [sum_comm]
  have hi (x) (hx : x ∈ S) :
      (∑ p ∈ P, if rel p x then Real.log p * g x else 0) ≤
        (1+K/a)*(1/(max a (height x))^3) := by
    rw [← sum_filter, ← sum_mul]
    exact charge ha hK (hrel x (hS x hx).1 (hS x hx).2.2)
  apply le_trans (sum_le_sum hi)
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left
    ((sum_bound L ha hab hC hcount S (fun x hx => ⟨(hS x hx).1,(hS x hx).2.1⟩)).trans
      (add_le_add_left hcard _)) (by positivity)

end SixEnergy.Shell
end
end

-- Adapted from the local rank-six calculation 1018, Represent.
section
open MeasureTheory Module Matrix
open scoped Classical
noncomputable section
namespace SixEnergy.Shell
open Radial

set_option maxHeartbeats 800000 in
theorem represent (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (r : ℝ) (hr : 0 < r) (hd : ZLattice.covolume L volume ≤ r^3) :
    ∃ (B : M) (f : Z → E), |B.det| = 1 ∧ Function.Injective f ∧ f 0 = 0 ∧
      ∀ z, f z ∈ L ∧ height (f z) ≤ r * q B z := by
  let e := (EuclideanSpace.equiv (Fin 6) ℝ).symm
  have he : MeasurePreserving e volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 6)).symm
  let K := ZLattice.comap ℝ L e.toLinearMap
  let b := IsZLattice.basis K
  let A : M := (Matrix.of ((↑) ∘ b)).transpose
  let f : Z → E := fun z => e (b.equivFun.symm z)
  have heq (z : Z) : height (f z) = q A z := by
    have heq' (i : Fin 6) : (f z) i = A.mulVec (v z) i := by
      change (↑(b.equivFun.symm z) : Fin 6 → ℝ) i = _
      rw [Basis.equivFun_symm_apply]
      simp [A, Matrix.mulVec, dotProduct, v, zsmul_eq_mul, mul_comm, Function.swap]
    rw [height, EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ => by rw [heq' i]
  let d := ZLattice.covolume L volume
  have hdet : |A.det| = d := by
    unfold A d
    rw [Matrix.det_transpose, ← ZLattice.covolume_eq_det K b]
    exact ZLattice.covolume_comap L volume volume he
  have hp : 0 < d := ZLattice.covolume_pos L volume
  let c := d ^ ((-1:ℝ)/6)
  have hc : 0 < c := Real.rpow_pos_of_pos hp _
  have hc6 : c^6 * d = 1 := by
    unfold c
    rw [← Real.rpow_mul_natCast hp.le]
    norm_num
    rw [Real.rpow_neg_one, inv_mul_cancel₀ hp.ne']
  have hc2 : 1 ≤ r*c^2 := by
    have hl : 1^3 ≤ (r*c^2)^3 := by
      rw [one_pow, mul_pow, ← pow_mul]
      exact hc6.symm.le.trans (by rw [mul_comm]; gcongr)
    exact le_of_not_gt (fun h => (not_lt_of_ge hl) (pow_lt_pow_left₀ h (by positivity) (by decide)))
  refine ⟨c • A, f, ?_, ?_, ?_, ?_⟩
  · rw [det_smul, Fintype.card_fin, abs_mul, abs_pow, abs_of_pos hc, hdet, hc6]
  · intro x y h
    exact b.equivFun.symm.injective (Subtype.ext (e.injective h))
  · simp [f]
  intro z
  refine ⟨(b.equivFun.symm z).property,?_⟩
  rw [heq, q, q, Matrix.smul_mulVec]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, ← mul_assoc]
  exact le_mul_of_one_le_left (Finset.sum_nonneg fun _ _ => sq_nonneg _) hc2

end SixEnergy.Shell
end
end

-- Adapted from the local rank-six calculation 1018, Sharp.
section
open MeasureTheory Filter Finset
open scoped Classical Topology
noncomputable section
namespace SixEnergy.Shell
open Radial Denominator

theorem mpos : 0 < m := by
  obtain ⟨c,hl,hc⟩ := Conjectures.Goldbach.Anon14Lower
  apply lt_of_lt_of_le (show 0 < c by linarith)
  refine le_csInf ⟨total 1,1,by simp,rfl⟩ ?_
  rintro t ⟨B,hB,rfl⟩
  exact hc B hB

theorem tendsto_lower : Tendsto lower atTop (𝓝 m) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun n : ℕ => (256*m+1)/(n:ℝ)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht
  have hv := (tendsto_const_nhds (x := m)).sub hu
  rw [sub_zero] at hv
  apply hv.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  dsimp [lower]
  field_simp
  ring

variable (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
variable (W : WeierstrassCurve ℤ) [(W.map (Int.castRingHom ℚ)).IsElliptic]

def admissible (T : E → (curve W).Point) (p : ℕ) (r : ℝ) : Prop :=
  ∃ J : Submodule ℤ E, ∃ _ : DiscreteTopology J, ∃ _ : IsZLattice ℝ J, J ≤ L ∧
    (J.toAddSubgroup.relIndex L.toAddSubgroup : ℝ) * ZLattice.covolume L volume ≤ r^3 ∧
    ∀ x ∈ J, vanishes W p (T x)

set_option maxHeartbeats 900000 in
theorem sharp (T : E → (curve W).Point)
    (hT : ∀ x ∈ L, x ≠ 0 → T x ≠ 0 ∧ ht (E := W.map (Int.castRingHom ℚ)) (T x) ≤ height x)
    {C : ℝ} (hC : leading L / m < C) :
    ∃ N : ℕ, 16 ≤ N ∧ ∀ᶠ a : ℝ in atTop, ∀ b ≥ a,
      ∀ (P : Finset ℕ) (r : ℕ → ℝ),
        (∀ p ∈ P, Nat.Prime p ∧ 0 < r p ∧ m*a^4 ≤ (r p)^4 ∧
          r p * (N:ℝ)^2 ≤ b ∧ admissible L W T p (r p)) →
        (∑ p ∈ P, Real.log p / (r p)^4) ≤ C * (1+3*(Real.log b - Real.log a)) := by
  obtain ⟨C₀,hc₀,hc₁⟩ := exists_between ((div_lt_iff₀ mpos).mp hC)
  have hu := ((tendsto_lower.const_mul C).eventually (lt_mem_nhds hc₁)).and
    ((tendsto_lower.eventually (lt_mem_nhds mpos)).and (eventually_ge_atTop 16))
  obtain ⟨N,hN,hpos,hN'⟩ := hu.exists
  refine ⟨N,hN',?_⟩
  obtain ⟨K,hK,hinc⟩ := incidence W
  have hlim : Tendsto (fun a : ℝ => (1+K/a)*C₀) atTop (𝓝 C₀) := by
    have hv : Tendsto (fun a : ℝ => K/a) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa using (hv.const_add 1).mul_const C₀
  filter_upwards [positiveMoment L hc₀, hlim.eventually (gt_mem_nhds hN),
    eventually_gt_atTop 0] with a hu ha ha'
  intro b hab P r hp
  have hw (p) (h : p ∈ P) : ∃ (B : M) (f : Z → E),
      |B.det| = 1 ∧ Function.Injective f ∧ f 0 = 0 ∧
      ∀ z, f z ∈ L ∧ vanishes W p (T (f z)) ∧ height (f z) ≤ r p * q B z := by
    obtain ⟨_,hr,_,_,J,hdisc,hz,hsub,hidx,hvan⟩ := hp p h
    have he := ZLattice.covolume_div_covolume_eq_relIndex' J L hsub
    rw [← he,div_mul_cancel₀ _ (ZLattice.covolume_pos L volume).ne'] at hidx
    obtain ⟨B,f,hB,hi,hf,hx⟩ := represent J (r p) hr hidx
    exact ⟨B,f,hB,hi,hf,fun z => ⟨hsub (hx z).1,hvan _ (hx z).1,(hx z).2⟩⟩
  choose! B f hB using hw
  have hmain := hu b hab K hK N hN' P r B f (fun p x => vanishes W p (T x))
    (fun p h => ⟨(hp p h).2.1,(hp p h).2.2.1,(hp p h).2.2.2.1,hB p h⟩)
    (fun x hx hn => (hinc _ (hT x hx hn).1 P (fun p h => (hp p h).1)).trans
      (add_le_add_left (hT x hx hn).2 _))
  apply le_of_mul_le_mul_left _ hpos
  refine hmain.trans ?_
  have hlog := sub_nonneg.mpr (Real.log_le_log ha' hab)
  have ht := mul_le_mul_of_nonneg_right ha.le
    (show 0 ≤ 1+3*(Real.log b - Real.log a) by positivity)
  convert ht using 1 <;> ring

end SixEnergy.Shell
end
end

-- Adapted from the local rank-six calculation 1018, Window.
section
open MeasureTheory Filter Finset
open scoped Classical Topology
noncomputable section
namespace SixEnergy.Shell
open Radial Denominator

lemma scale {p r s d : ℝ} (hp : 0 < p) (hr : 0 < r) (hs : 0 < s) (hd : 0 < d)
    (he : r^3*s = d*p^((3:ℝ)/4)) :
    Real.log p / p * s^((4:ℝ)/3) = d^((4:ℝ)/3) * (Real.log p / r^4) := by
  have h := congrArg (fun t : ℝ => t^((4:ℝ)/3)) he
  rw [Real.mul_rpow (by positivity) hs.le, Real.mul_rpow hd.le (by positivity),
    ← Real.rpow_natCast_mul hr.le, ← Real.rpow_mul hp.le] at h
  norm_num at h
  field_simp
  linear_combination Real.log p * h

lemma coefficient {d : ℝ} (hd : 0 < d) :
    (Real.pi^3 / 6 / d / m)*d^((4:ℝ)/3)*3/4 =
      Real.pi^3 * (d^2)^((1:ℝ)/6)/(8*m) := by
  rw [← Real.rpow_natCast_mul hd.le,
    show (4:ℝ)/3 = 1 + (2:ℕ)*((1:ℝ)/6) by norm_num, Real.rpow_add hd, Real.rpow_one]
  have := mpos
  field_simp
  ring

variable (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
variable (W : WeierstrassCurve ℤ) [(W.map (Int.castRingHom ℚ)).IsElliptic]

set_option maxHeartbeats 1200000 in
theorem window (T : E → (curve W).Point)
    (hT : ∀ x ∈ L, x ≠ 0 → T x ≠ 0 ∧ ht (E := W.map (Int.castRingHom ℚ)) (T x) ≤ height x)
    {B : ℝ} (hB : Real.pi^3 * (ZLattice.covolume L volume ^ 2)^((1:ℝ)/6)/(8*m) < B) :
    ∃ d > ZLattice.covolume L volume, ∃ N : ℕ, 16 ≤ N ∧
      ∀ U : ℝ, ∀ᶠ H : ℝ in atTop, ∀ᶠ a : ℝ in atTop, ∀ b ≥ a,
      Real.log b - Real.log a ≤ H/4 + U →
      ∀ (P : Finset ℕ) (s r : ℕ → ℝ),
        (∀ p ∈ P, Nat.Prime p ∧ 0 < s p ∧ 0 < r p ∧
          (r p)^3 * s p = d * (p:ℝ)^((3:ℝ)/4) ∧ m*a^4 ≤ (r p)^4 ∧
          r p * (N:ℝ)^2 ≤ b ∧ admissible L W T p (r p)) →
        (∑ p ∈ P, Real.log p / (p:ℝ) * (s p)^((4:ℝ)/3)) ≤ B*H := by
  let D := ZLattice.covolume L volume
  have hp : 0 < D := ZLattice.covolume_pos L volume
  let c := leading L / m
  have hc : 0 < c := by
    unfold c leading
    have := mpos
    change 0 < Real.pi^3 / 6 / D / m
    positivity
  have hb : c*D^((4:ℝ)/3)*3/4 < B := (coefficient hp).trans_lt hB
  have hcvg : Continuous (fun t : ℝ => (c+t)*(D+t)^((4:ℝ)/3)*3/4) := by fun_prop
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, (c+t)*(D+t)^((4:ℝ)/3)*3/4 < B :=
    (hcvg.continuousAt.continuousWithinAt (s := Set.Ioi 0)).eventually
      (gt_mem_nhds (by simpa using hb))
  obtain ⟨t,ht,ht'⟩ := (he.and self_mem_nhdsWithin).exists
  have ht0 : 0 < t := ht'
  let d := D+t
  let C := c+t
  have hd : 0 < d := by unfold d; positivity
  have hC : 0 < C := by unfold C; positivity
  obtain ⟨N,hN,h⟩ := sharp L W T hT (show leading L / m < C from lt_add_of_pos_right _ ht0)
  refine ⟨d,lt_add_of_pos_right _ ht0,N,hN,?_⟩
  intro U
  let u := d^((4:ℝ)/3)
  have hu : 0 < u := Real.rpow_pos_of_pos hd _
  have hg : 0 < B-C*u*3/4 := sub_pos.mpr ht
  filter_upwards [eventually_ge_atTop (C*u*(1+3*U)/(B-C*u*3/4))] with H hH
  filter_upwards [h] with a ha
  intro b hab hlog P s r hpr
  have hh := ha b hab P r (by
    intro p h'
    obtain ⟨h₁,_,h₂,_,hq⟩ := hpr p h'
    exact ⟨h₁,h₂,hq⟩)
  have hloc (p) (h' : p ∈ P) :
      Real.log p / (p:ℝ) * (s p)^((4:ℝ)/3) = u * (Real.log p / (r p)^4) := by
    obtain ⟨hp',hs,hr,he',_⟩ := hpr p h'
    exact scale (by exact_mod_cast hp'.pos) hr hs hd he'
  rw [sum_congr rfl hloc, ← mul_sum]
  refine (mul_le_mul_of_nonneg_left hh hu.le).trans ?_
  have ha' := (div_le_iff₀ hg).mp hH
  linarith only [ha', mul_le_mul_of_nonneg_left hlog (show 0 ≤ C*u by positivity)]

end SixEnergy.Shell
end
end

namespace SixEnergy
noncomputable section
variable {W : WeierstrassCurve ℤ}
def reg (P : Fin 6 → (W.map (Int.castRingHom ℚ)).toAffine.Point) :=
  Matrix.det (Matrix.of fun i j => (ht (P i + P j) - ht (P i) - ht (P j))/2)
def boundB (P : Fin 6 → (W.map (Int.castRingHom ℚ)).toAffine.Point) :=
  Real.pi^3 * (reg (W := W) P)^((1:ℝ)/6)/(8*Radial.m)
end
end SixEnergy
