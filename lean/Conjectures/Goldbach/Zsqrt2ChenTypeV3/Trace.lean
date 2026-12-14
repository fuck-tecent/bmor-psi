import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Base

/- Adapted from aesisverystrong, AntQgold5HinzObstructionFreeChen,
Part000, revision 614d6d9b1. In the basis 1, 1+√2 the trace matrix
has rows (2, 2) and (2, 6), and determinant eight. -/
section
namespace RootTwoDot.HinzBridge
def goldenTracePair (z : R2Rat) : ℚ × ℚ :=
  (2 * z.re + 2 * z.im, 2 * z.re + 6 * z.im)


theorem golden_norm_trace_pair (z : R2Rat) :
    8 * QuadraticAlgebra.norm z =
      (goldenTracePair z).1 ^ 2 + 2 * ((goldenTracePair z).1 * (goldenTracePair z).2) -
        (goldenTracePair z).2 ^ 2 := by
  simp only [QuadraticAlgebra.norm_def, goldenTracePair, one_mul]
  ring

private theorem abs_mul_le_of_le_max (a b : ℚ) :
    |a*b| ≤ (max |a| |b|) ^ 2 := by
  rw [abs_mul, pow_two]
  exact mul_le_mul (le_max_left _ _) (le_max_right _ _) (abs_nonneg _)
    ((abs_nonneg a).trans (le_max_left _ _))


theorem golden_trace_pair_bound (z : R2Rat) :
    8 * |QuadraticAlgebra.norm z| ≤
      4 * (max |(goldenTracePair z).1| |(goldenTracePair z).2|) ^ 2 := by
  let a := (goldenTracePair z).1
  let b := (goldenTracePair z).2
  let M := max |a| |b|
  have ha : |a^2| ≤ M^2 := by
    rw [pow_two a, abs_mul, pow_two M]
    exact mul_le_mul (le_max_left _ _) (le_max_left _ _) (abs_nonneg _)
      ((abs_nonneg a).trans (le_max_left _ _))
  have hb : |b^2| ≤ M^2 := by
    rw [pow_two b, abs_mul, pow_two M]
    exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _)
      ((abs_nonneg b).trans (le_max_right _ _))
  have hab : |a*b| ≤ M^2 := abs_mul_le_of_le_max a b
  calc
    _ = |8 * QuadraticAlgebra.norm z| := by rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℚ) ≤ 8)]
    _ = |a^2 + 2*(a*b) - b^2| := congrArg abs (golden_norm_trace_pair z)
    _ ≤ |a^2 + 2*(a*b)| + |b^2| := abs_sub _ _
    _ ≤ (|a^2| + |2*(a*b)|) + |b^2| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ 4 * M^2 := by
      rw [abs_mul 2, abs_of_nonneg (by norm_num : (0:ℚ) ≤ 2)]
      linarith only [ha,hb,hab]



theorem trace_frequency_separation (Q : ℚ) (hQ : 0 < Q) (z : R2Rat) (d w : R2Int)
    (hw : w ≠ 0) (hd : (|(QuadraticAlgebra.norm d : ℤ)| : ℚ) ≤ 8 * Q^2)
    (hdz : toRat d * z = toRat w) :
    1 / (2 * Q) ≤ max |(goldenTracePair z).1| |(goldenTracePair z).2| := by
  let M := max |(goldenTracePair z).1| |(goldenTracePair z).2|
  have hM : 0 ≤ M := (abs_nonneg _).trans (le_max_left _ _)
  have hwN : (1 : ℤ) ≤ |QuadraticAlgebra.norm w| := by
    have h := abs_pos.mpr (norm_ne_zero hw)
    omega
  have hwQ : (1 : ℚ) ≤ |((QuadraticAlgebra.norm w : ℤ) : ℚ)| := by exact_mod_cast hwN
  have hn := congrArg QuadraticAlgebra.norm hdz
  rw [map_mul, norm_toRat, norm_toRat] at hn
  have hone : (1 : ℚ) ≤ 8 * Q^2 * |QuadraticAlgebra.norm z| := by
    rw [← hn, abs_mul] at hwQ
    exact hwQ.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (abs_nonneg _))
  have hbig : (1 : ℚ) ≤ 4 * (Q * M)^2 := calc
    _ ≤ 8 * Q^2 * |QuadraticAlgebra.norm z| := hone
    _ = Q^2 * (8 * |QuadraticAlgebra.norm z|) := by ring
    _ ≤ Q^2 * (4 * M^2) :=
      mul_le_mul_of_nonneg_left (golden_trace_pair_bound z) (sq_nonneg _)
    _ = _ := by ring
  change 1 / (2 * Q) ≤ M
  by_contra! h
  have ht : Q*M < 1/2 := by
    have h' := (lt_div_iff₀ (by positivity : 0 < (2 : ℚ) * Q)).mp h
    linarith only [show 2 * (Q*M) < 1 by simpa [mul_assoc, mul_left_comm, mul_comm] using h']
  have hqm : 0 ≤ Q*M := mul_nonneg hQ.le hM
  have hsq : (Q*M)^2 < (1/2 : ℚ)^2 :=
    (sq_lt_sq₀ hqm (by norm_num)).mpr ht
  nlinarith only [hbig,hsq]

def differentGenerator : R2Int := ⟨-2, 2⟩
private def traceShift (m n : ℤ) : R2Rat :=
  ⟨(6 * (m : ℚ) - 2 * (n : ℚ)) / 8, (2 * (n : ℚ) - 2 * (m : ℚ)) / 8⟩

private theorem tracePair_shift (m n : ℤ) : goldenTracePair (traceShift m n) = ((m:ℚ),(n:ℚ)) := by
  simp only [goldenTracePair, traceShift, Prod.mk.injEq]
  constructor <;> ring

private theorem tracePair_sub (x y : R2Rat) :
    goldenTracePair (x-y) =
      ((goldenTracePair x).1-(goldenTracePair y).1, (goldenTracePair x).2-(goldenTracePair y).2) := by
  simp only [goldenTracePair, QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub, Prod.mk.injEq]
  constructor <;> ring

private theorem different_mul_traceShift (m n : ℤ) :
    toRat differentGenerator * traceShift m n = toRat ⟨n-2*m,m⟩ := by
  ext <;> simp [toRat, differentGenerator, traceShift] <;> ring

private theorem different_norm : QuadraticAlgebra.norm differentGenerator = -8 := by
  rw [QuadraticAlgebra.norm_def]
  decide



theorem trace_frequency_torus_separation (Q : ℚ) (hQ : 0 < Q) (z : R2Rat) (d w : R2Int)
    (hd0 : d ≠ 0) (hd : (|(QuadraticAlgebra.norm d : ℤ)| : ℚ) ≤ Q^2)
    (hdz : toRat (d * differentGenerator) * z = toRat w)
    (m n : ℤ) (hz : goldenTracePair z ≠ ((m:ℚ),(n:ℚ))) :
    1 / (2 * Q) ≤ max |(goldenTracePair z).1 - (m:ℚ)| |(goldenTracePair z).2 - (n:ℚ)| := by
  let v : R2Int := ⟨n-2*m,m⟩
  have hmul : toRat (d * differentGenerator) * (z - traceShift m n) = toRat (w - d*v) := by
    rw [mul_sub, hdz, map_sub, map_mul toRat d differentGenerator, mul_assoc,
      different_mul_traceShift, map_mul]
  have hz' : z - traceShift m n ≠ 0 := by
    intro h
    exact hz ((congrArg goldenTracePair (sub_eq_zero.mp h)).trans (tracePair_shift m n))
  have hdN : QuadraticAlgebra.norm (d * differentGenerator) ≠ 0 := by
    rw [map_mul, different_norm]
    exact mul_ne_zero (norm_ne_zero hd0) (by norm_num)
  have hdq : toRat (d * differentGenerator) ≠ 0 := by
    intro h
    apply hdN
    have hh := congrArg QuadraticAlgebra.norm h
    rw [norm_toRat, QuadraticAlgebra.norm_zero] at hh
    exact_mod_cast hh
  have hw : w-d*v ≠ 0 := by
    intro h
    rw [h, map_zero] at hmul
    exact hz' ((mul_eq_zero.mp hmul).resolve_left hdq)
  have hmax : (|(QuadraticAlgebra.norm (d * differentGenerator) : ℤ)| : ℚ) ≤ 8 * Q^2 := by
    rw [map_mul, different_norm, Int.cast_mul, Int.cast_neg, Int.cast_ofNat,
      abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0:ℚ) ≤ 8), mul_comm]
    exact mul_le_mul_of_nonneg_left hd (by norm_num)
  simpa only [tracePair_sub, tracePair_shift] using
    trace_frequency_separation Q hQ (z - traceShift m n) (d*differentGenerator) (w-d*v) hw hmax hmul

private theorem tracePair_injective : Function.Injective goldenTracePair := by
  intro x y h
  have hp := congrArg Prod.fst h
  have hq := congrArg Prod.snd h
  simp only [goldenTracePair] at hp hq
  ext <;> linarith only [hp,hq]

theorem toRat_injective : Function.Injective toRat := by
  intro x y h
  have hp := congrArg QuadraticAlgebra.re h
  have hq := congrArg QuadraticAlgebra.im h
  change (x.re : ℚ) = (y.re : ℚ) at hp
  change (x.im : ℚ) = (y.im : ℚ) at hq
  ext
  · exact_mod_cast hp
  · exact_mod_cast hq


theorem trace_frequency_pair_separation (Q : ℚ) (hQ : 0 < Q) (z₁ z₂ : R2Rat)
    (d₁ d₂ a₁ a₂ : R2Int) (h₁ : d₁ ≠ 0) (h₂ : d₂ ≠ 0)
    (hN₁ : |((QuadraticAlgebra.norm d₁ : ℤ) : ℚ)| ≤ Q)
    (hN₂ : |((QuadraticAlgebra.norm d₂ : ℤ) : ℚ)| ≤ Q)
    (ha₁ : toRat (d₁ * differentGenerator) * z₁ = toRat a₁)
    (ha₂ : toRat (d₂ * differentGenerator) * z₂ = toRat a₂)
    (hne : ¬ d₁*d₂ ∣ d₂*a₁ - d₁*a₂) (m n : ℤ) :
    1 / (2 * Q) ≤
      max |(goldenTracePair z₁).1 - (goldenTracePair z₂).1 - (m:ℚ)|
        |(goldenTracePair z₁).2 - (goldenTracePair z₂).2 - (n:ℚ)| := by
  let : IsDomain R2Int := QuadraticAlgebra.Int.isDomain_iff.mpr discr_not_square
  let d := d₁*d₂
  let w := d₂*a₁-d₁*a₂
  have hd : d ≠ 0 := mul_ne_zero h₁ h₂
  have hnorm : |((QuadraticAlgebra.norm d : ℤ) : ℚ)| ≤ Q^2 := by
    change |((QuadraticAlgebra.norm (d₁*d₂) : ℤ) : ℚ)| ≤ Q^2
    rw [map_mul, Int.cast_mul, abs_mul, pow_two]
    exact mul_le_mul hN₁ hN₂ (abs_nonneg _) hQ.le
  have hclear : toRat (d*differentGenerator)*(z₁-z₂) = toRat w := by
    dsimp [d,w]
    simp only [map_mul, map_sub] at ha₁ ha₂ ⊢
    calc
      _ = toRat d₂ * (toRat d₁ * toRat differentGenerator * z₁) -
          toRat d₁ * (toRat d₂ * toRat differentGenerator * z₂) := by ring
      _ = _ := by rw [ha₁,ha₂]
  have hz : goldenTracePair (z₁-z₂) ≠ ((m:ℚ),(n:ℚ)) := by
    intro h
    have heq := tracePair_injective (h.trans (tracePair_shift m n).symm)
    rw [heq, map_mul toRat d differentGenerator, mul_assoc, different_mul_traceShift,
      ← map_mul] at hclear
    exact hne ⟨⟨n-2*m,m⟩, (toRat_injective hclear).symm⟩
  simpa only [tracePair_sub] using
    trace_frequency_torus_separation Q hQ (z₁-z₂) d w hd hnorm hclear m n hz


theorem primitive_distinct_denominators (d₁ d₂ a₁ a₂ : R2Int)
    (h₁ : IsCoprime d₁ a₁) (h₂ : IsCoprime d₂ a₂) (hd : ¬ Associated d₁ d₂) :
    ¬ d₁*d₂ ∣ d₂*a₁-d₁*a₂ := by
  let : IsDomain R2Int := QuadraticAlgebra.Int.isDomain_iff.mpr discr_not_square
  rintro ⟨c,h⟩
  have hleft : d₁ ∣ d₂*a₁ := ⟨a₂+d₂*c, by linear_combination h⟩
  have hright : d₂ ∣ d₁*a₂ := ⟨a₁-d₁*c, by linear_combination -h⟩
  exact hd (dvd_dvd_iff_associated.mp
    ⟨h₁.dvd_of_dvd_mul_right hleft, h₂.dvd_of_dvd_mul_right hright⟩)


theorem distinct_residues_with_same_denominator (d a b : R2Int) (hd : d ≠ 0)
    (hab : ¬ d ∣ a-b) : ¬ d*d ∣ d*a-d*b := by
  let : IsDomain R2Int := QuadraticAlgebra.Int.isDomain_iff.mpr discr_not_square
  rintro ⟨c,h⟩
  have h' : d*(a-b) = d*(d*c) := by linear_combination h
  exact hab ⟨c,mul_left_cancel₀ hd h'⟩

private theorem different_mul_trace_coords (z : R2Rat) :
    toRat differentGenerator * z =
      ⟨(goldenTracePair z).2 - 2 * (goldenTracePair z).1,(goldenTracePair z).1⟩ := by
  ext <;> simp [toRat, differentGenerator, goldenTracePair] <;> ring


theorem integral_trace_pair_iff_different_multiple (z : R2Rat) :
    (∃ m n : ℤ, goldenTracePair z = ((m:ℚ),(n:ℚ))) ↔
      ∃ w : R2Int, toRat differentGenerator * z = toRat w := by
  constructor
  · rintro ⟨m,n,h⟩
    have hz : z = traceShift m n := tracePair_injective (h.trans (tracePair_shift m n).symm)
    exact ⟨⟨n-2*m,m⟩, hz.symm ▸ different_mul_traceShift m n⟩
  · rintro ⟨w,hw⟩
    rw [different_mul_trace_coords] at hw
    have hp := congrArg QuadraticAlgebra.re hw
    have hq := congrArg QuadraticAlgebra.im hw
    change (goldenTracePair z).2-2*(goldenTracePair z).1 = (w.re:ℚ) at hp
    change (goldenTracePair z).1 = (w.im:ℚ) at hq
    refine ⟨w.im,w.re+2*w.im,Prod.ext hq ?_⟩
    push_cast
    linarith only [hp,hq]

end RootTwoDot.HinzBridge

end
