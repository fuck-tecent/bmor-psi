import Mathlib
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Int.Interval
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Divisors
import Conjectures.Goldbach.FareyHyperbolaRectangles
import Conjectures.Goldbach.PostgrhKloostermanWeilAndBilinearFkm.TraceBounds

section

open Finset

namespace KloostermanMoment

/-- Unnormalized finite translation average. Its adjoint square has nonnegative,
compactly supported difference coefficients. -/
noncomputable def intervalAmplitude (p N : ℕ) [NeZero p] (m : ZMod p) : ℂ :=
  ∑ j ∈ range N, ZMod.stdAddChar (m * (j : ZMod p))

theorem stdAddChar_re_ge_half_of_mul_le (p m j : ℕ) [NeZero p] (h : 6*(m*j) ≤ p) :
    (1:ℝ)/2 ≤ (ZMod.stdAddChar ((m:ZMod p)*(j:ZMod p))).re := by
  have hp : (0:ℝ)<p := by exact_mod_cast NeZero.pos p
  have hcast : ((m:ZMod p)*(j:ZMod p)) = (((m*j:ℕ):ℤ):ZMod p) := by push_cast; rfl
  rw [hcast,ZMod.stdAddChar_coe]
  have hphase : (2*Real.pi*Complex.I*((((m*j:ℕ):ℤ):ℂ))/(p:ℂ)) =
      (((2*Real.pi*(m:ℝ)*j/p:ℝ):ℂ)*Complex.I) := by push_cast; ring
  rw [hphase,Complex.exp_ofReal_mul_I_re,← Real.cos_pi_div_three]
  apply Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
  apply (div_le_iff₀ hp).mpr
  have hreal : 6*((m:ℝ)*j) ≤ p := by exact_mod_cast h
  nlinarith [mul_le_mul_of_nonneg_left hreal Real.pi_pos.le]

theorem intervalAmplitude_lower (p m N : ℕ) [NeZero p]
    (h : ∀ j ∈ range N, 6 * (m*j) ≤ p) :
    (N:ℝ)/2 ≤ ‖intervalAmplitude p N (m : ZMod p)‖ := by
  have H : (N:ℝ)/2 ≤ (intervalAmplitude p N (m:ZMod p)).re := by
    rw [intervalAmplitude,Complex.re_sum]
    calc
      _ = ∑ _j ∈ range N, (1:ℝ)/2 := by simp; ring
      _ ≤ _ := sum_le_sum fun j hj => stdAddChar_re_ge_half_of_mul_le p m j (h j hj)
  exact H.trans (Complex.re_le_norm _)

def smoothingLength (p M : ℕ) : ℕ := p/(8*M) + 1

theorem smoothingLength_pos (p M : ℕ) : 0 < smoothingLength p M := Nat.zero_lt_succ _

theorem smoothingLength_lower (p M : ℕ) (hM : 0<M) :
    (p:ℝ)/(8*M) ≤ smoothingLength p M := by
  have hd : 0 < 8*M := by positivity
  have h := Nat.lt_mul_div_succ p hd
  apply (div_le_iff₀ (by exact_mod_cast hd : (0:ℝ)<8*M)).mpr
  push_cast [smoothingLength]
  exact_mod_cast (by simpa only [Nat.mul_comm] using h.le : p ≤ (p/(8*M)+1)*(8*M))

theorem smoothingLength_upper (p M : ℕ) :
    (smoothingLength p M : ℝ) ≤ (p:ℝ)/(8*M)+1 := by
  have h := Nat.cast_div_le (α:=ℝ) (m:=p) (n:=8*M)
  push_cast at h
  simpa only [smoothingLength,Nat.cast_add,Nat.cast_one] using add_le_add_left h 1

theorem cutoff_amplitude (p M m : ℕ) [NeZero p] (hm : m≤M) :
    (smoothingLength p M:ℝ)/2 ≤ ‖intervalAmplitude p (smoothingLength p M) (m:ZMod p)‖ := by
  apply intervalAmplitude_lower
  intro j hj
  have hj' : j ≤ p/(8*M) := Nat.lt_succ_iff.mp (mem_range.mp hj)
  calc
    6*(m*j) = (6*m)*j := by ring
    _ ≤ (8*M)*(p/(8*M)) := Nat.mul_le_mul (Nat.mul_le_mul (by decide) hm) hj'
    _ ≤ p := Nat.mul_div_le _ _

end KloostermanMoment

end

section

namespace KloostermanProof

open Finset

/-- The largest divisor count in the positive integer interval up to `L`. -/
def intervalDivisorCap (L : ℕ) : ℕ :=
  (Icc 1 L).sup (fun n => n.divisors.card)

private theorem natResidueClass_card_le (p L : ℕ) (k : ZMod p) :
    ((Icc 0 L).filter fun n : ℕ => (n : ZMod p) = k).card ≤ L / p + 1 := by
  rw [← card_range (L / p + 1)]
  refine card_le_card_of_injOn (fun n : ℕ => n / p) ?_ ?_
  · intro n hn
    exact mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (mem_Icc.mp (mem_filter.mp hn).1).2))
  · intro a ha b hb hab
    change a / p = b / p at hab
    have hcast : (a : ZMod p) = (b : ZMod p) :=
      (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
    have hmod := (ZMod.natCast_eq_natCast_iff' a b p).mp hcast
    calc
      a = a % p + p * (a / p) := (Nat.mod_add_div a p).symm
      _ = b % p + p * (b / p) := by rw [hmod, hab]
      _ = b := Nat.mod_add_div b p

private theorem signedResidueClass_card_le (p L : ℕ) (k : ZMod p) :
    ((Icc (-(L : ℤ)) (L : ℤ)).filter fun n : ℤ => (n : ZMod p) = k).card ≤
      (2 * L) / p + 1 := by
  let f (n : ℤ) := (n + (L : ℤ)).toNat
  let T := (Icc 0 (2 * L)).filter fun r : ℕ => (r : ZMod p) = k + (L : ZMod p)
  have hf (n : ℤ) (h : -(L : ℤ) ≤ n) : ((f n : ℕ) : ℤ) = n + (L : ℤ) := by
    exact Int.toNat_of_nonneg (by omega)
  refine (card_le_card_of_injOn (t := T) f ?_ ?_).trans
    (natResidueClass_card_le p (2 * L) (k + (L : ZMod p)))
  · intro n hn
    obtain ⟨hrange, hmod⟩ := mem_filter.mp hn
    obtain ⟨hlo, hhi⟩ := mem_Icc.mp hrange
    have hcast := hf n hlo
    have hle : f n ≤ 2 * L := by omega
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, hle⟩, ?_⟩
    rw [← Int.cast_natCast, hcast, Int.cast_add, Int.cast_natCast, hmod]
  · intro a ha b hb hab
    have hca := hf a (mem_Icc.mp (mem_filter.mp ha).1).1
    have hcb := hf b (mem_Icc.mp (mem_filter.mp hb).1).1
    omega

/-- Positive integer representatives of a product residue in a rectangle. -/
theorem natIntervalProductFiber_card_le_of_cap (p H1 H2 : ℕ) (k : ZMod p) (D : ℕ)
    (hD : ∀ n ∈ Icc 1 (H1 * H2), n.divisors.card ≤ D) :
    (((Icc 1 H1) ×ˢ (Icc 1 H2)).filter
      fun z : ℕ × ℕ => ((z.1 * z.2 : ℕ) : ZMod p) = k).card ≤
      ((H1 * H2) / p + 1) * D := by
  classical
  let T := (Icc 1 (H1 * H2)).filter fun n : ℕ => (n : ZMod p) = k
  have hT : T.card ≤ (H1 * H2) / p + 1 := by
    refine (card_le_card
      (t := (Icc 0 (H1 * H2)).filter fun n : ℕ => (n : ZMod p) = k) ?_).trans
      (natResidueClass_card_le p (H1 * H2) k)
    intro n hn
    obtain ⟨hi, hk⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, (mem_Icc.mp hi).2⟩, hk⟩
  have hreindex :
      (((Icc 1 H1) ×ˢ (Icc 1 H2)).filter
        fun z : ℕ × ℕ => ((z.1 * z.2 : ℕ) : ZMod p) = k).card ≤
      (T.sigma Nat.divisors).card := by
    refine card_le_card_of_injOn (fun z : ℕ × ℕ => (⟨z.1 * z.2, z.1⟩ : Σ _ : ℕ, ℕ)) ?_ ?_
    · intro z hz
      obtain ⟨hbox, hmod⟩ := mem_filter.mp hz
      obtain ⟨hx, hy⟩ := mem_product.mp hbox
      have hlo : 1 ≤ z.1 * z.2 := by
        simpa using Nat.mul_le_mul (mem_Icc.mp hx).1 (mem_Icc.mp hy).1
      have hhi := Nat.mul_le_mul (mem_Icc.mp hx).2 (mem_Icc.mp hy).2
      exact mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hlo, hhi⟩, hmod⟩,
        Nat.mem_divisors.mpr ⟨dvd_mul_right _ _, Nat.one_le_iff_ne_zero.mp hlo⟩⟩
    · intro a ha b _ hab
      have hx : a.1 = b.1 := congrArg (fun s : Σ _ : ℕ, ℕ => s.2) hab
      have hprod : a.1 * a.2 = b.1 * b.2 := congrArg Sigma.fst hab
      have hpos := (mem_Icc.mp (mem_product.mp (mem_filter.mp ha).1).1).1
      refine Prod.ext hx (mul_left_cancel₀ (show a.1 ≠ 0 by omega) ?_)
      exact hprod.trans (by rw [hx])
  calc
    _ ≤ (T.sigma Nat.divisors).card := hreindex
    _ = ∑ n ∈ T, n.divisors.card := card_sigma _ _
    _ ≤ T.card * D := by
      simpa only [sum_const, nsmul_eq_mul, Nat.cast_id] using
        (sum_le_sum fun n hn => hD n (mem_filter.mp hn).1 : ∑ n ∈ T, n.divisors.card ≤ ∑ _n ∈ T, D)
    _ ≤ _ := Nat.mul_le_mul_right D hT

theorem natIntervalProductFiber_card_le (p H1 H2 : ℕ) (k : ZMod p) :
    (((Icc 1 H1) ×ˢ (Icc 1 H2)).filter
      fun z : ℕ × ℕ => ((z.1 * z.2 : ℕ) : ZMod p) = k).card ≤
      ((H1 * H2) / p + 1) * intervalDivisorCap (H1 * H2) :=
  natIntervalProductFiber_card_le_of_cap p H1 H2 k _ (fun _ hn => le_sup (f := fun n : ℕ => n.divisors.card) hn)

private theorem intDivisors_card (w : ℤ) : w.divisors.card = 2 * w.natAbs.divisors.card := by
  rw [Int.divisors, card_disjUnion, card_map, card_map, two_mul]

private theorem natAbs_le_of_mem_symmetric_interval {H : ℕ} {x : ℤ}
    (hx : x ∈ Icc (-(H : ℤ)) (H : ℤ)) : x.natAbs ≤ H := by
  have h := abs_le.mpr (mem_Icc.mp hx)
  rw [Int.abs_eq_natAbs] at h
  exact_mod_cast h

/-- A nonzero product residue counts at most twice the divisor cap per signed representative. -/
theorem signedIntervalProductFiber_card_le_of_cap (p H1 H2 : ℕ) (k : ZMod p) (hk : k ≠ 0)
    (D : ℕ) (hD : ∀ n ∈ Icc 1 (H1 * H2), n.divisors.card ≤ D) :
    (((Icc (-(H1 : ℤ)) (H1 : ℤ)) ×ˢ (Icc (-(H2 : ℤ)) (H2 : ℤ))).filter
      fun z : ℤ × ℤ => ((z.1 * z.2 : ℤ) : ZMod p) = k).card ≤
      2 * ((2 * (H1 * H2)) / p + 1) * D := by
  classical
  let T := (Icc (-(↑(H1 * H2) : ℤ)) (↑(H1 * H2) : ℤ)).filter
    fun w : ℤ => (w : ZMod p) = k
  have hT : T.card ≤ (2 * (H1 * H2)) / p + 1 := signedResidueClass_card_le p (H1 * H2) k
  have hnonzero (w : ℤ) (h : (w : ZMod p) = k) : w ≠ 0 := by
    intro hw
    exact hk (by simpa [hw] using h.symm)
  have hreindex :
      (((Icc (-(H1 : ℤ)) (H1 : ℤ)) ×ˢ (Icc (-(H2 : ℤ)) (H2 : ℤ))).filter
        fun z : ℤ × ℤ => ((z.1 * z.2 : ℤ) : ZMod p) = k).card ≤
      (T.sigma Int.divisors).card := by
    refine card_le_card_of_injOn (fun z : ℤ × ℤ => (⟨z.1 * z.2, z.1⟩ : Σ _ : ℤ, ℤ)) ?_ ?_
    · intro z hz
      obtain ⟨hbox, hmod⟩ := mem_filter.mp hz
      obtain ⟨hx, hy⟩ := mem_product.mp hbox
      have habs : (z.1 * z.2).natAbs ≤ H1 * H2 := by
        rw [Int.natAbs_mul]
        exact Nat.mul_le_mul (natAbs_le_of_mem_symmetric_interval hx)
          (natAbs_le_of_mem_symmetric_interval hy)
      have hi : z.1 * z.2 ∈ Icc (-(↑(H1 * H2) : ℤ)) (↑(H1 * H2) : ℤ) := by
        apply mem_Icc.mpr
        apply abs_le.mp
        rw [Int.abs_eq_natAbs]
        exact_mod_cast habs
      exact mem_sigma.mpr ⟨mem_filter.mpr ⟨hi, hmod⟩,
        Int.mem_divisors.mpr ⟨dvd_mul_right _ _, hnonzero _ hmod⟩⟩
    · intro a ha b _ hab
      have hx : a.1 = b.1 := congrArg (fun s : Σ _ : ℤ, ℤ => s.2) hab
      have hprod : a.1 * a.2 = b.1 * b.2 := congrArg Sigma.fst hab
      have hmul := hnonzero _ (mem_filter.mp ha).2
      have hn : a.1 ≠ 0 := fun hzero => hmul (by simp [hzero])
      refine Prod.ext hx (mul_left_cancel₀ hn ?_)
      exact hprod.trans (by rw [hx])
  have hcount (w : ℤ) (hw : w ∈ T) : w.divisors.card ≤ 2 * D := by
    obtain ⟨hwin, hwr⟩ := mem_filter.mp hw
    have hlo : 1 ≤ w.natAbs := by
      have h := hnonzero w hwr
      exact Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr h)
    rw [intDivisors_card]
    exact Nat.mul_le_mul_left 2 (hD _ (mem_Icc.mpr ⟨hlo, natAbs_le_of_mem_symmetric_interval hwin⟩))
  calc
    _ ≤ (T.sigma Int.divisors).card := hreindex
    _ = ∑ n ∈ T, n.divisors.card := card_sigma _ _
    _ ≤ T.card * (2 * D) := by
      simpa only [sum_const, nsmul_eq_mul, Nat.cast_id] using
        (sum_le_sum hcount : ∑ n ∈ T, n.divisors.card ≤ ∑ _n ∈ T, 2 * D)
    _ ≤ ((2 * (H1 * H2)) / p + 1) * (2 * D) := Nat.mul_le_mul_right _ hT
    _ = _ := by ac_rfl

theorem signedIntervalProductFiber_card_le (p H1 H2 : ℕ) (k : ZMod p) (hk : k ≠ 0) :
    (((Icc (-(H1 : ℤ)) (H1 : ℤ)) ×ˢ (Icc (-(H2 : ℤ)) (H2 : ℤ))).filter
      fun z : ℤ × ℤ => ((z.1 * z.2 : ℤ) : ZMod p) = k).card ≤
      2 * ((2 * (H1 * H2)) / p + 1) * intervalDivisorCap (H1 * H2) :=
  signedIntervalProductFiber_card_le_of_cap p H1 H2 k hk _ (fun _ hn => le_sup (f := fun n : ℕ => n.divisors.card) hn)

end KloostermanProof

end

section

namespace KloostermanProof

open Finset

/-- The image of the signed interval `[-H,H]` in the residue ring. -/
def zmodSymmetricWindow (p H : ℕ) : Finset (ZMod p) :=
  (Icc (-(H : ℤ)) (H : ℤ)).image fun x : ℤ => (x : ZMod p)

/-- Passing to the residue window can only decrease the cardinality of the product fiber. -/
theorem zmodIntervalProductFiber_card_le_of_cap (p H1 H2 : ℕ) (I J : Finset (ZMod p))
    (hI : I ⊆ zmodSymmetricWindow p H1) (hJ : J ⊆ zmodSymmetricWindow p H2)
    (k : ZMod p) (hk : k ≠ 0) (D : ℕ)
    (hD : ∀ n ∈ Icc 1 (H1 * H2), n.divisors.card ≤ D) :
    ((I ×ˢ J).filter (fun z => z.1 * z.2 = k)).card ≤
      2 * ((2 * (H1 * H2)) / p + 1) * D := by
  let S := ((Icc (-(H1 : ℤ)) (H1 : ℤ)) ×ˢ (Icc (-(H2 : ℤ)) (H2 : ℤ))).filter
    fun z : ℤ × ℤ => ((z.1 * z.2 : ℤ) : ZMod p) = k
  let f (z : ℤ × ℤ) : ZMod p × ZMod p := ((z.1 : ZMod p), (z.2 : ZMod p))
  have hsub : (I ×ˢ J).filter (fun z => z.1 * z.2 = k) ⊆ S.image f := by
    intro z hz
    obtain ⟨hbox, hkz⟩ := mem_filter.mp hz
    obtain ⟨hzI, hzJ⟩ := mem_product.mp hbox
    obtain ⟨x, hx, hzx⟩ := mem_image.mp (hI hzI)
    obtain ⟨y, hy, hzy⟩ := mem_image.mp (hJ hzJ)
    refine mem_image.mpr ⟨(x, y), mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, ?_⟩,
      Prod.ext hzx hzy⟩
    change ((x * y : ℤ) : ZMod p) = k
    simpa only [Int.cast_mul, hzx, hzy] using hkz
  calc
    _ ≤ (S.image f).card := card_le_card hsub
    _ ≤ S.card := card_image_le
    _ ≤ _ := signedIntervalProductFiber_card_le_of_cap p H1 H2 k hk D hD

theorem zmodIntervalProductFiber_card_le (p H1 H2 : ℕ) (I J : Finset (ZMod p))
    (hI : I ⊆ zmodSymmetricWindow p H1) (hJ : J ⊆ zmodSymmetricWindow p H2)
    (k : ZMod p) (hk : k ≠ 0) :
    ((I ×ˢ J).filter (fun z => z.1 * z.2 = k)).card ≤
      2 * ((2 * (H1 * H2)) / p + 1) * intervalDivisorCap (H1 * H2) :=
  zmodIntervalProductFiber_card_le_of_cap p H1 H2 I J hI hJ k hk _
    (fun _ hn => le_sup (f := fun n : ℕ => n.divisors.card) hn)

end KloostermanProof

end

section

namespace KloostermanProof

open Finset

/-- Uniform subpower growth of the maximum divisor count up to a given height. -/
theorem intervalDivisorCap_le_rpow (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, (intervalDivisorCap L : ℝ) ≤ C * (L : ℝ) ^ ε := by
  obtain ⟨C, hC, hdiv⟩ :=
    MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry.divisors_completion_loss hε
  refine ⟨C, hC, ?_⟩
  intro L
  let s := Icc 1 L
  rcases s.eq_empty_or_nonempty with hs | hs
  · have hcap : intervalDivisorCap L = 0 := by
      change s.sup (fun n => n.divisors.card) = 0
      simp [hs]
    rw [hcap]
    positivity
  · obtain ⟨n, hn, hcap⟩ := exists_mem_eq_sup s hs (fun n => n.divisors.card)
    obtain ⟨hn1, hnL⟩ := mem_Icc.mp hn
    have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
    have hweight : (1 : ℝ) ≤ 3 + 2 * Real.log (n : ℝ) := by linarith
    change intervalDivisorCap L = n.divisors.card at hcap
    rw [hcap]
    calc
      (n.divisors.card : ℝ) ≤ (n.divisors.card : ℝ) * (3 + 2 * Real.log (n : ℝ)) :=
        le_mul_of_one_le_right (by positivity) hweight
      _ ≤ C * (n : ℝ) ^ ε := hdiv n (by omega)
      _ ≤ C * (L : ℝ) ^ ε :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hnL) hε.le) hC.le

/-- At heights up to `p²`, the divisor cap is absorbed into an arbitrarily small power of `p`. -/
theorem intervalProductFiber_budget (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p L : ℕ), L ≤ p ^ 2 →
      ((2 * ((2 * L) / p + 1) * intervalDivisorCap L : ℕ) : ℝ) ≤
        C * (((2 * L) / p + 1 : ℕ) : ℝ) * (p : ℝ) ^ ε := by
  obtain ⟨C, hC, hcap⟩ := intervalDivisorCap_le_rpow (ε / 2) (by positivity)
  refine ⟨2 * C, by positivity, ?_⟩
  intro p L hL
  have hp : ((p : ℝ) ^ 2) ^ (ε / 2) = (p : ℝ) ^ ε := by
    rw [← Real.rpow_natCast (p : ℝ) 2, ← Real.rpow_mul (by positivity : 0 ≤ (p : ℝ))]
    congr 1
    push_cast
    ring
  have hpow : (L : ℝ) ^ (ε / 2) ≤ (p : ℝ) ^ ε := by
    rw [← hp]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hL) (by positivity)
  have hsmall : (intervalDivisorCap L : ℝ) ≤ C * (p : ℝ) ^ ε :=
    (hcap L).trans (mul_le_mul_of_nonneg_left hpow hC.le)
  let factor : ℝ := ((2 * L) / p + 1 : ℕ)
  change ((2 * ((2 * L) / p + 1) * intervalDivisorCap L : ℕ) : ℝ) ≤ (2 * C) * factor * (p : ℝ) ^ ε
  simp only [Nat.cast_mul, Nat.cast_ofNat]
  change 2 * factor * (intervalDivisorCap L : ℝ) ≤ (2 * C) * factor * (p : ℝ) ^ ε
  calc
    _ ≤ 2 * factor * (C * (p : ℝ) ^ ε) :=
      mul_le_mul_of_nonneg_left hsmall (by dsimp only [factor]; positivity)
    _ = _ := by ring

/-- Uniform bound for every nonzero product residue of the two integer windows. -/
theorem signedIntervalProductFiber_card_le_rpow (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p H1 H2 : ℕ), H1 * H2 ≤ p ^ 2 →
      ∀ (k : ZMod p), k ≠ 0 →
      ((((Icc (-(H1 : ℤ)) (H1 : ℤ)) ×ˢ (Icc (-(H2 : ℤ)) (H2 : ℤ))).filter
        fun z : ℤ × ℤ => ((z.1 * z.2 : ℤ) : ZMod p) = k).card : ℝ) ≤
      C * (((2 * (H1 * H2)) / p + 1 : ℕ) : ℝ) * (p : ℝ) ^ ε := by
  obtain ⟨C, hC, hbudget⟩ := intervalProductFiber_budget ε hε
  refine ⟨C, hC, ?_⟩
  intro p H1 H2 hL k hk
  exact le_trans (Nat.cast_le.mpr (signedIntervalProductFiber_card_le p H1 H2 k hk))
    (hbudget p (H1 * H2) hL)

/-- Uniform bound for every nonzero product residue of subwindows in `ZMod p`. -/
theorem zmodIntervalProductFiber_card_le_rpow_floor (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p H1 H2 : ℕ), H1 * H2 ≤ p ^ 2 →
      ∀ (I J : Finset (ZMod p)), I ⊆ zmodSymmetricWindow p H1 →
        J ⊆ zmodSymmetricWindow p H2 → ∀ (k : ZMod p), k ≠ 0 →
      (((I ×ˢ J).filter (fun z => z.1 * z.2 = k)).card : ℝ) ≤
      C * (((2 * (H1 * H2)) / p + 1 : ℕ) : ℝ) * (p : ℝ) ^ ε := by
  obtain ⟨C, hC, hbudget⟩ := intervalProductFiber_budget ε hε
  refine ⟨C, hC, ?_⟩
  intro p H1 H2 hL I J hI hJ k hk
  exact le_trans (Nat.cast_le.mpr (zmodIntervalProductFiber_card_le p H1 H2 I J hI hJ k hk))
    (hbudget p (H1 * H2) hL)

theorem zmodIntervalProductFiber_card_le_rpow (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p H1 H2 : ℕ), H1 * H2 ≤ p ^ 2 →
      ∀ (I J : Finset (ZMod p)), I ⊆ zmodSymmetricWindow p H1 →
        J ⊆ zmodSymmetricWindow p H2 → ∀ (k : ZMod p), k ≠ 0 →
      (((I ×ˢ J).filter (fun z => z.1 * z.2 = k)).card : ℝ) ≤
      C * (1 + 2 * (H1 : ℝ) * (H2 : ℝ) / (p : ℝ)) * (p : ℝ) ^ ε := by
  obtain ⟨C, hC, hbudget⟩ := zmodIntervalProductFiber_card_le_rpow_floor ε hε
  refine ⟨C, hC, ?_⟩
  intro p H1 H2 hL I J hI hJ k hk
  have hquot : (((2 * (H1 * H2)) / p + 1 : ℕ) : ℝ) ≤
      1 + 2 * (H1 : ℝ) * (H2 : ℝ) / (p : ℝ) := by
    have hdiv := Nat.cast_div_le (α := ℝ) (m := 2 * (H1 * H2)) (n := p)
    push_cast at hdiv ⊢
    simpa only [add_comm, mul_assoc] using add_le_add_left hdiv 1
  exact (hbudget p H1 H2 hL I J hI hJ k hk).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hquot hC.le) (by positivity))

end KloostermanProof

end

section

open Finset KloostermanProof
open scoped Pointwise

namespace KloostermanMoment

/-- The zero-based additive window of length `L`, reduced modulo `p`. -/
def fourStepWindow (p L : ℕ) : Finset (ZMod p) :=
  (range L).image fun i : ℕ => (i : ZMod p)

/-- A dilation of the zero-based additive window. -/
def fourStepScaledWindow (p L : ℕ) (t : ZMod p) : Finset (ZMod p) :=
  (range L).image fun i : ℕ => t * (i : ZMod p)

private theorem natCast_injOn_range {p L : ℕ} (hL : L ≤ p) :
    Set.InjOn (fun i : ℕ => (i : ZMod p)) ↑(range L) := by
  intro i hi j hj he
  have hi' := ZMod.val_natCast_of_lt ((mem_range.mp hi).trans_le hL)
  have hj' := ZMod.val_natCast_of_lt ((mem_range.mp hj).trans_le hL)
  simpa only [hi', hj'] using congrArg ZMod.val he

theorem fourStepWindow_card {p L : ℕ} (hL : L ≤ p) : (fourStepWindow p L).card = L := by
  rw [fourStepWindow, card_image_of_injOn (natCast_injOn_range hL), card_range]

theorem fourStepScaledWindow_eq_image (p L : ℕ) (t : ZMod p) :
    fourStepScaledWindow p L t = (fourStepWindow p L).image (fun x => t * x) := by
  rw [fourStepWindow, image_image]
  rfl

theorem fourStepScaledWindow_card {p L : ℕ} [Fact (Nat.Prime p)]
    (hL : L ≤ p) {t : ZMod p} (ht : t ≠ 0) : (fourStepScaledWindow p L t).card = L := by
  rw [fourStepScaledWindow_eq_image, card_image_of_injOn (mul_right_injective₀ ht).injOn,
    fourStepWindow_card hL]

theorem intervalAmplitude_eq_sum_fourStepWindow {p L : ℕ} [NeZero p] (hL : L ≤ p) (m : ZMod p) :
    intervalAmplitude p L m = ∑ u ∈ fourStepWindow p L, ZMod.stdAddChar (m * u) := by
  rw [fourStepWindow, sum_image (natCast_injOn_range hL), intervalAmplitude]

theorem intervalAmplitude_eq_sum_fourStepScaledWindow {p L : ℕ} [Fact (Nat.Prime p)]
    (hL : L ≤ p) (m : ZMod p) {t : ZMod p} (ht : t ≠ 0) :
    intervalAmplitude p L (m * t) = ∑ v ∈ fourStepScaledWindow p L t, ZMod.stdAddChar (m * v) := by
  rw [fourStepScaledWindow_eq_image, sum_image (mul_right_injective₀ ht).injOn,
    intervalAmplitude_eq_sum_fourStepWindow hL]
  simp only [mul_assoc]

theorem fourStepWindow_diff_subset (p L : ℕ) :
    fourStepWindow p L - fourStepWindow p L ⊆ zmodSymmetricWindow p (L - 1) := by
  intro x hx
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_sub.mp hx
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  refine mem_image.mpr ⟨(i : ℤ) - j, mem_Icc.mpr ?_, by push_cast; rfl⟩
  omega

private theorem signedWindow_card_le (p H : ℕ) :
    (zmodSymmetricWindow p H).card ≤ 2 * H + 1 := by
  calc
    _ ≤ (Icc (-(H : ℤ)) (H : ℤ)).card := card_image_le
    _ = _ := by rw [Int.card_Icc]; omega

theorem fourStepWindow_diff_card_le (p L : ℕ) :
    (fourStepWindow p L - fourStepWindow p L).card ≤ 2 * L := by
  by_cases hL : L = 0
  · simp [hL, fourStepWindow]
  exact ((card_le_card (fourStepWindow_diff_subset p L)).trans
    (signedWindow_card_le p (L - 1))).trans (by omega)

private def fourStepScale {p : ℕ} (t : ZMod p) : ZMod p →+ ZMod p where
  toFun := (t * ·)
  map_zero' := mul_zero t
  map_add' := mul_add t

theorem fourStepScaledWindow_diff_eq_image (p L : ℕ) (t : ZMod p) :
    fourStepScaledWindow p L t - fourStepScaledWindow p L t =
      (fourStepWindow p L - fourStepWindow p L).image (fun x => t * x) := by
  rw [fourStepScaledWindow_eq_image]
  exact (Finset.image_image₂_distrib (fun x y => mul_sub t x y)).symm

theorem fourStepScaledWindow_diff_card_le (p L : ℕ) (t : ZMod p) :
    (fourStepScaledWindow p L t - fourStepScaledWindow p L t).card ≤ 2 * L := by
  rw [fourStepScaledWindow_diff_eq_image]
  exact card_image_le.trans (fourStepWindow_diff_card_le p L)

private theorem signedWindow_add_subset (p H : ℕ) :
    zmodSymmetricWindow p H + zmodSymmetricWindow p H ⊆ zmodSymmetricWindow p (2 * H) := by
  intro x hx
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp hx
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
  have hi' := mem_Icc.mp hi
  have hj' := mem_Icc.mp hj
  exact mem_image.mpr ⟨i + j, mem_Icc.mpr (by push_cast; omega), Int.cast_add i j⟩

theorem fourStepScaledWindow_diff_add_self_subset (p L : ℕ) (t : ZMod p) :
    let X := fourStepScaledWindow p L t - fourStepScaledWindow p L t
    X + X ⊆ (zmodSymmetricWindow p (2 * (L - 1))).image (fun x => t * x) := by
  dsimp only
  rw [fourStepScaledWindow_diff_eq_image]
  let D := fourStepWindow p L - fourStepWindow p L
  change D.image (fourStepScale t) + D.image (fourStepScale t) ⊆ _
  rw [← Finset.image_add (fourStepScale t)]
  exact image_subset_image
    ((add_subset_add (fourStepWindow_diff_subset p L) (fourStepWindow_diff_subset p L)).trans
      (signedWindow_add_subset p (L - 1)))

private theorem twice_smoothingRadius_le (p M : ℕ) (hM : 0 < M) :
    2 * (smoothingLength p M - 1) ≤ p := by
  simp only [smoothingLength, Nat.add_sub_cancel]
  exact (Nat.mul_le_mul_right _ (show 2 ≤ 8 * M by omega)).trans (Nat.mul_div_le _ _)

theorem smoothingLength_le_modulus (p M : ℕ) (hp : 2 ≤ p) (hM : 0 < M) :
    smoothingLength p M ≤ p := by
  have h := twice_smoothingRadius_le p M hM
  omega

private theorem scaledSecond_product_fibre_le {p : ℕ} [Fact (Nat.Prime p)]
    (A B : Finset (ZMod p)) {t : ZMod p} (ht : t ≠ 0) (k : ZMod p) :
    ((A ×ˢ B.image (fun x => t * x)).filter fun z => z.1 * z.2 = k).card ≤
      ((A ×ˢ B).filter fun z => z.1 * z.2 = k / t).card := by
  let f (z : ZMod p × ZMod p) := (z.1, z.2 / t)
  refine card_le_card_of_injOn f ?_ ?_
  · intro z hz
    obtain ⟨hzA, hzB⟩ := mem_product.mp (mem_filter.mp hz).1
    obtain ⟨y, hy, hy'⟩ := mem_image.mp hzB
    have he := (mem_filter.mp hz).2
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hzA, ?_⟩, ?_⟩
    · change z.2 / t ∈ B
      rw [← hy', mul_comm t, mul_div_cancel_right₀ _ ht]
      exact hy
    · change z.1 * (z.2 / t) = k / t
      rw [← mul_div_assoc, he]
  · intro z _ z' _ he
    have hf := congrArg (fun w : ZMod p × ZMod p => w.1) he
    refine Prod.ext hf ?_
    have hs := congrArg (fun w : ZMod p × ZMod p => w.2 * t) he
    simpa only [f, div_mul_cancel₀ _ ht] using hs

/-- One constant and one natural budget bound both nonzero product fibers of the
difference windows. The second bound permits two steps in the dilated window. -/
theorem fourStepSmoothing_product_fibres (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p M N : ℕ) [Fact (Nat.Prime p)], 0 < M → 0 < N →
      ∀ (t : ZMod p), t ≠ 0 →
      let L := smoothingLength p M
      let L' := smoothingLength p N
      let U := fourStepWindow p L
      let V := fourStepScaledWindow p L' t
      let Y := U - U
      let X := V - V
      ∃ K : ℕ, 1 ≤ K ∧ (K : ℝ) ≤ C * (p : ℝ) ^ ε * (1 + (L : ℝ) * L' / p) ∧
        ∀ k : ZMod p, k ≠ 0 →
          ((Y ×ˢ X).filter (fun z => z.1 * z.2 = k)).card ≤ K ∧
          ((Y ×ˢ (X + X)).filter (fun z => z.1 * z.2 = k)).card ≤ K := by
  obtain ⟨C₀, hC₀, hrate⟩ := zmodIntervalProductFiber_card_le_rpow ε hε
  let C := max (4 * C₀) 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨C, hC, ?_⟩
  intro p M N hp hM hN t ht
  let L := smoothingLength p M
  let L' := smoothingLength p N
  let Y := fourStepWindow p L - fourStepWindow p L
  let D := fourStepWindow p L' - fourStepWindow p L'
  let X := fourStepScaledWindow p L' t - fourStepScaledWindow p L' t
  let H := L - 1
  let J := 2 * (L' - 1)
  let B := C * (p : ℝ) ^ ε * (1 + (L : ℝ) * L' / p)
  have hH : H ≤ p := (Nat.le_mul_of_pos_left _ (by decide : 0 < (2 : ℕ))).trans
    (twice_smoothingRadius_le p M hM)
  have hJ : J ≤ p := twice_smoothingRadius_le p N hN
  have hHJ : H * J ≤ p ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul hH hJ
  have hpR : 1 ≤ (p : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).one_le
  have hB : 1 ≤ B := by
    dsimp only [B]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (le_max_right _ _) (Real.one_le_rpow hpR hε.le))
      (le_add_of_nonneg_right (by positivity))
  refine ⟨⌊B⌋₊, Nat.le_floor (by simpa only [Nat.cast_one] using hB),
    Nat.floor_le (zero_le_one.trans hB), ?_⟩
  intro k hk
  have hY : Y ⊆ zmodSymmetricWindow p H := fourStepWindow_diff_subset p L
  have hD : D ⊆ zmodSymmetricWindow p J := by
    refine (fourStepWindow_diff_subset p L').trans ?_
    intro x hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨j, mem_Icc.mpr (by
      have h := mem_Icc.mp hj
      dsimp only [J]
      push_cast
      omega), rfl⟩
  have hfactor :
      C₀ * (1 + 2 * (H : ℝ) * J / p) * (p : ℝ) ^ ε ≤ B := by
    have hHr : (H : ℝ) ≤ L := by exact_mod_cast Nat.sub_le L 1
    have hJr : (J : ℝ) ≤ 2 * (L' : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_left 2 (Nat.sub_le L' 1)
    have hprod : 2 * (H : ℝ) * J ≤ 4 * (L : ℝ) * L' := by
      calc
        _ ≤ (2 * (L : ℝ)) * (2 * (L' : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hHr (by norm_num)) hJr (by positivity) (by positivity)
        _ = _ := by ring
    have hdiv := div_le_div_of_nonneg_right hprod (by positivity : 0 ≤ (p : ℝ))
    have hC₀C : 4 * C₀ ≤ C := le_max_left _ _
    calc
      _ ≤ C₀ * (4 * (1 + (L : ℝ) * L' / p)) * (p : ℝ) ^ ε := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC₀.le) (by positivity)
        have hscale : (4 * (L : ℝ) * L') / p = 4 * ((L : ℝ) * L' / p) := by ring
        rw [hscale] at hdiv
        linarith
      _ = (4 * C₀) * (p : ℝ) ^ ε * (1 + (L : ℝ) * L' / p) := by ring
      _ ≤ B := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC₀C (by positivity)) (by positivity)
  have hfibre (S : Finset (ZMod p))
      (hS : S ⊆ (zmodSymmetricWindow p J).image (fun x => t * x)) :
      ((Y ×ˢ S).filter fun z => z.1 * z.2 = k).card ≤ ⌊B⌋₊ := by
    have hsub :
        (Y ×ˢ S).filter (fun z => z.1 * z.2 = k) ⊆
          (Y ×ˢ (zmodSymmetricWindow p J).image (fun x => t * x)).filter
            (fun z => z.1 * z.2 = k) :=
      filter_subset_filter _ (product_subset_product (Subset.rfl) hS)
    have hscaled := scaledSecond_product_fibre_le Y (zmodSymmetricWindow p J) ht k
    have hcard := (card_le_card hsub).trans hscaled
    exact Nat.le_floor ((Nat.cast_le.mpr hcard).trans
      ((hrate p H J hHJ Y (zmodSymmetricWindow p J) hY Subset.rfl (k / t)
        (div_ne_zero hk ht)).trans hfactor))
  refine ⟨hfibre X ?_, hfibre (X + X) (fourStepScaledWindow_diff_add_self_subset p L' t)⟩
  dsimp only [X]
  rw [fourStepScaledWindow_diff_eq_image]
  exact image_subset_image hD

end KloostermanMoment

end

section

namespace KloostermanMoment

theorem smoothingLength_le_two_div (p M : ℕ) (hM : 1≤M) (hMp : M≤p) :
    (smoothingLength p M : ℝ) ≤ 2*((p:ℝ)/M) := by
  have hMpos : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hMp' : (M:ℝ)≤p := by exact_mod_cast hMp
  have hp0 : 0 ≤ (p:ℝ) := Nat.cast_nonneg _
  have hone : (1:ℝ)≤(p:ℝ)/M :=
    (le_div_iff₀ hMpos).mpr (by simpa only [one_mul] using hMp')
  have hdiv : (p:ℝ)/(8*M)≤(p:ℝ)/M :=
    div_le_div_of_nonneg_left hp0 hMpos (by linarith)
  exact (smoothingLength_upper p M).trans (by linarith)

theorem fourStep_smoothing_normalization (p M N : ℕ) (hM : 1≤M) (hN : 1≤N) :
    (p:ℝ)^4 ≤ (8:ℝ)^4 *
      ((M:ℝ)*(N:ℝ)*(smoothingLength p M:ℝ)*(smoothingLength p N:ℝ))^2 := by
  have hMnat : 0<M := by omega
  have hNnat : 0<N := by omega
  have hMpos : 0<(M:ℝ) := by exact_mod_cast hMnat
  have hNpos : 0<(N:ℝ) := by exact_mod_cast hNnat
  have hM' := (div_le_iff₀ (show 0<(8:ℝ)*M by positivity)).mp
    (smoothingLength_lower p M hMnat)
  have hN' := (div_le_iff₀ (show 0<(8:ℝ)*N by positivity)).mp
    (smoothingLength_lower p N hNnat)
  have hProd : (p:ℝ)^2 ≤ (8:ℝ)^2 *
      ((M:ℝ)*(N:ℝ)*(smoothingLength p M:ℝ)*(smoothingLength p N:ℝ)) := by
    calc
      _ = (p:ℝ)*p := by ring
      _ ≤ ((smoothingLength p M:ℝ)*(8*M))*((smoothingLength p N:ℝ)*(8*N)) :=
        mul_le_mul hM' hN' (by positivity) (by positivity)
      _ = _ := by ring
  calc
    _ = ((p:ℝ)^2)^2 := by ring
    _ ≤ ((8:ℝ)^2*((M:ℝ)*(N:ℝ)*(smoothingLength p M:ℝ)*(smoothingLength p N:ℝ)))^2 :=
      pow_le_pow_left₀ (sq_nonneg _) hProd 2
    _ = _ := by ring

theorem fourStep_primal_smoothing_sizes (p M N : ℕ) (δ : ℝ)
    (hp : 2≤p) (hM : 1≤M) (hN : 1≤N) (hMp : M≤p) (hNp : N≤p)
    (hδ : (1/5:ℝ)≤δ)
    (hMδ : (p:ℝ)^(1/4+δ)≤(M:ℝ)) (hNδ : (p:ℝ)^(1/4+δ)≤(N:ℝ))
    (hprod : (p:ℝ)^(3/4+δ)≤(M:ℝ)*(N:ℝ)) :
    let lenM := smoothingLength p M
    let lenN := smoothingLength p N
    1≤lenM ∧ 1≤lenN ∧
      (lenM:ℝ)≤2*(p:ℝ)^(11/20:ℝ) ∧ (lenN:ℝ)≤2*(p:ℝ)^(11/20:ℝ) ∧
      (lenM:ℝ)*(lenN:ℝ)≤4*(p:ℝ)^(21/20:ℝ) ∧
      (p:ℝ)^4≤(8:ℝ)^4*((M:ℝ)*(N:ℝ)*(lenM:ℝ)*(lenN:ℝ))^2 := by
  have hp1 : (1:ℝ)≤p := by exact_mod_cast (show 1≤p by omega)
  have hp0 : 0<(p:ℝ) := zero_lt_one.trans_le hp1
  have hMpos : 0<(M:ℝ) := by exact_mod_cast (show 0<M by omega)
  have hNpos : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hMn : (p:ℝ)^(9/20:ℝ)≤(M:ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)).trans hMδ
  have hNn : (p:ℝ)^(9/20:ℝ)≤(N:ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)).trans hNδ
  have hprod' : (p:ℝ)^(19/20:ℝ)≤(M:ℝ)*(N:ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)).trans hprod
  have hsingle (U : ℝ) (hU : 0<U) (hu : (p:ℝ)^(9/20:ℝ)≤U) :
      (p:ℝ)/U≤(p:ℝ)^(11/20:ℝ) := by
    apply (div_le_iff₀ hU).mpr
    calc
      _ = (p:ℝ)^(11/20:ℝ)*(p:ℝ)^(9/20:ℝ) := by rw [← Real.rpow_add hp0]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hu (Real.rpow_nonneg hp0.le _)
  have hlenM := smoothingLength_le_two_div p M hM hMp
  have hlenN := smoothingLength_le_two_div p N hN hNp
  have hlenProd : (smoothingLength p M:ℝ)*(smoothingLength p N:ℝ)≤
      4*(p:ℝ)^(21/20:ℝ) := by
    calc
      _ ≤ (2*((p:ℝ)/M))*(2*((p:ℝ)/N)) :=
        mul_le_mul hlenM hlenN (by positivity) (by positivity)
      _ = 4*((p:ℝ)^2/((M:ℝ)*(N:ℝ))) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply (div_le_iff₀ (mul_pos hMpos hNpos)).mpr
        calc
          _ = (p:ℝ)^(21/20:ℝ)*(p:ℝ)^(19/20:ℝ) := by
            rw [← Real.rpow_add hp0]
            norm_num
          _ ≤ _ := mul_le_mul_of_nonneg_left hprod' (Real.rpow_nonneg hp0.le _)
  exact ⟨smoothingLength_pos p M, smoothingLength_pos p N,
    hlenM.trans (mul_le_mul_of_nonneg_left (hsingle M hMpos hMn) (by norm_num)),
    hlenN.trans (mul_le_mul_of_nonneg_left (hsingle N hNpos hNn) (by norm_num)),
    hlenProd,fourStep_smoothing_normalization p M N hM hN⟩

theorem fourStep_primal_window_sizes {p Lm Ln : ℕ} (X Y : ℝ) (hY0 : 0≤Y)
    (hX : X≤2*(Ln:ℝ)) (hY : Y≤2*(Lm:ℝ))
    (hLm : (Lm:ℝ)≤2*(p:ℝ)^(11/20:ℝ)) (hLn : (Ln:ℝ)≤2*(p:ℝ)^(11/20:ℝ))
    (hprod : (Lm:ℝ)*(Ln:ℝ)≤4*(p:ℝ)^(21/20:ℝ)) :
    X≤4*(p:ℝ)^(11/20:ℝ) ∧ Y≤4*(p:ℝ)^(11/20:ℝ) ∧
      X*Y≤16*(p:ℝ)^(21/20:ℝ) := by
  refine ⟨?_,?_,?_⟩
  · linarith
  · linarith
  · calc
      _ ≤ (2*(Ln:ℝ))*(2*(Lm:ℝ)) := mul_le_mul hX hY hY0 (by positivity)
      _ = 4*((Lm:ℝ)*(Ln:ℝ)) := by ring
      _ ≤ 4*(4*(p:ℝ)^(21/20:ℝ)) := mul_le_mul_of_nonneg_left hprod (by norm_num)
      _ = _ := by ring

theorem fourStep_primal_divisor_loss (p C Lm Ln K : ℝ) (hp : 1≤p) (hC : 0≤C)
    (hL : Lm*Ln≤4*p^(21/20:ℝ))
    (hK : K≤C*(1+4*Lm*Ln/p)*p^(1/100:ℝ)+1) :
    K≤(17*C+1)*p^(3/50:ℝ) := by
  have hp0 : 0<p := zero_lt_one.trans_le hp
  have hprod : Lm*Ln/p≤4*p^(1/20:ℝ) := by
    apply (div_le_iff₀ hp0).mpr
    calc
      _ ≤ 4*p^(21/20:ℝ) := hL
      _ = _ := by
        rw [mul_assoc,← Real.rpow_add_one hp0.ne']
        congr 1
        norm_num
  have hprod4 := mul_le_mul_of_nonneg_left hprod (show (0:ℝ)≤4 by norm_num)
  have hpower : (1:ℝ)≤p^(1/20:ℝ) := Real.one_le_rpow hp (by norm_num)
  have hfactor : 1+4*Lm*Ln/p≤17*p^(1/20:ℝ) := by
    have heq : 4*Lm*Ln/p=4*(Lm*Ln/p) := by ring
    rw [heq]
    linarith only [hprod4,hpower]
  have hpow1 : (1:ℝ)≤p^(3/50:ℝ) := Real.one_le_rpow hp (by norm_num)
  calc
    _ ≤ C*(1+4*Lm*Ln/p)*p^(1/100:ℝ)+1 := hK
    _ ≤ C*(17*p^(1/20:ℝ))*p^(1/100:ℝ)+1 := by
      exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfactor hC)
        (Real.rpow_nonneg hp0.le _)) (le_refl _)
    _ = 17*C*(p^(1/20:ℝ)*p^(1/100:ℝ))+1 := by ring
    _ = 17*C*p^(3/50:ℝ)+1 := by
      rw [← Real.rpow_add hp0]
      norm_num
    _ ≤ _ := by linarith only [hpow1]

end KloostermanMoment

end

section

open Finset Matrix
open scoped Pointwise

namespace KloostermanMoment

/-- The actual signed projective trace, uniformly in the multiplier for the near-square-root
range of the frozen size conditions. -/
theorem uniform_four_step_trace :
    ∃ C : ℝ, 0<C ∧ ∀ (p : ℕ) [NeZero p] [Fact p.Prime], p≠2 →
    ∀ (δ : ℝ) (M N : ℕ) (t : ZMod p), t≠0 → (1/5:ℝ)≤δ →
    1≤M → 1≤N → M≤p → N≤p →
    (p:ℝ)^(1/4+δ)≤M → (p:ℝ)^(1/4+δ)≤N → (p:ℝ)^(3/4+δ)≤(M:ℝ)*N →
    let L := smoothingLength p M
    let L' := smoothingLength p N
    let U := fourStepWindow p L
    let V := fourStepScaledWindow p L' t
    |KloostermanProof.fourStepWeightedDifferenceTrace U V| ≤
      ((L:ℝ)^2*(L':ℝ)^2)*(C*(p:ℝ)^(99/50:ℝ)) := by
  obtain ⟨D,hD,hfibres⟩ := fourStepSmoothing_product_fibres (1/100) (by norm_num)
  let c := 17*D+17
  have hc : 0<c := by dsimp [c]; positivity
  refine ⟨fourStepRateConstant c,fourStepRateConstant_pos c hc.le,?_⟩
  intro p _ _ hp δ M N t ht hδ hM hN hMp hNp hMδ hNδ hprod
  let L := smoothingLength p M
  let L' := smoothingLength p N
  let U := fourStepWindow p L
  let V := fourStepScaledWindow p L' t
  let X := V-V
  let Y := U-U
  have hp2 := (Fact.out : p.Prime).two_le
  have hp1 : (1:ℝ)≤p := by exact_mod_cast (Fact.out : p.Prime).one_le
  obtain ⟨hL,hL',hL1,hL2,hLL,_⟩ :=
    fourStep_primal_smoothing_sizes p M N δ hp2 hM hN hMp hNp hδ hMδ hNδ hprod
  have hCU : U.card = L := fourStepWindow_card (smoothingLength_le_modulus p M hp2 hM)
  have hCV : V.card = L' := fourStepScaledWindow_card (smoothingLength_le_modulus p N hp2 hN) ht
  have hUn : U.Nonempty := card_pos.mp (hCU.symm ▸ hL)
  have hVn : V.Nonempty := card_pos.mp (hCV.symm ▸ hL')
  obtain ⟨K,_,hKr,hK⟩ := hfibres p M N hM hN t ht
  have hx : (X.card:ℝ) ≤ 2*(L':ℝ) := by exact_mod_cast fourStepScaledWindow_diff_card_le p L' t
  have hy : (Y.card:ℝ) ≤ 2*(L:ℝ) := by exact_mod_cast fourStepWindow_diff_card_le p L
  obtain ⟨hX,hY,hXY⟩ := fourStep_primal_window_sizes
    (p:=p) (Lm:=L) (Ln:=L') (X.card:ℝ) (Y.card:ℝ) (Nat.cast_nonneg _) hx hy hL1 hL2 hLL
  have hKpow : (K:ℝ)≤(17*D+1)*(p:ℝ)^(3/50:ℝ) := by
    apply fourStep_primal_divisor_loss (p:ℝ) D (L:ℝ) (L':ℝ) K hp1 hD.le hLL
    calc
      _ ≤ D*(p:ℝ)^(1/100:ℝ)*(1+(L:ℝ)*L'/p) := hKr
      _ ≤ D*(1+4*(L:ℝ)*L'/p)*(p:ℝ)^(1/100:ℝ)+1 := by
        have hll0 : 0 ≤ (L:ℝ)*L'/p := by positivity
        have h4 : (L:ℝ)*L'/p ≤ 4*((L:ℝ)*L'/p) := by linarith only [hll0]
        calc
          _ = D*(1+(L:ℝ)*L'/p)*(p:ℝ)^(1/100:ℝ) := by ring
          _ ≤ D*(1+4*((L:ℝ)*L'/p))*(p:ℝ)^(1/100:ℝ) := by gcongr
          _ ≤ D*(1+4*((L:ℝ)*L'/p))*(p:ℝ)^(1/100:ℝ)+1 := by linarith only
          _ = _ := by ring
  have h4 : (4:ℝ) ≤ c := by dsimp [c]; linarith
  have h16 : (16:ℝ) ≤ c := by dsimp [c]; linarith
  have hD1 : 17*D+1 ≤ c := by dsimp [c]; linarith
  have hmain := KloostermanProof.fourStepWeightedDifferenceTrace_rate_abs_le hp U V hUn hVn K c
    (fun s hs => (hK s hs).2) (fun s hs => (hK s hs).1)
    (hX.trans (mul_le_mul_of_nonneg_right h4 (by positivity)))
    (hY.trans (mul_le_mul_of_nonneg_right h4 (by positivity)))
    (hXY.trans (mul_le_mul_of_nonneg_right h16 (by positivity)))
    (hKpow.trans (mul_le_mul_of_nonneg_right hD1 (by positivity)))
  rwa [hCU,hCV] at hmain

end KloostermanMoment

end
