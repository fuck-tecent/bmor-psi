import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.StableMix

/- Adapted from @zhengjieji, Parts 12, 13, 17 and 28 (108bb05fa).
   Goldbach community proofs, Apache License 2.0.
   https://www.apache.org/licenses/LICENSE-2.0
   A direct sieve for individual residues avoids a finite-index
   hypothesis on the two distinguished units of conductor 20. -/

open NumberField CMGold Finset Filter
open scoped Classical BigOperators Topology
open Seven (oneDegreePrimes mem_oneDegreePrimes oneDegreeBand mem_oneDegreeBand prime_of_prime_norm)

noncomputable section
namespace Twenty
namespace RayBound

variable {T a : ℕ} {R₀ R c C : ℝ} {d : O}

def survivor (A : Finset (Ideal O)) (T : ℕ) (y : QMod d) (v : O) (u : CubeDraw T 8) :=
  weight T v y u * ∏ P ∈ A, (1 - bad T v P u)

lemma survivor_nonneg (A : Finset (Ideal O)) (y : QMod d) (v : O) (u : CubeDraw T 8) :
    0 ≤ survivor A T y v u :=
  mul_nonneg (weight_nonneg _ _ _) (prod_nonneg fun P _ => sub_nonneg.mpr (bad_mem v P u).2)

lemma sieve_bound (hb : Fourth.Budget a R₀) (hR : 1 ≤ R)
    (hr : 4*a*R ≤ Real.log T) (h' : R^a ≤ T)
    (ht : 0 < T) (hu : Uniform T) (hd : d ≠ 0) (hn : nrm d ≤ T)
    (y : QMod d) (v : O) :
    ∑ u, survivor (band R₀ R d) T y v u ≤ 2 * primeDensity (band R₀ R d) := by
  refine Fourth.sieve (ε := 1/(T:ℝ)) (A := band R₀ R d) (w := weight T v y)
    (p := fun P => 1/(P.absNorm:ℝ)) hb hR (filter_subset _ _) ?_
    (bad T v) (fun P _ u _ => bad_mem _ _ _) (fun u _ => weight_nonneg _ _ _) ?_ ?_
  · intro P hP
    have h₂ : (2:ℝ) ≤ P.absNorm := by exact_mod_cast two_le_absNorm_of_prime (band_prime hP)
    refine ⟨⟨by positivity,one_div_le_one_div_of_le (by norm_num) h₂⟩,?_⟩
    gcongr; norm_num
  · exact one_div_le_one_div_of_le (pow_pos (zero_lt_one.trans_le hR) _) h'
  · intro J hJ hc
    exact crt_estimate ht hu hd hn v y hJ (hc.trans hr)

lemma prime_avoids {x : O} (hp : Prime x) (hn : Real.exp R < nrm x)
    {P : Ideal O} (hP : P ∈ band R₀ R d) : x ∉ P := by
  intro h
  have hmax := ((Ideal.span_singleton_prime hp.ne_zero).mpr hp).isMaximal
    (spanI_eq_zero.not.mpr hp.ne_zero)
  have he : spanI x = P := hmax.eq_of_le (Ideal.isPrime_of_prime (band_prime hP)).ne_top
    ((Ideal.span_singleton_le_iff_mem _).mpr h)
  rw [← absNorm_spanI,he] at hn
  exact hn.not_ge ((mem_oneDegreeBand K).mp (mem_filter.mp hP).1).2.2

lemma survivor_prime {x : O} (y : QMod d) (hy : qModMk d x = y)
    (hp : Prime x) (hn : Real.exp R < nrm x) (u : CubeDraw T 8) :
    survivor (band R₀ R d) T y (x - cubeSum u) u =
      (nrm d : ℝ) / Fintype.card (CubeDraw T 8) := by
  have he : (∏ P ∈ band R₀ R d, (1 - bad T (x - cubeSum u) P u)) = 1 := by
    refine prod_eq_one fun P hP => ?_
    rw [bad,sub_add_cancel,ite_eq_right (prime_avoids hp hn hP),sub_zero]
  rw [survivor,he,mul_one,weight,sub_add_cancel,ite_eq_left hy,mul_one]

def centers (T : ℕ) (C : ℝ) := cube K ⌈C * (8 * (T:ℝ)) + 8 * T⌉₊

lemma centers_mem {x : O} (hb : ConeBalanced c C (8 * (T:ℝ)) x) (u : CubeDraw T 8) :
    x - cubeSum u ∈ centers T C := by
  have hs := cubeSum_bound u
  rw [Nat.cast_ofNat] at hs
  exact mem_cube.mpr ((ht_sub_le _ _).trans ((add_le_add hb.1 hs).trans (Nat.le_ceil _)))

lemma centers_card (hC : 0 < C) (ht : 1 ≤ T) :
    ((centers T C).card:ℝ) ≤ (16*C+19)^8 * shellX T := by
  rw [centers,card_cube,deg_eq,cone_degree,Nat.cast_pow,Nat.cast_add,Nat.cast_mul,
    Nat.cast_ofNat,Nat.cast_one,shellX,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,← mul_pow]
  have ht' : (1:ℝ) ≤ T := by exact_mod_cast ht
  have hh := Nat.ceil_lt_add_one (show 0 ≤ C * (8 * (T:ℝ)) + 8 * T by positivity)
  apply pow_le_pow_left₀ (by positivity)
  linarith only [hh,ht',show 0 ≤ C * T by positivity]

lemma count_bound (hb : Fourth.Budget a R₀) (hR : 1 ≤ R)
    (hr : 4*a*R ≤ Real.log T) (h' : R^a ≤ T)
    (ht : 0 < T) (hu : Uniform T) (hd : d ≠ 0) (hn : nrm d ≤ T)
    (y : QMod d) (s : Finset O) (x : O → O) (hi : Set.InjOn x (↑s : Set O))
    (hbal : ∀ i ∈ s, ConeBalanced c C (8 * (T:ℝ)) (x i))
    (hpp : ∀ i ∈ s, Prime (x i)) (hnm : ∀ i ∈ s, Real.exp R < nrm (x i))
    (hy : ∀ i ∈ s, qModMk d (x i) = y) :
    (s.card:ℝ) * nrm d ≤ ((centers T C).card:ℝ) * (2 * primeDensity (band R₀ R d)) := by
  let A := band R₀ R d
  have : Nonempty (CubeSample T) := cubeSample_nonempty ht
  have hcard : 0 < (Fintype.card (CubeDraw T 8):ℝ) := by positivity
  have h (u : CubeDraw T 8) :
      ∑ _i ∈ s, (nrm d:ℝ) / Fintype.card (CubeDraw T 8) ≤
        ∑ v ∈ centers T C, survivor A T y v u := by
    refine sum_le_sum_of_injOn (fun i => x i - cubeSum u) ?_ ?_ ?_
      (fun _ _ _ => survivor_nonneg _ _ _ _)
    · exact fun _ h₁ _ h₂ he => hi h₁ h₂ (sub_left_inj.mp he)
    · intro v hv
      obtain ⟨i,h₁,rfl⟩ := mem_image.mp hv
      exact centers_mem (hbal i h₁) u
    · exact fun i h₁ => (survivor_prime y (hy i h₁) (hpp i h₁) (hnm i h₁) u).ge
  calc
    _ = ∑ _u : CubeDraw T 8, ∑ _i ∈ s, (nrm d:ℝ) / Fintype.card (CubeDraw T 8) := by
      rw [sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul]
      field_simp
    _ ≤ ∑ u, ∑ v ∈ centers T C, survivor A T y v u := sum_le_sum fun u _ => h u
    _ = ∑ v ∈ centers T C, ∑ u, survivor A T y v u := sum_comm
    _ ≤ ∑ _v ∈ centers T C, 2 * primeDensity A :=
      sum_le_sum fun v _ => sieve_bound hb hR hr h' ht hu hd hn y v
    _ = _ := by rw [sum_const,nsmul_eq_mul]

end RayBound
end Twenty
end
