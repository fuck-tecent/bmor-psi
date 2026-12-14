import Mathlib

namespace MaynardHarman

open Finset

variable {ι P : Type*} [LinearOrder P]

def LeastFactor (p : P) (s : Multiset P) : Prop := p ∈ s ∧ ∀ q ∈ s, p ≤ q

theorem leastFactor_iff_erase (p : P) (s : Multiset P) :
    LeastFactor p s ↔ p ∈ s ∧ ∀ q ∈ s.erase p, p ≤ q := by
  constructor
  · rintro ⟨hp, h⟩
    exact ⟨hp, fun q hq => h q (Multiset.mem_of_mem_erase hq)⟩
  · rintro ⟨hp, h⟩
    refine ⟨hp, fun q hq => ?_⟩
    rw [← Multiset.cons_erase hp] at hq
    rcases Multiset.mem_cons.mp hq with rfl | hq
    · exact le_rfl
    · exact h _ hq

theorem leastFactor_unique {p q : P} {s : Multiset P}
    (hp : LeastFactor p s) (hq : LeastFactor q s) : p = q :=
  le_antisymm (hp.2 q hq.1) (hq.2 p hp.1)

noncomputable def sift (A : Finset ι) (f : ι → Multiset P) (e : P → ℝ) (z : ℝ) : Finset ι := by
  classical exact A.filter fun a => ∀ p ∈ f a, z < e p

noncomputable def band (A : Finset ι) (f : ι → Multiset P) (e : P → ℝ) (w z : ℝ) : Finset P := by
  classical exact (A.biUnion (fun a => (f a).toFinset)).filter (fun p => w < e p ∧ e p ≤ z)

noncomputable def fiber (A : Finset ι) (f : ι → Multiset P) (p : P) : Finset ι := by
  classical exact A.filter fun a => LeastFactor p (f a)

omit [LinearOrder P] in
private theorem sift_subset (A : Finset ι) (f : ι → Multiset P) (e : P → ℝ)
    {w z : ℝ} (hwz : w ≤ z) : sift A f e z ⊆ sift A f e w := by
  classical
  intro a ha
  obtain ⟨hA, h⟩ := (@Finset.mem_filter _ _ _ _ _).mp ha
  exact (@Finset.mem_filter _ _ _ _ _).mpr ⟨hA, fun p hp => hwz.trans_lt (h p hp)⟩

private theorem sift_diff_eq [DecidableEq ι] (A : Finset ι) (f : ι → Multiset P) (e : P → ℝ)
    (he : Monotone e) (w z : ℝ) :
    sift A f e w \ sift A f e z = (band A f e w z).biUnion (fiber A f) := by
  classical
  ext a
  constructor
  · intro h
    rcases mem_sdiff.mp h with ⟨hlo, hhi⟩
    rcases (@Finset.mem_filter _ _ _ _ _).mp hlo with ⟨ha, hl⟩
    have hbad : ¬∀ p ∈ f a, z < e p :=
      fun h0 => hhi ((@Finset.mem_filter _ _ _ _ _).mpr ⟨ha, h0⟩)
    push Not at hbad
    obtain ⟨q, hq, hqz⟩ := hbad
    let F := (f a).toFinset
    have hqF : q ∈ F := Multiset.mem_toFinset.mpr hq
    have hne : F.Nonempty := ⟨q, hqF⟩
    let p := F.min' hne
    have hp : p ∈ f a := Multiset.mem_toFinset.mp (F.min'_mem hne)
    have hmin : ∀ r ∈ f a, p ≤ r := fun _ hr => F.min'_le _ (Multiset.mem_toFinset.mpr hr)
    exact mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨mem_biUnion.mpr
      ⟨a, ha, Multiset.mem_toFinset.mpr hp⟩, hl p hp, (he (hmin q hq)).trans hqz⟩,
      (@Finset.mem_filter _ _ _ _ _).mpr ⟨ha, hp, hmin⟩⟩
  · intro h
    obtain ⟨p, hb, hf⟩ := mem_biUnion.mp h
    obtain ⟨_, hw, hz⟩ := mem_filter.mp hb
    obtain ⟨ha, hp, hmin⟩ := (@Finset.mem_filter _ _ _ _ _).mp hf
    refine mem_sdiff.mpr ⟨(@Finset.mem_filter _ _ _ _ _).mpr
      ⟨ha, fun q hq => hw.trans_le (he (hmin q hq))⟩, ?_⟩
    intro hh
    exact hz.not_gt (((@Finset.mem_filter _ _ _ _ _).mp hh).2 p hp)

theorem buchstab (A : Finset ι) (f : ι → Multiset P) (e : P → ℝ) (he : Monotone e)
    {w z : ℝ} (hwz : w ≤ z) {M : Type*} [AddCommMonoid M] (v : ι → M) :
    ∑ a ∈ sift A f e z, v a + ∑ p ∈ band A f e w z, ∑ a ∈ fiber A f p, v a =
      ∑ a ∈ sift A f e w, v a := by
  classical
  have hdis : (↑(band A f e w z) : Set P).PairwiseDisjoint (fiber A f) := by
    intro p _ q _ hpq
    apply Finset.disjoint_left.mpr
    intro a hp hq
    exact hpq (leastFactor_unique ((@Finset.mem_filter _ _ _ _ _).mp hp).2
      ((@Finset.mem_filter _ _ _ _ _).mp hq).2)
  have h := Finset.sum_sdiff (f := v) (sift_subset A f e hwz)
  rw [sift_diff_eq A f e he, Finset.sum_biUnion hdis, add_comm] at h
  exact h

theorem fiber_strict_add_repeat (A : Finset ι) (f : ι → Multiset P) (p : P)
    {M : Type*} [AddCommMonoid M] (v : ι → M) :
    (∑ a ∈ A.filter (fun a => p ∈ f a ∧ ∀ q ∈ (f a).erase p, p < q), v a) +
    (∑ a ∈ (fiber A f p).filter (fun a => p ∈ (f a).erase p), v a) =
      ∑ a ∈ fiber A f p, v a := by
  classical
  let B := fiber A f p
  have hs : A.filter (fun a => p ∈ f a ∧ ∀ q ∈ (f a).erase p, p < q) =
      B.filter (fun a => p ∉ (f a).erase p) := by
    ext a
    simp only [mem_filter, B, fiber, leastFactor_iff_erase]
    constructor
    · rintro ⟨hA, hp, hlt⟩
      exact ⟨⟨hA, hp, fun q hq => (hlt q hq).le⟩, fun h => (hlt p h).false⟩
    · rintro ⟨⟨hA, hp, hle⟩, hnot⟩
      exact ⟨hA, hp, fun q hq => lt_of_le_of_ne (hle q hq) (fun e => hnot (e ▸ hq))⟩
  rw [hs, add_comm]
  exact Finset.sum_filter_add_sum_filter_not B (fun a => p ∈ (f a).erase p) v

noncomputable def sump (A : Finset ι) (f : ι → Multiset P) (e : P → ℝ)
    (l u : ℝ) (w : ι → ℝ) : ℝ :=
  ∑ p ∈ band A f e l u, ∑ a ∈ fiber A f p, w a

noncomputable def siftMass (A : Finset ι) (f : ι → Multiset P) (e : P → ℝ)
    (z : ℝ) (w : ι → ℝ) : ℝ := ∑ a ∈ sift A f e z, w a

theorem abs_sump_le (A : Finset ι) (f : ι → Multiset P) (e : P → ℝ)
    (l u : ℝ) (w : ι → ℝ) : |sump A f e l u w| ≤ sump A f e l u (fun a => |w a|) := by
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply Finset.sum_le_sum
  intro p _
  exact Finset.abs_sum_le_sum_abs ..

def lowerCut (n k : ℕ) (ε : ℝ) : ℝ := n - 3 * (k : ℝ) - 4*ε

noncomputable def upperCut (n : ℕ) (ε : ℝ) : ℝ := (n : ℝ) * (1/2 + ε)

def buffer (n : ℕ) (ε : ℝ) : Prop := 0 < ε ∧ ((n : ℝ) + 1) * ε ≤ 1 / 100

theorem positive_buffer (n : ℕ) : ∃ ε : ℝ, buffer n ε := by
  refine ⟨(1 / 100) / ((n : ℝ) + 1), by positivity, ?_⟩
  rw [mul_comm, div_mul_cancel₀ _ (by positivity : (n : ℝ) + 1 ≠ 0)]

private theorem buffer_le {n : ℕ} {ε : ℝ} (hε : buffer n ε) : ε ≤ 1 / 100 := by
  nlinarith [hε.2, mul_nonneg (Nat.cast_nonneg n : 0 ≤ (n : ℝ)) hε.1.le]

theorem upper_lt_lower_of_six {n k : ℕ} (h : 6*k < n) {ε : ℝ} (hε : buffer n ε) :
    upperCut n ε < lowerCut n k ε := by
  have hgap : (6:ℝ)*k+1 ≤ (n:ℝ) := by exact_mod_cast h
  dsimp [lowerCut, upperCut]
  nlinarith [hε.2, buffer_le hε]

theorem band_empty_of_six (A : Finset ι) (f : ι → Multiset P) (e : P → ℝ)
    {n k : ℕ} (h : 6*k < n) {ε : ℝ} (hε : buffer n ε) :
    band A f e (lowerCut n k ε) (upperCut n ε) = ∅ := by
  apply Finset.filter_eq_empty_iff.mpr
  intro p _ hband
  exact (upper_lt_lower_of_six h hε).not_ge (hband.1.trans_le hband.2).le

theorem typeII_of_strict_band {n k : ℕ} (h : 4*k < n) {ε x : ℝ} (hε : buffer n ε)
    (hx : lowerCut n k ε < x ∧ x ≤ upperCut n ε) :
    (k : ℝ) + ε ≤ x ∧ x ≤ (n : ℝ) - 2*k - ε := by
  have hgap : (4:ℝ)*k+1 ≤ (n:ℝ) := by exact_mod_cast h
  rcases hx with ⟨h1, h2⟩
  dsimp [lowerCut] at h1
  dsimp [upperCut] at h2
  constructor <;> nlinarith [hε.2, buffer_le hε]

theorem factor_count_in_band {n k : ℕ} (hk : 1 ≤ k) (hn : 4*k ≤ n) {ε : ℝ}
    (hε : buffer n ε) (v : Multiset ℝ) (hsum : (n : ℝ)-1/4 ≤ v.sum ∧ v.sum ≤ (n : ℝ)+1/4)
    (hall : ∀ x ∈ v, lowerCut n k ε ≤ x) (hwit : ∃ x ∈ v, x ≤ upperCut n ε) :
    v.card = 2 ∨ v.card = 3 ∨ v.card = 4 := by
  have hkn : (4:ℝ)*k ≤ (n:ℝ) := by exact_mod_cast hn
  have hkR : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hlo : 0 ≤ lowerCut n k ε := by unfold lowerCut; linarith [buffer_le hε]
  have h5 : (n : ℝ)+1/4 < 5*lowerCut n k ε := by unfold lowerCut; linarith [buffer_le hε]
  have hu : upperCut n ε < (n : ℝ)-1/4 := by unfold upperCut; nlinarith [hε.2,hε.1]
  obtain ⟨x,hx,hxu⟩ := hwit
  have hpos : 0 < v.card := Multiset.card_pos.mpr (fun h => by simp [h] at hx)
  have hnotone : v.card ≠ 1 := by
    intro h1
    obtain ⟨y,rfl⟩ := Multiset.card_eq_one.mp h1
    have hxy : x = y := Multiset.mem_singleton.mp hx
    have hy := hsum.1
    simp only [Multiset.sum_singleton] at hy
    linarith
  have hcard : v.card < 5 := by
    by_contra! h
    have hR : (5:ℝ) ≤ v.card := by exact_mod_cast h
    have hv : (v.card : ℝ)*lowerCut n k ε ≤ v.sum := by simpa only [nsmul_eq_mul] using Multiset.card_nsmul_le_sum hall
    linarith [mul_le_mul_of_nonneg_right hR hlo, hsum.2]
  omega

theorem critical_edges {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : buffer (4*k) ε) :
    let l := lowerCut (4*k) k ε
    let m := (k : ℝ) + ε
    let t := (2 : ℝ)*k - ε
    let u := upperCut (4*k) ε
    l ≤ m ∧ m ≤ t ∧ t ≤ u ∧ m - l = 5*ε ∧ u - t = (4*(k:ℝ)+1)*ε := by
  dsimp [lowerCut, upperCut]
  push_cast
  have hkR : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : 0 ≤ (k:ℝ) := by positivity
  refine ⟨?_,?_,?_,?_,?_⟩
  · linarith [hε.1]
  · linarith [buffer_le hε]
  · nlinarith [mul_nonneg hk0 hε.1.le, hε.1]
  · ring
  · ring

theorem critical_mass_identity (A : Finset ι) (f : ι → Multiset P) (e : P → ℝ) (he : Monotone e)
    {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : buffer (4*k) ε) (v : ι → ℝ) :
    let l := lowerCut (4*k) k ε
    let m := (k : ℝ) + ε
    let t := (2:ℝ)*k - ε
    let u := upperCut (4*k) ε
    siftMass A f e u v = siftMass A f e l v -
      sump A f e m t v - sump A f e l m v - sump A f e t u v := by
  obtain ⟨h₁, h₂, h₃, _, _⟩ := critical_edges hk hε
  dsimp only
  unfold siftMass sump
  linarith only [buchstab A f e he h₁ v, buchstab A f e he h₂ v, buchstab A f e he h₃ v]

theorem critical_comparison_bound (A : Finset ι) (f : ι → Multiset P) (e : P → ℝ) (he : Monotone e)
    {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : buffer (4*k) ε) (v : ι → ℝ) :
    let l := lowerCut (4*k) k ε
    let m := (k : ℝ) + ε
    let t := (2:ℝ)*k - ε
    let u := upperCut (4*k) ε
    |siftMass A f e u v| ≤ |siftMass A f e l v| + |sump A f e m t v| +
      sump A f e l m (fun a => |v a|) + sump A f e t u (fun a => |v a|) := by
  dsimp only
  rw [critical_mass_identity A f e he hk hε v]
  refine (abs_sub _ _).trans ?_
  refine (add_le_add (abs_sub _ _) (abs_sump_le ..)).trans ?_
  exact add_le_add (add_le_add (abs_sub _ _) (abs_sump_le ..)) le_rfl

open scoped NumberField
open UniqueFactorizationMonoid

variable {K : Type*} [Field K] [NumberField K]

noncomputable def idealNormFactors (I : Ideal (𝓞 K)) : Multiset ℕ :=
  (normalizedFactors I).map Ideal.absNorm

theorem mem_idealNormFactors {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) {d : ℕ} :
    d ∈ idealNormFactors I ↔ ∃ P : Ideal (𝓞 K), P ≠ ⊥ ∧ P.IsPrime ∧ P ∣ I ∧ P.absNorm = d := by
  change d ∈ (normalizedFactors I).map Ideal.absNorm ↔ _
  rw [Multiset.mem_map]
  constructor
  · rintro ⟨P, hP, hr⟩
    obtain ⟨hpp,hdiv⟩ := (mem_normalizedFactors_iff hI).mp hP
    exact ⟨P, hpp.ne_zero, Ideal.isPrime_of_prime hpp, hdiv, hr⟩
  · rintro ⟨P, hne, hp, hd, hr⟩
    exact ⟨P, (mem_normalizedFactors_iff hI).mpr ⟨Ideal.prime_of_isPrime hne hp, hd⟩, hr⟩

theorem prod_idealNormFactors {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    (idealNormFactors I).prod = I.absNorm := by
  rw [idealNormFactors, ←map_multiset_prod, associated_iff_eq.mp (prod_normalizedFactors hI)]

noncomputable def exponent (X : ℝ) (d : ℕ) : ℝ := Real.log (d:ℝ) / Real.log X

theorem exponent_monotone {X : ℝ} (hX : 1 < X) : Monotone (exponent X) := by
  intro a b hab
  apply div_le_div_of_nonneg_right _ (Real.log_pos hX).le
  by_cases ha : a = 0
  · subst a
    by_cases hb : b = 0
    · simp [hb]
    · simp only [Nat.cast_zero, Real.log_zero]
      exact Real.log_nonneg (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hb))
  · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero ha) (by exact_mod_cast hab)

theorem ideal_exponents_sum (X : ℝ) {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    ((idealNormFactors I).map (exponent X)).sum = exponent X I.absNorm := by
  let s := idealNormFactors I
  have h0 : ∀ p ∈ s, p ≠ 0 := by
    intro d hd
    obtain ⟨P,hP,_,_,rfl⟩ := (mem_idealNormFactors hI).mp hd
    exact mt Ideal.absNorm_eq_zero_iff.mp hP
  have hn : ∀ x ∈ s.map (fun p : ℕ => (p : ℝ)), x ≠ 0 := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := Multiset.mem_map.mp hx
    exact_mod_cast h0 p hp
  have hl := Real.log_multiset_prod hn
  rw [← Nat.cast_multiset_prod, show s.prod = I.absNorm from prod_idealNormFactors hI] at hl
  simp only [Multiset.map_map, Function.comp_def] at hl
  change (s.map (fun p : ℕ => Real.log (p : ℝ) / Real.log X)).sum = _
  simp only [exponent, div_eq_mul_inv, Multiset.sum_map_mul_right]
  rw [hl]

noncomputable def siftIdeals (A : Finset (Ideal (𝓞 K))) (X z : ℝ) : Finset (Ideal (𝓞 K)) := by
  classical exact A.filter fun I => ∀ P : Ideal (𝓞 K), P ≠ ⊥ → P.IsPrime → P ∣ I → z < exponent X P.absNorm

theorem siftIdeals_eq (A : Finset (Ideal (𝓞 K))) (hA : ∀ I ∈ A, I ≠ ⊥) (X z : ℝ) :
    siftIdeals A X z = sift A idealNormFactors (exponent X) z := by
  classical
  ext I
  constructor
  · intro h
    obtain ⟨hi, hP⟩ := (@Finset.mem_filter _ _ _ _ _).mp h
    refine (@Finset.mem_filter _ _ _ _ _).mpr ⟨hi, fun p hp => ?_⟩
    obtain ⟨q,hq,hpr,hd,rfl⟩ := (mem_idealNormFactors (hA I hi)).mp hp
    exact hP q hq hpr hd
  · intro h
    obtain ⟨hi, hp⟩ := (@Finset.mem_filter _ _ _ _ _).mp h
    refine (@Finset.mem_filter _ _ _ _ _).mpr ⟨hi,fun P hne hpr hd => ?_⟩
    exact hp P.absNorm ((mem_idealNormFactors (hA I hi)).mpr ⟨P,hne,hpr,hd,rfl⟩)

theorem ideal_buchstab (A : Finset (Ideal (𝓞 K))) (hA : ∀ I ∈ A, I ≠ ⊥)
    {X w z : ℝ} (hX : 1 < X) (hwz : w ≤ z) (v : Ideal (𝓞 K) → ℝ) :
    ∑ I ∈ siftIdeals A X z, v I +
      ∑ p ∈ band A idealNormFactors (exponent X) w z, ∑ I ∈ fiber A idealNormFactors p, v I =
      ∑ I ∈ siftIdeals A X w, v I := by
  rw [siftIdeals_eq A hA X z, siftIdeals_eq A hA X w]
  exact buchstab A _ _ (exponent_monotone hX) hwz v

theorem strict_ideal_cell {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) {X : ℝ} (hX : 1 < X)
    {n k : ℕ} (hk : 1 ≤ k) (h4 : 4*k < n) {ε : ℝ} (hε : buffer n ε)
    {p : ℕ} (hp : LeastFactor p (idealNormFactors I))
    (hband : lowerCut n k ε < exponent X p ∧ exponent X p ≤ upperCut n ε)
    (hsize : (n : ℝ)-1/4 ≤ exponent X I.absNorm ∧ exponent X I.absNorm ≤ (n : ℝ)+1/4) :
    ((k : ℝ)+ε ≤ exponent X p ∧ exponent X p ≤ (n : ℝ)-2*k-ε) ∧
      ((normalizedFactors I).card = 2 ∨ (normalizedFactors I).card = 3 ∨ (normalizedFactors I).card = 4) := by
  refine ⟨typeII_of_strict_band h4 hε hband, ?_⟩
  have hsum := hsize
  rw [← ideal_exponents_sum X hI] at hsum
  have hall : ∀ x ∈ (idealNormFactors I).map (exponent X), lowerCut n k ε ≤ x := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hx
    exact hband.1.le.trans (exponent_monotone hX (hp.2 q hq))
  have hwit := Multiset.mem_map_of_mem (exponent X) hp.1
  simpa only [idealNormFactors, Multiset.card_map] using
    factor_count_in_band hk h4.le hε _ hsum hall ⟨_,hwit,hband.2⟩

end MaynardHarman
