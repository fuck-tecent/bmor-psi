import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.PrimeWindow

namespace RadicalSieve.Mesh
open Finset Filter NumberField CMGold MaynardComparison MaynardIdealAnalytic
open scoped Classical Topology
noncomputable section
variable {m : ℕ}

variable {K : Type} [Field K] [NumberField K] {n H : ℕ} {a c : ℝ}

theorem prime_harmonic (K : Type) [Field K] [NumberField K] :
    ∀ᶠ X : ℝ in atTop, ∀ Y : ℝ, X≤Y → ∀ S : Finset (Ideal (𝓞 K)),
      (∀ P ∈ S, P.absNorm.Prime ∧ X ≤ (P.absNorm:ℝ) ∧ (P.absNorm:ℝ) ≤ Y) →
        ∑ P ∈ S, 1/(P.absNorm:ℝ) ≤
          (100001/100000)/Real.log X * (1 + Real.log Y - Real.log X) := by
  have h := (degree_one_prime_ideal_theorem K).eventually_le_const
    (show (1:ℝ) < 100001/100000 by norm_num)
  obtain ⟨T,hT⟩ := eventually_atTop.mp h
  filter_upwards [eventually_gt_atTop (1:ℝ),eventually_ge_atTop T] with X hX ht
  intro Y hy S hs
  have hp := zero_lt_one.trans hX
  have hl := Real.log_pos hX
  refine harmonic (by positivity) hp hy (fun P hP => (hs P hP).2) ?_
  intro U hU y hu hr
  have he : U ⊆ primes K y := fun P hP =>
    (mem_primes (hp.le.trans hu)).mpr ⟨(hs P (hU hP)).1,hr P hP⟩
  have h₁ : ((primes K y).card:ℝ) * Real.log y / y ≤ 100001/100000 := hT y (ht.trans hu)
  rw [div_le_iff₀ (hp.trans_le hu)] at h₁
  apply (Nat.cast_le.mpr (card_le_card he)).trans
  rw [div_mul_eq_mul_div,le_div_iff₀ hl]
  exact (mul_le_mul_of_nonneg_left (Real.log_le_log hp hu) (Nat.cast_nonneg _)).trans h₁
def stretch (n H : ℕ) (u : ℝ) := (H:ℝ)^(u*n/22)

theorem stretch_top (hn : 0<n) {u : ℝ} (hu : 0<u) :
    Tendsto (fun H : ℕ => stretch n H u) atTop atTop :=
  (tendsto_rpow_atTop (show 0<u*n/22 by positivity)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))

theorem height_pos {u : ℕ} (hu : 0<u) : 0 < height u :=
  div_pos (Nat.cast_pos.mpr hu) (Nat.cast_pos.mpr res_pos)

theorem stretch_log (n : ℕ) (hH : 1<(H:ℝ)) (u : ℕ) :
    Real.log (stretch n H (height u)) =
      (u:ℝ)*(n/(resolution:ℝ)/22 * Real.log H) := by
  rw [stretch, Real.log_rpow (zero_lt_one.trans hH),height]
  ring

theorem mesh_harmonic (K : Type) [Field K] [NumberField K] (hn : 0<n)
    {u : ℕ} (hu : 0<u) :
    ∀ᶠ H : ℕ in atTop, ∀ S : Finset (Ideal (𝓞 K)),
      (∀ P ∈ S, P.absNorm.Prime ∧ height u ≤ ht n H P ∧ ht n H P ≤ height (u+1)) →
      ∑ P ∈ S, 1/(P.absNorm:ℝ) ≤ (10001/10000)/(u:ℝ) := by
  have hl := stretch_top hn (height_pos hu)
  have hr : 0<(resolution:ℝ) := Nat.cast_pos.mpr res_pos
  have he := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul_atTop
    (show (0:ℝ)<n/(resolution:ℝ)/22 by positivity)
  filter_upwards [eventually_gt_atTop (1:ℕ), hl.eventually (prime_harmonic K),
    he.eventually (eventually_ge_atTop (20000:ℝ))] with H hH h hlarge
  intro S hs
  have hH' : 1 < (H:ℝ) := by exact_mod_cast hH
  have hp : (0:ℝ)<u := by exact_mod_cast hu
  have hh : stretch n H (height u) ≤ stretch n H (height (u+1)) :=
    Real.rpow_le_rpow_of_exponent_le hH'.le (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (height_iff.mpr (Nat.le_succ u)) (Nat.cast_nonneg _))
      (by norm_num))
  refine (h _ hh S (fun P hP => ?_)).trans ?_
  · obtain ⟨h₁,h₂,h₃⟩ := hs P hP
    exact ⟨h₁,(le_ht_iff hn hH' (nz h₁) _).mp h₂,(ht_le_iff hn hH' (nz h₁) _).mp h₃⟩
  · rw [stretch_log n hH',stretch_log n hH',Nat.cast_add_one]
    let v := n/(resolution:ℝ)/22 * Real.log H
    change 20000 ≤ v at hlarge
    have hv : 0<v := by linarith
    change (100001/100000)/((u:ℝ)*v) * (1+((u:ℝ)+1)*v-u*v) ≤ 10001/10000/(u:ℝ)
    field_simp
    linarith
def baseline (n H : ℕ) (a c : ℝ) :=
  (c-a)/(n:ℝ) * ((H:ℝ)^n/Real.log H)

theorem baseline_pos (hn : 0<n) (hH : 1<H) (h : a<c) :
    0 < baseline n H a c := by
  have h₀ : 0<Real.log (H:ℝ) := Real.log_pos (by exact_mod_cast hH)
  have hp := sub_pos.mpr h
  have h' : 0<H := by omega
  unfold baseline
  positivity

theorem residual_alg {u : ℕ} (hu : 0<u) (hn : 0<n) (hH : 1<H)
    (ha : 0<a) (hc : a<c) {d : ℝ} (hd : 0<d) :
    (10001/10000)*(1-a/c)*(c*(H:ℝ)^n/d) /
      ((999/1000*height u*n/22)*Real.log H) ≤
      (2203/100)*baseline n H a c * ((resolution:ℝ)/u) * (1/d) := by
  have hc' := ha.trans hc
  have h₀ : 0<Real.log (H:ℝ) := Real.log_pos (by exact_mod_cast hH)
  have hr : 0<(resolution:ℝ) := Nat.cast_pos.mpr res_pos
  have hp := sub_pos.mpr hc
  have h₁ : 0<H := by omega
  rw [show 1-a/c = (c-a)/c by field_simp]
  unfold height baseline
  field_simp
  all_goals norm_num

theorem residual_prime (K : Type) [Field K] [NumberField K] (ha : 0<a) (hc : a<c)
    (hn : 0<n) {u : ℕ} (hu : 0<u) :
    ∀ᶠ H : ℕ in atTop, ∀ (d : ℝ), 0<d → ∀ S : Finset (Ideal (𝓞 K)),
      (∀ P ∈ S, P.absNorm.Prime ∧ 999/1000*height u ≤ ht n H P ∧
        a*(H:ℝ)^n < d*(P.absNorm:ℝ) ∧ d*(P.absNorm:ℝ) ≤ c*(H:ℝ)^n) →
      (S.card:ℝ) ≤ (2203/100)*baseline n H a c * ((resolution:ℝ)/u) * (1/d) := by
  have hc' := ha.trans hc
  obtain ⟨T,hT⟩ := eventually_atTop.mp (count_window K (div_pos ha hc') ((div_lt_one hc').mpr hc))
  have hp := height_pos hu
  have htop := stretch_top hn (show 0<999/1000*height u by positivity)
  filter_upwards [eventually_gt_atTop (1:ℕ),htop.eventually (eventually_ge_atTop T)]
    with H hH ht
  intro d hd S hs
  have hb := baseline_pos hn hH hc
  by_cases he : S.Nonempty
  · let X := c*(H:ℝ)^n/d
    have hH' : 1 < (H:ℝ) := by exact_mod_cast hH
    have hl := Real.log_pos hH'
    have hX (P) (hP : P ∈ S) : (P.absNorm:ℝ) ≤ X := by
      unfold X
      rw [le_div_iff₀ hd,mul_comm]
      exact (hs P hP).2.2.2
    obtain ⟨P,hP⟩ := he
    have h₁ := ((le_ht_iff hn hH' (nz (hs P hP).1) _).mp
      (hs P hP).2.1).trans (hX P hP)
    have hW := hT X (ht.trans h₁) S (fun Q hQ => by
      refine ⟨(hs Q hQ).1,?_,by simpa using hX Q hQ⟩
      have heq : a/c*X = a*(H:ℝ)^n/d := by unfold X;field_simp
      rw [heq,div_lt_iff₀ hd,mul_comm _ d]
      exact (hs Q hQ).2.2.1)
    have he := Real.log_le_log (Real.rpow_pos_of_pos (zero_lt_one.trans hH') _) h₁
    rw [Real.log_rpow (zero_lt_one.trans hH')] at he
    apply le_trans _ (residual_alg hu hn hH ha hc hd)
    rw [le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)).trans hW
  rw [not_nonempty_iff_eq_empty.mp he,card_empty,Nat.cast_zero]
  positivity

end
end RadicalSieve.Mesh
