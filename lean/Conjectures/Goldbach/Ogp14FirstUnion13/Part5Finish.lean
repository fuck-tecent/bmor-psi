import Conjectures.Goldbach.Ogp14FirstUnion13.Part5Orbit
import Conjectures.Goldbach.Ogp14FirstUnion13.Part5Dickson
import Conjectures.Goldbach.Ogp14FirstUnion13.Part5Rho
import Conjectures.Goldbach.Ogp14FirstUnion13.Part5AP
import Conjectures.Goldbach.Ogp14FirstUnion13.Part5Many
import Conjectures.Goldbach.Ogp14FirstUnion13.Part5Frob
import Conjectures.Goldbach.Ogp14FirstUnion13.Part5Shear

open Real Filter Finset Matrix OAI.NumberTheory.Transcendence
open scoped Classical Topology
noncomputable section
namespace FirstUnion.Geometry
namespace Auxiliary

-- At the primes 5 and 11 the two discriminants are -4 and -8.
-- By choosing q in the class 5 modulo 8, only the first is a square.
lemma split_five {q : ℕ} [Fact q.Prime] (hq : q % 8 = 5) (A : Shear.M q)
    (hd : A.det = 5) (ht : A.trace = -4) :
    IsSquare (A.trace ^ 2 - 4 * A.det) := by
  have h : IsSquare (-1:ZMod q) := by
    rw [FiniteField.isSquare_neg_one_iff,ZMod.card]
    omega
  rw [hd,ht,show (-4:ZMod q)^2 - 4*5 = -1 * 2^2 by ring]
  exact h.mul ⟨2,sq _⟩

lemma nonsplit_eleven {q : ℕ} [Fact q.Prime] (hq : q % 8 = 5) (A : Shear.M q)
    (hd : A.det = 11) (ht : A.trace = -6) :
    ¬ IsSquare (A.trace ^ 2 - 4 * A.det) := by
  have h : ¬IsSquare (-2:ZMod q) := by
    rw [FiniteField.isSquare_neg_two_iff,ZMod.card]
    simp [hq]
  have ht' : (2:ZMod q) ≠ 0 := by
    have hv : ((2:ℕ):ZMod q) ≠ 0 := by
      rw [ne_eq, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    exact_mod_cast hv
  intro he
  apply h
  obtain ⟨r,hr⟩ := he
  rw [hd,ht] at hr
  refine ⟨r/2,?_⟩
  field_simp
  linear_combination hr

def band (X : ℕ) := (Q X).filter fun q => q % 8 = 5

lemma band_large (r : ℝ) :
    ∀ᶠ X in atTop, ∀ q ∈ band X, r < (q:ℝ) := by
  have t := (tendsto_pow_atTop (α := ℝ) (n := 10) (by decide)).comp (tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [t.eventually (eventually_ge_atTop r)] with X h
  intro q hq
  exact lt_of_le_of_lt h (memQ (mem_filter.mp hq).1).2.1

lemma factor {u : ℝ} (hu : 0 < u) {q : ℕ} (hq : 1 + 1/u < (q:ℝ))
    (hδ : (q:ℝ)⁻¹ ≤ δ {q}) :
    1 / ((q:ℝ)-1) ≤ (1+u)*δ {q} := by
  have h : 1/u < (q:ℝ)-1 := by linarith
  have hq1 := (show 0 < 1/u by positivity).trans h
  have hq0 : 0 < (q:ℝ) := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hδ (by positivity : 0 ≤ 1+u))
  rw [← div_eq_mul_inv,div_le_div_iff₀ hq1 hq0]
  linarith only [(div_lt_iff₀ hu).mp h]

def eligible (q : ℕ) := q.Prime ∧ q % 8 = 5 ∧ 1000000 < q

lemma of_local (H : ℝ) (hH : 0 < H)
    (lower : ∀ q, eligible q → (q:ℝ)⁻¹ ≤ δ {q})
    (upper : ∀ q t, eligible q → eligible t → q < t →
      δ {q,t} ≤ 1 / ((q:ℝ)-1) / ((t:ℝ)-1)) :
    ∀ᶠ X : ℕ in atTop, mass H X (many X) ≤ 0.0005 * H := by
  have big : ∀ᶠ X in atTop, ∀ q ∈ band X, eligible q := by
    filter_upwards [band_large 1000000] with X h
    exact fun q hq => ⟨(memQ (mem_filter.mp hq).1).1,(mem_filter.mp hq).2,
      by exact_mod_cast h q hq⟩
  apply negligible H hH band (fun X => filter_subset _ _)
  · apply tendsto_atTop_mono' _ _ ap_mertens
    filter_upwards [big] with X h
    exact sum_le_sum fun q hq => lower q (h q hq)
  intro c hc
  let u := min 1 (c/3)
  have hu : 0 < u := by unfold u; positivity
  have hu' : (1+u)^2 ≤ 1+c := by
    have h1 : u ≤ 1 := min_le_left ..
    have h2 : u ≤ c/3 := min_le_right ..
    nlinarith
  filter_upwards [big,band_large (1+1/u)] with X h h'
  have step (q t : ℕ) (hq : q ∈ band X) (ht : t ∈ band X) (hlt : q < t) :
      δ {q,t} ≤ (1+c) * δ {q} * δ {t} := by
    have hq' := lower q (h q hq)
    have ht' := lower t (h t ht)
    have hq0 : 0 ≤ δ {q} := (single_bounds (mem_filter.mp hq).1).1
    have ht0 : 0 ≤ δ {t} := (single_bounds (mem_filter.mp ht).1).1
    have ht1 : 0 < (t:ℝ)-1 := by
      have hv := h' t ht
      linarith [show 0 < 1/u by positivity]
    refine (upper _ _ (h q hq) (h t ht) hlt).trans ?_
    rw [div_eq_mul_one_div _ ((t:ℝ)-1)]
    refine (mul_le_mul (factor hu (h' q hq) hq') (factor hu (h' t ht) ht')
      (by positivity) (by positivity)).trans ?_
    rw [show (1+u) * δ {q} * ((1+u)*δ {t}) = (1+u)^2 * δ {q} * δ {t} by ring]
    gcongr
  intro q hq t ht ne
  rcases lt_or_gt_of_ne ne with hlt|hlt
  · exact step q t hq ht hlt
  rw [pair_comm, mul_right_comm]
  exact step t q ht hq hlt

lemma large_image (D : DivisionFamily) (q : ℕ) [hq : Fact q.Prime] (h : eligible q) :
    Shear.big (ρ D q).range := by
  obtain ⟨_,hmod,hq'⟩ := h
  let l : Nat.Primes := ⟨q,hq.out⟩
  have hl : 11 < l.val := by change 11 < q; omega
  obtain ⟨σ,h₁,h₂⟩ := arith_5 P (D l) hl
  obtain ⟨τ,h₃,h₄⟩ := arith_11 P (D l) hl
  let G := (ρ D q).range
  let A : G := ⟨ρ D q σ,σ,rfl⟩
  let B : G := ⟨ρ D q τ,τ,rfl⟩
  have a : A.val.val.det = 5 ∧ A.val.val.trace = -4 := by
    change (ρ D q σ).val.det = 5 ∧ (ρ D q σ).val.trace = -4
    rw [rho_matrix,LinearMap.det_toMatrix',← Matrix.trace_toLin'_eq,Matrix.toLin'_toMatrix']
    exact ⟨h₁,h₂⟩
  have b : B.val.val.det = 11 ∧ B.val.val.trace = -6 := by
    change (ρ D q τ).val.det = 11 ∧ (ρ D q τ).val.trace = -6
    rw [rho_matrix,LinearMap.det_toMatrix',← Matrix.trace_toLin'_eq,Matrix.toLin'_toMatrix']
    exact ⟨h₃,h₄⟩
  have ha := split_five hmod _ a.1 a.2
  have hb := nonsplit_eleven hmod _ b.1 b.2
  exact ⟨dickson G A B ha hb (nonscalar hq' _ (.inl a)) (nonscalar hq' _ (.inr b)) hl,
    B.val,B.property,hb⟩

end Auxiliary

open Auxiliary in
theorem many_bound (H : ℝ) (hH : 0 < H) :
    ∀ᶠ X : ℕ in atTop, mass H X (many X) ≤ 0.0005 * H := by
  let : (Artin.Rational W).IsElliptic := elliptic
  obtain ⟨D,B,hB⟩ := Artin.compatible_family (W := W) P
  apply of_local H hH
  · intro q hq
    let : Fact q.Prime := ⟨hq.1⟩
    have h := large_image D q hq
    rw [single_eq D B hB]
    exact Shear.freq_one _ (Shear.trans _ h) h.1
  intro q t hq ht hlt
  let : Fact q.Prime := ⟨hq.1⟩
  let : Fact t.Prime := ⟨ht.1⟩
  have h := Shear.both _ _ (large_image D q hq) (large_image D t ht) hlt
    (lt_trans (by decide : 3 < 1000000) ht.2.2)
  rw [pair_eq D B hB]
  exact Shear.freq_two _ h

end FirstUnion.Geometry
end
