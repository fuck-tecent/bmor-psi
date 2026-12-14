import Conjectures.Goldbach.Ogp14SixEnergy.Part3Explicit
import Conjectures.Goldbach.Ogp14SixEnergy.PartCover
import Conjectures.Goldbach.Ogp14SixEnergy.PartGlobal
import Conjectures.Goldbach.Ogp14SixEnergy.PartLocal
import Conjectures.Goldbach.Ogp14SixEnergy.PartGroup

section
open OAI.NumberTheory.Transcendence Arith
open Artin Artin.Actions IdealCount FiniteLevel
open scoped Classical
noncomputable section
namespace SixEnergy

open SixFields SixFields.Kummer

def CoverInput {W : WeierstrassCurve ℤ} (P : Fin 6 → (Curve W).Point) :=
  ∀ D : Family P, ∃ N : ℕ, ∀ l : Nat.Primes, N ≤ l.val →
    letI : Fact l.val.Prime := ⟨l.property⟩
    Covered (lineTerm (D l).toLayer).space

-- Ordinary reduction may leave two orbits. The argument below uses their
-- combined degree, so a full image theorem is unnecessary.
theorem cover_input {W : WeierstrassCurve ℤ} [(Rational W).IsElliptic]
    (P : Fin 6 → (Curve W).Point) (hi : Free P) : CoverInput P := by
  intro D
  obtain ⟨N,hN⟩ := global_irred P D
  obtain ⟨M,hM⟩ := saturated hi
  refine ⟨max (max N M) (W.Δ.natAbs + 11),?_⟩
  intro l hl
  let : Fact l.val.Prime := ⟨l.property⟩
  have hl' : 10 < l.val := by omega
  have hg : (red W l.val).Δ ≠ 0 := by
    apply good_delta
    intro hd
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr (delta_nz (W := W))) hd
    omega
  have hs := local_shape (D l) (by omega) hg
  have hu := hN l (by omega) hs
  let ι := Classical.arbitrary (EmbP l)
  obtain ⟨hz,hcov⟩ := group_result (D l).toLayer hl' hu ι (hs ι)
  exact cover_of_dual _ (projection_irred (D l) (by omega) (hM l (by omega)) hu hz) hcov

set_option maxHeartbeats 800000 in
theorem fields {W : WeierstrassCurve ℤ} [(Rational W).IsElliptic]
    (P : Fin 6 → (Curve W).Point) (hcover : CoverInput P) :
    ∃ C : ℝ, ∃ L : ℕ, ∀ l : ℕ, l.Prime → L ≤ l →
      ∃ n : ℕ, ∃ F : Fin n → NF, n ≤ 2 ∧
      (∑ j, deg (F j)) = ((l:ℝ)+1)*mult l ∧
      (∀ j, height (F j) ≤ deg (F j)*(Real.log l+C)) ∧
      ∀ p : ℕ, p.Prime → L ≤ p → p ≠ l → ¬ Cutoff.ok P l p → mult l ≤ ∑ j, ones (F j) p := by
  obtain ⟨D,B,hB⟩ := compatible_family P
  obtain ⟨N,hN⟩ := hcover D
  obtain ⟨b,M,hb,hM⟩ := normal_different P D
  refine ⟨Real.log b, max (max N M) (B.sup id + 1), fun l hl hL => ?_⟩
  let a : Nat.Primes := ⟨l,hl⟩
  let : Fact a.val.Prime := ⟨hl⟩
  let t := Artin.Actions.lineTerm (D a).toLayer
  have hs : t.space.size = ((l:ℝ)+1)*mult l := line_size _
  obtain ⟨hNM,_⟩ := max_le_iff.mp hL
  obtain ⟨hn,hm⟩ := max_le_iff.mp hNM
  obtain ⟨o,ho⟩ := two_fields t.space (hN a hn)
  refine ⟨o.n,fun j => nf (o.K j),ho,o.size.trans hs,fun j =>
    descend_height t.space l b hl.pos hb (hM a hm) (o.K j) (o.contains j),?_⟩
  intro p hpr hlarge hpl hbad
  let q : Nat.Primes := ⟨p,hpr⟩
  have hq : q.val ∉ B := by
    intro h
    have hle : p ≤ B.sup id := Finset.le_sup (f := id) h
    omega
  obtain ⟨hu,hf⟩ := (hB q hq).2 a (fun eq => hpl (congrArg Subtype.val eq))
  have hram : UnramifiedAt q (fun σ => t.space.ρ σ = 1) :=
    fun ι s h => t.factors _ (hu ι s h)
  exact (line_lower (D a).toLayer (hf.mp hbad)).trans_eq (o.fixed q hram)

end SixEnergy

end
end
section
open Artin FiniteLevel IdealCount SixShift Filter Real Finset
open scoped Classical
noncomputable section
namespace SixEnergy
variable {W : WeierstrassCurve ℤ} [(Rational W).IsElliptic]
    (P : Fin 6 → (Curve W).Point) (hi : Free P)
include hi

theorem test_sum (u : ℝ) (hu : 0 < u) :
    ∃ C : ℝ, 0 < C ∧ ∃ L : ℕ, ∀ (l : ℕ), l.Prime → L ≤ l →
      ∀ τ : ℝ, 1 ≤ u*τ → ∀ S : Finset ℕ,
      (∀ p ∈ S, p.Prime ∧ L ≤ p ∧ p ≠ l ∧ ¬ Cutoff.ok P l p) →
      2 * (∑ p ∈ S, log p / √p * SixShift.test u τ (log p)) ≤
        ((l:ℝ)+1)*(log l+C) + C * exp (2*τ) / mult l := by
  obtain ⟨B,L,hF⟩ := fields P (cover_input P hi)
  obtain ⟨C,hC,h⟩ := four_tents u hu poly_nonneg
  refine ⟨|B|+2*C,by positivity,L,fun l hl hL τ ht S hS => ?_⟩
  obtain ⟨n,F,hn,hdeg,hdisc,hones⟩ := hF l hl hL
  apply le_of_mul_le_mul_left _ (mult_pos hl)
  rw [mul_left_comm, mul_sum]
  refine le_trans (b := 2 * ∑ p ∈ S, (∑ j, ones (F j) p) *
    (log p / √p * SixShift.test u τ (log p))) (mul_le_mul_of_nonneg_left (sum_le_sum (fun p hp => ?_))
    (by norm_num : (0:ℝ) ≤ 2)) ?_
  · obtain ⟨hpr,hle,hne,hf⟩ := hS p hp
    exact mul_le_mul_of_nonneg_right (hones p hpr hle hne hf)
      (mul_nonneg (div_nonneg (log_nonneg (by exact_mod_cast hpr.one_le)) (by positivity))
        (test_nonneg ..))
  simp only [sum_mul]
  rw [sum_comm, mul_sum]
  refine le_trans (sum_le_sum (fun j _ => (h (F j) τ ht S).trans
    (add_le_add (hdisc j) le_rfl))) ?_
  rw [sum_add_distrib, ← sum_mul, ← mul_sum, sum_add_distrib, hdeg, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add (mult l),mul_div_cancel₀ _ (mult_pos hl).ne']
  have hn' : (n:ℝ) ≤ 2 := by exact_mod_cast hn
  have hpos := mult_pos hl
  linarith only [mul_le_mul_of_nonneg_left (le_abs_self B)
    (mul_nonneg (show 0 ≤ (l:ℝ)+1 by positivity) hpos.le),
    mul_nonneg (abs_nonneg B) (exp_pos (2*τ)).le,
    mul_le_mul_of_nonneg_right hn' (show 0 ≤ C * exp (2*τ) by positivity),
    show 0 ≤ C * ((l:ℝ)+1) * mult l by positivity]

theorem small_fibre :
    ∃ C : ℝ, 0 < C ∧ ∃ L : ℕ, ∀ᶠ x : ℝ in atTop, ∀ (l : ℕ), l.Prime →
      L ≤ l → log l ≤ x/4 → ∀ S : Finset ℕ,
      (∀ p ∈ S, p.Prime ∧ x-1 < log p ∧ log p ≤ x ∧ ¬ Cutoff.ok P l p) →
      (∑ p ∈ S, w p) ≤ C * ((l:ℝ)*log l / exp (x/2) + 1/(l:ℝ)^2) := by
  obtain ⟨C,hC,L,h⟩ := test_sum P hi (1/2) (by norm_num)
  refine ⟨12*exp (1/2)*(4+C),by positivity,max L ⌈exp C⌉₊,?_⟩
  filter_upwards [eventually_ge_atTop (8:ℝ)] with x hx
  intro l hl hL hlog S hS
  obtain ⟨hL,hceil⟩ := max_le_iff.mp hL
  have hc := (le_log_iff_exp_le (by exact_mod_cast hl.pos : 0 < (l:ℝ))).mpr
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr hceil))
  have ht := h l hl hL (x/4) (by linarith) S (by
    intro p hp
    obtain ⟨hpr,ha,_,hfail⟩ := hS p hp
    have hlt : l < p := by
      have he := (Real.log_lt_log_iff (by exact_mod_cast hl.pos : 0 < (l:ℝ))
        (by exact_mod_cast hpr.pos : 0 < (p:ℝ))).mp (by linarith)
      exact_mod_cast he
    exact ⟨hpr,hL.trans hlt.le,hlt.ne',hfail⟩)
  rw [show 2*(x/4) = x/2 by ring] at ht
  apply le_of_mul_le_mul_left _ (exp_pos (x/2))
  have hstep := sum_le_sum (s := S) (fun p hp =>
    fourth_tent (hS p hp).1 (hS p hp).2.1 (hS p hp).2.2.1)
  rw [← mul_sum, ← mul_sum, ← mul_sum] at hstep
  refine hstep.trans ((mul_le_mul_of_nonneg_left
    (ht.trans (fibre_cost hC (exp_pos _) hl hc)) (by positivity)).trans_eq ?_)
  have hpos := exp_pos (x/2)
  field_simp

end SixEnergy

end
end
open Artin FiniteLevel Real Filter Finset
open scoped Classical
noncomputable section
namespace SixEnergy

/-- Partition the logarithmic window into unit intervals. All thresholds
are independent of the choice of witnesses. -/
theorem unit_windows {R : ℕ → ℕ → Prop} {ε : ℝ} (he : 0 < ε)
    (h : ∀ᶠ x : ℝ in atTop, ∀ (S : Finset ℕ) (f : ℕ → ℕ),
      (∀ p ∈ S, x-1 < log p ∧ log p ≤ x ∧ R p (f p)) → (∑ p ∈ S, w p) ≤ ε/2) :
    ∀ᶠ H : ℝ in atTop, ∀ᶠ x : ℝ in atTop, ∀ (S : Finset ℕ) (f : ℕ → ℕ),
      (∀ p ∈ S, x-H < log p ∧ log p ≤ x ∧ R p (f p)) → (∑ p ∈ S, w p) ≤ ε * H := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop (1:ℝ)] with H hH
  filter_upwards [eventually_ge_atTop (N+H)] with x hx
  intro S f hS
  let j := fun p : ℕ => ⌊x-log p⌋₊
  have hj : ∀ p ∈ S, j p ∈ range ⌈H⌉₊ := by
    intro p hp
    obtain ⟨ha,hb,_⟩ := hS p hp
    apply mem_range.mpr
    have heq : (j p : ℝ) ≤ x - log p := Nat.floor_le (sub_nonneg.mpr hb)
    exact_mod_cast (show (j p : ℝ) < ↑⌈H⌉₊ by linarith [Nat.le_ceil H])
  rw [← sum_fiberwise_of_maps_to hj]
  calc
    _ ≤ ∑ _i ∈ range ⌈H⌉₊, ε/2 := by
      refine sum_le_sum fun i hi => ?_
      have hiH := Nat.lt_ceil.mp (mem_range.mp hi)
      apply hN (x-i) (by linarith) _ f
      intro p hp
      obtain ⟨hp',rfl⟩ := mem_filter.mp hp
      obtain ⟨_,hb,hr⟩ := hS p hp'
      have hle : (j p : ℝ) ≤ x - log p := Nat.floor_le (sub_nonneg.mpr hb)
      have hlt : x - log p < (j p : ℝ) + 1 := Nat.lt_floor_add_one _
      exact ⟨by linarith, by linarith, hr⟩
    _ ≤ ε * H := by
      rw [sum_const,card_range,nsmul_eq_mul]
      have hce : (⌈H⌉₊ : ℝ) ≤ 2*H := by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ H)]
      exact (mul_le_mul_of_nonneg_right hce (half_pos he).le).trans_eq (by ring)

lemma sum_witness_cost (x A : ℝ) (S : Finset ℕ)
    (h : ∀ l ∈ S, l.Prime ∧ (l:ℝ) ≤ exp (x/4 - A)) :
    (∑ l ∈ S, (l:ℝ)*log l / exp (x/2)) ≤ log 4 * exp (-(2*A)) := by
  let Z := exp (x/4-A)
  have hh : S ⊆ (Ioc 0 ⌊Z⌋₊).filter Nat.Prime :=
    fun l hl => mem_filter.mpr ⟨mem_Ioc.mpr ⟨(h _ hl).1.pos,Nat.le_floor (h _ hl).2⟩,(h _ hl).1⟩
  have hθ : (∑ l ∈ S, log l) ≤ log 4 * Z := by
    refine le_trans ?_ (Chebyshev.theta_le_log4_mul_x (show 0 ≤ Z from (exp_pos _).le))
    exact sum_le_sum_of_subset_of_nonneg hh (fun l hl _ => log_nonneg
      (by exact_mod_cast (mem_filter.mp hl).2.one_le))
  rw [← sum_div]
  calc
    _ ≤ (∑ l ∈ S, Z*log l) / exp (x/2) := by
      refine div_le_div_of_nonneg_right (sum_le_sum fun l hl => ?_) (exp_pos _).le
      exact mul_le_mul_of_nonneg_right (h _ hl).2 (log_nonneg (by exact_mod_cast (h _ hl).1.one_le))
    _ ≤ Z * (log 4 * Z) / exp (x/2) := by
      rw [← mul_sum]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hθ (exp_pos _).le) (exp_pos _).le
    _ = _ := by
      rw [mul_left_comm, mul_div_assoc]
      unfold Z
      rw [← exp_add, ← exp_sub]
      ring_nf

lemma witness_cutoff {p l : ℕ} {x A : ℝ} (hp : p.Prime) (hu : log p ≤ x)
    (hs : (l:ℝ) / (p:ℝ)^((1:ℝ)/4) < exp (-A)) : (l:ℝ) ≤ exp (x/4 - A) := by
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hl := (div_lt_iff₀ (Real.rpow_pos_of_pos hp0 _)).mp hs
  rw [Real.rpow_def_of_pos hp0, ← exp_add] at hl
  exact hl.le.trans (exp_le_exp.mpr (by linarith))

set_option maxHeartbeats 600000 in
theorem small {W : WeierstrassCurve ℤ} [(Rational W).IsElliptic]
    (P : Fin 6 → (Curve W).Point) (_hj : NonCM W) (hi : Free P) {ε : ℝ} (he : 0 < ε) :
    ∃ m₀ : ℕ, ∃ A₀ : ℝ, ∀ m ≥ m₀, ∀ A ≥ A₀, ∀ᶠ H : ℝ in atTop, ∀ᶠ x : ℝ in atTop,
      ∀ (S : Finset ℕ) (f : ℕ → ℕ),
      (∀ p ∈ S, p.Prime ∧ x-H < log p ∧ log p ≤ x ∧ (f p).Prime ∧ m < f p ∧
        ¬ Cutoff.ok P (f p) p ∧ scale f p < exp (-A)) → (∑ p ∈ S, w p) ≤ ε * H := by
  obtain ⟨C,hC,L,hf⟩ := small_fibre P hi
  let δ := ε / (4*C)
  have hδ : 0 < δ := by unfold δ; positivity
  have hs : Summable (fun n : ℕ => 1 / (n:ℝ)^2) := Real.summable_one_div_nat_pow.mpr (by decide)
  obtain ⟨T,hT⟩ := summable_iff_vanishing_norm.mp hs δ hδ
  refine ⟨max L (T.sup id),max 0 (log (log 4 / δ)),fun m hm A hA => ?_⟩
  obtain ⟨hL,hmT⟩ := max_le_iff.mp hm
  obtain ⟨hA0,hA'⟩ := max_le_iff.mp hA
  have hAδ : log 4 * exp (-(2*A)) ≤ δ := by
    rw [exp_neg, ← div_eq_mul_inv,div_le_iff₀ (exp_pos _),mul_comm,← div_le_iff₀ hδ]
    exact (log_le_iff_le_exp (by positivity)).mp (by linarith)
  let R := fun p l : ℕ => p.Prime ∧ l.Prime ∧ m < l ∧ ¬ Cutoff.ok P l p ∧
    (l:ℝ) / (p:ℝ)^((1:ℝ)/4) < exp (-A)
  have h : ∀ᶠ x : ℝ in atTop, ∀ (S : Finset ℕ) (f : ℕ → ℕ),
      (∀ p ∈ S, x-1 < log p ∧ log p ≤ x ∧ R p (f p)) → (∑ p ∈ S, w p) ≤ ε/2 := by
    filter_upwards [hf] with x hx
    intro S f hS
    have hI (l) (hl : l ∈ S.image f) : l.Prime ∧ m < l ∧ (l:ℝ) ≤ exp (x/4-A) := by
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hl
      obtain ⟨_,hu,hpr,hl',hm',_,hc⟩ := hS p hp
      exact ⟨hl',hm',witness_cutoff hpr hu hc⟩
    have hd : Disjoint (S.image f) T := by
      refine disjoint_left.mpr fun l hl ht => ?_
      exact (hI l hl).2.1.not_ge ((Finset.le_sup (f := id) ht).trans hmT)
    have htail := (le_abs_self _).trans (show |∑ l ∈ S.image f, 1/(l:ℝ)^2| ≤ δ by
      rw [← Real.norm_eq_abs]; exact (hT _ hd).le)
    have hcost := (sum_witness_cost x A (S.image f) (fun l hl =>
      ⟨(hI l hl).1,(hI l hl).2.2⟩)).trans hAδ
    rw [← sum_fiberwise_of_maps_to (fun p hp => mem_image_of_mem f hp : ∀ p ∈ S, f p ∈ S.image f)]
    calc
      _ ≤ ∑ l ∈ S.image f, C * ((l:ℝ)*log l / exp (x/2) + 1/(l:ℝ)^2) := by
        refine sum_le_sum fun l hl => ?_
        obtain ⟨hl',hml,hlx⟩ := hI l hl
        have hlog := (log_le_iff_le_exp (show 0 < (l:ℝ) by exact_mod_cast hl'.pos)).mpr hlx
        apply hx l hl' (hL.trans hml.le) (by linarith)
        intro p hp
        obtain ⟨hp',rfl⟩ := mem_filter.mp hp
        obtain ⟨ha,hb,hpr,_,_,hbad,_⟩ := hS p hp'
        exact ⟨hpr,ha,hb,hbad⟩
      _ ≤ ε/2 := by
        rw [← mul_sum, sum_add_distrib]
        apply (mul_le_mul_of_nonneg_left (add_le_add hcost htail) hC.le).trans_eq
        unfold δ
        field_simp
        ring
  filter_upwards [unit_windows he h] with H hH
  filter_upwards [hH] with x hx
  intro S f hS
  apply hx S f
  intro p hp
  obtain ⟨hpr,ha,hb,hr⟩ := hS p hp
  exact ⟨ha,hb,hpr,hr⟩

end SixEnergy
