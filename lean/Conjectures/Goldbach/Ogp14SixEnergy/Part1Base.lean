import Mathlib
import Conjectures.Goldbach.Ogp14Artin
import Conjectures.Goldbach.Ogp14SieveLimit
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.PrimeDistributionChebyshev

-- Adapted from the local rank-six calculation 262, FourShift.
section
/- Four shifts for project 14, section 5 of non-cm-elliptic-artin at 0e459044.
Use the inverse tent width u, and x = log X. -/
open Real Finset Filter AnalyticNumberTheory.PrimeDistribution
open scoped Topology
noncomputable section
namespace SixShift

def poly (z : ℝ) : ℝ :=
  1 + 2 * (√3 / 2 * cos z + 7/12 * cos (2*z) + √3 / 6 * cos (3*z) + 1/12 * cos (4*z))

theorem poly_eq (z : ℝ) : poly z = (2 * cos z ^ 2 + √3 * cos z)^2 / 3 := by
  unfold poly
  rw [show 4*z = 2*(2*z) by ring, cos_two_mul (2*z), cos_two_mul, cos_three_mul]
  linear_combination -(cos z ^ 2 / 3) * (Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num))

theorem poly_nonneg (z : ℝ) : 0 ≤ poly z := by rw [poly_eq]; positivity

def tent (u t : ℝ) : ℝ := max 0 (1 - u*|t|)

def test (u τ t : ℝ) : ℝ :=
  tent u t +
  √3/2 * (tent u (t-τ) + tent u (t+τ)) +
  7/12 * (tent u (t-2*τ) + tent u (t+2*τ)) +
  √3/6 * (tent u (t-3*τ) + tent u (t+3*τ)) +
  1/12 * (tent u (t-4*τ) + tent u (t+4*τ))

theorem test_nonneg (u τ t : ℝ) : 0 ≤ test u τ t := by
  unfold test tent
  positivity

theorem test_lower {u τ t A : ℝ} (hu : 0 ≤ u) (ht : |t-τ| ≤ 4*A) :
    √3 / 2 * (1 - 4*A*u) ≤ test u τ t := by
  have h : 1 - 4*A*u ≤ tent u (t-τ) :=
    le_max_of_le_right (by nlinarith)
  have ht' : ∀ y, 0 ≤ tent u y := fun y => le_max_left _ _
  unfold test
  have h₁ := mul_le_mul_of_nonneg_left h (show 0 ≤ √3 / 2 by positivity)
  have h₂ := mul_nonneg (show 0 ≤ √3 / 2 by positivity) (ht' (t+τ))
  have h₃ := mul_nonneg (show 0 ≤ √3 / 6 by positivity)
    (add_nonneg (ht' (t-3*τ)) (ht' (t+3*τ)))
  linarith only [h₁, h₂, h₃, ht' t, ht' (t-2*τ), ht' (t+2*τ), ht' (t-4*τ), ht' (t+4*τ)]

def band (a b : ℝ) := Nat.primesLE ⌊exp b⌋₊ \ Nat.primesLE ⌊exp a⌋₊

theorem mem_band {a b : ℝ} {l : ℕ} :
    l ∈ band a b ↔ l.Prime ∧ a < log l ∧ log l ≤ b := by
  simp only [band, Finset.mem_sdiff, Nat.mem_primesLE, Nat.le_floor_iff (exp_pos _).le]
  constructor
  · rintro ⟨⟨h, hp⟩, hn⟩
    have hl : 0 < (l : ℝ) := by exact_mod_cast hp.pos
    exact ⟨hp, by rw [← exp_lt_exp, exp_log hl]; exact lt_of_not_ge (fun e => hn ⟨e,hp⟩),
      by rw [← exp_le_exp, exp_log hl]; exact h⟩
  · rintro ⟨hp, ha, hb⟩
    have hl : 0 < (l : ℝ) := by exact_mod_cast hp.pos
    rw [← exp_lt_exp, exp_log hl] at ha
    rw [← exp_le_exp, exp_log hl] at hb
    exact ⟨⟨hb,hp⟩, fun e => ha.not_ge e.1⟩

theorem band_mass {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∑ l ∈ band a b, log l / (l:ℝ) ≤ b - a + 2 * mertensOneBound := by
  have hl := abs_le.mp (abs_mertens_one_sub_log_le (one_le_exp ha))
  have hr := abs_le.mp (abs_mertens_one_sub_log_le (one_le_exp (ha.trans hab)))
  rw [log_exp] at hl hr
  have hs := sum_sdiff (f := fun l : ℕ => log l / (l:ℝ))
    (Nat.primesLE_mono (Nat.floor_mono (exp_le_exp.mpr hab)))
  unfold band
  linarith only [hs, hl.1, hr.2]

def mass (p l : ℕ) := log p / Real.sqrt p / (l:ℝ)^2

theorem mass_eq {p l : ℕ} (hp : 0 < p) (hl : 0 < l) :
    mass p l = log p / p * (((l:ℝ) / (p:ℝ)^((1:ℝ)/4))^2)⁻¹ := by
  have h : ((p:ℝ)^((1:ℝ)/4))^2 = √p := by
    rw [← Real.rpow_mul_natCast (by positivity), sqrt_eq_rpow]
    norm_num
  rw [div_pow, h]
  unfold mass
  have hs : 0 < √p := by positivity
  field_simp
  ring_nf
  rw [Real.sq_sqrt (by positivity)]

end SixShift

namespace SixShift
/- Explicit input for a single field, after keeping the k linear primes
for each witness and dividing both sides by k. -/
def Budget (u C : ℝ) (S : Finset ℕ) (l : ℕ) : Prop :=
  2 * (∑ p ∈ S, log p / Real.sqrt p * test u (4*log l) (log p))
    ≤ ((l:ℝ)+1) * (log l + C)

def coeff (A u : ℝ) := √3 * (1 - 4*A*u)

theorem from_budget {A u C : ℝ} {S : Finset ℕ} {l : ℕ}
    (hu : 0 ≤ u) (hb : Budget u C S l)
    (h : ∀ p ∈ S, p.Prime ∧ |log p - 4*log l| ≤ 4*A) :
    coeff A u * (∑ p ∈ S, log p / Real.sqrt p) ≤ ((l:ℝ)+1) * (log l + C) := by
  apply le_trans _ hb
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hp',ht⟩ := h p hp
  have hn : 0 ≤ log p / Real.sqrt p :=
    div_nonneg (log_nonneg (by exact_mod_cast hp'.one_le)) (by positivity)
  unfold coeff
  linarith only [mul_le_mul_of_nonneg_left (test_lower hu ht) hn]

def factor (C d t : ℝ) := (1 + 1/t) * (1 + C/log t) / d

theorem factor_limit (C d : ℝ) : Tendsto (factor C d) atTop (𝓝 (1/d)) := by
  have hf := ((tendsto_const_nhds (x := (1:ℝ))).add
    (tendsto_const_nhds.div_atTop (g := id) (a := (1:ℝ)) tendsto_id))
  have hg := ((tendsto_const_nhds (x := (1:ℝ))).add
    ((tendsto_const_nhds (x := C)).div_atTop tendsto_log_atTop))
  unfold factor
  simpa [id] using (hf.mul hg).div_const d

theorem cap {A u C K : ℝ} {S : Finset ℕ} {l : ℕ}
    (hu : 0 ≤ u) (hd : 0 < coeff A u) (hl : l.Prime)
    (hf : factor C (coeff A u) l ≤ K)
    (hb : Budget u C S l) (h : ∀ p ∈ S, p.Prime ∧ |log p - 4*log l| ≤ 4*A) :
    ∑ p ∈ S, mass p l ≤ K * (log l / l) := by
  have hpos : 0 < (l:ℝ) := by exact_mod_cast hl.pos
  have hlog : 0 < log l := Real.log_pos (by exact_mod_cast hl.one_lt)
  unfold mass
  rw [← sum_div]
  calc
    _ ≤ (((l:ℝ)+1) * (log l + C) / coeff A u) / l^2 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [le_div_iff₀ hd, mul_comm]
      exact from_budget hu hb h
    _ = factor C (coeff A u) l * (log l / l) := by
      unfold factor
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hf (by positivity)
end SixShift

namespace SixShift

def sharp := 1 / (4 * √3)

theorem width (A : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ u : ℝ, 0 < u ∧ 0 < coeff A u ∧ 1 / coeff A u < 4 * (sharp + ε) := by
  have hc : Continuous (coeff A) := by unfold coeff; fun_prop
  have hz : 0 < coeff A 0 := by simp [coeff]
  have h0 : 1 / coeff A 0 < 4 * (sharp + ε) := by
    simp only [coeff, mul_zero, sub_zero, mul_one, sharp]
    linarith [show 1 / √3 = 4 * (1 / (4 * √3)) by ring]
  have hd : ContinuousAt (fun u => 1 / coeff A u) 0 :=
    continuousAt_const.div hc.continuousAt hz.ne'
  have h₁ : ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < coeff A u :=
    (hc.continuousAt.eventually (lt_mem_nhds hz)).filter_mono nhdsWithin_le_nhds
  have h₂ : ∀ᶠ u in 𝓝[>] (0:ℝ), 1 / coeff A u < 4 * (sharp + ε) :=
    (hd.eventually (gt_mem_nhds h0)).filter_mono nhdsWithin_le_nhds
  have hu : ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < u := self_mem_nhdsWithin
  exact (hu.and (h₁.and h₂)).exists

def Window (x H A : ℝ) (S : Finset ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ p ∈ S, p.Prime ∧ x-H < log p ∧ log p ≤ x ∧ (f p).Prime ∧
    |log p - 4*log (f p)| ≤ 4*A

theorem negative_moment {A ε : ℝ} (ha : 0 ≤ A) (he : 0 < ε) :
    ∃ u : ℝ, 0 < u ∧ 4*A*u < 1 ∧ ∀ C L : ℝ,
    ∀ᶠ H : ℝ in atTop, ∀ᶠ x : ℝ in atTop,
    ∀ (S : Finset ℕ) (f : ℕ → ℕ), Window x H A S f →
    (∀ l : ℕ, l.Prime → L ≤ l → Budget u C (S.filter fun p => f p = l) l) →
    ∑ p ∈ S, mass p (f p) ≤ (sharp + ε) * H := by
  obtain ⟨u, hu, hd, hk⟩ := width A (half_pos he)
  have hw : 4*A*u < 1 := by
    by_contra! h
    exact hd.not_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))
  refine ⟨u, hu, hw, fun C L => ?_⟩
  let K := 4 * (sharp + ε/2)
  have hK : 0 < K := by unfold K sharp; positivity
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((factor_limit C (coeff A u)).eventually (gt_mem_nhds hk))
  filter_upwards [eventually_ge_atTop (0:ℝ),
    eventually_ge_atTop (K*(2*A+2*mertensOneBound)/(ε/2))] with H hH hB
  filter_upwards [eventually_ge_atTop (H + 4*(A + max 0 (max L N)))] with x hx
  intro S f hwnd hbud
  let a := (x-H)/4 - A
  let b := x/4 + A
  have hM : max 0 (max L N) ≤ a := by unfold a; linarith
  have ha0 := (le_max_left _ _).trans hM
  have hab : a ≤ b := by unfold a b; linarith
  have hmap : ∀ p ∈ S, f p ∈ band a b := by
    intro p hp
    obtain ⟨_, h1,h2,h3,h4⟩ := hwnd p hp
    rw [mem_band]
    obtain ⟨h5,h6⟩ := abs_le.mp h4
    exact ⟨h3, by unfold a; linarith, by unfold b; linarith⟩
  rw [← sum_fiberwise_of_maps_to hmap]
  calc
    _ ≤ ∑ l ∈ band a b, K * (log l / l) := by
      apply sum_le_sum
      intro l hl
      obtain ⟨hl',hl1,_⟩ := mem_band.mp hl
      have hL : max L N ≤ (l:ℝ) := by
        linarith [le_max_right (0:ℝ) (max L N), Real.log_le_sub_one_of_pos
          (show 0 < (l:ℝ) by exact_mod_cast hl'.pos)]
      obtain ⟨hlL,hlN⟩ := max_le_iff.mp hL
      refine le_trans (le_of_eq (sum_congr rfl (g := fun p => mass p l) ?_))
        (cap hu.le hd hl' (hN _ hlN).le (hbud l hl' hlL) ?_)
      · intro p hp
        rw [(mem_filter.mp hp).2]
      · intro p hp
        obtain ⟨hp', rfl⟩ := mem_filter.mp hp
        exact ⟨(hwnd p hp').1, (hwnd p hp').2.2.2.2⟩
    _ ≤ K * (b-a+2*mertensOneBound) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (band_mass ha0 hab) hK.le
    _ ≤ _ := by
      rw [div_le_iff₀ (half_pos he)] at hB
      unfold K a b at *
      linarith only [hB]

end SixShift
end
end

-- Adapted from the local rank-six calculation 6891, Moments.
section
open Filter Finset Topology
noncomputable section
namespace SixEnergy

theorem interpolate (T : Finset ℕ) (w s : ℕ → ℝ)
    (hw : ∀ i ∈ T, 0 ≤ w i) (hs : ∀ i ∈ T, 0 < s i) :
    ∑ i ∈ T, w i ≤
      (∑ i ∈ T, w i * s i ^ (-2 : ℝ)) ^ ((2 : ℝ)/5) *
      (∑ i ∈ T, w i * s i ^ ((4 : ℝ)/3)) ^ ((3 : ℝ)/5) := by
  let f := fun i => w i * s i ^ (-2 : ℝ)
  let g := fun i => w i * s i ^ ((4 : ℝ)/3)
  have hf : ∀ i ∈ T, 0 ≤ f i := fun i hi =>
    mul_nonneg (hw i hi) (Real.rpow_nonneg (hs i hi).le _)
  have hg : ∀ i ∈ T, 0 ≤ g i := fun i hi =>
    mul_nonneg (hw i hi) (Real.rpow_nonneg (hs i hi).le _)
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg T
    (f := fun i => f i ^ ((2 : ℝ)/5)) (g := fun i => g i ^ ((3 : ℝ)/5))
    (p := 5/2) (q := 5/3) (by rw [Real.holderConjugate_iff]; norm_num)
    (fun i hi => Real.rpow_nonneg (hf i hi) _)
    (fun i hi => Real.rpow_nonneg (hg i hi) _)
  have hf' : ∀ i ∈ T, (f i ^ ((2 : ℝ)/5)) ^ ((5 : ℝ)/2) = f i := by
    intro i hi
    rw [← Real.rpow_mul (hf i hi)]
    norm_num
  have hg' : ∀ i ∈ T, (g i ^ ((3 : ℝ)/5)) ^ ((5 : ℝ)/3) = g i := by
    intro i hi
    rw [← Real.rpow_mul (hg i hi)]
    norm_num
  have hfg : ∀ i ∈ T, f i ^ ((2 : ℝ)/5) * g i ^ ((3 : ℝ)/5) = w i := by
    intro i hi
    have hp := hs i hi
    dsimp [f, g]
    rw [Real.mul_rpow (hw i hi) (Real.rpow_nonneg hp.le _),
      Real.mul_rpow (hw i hi) (Real.rpow_nonneg hp.le _),
      mul_mul_mul_comm, ← Real.rpow_add' (hw i hi) (by norm_num),
      ← Real.rpow_mul hp.le, ← Real.rpow_mul hp.le, ← Real.rpow_add hp]
    norm_num
  rw [sum_congr rfl hfg, sum_congr rfl hf', sum_congr rfl hg',
    show (1 : ℝ)/(5/2) = 2/5 by norm_num, show (1 : ℝ)/(5/3) = 3/5 by norm_num] at h
  exact h

end SixEnergy
end
end

-- Adapted from the local rank-six calculation 6891, LocalTest.
section
namespace SixEnergy
variable {G : Type} [AddCommGroup G] {r : ℕ}

def test (Q : Fin r → G) (l : ℕ) : Prop :=
  ∀ z : G, ∃ (a : Fin r → ℤ) (u : G), (∑ i, a i • Q i) + l • u = z

theorem test_mul (Q : Fin r → G) (m n : ℕ) (hm : test Q m) (hn : test Q n) :
    test Q (m*n) := by
  intro z
  obtain ⟨a,u,rfl⟩ := hm z
  obtain ⟨b,v,rfl⟩ := hn u
  refine ⟨fun i => a i + (m : ℤ) * b i, v, ?_⟩
  simp only [add_smul, mul_smul, natCast_zsmul, Finset.sum_add_distrib,
    nsmul_add, Finset.smul_sum, add_assoc]

theorem local_global [Finite G] (Q : Fin r → G)
    (h : ∀ l : ℕ, l.Prime → test Q l) :
    ∀ z : G, ∃ a : Fin r → ℤ, ∑ i, a i • Q i = z := by
  have aux (n : ℕ) (hn : 0 < n) : test Q n := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases he : n = 1
      · subst n
        exact fun z => ⟨fun _ => 0, z, by simp⟩
      obtain ⟨l,hl,d,eq⟩ := Nat.exists_prime_and_dvd he
      have hd : 0 < d := Nat.pos_of_ne_zero (by intro hh; simp [hh] at eq; omega)
      have hlt : d < n := by
        rw [eq]
        exact (one_mul d).symm.trans_lt (Nat.mul_lt_mul_of_pos_right hl.one_lt hd)
      rw [eq]
      exact test_mul Q l d (h l hl) (ih d hlt hd)
  intro z
  obtain ⟨a,u,ha⟩ := aux (Nat.card G) Nat.card_pos z
  exact ⟨a, by simpa only [card_nsmul_eq_zero', add_zero] using ha⟩

end SixEnergy
end

-- Adapted from the local rank-six calculation 6891, Witness.
section
open FiniteLevel
noncomputable section
namespace SixEnergy

variable {W : WeierstrassCurve ℤ} {r m p : ℕ}

def generates (P : Fin r → (Curve W).Point) (p : ℕ) : Prop :=
  ∃ hp : p.Prime, letI : Fact p.Prime := ⟨hp⟩
    (red W p).Δ ≠ 0 ∧ ∃ Q : Fin r → Pt W p,
      (∀ i, reduces (P i) (Q i)) ∧
      ∀ z : Pt W p, ∃ a : Fin r → ℤ, (∑ i, a i • Q i) = z

theorem all_tests (P : Fin r → (Curve W).Point) :
    generates P p ↔ ∀ m, pass P m p := by
  constructor
  · rintro ⟨hp,hd,Q,hQ,h⟩ m
    let : Fact p.Prime := ⟨hp⟩
    refine ⟨hp,hd,Q,hQ,fun l _ _ z => ?_⟩
    obtain ⟨a,ha⟩ := h z
    exact ⟨a,0, by rw [ha, nsmul_zero, add_zero]⟩
  · intro h
    have hp := (h 0).choose
    let : Fact p.Prime := ⟨hp⟩
    let := ptFinite W p
    obtain ⟨hd,hv,_⟩ := (pass_iff P 0 p).mp (h 0)
    refine ⟨hp,hd,fun i => canonical p (P i),fun i => (reduces_iff ..).mpr ⟨hv i,rfl⟩,?_⟩
    apply local_global
    exact fun l hl => ((pass_iff P l p).mp (h l)).2.2 l hl le_rfl

theorem first_failure (P : Fin r → (Curve W).Point) (hm : pass P m p)
    (hg : ¬ generates P p) :
    ∃ l : ℕ, l.Prime ∧ m < l ∧ ¬ pass P l p ∧ ∀ j < l, pass P j p := by
  classical
  have hp := hm.choose
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨hd,hv,ht⟩ := (pass_iff P m p).mp hm
  have bad : ∃ l, ¬ pass P l p := not_forall.mp (mt (all_tests P).mpr hg)
  let k := Nat.find bad
  have hk : ¬ pass P k p := Nat.find_spec bad
  have hmin : ∀ j < k, pass P j p := fun j hj => not_not.mp (Nat.find_min bad hj)
  have hf : ¬ ∀ l : ℕ, l.Prime → l ≤ k → onto (fun i => canonical p (P i)) l :=
    fun h => hk ((pass_iff P k p).mpr ⟨hd,hv,h⟩)
  push Not at hf
  obtain ⟨l,hl,hlk,ho⟩ := hf
  have hge : k ≤ l := le_of_not_gt fun h =>
    ho (((pass_iff P l p).mp (hmin l h)).2.2 l hl le_rfl)
  have he := le_antisymm hlk hge
  subst l
  exact ⟨k, hl, lt_of_not_ge (fun h => ho (ht k hl h)), hk, hmin⟩

end SixEnergy
end
end

open FiniteLevel Artin
noncomputable section
namespace SixEnergy
def w (p : ℕ) : ℝ := Real.log p / (p : ℝ)
def scale (f : ℕ → ℕ) (p : ℕ) := (f p : ℝ) / (p : ℝ)^((1:ℝ)/4)
def mult (l : ℕ) : ℝ := ((l : ℝ) - 1) * (l : ℝ)^6
variable {W : WeierstrassCurve ℤ}
def Selected (P : Fin 6 → (Curve W).Point) (x H A : ℝ) (S : Finset ℕ) (f : ℕ → ℕ) :=
  SixShift.Window x H A S f ∧ ∀ p ∈ S, ¬ Cutoff.ok P (f p) p
def UpperSelected (P : Fin 6 → (Curve W).Point) (x H A : ℝ) (S : Finset ℕ)
    (f : ℕ → ℕ) (s : ℕ → ℝ) :=
  ∀ p ∈ S, p.Prime ∧ x-H < Real.log p ∧ Real.log p ≤ x ∧ (f p).Prime ∧
    ¬ Cutoff.ok P (f p) p ∧ Real.exp (-A) ≤ s p ∧ s p ≤ Real.exp A ∧ s p ≤ scale f p
end SixEnergy
