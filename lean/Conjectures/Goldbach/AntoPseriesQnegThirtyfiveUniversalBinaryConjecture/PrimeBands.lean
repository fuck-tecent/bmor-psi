import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.Theta
import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.ClassNumber
import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.ElementWeights
import Conjectures.Goldbach.AgocImagZnegFortyoneAllplaneIrreducibleConjecture.PrimeClasses

/-! The full ideal-class prime theorem and two Abel summations.
The specialization of the logarithmic band argument follows the
Apache-2.0 PrimeClasses and Abel developments for discriminant −164.
Here both ideal classes have density one half. -/
open Finset Filter Topology Real NumberField CMGold MaynardClassOrbit SumEstimate
open scoped Classical
noncomputable section
namespace Disc35

def invN (p : Idl) := 1 / massN p
def freq (p : Idl) := 1 / (massN p - 1)
def normClass (C : Cl) (x : ℝ) :=
  ((idealBall K ⌊x⌋₊).filter Prime).filter fun p => cl p = C
def primes (L : ℝ) := (idealBall K ⌊exp L⌋₊).filter Prime
def classPrimes (C : Cl) (L : ℝ) := (primes L).filter fun p => cl p = C
def primeBand (a b : ℝ) := (primes b).filter fun p => a < ell p
def classBand (C : Cl) (a b : ℝ) := (primeBand a b).filter fun p => cl p = C

variable {p : Idl} {x y a b : ℝ} {C : Cl}

theorem mem_normClass (hx : 0 ≤ x) :
    p ∈ normClass C x ↔ Prime p ∧ cl p = C ∧ massN p ≤ x := by
  simp only [normClass,mem_filter,mem_idealBall,Nat.le_floor_iff hx,massN]
  exact ⟨fun h => ⟨h.1.2,h.2,h.1.1.2⟩,fun h => ⟨⟨⟨h.1.ne_zero,h.2.2⟩,h.1⟩,h.2.1⟩⟩

theorem mem_primes : p ∈ primes x ↔ Prime p ∧ ell p ≤ x := by
  rw [primes,mem_filter,mem_idealBall,Nat.le_floor_iff (exp_pos x).le]
  constructor
  · rintro ⟨⟨hn,h⟩,hp⟩
    exact ⟨hp,(log_le_iff_le_exp (massN_pos hn)).mpr h⟩
  rintro ⟨hp,h⟩
  exact ⟨⟨hp.ne_zero,(log_le_iff_le_exp (massN_pos hp.ne_zero)).mp h⟩,hp⟩

theorem mem_primeBand :
    p ∈ primeBand a b ↔ Prime p ∧ a < ell p ∧ ell p ≤ b := by
  rw [primeBand,mem_filter,mem_primes]; tauto

theorem mem_classPrimes :
    p ∈ classPrimes C x ↔ Prime p ∧ cl p = C ∧ ell p ≤ x := by
  rw [classPrimes,mem_filter,mem_primes]; tauto

theorem mem_classBand :
    p ∈ classBand C a b ↔ Prime p ∧ cl p = C ∧ a < ell p ∧ ell p ≤ b := by
  rw [classBand,mem_filter,mem_primeBand]; tauto

theorem normClass_nested (C : Cl) : Nested (normClass C) massN := by
  intro x y hx hxy
  ext p
  rw [mem_filter,mem_normClass (hx.le.trans hxy),mem_normClass hx.le]
  exact ⟨fun h => ⟨h.1.1,h.1.2.1,h.2⟩,fun h => ⟨⟨h.1,h.2.1,h.2.2.trans hxy⟩,h.2.2⟩⟩

theorem class_nested (C : Cl) : Nested (classPrimes C) ell := by
  intro x y _ hxy
  ext p
  rw [mem_filter,mem_classPrimes,mem_classPrimes]
  exact ⟨fun h => ⟨h.1.1,h.1.2.1,h.2⟩,fun h => ⟨⟨h.1,h.2.1,h.2.2.trans hxy⟩,h.2.2⟩⟩

theorem prime_nested : Nested primes ell := by
  intro x y _ hxy
  ext p
  rw [mem_filter,mem_primes,mem_primes]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans hxy⟩,h.2⟩⟩

theorem class_theta_limit (C : Cl) :
    Tendsto (fun x => (∑ p ∈ normClass C x, ell p) / x) atTop (𝓝 (1/2:ℝ)) := by
  have h := AllIdealPrimes.theta_limit (K:=K) C
  rw [class_two,Nat.cast_ofNat,← one_div] at h
  apply h.congr
  intro x
  unfold AllIdealPrimes.theta AllIdealPrimes.pr normClass
  have he := filter_congr (s:=(idealBall K ⌊x⌋₊).filter Prime)
    (p:=fun I => idealClass I = C) (q:=fun I => cl I = C) fun p hp => by
      have hn := (mem_filter.mp hp).2.ne_zero
      rw [idealClass_eq hn,cl_eq hn]
  rw [he]; rfl

theorem class_weighted (C : Cl) :
    Tendsto (fun L => (∑ p ∈ classPrimes C L, ell p * invN p) / L) atTop (𝓝 (1/2:ℝ)) := by
  apply ((normClass_nested C).log_limit (w:=ell) (class_theta_limit C)).congr
  intro L
  simp only [recip,classPrimes,primes,normClass,invN,mul_one_div]

theorem prime_weighted :
    Tendsto (fun L => (∑ p ∈ primes L, ell p * invN p) / L) atTop (𝓝 1) := by
  have h := tendsto_finsetSum univ (fun C _ => class_weighted C)
  have hc : Fintype.card Cl = 2 := by rw [← Nat.card_eq_fintype_card,class_card]
  rw [sum_const,card_univ,hc,two_smul,show (1/2:ℝ)+1/2=1 by norm_num] at h
  apply h.congr
  intro L
  rw [← sum_div,show (∑ C, ∑ p ∈ classPrimes C L, ell p * invN p) =
    ∑ p ∈ primes L, ell p * invN p from sum_fiberwise (primes L) cl _]

theorem nested_diff {s : ℝ → Finset Idl} (hs : Nested s ell)
    (hp : ∀ L, ∀ p ∈ s L, Prime p) (hx : 0 < x) (hxy : x ≤ y) :
    recip s ell (fun p => ell p * invN p) y - recip s ell (fun p => ell p * invN p) x =
    ∑ p ∈ s y with x < ell p, invN p := by
  have he (r : ℝ) : recip s ell (fun p => ell p * invN p) r = ∑ p ∈ s r, invN p :=
    sum_congr rfl fun p h => mul_div_cancel_left₀ _ (ell_pos (hp r p h)).ne'
  rw [he,he,sub_eq_iff_eq_add',← hs hx hxy]
  simpa only [not_le] using (sum_filter_add_sum_filter_not (s y) (fun p => ell p ≤ x) invN).symm

theorem class_diff (C : Cl) (hx : 0 < x) (hxy : x ≤ y) :
    recip (classPrimes C) ell (fun p => ell p * invN p) y -
    recip (classPrimes C) ell (fun p => ell p * invN p) x = ∑ p ∈ classBand C x y, invN p := by
  rw [nested_diff (class_nested C) (fun _ _ h => (mem_classPrimes.mp h).1) hx hxy]
  refine sum_congr ?_ (fun _ _ => rfl)
  ext p; rw [mem_filter,mem_classPrimes,mem_classBand]; tauto

theorem class_band_limit (C : Cl) (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun L => ∑ p ∈ classBand C (a*L) (b*L), invN p) atTop (𝓝 (1/2 * log (b/a))) := by
  apply ((class_nested C).local_limit (w:=fun p => ell p * invN p)
    (class_weighted C) ha hab).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hl
  exact class_diff C (mul_pos ha hl) (mul_le_mul_of_nonneg_right hab hl.le)

theorem prime_band_limit (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun L => ∑ p ∈ primeBand (a*L) (b*L), invN p) atTop (𝓝 (log (b/a))) := by
  have h := prime_nested.local_limit (w:=fun p => ell p * invN p) prime_weighted ha hab
  rw [one_mul] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hl
  exact nested_diff prime_nested (fun _ _ hp => (mem_primes.mp hp).1)
    (mul_pos ha hl) (mul_le_mul_of_nonneg_right hab hl.le)

theorem prime_band_uniform {δ : ℝ} (hδ : 0 < δ) :
    ∃ A : ℝ, 2 ≤ A ∧ ∀ x y : ℝ, A ≤ x → x ≤ y →
      |(∑ p ∈ primeBand x y, invN p) - log (y/x)| ≤ δ * (2+log (y/x)) := by
  obtain ⟨A,hA,h⟩ := prime_nested.uniform (w:=fun p => ell p * invN p) prime_weighted hδ
  refine ⟨A,hA,fun x y hx hxy => ?_⟩
  have hh := h x y hx hxy
  rw [one_mul,nested_diff prime_nested (fun _ _ hp => (mem_primes.mp hp).1)
    (by linarith) hxy] at hh
  exact hh

theorem massN_large (hp : Prime p) : 2 < massN p := by unfold massN; exact_mod_cast norm_large hp

theorem freq_pos (hp : Prime p) : 0 < freq p :=
  one_div_pos.mpr (by linarith [massN_large hp])

theorem freq_split (hp : Prime p) : freq p = (1 + freq p)*invN p := by
  have h := massN_pos hp.ne_zero
  have h' : 0 < massN p - 1 := by linarith [massN_large hp]
  rw [freq,invN]; field_simp; ring

theorem freq_sandwich (s : Finset Idl) (hx : 0 < x) (hs : ∀ p ∈ s, Prime p ∧ x < ell p) :
    (∑ p ∈ s, invN p) ≤ (∑ p ∈ s, freq p) ∧
      (∑ p ∈ s, freq p) ≤ (1 + 1/(exp x - 1)) * ∑ p ∈ s, invN p := by
  constructor
  · exact sum_le_sum fun p hp => one_div_le_one_div_of_le
      (by linarith [massN_large (hs p hp).1] : 0 < massN p - 1) (by linarith)
  rw [mul_sum]
  apply sum_le_sum
  intro p hp
  obtain ⟨hp',h⟩ := hs p hp
  rw [freq_split hp']
  have he := (lt_log_iff_exp_lt (massN_pos hp'.ne_zero)).mp h
  have h₁ : 0 < exp x - 1 := sub_pos.mpr (one_lt_exp_iff.mpr hx)
  apply mul_le_mul_of_nonneg_right _ (one_div_nonneg.mpr (massN_pos hp'.ne_zero).le)
  exact add_le_add le_rfl (one_div_le_one_div_of_le h₁ (by linarith))

theorem freq_limit_of_inv {s : ℝ → Finset Idl} {c : ℝ} (ha : 0 < a)
    (hs : ∀ L, ∀ p ∈ s L, Prime p ∧ a*L < ell p)
    (h : Tendsto (fun L => ∑ p ∈ s L, invN p) atTop (𝓝 c)) :
    Tendsto (fun L => ∑ p ∈ s L, freq p) atTop (𝓝 c) := by
  have he : Tendsto (fun L : ℝ => exp (a*L) - 1) atTop atTop :=
    (tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop ha)).atTop_add (tendsto_const_nhds (x:=-1))
  have hu := ((he.const_div_atTop 1).const_add 1).mul h
  rw [add_zero,one_mul] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h hu
  · filter_upwards [eventually_gt_atTop 0] with L hl
    exact (freq_sandwich _ (mul_pos ha hl) (hs L)).1
  filter_upwards [eventually_gt_atTop 0] with L hl
  exact (freq_sandwich _ (mul_pos ha hl) (hs L)).2

theorem class_freq_limit (C : Cl) (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun L => ∑ p ∈ classBand C (a*L) (b*L), freq p) atTop (𝓝 (1/2 * log (b/a))) :=
  freq_limit_of_inv ha (fun _ _ h => ⟨(mem_classBand.mp h).1,(mem_classBand.mp h).2.2.1⟩)
    (class_band_limit C ha hab)

theorem freq_band_limit (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun L => ∑ p ∈ primeBand (a*L) (b*L), freq p) atTop (𝓝 (log (b/a))) :=
  freq_limit_of_inv ha (fun _ _ h => ⟨(mem_primeBand.mp h).1,(mem_primeBand.mp h).2.1⟩)
    (prime_band_limit ha hab)

/-- Short intervals used for the distinguished coordinate. -/
def halfClass (C : Cl) (x : ℝ) := (normClass C x).filter fun p => x/2 < massN p

theorem mem_halfClass (hx : 0 ≤ x) :
    p ∈ halfClass C x ↔ Prime p ∧ cl p = C ∧ x/2 < massN p ∧ massN p ≤ x := by
  rw [halfClass,mem_filter,mem_normClass hx]; tauto

theorem halfClass_theta (C : Cl) (hx : 0 < x) :
    (∑ p ∈ halfClass C x, ell p) =
      (∑ p ∈ normClass C x, ell p) - ∑ p ∈ normClass C (x/2), ell p := by
  rw [eq_sub_iff_add_eq,← normClass_nested C (half_pos hx) (half_le_self hx.le),add_comm]
  simpa only [halfClass,not_le] using sum_filter_add_sum_filter_not (normClass C x) (fun p => massN p ≤ x/2) ell

theorem halfClass_theta_limit (C : Cl) :
    Tendsto (fun x => (∑ p ∈ halfClass C x, ell p) / x) atTop (𝓝 (1/4:ℝ)) := by
  have ht := (class_theta_limit C).sub (((class_theta_limit C).comp
    (tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 2))).div_const 2)
  rw [show (1/2:ℝ) - 1/2/2 = 1/4 by norm_num] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with x hx
  dsimp only [Function.comp_apply,id]
  rw [halfClass_theta C hx,sub_div,div_div,div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]

theorem halfClass_bounds (C : Cl) (hx : 2 < x) :
    (∑ p ∈ halfClass C x, ell p) / x ≤ log x * (halfClass C x).card / x ∧
    log x * (halfClass C x).card / x ≤
      ((∑ p ∈ halfClass C x, ell p) / x) / (1 - log 2 / log x) := by
  have hx' : 0 < x := by linarith
  have hl := log_pos (show 1 < x by linarith)
  have h₂ := log_lt_log (by norm_num : (0:ℝ) < 2) hx
  have hp : 0 < 1 - log 2 / log x := sub_pos.mpr ((div_lt_one hl).mpr h₂)
  constructor
  · apply div_le_div_of_nonneg_right _ hx'.le
    rw [mul_comm,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun p h => log_le_log (massN_pos ((mem_halfClass hx'.le).mp h).1.ne_zero)
      ((mem_halfClass hx'.le).mp h).2.2.2
  rw [le_div_iff₀ hp,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hx'.le
  rw [show log x * ((halfClass C x).card:ℝ) * (1 - log 2 / log x) =
      (halfClass C x).card * log (x/2) by
        rw [log_div hx'.ne' (by norm_num : (2:ℝ) ≠ 0)]
        field_simp,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun p h => log_le_log (half_pos hx') ((mem_halfClass hx'.le).mp h).2.2.1.le

theorem class_short_limit (C : Cl) :
    Tendsto (fun x => log x * (halfClass C x).card / x) atTop (𝓝 (1/4:ℝ)) := by
  have he := (tendsto_log_atTop.const_div_atTop (log 2)).const_sub 1
  rw [sub_zero] at he
  have hu := (halfClass_theta_limit C).div he one_ne_zero
  rw [div_one] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (halfClass_theta_limit C) hu
  · exact (eventually_gt_atTop 2).mono fun _ h => (halfClass_bounds C h).1
  exact (eventually_gt_atTop 2).mono fun _ h => (halfClass_bounds C h).2

theorem class_theta_upper (C : Cl) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ x : ℝ, M ≤ x → (∑ p ∈ normClass C x, ell p) ≤ x := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp ((class_theta_limit C).eventually
    (gt_mem_nhds (by norm_num : (1/2:ℝ) < 1)))
  refine ⟨max M 1,le_max_right ..,?_⟩
  intro x hx
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hx
  exact ((div_lt_one (zero_lt_one.trans_le h₂)).mp (hM x h₁)).le

end Disc35
end
