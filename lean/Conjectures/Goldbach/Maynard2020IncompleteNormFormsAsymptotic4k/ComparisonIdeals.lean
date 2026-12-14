import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.MaximalOrderBox
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.IdealDivisors
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.IdealPrimeTheorem

namespace MaynardRoughNorm
open NumberField Finset MaynardPureNorm MaynardMaximal
open scoped Classical

variable {K : Type*} [Field K] [NumberField K]

def rough (T : ℕ) (I : Ideal (𝓞 K)) : Prop :=
  ∀ P : Ideal (𝓞 K), P.IsPrime → P ∣ I → T < P.absNorm

theorem rough_iff_prime {T Y : ℕ} (hY : Y < (T+1)^2) {I : Ideal (𝓞 K)}
    (hI0 : I ≠ ⊥) (hI1 : I ≠ ⊤) (hl : T < I.absNorm) (hu : I.absNorm ≤ Y) :
    rough T I ↔ I.IsPrime := by
  constructor
  · intro hrough
    have lower {J : Ideal (𝓞 K)} (hJ : J ∣ I) (hnu : ¬ IsUnit J) : T < J.absNorm := by
      have hJ0 : J ≠ 0 := ne_zero_of_dvd_ne_zero hI0 hJ
      obtain ⟨P,hP,hPJ⟩ := WfDvdMonoid.exists_irreducible_factor hnu hJ0
      have hp := hrough P (Ideal.isPrime_of_prime hP.prime) (hPJ.trans hJ)
      have hpos := Nat.pos_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hJ0)
      exact hp.trans_le (Nat.le_of_dvd hpos (map_dvd Ideal.absNorm hPJ))
    apply Ideal.isPrime_of_prime
    apply irreducible_iff_prime.mp
    refine ⟨fun h => hI1 (Ideal.isUnit_iff.mp h), ?_⟩
    intro A B he
    by_contra! hb
    have hA := lower (he ▸ dvd_mul_right A B) hb.1
    have hB := lower (he ▸ dvd_mul_left B A) hb.2
    have hs : (T+1)^2 ≤ I.absNorm := by
      rw [he, map_mul, pow_two]
      exact Nat.mul_le_mul hA hB
    omega
  · intro hI P hP hPI
    have hP0 : P ≠ ⊥ := ne_zero_of_dvd_ne_zero hI0 hPI
    have hPa := Ideal.prime_of_isPrime hP0 hP
    have hIa := Ideal.prime_of_isPrime hI0 hI
    have heq : P = I := associated_iff_eq.mp (hPa.irreducible.associated_of_dvd hIa.irreducible hPI)
    exact heq ▸ hl

theorem rough_count_bounds (T Y : ℕ) (S : Finset (Ideal (𝓞 K))) (hY : Y < (T+1)^2)
    (hwin : ∀ I ∈ S, I ≠ ⊥ ∧ I ≠ ⊤ ∧ T < I.absNorm ∧ I.absNorm ≤ Y) :
    (S.filter (fun I => I.absNorm.Prime)).card ≤ (S.filter (rough T)).card ∧
    (S.filter (rough T)).card ≤ (S.filter (fun I => I.absNorm.Prime)).card + Module.finrank ℚ K * Y.sqrt := by
  classical
  let R := S.filter (rough T)
  let A := S.filter fun I => I.absNorm.Prime
  have hsub : A ⊆ R := by
    intro I hI
    obtain ⟨hS,hp⟩ := mem_filter.mp hI
    obtain ⟨hnz, hnu, hlo, hup⟩ := hwin I hS
    have hprime := Ideal.isPrime_of_irreducible_absNorm ((Nat.irreducible_iff_nat_prime _).mpr hp)
    exact mem_filter.mpr ⟨hS,(rough_iff_prime hY hnz hnu hlo hup).mpr hprime⟩
  have diff : (R \ A).card ≤ Module.finrank ℚ K * Y.sqrt := by
    apply nonlinear_prime_ideals_card_le K
    intro I hI
    obtain ⟨hr,ha⟩ := mem_sdiff.mp hI
    obtain ⟨hS,hrough⟩ := mem_filter.mp hr
    obtain ⟨hnz, hnu, hlo, hup⟩ := hwin I hS
    exact ⟨hnz,(rough_iff_prime hY hnz hnu hlo hup).mp hrough,hup,
      fun hp => ha (mem_filter.mpr ⟨hS,hp⟩)⟩
  have hcard := card_sdiff_add_card_eq_card hsub
  exact ⟨card_le_card hsub, by change R.card ≤ A.card + _; omega⟩

theorem frozen_box_rough_count {n θ : ℕ} (hn : 0 < n) (e : RationalOrder n θ ≃ₐ[ℚ] K)
    {k N : ℕ} (A : Finset (Fin (n-k) → Fin N)) (B : ℤ) (hB : 0 ≤ B)
    (hdiam : ∀ a ∈ A, ∀ b ∈ A, ∀ i : Fin (n-k), |((b i).val : ℤ) - (a i).val| ≤ B)
    (hsize : ∀ a ∈ A, (n.factorial : ℤ) * (max 1 |(θ:ℤ)| * B)^n < |frozenDet θ a|)
    (T Y : ℕ) (hY : Y < (T+1)^2)
    (hwin : ∀ a ∈ A, 2 ≤ frozenDet θ a → T < (frozenDet θ a).natAbs ∧ (frozenDet θ a).natAbs ≤ Y) :
    let S := idealBoxImage (integralGenerator hn e) (A.filter (fun a => 2 ≤ frozenDet θ a))
    let count := (A.filter (fun a => 2 ≤ frozenDet θ a ∧ (frozenDet θ a).natAbs.Prime)).card
    count ≤ (S.filter (rough T)).card ∧ (S.filter (rough T)).card ≤ count + n * Y.sqrt := by
  classical
  let S := idealBoxImage (integralGenerator hn e) (A.filter (fun a => 2 ≤ frozenDet θ a))
  have hi := maximal_ideal_injOn hn e A B hB hdiam (fun a ha => by
    rw [integer_norm_frozen]; exact hsize a ha)
  have heq := count_positive_prime_norms hn e A hi
  have H := rough_count_bounds T Y S hY (fun I hI => by
    obtain ⟨a,ha,rfl⟩ := (Finset.mem_image.mp hI)
    obtain ⟨haA, hapos⟩ := Finset.mem_filter.mp ha
    have hnorm := principal_absNorm_frozen hn e a
    obtain ⟨hlo,hup⟩ := hwin a haA hapos
    have habs : 2 ≤ (frozenDet θ a).natAbs := by omega
    refine ⟨?_,?_,hnorm.symm ▸ hlo,hnorm.symm ▸ hup⟩
    · intro hz
      have := Ideal.absNorm_eq_zero_iff.mpr hz
      omega
    · intro hone
      have := Ideal.absNorm_eq_one_iff.mpr hone
      omega)
  have hdim : Module.finrank ℚ K = n := e.toLinearEquiv.finrank_eq.symm.trans (radical_finrank hn θ)
  dsimp only
  rw [heq]
  simpa only [hdim] using H

end MaynardRoughNorm

namespace MaynardComparison

open NumberField Filter Finset CMGold MaynardIdealAnalytic MaynardRoughNorm
open scoped Topology Classical

variable (K : Type) [Field K] [NumberField K] {n : ℕ} {a b : ℝ}

noncomputable def window (n : ℕ) (a b : ℝ) (X : ℕ) : Finset (Ideal (𝓞 K)) :=
  idealBall K ⌊b * (X:ℝ)^n⌋₊ \ idealBall K ⌊a * (X:ℝ)^n⌋₊

noncomputable def primeWindow (n : ℕ) (a b : ℝ) (X : ℕ) : Finset (Ideal (𝓞 K)) :=
  (window K n a b X).filter (fun I => I.absNorm.Prime)

noncomputable def cutoff (n : ℕ) (b : ℝ) (X : ℕ) : ℕ :=
  Nat.sqrt ⌊b * (X:ℝ)^n⌋₊

noncomputable def roughWindow (n : ℕ) (a b : ℝ) (X : ℕ) : Finset (Ideal (𝓞 K)) :=
  (window K n a b X).filter (rough (cutoff n b X))

theorem mem_window (n : ℕ) (ha : 0 ≤ a) (hb : 0 ≤ b) (X : ℕ) (I : Ideal (𝓞 K)) :
    I ∈ window K n a b X ↔
      a * (X:ℝ)^n < I.absNorm ∧ (I.absNorm:ℝ) ≤ b * (X:ℝ)^n := by
  rw [window,Finset.mem_sdiff,mem_idealBall,mem_idealBall,
    Nat.le_floor_iff (by positivity : 0 ≤ b*(X:ℝ)^n),
    Nat.le_floor_iff (by positivity : 0 ≤ a*(X:ℝ)^n)]
  constructor
  · rintro ⟨⟨hi,hu⟩,h⟩
    exact ⟨lt_of_not_ge fun hle => h ⟨hi,hle⟩,hu⟩
  · rintro ⟨hl,hu⟩
    have hpos : 0 < (I.absNorm:ℝ) := lt_of_le_of_lt (by positivity) hl
    have hne : I ≠ 0 := by intro e; simp [e] at hpos
    exact ⟨⟨hne,hu⟩, fun h => (not_le.mpr hl) h.2⟩

private theorem power_atTop (hn : 1 ≤ n) : Tendsto (fun X : ℕ => (X:ℝ)^n) atTop atTop :=
  (tendsto_pow_atTop (n:=n) (by omega)).comp tendsto_natCast_atTop_atTop

private theorem log_ratio (hn : 1 ≤ n) (ha : 0 < a) :
    Tendsto (fun X : ℕ => Real.log (X:ℝ) / Real.log (a*(X:ℝ)^n)) atTop (𝓝 (1/(n:ℝ))) := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have h := ((hlog.const_div_atTop (Real.log a)).add_const (n:ℝ))
  rw [zero_add] at h
  rw [one_div]
  apply (h.inv₀ hn').congr'
  filter_upwards [eventually_gt_atTop (1:ℕ)] with X hX
  have hX' : 1 < (X:ℝ) := by exact_mod_cast hX
  have hpos := zero_lt_one.trans hX'
  have hl := (Real.log_pos hX').ne'
  simp only [Function.comp_apply,Real.log_mul ha.ne' (pow_pos hpos n).ne',Real.log_pow]
  rw [show Real.log a / Real.log (X:ℝ) + (n:ℝ) =
      (Real.log a + (n:ℝ)*Real.log X)/Real.log X by rw [add_div,mul_div_cancel_right₀ _ hl],
    inv_div]

private theorem prime_ball_limit (hn : 1 ≤ n) (ha : 0 < a) :
    Tendsto (fun X : ℕ => (((idealBall K ⌊a*(X:ℝ)^n⌋₊).filter
      (fun I => I.absNorm.Prime)).card : ℝ) * Real.log (X:ℝ) / (X:ℝ)^n)
      atTop (𝓝 (a/(n:ℝ))) := by
  have htop := (power_atTop hn).const_mul_atTop ha
  have h := (((degree_one_prime_ideal_theorem K).comp htop).mul (log_ratio hn ha)).const_mul a
  rw [one_mul, mul_one_div] at h
  apply h.congr'
  filter_upwards [htop.eventually (eventually_gt_atTop (1:ℝ)),
    eventually_gt_atTop (0:ℕ)] with X hax hx
  have hx' : 0 < (X:ℝ) := by exact_mod_cast hx
  have hlog := (Real.log_pos hax).ne'
  simp only [Function.comp_apply]
  field_simp

private theorem ball_limit (hn : 1 ≤ n) (ha : 0 < a) :
    Tendsto (fun X : ℕ => ((idealBall K ⌊a*(X:ℝ)^n⌋₊).card : ℝ) / (X:ℝ)^n)
      atTop (𝓝 (dedekindZeta_residue K * a)) := by
  have hf : Tendsto (fun X : ℕ => ⌊a*(X:ℝ)^n⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp ((power_atTop hn).const_mul_atTop ha)
  have h := ((tendsto_card_idealBall_div K).comp hf).mul
    ((tendsto_nat_floor_mul_div_atTop ha.le).comp (power_atTop hn))
  apply h.congr'
  filter_upwards [hf.eventually (eventually_gt_atTop (0:ℕ))] with X hX
  have hX' : (⌊a*(X:ℝ)^n⌋₊:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hX.ne'
  simp only [Function.comp_apply, ← mul_div_assoc, div_mul_cancel₀ _ hX']

private theorem cutoff_subset (n : ℕ) (hab : a < b) (X : ℕ) :
    idealBall K ⌊a * (X:ℝ)^n⌋₊ ⊆ idealBall K ⌊b * (X:ℝ)^n⌋₊ :=
  idealBall_mono (Nat.floor_mono (mul_le_mul_of_nonneg_right hab.le (by positivity)))

theorem window_limit (hn : 1 ≤ n) (ha : 0 < a) (hab : a < b) :
    Tendsto (fun X : ℕ => ((window K n a b X).card:ℝ) / (X:ℝ)^n)
      atTop (𝓝 (dedekindZeta_residue K * (b-a))) := by
  rw [mul_sub]
  apply ((ball_limit K hn (ha.trans hab)).sub (ball_limit K hn ha)).congr
  intro X
  rw [window,card_sdiff_of_subset (cutoff_subset K n hab X),
    Nat.cast_sub (card_le_card (cutoff_subset K n hab X)),sub_div]

theorem prime_window_limit (hn : 1 ≤ n) (ha : 0 < a) (hab : a < b) :
    Tendsto (fun X : ℕ => ((primeWindow K n a b X).card:ℝ) * Real.log X / (X:ℝ)^n)
      atTop (𝓝 ((b-a)/(n:ℝ))) := by
  rw [sub_div]
  apply ((prime_ball_limit K hn (ha.trans hab)).sub (prime_ball_limit K hn ha)).congr
  intro X
  let P := fun I : Ideal (𝓞 K) => I.absNorm.Prime
  have hsub := filter_subset_filter P (cutoff_subset K n hab X)
  have hs : primeWindow K n a b X =
      ((idealBall K ⌊b * (X:ℝ)^n⌋₊).filter P \ (idealBall K ⌊a * (X:ℝ)^n⌋₊).filter P) := by
    ext I
    simp only [primeWindow,window,mem_filter,Finset.mem_sdiff,P]
    tauto
  rw [hs,card_sdiff_of_subset hsub,Nat.cast_sub (card_le_card hsub),sub_mul,sub_div]

private theorem fraction_limit (hn : 1 ≤ n) (ha : 0 < a) (hab : a < b)
    (S : ℕ → Finset (Ideal (𝓞 K)))
    (hs : Tendsto (fun X : ℕ => ((S X).card:ℝ) * Real.log X / (X:ℝ)^n)
      atTop (𝓝 ((b-a)/(n:ℝ)))) :
    Tendsto (fun X : ℕ => ((S X).card:ℝ) / (window K n a b X).card * Real.log X)
      atTop (𝓝 (1 / ((n:ℝ) * dedekindZeta_residue K))) := by
  have hr := dedekindZeta_residue_pos K
  have hp := sub_pos.mpr hab
  have h := hs.div (window_limit K hn ha hab) (mul_pos hr hp).ne'
  rw [show (b-a) / (n:ℝ) / (dedekindZeta_residue K * (b-a)) =
        1/((n:ℝ)*dedekindZeta_residue K) by field_simp] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with X hX
  have hpow : (X:ℝ)^n ≠ 0 := by positivity
  rw [Pi.div_apply,div_div_div_cancel_right₀ hpow,div_mul_eq_mul_div]

theorem prime_fraction_limit (hn : 1 ≤ n) (ha : 0 < a) (hab : a < b) :
    Tendsto (fun X : ℕ => ((primeWindow K n a b X).card:ℝ) /
      (window K n a b X).card * Real.log X) atTop
        (𝓝 (1 / ((n:ℝ) * dedekindZeta_residue K))) :=
  fraction_limit K hn ha hab (primeWindow K n a b) (prime_window_limit K hn ha hab)

theorem cutoff_eq_floor_sqrt (n : ℕ) (hb : 0 ≤ b) (X : ℕ) :
    cutoff n b X = ⌊Real.sqrt (b * (X:ℝ)^n)⌋₊ := by
  have h : 0 ≤ b*(X:ℝ)^n := by positivity
  apply eq_of_forall_le_iff
  intro j
  rw [cutoff,Nat.le_sqrt',Nat.le_floor_iff h,Nat.cast_pow,
    Nat.le_floor_iff (Real.sqrt_nonneg _),Real.le_sqrt (Nat.cast_nonneg j) h]

theorem window_above_cutoff (hn : 1 ≤ n) (ha : 0 < a) (hab : a < b) :
    ∀ᶠ X : ℕ in atTop, ∀ I ∈ window K n a b X,
      I ≠ ⊥ ∧ I ≠ ⊤ ∧ cutoff n b X < I.absNorm ∧ I.absNorm ≤ ⌊b * (X:ℝ)^n⌋₊ := by
  have hb := ha.trans hab
  filter_upwards [((power_atTop hn).const_mul_atTop ha).eventually (eventually_ge_atTop (1:ℝ)),
    ((power_atTop hn).const_mul_atTop (sq_pos_of_pos ha)).eventually (eventually_ge_atTop b)]
    with X hx hX
  have ht : (cutoff n b X:ℝ) ≤ a*(X:ℝ)^n := by
    rw [cutoff_eq_floor_sqrt n hb.le X]
    apply (Nat.floor_le (Real.sqrt_nonneg _)).trans
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, pow_two ((X:ℝ)^n), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hX (by positivity)
  intro I hI
  obtain ⟨hl,hu⟩ := (mem_window K n ha.le hb.le X I).mp hI
  have hi : (1:ℝ) < I.absNorm := hx.trans_lt hl
  have htI : cutoff n b X < I.absNorm := by exact_mod_cast ht.trans_lt hl
  refine ⟨?_, ?_, htI, (Nat.le_floor_iff (by positivity)).mpr hu⟩
  · intro he
    rw [Ideal.absNorm_eq_zero_iff.mpr he, Nat.cast_zero] at hi
    exact (not_lt.mpr zero_le_one) hi
  · intro he
    rw [Ideal.absNorm_eq_one_iff.mpr he, Nat.cast_one] at hi
    exact (lt_irrefl _) hi

theorem rough_bounds (hn : 1 ≤ n) (ha : 0 < a) (hab : a < b) :
    ∀ᶠ X : ℕ in atTop,
      (primeWindow K n a b X).card ≤ (roughWindow K n a b X).card ∧
      (roughWindow K n a b X).card ≤ (primeWindow K n a b X).card +
        Module.finrank ℚ K * cutoff n b X := by
  filter_upwards [window_above_cutoff K hn ha hab] with X hX
  exact rough_count_bounds _ _ _ (Nat.lt_succ_sqrt' _) hX

private theorem sqrt_log_error (hn : 1 ≤ n) (hb : 0 < b) (D : ℝ) :
    Tendsto (fun X : ℕ => D * Real.sqrt (b*(X:ℝ)^n) * Real.log X / (X:ℝ)^n)
      atTop (𝓝 0) := by
  have hl : Tendsto (fun x : ℝ => Real.log x / Real.sqrt x) atTop (𝓝 0) := by
    simpa only [Real.sqrt_eq_rpow] using
      (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero
  have h := (hl.comp (power_atTop hn)).const_mul (D*Real.sqrt b/(n:ℝ))
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with X hX
  have hx : 0 < (X:ℝ)^n := by positivity
  have hs := Real.sqrt_pos_of_pos hx
  simp only [Function.comp_apply, Real.log_pow, Real.sqrt_mul hb.le]
  field_simp
  rw [Real.sq_sqrt hx.le]

theorem rough_window_limit (hn : 1 ≤ n) (ha : 0 < a) (hab : a < b) :
    Tendsto (fun X : ℕ => ((roughWindow K n a b X).card:ℝ) * Real.log X / (X:ℝ)^n)
      atTop (𝓝 ((b-a)/(n:ℝ))) := by
  have hp := prime_window_limit K hn ha hab
  have hb := ha.trans hab
  have hu := hp.add (sqrt_log_error hn hb (Module.finrank ℚ K:ℝ))
  rw [add_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hp hu
  · filter_upwards [rough_bounds K hn ha hab, eventually_ge_atTop (1:ℕ)] with X hw hx
    have hlog := Real.log_nonneg (by exact_mod_cast hx : (1:ℝ) ≤ X)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hw.1) hlog) (by positivity)
  · filter_upwards [rough_bounds K hn ha hab, eventually_ge_atTop (1:ℕ)] with X hw hx
    have hlog := Real.log_nonneg (by exact_mod_cast hx : (1:ℝ) ≤ X)
    have ht : (cutoff n b X:ℝ) ≤ Real.sqrt (b*(X:ℝ)^n) := by
      rw [cutoff_eq_floor_sqrt n hb.le X]
      exact Nat.floor_le (Real.sqrt_nonneg _)
    rw [← add_div, ← add_mul]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ hlog
    have h := Nat.cast_le (α := ℝ) |>.mpr hw.2
    rw [Nat.cast_add,Nat.cast_mul] at h
    exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht (by positivity)))

theorem rough_fraction_limit (hn : 1 ≤ n) (ha : 0 < a) (hab : a < b) :
    Tendsto (fun X : ℕ => ((roughWindow K n a b X).card:ℝ) /
      (window K n a b X).card * Real.log X) atTop
        (𝓝 (1 / ((n:ℝ) * dedekindZeta_residue K))) :=
  fraction_limit K hn ha hab (roughWindow K n a b) (rough_window_limit K hn ha hab)

end MaynardComparison
