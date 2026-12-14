import Mathlib
import Main
import Conjectures.Goldbach.KcOmegaVeryShortAsymptotic.MinorArcs

namespace PerelliPintzDraft
noncomputable section
theorem mangoldt_square_sum (X : ℕ) :
    (∑ n ∈ Finset.Icc 1 X, ArithmeticFunction.vonMangoldt n ^ 2) ≤
      (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
  calc
    _ ≤ ∑ _n ∈ Finset.Icc 1 X, Real.log (X : ℝ) ^ 2 := by
      apply Finset.sum_le_sum
      intro n hn
      obtain ⟨hn₁, hnX⟩ := Finset.mem_Icc.mp hn
      have hl : Real.log (n : ℝ) ≤ Real.log (X : ℝ) :=
        Real.log_le_log (by exact_mod_cast (show 0 < n by omega)) (by exact_mod_cast hnX)
      exact pow_le_pow_left₀ ArithmeticFunction.vonMangoldt_nonneg
        (ArithmeticFunction.vonMangoldt_le_log.trans hl) 2
    _ = _ := by simp [Nat.card_Icc, nsmul_eq_mul]

def minor (B : ℝ) (X : ℕ) : Set ℝ :=
  let Q : ℕ := Nat.floor ((Real.log (X : ℝ)) ^ B);
      let majorArcs : Set ℝ :=
        {α : ℝ | 0 ≤ α ∧ α ≤ 1 ∧
          ∃ (q a : ℕ), 1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ Nat.Coprime a q ∧
            |α - (a : ℝ) / (q : ℝ)| ≤ (Q : ℝ) / (X : ℝ)};
      let minorArcs : Set ℝ := Set.Icc (0 : ℝ) 1 \ majorArcs
  minorArcs
def primeSum (X : ℕ) : ℝ → ℂ :=
  let S : ℝ → ℂ := fun α =>
        ∑ n ∈ Finset.Icc 1 X,
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ))
  S

def energy (B : ℝ) (X H : ℕ) : ℝ := by
  letI := Classical.propDecidable
  classical
  exact (∑ k ∈ (Finset.Ioc X (X + H)).filter (fun k : ℕ => 2 ∣ k),
          ‖MeasureTheory.integral (MeasureTheory.Measure.restrict MeasureTheory.volume (minor B X))
            (fun α : ℝ =>
              (primeSum X α) ^ 2 * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ)))‖ ^ 2)

def weight (A : ℝ) (X H : ℕ) : ℝ :=
  (H : ℝ) * (X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ (-A)

/-- Bounds all normalized errors on the finite initial square. -/
theorem finite_patch (f : ℕ → ℕ → ℝ) (N : ℕ) :
    ∃ c : ℝ, ∀ x h : ℕ, x ≤ N → h ≤ N → f x h ≤ c := by
  let g : Fin (N+1) × Fin (N+1) → ℝ := fun p => f p.1.val p.2.val
  obtain ⟨c, hc⟩ := (Set.finite_range g).bddAbove
  refine ⟨c, ?_⟩
  intro x h hx hh
  exact hc ⟨(⟨x, by omega⟩, ⟨h, by omega⟩), rfl⟩

end
end PerelliPintzDraft

namespace PerelliPintzCutoff
noncomputable section

def ramp (t x : ℝ) := max (t-x) 0

/-- Continuously scaled version of the repository's tent with support [m,4m]. -/
def tent (m x : ℝ) :=
  if x ≤ m ∨ 4*m ≤ x then 0 else if x ≤ 2*m then (x-m)/m else (4*m-x)/(2*m)

def extrap (m t x : ℝ) := (t/m-1)*ramp (2*m) x + (2-t/m)*ramp m x

theorem tent_second_difference (m x : ℝ) (hm : 0 < m) :
    2*m*tent m x = ramp (4*m) x - 3*ramp (2*m) x + 2*ramp m x := by
  unfold tent ramp
  split_ifs with h h₂
  · rcases h with h | h
    · rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]
      ring
    · rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
      ring
  · push Not at h
    rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_right (by linarith)]
    field_simp
    ring
  · push Not at h
    rw [max_eq_left (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
    field_simp
    ring

theorem extrap_step (m t x : ℝ) (hm : 0 < m) :
    extrap (2*m) t x = extrap m t x + (t-2*m)*tent m x := by
  have h := tent_second_difference m x hm
  unfold extrap
  rw [show 2*(2*m) = 4*m by ring]
  have htent : tent m x = (ramp (4*m) x - 3*ramp (2*m) x + 2*ramp m x)/(2*m) := by
    apply (eq_div_iff (by positivity)).2
    linarith only [h]
  rw [htent]
  field_simp
  ring

theorem dyadic_expansion (m t x : ℝ) (hm : 0 < m) (r : ℕ) :
    extrap ((2:ℝ)^r*m) t x = extrap m t x +
      ∑ i ∈ Finset.range r, (t-2*(2^i*m))*tent (2^i*m) x := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, show (2:ℝ)^r*2*m=2*(2^r*m) by ring,
      extrap_step _ _ _ (by positivity), ih, Finset.sum_range_succ]
    ring

theorem ramp_expansion (m x : ℝ) (hm : 0 < m) (r : ℕ) :
    let t := (2:ℝ)^r*m
    ramp t x = extrap m t x +
      ∑ i ∈ Finset.range r, (t-2*(2^i*m))*tent (2^i*m) x := by
  dsimp only
  have ht : (2:ℝ)^r*m ≠ 0 := by positivity
  simpa [extrap, ht, show (2:ℝ)-1 = 1 by norm_num] using dyadic_expansion m ((2:ℝ)^r*m) x hm r

end
end PerelliPintzCutoff


namespace PerelliPintzCutoff
noncomputable section

def blockSum (m : ℝ) (r : ℕ) (x : ℝ) :=
  ∑ i ∈ Finset.range r, ((2:ℝ)^r*m-2*(2^i*m))*tent (2^i*m) x

def approxCut (m m' : ℝ) (r : ℕ) (x : ℝ) :=
  (blockSum m' r x - blockSum m r x) / ((2:ℝ)^r*(m'-m))

theorem extrap_zero (m t x : ℝ) (hm : 0 ≤ m) (hx : 2*m ≤ x) : extrap m t x = 0 := by
  simp [extrap, ramp, max_eq_right (show 2*m-x ≤ 0 by linarith),
    max_eq_right (show m-x ≤ 0 by linarith)]

theorem cutoff_as_difference (m m' : ℝ) (r : ℕ) (x : ℝ) (hm : 0 < m) (hp : m < m')
    (hx : 2*m' ≤ x) : approxCut m m' r x =
      (ramp (2^r*m') x-ramp (2^r*m) x)/(2^r*(m'-m)) := by
  have one (b : ℝ) (hb : 0 < b) (hb' : 2*b ≤ x) :
      ramp (2^r*b) x = blockSum b r x := by
    simpa only [blockSum, extrap_zero b _ x hb.le hb', zero_add] using ramp_expansion b x hb r
  rw [one m hm (by linarith), one m' (by linarith) hx, approxCut]

theorem ramp_difference_bounds (t u x : ℝ) (h : t < u) :
    0 ≤ (ramp u x - ramp t x)/(u-t) ∧ (ramp u x - ramp t x)/(u-t) ≤ 1 := by
  have hd : 0 < u-t := sub_pos.mpr h
  constructor
  · apply div_nonneg _ hd.le
    exact sub_nonneg.mpr (max_le_max (by linarith : t-x ≤ u-x) le_rfl)
  · rw [div_le_iff₀ hd, one_mul]
    unfold ramp
    rcases le_total x t with h₁ | h₁
    · rw [max_eq_left (by linarith), max_eq_left (by linarith)]
      linarith
    · rw [max_eq_right (show t-x ≤ 0 by linarith)]
      rw [sub_zero]
      exact max_le (by linarith) (by linarith)

theorem exact_off_transition (m m' x X : ℝ) (r : ℕ) (hm : 0 < m) (hp : m < m')
    (hx : 2*m' ≤ x) (hl : 2^r*m ≤ X) (hu : X < 2^r*m')
    (hout : x ≤ 2^r*m ∨ 2^r*m' ≤ x) :
    approxCut m m' r x = if x ≤ X then 1 else 0 := by
  rw [cutoff_as_difference m m' r x hm hp hx]
  have hg : (0:ℝ) < 2^r := by positivity
  have hg' : (2:ℝ)^r*(m'-m) ≠ 0 := mul_ne_zero hg.ne' (sub_pos.mpr hp).ne'
  rcases hout with h | h
  · rw [ite_eq_left_iff.mpr (fun hbad => (hbad (h.trans hl)).elim)]
    unfold ramp
    rw [max_eq_left (by linarith), max_eq_left (by linarith), div_eq_one_iff_eq hg']
    ring
  · rw [ite_eq_right_iff.mpr (fun hbad => False.elim (by linarith))]
    unfold ramp
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    simp

end
end PerelliPintzCutoff


namespace PerelliPintzCutoff
noncomputable section

theorem tent_bounds (m x : ℝ) (hm : 0 < m) : 0 ≤ tent m x ∧ tent m x ≤ 1 := by
  unfold tent
  split_ifs with h h'
  · norm_num
  · push Not at h
    exact ⟨div_nonneg (by linarith) hm.le, (div_le_one hm).2 (by linarith)⟩
  · push Not at h
    exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩

theorem blockSum_bounds (m x : ℝ) (r : ℕ) (hm : 0 < m) :
    0 ≤ blockSum m r x ∧ blockSum m r x ≤ (r:ℝ)*(2^r*m) := by
  have coef (i : ℕ) (hi : i ∈ Finset.range r) :
      0 ≤ (2:ℝ)^r*m - 2*(2^i*m) := by
    have h := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (Finset.mem_range.mp hi) : (2:ℝ)^(i+1) ≤ 2^r)
    rw [pow_succ] at h
    nlinarith only [mul_le_mul_of_nonneg_right h hm.le]
  unfold blockSum
  constructor
  · exact Finset.sum_nonneg fun i hi =>
      mul_nonneg (coef i hi) (tent_bounds _ _ (by positivity)).1
  · calc
      _ ≤ ∑ _i ∈ Finset.range r, ((2:ℝ)^r*m) := by
        apply Finset.sum_le_sum
        intro i hi
        have ht := (tent_bounds (2^i*m) x (by positivity)).2
        calc
          _ ≤ _ := mul_le_mul_of_nonneg_left ht (coef i hi)
          _ ≤ _ := by
            rw [mul_one]
            exact sub_le_self _ (by positivity)
      _ = _ := by simp [nsmul_eq_mul]

end
end PerelliPintzCutoff

namespace PerelliPintzCutoff
noncomputable section

theorem grid_brackets (X h g : ℕ) (hg : 0 < g) :
    let a := X/g
    let b := (X+h)/g + 1
    g*a ≤ X ∧ X+h < g*b ∧ h ≤ g*(b-a) ∧ g*(b-a) ≤ h+2*g ∧ a < b := by
  dsimp
  have lo := Nat.div_add_mod X g
  have hi := Nat.div_add_mod (X+h) g
  have lr := Nat.mod_lt X hg
  have hr := Nat.mod_lt (X+h) hg
  have hab : X/g ≤ (X+h)/g+1 := by
    have : X/g ≤ (X+h)/g := Nat.div_le_div_right (by omega)
    omega
  rw [Nat.mul_sub, Nat.mul_add, Nat.mul_one]
  have hab' : X/g < (X+h)/g+1 := by
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
  omega

theorem low_error_bound (m m' x X : ℝ) (r : ℕ) (hm : 0 < m) (hp : m < m') :
    |(if x ≤ X then (1:ℝ) else 0) - approxCut m m' r x| ≤
      1 + ((r:ℝ)*(2^r*m') + r*(2^r*m))/(2^r*(m'-m)) := by
  have h₁ := blockSum_bounds m x r hm
  have h₂ := blockSum_bounds m' x r (by linarith)
  have hd : 0 < (2:ℝ)^r*(m'-m) := by positivity
  have hb : |blockSum m' r x-blockSum m r x| ≤ r*(2^r*m') + r*(2^r*m) := by
    calc
      _ ≤ _ := abs_sub (blockSum m' r x) (blockSum m r x)
      _ ≤ _ := by rw [abs_of_nonneg h₁.1, abs_of_nonneg h₂.1]; linarith
  calc
    _ ≤ |(if x ≤ X then (1:ℝ) else 0)| + |approxCut m m' r x| := abs_sub _ _
    _ ≤ _ := by
      unfold approxCut
      rw [abs_div, abs_of_pos hd]
      apply add_le_add _ (div_le_div_of_nonneg_right hb hd.le)
      split_ifs <;> norm_num

end
end PerelliPintzCutoff


namespace PerelliPintzCutoff
noncomputable section

theorem cutoff_band_error (m m' x X : ℝ) (r : ℕ) (hm : 0 < m) (hp : m < m')
    (hx : 2*m' ≤ x) :
    |(if x ≤ X then (1:ℝ) else 0)-approxCut m m' r x| ≤ 1 := by
  rw [cutoff_as_difference m m' r x hm hp hx, mul_sub]
  have hh := ramp_difference_bounds ((2:ℝ)^r*m) (2^r*m') x
    (mul_lt_mul_of_pos_left hp (by positivity))
  rw [abs_le]
  split_ifs <;> constructor <;> linarith

theorem restricted_count (S T : Finset ℕ) (v : ℝ) (hv : 0 ≤ v) :
    (∑ n ∈ S, if n ∈ T then v else 0) ≤ T.card*v := by
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ hv
  exact_mod_cast Finset.card_le_card (show S.filter (· ∈ T) ⊆ T from fun n hn => (Finset.mem_filter.mp hn).2)

theorem mangoldt_cutoff_error (m m' X : ℕ) (r : ℕ) (hm : 0 < m) (hp : m < m')
    (hl : 2^r*m ≤ X) (hu : X < 2^r*m') :
    let t := 2^r*m
    let u := 2^r*m'
    let K : ℝ := 1 + ((r:ℝ)*(2^r*(m':ℝ)) + r*(2^r*(m:ℝ)))/(2^r*((m':ℝ)-m))
    let L := Real.log (u:ℝ)
    (∑ n ∈ Finset.Icc 1 u, (ArithmeticFunction.vonMangoldt n *
        ((if n ≤ X then (1:ℝ) else 0) - approxCut m m' r n))^2) ≤
      ((2*m':ℕ):ℝ)*(L*K)^2 + ((u-t:ℕ):ℝ)*L^2 := by
  intro t u K L
  let s := Finset.Icc 1 u
  let low := Finset.Icc 1 (2*m')
  let band := Finset.Ioc t u
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  have hpR : (m:ℝ) < m' := by exact_mod_cast hp
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have htR : (2:ℝ)^r*m ≤ X := by exact_mod_cast hl
  have huR : (X:ℝ) < 2^r*(m':ℝ) := by exact_mod_cast hu
  have hU₁ : 1 ≤ u := by dsimp [u]; omega
  have hL : 0 ≤ L := Real.log_nonneg (by exact_mod_cast hU₁)
  calc
    _ ≤ ∑ n ∈ s, ((if n ∈ low then (L*K)^2 else 0) + (if n ∈ band then L^2 else 0)) := by
      apply Finset.sum_le_sum
      intro n hn
      obtain ⟨h₁,hnu⟩ := Finset.mem_Icc.mp hn
      have hw : |ArithmeticFunction.vonMangoldt n| ≤ L := by
        rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        exact ArithmeticFunction.vonMangoldt_le_log.trans
          (Real.log_le_log (by exact_mod_cast (show 0 < n by omega)) (by exact_mod_cast hnu))
      rw [← sq_abs (ArithmeticFunction.vonMangoldt n * _), abs_mul]
      have heq : (if n ≤ X then (1:ℝ) else 0) = (if (n:ℝ) ≤ (X:ℝ) then 1 else 0) := by simp
      rw [heq]
      by_cases hlow : n ∈ low
      · simp only [hlow, ↓reduceIte]
        have h := mul_le_mul hw (low_error_bound m m' n X r hmR hpR) (abs_nonneg _) hL
        have hsq := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (abs_nonneg _)) h 2
        apply hsq.trans
        exact le_add_of_nonneg_right (by split_ifs <;> positivity)
      · have hn' : 2*m' < n := by
          by_contra! h
          exact hlow (Finset.mem_Icc.mpr ⟨h₁,h⟩)
        have hx : (2:ℝ)*m' ≤ n := by exact_mod_cast hn'.le
        simp only [hlow, ↓reduceIte, zero_add]
        by_cases hb : n ∈ band
        · simp only [hb, ↓reduceIte]
          have h := mul_le_mul hw (cutoff_band_error m m' n X r hmR hpR hx) (abs_nonneg _) hL
          rw [mul_one] at h
          exact pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (abs_nonneg _)) h 2
        · have hnt : n ≤ t := by
            by_contra! h
            exact hb (Finset.mem_Ioc.mpr ⟨h,hnu⟩)
          rw [exact_off_transition m m' n X r hmR hpR hx htR huR (Or.inl (by exact_mod_cast hnt))]
          simp [hb]
    _ ≤ (low.card:ℝ)*(L*K)^2 + (band.card:ℝ)*L^2 := by
      rw [Finset.sum_add_distrib]
      exact add_le_add (restricted_count s low _ (sq_nonneg _)) (restricted_count s band _ (sq_nonneg _))
    _ = _ := by simp [low, band, Nat.card_Icc]

end
end PerelliPintzCutoff

namespace PerelliPintzTransfer
open KcOmegaVeryShortAsymptotic.MinorArcs KcOmegaVeryShortAsymptotic.Basic
open MeasureTheory
open scoped Classical
noncomputable section

theorem grh_signature : DirichletLZerosOnLine = SingleN2sSelberg.GRHProp := rfl

theorem tent_signature (m n : ℕ) :
    PerelliPintzCutoff.tent m n = tent m n := by
  have h₁ : (4*(m:ℝ) ≤ n) ↔ 4*m ≤ n := by constructor <;> intro h <;> exact_mod_cast h
  have h₂ : ((n:ℝ) ≤ 2*m) ↔ n ≤ 2*m := by constructor <;> intro h <;> exact_mod_cast h
  simp [PerelliPintzCutoff.tent, tent, h₁, h₂]

/-- Direct specialization of the project's analytic theorem to a single tent. -/
theorem single_tent (h : DirichletLZerosOnLine) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X M H q : ℕ) (P W : ℝ), 1 ≤ X → 500 ≤ M →
      4*M ≤ 8*X → 4 ≤ H → 4 ≤ q → q ≤ 2*M →
      1 ≤ P → 1 ≤ W → W/(X:ℝ) ≤ 1/2 → ∀ θ : ℝ,
      (∫ β in (θ-1/(4*(H:ℝ)))..(θ+1/(4*(H:ℝ))),
        if β ∈ minorArcs X P W then ‖S_tent M β‖^2 else 0) ≤
      C*((X:ℝ)*Real.log (16*X+2:ℝ)^4/P^2 + (X:ℝ)/W +
        ((q:ℝ)/H+1/(q:ℝ))*(X:ℝ)*Real.log (16*X+2:ℝ)^6 +
        (q:ℝ)*Real.log (16*X+2:ℝ)^6) := by
  obtain ⟨C,hC,hb⟩ := minor_arc_short_interval_L2 h
  refine ⟨C,hC,?_⟩
  intro X M H q P W hX hM hsize hH hq hqM hP hW hW' θ
  simpa [S_total] using hb X M 0 H q P W hX hM (by simpa using hsize) hH hq hqM hP hW hW' θ

theorem integrated_combination {ι : Type*} (s : Finset ι) (a : ι → ℂ) (F : ι → ℝ → ℂ)
    (μ : Measure ℝ) (V : ℝ) (hint : ∀ i ∈ s, Integrable (fun x => ‖F i x‖^2) μ)
    (hb : ∀ i ∈ s, (∫ x, ‖F i x‖^2 ∂μ) ≤ V) :
    (∫ x, ‖∑ i ∈ s, a i * F i x‖^2 ∂μ) ≤
      ((∑ i ∈ s, ‖a i‖^2) * s.card) * V := by
  let A := ∑ i ∈ s, ‖a i‖^2
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hi : Integrable (fun x => ∑ i ∈ s, ‖F i x‖^2) μ := integrable_finsetSum s hint
  calc
    _ ≤ ∫ x, A*(∑ i ∈ s, ‖F i x‖^2) ∂μ := by
      apply integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => sq_nonneg _)) (hi.const_mul A)
      apply Filter.Eventually.of_forall
      intro x
      have hn := norm_sum_le s (fun i => a i * F i x)
      simp_rw [norm_mul] at hn
      exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans
        (Finset.sum_mul_sq_le_sq_mul_sq s (fun i => ‖a i‖) (fun i => ‖F i x‖))
    _ = A*(∑ i ∈ s, ∫ x, ‖F i x‖^2 ∂μ) := by rw [integral_const_mul, integral_finsetSum s hint]
    _ ≤ A*(∑ _i ∈ s, V) := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hb) hA
    _ = _ := by simp [A, nsmul_eq_mul, mul_assoc]

end
end PerelliPintzTransfer


namespace PerelliPintzTransfer
open KcOmegaVeryShortAsymptotic.ShortParseval KcOmegaVeryShortAsymptotic.Basic
open MeasureTheory
noncomputable section

theorem nat_parseval (s : Finset ℕ) (c : ℕ → ℂ) :
    (∫ θ in (0:ℝ)..1, ‖∑ n ∈ s, c n * ee ((n:ℝ)*θ)‖^2) = ∑ n ∈ s, ‖c n‖^2 := by
  have hi : ∀ a ∈ s, ∀ b ∈ s, (a:ℤ) = b → a=b := fun _ _ _ _ h => by exact_mod_cast h
  simpa only [Finset.sum_image hi, Int.toNat_natCast, Int.cast_natCast] using
    (parseval_trig_poly_unit (I := s.image (fun n : ℕ => (n:ℤ))) (fun z => c z.toNat))

theorem residual_parseval (m m' X : ℕ) (r : ℕ) (hm : 0 < m) (hp : m < m')
    (hl : 2^r*m ≤ X) (hu : X < 2^r*m') :
    let u := 2^r*m'
    let t := 2^r*m
    let K : ℝ := 1 + ((r:ℝ)*(2^r*(m':ℝ)) + r*(2^r*(m:ℝ)))/(2^r*((m':ℝ)-m))
    let L := Real.log (u:ℝ)
    let c (n : ℕ) : ℝ := ArithmeticFunction.vonMangoldt n *
      ((if n ≤ X then (1:ℝ) else 0) - PerelliPintzCutoff.approxCut m m' r n)
    (∫ θ in (0:ℝ)..1, ‖∑ n ∈ Finset.Icc 1 u, (c n : ℂ) * ee ((n:ℝ)*θ)‖^2) ≤
      ((2*m':ℕ):ℝ)*(L*K)^2 + ((u-t:ℕ):ℝ)*L^2 := by
  intro u t K L c
  rw [nat_parseval]
  simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using
    (show ∑ n ∈ Finset.Icc 1 u, (c n)^2 ≤ _ from
      PerelliPintzCutoff.mangoldt_cutoff_error m m' X r hm hp hl hu)

end
end PerelliPintzTransfer


namespace PerelliPintzTransfer
open KcOmegaVeryShortAsymptotic.MinorArcs
open MeasureTheory

/-- Integer numerators outside [0,q] give no extra arc inside the unit interval. -/
theorem frozen_minor_eq (B : ℝ) (X : ℕ) :
    let Q := Nat.floor (Real.log (X:ℝ)^B)
    PerelliPintzDraft.minor B X = Set.Icc (0:ℝ) 1 ∩ minorArcs X Q Q := by
  intro Q
  ext x
  change (x ∈ Set.Icc (0:ℝ) 1 ∧ ¬ (0 ≤ x ∧ x ≤ 1 ∧
    ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ Nat.Coprime a q ∧ |x-(a:ℝ)/q| ≤ (Q:ℝ)/X)) ↔
    (x ∈ Set.Icc (0:ℝ) 1 ∧ ¬ ∃ (q : ℕ) (a : ℤ), 1 ≤ q ∧ (q:ℝ) ≤ Q ∧
      Nat.Coprime a.natAbs q ∧ |x-(a:ℝ)/q| ≤ (Q:ℝ)/X)
  constructor
  · rintro ⟨hx, hm⟩
    refine ⟨hx, ?_⟩
    rintro ⟨q,a,hq,hqQ,hcop,hnear⟩
    have hqR : (0:ℝ)<q := by exact_mod_cast (show 0 < q by omega)
    have hQ : q ≤ Q := by exact_mod_cast hqQ
    apply hm
    refine ⟨hx.1,hx.2,?_⟩
    by_cases ha : a < 0
    · refine ⟨1,0,by decide,by omega,by decide,by decide,?_⟩
      have har : (a:ℝ) ≤ 0 := by exact_mod_cast ha.le
      have hdiv := div_nonpos_of_nonpos_of_nonneg har hqR.le
      simpa [abs_of_nonneg hx.1] using (show x ≤ (Q:ℝ)/X by linarith [(abs_le.mp hnear).2])
    · by_cases haq : a ≤ (q:ℤ)
      · lift a to ℕ using (by omega)
        refine ⟨q,a,hq,hQ,by exact_mod_cast haq,?_,?_⟩
        · simpa using hcop
        · simpa using hnear
      · refine ⟨1,1,by decide,by omega,by decide,by decide,?_⟩
        have har : (q:ℝ) ≤ a := by exact_mod_cast (show (q:ℤ) ≤ a by omega)
        have hone : (1:ℝ) ≤ a/q := (one_le_div hqR).2 har
        simp only [Nat.cast_one, div_one, abs_of_nonpos (sub_nonpos.mpr hx.2)]
        linarith [(abs_le.mp hnear).1]
  · rintro ⟨hx,hm⟩
    refine ⟨hx,?_⟩
    rintro ⟨_,_,q,a,hq,hqQ,_,hc,hn⟩
    exact hm ⟨q,(a:ℤ),hq,by exact_mod_cast hqQ,by simpa using hc,by simpa using hn⟩

end PerelliPintzTransfer

namespace PerelliPintzTransfer
open KcOmegaVeryShortAsymptotic.MinorArcs KcOmegaVeryShortAsymptotic.Basic
open PerelliPintzCutoff
open MeasureTheory
noncomputable section

def poly (N : ℕ) (w : ℕ → ℝ) (θ : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, ((w n * ArithmeticFunction.vonMangoldt n : ℝ):ℂ) * ee ((n:ℝ)*θ)

theorem poly_combination {ι : Type*} (s : Finset ι) (a : ι → ℝ) (w : ι → ℕ → ℝ)
    (N : ℕ) (θ : ℝ) : poly N (fun n => ∑ i ∈ s, a i*w i n) θ =
    ∑ i ∈ s, (a i:ℂ) * poly N (w i) θ := by
  unfold poly
  simp_rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro n _
  push_cast
  ring

theorem poly_tent_eq (N m : ℕ) (h : 4*m ≤ N) (θ : ℝ) :
    poly N (fun n => PerelliPintzCutoff.tent m n) θ = S_tent m θ := by
  unfold poly S_tent
  simp_rw [tent_signature, mul_comm (θ:ℝ)]
  symm
  apply Finset.sum_subset (fun _ hn => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1, (Finset.mem_Icc.mp hn).2.trans h⟩)
  intro n hn hn'
  have hh : 4*m ≤ n := by
    obtain ⟨h₁,_⟩ := Finset.mem_Icc.mp hn
    by_contra! h'
    exact hn' (Finset.mem_Icc.mpr ⟨h₁,h'.le⟩)
  simp [tent_eq_zero_of_ge m n hh]

def hatPoly (m r : ℕ) (θ : ℝ) : ℂ :=
  ∑ i ∈ Finset.range r, ((((2:ℝ)^r*m-2*(2^i*m)):ℝ):ℂ) * S_tent (2^i*m) θ

theorem poly_blockSum (m r N : ℕ) (h : 2*(2^r*m) ≤ N) (θ : ℝ) :
    poly N (fun n => blockSum m r n) θ = hatPoly m r θ := by
  unfold blockSum hatPoly
  rw [poly_combination]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Finset.mem_range.mp hi : i+1 ≤ r)
  have hs : 4*(2^i*m) ≤ N := by
    rw [pow_succ] at hpow
    have := Nat.mul_le_mul_right m hpow
    nlinarith only [h, this]
  have hfun : (fun n : ℕ => PerelliPintzCutoff.tent ((2:ℝ)^i*m) n) =
      (fun n : ℕ => PerelliPintzCutoff.tent (↑(2^i*m:ℕ):ℝ) n) := by push_cast; rfl
  rw [hfun,poly_tent_eq N (2^i*m) hs]

theorem sharp_poly (N X : ℕ) (hX : X ≤ N) (θ : ℝ) :
    poly N (fun n => if n ≤ X then 1 else 0) θ = PerelliPintzDraft.primeSum X θ := by
  unfold poly PerelliPintzDraft.primeSum ee
  simp only [Complex.ofReal_mul, Complex.ofReal_natCast]
  let F (n : ℕ) : ℂ := (ArithmeticFunction.vonMangoldt n : ℂ) *
    Complex.exp (2*(Real.pi:ℂ)*Complex.I*(n:ℂ)*(θ:ℂ))
  calc
    _ = ∑ n ∈ Finset.Icc 1 N, if n ≤ X then F n else 0 := by
      apply Finset.sum_congr rfl
      intro n _
      by_cases hn : n ≤ X <;> simp [hn,F,mul_assoc]
    _ = ∑ n ∈ (Finset.Icc 1 N).filter (· ≤ X), F n := by rw [Finset.sum_filter]
    _ = _ := by
      have hs : (Finset.Icc 1 N).filter (· ≤ X) = Finset.Icc 1 X := by
        ext n
        simp only [Finset.mem_filter, Finset.mem_Icc]
        omega
      rw [hs]

end
end PerelliPintzTransfer


namespace PerelliPintzTransfer
open KcOmegaVeryShortAsymptotic.MinorArcs KcOmegaVeryShortAsymptotic.Basic
open PerelliPintzCutoff MeasureTheory
noncomputable section

theorem poly_blockSum_to_endpoint (m r N : ℕ) (h : 2^r*m ≤ N) (θ : ℝ) :
    poly N (fun n => blockSum m r n) θ = hatPoly m r θ := by
  unfold blockSum hatPoly
  rw [poly_combination]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  by_cases he : i+1=r
  · subst r
    simp [pow_succ, show (2:ℝ)^i*2*m = 2*(2^i*m) by ring]
  · have hs : 4*(2^i*m) ≤ N := by
      have hpow : 2^(i+2) ≤ (2:ℕ)^r := Nat.pow_le_pow_right (by decide) (by omega)
      rw [pow_succ,pow_succ] at hpow
      have := Nat.mul_le_mul_right m hpow
      nlinarith only [h,this]
    have hf : (fun n : ℕ => PerelliPintzCutoff.tent ((2:ℝ)^i*m) n) =
        (fun n : ℕ => PerelliPintzCutoff.tent (↑(2^i*m:ℕ):ℝ) n) := by push_cast; rfl
    rw [hf,poly_tent_eq N (2^i*m) hs]

theorem poly_sub (N : ℕ) (w v : ℕ → ℝ) (θ : ℝ) :
    poly N (fun n => w n-v n) θ = poly N w θ-poly N v θ := by
  simp [poly,sub_mul,Finset.sum_sub_distrib]

theorem poly_div (N : ℕ) (w : ℕ → ℝ) (d θ : ℝ) :
    poly N (fun n => w n/d) θ = poly N w θ / (d:ℂ) := by
  unfold poly
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro n _
  push_cast
  ring

def sharpModel (m m' r : ℕ) (θ : ℝ) : ℂ :=
  (hatPoly m' r θ - hatPoly m r θ)/(((2:ℝ)^r*((m':ℝ)-m):ℝ):ℂ)

theorem approx_eq_model (N m m' r : ℕ) (hm : m ≤ m') (h : 2^r*m' ≤ N) (θ : ℝ) :
    poly N (fun n => approxCut m m' r n) θ = sharpModel m m' r θ := by
  unfold approxCut sharpModel
  rw [poly_div,poly_sub,poly_blockSum_to_endpoint m' r N h,
    poly_blockSum_to_endpoint m r N ((Nat.mul_le_mul_left _ hm).trans h)]

/-- Full-period energy of the difference between the frozen sum and the actual repository tents. -/
theorem sharp_model_error (m m' X r : ℕ) (hm : 0 < m) (hp : m < m')
    (hl : 2^r*m ≤ X) (hu : X < 2^r*m') :
    let u := 2^r*m'
    let t := 2^r*m
    let K : ℝ := 1 + ((r:ℝ)*(2^r*(m':ℝ)) + r*(2^r*(m:ℝ)))/(2^r*((m':ℝ)-m))
    let L := Real.log (u:ℝ)
    (∫ θ in (0:ℝ)..1, ‖PerelliPintzDraft.primeSum X θ - sharpModel m m' r θ‖^2) ≤
      ((2*m':ℕ):ℝ)*(L*K)^2 + ((u-t:ℕ):ℝ)*L^2 := by
  intro u t K L
  have hr := residual_parseval m m' X r hm hp hl hu
  refine le_trans (le_of_eq ?_) hr
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only
  rw [← sharp_poly u X hu.le θ, ← approx_eq_model u m m' r hp.le le_rfl θ, ← poly_sub]
  simp only [poly,u,mul_comm (ArithmeticFunction.vonMangoldt _)]

end
end PerelliPintzTransfer



namespace PerelliPintzTransfer
open KcOmegaVeryShortAsymptotic.MinorArcs
open MeasureTheory
noncomputable section

theorem hat_energy (m r : ℕ) (μ : Measure ℝ) (V : ℝ) (hV : 0 ≤ V)
    (hI : ∀ i ∈ Finset.range r, Integrable (fun θ => ‖S_tent (2^i*m) θ‖^2) μ)
    (hS : ∀ i ∈ Finset.range r, (∫ θ, ‖S_tent (2^i*m) θ‖^2 ∂μ) ≤ V) :
    (∫ θ, ‖hatPoly m r θ‖^2 ∂μ) ≤ ((r:ℝ)*(2^r*m))^2 * V := by
  let a (i : ℕ) : ℂ := (((2:ℝ)^r*m-2*(2^i*m):ℝ):ℂ)
  have h := integrated_combination (Finset.range r) a (fun i => S_tent (2^i*m)) μ V hI hS
  have ha : (∑ i ∈ Finset.range r, ‖a i‖^2) ≤ (r:ℝ)*((2:ℝ)^r*m)^2 := by
    calc
      _ ≤ ∑ _i ∈ Finset.range r, ((2:ℝ)^r*m)^2 := by
        apply Finset.sum_le_sum
        intro i hi
        have hp := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Finset.mem_range.mp hi) :
          (2:ℝ)^(i+1) ≤ 2^r)
        rw [pow_succ] at hp
        have hlo : 0 ≤ (2:ℝ)^r*m-2*(2^i*m) := by
          nlinarith only [mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg m : 0 ≤ (m:ℝ))]
        simp only [a, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlo]
        exact pow_le_pow_left₀ hlo (sub_le_self _ (by positivity)) 2
      _ = _ := by simp [nsmul_eq_mul]
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ hV
  rw [Finset.card_range]
  nlinarith only [mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg r : 0 ≤ (r:ℝ))]

/-- A local energy estimate for the model using actual tent estimates on the same measure. -/
theorem model_energy (m m' r : ℕ) (μ : Measure ℝ) (V : ℝ) (hV : 0 ≤ V)
    (hI : ∀ b ∈ ({m,m'} : Finset ℕ), ∀ i ∈ Finset.range r,
      Integrable (fun θ => ‖S_tent (2^i*b) θ‖^2) μ)
    (hS : ∀ b ∈ ({m,m'} : Finset ℕ), ∀ i ∈ Finset.range r,
      (∫ θ, ‖S_tent (2^i*b) θ‖^2 ∂μ) ≤ V)
    (hH : ∀ b ∈ ({m,m'} : Finset ℕ), Integrable (fun θ => ‖hatPoly b r θ‖^2) μ) :
    (∫ θ, ‖sharpModel m m' r θ‖^2 ∂μ) ≤
      2*((((r:ℝ)*(2^r*m'))^2 + ((r:ℝ)*(2^r*m))^2)*V) / ((2:ℝ)^r*((m':ℝ)-m))^2 := by
  let d : ℝ := (2:ℝ)^r*((m':ℝ)-m)
  have hm : m ∈ ({m,m'} : Finset ℕ) := by simp
  have hm' : m' ∈ ({m,m'} : Finset ℕ) := by simp
  have hnorm (θ : ℝ) :
      ‖hatPoly m' r θ - hatPoly m r θ‖^2 ≤
        2*(‖hatPoly m' r θ‖^2 + ‖hatPoly m r θ‖^2) := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (hatPoly m' r θ) (hatPoly m r θ)) 2
    nlinarith only [h,sq_nonneg (‖hatPoly m' r θ‖-‖hatPoly m r θ‖)]
  have hn := integral_mono_of_nonneg (μ := μ)
    (Filter.Eventually.of_forall fun θ => sq_nonneg ‖hatPoly m' r θ - hatPoly m r θ‖)
    (((hH m' hm').add (hH m hm)).const_mul 2) (Filter.Eventually.of_forall hnorm)
  simp only [Pi.add_apply,integral_const_mul,integral_add (hH m' hm') (hH m hm)] at hn
  have ha := hat_energy m' r μ V hV (hI m' hm') (hS m' hm')
  have hb := hat_energy m r μ V hV (hI m hm) (hS m hm)
  simp only [sharpModel,norm_div,div_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,integral_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  linarith only [hn,ha,hb]

end
end PerelliPintzTransfer

namespace PerelliPintzTransfer
open KcOmegaVeryShortAsymptotic.MinorArcs KcOmegaVeryShortAsymptotic.ShortParseval
open MeasureTheory
noncomputable section

theorem cont_hat (m r : ℕ) : Continuous (hatPoly m r) := by
  unfold hatPoly
  exact continuous_sum_helper _ _ fun i _ => continuous_const.mul (continuous_S_tent (2^i*m))

theorem cont_sharp (X : ℕ) : Continuous (PerelliPintzDraft.primeSum X) := by
  rw [show PerelliPintzDraft.primeSum X = poly X (fun n => if n ≤ X then 1 else 0) from
    funext fun θ => (sharp_poly X X le_rfl θ).symm]
  unfold poly
  exact continuous_sum_helper _ _ fun i _ => continuous_const.mul (continuous_ee_mul (i:ℝ))

end
end PerelliPintzTransfer

namespace PerelliPintzParameters
open PerelliPintzCutoff

theorem select_grid (y X : ℕ) (hy : 64 ≤ y) (hx : y^240 ≤ X) :
    ∃ r m b : ℕ, 0 < m ∧ m < b ∧ 2^r*m ≤ X ∧ X < 2^r*b ∧
      2^r*b ≤ 2*X ∧ b*y^16 ≤ 2*X ∧ r ≤ y^2 ∧ y^24 ≤ m ∧ Nat.sqrt X ≤ m ∧
      X ≤ (2^r*b - 2^r*m)*y^3 ∧ (2^r*b - 2^r*m)*y^3 ≤ 4*X := by
  let a := 2^(Nat.log 2 y)
  let r := Nat.log 2 y * 32
  let g := 2^r
  let h := X / y^3 + 1
  let m := X/g
  let b := (X+h)/g+1
  have hy1 : 1 ≤ y := by omega
  have ha : a ≤ y := Nat.pow_log_le_self 2 (by omega)
  have ha' : y < a*2 := by simpa [a, pow_succ] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) y
  have ha2 : y ≤ a^2 := by
    have ha3 : 2 ≤ a := by omega
    nlinarith only [ha'.le,Nat.mul_le_mul_left a ha3]
  have hg_eq : g = a^32 := by simp [g,r,a,pow_mul]
  have hgl : y^16 ≤ g := by
    calc
      y^16 ≤ (a^2)^16 := Nat.pow_le_pow_left ha2 16
      _ = a^32 := (pow_mul a 2 16).symm
      _ = g := hg_eq.symm
  have hgu : g ≤ y^32 := hg_eq ▸ Nat.pow_le_pow_left ha 32
  have hg : 0 < g := pow_pos (by decide) r
  have powX (n : ℕ) (hn : n ≤ 240) : y^n ≤ X :=
    (Nat.pow_le_pow_right hy1 hn).trans hx
  have gpow (n : ℕ) (hn : 32+n ≤ 240) : g*y^n ≤ X :=
    (Nat.mul_le_mul_right _ hgu).trans (by rw [← pow_add]; exact powX _ hn)
  have hm : y^24 ≤ m := (Nat.le_div_iff_mul_le hg).2 (by rw [mul_comm]; exact gpow 24 (by decide))
  have hmpos : 0 < m := lt_of_lt_of_le (pow_pos (by omega : 0 < y) _) hm
  obtain ⟨ht, hu, hdlo, hdhi, hmb⟩ := grid_brackets X h g hg
  change g*m ≤ X at ht
  change X+h < g*b at hu
  change h ≤ g*(b-m) at hdlo
  change g*(b-m) ≤ h+2*g at hdhi
  have hd : g*b-g*m = g*(b-m) := (Nat.mul_sub _ _ _).symm
  have y3pos : 0 < y^3 := pow_pos (by omega) _
  have hsmall : h*y^3 ≤ 2*X := by
    dsimp [h]
    rw [Nat.add_mul, Nat.one_mul]
    linarith only [Nat.div_mul_le_self X (y^3),powX 3 (by decide)]
  have hlarge : X ≤ h*y^3 := by
    have hh := Nat.div_add_mod X (y^3)
    have hr := Nat.mod_lt X y3pos
    dsimp [h]
    rw [Nat.add_mul,Nat.one_mul,mul_comm (X/y^3)]
    omega
  have upper : (g*b-g*m)*y^3 ≤ 4*X := by
    rw [hd]
    calc
      _ ≤ (h+2*g)*y^3 := Nat.mul_le_mul_right _ hdhi
      _ = h*y^3 + 2*(g*y^3) := by ring
      _ ≤ 4*X := by linarith only [hsmall, gpow 3 (by decide)]
  have yu : 4 ≤ y^3 := (by decide : 4 ≤ 64^3).trans (Nat.pow_le_pow_left hy 3)
  have du : (g*b-g*m)*4 ≤ 4*X := (Nat.mul_le_mul_left _ yu).trans upper
  have endbound : g*b ≤ 2*X := by omega
  have rbound : r ≤ y^2 := by
    calc
      r ≤ y*32 := Nat.mul_le_mul_right _ (Nat.log_le_self _ _)
      _ ≤ y*y := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have gs : g ≤ Nat.sqrt X := Nat.le_sqrt.mpr ((Nat.mul_le_mul hgu hgu).trans (by rw [← pow_add]; exact powX 64 (by decide)))
  have sm : Nat.sqrt X ≤ m := (Nat.le_div_iff_mul_le hg).mpr
    ((Nat.mul_le_mul_left (Nat.sqrt X) gs).trans (by simpa only [pow_two] using Nat.sqrt_le' X))
  exact ⟨r,m,b,hmpos,hmb,ht,(Nat.le_add_right X h).trans_lt hu,endbound,
    (Nat.mul_le_mul_left b hgl).trans (by simpa [mul_comm] using endbound),
    rbound,hm,sm,hlarge.trans (Nat.mul_le_mul_right _ (hd ▸ hdlo)),upper⟩

end PerelliPintzParameters

namespace PerelliPintzBudget
open Filter Topology Asymptotics Real

theorem pp_log_budget (r s c : ℝ) (hs : 0 < s) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, log (n:ℝ) ^ r ≤ c * (n:ℝ)^s := by
  apply (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (p := fun x : ℝ => log x ^ r ≤ c * x^s)
  filter_upwards [(isLittleO_log_rpow_rpow_atTop r hs).bound hc, eventually_ge_atTop (1:ℝ)] with x h hx
  have hL := log_nonneg hx
  simpa only [Real.norm_of_nonneg (Real.rpow_nonneg hL _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ x) _)] using h

theorem tent_budget (E X H L U q : ℝ)
    (hX : 0 < X) (hH : 0 < H) (hL : 1 ≤ L) (hU : 0 ≤ U) (hlog : U ≤ 2*L)
    (hq : 1 ≤ q) (hlo : L^(E+12) ≤ 2*q) (hhi : q ≤ L^(E+12))
    (hHH : (L^(E+12))^2 ≤ H) (hXX : (L^(E+12))^2 ≤ X) :
    X*U^4/q^2 + X/q + (q/H + 1/q)*X*U^6 + q*U^6 ≤ 290 * X / L^E := by
  let P := L^(E+12)
  have hl0 : 0 < L := by linarith
  have hq0 : 0 < q := by linarith
  have he : 0 < L^E := Real.rpow_pos_of_pos hl0 _
  have hP : 0 < P := Real.rpow_pos_of_pos hl0 _
  have h4 : U^4*L^E ≤ 16*P := calc
    _ ≤ (2*L)^4*L^E := by gcongr
    _ = 16*L^(E+4) := by rw [Real.rpow_add hl0]; norm_num; ring
    _ ≤ _ := by dsimp [P]; gcongr; linarith
  have h6 : U^6*L^E ≤ 64*P := calc
    _ ≤ (2*L)^6*L^E := by gcongr
    _ = 64*L^(E+6) := by rw [Real.rpow_add hl0]; norm_num; ring
    _ ≤ _ := by dsimp [P]; gcongr; linarith
  have h0 : L^E ≤ P := Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have hqP : q*P ≤ P^2 := by rw [pow_two]; gcongr
  have hb4 : (U^4*L^E)/q^2 ≤ 32 := by
    apply (div_le_iff₀ (pow_pos hq0 _)).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hq) hq0.le, h4, show P ≤ 2*q from hlo]
  have hb0 : L^E/q ≤ 2 := (div_le_iff₀ hq0).2 (h0.trans hlo)
  have hb61 : q*(U^6*L^E)/H ≤ 64 := by
    apply (div_le_iff₀ hH).2
    calc
      _ ≤ q*(64*P) := by gcongr
      _ = 64*(q*P) := by ring
      _ ≤ _ := by gcongr; exact hqP.trans hHH
  have hb62 : (U^6*L^E)/q ≤ 128 := by
    apply (div_le_iff₀ hq0).2
    linarith [show P ≤ 2*q from hlo]
  have hb63 : q*(U^6*L^E) ≤ 64*X := calc
    _ ≤ q*(64*P) := by gcongr
    _ = 64*(q*P) := by ring
    _ ≤ _ := by gcongr; exact hqP.trans hXX
  apply (le_div_iff₀ he).2
  calc
    _ = X * (U^4*L^E/q^2 + L^E/q + q*(U^6*L^E)/H + (U^6*L^E)/q) + q*(U^6*L^E) := by ring
    _ ≤ X * (32+2+64+128) + 64*X := by gcongr
    _ = _ := by ring

theorem tent_budget_eventually (E ε : ℝ) (hE : 0 ≤ E) (heps : 0 ≤ ε) :
    ∀ᶠ X : ℕ in atTop,
      let x := (X : ℝ)
      let L := log x
      let U := log (16*x+2)
      let q := ⌊L^(E+12)⌋₊
      ∀ H : ℕ, x^((1:ℝ)/3+ε) ≤ H → H ≤ X →
        4 ≤ H ∧ 4 ≤ q ∧ q ≤ Nat.sqrt X ∧ (q:ℝ)/x ≤ 1/2 ∧
        x*U^4/(q:ℝ)^2 + x/q + ((q:ℝ)/H + 1/q)*x*U^6 + q*U^6 ≤ 290 * x / L^E := by
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hn.eventually_ge_atTop 18, (Real.tendsto_log_atTop.comp hn).eventually_ge_atTop 16,
    pp_log_budget (2*(E+12)) ((1:ℝ)/3) 1 (by norm_num) (by norm_num)] with X hX hL hbudget
  dsimp only
  intro H hr hHX
  let x := (X:ℝ)
  let L := Real.log x
  let P := L^(E+12)
  let q := ⌊P⌋₊
  change 18 ≤ x at hX
  change 16 ≤ L at hL
  have hx : 0 < x := by linarith
  have hl : 1 ≤ L := by linarith
  have hl0 : 0 < L := by linarith
  have hP : 16 ≤ P := calc
    _ ≤ L := hL
    _ = L^(1:ℝ) := (Real.rpow_one _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hl (by linarith)
  have hP0 : 0 ≤ P := by linarith
  have hq1 := Nat.floor_le hP0
  have hq2 := Nat.lt_floor_add_one P
  change (q:ℝ) ≤ P at hq1
  change P < (q:ℝ)+1 at hq2
  have hq4 : 4 ≤ q := by exact_mod_cast (show (4:ℝ) ≤ q by linarith)
  have hPH : P^2 ≤ (H:ℝ) := calc
    _ = L^(2*(E+12)) := by dsimp [P]; rw [mul_comm,Real.rpow_mul hl0.le, Real.rpow_two]
    _ ≤ x^((1:ℝ)/3) := by simpa [x,L] using hbudget
    _ ≤ x^((1:ℝ)/3+ε) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    _ ≤ H := hr
  have hH4 : 4 ≤ H := by exact_mod_cast (show (4:ℝ) ≤ H by nlinarith [sq_nonneg (P-8)])
  have hPX : P^2 ≤ x := hPH.trans (by dsimp only [x]; exact_mod_cast hHX)
  have hqX : q ≤ Nat.sqrt X := by
    apply Nat.le_sqrt.mpr
    exact_mod_cast (show (q:ℝ)*(q:ℝ) ≤ (X:ℝ) from calc
      _ ≤ P*P := by gcongr
      _ = P^2 := by ring
      _ ≤ _ := hPX)
  have hU0 : 0 ≤ log (16*x+2) := Real.log_nonneg (by linarith)
  have hU : log (16*x+2) ≤ 2*L := calc
    _ ≤ log (x^2) := Real.log_le_log (by linarith) (by nlinarith [sq_nonneg (x-9)])
    _ = _ := by rw [Real.log_pow]; norm_num [L]
  refine ⟨hH4,hq4,hqX,(div_le_iff₀ hx).2 (by nlinarith [sq_nonneg (P-8)]), ?_⟩
  exact tent_budget E x H L _ q hx (by positivity) hl hU0 hU (by exact_mod_cast (show 1 ≤ q by omega))
    (by linarith) hq1 hPH hPX

end PerelliPintzBudget

namespace PerelliPintzBudget
theorem transfer_envelope (y x t u m r L C V : ℝ)
    (hy : 64 ≤ y) (hx : 0 < x) (ht : 0 ≤ t) (htx : t ≤ x) (hxu : x < u) (hu : u ≤ 2*x)
    (hm : 0 ≤ m) (hmy : m*y^16 ≤ 2*x) (hr : 0 ≤ r) (hry : r ≤ y^2)
    (hlo : x ≤ (u-t)*y^3) (hhi : (u-t)*y^3 ≤ 4*x)
    (hL : 0 ≤ L) (hLy : L ≤ 4*y) (hC : 0 ≤ C) (hV : V ≤ C*x/y^12) :
    2*(2*m*(L*(1+(r*u+r*t)/(u-t)))^2+(u-t)*L^2+2*((r*u)^2+(r*t)^2)*V/(u-t)^2)
      ≤ (2200*(1+C))*x/y := by
  let d := u-t
  have hd : 0 < d := by dsimp [d]; linarith
  have h1 : 1 ≤ y := by linarith
  have hy0 : 0 < y := by linarith
  have h5 : 1 ≤ y^5 := one_le_pow₀ h1
  have hu0 : 0 ≤ u := by linarith
  have hau : r*u/d ≤ 2*y^5 := by
    apply (div_le_iff₀ hd).mpr
    calc
      r*u ≤ y^2*(2*x) := mul_le_mul hry hu hu0 (sq_nonneg y)
      _ ≤ y^2*(2*(d*y^3)) := by gcongr
      _ = _ := by ring
  have hat : r*t/d ≤ y^5 := by
    apply (div_le_iff₀ hd).mpr
    calc
      r*t ≤ y^2*x := mul_le_mul hry htx ht (sq_nonneg y)
      _ ≤ y^2*(d*y^3) := by gcongr
      _ = _ := by ring
  let K := 1+(r*u+r*t)/d
  have hk0 : 0 ≤ K := by dsimp [K]; positivity
  have hk : K ≤ 4*y^5 := by dsimp [K]; rw [add_div]; linarith
  have hlk : L*K ≤ 16*y^6 := calc
    _ ≤ (4*y)*(4*y^5) := mul_le_mul hLy hk hk0 (by positivity)
    _ = _ := by ring
  have hp13 : y^13 ≤ y^16 := pow_le_pow_right₀ h1 (by decide)
  have hfirst : 2*m*(L*K)^2*y ≤ 1024*x := calc
    _ ≤ 2*m*(16*y^6)^2*y := by gcongr
    _ = 512*(m*y^13) := by ring
    _ ≤ 512*(m*y^16) := by gcongr
    _ ≤ 1024*x := by linarith
  have hsecond : d*L^2*y ≤ 64*x := calc
    _ ≤ d*(4*y)^2*y := by gcongr
    _ = 16*(d*y^3) := by ring
    _ ≤ 64*x := by change (u-t)*y^3 ≤ 4*x at hhi; dsimp [d]; linarith
  have ha0 : 0 ≤ r*u/d := by positivity
  have hb0 : 0 ≤ r*t/d := by positivity
  have hsumsq : (r*u/d)^2+(r*t/d)^2 ≤ 5*y^10 := calc
    _ ≤ (2*y^5)^2 + (y^5)^2 := add_le_add (pow_le_pow_left₀ ha0 hau 2) (pow_le_pow_left₀ hb0 hat 2)
    _ = _ := by ring
  have hthird : 2*((r*u)^2+(r*t)^2)*V/d^2*y ≤ 10*C*x := calc
    _ = 2*((r*u/d)^2+(r*t/d)^2)*V*y := by ring
    _ ≤ 2*((r*u/d)^2+(r*t/d)^2)*(C*x/y^12)*y := by gcongr
    _ ≤ 2*(5*y^10)*(C*x/y^12)*y := by gcongr
    _ = (10*C*x*y^11)/y^12 := by ring
    _ ≤ 10*C*x := by
      apply (div_le_iff₀ (by positivity : 0 < y^12)).mpr
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by decide : 11 ≤ 12)) (by positivity)
  apply (le_div_iff₀ hy0).mpr
  change 2*(2*m*(L*K)^2+d*L^2+2*((r*u)^2+(r*t)^2)*V/d^2)*y ≤ (2200*(1+C))*x
  nlinarith only [hfirst,hsecond,hthird,mul_nonneg hC hx.le,hx.le]
end PerelliPintzBudget

namespace PerelliPintzWindow
open MeasureTheory KcOmegaVeryShortAsymptotic.Basic KcOmegaVeryShortAsymptotic.MinorArcs KcOmegaVeryShortAsymptotic.ShortParseval
open PerelliPintzTransfer PerelliPintzDraft
open scoped Classical
noncomputable section

theorem prime_eq (X : ℕ) (θ : ℝ) : primeSum X θ = ∑ n ∈ Finset.Icc 1 X,
    (ArithmeticFunction.vonMangoldt n : ℂ) * ee ((n:ℝ)*θ) := by
  unfold primeSum ee
  apply Finset.sum_congr rfl
  intro n _
  push_cast
  ring_nf

theorem prime_per (X : ℕ) : Function.Periodic (primeSum X) 1 := by
  intro θ
  rw [prime_eq,prime_eq]
  apply Finset.sum_congr rfl
  intro n _
  rw [show (n : ℝ) * (θ + 1) = (n:ℝ)*θ + ((n:ℤ):ℝ) by push_cast; ring, ee_add_int]

theorem unit_energy (X : ℕ) : (∫ θ in (0:ℝ)..1, ‖primeSum X θ‖^2) ≤ X*Real.log (X:ℝ)^2 := by
  simp_rw [prime_eq]
  rw [nat_parseval]
  simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using mangoldt_square_sum X

theorem minor_coeff (B : ℝ) (X k : ℕ) : let Q := Nat.floor (Real.log (X:ℝ)^B)
    ; (∫ θ in minor B X, (primeSum X θ)^2 *
        Complex.exp (-2*(Real.pi:ℂ)*Complex.I*(k:ℂ)*(θ:ℂ))) =
      (∫ θ in (0:ℝ)..1, if θ ∈ minorArcs X Q Q then
        primeSum X θ * primeSum X θ * ee (-(k:ℝ)*θ) else 0) := by
  intro Q
  rw [frozen_minor_eq, intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  let f := fun θ : ℝ => primeSum X θ * primeSum X θ * ee (-(k:ℝ)*θ)
  change _ = ∫ θ in Set.Ioc (0:ℝ) 1, (minorArcs X Q Q).indicator f θ
  rw [setIntegral_indicator (measurableSet_minorArcs X Q Q),setIntegral_congr_set (ae_eq_set_inter Ioc_ae_eq_Icc .rfl)]
  apply setIntegral_congr_fun (measurableSet_Icc.inter (measurableSet_minorArcs X Q Q))
  intro θ _
  dsimp [f,ee]; push_cast; ring_nf

theorem frozen_energy_from_window (B : ℝ) (X H : ℕ) (hH : 1 ≤ H) (V : ℝ) (hV : 0 ≤ V)
    (hloc : ∀ θ : ℝ, let Q := Nat.floor (Real.log (X:ℝ)^B);
      (∫ β in (θ-1/(4*(H:ℝ)))..(θ+1/(4*(H:ℝ))),
        if β ∈ minorArcs X Q Q then ‖primeSum X β‖^2 else 0) ≤ V) :
    energy B X H ≤ (Real.pi^2/2)*H*V*(X*Real.log (X:ℝ)^2) := by
  let Q := Nat.floor (Real.log (X:ℝ)^B)
  let S := minorArcs X Q Q
  let f := fun k : ℕ => ‖∫ β in (0:ℝ)..1, if β ∈ S then
      primeSum X β * primeSum X β * ee (-(k:ℝ)*β) else 0‖^2
  have hp := short_interval_parseval (measurableSet_minorArcs X Q Q) (minorArcs_periodic X Q Q)
    (cont_sharp X) (prime_per X) (cont_sharp X) (prime_per X) X H hH hV hloc
  calc
    energy B X H = ∑ k ∈ (Finset.Ioc X (X+H)).filter (fun k : ℕ => 2 ∣ k), f k := by
      unfold energy
      apply Finset.sum_congr (by ext k; simp only [Finset.mem_filter])
      intro k _
      dsimp only [f,S,Q]
      rw [minor_coeff]
    _ ≤ ∑ k ∈ Finset.Icc X (X+H), f k := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro k hk
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_Ioc.mp (Finset.mem_filter.mp hk).1).1.le,
          (Finset.mem_Ioc.mp (Finset.mem_filter.mp hk).1).2⟩
      · intro k _ _
        exact sq_nonneg _
    _ ≤ _ := hp.trans (mul_le_mul_of_nonneg_left (unit_energy X) (by positivity))
theorem shifted_local_transfer (m m' X r : ℕ) (hm : 0 < m) (hp : m < m')
    (hl : 2^r*m ≤ X) (hu : X < 2^r*m') (a : ℝ) (μ : Measure ℝ)
    (hμ : μ ≤ volume.restrict (Set.Ioc a (a+1))) (V : ℝ) (hV : 0 ≤ V)
    (hS : ∀ b ∈ ({m,m'} : Finset ℕ), ∀ i ∈ Finset.range r,
      (∫ θ, ‖S_tent (2^i*b) θ‖^2 ∂μ) ≤ V) :
    let t : ℝ := 2^r*(m:ℝ)
    let u : ℝ := 2^r*(m':ℝ)
    let d := u-t
    let L := Real.log u
    let K := 1 + (r*u + r*t)/d
    (∫ θ, ‖PerelliPintzDraft.primeSum X θ‖^2 ∂μ) ≤ 2 * (
      ((2*m':ℕ):ℝ)*(L*K)^2 + d*L^2 +
      2*((((r:ℝ)*u)^2+((r:ℝ)*t)^2)*V)/d^2) := by
  intro t u d L K
  have htu : 2^r*m ≤ 2^r*m' := hl.trans hu.le
  have hd : d = (2:ℝ)^r*((m':ℝ)-m) := by dsimp [d,u,t]; ring
  have int0 {F : ℝ → ℂ} (hc : Continuous F) :
      Integrable (fun θ => ‖F θ‖^2) (volume.restrict (Set.Ioc a (a+1))) :=
    (hc.norm.pow 2).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hc : Continuous (sharpModel m m' r) := (cont_hat m' r |>.sub (cont_hat m r)).div_const _
  let S := PerelliPintzDraft.primeSum X
  let M := sharpModel m m' r
  have hRI := int0 ((cont_sharp X).sub hc)
  have hMI := (int0 hc).mono_measure hμ
  have hmodel := model_energy m m' r μ V hV
    (fun b _ i _ => (int0 (continuous_S_tent (2^i*b))).mono_measure hμ) hS
    (fun b _ => (int0 (cont_hat b r)).mono_measure hμ)
  have hres := sharp_model_error m m' X r hm hp hl hu
  have phat (b : ℕ) : Function.Periodic (hatPoly b r) 1 := by
    intro θ
    unfold hatPoly
    exact Finset.sum_congr rfl fun i _ => by rw [periodic_S_tent (2^i*b) θ]
  have pmodel : Function.Periodic M 1 := by
    intro θ
    dsimp [M,sharpModel]
    rw [phat m' θ,phat m θ]
  have pres : Function.Periodic (fun θ => ‖S θ-M θ‖^2) 1 := by
    intro θ
    dsimp only
    rw [pmodel θ, (show Function.Periodic S 1 from prime_per X) θ]
  have eqi := pres.intervalIntegral_add_eq a 0
  rw [zero_add] at eqi
  change (∫ θ in (0:ℝ)..1, ‖S θ-M θ‖^2) ≤ _ at hres
  rw [← eqi,intervalIntegral.integral_of_le (by linarith : a ≤ a+1)] at hres
  have hdiff := integral_mono_measure hμ
    (Filter.Eventually.of_forall fun θ => sq_nonneg ‖S θ-M θ‖) hRI
  have hpw (θ : ℝ) : ‖S θ‖^2 ≤ 2*(‖S θ-M θ‖^2 + ‖M θ‖^2) := by
    have hh : ‖S θ‖ ≤ ‖S θ-M θ‖ + ‖M θ‖ := by simpa using norm_add_le (S θ-M θ) (M θ)
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hh 2, sq_nonneg (‖S θ-M θ‖-‖M θ‖)]
  have htot := integral_mono_of_nonneg (μ := μ) (Filter.Eventually.of_forall fun θ => sq_nonneg ‖S θ‖)
    (((hRI.mono_measure hμ).add hMI).const_mul 2) (Filter.Eventually.of_forall hpw)
  simp only [Pi.add_apply,integral_const_mul,integral_add (hRI.mono_measure hμ) hMI] at htot
  have her : (∫ θ, ‖S θ-M θ‖^2 ∂μ) ≤ ((2*m':ℕ):ℝ)*(L*K)^2 + d*L^2 := by
    apply hdiff.trans
    simpa only [L,K,hd,u,t,Nat.cast_sub htu,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_sub] using hres
  exact htot.trans (mul_le_mul_of_nonneg_left (add_le_add her (by simpa only [hd,u,t] using hmodel)) (by norm_num))

theorem sharp_window_transfer (m m' X r H : ℕ) (hm : 0 < m) (hp : m < m') (hH : 1 ≤ H)
    (hl : 2^r*m ≤ X) (hu : X < 2^r*m') (θ : ℝ) (A : Set ℝ) (hA : MeasurableSet A)
    (V : ℝ) (hV : 0 ≤ V) (hS : ∀ b ∈ ({m,m'} : Finset ℕ), ∀ i ∈ Finset.range r,
      (∫ β in (θ-1/(4*(H:ℝ)))..(θ+1/(4*(H:ℝ))), if β ∈ A then ‖S_tent (2^i*b) β‖^2 else 0) ≤ V) :
    let t : ℝ := 2^r*(m:ℝ)
    let u : ℝ := 2^r*(m':ℝ)
    let d := u-t
    let L := Real.log u
    let K := 1 + (r*u + r*t)/d
    (∫ β in (θ-1/(4*(H:ℝ)))..(θ+1/(4*(H:ℝ))), if β ∈ A then ‖primeSum X β‖^2 else 0) ≤
      2 * (((2*m':ℕ):ℝ)*(L*K)^2 + d*L^2 + 2*((((r:ℝ)*u)^2+((r:ℝ)*t)^2)*V)/d^2) := by
  let a := θ-1/(4*(H:ℝ))
  let z := θ+1/(4*(H:ℝ))
  let μ := volume.restrict (Set.Ioc a z ∩ A)
  have hh : (1:ℝ) ≤ H := by exact_mod_cast hH
  have hw : 0 ≤ 1/(4*(H:ℝ)) := by positivity
  have hw' : 1/(4*(H:ℝ)) ≤ 1/2 := by apply (div_le_iff₀ (by positivity)).mpr; linarith
  have hμ : μ ≤ volume.restrict (Set.Ioc a (a+1)) := by
    apply Measure.restrict_mono_set
    intro x hx
    exact ⟨hx.1.1,hx.1.2.trans (by dsimp [a,z]; linarith)⟩
  have heq (F : ℝ → ℂ) : (∫ β in a..z, if β ∈ A then ‖F β‖^2 else 0) = (∫ β, ‖F β‖^2 ∂μ) := by
    rw [intervalIntegral.integral_of_le (by dsimp [a,z]; linarith : a ≤ z)]
    change (∫ β in Set.Ioc a z, A.indicator (fun y => ‖F y‖^2) β) = _
    exact setIntegral_indicator hA
  intro t u d L K
  change (∫ β in a..z, if β ∈ A then ‖primeSum X β‖^2 else 0) ≤ _
  rw [heq]
  apply shifted_local_transfer m m' X r hm hp hl hu a μ hμ V hV
  intro b hb i hi
  rw [← heq (S_tent (2^i*b))]
  exact hS b hb i hi

theorem frozen_of_window_input
    (localInput : ∀ (D ε : ℝ), 0 < D → 0 < ε →
      ∃ (B c : ℝ) (N : ℕ), 0 < B ∧ 0 < c ∧ ∀ X H : ℕ, N ≤ X → 4 ≤ X →
        (X:ℝ)^(1/3+ε) ≤ H → H ≤ X →
        ∀ θ : ℝ, let Q := Nat.floor (Real.log (X:ℝ)^B);
        (∫ β in (θ-1/(4*(H:ℝ)))..(θ+1/(4*(H:ℝ))), if β ∈ minorArcs X Q Q then ‖primeSum X β‖^2 else 0) ≤ c * X * Real.log (X:ℝ)^(-D)) :
    (letI := Classical.propDecidable;
∀ (A ε : ℝ), 0 < A → 0 < ε →
  ∃ (B C : ℝ), 0 < B ∧ 0 < C ∧
    ∀ (X H : ℕ),
      4 ≤ X → ((X : ℝ) ^ (((1 : ℝ) / 3) + ε)) ≤ (H : ℝ) → H ≤ X →
      let Q : ℕ := Nat.floor ((Real.log (X : ℝ)) ^ B);
      let majorArcs : Set ℝ :=
        {α : ℝ | 0 ≤ α ∧ α ≤ 1 ∧
          ∃ (q a : ℕ), 1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ Nat.Coprime a q ∧
            |α - (a : ℝ) / (q : ℝ)| ≤ (Q : ℝ) / (X : ℝ)};
      let minorArcs : Set ℝ := Set.Icc (0 : ℝ) 1 \ majorArcs;
      let S : ℝ → ℂ := fun α =>
        ∑ n ∈ Finset.Icc 1 X,
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ));
      (∑ k ∈ (Finset.Ioc X (X + H)).filter (fun k : ℕ => 2 ∣ k),
        ‖MeasureTheory.integral (MeasureTheory.Measure.restrict MeasureTheory.volume minorArcs)
          (fun α : ℝ =>
            (S α) ^ 2 * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ)))‖ ^ 2) ≤
        C * (H : ℝ) * ((X : ℝ) ^ 2) * ((Real.log (X : ℝ)) ^ (-A))) := by
  classical
  intro A ε hA hε
  let K := Real.pi^2 / 2
  have hK : (0:ℝ) < K := by dsimp [K]; positivity
  obtain ⟨B, c, N, hB, hc, hloc⟩ := localInput (A+2) ε (by linarith) hε
  obtain ⟨c₀, hc₀⟩ := finite_patch (fun x h => energy B x h / weight A x h) N
  refine ⟨B, max (K*c) c₀, hB, lt_of_lt_of_le (mul_pos hK hc) (le_max_left _ _), ?_⟩
  intro X H hX hlo hhi
  change energy B X H ≤ max (K*c) c₀ * (H:ℝ) * (X:ℝ)^2 * Real.log (X:ℝ)^(-A)
  have hx : (1:ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hx₀ : (0:ℝ) < X := by linarith
  have hL := Real.log_pos hx
  have hh : (0:ℝ) < H := (Real.rpow_pos_of_pos hx₀ _).trans_le hlo
  have hw : 0 < weight A X H := by unfold weight; positivity
  suffices energy B X H ≤ max (K*c) c₀ * weight A X H by
    simpa only [weight, mul_assoc] using this
  by_cases hn : N ≤ X
  · have hcap := hloc X H hn hX hlo hhi
    have he := frozen_energy_from_window B X H (by exact_mod_cast hh) _ (by positivity) hcap
    have hlpow : Real.log (X:ℝ)^2 * Real.log (X:ℝ)^(-(A+2)) = Real.log (X:ℝ)^(-A) := by
      rw [← Real.rpow_natCast (Real.log (X:ℝ)) 2, ← Real.rpow_add hL]
      congr 1
      push_cast
      ring
    calc
      energy B X H ≤ _ := he
      _ = (K*c)*weight A X H := by
        unfold weight K
        rw [← hlpow]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hw.le
  · exact (div_le_iff₀ hw).mp ((hc₀ X H (by omega) (by omega)).trans (le_max_right _ _))


end
end PerelliPintzWindow

namespace PerelliPintzFinal
open Filter Real MeasureTheory
open PerelliPintzDraft PerelliPintzWindow PerelliPintzTransfer PerelliPintzBudget PerelliPintzParameters
open KcOmegaVeryShortAsymptotic.MinorArcs
open scoped Classical

theorem local_input (grh : DirichletLZerosOnLine) (D ε : ℝ) (hD : 0 < D) (he : 0 < ε) :
    ∃ (B c : ℝ) (N : ℕ), 0 < B ∧ 0 < c ∧ ∀ X H : ℕ, N ≤ X → 4 ≤ X →
      (X:ℝ)^(1/3+ε) ≤ H → H ≤ X →
      ∀ θ : ℝ, let Q := Nat.floor (Real.log (X:ℝ)^B);
        (∫ β in (θ-1/(4*(H:ℝ)))..(θ+1/(4*(H:ℝ))), if β ∈ minorArcs X Q Q then ‖primeSum X β‖^2 else 0)
          ≤ c * X * Real.log (X:ℝ)^(-D) := by
  obtain ⟨C,hC,htent⟩ := single_tent grh
  let p := D+2
  let E := p*12
  let B := E+12
  let c := 4400*(1+290*C)
  have hp : 1 ≤ p := by dsimp [p]; linarith
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hall := (tent_budget_eventually E ε hE he.le).and
    (((Real.tendsto_log_atTop.comp hn).eventually_ge_atTop 64).and
      (pp_log_budget (p*240) 1 1 (by norm_num) (by norm_num)))
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 hall
  refine ⟨B,c,N,by dsimp [B]; linarith,by dsimp [c]; positivity,?_⟩
  intro X H hnX hX hlo hhi θ Q
  obtain ⟨hts,hlog,hpow⟩ := hN X hnX
  obtain ⟨hH,hQ,hqX,hW,h4⟩ := hts H hlo hhi
  change 4 ≤ Q at hQ
  change Q ≤ Nat.sqrt X at hqX
  let L := Real.log (X:ℝ)
  let y := ⌊L^p⌋₊
  change 64 ≤ L at hlog
  have hx : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hL : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hLp : L ≤ L^p := by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL1 hp
  have hy : 64 ≤ y := (Nat.le_floor_iff (Real.rpow_nonneg hL.le _)).2 (hlog.trans hLp)
  have hyR : (64:ℝ) ≤ y := by exact_mod_cast hy
  have hypos : (0:ℝ) < y := by linarith
  have hyu : (y:ℝ) ≤ L^p := Nat.floor_le (Real.rpow_nonneg hL.le _)
  have hyl : L^p ≤ 2*(y:ℝ) := by
    have hh : L^p < (y:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  have hpw (k : ℕ) : (L^p)^k = L^(p*(k:ℝ)) := by rw [Real.rpow_mul hL.le,Real.rpow_natCast]
  have hyx : y^240 ≤ X := by
    exact_mod_cast (show (y:ℝ)^240 ≤ X from calc
      _ ≤ (L^p)^240 := pow_le_pow_left₀ (Nat.cast_nonneg _) hyu _
      _ = L^(p*240) := hpw 240
      _ ≤ _ := by simpa [L] using hpow)
  obtain ⟨r,m,b,hm,hmb,ht,hu,hub,hby,hr,hm24,hsm,hlo',hhi'⟩ := select_grid y X hy hyx
  let t : ℝ := 2^r*(m:ℝ)
  let u : ℝ := 2^r*(b:ℝ)
  have htR : t ≤ X := by dsimp [t]; exact_mod_cast ht
  have huR : (X:ℝ) < u := by dsimp [u]; exact_mod_cast hu
  have hubR : u ≤ 2*(X:ℝ) := by dsimp [u]; exact_mod_cast hub
  have htu : 2^r*m ≤ 2^r*b := ht.trans hu.le
  have hcastd : ((2^r*b-2^r*m:ℕ):ℝ) = u-t := by simp [u,t,Nat.cast_sub htu]
  have hdlo : (X:ℝ) ≤ (u-t)*(y:ℝ)^3 := by rw [←hcastd]; exact_mod_cast hlo'
  have hdhi : (u-t)*(y:ℝ)^3 ≤ 4*(X:ℝ) := by rw [←hcastd]; exact_mod_cast hhi'
  have hx2 : (2:ℝ) ≤ X := by exact_mod_cast (show 2 ≤ X by omega)
  have hLu : Real.log u ≤ 4*(y:ℝ) := calc
    _ ≤ Real.log ((X:ℝ)^2) := Real.log_le_log (hx.trans huR)
      (hubR.trans (by nlinarith only [mul_nonneg hx.le (sub_nonneg.mpr hx2)]))
    _ = 2*L := by rw [Real.log_pow]; norm_num [L]
    _ ≤ _ := by linarith
  let V := (290*C)*(X:ℝ)/(y:ℝ)^12
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have harcs := measurableSet_minorArcs X Q Q
  have hw := sharp_window_transfer m b X r H hm hmb (by omega) ht hu θ (minorArcs X Q Q) harcs V hV
  have hbnds : ∀ b' ∈ ({m,b} : Finset ℕ), ∀ i ∈ Finset.range r,
      (∫ β in (θ-1/(4*(H:ℝ)))..(θ+1/(4*(H:ℝ))),
        if β ∈ minorArcs X Q Q then ‖S_tent (2^i*b') β‖^2 else 0) ≤ V := by
    intro b' hb' i hi
    have hbi : b'=m ∨ b'=b := by simpa using hb'
    have hlb : m ≤ b' := by rcases hbi with h|h <;> omega
    have hub' : b' ≤ b := by rcases hbi with h|h <;> omega
    have hM : b' ≤ 2^i*b' := by
      simpa only [one_mul] using Nat.mul_le_mul_right b' (Nat.one_le_pow i 2 (by decide))
    have hscale : 2^i*b' ≤ 2^r*b := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (Finset.mem_range.mp hi).le) hub'
    have h500 : 500 ≤ 2^i*b' := ((by decide : 500 ≤ 64^24).trans (Nat.pow_le_pow_left hy 24)).trans
      (hm24.trans (hlb.trans hM))
    have hq : Q ≤ 2^i*b' := hqX.trans (hsm.trans (hlb.trans hM))
    have hQ1 : (1:ℝ) ≤ Q := by exact_mod_cast (show 1 ≤ Q by omega)
    have hh := htent X (2^i*b') H Q Q Q (by omega) h500 (by omega) hH hQ (by omega) hQ1 hQ1 hW θ
    have hY12 : (y:ℝ)^12 ≤ L^E := (pow_le_pow_left₀ (Nat.cast_nonneg _) hyu 12).trans_eq (hpw 12)
    calc
      _ ≤ _ := hh
      _ ≤ C*(290*(X:ℝ)/L^E) := mul_le_mul_of_nonneg_left h4 hC.le
      _ = (290*C)*(X:ℝ)/L^E := by ring
      _ ≤ V := div_le_div_of_nonneg_left (by positivity) (by positivity) hY12
  have henv := transfer_envelope (y:ℝ) X t u b r (Real.log u) (290*C) V hyR hx (by dsimp [t]; positivity)
    htR huR hubR (by positivity) (by exact_mod_cast hby) (by positivity) (by exact_mod_cast hr)
    hdlo hdhi (Real.log_nonneg (by linarith)) hLu (by positivity) le_rfl
  have hlD : L^D ≤ 2*(y:ℝ) := (Real.rpow_le_rpow_of_exponent_le hL1 (by dsimp [p]; linarith : D ≤ p)).trans hyl
  calc
    _ ≤ _ := hw hbnds
    _ ≤ 2200*(1+290*C)*(X:ℝ)/(y:ℝ) := by simpa [t,u,mul_assoc] using henv
    _ ≤ c*(X:ℝ)*L^(-D) := by
      rw [Real.rpow_neg hL.le, ← div_eq_mul_inv]
      apply (div_le_div_iff₀ hypos (Real.rpow_pos_of_pos hL _)).2
      have hh := mul_le_mul_of_nonneg_left hlD (show 0 ≤ 2200*(1+290*C)*(X:ℝ) by positivity)
      dsimp [c]
      linarith only [hh]

end PerelliPintzFinal

theorem Conjectures.Goldbach.PerelliPintz1993ShortIntervalMinorArcL2 : (letI := Classical.propDecidable;
∀ (A ε : ℝ), 0 < A → 0 < ε →
  ∃ (B C : ℝ), 0 < B ∧ 0 < C ∧
    ∀ (X H : ℕ),
      4 ≤ X → ((X : ℝ) ^ (((1 : ℝ) / 3) + ε)) ≤ (H : ℝ) → H ≤ X →
      let Q : ℕ := Nat.floor ((Real.log (X : ℝ)) ^ B);
      let majorArcs : Set ℝ :=
        {α : ℝ | 0 ≤ α ∧ α ≤ 1 ∧
          ∃ (q a : ℕ), 1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ Nat.Coprime a q ∧
            |α - (a : ℝ) / (q : ℝ)| ≤ (Q : ℝ) / (X : ℝ)};
      let minorArcs : Set ℝ := Set.Icc (0 : ℝ) 1 \ majorArcs;
      let S : ℝ → ℂ := fun α =>
        ∑ n ∈ Finset.Icc 1 X,
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ));
      (∑ k ∈ (Finset.Ioc X (X + H)).filter (fun k : ℕ => 2 ∣ k),
        ‖MeasureTheory.integral (MeasureTheory.Measure.restrict MeasureTheory.volume minorArcs)
          (fun α : ℝ =>
            (S α) ^ 2 * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ)))‖ ^ 2) ≤
        C * (H : ℝ) * ((X : ℝ) ^ 2) * ((Real.log (X : ℝ)) ^ (-A))) :=
  PerelliPintzWindow.frozen_of_window_input (PerelliPintzFinal.local_input LFunction_eq_zero_re)
