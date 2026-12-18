import Mathlib
import Conjectures.Goldbach.Gs08SquareExpansion

open MeasureTheory Set
open scoped Classical
noncomputable section
namespace MissGS
def B (a d x : ℝ) : ℝ := if ∃ z : ℤ, |x-a-z| ≤ d then 1 else 0
abbrev U := Icc (0:ℝ) 1
abbrev M := volume.restrict U

lemma bm (a d : ℝ) : Measurable (B a d) := by
  apply Measurable.ite _ measurable_const measurable_const
  rw [ofPred_exists]
  exact MeasurableSet.iUnion fun z => measurableSet_le (by fun_prop) measurable_const

lemma bn (a d x : ℝ) : ‖B a d x‖ ≤ 1 := by unfold B; split <;> simp

lemma bi {μ : Measure ℝ} [IsFiniteMeasure μ] (a d : ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    Integrable (fun x => B a d (f x)) μ :=
  (integrable_const (1:ℝ)).mono' ((bm a d).comp hf).aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ => bn _ _ _)

lemma bp (a d : ℝ) : Function.Periodic (B a d) 1 := by
  intro x
  unfold B
  have e : (∃ z : ℤ, |x+1-a-z| ≤ d) ↔ ∃ z : ℤ, |x-a-z| ≤ d := by
    constructor
    · rintro ⟨z,h⟩
      refine ⟨z-1, ?_⟩
      push_cast
      rwa [show x-a-((z:ℝ)-1) = x+1-a-z by ring]
    · rintro ⟨z,h⟩
      refine ⟨z+1, ?_⟩
      push_cast
      rwa [show x+1-a-((z:ℝ)+1) = x-a-z by ring]
  simp only [e]

lemma base (a d : ℝ) (hd : 0 < d) (hl : d < 1/2) :
    (∫ x in (0:ℝ)..1, B a d x) = 2*d := by
  have h := (bp a d).intervalIntegral_add_eq 0 (a-1/2)
  rw [zero_add] at h
  rw [h, intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
  let V := Icc (a-d) (a+d)
  have sub : V ⊆ Icc (a-1/2) (a-1/2+1) := by
    rintro x ⟨hx,hy⟩
    constructor <;> linarith
  calc
    _ = ∫ x in Icc (a-1/2) (a-1/2+1), V.indicator (fun _ => (1:ℝ)) x := by
      apply setIntegral_congr_fun measurableSet_Icc
      rintro x ⟨hx,hy⟩
      have e : (∃ z : ℤ, |x-a-z| ≤ d) ↔ x ∈ V := by
        constructor
        · rintro ⟨z,hz⟩
          obtain ⟨h₁,h₂⟩ := abs_le.mp hz
          have z0 : z = 0 := by
            have h₃ : (-1:ℝ) < z := by linarith
            have h₄ : (z:ℝ) < 1 := by linarith
            norm_cast at h₃ h₄
            omega
          subst z
          simp only [Int.cast_zero] at *
          constructor <;> linarith
        · rintro ⟨h₁,h₂⟩
          refine ⟨0, abs_le.mpr ?_⟩
          simp only [Int.cast_zero]
          constructor <;> linarith
      simp only [B, e, indicator]
    _ = _ := by
      rw [setIntegral_indicator (show MeasurableSet V from measurableSet_Icc),
        inter_eq_self_of_subset_right sub, setIntegral_const, Real.volume_real_Icc,
        smul_eq_mul, mul_one, max_eq_left (by linarith)]
      ring

lemma mean (a d : ℝ) (hd : 0 < d) (hl : d < 1/2) (p : ℕ) (hp : 0 < p) :
    (∫ x, B a d (p*x) ∂M) = 2*d := by
  have hi : ∀ s t, IntervalIntegrable (B a d) volume s t := by
    intro s t
    rw [intervalIntegrable_iff]
    apply IntegrableOn.mono_set (s := Ioc (min s t) (max s t)) (t := Icc (min s t) (max s t)) _ Ioc_subset_Icc_self
    exact bi a d measurable_id
  have h := (bp a d).intervalIntegral_add_zsmul_eq p 0 hi
  simp only [zsmul_eq_mul, Int.cast_natCast, mul_one, zero_add, base a d hd hl] at h
  have hn : (p:ℝ) ≠ 0 := by positivity
  unfold M U
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_mul_left _ hn, mul_zero, mul_one, h, smul_eq_mul,
    inv_mul_cancel_left₀ hn]

lemma count (p q : ℕ) (hp : 0 < p) (hc : Nat.Coprime p q) (b d t : ℝ) (hd : 0 < d) :
    ∑ k ∈ Finset.range p, B b d (q*(t+k/(p:ℝ))) ≤ 2*d*p+1 := by
  let P := fun k : ℕ => ∃ z : ℤ, |q*(t+k/(p:ℝ))-b-z| ≤ d
  let T := (Finset.range p).filter P
  have he : (∑ k ∈ Finset.range p, B b d (q*(t+k/(p:ℝ)))) = T.card := by
    simp [T, B, P]
  rw [he]
  let z := fun k => Classical.epsilon (fun n : ℤ => |q*(t+(k:ℕ)/(p:ℝ))-b-n| ≤ d)
  let f := fun k : ℕ => (q:ℤ)*k-p*z k
  let x := (p:ℝ)*(b-q*t)
  have hp' : (0:ℝ) < p := by positivity
  have hcard : T.card ≤ (Finset.Icc ⌈x-d*p⌉ ⌊x+d*p⌋).card := by
    apply Finset.card_le_card_of_injOn f
    · intro k hk
      have hz : |q*(t+k/(p:ℝ))-b-z k| ≤ d :=
        Classical.epsilon_spec (show P k from (Finset.mem_filter.mp hk).2)
      have e : (f k:ℝ)-x = (q*(t+k/(p:ℝ))-b-z k)*p := by
        unfold f x
        push_cast
        field_simp
        ring
      obtain ⟨h₁,h₂⟩ := abs_le.mp hz
      rw [Finset.mem_coe, Finset.mem_Icc, Int.ceil_le, Int.le_floor]
      constructor <;> linarith [mul_le_mul_of_nonneg_right h₁ hp'.le,
        mul_le_mul_of_nonneg_right h₂ hp'.le]
    · intro i hi j hj hij
      apply Nat.ModEq.eq_of_lt_of_lt _ (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
        (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
      apply Nat.ModEq.cancel_left_of_coprime hc
      rw [Nat.modEq_iff_dvd]
      refine ⟨z j - z i, ?_⟩
      unfold f at hij
      push_cast
      linarith
  rw [Int.card_Icc] at hcard
  by_cases hn : 0 ≤ ⌊x+d*p⌋ + 1 - ⌈x-d*p⌉
  · have h : (T.card:ℤ) ≤ ⌊x+d*p⌋ + 1 - ⌈x-d*p⌉ := by omega
    have h' := (Int.cast_le (R := ℝ)).mpr h
    push_cast at h'
    linarith [Int.floor_le (x+d*p), Int.le_ceil (x-d*p)]
  · have : T.card = 0 := by omega
    rw [this, Nat.cast_zero]
    positivity

lemma shift (f : ℝ → ℝ) (hf : Function.Periodic f 1) (c : ℝ) :
    (∫ x, f (x+c) ∂M) = ∫ x, f x ∂M := by
  unfold M U
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_add_right, zero_add, add_comm 1]
  simpa using hf.intervalIntegral_add_eq c 0

lemma pair (a b d r : ℝ) (hd : 0 < d) (hl : d < 1/2) (hr : 0 < r)
    (p q : ℕ) (hp : 0 < p) (hrp : r ≤ p) (hc : Nat.Coprime p q) :
    (∫ x, B a d (p*x)*B b d (q*x) ∂M) ≤ 2*d*(2*d+1/r) := by
  let f := fun x : ℝ => B a d (p*x)*B b d (q*x)
  have hf : Function.Periodic f 1 := by
    intro x
    unfold f
    rw [mul_add, mul_add, (bp a d).nat_mul p, (bp b d).nat_mul q]
  let g := fun (k : ℕ) (x : ℝ) => f (x+k/(p:ℝ))
  have gi : ∀ k, Integrable (g k) M := by
    intro k
    unfold g f
    apply Integrable.mul_bdd (c := 1) (bi a d (by fun_prop))
    · exact (bi b d (by fun_prop)).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun _ => bn _ _ _
  have hp' : (0:ℝ) < p := by positivity
  have h : (p:ℝ)*(∫ x, f x ∂M) ≤ (2*d*p+1)*(2*d) := by
    calc
      _ = ∫ x, ∑ k ∈ Finset.range p, g k x ∂M := by
        rw [integral_finsetSum _ (fun k _ => gi k)]
        simp [g, shift f hf]
      _ ≤ ∫ x, (2*d*p+1)*B a d (p*x) ∂M := by
        apply integral_mono (integrable_finsetSum _ (fun k _ => gi k))
          ((bi a d (by fun_prop)).const_mul _)
        intro t
        have ee (k : ℕ) : B a d (p*(t+k/(p:ℝ))) = B a d (p*t) := by
          rw [show (p:ℝ)*(t+k/(p:ℝ)) = p*t+k*1 by field_simp, (bp a d).nat_mul k]
        simp only [g, f, ee, ← Finset.mul_sum]
        rw [mul_comm (2*d*p+1)]
        exact mul_le_mul_of_nonneg_left (count p q hp hc b d t hd) (by unfold B; split <;> simp)
      _ = _ := by rw [integral_const_mul, mean a d hd hl p hp]
  apply le_of_mul_le_mul_left _ hp'
  refine h.trans ?_
  have e := (one_le_div hr).mpr hrp
  simp only [div_eq_mul_inv] at e ⊢
  linarith only [mul_le_mul_of_nonneg_left e hd.le]

lemma algebra (u r n m v : ℝ) (hu : 0 < u) (hr : 0 < r) (hm : 0 < m)
    (em : m = u*n) (h : v*m^2 ≤ m+n*(n*(u*(u+1/r)))-2*m*m+m^2) :
    v ≤ 1/m+1/(u*r) := by
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hm)).mp
  refine h.trans (le_of_eq ?_)
  field_simp
  rw [em]
  ring

lemma variance (X Y : ℝ → ℝ) (m : ℝ) (hx : Measurable X) (ix : Integrable X M)
    (iy : Integrable Y M) (ex : (∫ t, X t ∂M) = m)
    (e : ∀ t, X t ^ 2 = X t + Y t) :
    (volume {t | t ∈ U ∧ X t = 0}).toReal*m^2 ≤
      m+(∫ t, Y t ∂M)-2*m*m+m^2 := by
  let E := {t | X t = 0}
  have he : MeasurableSet E := measurableSet_eq_fun hx measurable_const
  have ixy : Integrable (fun t => X t + Y t) M := ix.add iy
  have iz : Integrable (fun t => X t + Y t - 2*m*X t) M := ixy.sub (ix.const_mul _)
  have h : (∫ t, E.indicator (fun _ => m^2) t ∂M) ≤
      ∫ t, X t + Y t - 2*m*X t + m^2 ∂M := by
    apply integral_mono ((integrable_const _).indicator he)
      (iz.add (integrable_const _))
    intro t
    simp only [Pi.add_apply]
    by_cases ht : t ∈ E
    · rw [indicator_of_mem ht, ← e]
      change X t = 0 at ht
      simp [ht]
    · rw [indicator_of_notMem ht, ← e]
      nlinarith [sq_nonneg (X t - m)]
  rw [setIntegral_indicator he, setIntegral_const, smul_eq_mul,
    integral_add iz (integrable_const _),
    integral_sub ixy (ix.const_mul (2*m)), integral_add ix iy,
    integral_const_mul, ex, setIntegral_const, Real.volume_real_Icc, smul_eq_mul] at h
  norm_num at h
  exact h

end MissGS
open MissGS
theorem Conjectures.Goldbach.Gs08MissProbability : (by
  classical
  exact
    let H := fun (p : ℕ) (a d t : ℝ) => ∃ z : ℤ, |(p:ℝ)*t-a-z| ≤ d; let I := fun (p : ℕ) (a d t : ℝ) => if H p a d t then (1:ℝ) else 0; ∀ S : Finset ℕ, ∀ a : ℕ → ℝ, ∀ d : ℝ, let X := fun t : ℝ => ∑ p ∈ S, I p (a p) d t; (∀ p ∈ S, 0 < p ∧ a p ∈ Set.Ico (0:ℝ) 1) → 0 < d → d < 1/2 → ∀ r : ℝ, 0 < r → (∀ p ∈ S, r ≤ p) → (∀ p ∈ S, ∀ q ∈ S, p ≠ q → Nat.Coprime p q) → let m := 2*d*S.card; 0 < m → (MeasureTheory.volume {t : ℝ | t ∈ (Set.Icc (0:ℝ) 1) ∧ X t = 0}).toReal ≤ 1/m+1/(2*d*r)) := by

  intro H I S a d X hs hd hl r hr hrp hc m hm
  let F := fun (p : ℕ) (t : ℝ) => B (a p) d (p*t)
  let G := fun (p q : ℕ) (t : ℝ) => F p t * F q t
  let R := fun (p : ℕ) (t : ℝ) => ∑ q ∈ S.erase p, G p q t
  let Y := fun t => ∑ p ∈ S, R p t
  have fm (p : ℕ) : Measurable (F p) := (bm _ _).comp (by fun_prop : Measurable fun t : ℝ => p*t)
  have fi (p : ℕ) : Integrable (F p) M := bi _ _ (by fun_prop)
  have gi (p q : ℕ) : Integrable (G p q) M :=
    (fi p).mul_bdd (c := 1) (fm q).aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ => bn _ _ _)
  have ri (p : ℕ) : Integrable (R p) M := integrable_finsetSum _ fun q _ => gi p q
  have ex : (∫ t, X t ∂M) = m := by
    change (∫ t, ∑ p ∈ S, F p t ∂M) = m
    rw [integral_finsetSum S (fun p _ => fi p)]
    calc
      _ = ∑ _p ∈ S, 2*d := Finset.sum_congr rfl fun p hp => mean _ _ hd hl p (hs p hp).1
      _ = m := by simp [m, mul_comm]
  have e (t : ℝ) : X t ^ 2 = X t + Y t := by
    apply Conjectures.Goldbach.Gs08SquareExpansion S (fun p => F p t)
    intro p _
    unfold F B
    split <;> simp
  have v := variance X Y m (Finset.measurable_fun_sum S fun p _ => fm p)
    (integrable_finsetSum S fun p _ => fi p) (integrable_finsetSum S fun p _ => ri p) ex e
  let C := 2*d*(2*d+1/r)
  have hY : (∫ t, Y t ∂M) ≤ S.card*(S.card*C) := by
    unfold Y
    rw [integral_finsetSum S (fun p _ => ri p)]
    calc
      _ ≤ ∑ _p ∈ S, (S.card:ℝ)*C := by
        apply Finset.sum_le_sum
        intro p hp
        unfold R
        rw [integral_finsetSum _ (fun q _ => gi p q)]
        calc
          _ ≤ ∑ _q ∈ S.erase p, C := by
            apply Finset.sum_le_sum
            intro q hq
            obtain ⟨hne,hq'⟩ := Finset.mem_erase.mp hq
            exact pair _ _ d r hd hl hr p q (hs p hp).1 (hrp p hp) (hc p hp q hq' hne.symm)
          _ ≤ _ := by
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card
              (Finset.erase_subset p S))) (by unfold C; positivity)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  apply algebra (2*d) r S.card m _ (by positivity) hr hm rfl
  refine v.trans ?_
  gcongr
