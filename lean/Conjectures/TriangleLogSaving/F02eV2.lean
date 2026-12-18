import Mathlib
import Conjectures.TriangleLogSaving.F03cV2

/- Keep all reduced fractions with denominator at most Q.
   Orthogonality and a Riemann sum control the total energy of each peak,
   and a circular first-moment bound replaces the weight by its central value.
   Distinct centers have distance at least Q^{-2}, so rapid decay makes
   the off-diagonal terms negligible. For the residual energy, translate
   the F03cV2 dyadic argument to Q, 2Q, 4Q, ... . Finally use a weighted
   comparison of squares with parameter N^{-ε}. -/

section
noncomputable section
namespace FreqBlock
open Finset MeasureTheory

def d (W : ℝ → ℝ) (θ : ℝ) (q : ℕ) :=
  a q ^ 2 * ∑ r ∈ res q, W (((r:ℝ) / q)/θ)

def D (Φ W : ℝ → ℝ) (N : ℕ) (θ : ℝ) :=
  (N:ℝ)*(∫ t : ℝ, Φ t^2)*(∑' q, d W θ q)

def D₀ (Φ W : ℝ → ℝ) (N : ℕ) (θ : ℝ) (Q : ℕ) :=
  ∑ p ∈ index 2 Q, energy W θ (P Φ N p.1 p.2)

def smooth (W : ℝ → ℝ) := ∀ n : ℕ, ContDiff ℝ n W

end FreqBlock
end
end

section
noncomputable section
namespace FreqBlock
open Finset MeasureTheory

def qmass (q : ℕ) : ℝ := (q:ℝ) * (a q)^2

lemma qmass_nn (q : ℕ) : 0 ≤ qmass q := by unfold qmass; positivity

lemma qmass_bound : ∃ C : ℝ, 0 < C ∧ ∀ (R : ℕ) (s : Finset ℕ),
    1 ≤ R → (∀ q ∈ s, R < q) → (∑ q ∈ s, qmass q) ≤ C/(R:ℝ)^2 := by
  obtain ⟨B,hb,h⟩ := mean_a
  have aux (k R : ℕ) (s : Finset ℕ) (hr : 1 ≤ R)
      (hs : ∀ q ∈ s, R < q ∧ q ≤ 2^k*R) :
      (∑ q ∈ s, qmass q) ≤ 4*B/(R:ℝ)^2 := by
    have hr0 : 0 < (R:ℝ) := by exact_mod_cast hr
    induction k generalizing R s with
    | zero =>
      have he : s = ∅ := eq_empty_iff_forall_notMem.mpr fun q hq =>
        (hs q hq).1.not_ge (by simpa using (hs q hq).2)
      rw [he,sum_empty]
      positivity
    | succ k ih =>
      let L := s.filter fun q => q ≤ 2*R
      let U := s.filter fun q => ¬ q ≤ 2*R
      have hL : L ⊆ Icc (R+1) (2*R) := by
        intro q hq
        obtain ⟨ha,hb⟩ := mem_filter.mp hq
        exact mem_Icc.mpr ⟨(hs q ha).1,hb⟩
      have hU (q : ℕ) (hq : q ∈ U) : 2*R < q ∧ q ≤ 2^k*(2*R) := by
        obtain ⟨ha,hb'⟩ := mem_filter.mp hq
        refine ⟨lt_of_not_ge hb',?_⟩
        simpa [pow_succ,mul_assoc] using (hs q ha).2
      have hu := ih (2*R) U (by omega) hU (by positivity)
      push_cast at hu
      have hl : (∑ q ∈ L, qmass q) ≤ 2*(R:ℝ) * (B/(R:ℝ)^3) := by
        refine (sum_le_sum_of_subset_of_nonneg hL (fun q _ _ => qmass_nn q)).trans ?_
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (h R hr)
          (show 0 ≤ 2*(R:ℝ) by positivity))
        rw [mul_sum]
        refine sum_le_sum fun q hq => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        exact_mod_cast (mem_Icc.mp hq).2
      rw [← sum_filter_add_sum_filter_not s (fun q => q ≤ 2*R) qmass]
      refine (add_le_add hl hu).trans ?_
      field_simp
      linarith
  refine ⟨4*B,by positivity,?_⟩
  intro R s hr hs
  obtain ⟨k,hk⟩ := s.exists_nat_subset_range
  refine aux k R s hr fun q hq => ⟨hs q hq,?_⟩
  have hu : q < k := mem_range.mp (hk hq)
  exact (hu.trans (Nat.lt_two_pow_self (n := k))).le.trans (Nat.le_mul_of_pos_right _ hr)

def denCut (θ : ℝ) : ℕ := ⌊1/(4*θ)⌋₊

lemma denCut_bounds {θ : ℝ} (ht : 0 < θ) (hu : θ ≤ 1/8) :
    1 ≤ denCut θ ∧ (denCut θ:ℝ) ≤ 1/(4*θ) ∧ 1 ≤ 8*θ*(denCut θ:ℝ) := by
  have h1 : 1 ≤ 1/(4*θ) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hr : 1 ≤ denCut θ := Nat.floor_pos.mpr h1
  have hr' : 1 ≤ (denCut θ:ℝ) := by exact_mod_cast hr
  have hh : 1/(4*θ) < (denCut θ:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨hr,Nat.floor_le (by positivity),?_⟩
  linarith [(div_lt_iff₀ (by positivity : 0 < 4*θ)).mp hh,
    mul_le_mul_of_nonneg_left hr' ht.le]

lemma d_nn {W : ℝ → ℝ} (hw : weight W) (θ : ℝ) (q : ℕ) : 0 ≤ d W θ q :=
  mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => (hw.2 _).2.1)

lemma d_le {W : ℝ → ℝ} (hw : weight W) {θ : ℝ} (ht : 0 < θ) (q : ℕ) :
    d W θ q ≤ 2*θ*qmass q := by
  let Y := (res q).filter fun r : ℕ => 0 < W (((r:ℝ) / q)/θ)
  have hY : Y ⊆ Icc 1 ⌊2*θ*q⌋₊ := by
    intro r hr
    obtain ⟨hr,hp⟩ := mem_filter.mp hr
    have hi : ((r:ℝ)/q)/θ ∈ Set.Ioo (1:ℝ) 2 :=
      Classical.byContradiction fun h => hp.ne' ((hw.2 _).1 h)
    have hq : 0 < (q:ℝ) := by exact_mod_cast (Nat.zero_le r).trans_lt (mem_range.mp (mem_filter.mp hr).1)
    have hr' : 0 < (r:ℝ) := by
      by_contra! h
      have h0 := div_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg h hq.le) ht.le
      linarith [hi.1]
    exact mem_Icc.mpr ⟨show 0 < r by exact_mod_cast hr',
      Nat.le_floor ((div_lt_iff₀ hq).mp ((div_lt_iff₀ ht).mp hi.2)).le⟩
  have hsum : (∑ r ∈ res q, W (((r:ℝ) / q)/θ)) ≤ 2*θ*q := by
    calc
      _ = ∑ r ∈ Y, W (((r:ℝ)/q)/θ) := by
        symm
        refine sum_subset (filter_subset _ _) fun r hr hr' => ?_
        exact le_antisymm (le_of_not_gt fun hg => hr' (mem_filter.mpr ⟨hr,hg⟩)) (hw.2 _).2.1
      _ ≤ ∑ _r ∈ Y, (1:ℝ) := sum_le_sum fun _ _ => (hw.2 _).2.2
      _ = (Y.card:ℝ) := by simp
      _ ≤ ⌊2*θ*q⌋₊ := by exact_mod_cast (by simpa [Nat.card_Icc] using card_le_card hY :
        Y.card ≤ ⌊2*θ*q⌋₊)
      _ ≤ _ := Nat.floor_le (by positivity)
  exact (mul_le_mul_of_nonneg_left hsum (sq_nonneg (a q))).trans_eq (by unfold qmass; ring)

lemma denCut_far {q r : ℕ} {θ : ℝ} (ht : 0 < θ) (hu : θ ≤ 1/8)
    (hq : q ≤ denCut θ) (hr : 1 ≤ r) : 4*θ ≤ (r:ℝ)/q ∨ q = 0 := by
  by_cases h : q = 0
  · exact Or.inr h
  have hq0 : 0 < (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
  have hle : (q:ℝ) ≤ 1/(4*θ) := (Nat.cast_le.mpr hq).trans (denCut_bounds ht hu).2.1
  have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  exact Or.inl ((le_div_iff₀ hq0).mpr (by linarith [(le_div_iff₀ (by positivity : 0 < 4*θ)).mp hle]))

lemma d_small {W : ℝ → ℝ} (hw : weight W) {θ : ℝ} (ht : 0 < θ) (hu : θ ≤ 1/8)
    {q : ℕ} (hq : q ≤ denCut θ) : d W θ q = 0 := by
  unfold d
  rw [sum_eq_zero, mul_zero]
  intro r hr
  apply (hw.2 _).1
  intro hx
  have hr0 : 1 ≤ r := by
    by_contra! h
    rw [show r=0 by omega] at hx
    norm_num at hx
  rcases denCut_far ht hu hq hr0 with h | h
  · linarith [(div_lt_iff₀ ht).mp hx.2]
  · norm_num [h] at hx

lemma qmass_all {C : ℝ} (_hc : 0 < C)
    (hf : ∀ (R : ℕ) (s : Finset ℕ), 1 ≤ R → (∀ q ∈ s,R<q) → (∑ q ∈ s,qmass q) ≤ C/(R:ℝ)^2)
    (s : Finset ℕ) : (∑ q ∈ s, qmass q) ≤ C := by
  have h := hf 1 (s.filter (fun q => 1<q)) (by decide) (fun q hq => (mem_filter.mp hq).2)
  rw [Nat.cast_one,one_pow,div_one] at h
  refine le_trans (le_of_eq (Eq.symm ?_)) h
  refine sum_subset (filter_subset _ _) fun q hq hq' => ?_
  have hq2 : ¬2 ≤ q := fun hu => hq' (mem_filter.mpr ⟨hq,hu⟩)
  simp [qmass,a,hq2]

lemma denCut_mass {C θ : ℝ} (hc : 0 < C)
    (hf : ∀ (R : ℕ) (s : Finset ℕ), 1 ≤ R → (∀ q ∈ s,R<q) → (∑ q ∈ s,qmass q) ≤ C/(R:ℝ)^2)
    (ht : 0 < θ) (hu : θ ≤ 1/8) (s : Finset ℕ) (hs : ∀ q ∈ s, denCut θ < q) :
    (∑ q ∈ s, qmass q) ≤ 64*C*θ^2 := by
  obtain ⟨hr,_,hh⟩ := denCut_bounds ht hu
  have hr0 : 0 < (denCut θ:ℝ) := by exact_mod_cast hr
  refine (hf _ _ hr hs).trans ((div_le_iff₀ (by positivity)).mpr ?_)
  linarith only [mul_le_mul_of_nonneg_left (one_le_pow₀ hh (n:=2)) hc.le]

theorem d_bounds {W : ℝ → ℝ} (hw : weight W) :
    ∃ C : ℝ, 0 < C ∧ ∀ θ : ℝ, 0 < θ → θ ≤ 1/8 →
      Summable (d W θ) ∧ (∑' q, d W θ q) ≤ C*θ^3 ∧
      ∀ Q : ℕ, 1 ≤ Q → |(∑ q ∈ Icc 2 Q, d W θ q) - (∑' q, d W θ q)| ≤ C*θ/(Q:ℝ)^2 := by
  obtain ⟨B,hb,h⟩ := qmass_bound
  refine ⟨128*B,by positivity,?_⟩
  intro θ ht hu
  have hsum (s : Finset ℕ) : ∑ q ∈ s, d W θ q ≤ 128*B*θ^3 := by
    let T := s.filter fun q => denCut θ < q
    have hm := denCut_mass hb h ht hu T (fun q hq => (mem_filter.mp hq).2)
    calc
      _ = ∑ q ∈ T, d W θ q := by
        symm
        exact sum_subset (filter_subset _ _) fun q hq hn =>
          d_small hw ht hu (le_of_not_gt fun hu' => hn (mem_filter.mpr ⟨hq,hu'⟩))
      _ ≤ ∑ q ∈ T, 2*θ*qmass q := sum_le_sum fun q _ => d_le hw ht q
      _ = 2*θ*∑ q ∈ T, qmass q := (mul_sum _ _ _).symm
      _ ≤ 2*θ*(64*B*θ^2) := mul_le_mul_of_nonneg_left hm (by positivity)
      _ = _ := by ring
  have hs : Summable (d W θ) := summable_of_sum_le (d_nn hw θ) hsum
  refine ⟨hs, hs.tsum_le_of_sum_le hsum, ?_⟩
  intro Q hQ
  have hq : 0 < (Q:ℝ) := by exact_mod_cast hQ
  have h0 := hs.sum_le_tsum (Icc 2 Q) (fun i _ => d_nn hw θ i)
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h0),sub_le_iff_le_add]
  refine hs.tsum_le_of_sum_le fun s => ?_
  rw [← sum_filter_add_sum_filter_not s (fun q => Q<q)]
  refine add_le_add ?_ ?_
  · refine (sum_le_sum fun q _ => d_le hw ht q).trans ?_
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (h _ _ hQ (fun q hx => (mem_filter.mp hx).2))
      (by positivity : 0 ≤ 2*θ)).trans ?_
    field_simp
    linarith
  · let T := s.filter fun q => ¬Q<q
    calc
      _ = ∑ q ∈ T.filter (fun q => 2 ≤ q), d W θ q := by
        symm
        refine sum_subset (filter_subset _ _) fun q hq' hn => ?_
        have h2 : ¬2 ≤ q := fun z => hn (mem_filter.mpr ⟨hq',z⟩)
        simp [d,a,h2]
      _ ≤ ∑ q ∈ Icc 2 Q, d W θ q := by
        apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => d_nn hw θ i)
        intro i hi
        obtain ⟨hi,h2⟩ := mem_filter.mp hi
        exact mem_Icc.mpr ⟨h2,le_of_not_gt (mem_filter.mp hi).2⟩

end FreqBlock
end
end

section
noncomputable section
namespace FreqBlock
open Finset MeasureTheory

/-- A reduced fraction in the positive window, with large prime denominator. -/
private lemma prime_in_window (W : ℝ → ℝ) (hw : weight W) (hnw : ∃ x, 0 < W x)
    (θ : ℝ) (ht : 0 < θ) (hu : θ ≤ 1/8) :
    ∃ q : ℕ, 0 < d W θ q := by
  obtain ⟨w,hw'⟩ := hnw
  have hwmem : w ∈ Set.Ioo (1:ℝ) 2 := by
    by_contra h
    exact hw'.ne' ((hw.2 _).1 h)
  obtain ⟨δ,hδ,hc⟩ := Metric.continuousAt_iff.mp (hw.1.continuousAt (x:=w)) (W w) hw'
  obtain ⟨m,hm⟩ := exists_nat_gt (max (1/θ) (1/(δ*θ)))
  obtain ⟨q,hq,hp⟩ := Nat.exists_infinite_primes m
  have hqp : 0 < (q:ℝ) := by exact_mod_cast hp.pos
  have hq' : max (1/θ) (1/(δ*θ)) < (q:ℝ) := hm.trans_le (by exact_mod_cast hq)
  have hq₁ := (div_lt_iff₀ ht).mp (max_lt_iff.mp hq').1
  have hq₂ := (div_lt_iff₀ (by positivity : 0 < δ*θ)).mp (max_lt_iff.mp hq').2
  have hw₁ := hwmem.1
  have hw₂ := hwmem.2
  have hx : 1 < (q:ℝ)*θ*w := hq₁.trans (lt_mul_of_one_lt_right (by positivity) hw₁)
  let r := ⌊(q:ℝ)*θ*w⌋₊
  have hr₁ : 1 ≤ r := (Nat.one_le_floor_iff _).mpr hx.le
  have hr₂ : (r:ℝ) ≤ (q:ℝ)*θ*w := Nat.floor_le (by linarith)
  have hr₃ : (q:ℝ)*θ*w < (r:ℝ)+1 := Nat.lt_floor_add_one _
  have hr : r < q := by
    have hi := mul_lt_mul_of_pos_left hw₂ (by positivity : 0 < (q:ℝ)*θ)
    have : (r:ℝ) < q := by nlinarith
    exact_mod_cast this
  have hrw : 0 < W ((r:ℝ)/q/θ) := by
    have hd : dist ((r:ℝ)/q/θ) w < δ := by
      rw [Real.dist_eq,div_div]
      rw [abs_lt]
      constructor
      · rw [lt_sub_iff_add_lt,lt_div_iff₀ (by positivity)]
        linarith
      · rw [sub_lt_iff_lt_add,div_lt_iff₀ (by positivity)]
        linarith
    have ha := hc hd
    rw [Real.dist_eq,abs_lt] at ha
    linarith
  have hcop : r.Coprime q := (hp.coprime_iff_not_dvd.mpr (fun hd =>
    hr.not_ge (Nat.le_of_dvd hr₁ hd))).symm
  have hca : 0 < a q := by
    rw [a,ite_eq_left ⟨hp.two_le,hp.prime.squarefree⟩]
    have hφ : 0 < q.totient := Nat.totient_pos.mpr hp.pos
    positivity
  exact ⟨q,mul_pos (pow_pos hca 2) (sum_pos' (fun _ _ => (hw.2 _).2.1)
    ⟨r,mem_filter.mpr ⟨mem_range.mpr hr,hcop⟩,hrw⟩)⟩

theorem d_pos (Φ W : ℝ → ℝ) (hΦ : valid Φ) (hw : weight W) (hnΦ : ∃ x, Φ x ≠ 0)
    (hnw : ∃ x, 0 < W x) (θ : ℝ) (ht : 0 < θ) (hu : θ ≤ 1/8)
    (hs : Summable (d W θ)) : 0 < D Φ W 1 θ := by
  obtain ⟨x,hx⟩ := hnΦ
  have hK : HasCompactSupport (fun x => (Φ x)^2) := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:=(1:ℝ)) (b:=2))
    intro t h
    by_contra h'
    apply h
    simp [hΦ.2 t (fun hm => h' ⟨hm.1.le,hm.2.le⟩)]
  have hi : 0 < ∫ t : ℝ, Φ t^2 :=
    ((hΦ.1 0).continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      hK (fun _ => sq_nonneg _) (pow_ne_zero 2 hx)
  obtain ⟨q,hq⟩ := prime_in_window W hw hnw θ ht hu
  have hnn (q : ℕ) : 0 ≤ d W θ q :=
    mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => (hw.2 _).2.1)
  exact mul_pos (mul_pos (by norm_num : (0:ℝ) < (1:ℕ)) hi) (hs.tsum_pos hnn q hq)

end FreqBlock
end
end

section
noncomputable section
namespace FreqBlock
open Finset MeasureTheory

private lemma d_index (f : ℕ → ℕ → ℝ) (Q : ℕ) :
    (∑ p ∈ index 2 Q, f p.1 p.2) = ∑ q ∈ Icc 2 Q, ∑ r ∈ res q, f q r := by
  unfold index
  rw [sum_filter,sum_product]
  refine sum_congr rfl fun q hq => ?_
  change (∑ r ∈ range Q, if 0 < r ∧ r < q ∧ r.Coprime q then f q r else 0) = _
  rw [← sum_filter]
  congr 1
  obtain ⟨hl,hu⟩ := mem_Icc.mp hq
  ext r
  simp only [res,mem_filter,mem_range]
  refine ⟨fun h => ⟨h.2.2.1,h.2.2.2⟩,fun h => ⟨h.1.trans_le hu,?_,h⟩⟩
  by_contra! h'
  obtain rfl := Nat.eq_zero_of_le_zero h'
  have hc := h.2
  simp at hc
  omega

private lemma d_scaling (Φ W : ℝ → ℝ) (N q r : ℕ) (θ : ℝ) :
    energy W θ (P Φ N q r) =
      a q ^ 2 * energy W θ (fun x => peak Φ N (x-(r:ℝ)/q)) := by
  unfold energy P
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Icc fun x _ => ?_
  rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  ring

private def shiftError (Φ W : ℝ → ℝ) (N : ℕ) (θ y : ℝ) : ℝ :=
  energy W θ (fun x => peak Φ N (x-y)) -
    W (y/θ) * ((N:ℝ)*(∫ t : ℝ, Φ t^2))

private lemma d_diag (Φ W : ℝ → ℝ) (N Q : ℕ) (θ : ℝ) :
    D₀ Φ W N θ Q - N*(∫ t : ℝ, Φ t^2)*(∑ q ∈ Icc 2 Q, d W θ q) =
    ∑ q ∈ Icc 2 Q, a q ^ 2 * ∑ r ∈ res q, shiftError Φ W N θ ((r:ℝ)/q) := by
  unfold D₀
  rw [d_index (fun q r => energy W θ (P Φ N q r)),mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun q _ => ?_
  unfold d
  rw [mul_sum,mul_sum,mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun r _ => ?_
  rw [d_scaling,shiftError]
  ring

private lemma d_far (Φ W : ℝ → ℝ) (hΦ : valid Φ) (hw : weight W) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (θ : ℝ) (q r : ℕ),
      1 ≤ N → 0 < θ → θ ≤ 1/8 → 1 ≤ (N:ℝ)*θ^2 → 2 ≤ q → q ≤ denCut θ → r ∈ res q →
      |shiftError Φ W N θ ((r:ℝ)/q)| ≤ C*θ := by
  obtain ⟨B,hb,h⟩ := peak_bound Φ hΦ
  refine ⟨B^2,by positivity,?_⟩
  intro N θ q r hn ht hu hθ hq hcut hr
  have hn1 : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (N:ℝ) := by linarith
  have hq0 : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  obtain ⟨hrq,hcop⟩ := mem_filter.mp hr
  have hr' := mem_range.mp hrq
  have hr0 : 1 ≤ r := by
    by_contra! hz
    rw [show r=0 by omega] at hcop
    simp at hcop
    omega
  let y := (r:ℝ)/q
  have hy : 4*θ ≤ y := (denCut_far ht hu hcut hr0).resolve_right (by omega)
  have hy' : 4*θ ≤ 1-y := by
    have hu' := (denCut_far ht hu hcut (by omega : 1 ≤ q-r)).resolve_right (by omega)
    rw [Nat.cast_sub hr'.le,sub_div,div_self hq0.ne'] at hu'
    exact hu'
  have hw0 : W (y/θ) = 0 := (hw.2 _).1 fun hi => by linarith [(div_lt_iff₀ ht).mp hi.2]
  let f := fun x => peak Φ N (x-y)
  have he : 0 ≤ energy W θ f := integral_nonneg fun x =>
    mul_nonneg (hw.2 _).2.1 (sq_nonneg _)
  change |energy W θ f - W (y/θ) * _| ≤ _
  rw [hw0,zero_mul,sub_zero,abs_of_nonneg he]
  calc
    _ ≤ ∫ _x in Set.Icc θ (2*θ), B^2 := by
      refine windowed hw ht hu f (fun _ => B^2) continuous_const fun x hx => ?_
      have hyx : θ ≤ gap (x-y) := le_min
        ((show θ ≤ -(x-y) by linarith [hx.2]).trans (neg_le_abs _))
        ((show θ ≤ x-y+1 by linarith [hx.1]).trans (le_abs_self _))
      have heq : (N:ℝ) ≤ (1+N*gap (x-y))^2 := by
        have hl : (N:ℝ)*θ ≤ 1+N*gap (x-y) := by
          linarith [mul_le_mul_of_nonneg_left hyx hn0.le]
        refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hl 2)
        linarith [mul_le_mul_of_nonneg_left hθ hn0.le]
      have hp : profile N (x-y) ≤ 1/(N:ℝ) := one_div_le_one_div_of_le hn0 heq
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      refine (h N hn (x-y) (by linarith [hx.1]) (by linarith [hx.2])).trans ?_
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (profile_nonneg _ _) hp 2)
        (by positivity : 0 ≤ B*N)).trans ?_
      field_simp
      linarith
    _ = _ := by rw [setIntegral_const,Real.volume_real_Icc_of_le (show θ ≤ 2*θ by linarith),
        smul_eq_mul]; ring

theorem d_finite (Φ W : ℝ → ℝ) (hΦ : valid Φ) (hw : weight W)
    (hVar : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (θ y : ℝ), 1 ≤ N → 0 < θ → θ ≤ 1/8 →
      0 ≤ y → y ≤ 1 →
      |energy W θ (fun x => peak Φ N (x-y)) - W (y/θ)*(∫ x in Set.Icc (0:ℝ) 1,
        ‖peak Φ N (x-y)‖^2)| ≤ C/θ)
    (hPar : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (y : ℝ), 1 ≤ N →
      |(∫ x in Set.Icc (0:ℝ) 1, ‖peak Φ N (x-y)‖^2) - (N:ℝ)*(∫ t : ℝ, Φ t^2)| ≤ C) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N Q : ℕ) (θ : ℝ), 1 ≤ N → 0 < θ → θ ≤ 1/8 → 1 ≤ (N:ℝ)*θ^2 →
      |D₀ Φ W N θ Q - N*(∫ t : ℝ, Φ t^2)*(∑ q ∈ Icc 2 Q, d W θ q)| ≤ C*θ := by
  obtain ⟨B,hb,h⟩ := qmass_bound
  obtain ⟨L,hl,hL⟩ := d_far Φ W hΦ hw
  obtain ⟨V,hv,hV⟩ := hVar
  obtain ⟨P',hp,hP⟩ := hPar
  refine ⟨L*B+64*(V+P')*B,by positivity,?_⟩
  intro N Q θ hn ht hu hθ
  have hc (q r : ℕ) (hq : 2 ≤ q) (hr : r ∈ res q) :
      |shiftError Φ W N θ ((r:ℝ)/q)| ≤ L*θ + (if denCut θ < q then (V+P')/θ else 0) := by
    split_ifs with hcut
    · let y := (r:ℝ)/q
      let M := ∫ x in Set.Icc (0:ℝ) 1, ‖peak Φ N (x-y)‖^2
      let T := (N:ℝ)*(∫ t : ℝ, Φ t^2)
      have hy : 0 ≤ y := by unfold y; positivity
      have hy1 : y ≤ 1 := (div_le_one
        (show (0:ℝ)<q by exact_mod_cast (show 0 < q by omega))).mpr
        (by exact_mod_cast (mem_range.mp (mem_filter.mp hr).1).le)
      have h₁ := hV N θ y hn ht hu hy hy1
      have h₂ : |W (y/θ) * (M-T)| ≤ P' := by
        rw [abs_mul,abs_of_nonneg (hw.2 _).2.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hw.2 _).2.2).trans (hP N y hn)
      have h₃ : P' ≤ P'/θ := (le_div_iff₀ ht).mpr (mul_le_of_le_one_right hp.le (by linarith))
      change |energy W θ (fun x => peak Φ N (x-y)) - W (y/θ)*T| ≤ _
      rw [show energy W θ (fun x => peak Φ N (x-y)) - W (y/θ)*T =
        (energy W θ (fun x => peak Φ N (x-y)) - W (y/θ)*M) + W (y/θ)*(M-T) by ring]
      refine (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
      rw [add_div]
      linarith [mul_pos hl ht]
    · rw [add_zero]
      exact hL N θ q r hn ht hu hθ hq (le_of_not_gt hcut) hr
  let J := Icc 2 Q
  have hJ := qmass_all hb h J
  have hK := denCut_mass hb h ht hu (J.filter fun q => denCut θ < q)
    (fun _ hq => (mem_filter.mp hq).2)
  rw [d_diag]
  calc
    _ ≤ ∑ q ∈ J, (L*θ*qmass q + if denCut θ < q then (V+P')/θ*qmass q else 0) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q hq => ?_)
      let M := L*θ + (if denCut θ < q then (V+P')/θ else 0)
      have hm : 0 ≤ M := by unfold M; split <;> positivity
      have hcard : (res q).card ≤ q := (card_le_card (filter_subset _ (range q))).trans_eq (card_range q)
      rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
      calc
        _ ≤ (a q)^2 * ∑ _r ∈ res q, M :=
          mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
            (sum_le_sum fun r hr => hc q r (mem_Icc.mp hq).1 hr)) (sq_nonneg _)
        _ ≤ (a q)^2 * ((q:ℝ) * M) := by
          rw [sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hm) (sq_nonneg _)
        _ = _ := by unfold qmass M; split_ifs <;> ring
    _ = L*θ*(∑ q ∈ J,qmass q)+(V+P')/θ*(∑ q ∈ J.filter (fun q => denCut θ < q), qmass q) := by
      rw [sum_add_distrib,mul_sum,mul_sum, sum_filter]
    _ ≤ L*θ*B+(V+P')/θ*(64*B*θ^2) := add_le_add
      (mul_le_mul_of_nonneg_left hJ (by positivity)) (mul_le_mul_of_nonneg_left hK (by positivity))
    _ = _ := by field_simp

end FreqBlock
end
end

section
noncomputable section
namespace FreqBlock
open Finset MeasureTheory
open scoped ComplexConjugate

private def wave (n : ℕ) (y x : ℝ) := e (2*Real.pi*n*(x-y))

private lemma wave_orth (n m : ℕ) (y : ℝ) :
    (∫ x in Set.Icc (0:ℝ) 1, wave n y x * conj (wave m y x)) =
      if n=m then (1:ℂ) else 0 := by
  let c := ((n:ℂ)-m)*(2*Real.pi*Complex.I)
  have he (x : ℝ) : wave n y x * conj (wave m y x) = Complex.exp (c*((x-y:ℝ):ℂ)) := by
    unfold wave e c
    rw [← Complex.exp_conj,map_mul,Complex.conj_I,Complex.conj_ofReal,← Complex.exp_add]
    push_cast
    congr 1
    ring
  simp_rw [he]
  split
  · next h =>
    subst m
    simp [c,Real.volume_real_Icc]
  · next h =>
    have hn : (n:ℂ) ≠ m := by exact_mod_cast h
    have hc : c ≠ 0 :=
      mul_ne_zero (sub_ne_zero.mpr hn) (mul_ne_zero (mul_ne_zero (by norm_num)
        (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero)
    have hp : Complex.exp c = 1 := by
      simpa only [c,Int.cast_sub,Int.cast_natCast] using
        Complex.exp_int_mul_two_pi_mul_I ((n:ℤ)-m)
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_comp_sub_right (fun x : ℝ => Complex.exp (c*(x:ℂ))) y,
      integral_exp_mul_complex hc]
    push_cast
    rw [mul_sub,mul_one,Complex.exp_sub,hp,mul_sub,mul_zero,Complex.exp_sub,
      Complex.exp_zero,sub_self,zero_div]

theorem orth (Φ : ℝ → ℝ) (N : ℕ) (y : ℝ) :
    (∫ x in Set.Icc (0:ℝ) 1, ‖peak Φ N (x-y)‖^2) =
      ∑ n ∈ Finset.Icc 1 (2*N), Φ ((n:ℝ)/N)^2 := by
  let s := Icc 1 (2*N)
  let u := fun n : ℕ => Φ ((n:ℝ)/N)
  let t := fun (n m : ℕ) (x : ℝ) =>
    ((u n:ℂ) * (u m:ℂ)) * (wave n y x * conj (wave m y x))
  have htexp (x : ℝ) : (↑(‖peak Φ N (x-y)‖^2):ℂ) = ∑ n ∈ s, ∑ m ∈ s, t n m x := by
    rw [Complex.sq_norm,← Complex.mul_conj,peak,map_sum,sum_mul]
    refine sum_congr rfl fun n _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun m _ => ?_
    rw [map_mul,Complex.conj_ofReal]
    unfold t u wave
    ring
  have ht (n m : ℕ) : Continuous (t n m) := by unfold t wave e;fun_prop
  have ht' (n : ℕ) : Continuous (fun x => ∑ m ∈ s, t n m x) :=
    continuous_finsetSum _ fun m _ => ht n m
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,Complex.ofReal_sum]
  simp_rw [htexp]
  rw [integral_finsetSum _ (fun n _ => (ht' n).integrableOn_Icc)]
  refine sum_congr rfl fun n hn => ?_
  rw [integral_finsetSum _ (fun m _ => (ht n m).integrableOn_Icc)]
  simp only [t,integral_const_mul,wave_orth,mul_ite,mul_one,mul_zero,sum_ite_eq]
  simp [u,pow_two,s,hn]

end FreqBlock
end
end

section
noncomputable section
namespace FreqBlock
open Finset MeasureTheory

theorem riemann_peak (Φ : ℝ → ℝ) (hΦ : valid Φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      |(∑ n ∈ Finset.Icc 1 (2*N), Φ ((n:ℝ)/N)^2) -
       (N:ℝ)*(∫ t : ℝ, Φ t^2)| ≤ C := by
  let f := fun x => (Φ x)^2
  have hf : ContDiff ℝ 1 f := by simpa using ((hΦ.1 1).pow 2)
  obtain ⟨K,hK⟩ := hf.contDiffOn.exists_lipschitzOnWith (by norm_num)
    (convex_Icc (0:ℝ) 2) isCompact_Icc
  refine ⟨2*K+1,by positivity,?_⟩
  intro N hN
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  let g := fun x : ℝ => f (x/N)
  have hg : Continuous g := hf.continuous.comp (continuous_id.div_const _)
  have hent : (∑ n ∈ Icc 1 (2*N), g n) =
      ∑ n ∈ range (2*N), g (n+1:ℕ) := by
    change (∑ n ∈ Ico 1 (2*N+1), g n) = _
    simpa using (sum_Ico_add' (fun n : ℕ => g n) 0 (2*N) 1).symm
  have hi : (∑ k ∈ range (2*N), ∫ x in (k:ℝ)..↑(k+1:ℕ), g x) = (N:ℝ)*(∫ t : ℝ, f t) := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (a:=fun k : ℕ => (k:ℝ))
      (fun k _ => hg.intervalIntegrable _ _)]
    unfold g
    rw [intervalIntegral.integral_comp_div f hn.ne']
    push_cast
    rw [zero_div,mul_div_cancel_right₀ _ hn.ne',smul_eq_mul,
      intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 2),
      setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro x hx
    simp [f,hΦ.2 _ (fun h => hx ⟨h.1.trans' (by norm_num), h.2.le⟩)]
  have hb (k : ℕ) (hk : k ∈ range (2*N)) :
      ‖g (k+1:ℕ) - (∫ x in (k:ℝ)..↑(k+1:ℕ), g x)‖ ≤ (K:ℝ)/N := by
    have hkp : ((k+1:ℕ):ℝ) ≤ 2*N := by exact_mod_cast (mem_range.mp hk)
    have hk' : (k:ℝ) ≤ ↑(k+1:ℕ) := by push_cast;linarith
    have hdiff : ((k+1:ℕ):ℝ) - k = 1 := by push_cast;ring
    have hs (x : ℝ) (hx : x ∈ Set.uIoc (k:ℝ) ↑(k+1:ℕ)) :
        ‖g (k+1:ℕ) - g x‖ ≤ (K:ℝ)/N := by
      rw [Set.uIoc_of_le hk'] at hx
      have hx0 := (Nat.cast_nonneg (α:=ℝ) k).trans hx.1.le
      have hj : ((k+1:ℕ):ℝ) / N ∈ Set.Icc (0:ℝ) 2 :=
        ⟨by positivity,(div_le_iff₀ hn).mpr hkp⟩
      have hi' : x/N ∈ Set.Icc (0:ℝ) 2 :=
        ⟨by positivity,(div_le_iff₀ hn).mpr (hx.2.trans hkp)⟩
      apply (hK.norm_sub_le hj hi').trans
      rw [Real.norm_eq_abs,← sub_div,abs_of_nonneg
        (div_nonneg (sub_nonneg.mpr hx.2) hn.le),← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ hn.le
      exact mul_le_of_le_one_right (by positivity) (by linarith [hx.1])
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const hs
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hg.intervalIntegrable _ _),
      intervalIntegral.integral_const,hdiff,one_smul,abs_one,mul_one] at hh
    exact hh
  change |(∑ n ∈ Icc 1 (2*N), g n) - (N:ℝ)*(∫ t : ℝ, f t)| ≤ _
  rw [hent,← hi,← sum_sub_distrib,← Real.norm_eq_abs]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum hb).trans
  rw [sum_const,card_range,nsmul_eq_mul]
  push_cast
  rw [mul_assoc,mul_div_cancel₀ _ hn.ne']
  linarith
end FreqBlock
end
end

section
namespace FreqBlock
open MeasureTheory

theorem parseval_peak (Φ : ℝ → ℝ) (hΦ : valid Φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (y : ℝ), 1 ≤ N →
      |(∫ x in Set.Icc (0:ℝ) 1, ‖peak Φ N (x-y)‖^2) - (N:ℝ)*(∫ t : ℝ, Φ t^2)| ≤ C := by
  obtain ⟨C,hC,hc⟩ := riemann_peak Φ hΦ
  refine ⟨C,hC,?_⟩
  intro N y hn
  rw [orth]
  exact hc N hn

end FreqBlock
end

section
noncomputable section
namespace FreqBlock
open Finset MeasureTheory

theorem D_base (Φ W : ℝ → ℝ) (hΦ : valid Φ) (hw : weight W)
    (hnΦ : ∃ x, Φ x ≠ 0) (hnw : ∃ x, 0 < W x)
    (hVar : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (θ y : ℝ), 1 ≤ N → 0 < θ → θ ≤ 1/8 →
      0 ≤ y → y ≤ 1 →
      |energy W θ (fun x => peak Φ N (x-y)) - W (y/θ)*(∫ x in Set.Icc (0:ℝ) 1,
        ‖peak Φ N (x-y)‖^2)| ≤ C/θ) :
    (∀ θ : ℝ, 0 < θ → θ ≤ 1/8 → Summable (d W θ) ∧ 0 < D Φ W 1 θ) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ (N Q : ℕ) (θ : ℝ), 1 ≤ N → 1 ≤ Q → 0 < θ → θ ≤ 1/8 →
    1 ≤ (N:ℝ)*θ^2 → 0 ≤ D Φ W N θ ∧ D Φ W N θ ≤ C*N*θ^3 ∧
    |D₀ Φ W N θ Q-D Φ W N θ| ≤ C*(θ+N*θ/(Q:ℝ)^2) := by
  obtain ⟨A,ha,hA⟩ := d_bounds hw
  constructor
  · intro θ ht hu
    have hsum := (hA θ ht hu).1
    exact ⟨hsum,d_pos Φ W hΦ hw hnΦ hnw θ ht hu hsum⟩
  obtain ⟨B,hb,hB⟩ := d_finite Φ W hΦ hw hVar (parseval_peak Φ hΦ)
  let M := ∫ t : ℝ, Φ t^2
  have hm : 0 ≤ M := integral_nonneg fun t => sq_nonneg _
  let C := A*M+B
  have hc : 0 < C := by unfold C; positivity
  refine ⟨C,hc,?_⟩
  intro N Q θ hn hq ht hu hθ
  obtain ⟨_,hts,htl⟩ := hA θ ht hu
  have hcm : M*A ≤ C := by unfold C; linarith
  have hcb : B ≤ C := le_add_of_nonneg_left (mul_nonneg ha.le hm)
  have hs0 : 0 ≤ ∑' q, d W θ q := tsum_nonneg (d_nn hw θ)
  have hmq : 0 ≤ (N:ℝ)*M := by positivity
  refine ⟨mul_nonneg hmq hs0,?_,?_⟩
  · calc
      _ ≤ (N:ℝ)*M*(A*θ^3) := mul_le_mul_of_nonneg_left hts hmq
      _ = (M*A)*N*θ^3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcm (Nat.cast_nonneg _)) (by positivity)
  · let S₀ := ∑ q ∈ Icc 2 Q, d W θ q
    let S₁ := ∑' q, d W θ q
    calc
      _ ≤ |D₀ Φ W N θ Q - N*M*S₀| + |N*M*S₀ - N*M*S₁| := abs_sub_le _ _ _
      _ ≤ B*θ + N*M*(A*θ/(Q:ℝ)^2) := by
        refine add_le_add (hB N Q θ hn ht hu hθ) ?_
        rw [← mul_sub,abs_mul,abs_of_nonneg hmq]
        exact mul_le_mul_of_nonneg_left (htl Q hq) hmq
      _ = B*θ + M*A*(N*θ/(Q:ℝ)^2) := by ring
      _ ≤ C*θ + C*(N*θ/(Q:ℝ)^2) := add_le_add
        (mul_le_mul_of_nonneg_right hcb ht.le) (mul_le_mul_of_nonneg_right hcm (by positivity))
      _ = _ := by ring

end FreqBlock
end
end

section
open private FreqBlock.win_mass from Conjectures.TriangleLogSaving.F03cV2
namespace FreqBlock
noncomputable section
open MeasureTheory
namespace VarEst

lemma lip (W : ℝ → ℝ) (hw : weight W) (hs : smooth W) :
    ∃ L : ℝ, 0 < L ∧ ∀ x y : ℝ, |W x-W y| ≤ L * |x-y| := by
  have hc : HasCompactSupport W := by
    apply HasCompactSupport.of_support_subset_isCompact (K:=Set.Icc (1:ℝ) 2) isCompact_Icc
    intro t ht
    exact Set.Ioo_subset_Icc_self (by_contra fun h => ht ((hw.2 t).1 h))
  have hd : ContDiff ℝ 1 W := hs 1
  obtain ⟨L,hL⟩ := hc.deriv.exists_bound_of_continuous (hd.continuous_deriv le_rfl)
  refine ⟨1+|L|,by positivity,?_⟩
  intro x y
  rw [←Real.norm_eq_abs,←Real.norm_eq_abs]
  exact (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun z _ => hd.differentiable one_ne_zero z)
    (fun z _ => (hL z).trans ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)))
    (Set.mem_univ y) (Set.mem_univ x)

lemma circular {W : ℝ → ℝ} (hw : weight W) {L θ x y : ℝ} (_hl : 0 < L)
    (hp : ∀ x y : ℝ, |W x-W y| ≤ L * |x-y|)
    (ht : 0 < θ) (hu : θ ≤ 1/8) (hx : 0 ≤ x) (hy : y ≤ 1) :
    |W (x/θ)-W (y/θ)| ≤ (L/θ)*gap (x-y) := by
  have h (u v : ℝ) : |W (u/θ) - W (v/θ)| ≤ (L/θ)*|u-v| := by
    apply (hp _ _).trans
    rw [← sub_div,abs_div,abs_of_pos ht]
    exact le_of_eq (by ring)
  unfold gap
  rcases min_choice |x-y| |x-y+1| with he|he <;> rw [he]
  · exact h x y
  have ha := h x 0
  have hb := h 1 y
  have hz : W 0 = 0 := (hw.2 _).1 (by norm_num [Set.mem_Ioo])
  have h1 : W (1/θ) = 0 := (hw.2 _).1 (by
    intro h
    have := (div_lt_iff₀ ht).mp h.2
    linarith)
  rw [zero_div,hz,sub_zero,sub_zero,abs_of_nonneg hx] at ha
  rw [h1,zero_sub,abs_neg,abs_of_nonneg (sub_nonneg.mpr hy)] at hb
  rw [abs_of_nonneg (by linarith : 0 ≤ x-y+1)]
  exact (abs_sub _ _).trans (by linarith only [ha,hb])

lemma reflect (Φ : ℝ → ℝ) (N : ℕ) (x y : ℝ) :
    ‖peak Φ N (x-y)‖ = ‖peak Φ N (y-x)‖ := by
  rw [← Complex.norm_conj]
  apply congrArg (fun z : ℂ => ‖z‖)
  unfold peak
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro n _
  unfold e
  rw [map_mul,Complex.conj_ofReal,←Complex.exp_conj,map_mul,Complex.conj_I,Complex.conj_ofReal]
  apply congrArg (fun z : ℂ => (Φ ((n:ℝ)/N):ℂ)*Complex.exp z)
  push_cast
  ring


lemma num {N L f g u : ℝ} (hN : 0 < N) (_hL : 0 ≤ L) (hf : 0 ≤ f)
    (h : f ≤ L*N*(profile N u)^2) (h0 : 0 ≤ g) :
    g*gap u*f^2 ≤ g*L^2*N * profile N u := by
  have hgap := gap_nonneg u
  have h1 : 1 ≤ 1+N*gap u := le_add_of_nonneg_right (by positivity)
  have ht : N*gap u ≤ (1+N*gap u)^6 :=
    (le_add_of_nonneg_left one_pos.le).trans (le_self_pow₀ h1 (by decide))
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hf h 2) (by positivity : 0 ≤ g*gap u)).trans
  have hu : N*gap u*profile N u^3 ≤ 1 := by
    unfold profile
    rw [div_pow,one_pow,←pow_mul,←mul_div_assoc,mul_one,div_le_one (by positivity)]
    exact ht
  convert mul_le_of_le_one_right (show 0 ≤ g * L^2 * N * profile N u from mul_nonneg (by positivity) (profile_nonneg _ _)) hu using 1
  ring

lemma pair {Φ W : ℝ → ℝ} {L C θ : ℝ} {N : ℕ} (hC : 0 < C) (hN : 1 ≤ N)
    (hw : weight W) (hl : 0 < L) (hp : ∀ x y : ℝ, |W x-W y| ≤ L * |x-y|)
    (ht : 0 < θ) (hu : θ ≤ 1/8)
    (h : ∀ t : ℝ, -1 ≤ t → t ≤ 1/4 → ‖peak Φ N t‖ ≤ C*N*(profile N t)^2)
    (x y : ℝ) (hx : 0 ≤ x) (hy : y ≤ 1) (hxy : x ≤ y) :
    |W (x/θ) - W (y/θ)| * ‖peak Φ N (x-y)‖^2 ≤ (L/θ)*C^2*N * profile N (x-y) := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  exact (mul_le_mul_of_nonneg_right (circular hw hl hp ht hu hx hy) (sq_nonneg _)).trans
    (num hn hC.le (norm_nonneg _) (h _ (by linarith) (by linarith)) (by positivity))

lemma mass {y N : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1) (hn : 0 < N) :
    (∫ x in Set.Icc (0:ℝ) 1, profile N (x-y) + profile N (y-x)) ≤ 16/N := by
  have hm (a b : ℝ) (ha : -1 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
      (∫ x in a..b, profile N x) ≤ 8/N := by
    rw [intervalIntegral.integral_of_le hab,←integral_Icc_eq_integral_Ioc]
    apply le_trans _ (FreqBlock.win_mass N hn)
    exact setIntegral_mono_set (profile_cont hn.le).integrableOn_Icc
      (Filter.Eventually.of_forall fun x => profile_nonneg _ _)
      (Filter.Eventually.of_forall fun _ hx => Set.Icc_subset_Icc ha hb hx)
  have h1 : Continuous (fun x => profile N (x-y)) := (profile_cont hn.le).comp (continuous_id'.sub continuous_const)
  have h2 : Continuous (fun x => profile N (y-x)) := (profile_cont hn.le).comp (continuous_const.sub continuous_id')
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),
    intervalIntegral.integral_add (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _),
    intervalIntegral.integral_comp_sub_right (profile N),intervalIntegral.integral_comp_sub_left (profile N)]
  apply (add_le_add (hm (0-y) (1-y) (by linarith) (by linarith) (by linarith))
    (hm (y-1) (y-0) (by linarith) (by linarith) (by linarith))).trans_eq
  ring

end VarEst

theorem peak_variation (Φ W : ℝ → ℝ) (hΦ : valid Φ) (hw : weight W) (hs : smooth W) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (θ y : ℝ), 1 ≤ N → 0 < θ → θ ≤ 1/8 → 0 ≤ y → y ≤ 1 →
    |energy W θ (fun x => peak Φ N (x-y)) - W (y/θ)*(∫ x in Set.Icc (0:ℝ) 1, ‖peak Φ N (x-y)‖^2)| ≤ C/θ := by
  obtain ⟨L,hl,hp⟩ := VarEst.lip W hw hs
  obtain ⟨C,hc,hb⟩ := peak_bound Φ hΦ
  refine ⟨L*C^2*16,by positivity,?_⟩
  intro N θ y hn ht hu hy hy'
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  let A := (L/θ)*C^2*N
  let I := Set.Icc (0:ℝ) 1
  have ha : 0 ≤ A := by unfold A; positivity
  have hf : Continuous (fun x => ‖peak Φ N (x-y)‖^2) := by unfold peak e; fun_prop
  have hwc : Continuous (fun x => W (x/θ)) := hw.1.comp (continuous_id'.div_const _)
  have hi : IntegrableOn (fun x => W (x/θ)*‖peak Φ N (x-y)‖^2) I := (hwc.mul hf).integrableOn_Icc
  have hj : IntegrableOn (fun x => W (y/θ)*‖peak Φ N (x-y)‖^2) I := (continuous_const.mul hf).integrableOn_Icc
  have h1 : Continuous (fun x => profile N (x-y)) := (profile_cont hn'.le).comp (continuous_id'.sub continuous_const)
  have h2 : Continuous (fun x => profile N (y-x)) := (profile_cont hn'.le).comp (continuous_const.sub continuous_id')
  have hk : IntegrableOn (fun x => A * (profile N (x-y) + profile N (y-x))) I :=
    (continuous_const.mul (h1.add h2)).integrableOn_Icc
  unfold energy
  rw [←integral_const_mul,← integral_sub hi hj, ←Real.norm_eq_abs]
  apply le_trans (norm_integral_le_integral_norm _)
  refine le_trans (setIntegral_mono_on ((hi.sub hj).norm) hk measurableSet_Icc ?_) ?_
  · intro x hx
    change ‖W (x/θ)*‖peak Φ N (x-y)‖^2 - W (y/θ)*‖peak Φ N (x-y)‖^2‖ ≤ A * (profile N (x-y)+profile N (y-x))
    rw [←sub_mul,Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg ‖peak Φ N (x-y)‖)]
    rcases le_total x y with he|he
    · exact (VarEst.pair hc hn hw hl hp ht hu (hb N hn) x y hx.1 hy' he).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (profile_nonneg _ _)) ha)
    rw [abs_sub_comm,VarEst.reflect Φ N x y]
    exact (VarEst.pair hc hn hw hl hp ht hu (hb N hn) y x hy hx.2 he).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (profile_nonneg _ _)) ha)
  · rw [integral_const_mul]
    apply (mul_le_mul_of_nonneg_left (VarEst.mass hy hy' hn') ha).trans_eq
    unfold A
    field_simp

end
end FreqBlock
end

section
noncomputable section
namespace FreqBlock
open Finset MeasureTheory

theorem D_estimate (Φ W : ℝ → ℝ) (hΦ : valid Φ) (hw : weight W) (hs : smooth W)
    (hnΦ : ∃ x, Φ x ≠ 0) (hnw : ∃ x, 0 < W x) :
    (∀ θ : ℝ, 0 < θ → θ ≤ 1/8 → Summable (d W θ) ∧ 0 < D Φ W 1 θ) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ (N Q : ℕ) (θ : ℝ), 1 ≤ N → 1 ≤ Q → 0 < θ → θ ≤ 1/8 →
    1 ≤ (N:ℝ)*θ^2 → 0 ≤ D Φ W N θ ∧ D Φ W N θ ≤ C*N*θ^3 ∧
    |D₀ Φ W N θ Q-D Φ W N θ| ≤ C*(θ+N*θ/(Q:ℝ)^2) :=
  D_base Φ W hΦ hw hnΦ hnw (peak_variation Φ W hΦ hw hs)

end FreqBlock
end
end

section
noncomputable section
namespace FreqBlock
open Finset

lemma cut_scale {M θ ε : ℝ} (hM : 1 ≤ M) (he : 0 < ε) (he' : ε < 1/10)
    (ht : M^(-1/2+3*ε) ≤ θ) :
    let Q := ⌊M^(1/2-ε)⌋₊
    1/M ≤ θ ∧ 1 ≤ Q ∧ M^(6*ε) ≤ M*θ^2 ∧
      1/(Q:ℝ) ≤ 2*θ ∧ M/(Q:ℝ)^2 ≤ 4*M^(2*ε) := by
  let Q := ⌊M^(1/2-ε)⌋₊
  have hM' : 0 < M := by linarith
  have hQ : 1 ≤ Q := (Nat.one_le_floor_iff _).mpr
    (Real.one_le_rpow hM (by linarith))
  have hq : (1:ℝ) ≤ Q := by exact_mod_cast hQ
  have hq' : 0 < (Q:ℝ) := by linarith
  have ha : M^(1/2-ε) ≤ 2*(Q:ℝ) := by
    have h : M^(1/2-ε) < (Q:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  have ht' : 1/M ≤ θ := by
    rw [one_div,← Real.rpow_neg_one]
    exact (Real.rpow_le_rpow_of_exponent_le hM (by linarith)).trans ht
  refine ⟨ht',hQ,?_,?_,?_⟩
  · calc
     M^(6*ε) = M*(M^(-1/2+3*ε))^2 := by
       rw [← Real.rpow_mul_natCast hM'.le,show 6*ε = 1+(-1/2+3*ε)*(2:ℕ) by push_cast;ring,
         Real.rpow_add hM',Real.rpow_one]
     _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ht 2) hM'.le
  · calc
      1/(Q:ℝ) = 2*(1/(2*(Q:ℝ))) := by field_simp
      _ ≤ 2*(1/M^(1/2-ε)) := mul_le_mul_of_nonneg_left
        (one_div_le_one_div_of_le (by positivity) ha) (by norm_num)
      _ ≤ _ := by
        rw [one_div,← Real.rpow_neg hM'.le]
        exact mul_le_mul_of_nonneg_left
          ((Real.rpow_le_rpow_of_exponent_le hM (by linarith)).trans ht) (by norm_num)
  · rw [div_le_iff₀ (by positivity)]
    calc
      M = M^(2*ε)*(M^(1/2-ε))^2 := by
        rw [← Real.rpow_mul_natCast hM'.le, ← Real.rpow_add hM',
          show 2*ε+(1/2-ε)*(2:ℕ) = 1 by push_cast;ring,Real.rpow_one]
      _ ≤ M^(2*ε)*(2*(Q:ℝ))^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ha 2) (by positivity)
      _ = _ := by ring

lemma cost_shape {M R θ ε : ℝ} {Q : ℕ} (hM : 1 ≤ M) (hQ : 1 ≤ Q) (hR : (Q:ℝ) ≤ R)
    (he : 0 < ε) (ht : 1/M ≤ θ) (hq : 1/(Q:ℝ) ≤ 2*θ) (hb : M/(Q:ℝ)^2 ≤ 4*M^(2*ε)) :
    shape R M θ ≤ 20 * M^(2*ε) * θ := by
  have hM' : 0 < M := by linarith
  have hQ' : 0 < (Q:ℝ) := by exact_mod_cast hQ
  have hR' : 0 < R := hQ'.trans_le hR
  have ht' : 0 < θ := lt_of_lt_of_le (by positivity) ht
  have hp : 1 ≤ M^(2*ε) := Real.one_le_rpow hM (by positivity)
  have h₁ : M/R^2+1 ≤ 5*M^(2*ε) := by
    have hi := div_le_div_of_nonneg_left hM'.le (by positivity : 0 < (Q:ℝ)^2)
      (pow_le_pow_left₀ hQ'.le hR 2)
    linarith
  have h₂ : θ+1/M+1/R ≤ 4*θ := by linarith [one_div_le_one_div_of_le hQ' hR]
  exact (mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans_eq (by ring)

lemma absorb_unit {M θ ε : ℝ} (hM : 1 ≤ M) (ht : 0 < θ)
    (hθ : M^(6*ε) ≤ M*θ^2) :
    M^(3*ε)*θ ≤ (M*θ^3)*M^(-3*ε) := by
  have hM' : 0 < M := by linarith
  have ht' : 0 < M^(-3*ε) := by positivity
  calc
    M^(3*ε)*θ = M^(6*ε)*θ*M^(-3*ε) := by
      rw [mul_right_comm (M^(6*ε)),← Real.rpow_add hM',show 6*ε+-3*ε = 3*ε by ring]
    _ ≤ M*θ^2*θ*M^(-3*ε) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hθ ht.le) ht'.le
    _ = _ := by ring

lemma tiny_log_sq {M ε : ℝ} (hM : 3 ≤ M) (he : 0 < ε) :
    let K := ⌊3*Real.logb 2 M⌋₊+1
    (K:ℝ)^2 ≤ (12/ε)^2 * M^ε := by
  have hm : 0 < M := by linarith
  have hl : 1 ≤ Real.log M := (Real.le_log_iff_exp_le hm).mpr (Real.exp_one_lt_three.le.trans hM)
  have hl0 : 0 < Real.log M := by linarith
  have h₂ := Real.log_two_gt_d9
  have h20 : 0 < Real.log 2 := by linarith
  have hk : ((⌊3*Real.logb 2 M⌋₊+1:ℕ):ℝ) ≤ 6*Real.log M := by
    rw [Real.logb,Nat.cast_add,Nat.cast_one]
    have hf := Nat.floor_le (show 0 ≤ 3 * (Real.log M / Real.log 2) by positivity)
    have hd : Real.log M / Real.log 2 ≤ 5/3 * Real.log M := by
      rw [div_le_iff₀ h20]
      nlinarith
    linarith
  have h' := hk.trans (mul_le_mul_of_nonneg_left (Real.log_le_rpow_div hm.le
    (by positivity : 0 < ε/2)) (by norm_num : (0:ℝ) ≤ 6))
  rw [show 6*(M^(ε/2)/(ε/2)) = 12/ε*M^(ε/2) by ring] at h'
  apply (pow_le_pow_left₀ (by positivity) h' 2).trans_eq
  rw [mul_pow,← Real.rpow_mul_natCast hm.le,show (ε/2)*(2:ℕ)=ε by push_cast;ring]

end FreqBlock
end
end

section
noncomputable section
namespace FreqBlock
open Finset Filter MeasureTheory
open scoped Topology
open private qv qt qv_res qv_block one_block feeT feeT_succ from Conjectures.TriangleLogSaving.F03cV2

/- Translate the dyadic decomposition of F03cV2 to start exactly at Q.
   At the upper end Q·2^K we retain the same uniform Ramanujan bound. -/
private def shifted (Φ : ℝ → ℝ) (N Q : ℕ) (x : ℝ) (k : ℕ) :=
  ∑ q ∈ range (2^k*Q+1), qv Φ N x q

private lemma shifted_zero (Φ : ℝ → ℝ) (N Q : ℕ) (x : ℝ) (hQ : 1 ≤ Q) :
    shifted Φ N Q x 0 = block Φ N 2 Q x := by
  have h : (∑ q ∈ range 2, qv Φ N x q) = 0 := by
    simp [qv,a,show (2:ℕ) = 1+1 from rfl, sum_range_succ]
  unfold shifted block index
  rw [pow_zero,one_mul,← sub_zero (∑ q ∈ range (Q+1), qv Φ N x q),← h,
    ← Finset.sum_Ico_eq_sub _ (by omega : 2 ≤ Q+1),sum_filter,sum_product]
  change (∑ q ∈ Icc 2 Q, qv Φ N x q) = _
  refine sum_congr rfl fun q hq => ?_
  obtain ⟨hq₁,hq₂⟩ := mem_Icc.mp hq
  rw [qv_res,← sum_filter]
  apply sum_congr _ (fun r _ => rfl)
  ext r
  simp only [mem_filter,mem_range,res]
  have hz : r.Coprime q → 0 < r := by
    intro hh
    by_contra! h'
    have : r = 0 := by omega
    rw [this,Nat.coprime_zero_left] at hh
    omega
  grind

private lemma shifted_step (Φ : ℝ → ℝ) (N Q : ℕ) (x : ℝ) (k : ℕ) :
    shifted Φ N Q x (k+1) - shifted Φ N Q x k =
      ∑ q ∈ Icc (2^k*Q+1) (2*(2^k*Q)), qv Φ N x q := by
  unfold shifted
  rw [pow_succ',mul_assoc,← Finset.sum_Ico_eq_sub _ (by omega : 2^k*Q+1 ≤ 2*(2^k*Q)+1)]
  congr 1

private lemma shifted_sum (Φ : ℝ → ℝ) (N Q : ℕ) (x : ℝ) (hQ : 1 ≤ Q) (k : ℕ) :
    shifted Φ N Q x k = block Φ N 2 Q x +
      ∑ j ∈ range k, block Φ N (2^j*Q+1) (2*(2^j*Q)) x := by
  induction k with
  | zero => simpa only [range_zero,sum_empty,add_zero] using shifted_zero Φ N Q x hQ
  | succ k ih =>
    rw [sum_range_succ,← add_assoc,← ih,qv_block _ _ _ _
      (show 0 < 2^k*Q by positivity),← shifted_step]
    abel

private lemma shifted_lim (Φ : ℝ → ℝ) (N Q : ℕ) (x : ℝ) (hQ : 1 ≤ Q) :
    Tendsto (shifted Φ N Q x) atTop (𝓝 (F Φ N x)) := by
  have h : HasSum (qv Φ N x) (F Φ N x) := by
    unfold F
    let g := fun (n q : ℕ) => ((Φ ((n:ℝ)/N)):ℂ) * ((a q:ℂ)*cq q n) * e (2*Real.pi*n*x)
    have h' (n : ℕ) (hn : n ∈ Icc 1 (2*N)) :
        HasSum (g n) (((Φ ((n:ℝ)/N) * (S n-1) : ℝ):ℂ) * e (2*Real.pi*n*x)) := by
      rw [Complex.ofReal_mul]
      exact ((ram.2.2 n (mem_Icc.mp hn).1).mul_left _).mul_right _
    apply (hasSum_sum h').congr_fun
    intro q
    rw [qv,qt,mul_sum]
    apply sum_congr rfl
    intro n _
    unfold g
    ring
  have hf : Tendsto (fun k : ℕ => 2^k*Q+1) atTop (atTop : Filter ℕ) :=
    tendsto_atTop_mono (f:=fun k : ℕ => (2:ℕ)^k)
      (fun k => (Nat.le_mul_of_pos_right _ hQ).trans (Nat.le_succ _))
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  exact h.tendsto_sum_nat.comp hf

theorem shifted_tail (Φ : ℝ → ℝ) (hΦ : valid Φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N K Q : ℕ, 3 ≤ N → N^3 ≤ 2^K → 1 ≤ Q → ∀ x : ℝ,
      ‖F Φ N x - block Φ N 2 Q x -
        ∑ j ∈ range K, block Φ N (2^j*Q+1) (2*(2^j*Q)) x‖ ≤ C := by
  obtain ⟨C,hC,hc⟩ := mean_a
  obtain ⟨B,hB⟩ := (isCompact_Icc (a:=(1:ℝ)) (b:=2)).exists_bound_of_continuousOn
    ((hΦ.1 0).continuous.continuousOn)
  let M := max B 1
  have hm : 0 < M := lt_max_of_lt_right zero_lt_one
  have hM (t : ℝ) : ‖Φ t‖ ≤ M := by
    by_cases h : t ∈ Set.Ioo (1:ℝ) 2
    · exact (hB t ⟨h.1.le,h.2.le⟩).trans (le_max_left _ _)
    · rw [hΦ.2 t h,norm_zero];exact hm.le
  let D := 32*M*Real.sqrt C
  have hd : 0 < D := by unfold D;positivity
  refine ⟨D,hd,?_⟩
  intro N K Q hN hK hQ x
  rw [sub_sub,← shifted_sum Φ N Q x hQ]
  have hstep (k : ℕ) :
      ‖shifted Φ N Q x (k+1) - shifted Φ N Q x k‖ ≤ feeT (D*N) k - feeT (D*N) (k+1) := by
    rw [shifted_step]
    have ha := one_block hΦ hm hM hC hc N (2^k*Q) (by omega) (show 0 < (2:ℕ)^k*Q by positivity) x
    have hr : (2:ℝ)^k ≤ ((2^k*Q:ℕ):ℝ) := by
      exact_mod_cast (Nat.le_mul_of_pos_right (2^k) hQ)
    apply ha.trans
    apply (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (Real.sqrt_le_sqrt hr)).trans
    have hb := feeT_succ (D*N) (by positivity) k
    unfold feeT D at hb ⊢
    linear_combination hb
  have htel (j : ℕ) (hj : K ≤ j) :
      ‖shifted Φ N Q x j - shifted Φ N Q x K‖ ≤ feeT (D*N) K - feeT (D*N) j := by
    induction j, hj using Nat.le_induction with
    | base => simp
    | succ j _ ih =>
      apply (norm_sub_le_norm_sub_add_norm_sub _ (shifted Φ N Q x j) _).trans
      linarith only [hstep j,ih]
  have hle : feeT (D*N) K ≤ D := by
    have hsq : (N:ℝ)^2 ≤ (2:ℝ)^K := by
      exact_mod_cast (pow_le_pow_right₀ (show 1 ≤ N by omega) (show 2 ≤ 3 by omega)).trans hK
    have hv := (Real.le_sqrt (Nat.cast_nonneg N) (by positivity)).mpr hsq
    unfold feeT
    rw [div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left hv hd.le
  apply le_of_tendsto ((shifted_lim Φ N Q x hQ).sub_const _).norm
  filter_upwards [eventually_ge_atTop K] with j hj
  exact (htel j hj).trans ((sub_le_self _ (by unfold feeT; positivity)).trans hle)
end FreqBlock
end
end

section
noncomputable section
namespace FreqBlock
open Finset
open private energy_cs from Conjectures.TriangleLogSaving.F03cV2

theorem rem_energy (Φ W : ℝ → ℝ) (hΦ : valid Φ) (hw : weight W) (ε : ℝ)
    (he : 0 < ε) (he' : ε < 1/10) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (θ : ℝ), 3 ≤ N →
      (N:ℝ)^(-1/2+3*ε) ≤ θ → θ ≤ 1/8 →
      let Q := ⌊(N:ℝ)^(1/2-ε)⌋₊
      energy W θ (fun x => F Φ N x - block Φ N 2 Q x) ≤ C*((N:ℝ)*θ^3)*(N:ℝ)^(-3*ε) := by
  obtain ⟨A,hA,ha⟩ := shifted_tail Φ hΦ
  obtain ⟨B,hB,hb⟩ := (energy_inputs Φ W hΦ hw).1
  refine ⟨2*A^2+40*B*(12/ε)^2,by positivity,?_⟩
  intro N θ hn ht hu
  let M := (N:ℝ)
  let Q := ⌊M^(1/2-ε)⌋₊
  let K := ⌊3*Real.logb 2 M⌋₊+1
  let R := fun j : ℕ => 2^j*Q
  let g := fun j : ℕ => block Φ N (R j+1) (2*R j)
  let f := fun x => F Φ N x - block Φ N 2 Q x
  have hm : 3 ≤ M := by unfold M;exact_mod_cast hn
  have hm' : 1 ≤ M := by linarith
  have hm0 : 0 < M := by linarith
  obtain ⟨ht',hq,hθ,hq',hb'⟩ := cut_scale hm' he he' ht
  have ht0 : 0 < θ := lt_of_lt_of_le (by positivity) ht'
  have hK : N^3 ≤ 2^K := by
    have hd : Real.logb 2 ((N:ℝ)^3) < K := by
      rw [Real.logb_pow]
      unfold K M
      push_cast
      exact Nat.lt_floor_add_one _
    have h := (Real.logb_lt_iff_lt_rpow (by norm_num) (by positivity)).mp hd
    rw [Real.rpow_natCast] at h
    exact_mod_cast h.le
  have hf : Continuous f := by unfold f F block P peak e;fun_prop
  have hg (j : ℕ) : Continuous (g j) := by unfold g block P peak e;fun_prop
  apply (energy_cs hw ht0 hu f g K A hf hg (ha N K Q hn hK hq)).trans
  have hsum : (∑ j ∈ range K, energy W θ (g j)) ≤ K*(B*(20*M^(2*ε)*θ)) := by
    rw [show K*(B*(20*M^(2*ε)*θ)) = ∑ _ ∈ range K, B*(20*M^(2*ε)*θ) by simp]
    refine sum_le_sum fun j _ => ?_
    have hr : Q ≤ R j := Nat.le_mul_of_pos_left _ (by positivity)
    apply (hb N (R j) θ hn (hq.trans hr) ht' hu).trans
    exact mul_le_mul_of_nonneg_left
      (cost_shape hm' hq (by exact_mod_cast hr) he ht' hq' hb') hB.le
  have hk : (K:ℝ)^2 ≤ (12/ε)^2 * M^ε := tiny_log_sq hm he
  have hk' : 2*(K:ℝ)*(∑ j ∈ range K, energy W θ (g j)) ≤
      40*B*(12/ε)^2*(M^(3*ε)*θ) := by
    apply (mul_le_mul_of_nonneg_left hsum (show (0:ℝ) ≤ 2*K by positivity)).trans
    calc
      _ = 40*B*M^(2*ε)*θ*(K:ℝ)^2 := by ring
      _ ≤ 40*B*M^(2*ε)*θ*((12/ε)^2*M^ε) := mul_le_mul_of_nonneg_left hk (by positivity)
      _ = _ := by
        rw [show 3*ε = 2*ε+ε by ring,Real.rpow_add hm0]
        ring
  have hθ' : θ ≤ M^(3*ε)*θ :=
    le_mul_of_one_le_left ht0.le (Real.one_le_rpow hm' (by positivity))
  apply (add_le_add (mul_le_mul_of_nonneg_left hθ' (by positivity : 0 ≤ 2*A^2)) hk').trans
  rw [← add_mul]
  exact (mul_le_mul_of_nonneg_left (absorb_unit hm' ht0 hθ)
    (by positivity : 0 ≤ 2*A^2+40*B*(12/ε)^2)).trans_eq (by unfold M;ring)

end FreqBlock
end
end

section
open Finset MeasureTheory
open scoped FourierTransform SchwartzMap
namespace FreqBlock
noncomputable section
namespace ODX
lemma rapid (M : ℕ) (Φ : ℝ → ℝ) (hΦ : valid Φ) :
    ∃ D : ℝ, 0 < D ∧ ∀ u : ℝ,
      ‖TriangleP.Φhat (fun t => (Φ t:ℂ)) u‖ ≤ D/(1+|u|)^M := by
  have hs : HasCompactSupport Φ := by
    apply HasCompactSupport.of_support_subset_isCompact (K:=Set.Icc (1:ℝ) 2) isCompact_Icc
    intro t ht
    exact Set.Ioo_subset_Icc_self (by_contra fun h => ht (hΦ.2 t h))
  have hc : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => (Φ x:ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_infty.mpr hΦ.1)
  let f : 𝓢(ℝ, ℂ) := (hs.comp_left (g:=Complex.ofReal) Complex.ofReal_zero).toSchwartzMap hc
  let D := 2^(M:ℕ) * ((Iic ((M,0):ℕ × ℕ)).sup fun m => SchwartzMap.seminorm ℝ m.1 m.2) (𝓕 f)
  refine ⟨1+|D|,by positivity,?_⟩
  intro u
  have he : TriangleP.Φhat (fun t => (Φ t:ℂ)) u = (𝓕 f) u := by
    rw [SchwartzMap.fourier_coe,Real.fourier_eq']
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp only
    have h : inner ℝ t u = u*t := by simp [inner]
    rw [smul_eq_mul,h,mul_comm (Φ t:ℂ)]
    change _ = _ * (Φ t:ℂ)
    congr 2
    push_cast
    ring
  have hb : (1+‖u‖)^M * ‖(𝓕 f) u‖ ≤ D := by
    simpa only [norm_iteratedFDeriv_zero] using SchwartzMap.one_add_le_sup_seminorm_apply
      (𝕜:=ℝ) (m:=(M,0)) (k:=M) (n:=0) le_rfl le_rfl (𝓕 f) u
  rw [he,le_div_iff₀ (by positivity),mul_comm,← Real.norm_eq_abs]
  exact hb.trans ((le_abs_self D).trans (le_add_of_nonneg_left one_pos.le))

lemma bound (M : ℕ) (hm : 4 ≤ M) (Φ : ℝ → ℝ) (hΦ : valid Φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 1 ≤ N → ∀ t : ℝ, -1 ≤ t → t ≤ 1/4 →
      ‖peak Φ N t‖ ≤ C*N/(1+N*gap t)^M := by
  obtain ⟨D,hD,hd⟩ := rapid M Φ hΦ
  have hlat : 0 < ∑' m, lat m :=
    (show 0 < lat 0 by norm_num [lat]).trans_le
      (lat_sum.le_tsum 0 (fun _ _ => by unfold lat;positivity))
  refine ⟨D*4^M*(∑' m, lat m), by positivity, ?_⟩
  intro N hn t ht ht'
  have hn' : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have hp : 0 < (N:ℝ) := by linarith
  let f := fun x => (Φ x:ℂ)
  have hc : ContDiff ℝ (↑(⊤ : ℕ∞)) f :=
    Complex.ofRealCLM.contDiff.comp (contDiff_infty.mpr hΦ.1)
  have hz (x : ℝ) (hx : x ≤ 0 ∨ 2 < x) : f x = 0 := by
    unfold f
    rw [hΦ.2 x (by rcases hx with h|h <;> intro hm <;> linarith [hm.1,hm.2]),
      Complex.ofReal_zero]
  obtain ⟨hs,he⟩ := TriangleP.single f 2 (N:ℝ) t (by norm_num) hp hc hz
  have hfin : peak Φ N t = (N:ℂ) * ∑' m : ℤ, TriangleP.Φhat f (N*((m:ℝ)-t)) := by
    push_cast at he
    refine Eq.trans ?_ he
    rw [tsum_eq_sum (s:=Icc 1 (2*N)) ?_]
    · apply sum_congr rfl
      intro n _
      unfold e f
      push_cast
      congr 2
      ring
    · intro n hn'
      have ho : (n:ℝ)/N ≤ 0 ∨ 2 < (n:ℝ)/N := by
        simp only [mem_Icc] at hn'
        by_cases h : n=0
        · simp [h]
        · right
          rw [lt_div_iff₀ hp]
          exact_mod_cast (show 2*N < n by omega)
      rw [hz _ ho,zero_mul]
  rw [hfin,norm_mul,Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hs) hp.le).trans ?_
  have hgap := gap_nonneg t
  have hw (m : ℤ) : ‖TriangleP.Φhat f (N*((m:ℝ)-t))‖ ≤
      D*4^M/(1+N*gap t)^M * lat m := by
    apply (hd _).trans
    have hz := pow_le_pow_left₀ (show 0 ≤ (1+N*gap t)*(1+|(m:ℝ)|) by positivity)
      (lattice_le ht ht' hn' m) M
    rw [mul_pow,mul_pow] at hz
    have hy : (1+N*gap t)^M * (1+|(m:ℝ)|)^4 ≤ 4^M * (1+|N*((m:ℝ)-t)|)^M :=
      le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀
        (le_add_of_nonneg_right (abs_nonneg _)) hm) (by positivity)) hz
    unfold lat
    rw [div_mul_div_comm,mul_one]
    rw [div_le_div_iff₀ (by positivity) (by positivity),mul_assoc D]
    exact mul_le_mul_of_nonneg_left hy hD.le
  apply (mul_le_mul_of_nonneg_left (hs.tsum_le_tsum hw (lat_sum.mul_left _)) hp.le).trans_eq
  rw [tsum_mul_left]
  ring



lemma spec {Q : ℕ} {p : ℕ × ℕ} (hp : p ∈ index 2 Q) :
    2 ≤ p.1 ∧ p.1 ≤ Q ∧ 0 < p.2 ∧ p.2 < p.1 ∧ p.2.Coprime p.1 := by
  obtain ⟨h1,h2⟩ := mem_filter.mp hp
  obtain ⟨hl,hu⟩ := mem_Icc.mp (mem_product.mp h1).1
  exact ⟨hl,hu,h2⟩

lemma location {Q : ℕ} {p : ℕ × ℕ} (hp : p ∈ index 2 Q) :
    0 < loc p ∧ loc p + 1/(Q:ℝ)^2 ≤ 1 := by
  obtain ⟨hd,hu,hl,ht,_⟩ := spec hp
  have hq : (0:ℝ) < p.1 := by exact_mod_cast (hl.trans ht)
  have hh : 1/(Q:ℝ)^2 ≤ 1/(p.1:ℝ) :=
    one_div_le_one_div_of_le hq (by exact_mod_cast (show p.1 ≤ Q^2 by nlinarith))
  unfold loc
  refine ⟨div_pos (by exact_mod_cast hl) hq,?_⟩
  apply (add_le_add le_rfl hh).trans
  rw [← add_div,div_le_iff₀ hq,one_mul]
  exact_mod_cast ht

lemma loc_diff {Q : ℕ} {p q : ℕ × ℕ} (hp : p ∈ index 2 Q) (hq : q ∈ index 2 Q)
    (hne : p ≠ q) : 1/(Q:ℝ)^2 ≤ |loc p - loc q| := by
  obtain ⟨h1,hp',_,_,hpc⟩ := spec hp
  obtain ⟨h2,hq',_,_,hqc⟩ := spec hq
  have hp0 : 0 < p.1 := by omega
  have hq0 : 0 < q.1 := by omega
  have he : loc p ≠ loc q := by
    intro he
    have hpe : (p.1:ℝ) ≠ 0 := by positivity
    have hqe : (q.1:ℝ) ≠ 0 := by positivity
    have heq : p.2 * q.1 = q.2 * p.1 := by
      exact_mod_cast (div_eq_div_iff hpe hqe).mp he
    have hf1 : p.1 ∣ q.1 := hpc.symm.dvd_of_dvd_mul_left (by rw [heq];exact dvd_mul_left _ _)
    have hf2 : q.1 ∣ p.1 := hqc.symm.dvd_of_dvd_mul_left (by rw [←heq];exact dvd_mul_left _ _)
    have ht := Nat.dvd_antisymm hf1 hf2
    rw [ht] at heq
    exact hne (Prod.ext ht (Nat.mul_right_cancel hq0 heq))
  have hs := Conjectures.TriangleLogSaving.F02b (p.2:ℤ) (q.2:ℤ) p.1 q.1 Q
    hp0 hq0 hp' hq' (by push_cast;exact he)
  push_cast at hs
  exact hs

lemma both {Q : ℕ} {p q : ℕ × ℕ} (hp : p ∈ index 2 Q) (hq : q ∈ index 2 Q)
    (hne : p ≠ q) (x : ℝ) (hx : 0 ≤ x) :
    1/(Q:ℝ)^2 ≤ gap (x-loc p) + gap (x-loc q) := by
  have hr := loc_diff hp hq hne
  have h1 := (location hp).2
  have h2 := (location hq).2
  unfold gap
  rcases min_choice |x-loc p| |x-loc p+1| with ha|ha <;> rw [ha]
  · rcases min_choice |x-loc q| |x-loc q+1| with hb|hb <;> rw [hb]
    · rw [abs_sub_comm x (loc p)]
      exact hr.trans (abs_sub_le _ _ _)
    linarith [abs_nonneg (x-loc p),le_abs_self (x-loc q+1)]
  change _ ≤ _ + gap (x-loc q)
  linarith [gap_nonneg (x-loc q),le_abs_self (x-loc p+1)]


lemma denom (x p q ε : ℝ) (M Q : ℕ) (hx : 1 ≤ x) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hPQ : 1/(Q:ℝ)^2 ≤ p+q) (hq0 : 1 ≤ Q) (hQ : (Q:ℝ) ≤ x^(1/2-ε))
    (hm : 14 ≤ (2*ε)*(M:ℝ)) : x^14 ≤ (1+x*p)^M * (1+x*q)^M := by
  have hx' : 0 < x := by linarith
  have hd : (Q:ℝ)^2 ≤ x^(1-2*ε) := by
    have ht := pow_le_pow_left₀ (Nat.cast_nonneg _) hQ 2
    rw [←Real.rpow_mul_natCast hx'.le,Nat.cast_ofNat,show (1/2-ε)*2=1-2*ε by ring] at ht
    exact ht
  have h1 : x^(2*ε) ≤ x*(1/(Q:ℝ)^2) := by
    have hq' : (0:ℝ) < Q := by exact_mod_cast hq0
    rw [←mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
    apply (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ x^(2*ε))).trans
    rw [←Real.rpow_add hx',show 2*ε+(1-2*ε)=1 by ring, Real.rpow_one]
  have h2 : x^(2*ε) ≤ (1+x*p)*(1+x*q) := by
    apply h1.trans
    have ht := mul_le_mul_of_nonneg_left hPQ hx'.le
    linarith only [ht,show 0 ≤ (x*p)*(x*q) by positivity]
  rw [←mul_pow]
  apply le_trans _ (pow_le_pow_left₀ (by positivity) h2 M)
  rw [←Real.rpow_mul_natCast hx'.le,←Real.rpow_natCast x 14]
  exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num;exact hm)

lemma size {Q N : ℕ} (hn : 1 ≤ N) {ε : ℝ} (he : 0 < ε) (hQ : (Q:ℝ) ≤ (N:ℝ)^(1/2-ε)) :
    ((index 2 Q).card:ℝ) ≤ N := by
  have hx : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have ht := pow_le_pow_left₀ (Nat.cast_nonneg _) hQ 2
  rw [←Real.rpow_mul_natCast (by positivity),Nat.cast_ofNat] at ht
  have hu : (Q:ℝ)^2 ≤ (N:ℝ) := ht.trans (by
    conv_rhs => rw [←Real.rpow_one (N:ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hx (by linarith))
  refine le_trans ?_ hu
  have hcard : (index 2 Q).card ≤ Q^2 := by
    unfold index
    apply le_trans (card_filter_le _ _)
    rw [card_product, Nat.card_Icc,card_range,sq]
    exact Nat.mul_le_mul_right Q (by omega)
  exact_mod_cast hcard


lemma cross {ι : Type} [DecidableEq ι] (S : Finset ι) (f : ι → ℂ) (E : ℝ)
    (hE : 0 ≤ E) (hb : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ‖f i‖ * ‖f j‖ ≤ E) :
    |‖∑ i ∈ S, f i‖^2 - ∑ i ∈ S, ‖f i‖^2| ≤ (S.card:ℝ)^2 * E := by
  let U := fun i j => (f i * (starRingEnd ℂ) (f j)).re
  have hd (z : ℂ) : ‖z‖^2 = (z * (starRingEnd ℂ) z).re := by
    rw [Complex.sq_norm,Complex.mul_conj,Complex.ofReal_re]
  have he : ‖∑ i ∈ S, f i‖^2 = ∑ i ∈ S, ∑ j ∈ S, U i j := by
    rw [hd, map_sum,sum_mul]
    simp only [U,mul_sum,Complex.re_sum]
  rw [he,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ ∈ S, (S.card:ℝ)*E := by
      refine sum_le_sum ?_
      intro i hi
      rw [←add_sum_erase S _ hi,hd]
      change |U i i + _ - U i i| ≤ _
      rw [add_sub_cancel_left]
      apply (abs_sum_le_sum_abs _ _).trans
      apply le_trans (b:=∑ _ ∈ S.erase i, E)
      · refine sum_le_sum ?_
        intro j hj
        obtain ⟨hne,hj⟩ := mem_erase.mp hj
        apply (Complex.abs_re_le_norm _).trans
        rw [norm_mul,Complex.norm_conj]
        exact hb i hi j hj hne.symm
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (erase_subset _ _))) hE
    _ = _ := by rw [sum_const,nsmul_eq_mul];ring

lemma pnt {N Q M : ℕ} {Φ : ℝ → ℝ} {x C : ℝ}
    (hp : ∀ t : ℝ, -1 ≤ t → t ≤ 1/4 → ‖peak Φ N t‖ ≤ C*N/(1+N*gap t)^M)
    (hx : 0 ≤ x) (hx' : x ≤ 1/4)
    (p : ℕ × ℕ) (hi : p ∈ index 2 Q) :
    ‖P Φ N p.1 p.2 x‖ ≤ C*N / (1+N*gap (x-loc p))^M := by
  obtain ⟨hl,hu⟩ := location hi
  have he : ‖(a p.1:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    unfold a
    split
    · have hp := (spec hi).1
      have hp' : 1 ≤ (Nat.totient p.1:ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr (show 0 < p.1 by omega)
      rw [abs_of_nonneg (by positivity)]
      simpa using one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ (n:=2) hp')
    simp
  rw [P,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) he).trans
    (hp (x-loc p) (by linarith [show 0 ≤ 1/(Q:ℝ)^2 by positivity]) (by linarith))


lemma point {N Q M : ℕ} {Φ : ℝ → ℝ} {x C ε : ℝ}
    (hp : ∀ t : ℝ, -1 ≤ t → t ≤ 1/4 → ‖peak Φ N t‖ ≤ C*N/(1+N*gap t)^M)
    (hc : 0 < C) (hx : 0 ≤ x) (hx' : x ≤ 1/4)
    (hn : 1 ≤ N) (he : 0 < ε) (hQ : (Q:ℝ) ≤ (N:ℝ)^(1/2-ε)) (hm : 14 ≤ (2*ε)*(M:ℝ)) :
    |‖block Φ N 2 Q x‖^2 - ∑ p ∈ index 2 Q, ‖P Φ N p.1 p.2 x‖^2| ≤ C^2*(N:ℝ)^(-10:ℝ) := by
  have hnr : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have hnr' : 0 < (N:ℝ) := by linarith
  apply le_trans (cross (index 2 Q) (fun p => P Φ N p.1 p.2 x) (C*N*(C*N)/(N:ℝ)^14) (by positivity) ?_)
  · apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (size hn he hQ) 2)
        (by positivity : 0 ≤ C*N*(C*N)/(N:ℝ)^14)).trans_eq
    rw [Real.rpow_neg hnr'.le,show (10:ℝ)=(↑(10:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    field_simp
  intro p h₁ q h₂ hne
  have hgp := gap_nonneg (x-loc p)
  have hgq := gap_nonneg (x-loc q)
  apply (mul_le_mul (pnt hp hx hx' p h₁) (pnt hp hx hx' q h₂)
    (norm_nonneg _) (by positivity)).trans
  rw [div_mul_div_comm]
  have hq0 : 1 ≤ Q := by have := spec h₁;omega
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (denom _ _ _ ε M Q hnr hgp hgq (both h₁ h₂ hne x hx) hq0 hQ hm)

lemma avg {ι : Type} (T : Finset ι) (f : ι → ℝ → ℂ) (hf : ∀ i, Continuous (f i))
    (W : ℝ → ℝ) (hw : weight W) (θ : ℝ) (ht : 0 < θ) (hu : θ ≤ 1/8)
    (C : ℝ) (hc : 0 ≤ C)
    (h : ∀ x : ℝ, 0 ≤ x → x ≤ 1/4 → |‖∑ i ∈ T, f i x‖^2 - ∑ i ∈ T, ‖f i x‖^2| ≤ C) :
    |energy W θ (fun x => ∑ i ∈ T, f i x) - ∑ i ∈ T, energy W θ (f i)| ≤ C := by
  let I := Set.Icc (0:ℝ) 1
  have hW : Continuous (fun x => W (x/θ)) := hw.1.comp (continuous_id'.div_const _)
  have hi (i : ι) (_ : i ∈ T) : IntegrableOn (fun x => W (x/θ)*‖f i x‖^2) I :=
    (hW.mul ((hf i).norm.pow 2)).integrableOn_Icc
  have hu' : IntegrableOn (fun x => W (x/θ)*‖∑ i ∈ T, f i x‖^2) I :=
    (hW.mul ((continuous_finsetSum T (fun i _ => hf i)).norm.pow 2)).integrableOn_Icc
  unfold energy
  rw [←integral_finsetSum T hi,←integral_sub hu' (integrable_finsetSum T hi)]
  rw [←Real.norm_eq_abs]
  apply le_trans (norm_integral_le_integral_norm _)
  have ic : Integrable (fun _ : ℝ => C) (volume.restrict I) := continuous_const.integrableOn_Icc
  refine (integral_mono ((hu'.sub (integrable_finsetSum T hi)).norm) ic ?_).trans (by simp [I])
  intro x
  change ‖W (x/θ)*‖∑ i ∈ T, f i x‖^2 - ∑ i ∈ T, W (x/θ)*‖f i x‖^2‖ ≤ C
  rw [←mul_sum,←mul_sub,Real.norm_eq_abs,abs_mul,abs_of_nonneg (hw.2 _).2.1]
  by_cases hx : x/θ ∈ Set.Ioo (1:ℝ) 2
  · have ha := (lt_div_iff₀ ht).mp hx.1
    have hb := (div_lt_iff₀ ht).mp hx.2
    exact (mul_le_of_le_one_left (abs_nonneg _) (hw.2 _).2.2).trans (h _ (by linarith) (by linarith))
  rw [(hw.2 _).1 hx,zero_mul]
  exact hc

end ODX

theorem off_diag (Φ W : ℝ → ℝ) (hΦ : valid Φ) (hw : weight W) (ε : ℝ)
    (he : 0 < ε) (_hu : ε < 1/10) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (θ : ℝ), 2 ≤ N → 0 < θ → θ ≤ 1/8 →
    let Q := ⌊(N:ℝ)^(1/2-ε)⌋₊
    |energy W θ (block Φ N 2 Q) - D₀ Φ W N θ Q| ≤ C*(N:ℝ)^(-10:ℝ) := by
  obtain ⟨M,hM⟩ := exists_nat_ge (max (4:ℝ) (14/(2*ε)))
  have hm : 4 ≤ M := by exact_mod_cast (le_of_max_le_left hM)
  have hm' : 14 ≤ (2*ε)*(M:ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity)).mp (le_of_max_le_right hM)
  obtain ⟨C,hc,hbound⟩ := ODX.bound M hm Φ hΦ
  refine ⟨C^2,by positivity,?_⟩
  intro N θ hn ht hu Q
  have hn' : 1 ≤ N := by omega
  refine ODX.avg (index 2 Q) (fun p => P Φ N p.1 p.2) ?_ W hw θ ht hu _
    (by positivity) (fun x hx hx' => ODX.point (hbound N hn') hc hx hx' hn' he (Nat.floor_le (by positivity)) hm')
  intro p
  unfold P peak e
  fun_prop

end
end FreqBlock
end

section
noncomputable section
namespace FreqBlock
open MeasureTheory

lemma norm_square_cross (f g : ℂ) {t : ℝ} (ht : 0 < t) :
    |‖f‖^2 - ‖g‖^2| ≤ t*‖g‖^2 + (1+1/t)*‖f-g‖^2 := by
  have ha := abs_norm_sub_norm_le f g
  have hb : ‖f‖+‖g‖ ≤ ‖f-g‖+2*‖g‖ := by linarith [le_abs_self (‖f‖-‖g‖)]
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ‖f‖+‖g‖),mul_comm]
  apply (mul_le_mul ha hb (by positivity) (by positivity)).trans
  apply (mul_le_mul_iff_right₀ ht).mp
  field_simp
  nlinarith only [sq_nonneg (t*‖g‖-‖f-g‖)]

lemma cross_energy {W : ℝ → ℝ} (hw : weight W) {f g : ℝ → ℂ} (hf : Continuous f)
    (hg : Continuous g) (θ : ℝ) {t : ℝ} (ht : 0 < t) :
    |energy W θ f - energy W θ g| ≤
      t*energy W θ g + (1+1/t)*energy W θ (fun x => f x-g x) := by
  let I := Set.Icc (0:ℝ) 1
  let A := fun (h : ℝ → ℂ) x => W (x/θ) * ‖h x‖^2
  let R := fun x => f x-g x
  have hc (h : ℝ → ℂ) (hh : Continuous h) : Continuous (A h) :=
    (hw.1.comp (continuous_id.div_const θ)).mul (hh.norm.pow 2)
  have hi := (hc f hf).integrableOn_Icc (μ:=volume) (a:=(0:ℝ)) (b:=1)
  have hj := (hc g hg).integrableOn_Icc (μ:=volume) (a:=(0:ℝ)) (b:=1)
  have hk := (hc R (hf.sub hg)).integrableOn_Icc (μ:=volume) (a:=(0:ℝ)) (b:=1)
  change |(∫ x in I, A f x)-(∫ x in I, A g x)| ≤
    t*(∫ x in I, A g x) + (1+1/t)*(∫ x in I, A R x)
  rw [← integral_sub hi hj,← Real.norm_eq_abs,← integral_const_mul,← integral_const_mul,
    ← integral_add (hj.const_mul t) (hk.const_mul (1+1/t))]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono_of_nonneg (Filter.Eventually.of_forall (fun x => norm_nonneg _))
    ((hj.const_mul t).add (hk.const_mul (1+1/t)))
  apply Filter.Eventually.of_forall
  intro x
  simp only [A,R,Pi.add_apply,Real.norm_eq_abs,← mul_sub,abs_mul,abs_of_nonneg (hw.2 _).2.1]
  exact (mul_le_mul_of_nonneg_left (norm_square_cross (f x) (g x) ht)
    (hw.2 (x/θ)).2.1).trans_eq (by ring)

lemma energy_nn {W : ℝ → ℝ} (hw : weight W) (f : ℝ → ℂ) (θ : ℝ) :
    0 ≤ energy W θ f :=
  integral_nonneg fun _ => mul_nonneg (hw.2 _).2.1 (sq_nonneg _)

lemma diag_scale {M θ ε : ℝ} {Q : ℕ}
    (hm : 1 ≤ M) (he : 0 < ε) (ht : 0 < θ)
    (hθ : M^(6*ε) ≤ M*θ^2) (hb : M/(Q:ℝ)^2 ≤ 4*M^(2*ε)) :
    θ+M*θ/(Q:ℝ)^2 ≤ 5*(M*θ^3)*M^(-3*ε) := by
  have hm' : 0 < M := by linarith
  have h₁ : 1 ≤ M^(3*ε) := Real.one_le_rpow hm (by positivity)
  have h₂ : M^(2*ε) ≤ M^(3*ε) := Real.rpow_le_rpow_of_exponent_le hm (by linarith)
  calc
    _ = (1+M/(Q:ℝ)^2)*θ := by ring
    _ ≤ 5*M^(3*ε)*θ := mul_le_mul_of_nonneg_right (by linarith) ht.le
    _ ≤ _ := by linear_combination 5*absorb_unit hm ht hθ

lemma off_scale {M θ ε : ℝ} (hm : 1 ≤ M) (he : 0 < ε) (ht : 1/M ≤ θ)
    (hθ : M^(6*ε) ≤ M*θ^2) :
    M^(-10:ℝ) ≤ (M*θ^3)*M^(-3*ε) := by
  have hm' : 0 < M := by linarith
  have ht' : 0 < θ := lt_of_lt_of_le (by positivity) ht
  have h₁ : 1 ≤ M^(3*ε) := Real.one_le_rpow hm (by positivity)
  apply le_trans _ (absorb_unit hm ht' hθ)
  apply le_trans _ (le_mul_of_one_le_left ht'.le h₁)
  apply le_trans _ ht
  rw [one_div,← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le hm (by norm_num)

end FreqBlock
end
end

section
namespace FreqBlock

theorem combine_scalar {a b c d r t δ v K : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (hk : 0 ≤ K) (hδ : 0 ≤ δ) (hδ' : δ ≤ v*t^3) (hv : 0 ≤ v)
    (hd : d ≤ K*v) (hr : 0 ≤ r)
    (h₁ : |c-d|+r ≤ K*v*t^3) (h₂ : |b-c| ≤ K*δ)
    (h₃ : |a-b| ≤ t*b+(1+1/t)*r) :
    |c-d|+r ≤ 7*K*v*t^3 ∧ |b-c| ≤ 7*K*δ ∧ |a-d| ≤ 7*K*v*t := by
  have h₄ : K*v*t^3 ≤ K*v*t :=
    mul_le_mul_of_nonneg_left (pow_le_of_le_one ht.le ht' (by norm_num : 3 ≠ 0)) (by positivity)
  have h₅ : K*v*t ≤ K*v := mul_le_of_le_one_right (by positivity) ht'
  have h₆ : |b-c| ≤ K*v*t^3 :=
    h₂.trans ((mul_le_mul_of_nonneg_left hδ' hk).trans_eq (by ring))
  have h₇ : |b-d| ≤ 2*K*v*t := by linarith [abs_sub_le b c d]
  have h₈ : b ≤ 3*K*v := by linarith [le_abs_self (b-d)]
  have h₉ : r ≤ K*v*t^3 := by linarith [abs_nonneg (c-d)]
  have h₁₀ : 1/t*r ≤ K*v*t := by
    rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ ht]
    exact h₉.trans (by nlinarith only [mul_le_mul_of_nonneg_left ht' (by positivity : 0 ≤ K*v*t^2)])
  have h₁₁ : |a-d| ≤ 7*K*v*t := by
    linarith [abs_sub_le a b d,mul_le_mul_of_nonneg_left h₈ ht.le]
  exact ⟨by linarith [show 0 ≤ K*v*t^3 by positivity],
    by linarith [show 0 ≤ K*δ by positivity],h₁₁⟩

end FreqBlock
end

section
namespace FreqBlock

theorem combine_all (Φ W : ℝ → ℝ) (hΦ : valid Φ) (hw : weight W)
    (hD : ∃ C : ℝ, 0 < C ∧ ∀ (N Q : ℕ) (θ : ℝ), 1 ≤ N → 1 ≤ Q → 0 < θ → θ ≤ 1/8 →
      1 ≤ (N:ℝ)*θ^2 → 0 ≤ D Φ W N θ ∧ D Φ W N θ ≤ C*N*θ^3 ∧
      |D₀ Φ W N θ Q-D Φ W N θ| ≤ C*(θ+N*θ/(Q:ℝ)^2)) :
    ∀ ε : ℝ, 0 < ε → ε < 1/10 →
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ (N : ℕ) (θ : ℝ), N₀ ≤ N →
      (N:ℝ)^(-1/2+3*ε) ≤ θ → θ ≤ 1/8 →
      let Q := ⌊(N:ℝ)^(1/2-ε)⌋₊
      let B := block Φ N 2 Q
      let U := (N:ℝ)*θ^3
      |D₀ Φ W N θ Q-D Φ W N θ|+energy W θ (fun x => F Φ N x-B x) ≤ C*U*(N:ℝ)^(-3*ε) ∧
      |energy W θ B-D₀ Φ W N θ Q| ≤ C*(N:ℝ)^(-10:ℝ) ∧
      |energy W θ (F Φ N)-D Φ W N θ| ≤ C*U*(N:ℝ)^(-ε) := by
  intro ε he he'
  obtain ⟨A,hA,hdiag⟩ := hD
  obtain ⟨B,hB,hrem⟩ := rem_energy Φ W hΦ hw ε he he'
  obtain ⟨C,hC,hoff⟩ := off_diag Φ W hΦ hw ε he he'
  let K := 5*A+B+C
  have hk : 0 < K := by unfold K;positivity
  refine ⟨7*K,by positivity,3,by decide,?_⟩
  intro N θ hn ht hu Q G U
  let M := (N:ℝ)
  let t := M^(-ε)
  have hm : 1 ≤ M := by unfold M;exact_mod_cast (show 1 ≤ N by omega)
  have hm' : 0 < M := by linarith
  have ht' : 0 < t := by unfold t;positivity
  have ht1 : t ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hm (by linarith)
  have ht3 : M^(-3*ε) = t^3 := by
    unfold t
    rw [← Real.rpow_mul_natCast hm'.le]
    push_cast
    congr 1
    ring
  obtain ⟨hθ,hq,hθ',_,hb⟩ := cut_scale hm he he' ht
  have hθ0 : 0 < θ := lt_of_lt_of_le (by positivity) hθ
  have huu : 1 ≤ M*θ^2 := (Real.one_le_rpow hm (by positivity : 0 ≤ 6*ε)).trans hθ'
  have hu0 : 0 < U := by unfold U;positivity
  have hd₀ : M^(-10:ℝ) ≤ U*t^3 := by rw [← ht3]; exact off_scale hm he hθ hθ'
  have hd₁ := diag_scale hm he hθ0 hθ' hb
  have hc := hoff N θ (by omega) hθ0 hu
  have hr := hrem N θ hn ht hu
  obtain ⟨_,hd,hd'⟩ := hdiag N Q θ (by omega) hq hθ0 hu huu
  have hmain : D Φ W N θ ≤ K*U := by
    apply hd.trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (show A ≤ K by unfold K;linarith) hu0.le
  have hsub : |D₀ Φ W N θ Q-D Φ W N θ|+energy W θ (fun x => F Φ N x-G x) ≤ K*U*t^3 := by
    rw [← ht3]
    apply (add_le_add (hd'.trans (mul_le_mul_of_nonneg_left hd₁ hA.le)) hr).trans
    change A*(5*U*M^(-3*ε)) + B*U*M^(-3*ε) ≤ K*U*M^(-3*ε)
    unfold K
    linarith only [show 0 ≤ C*U*M^(-3*ε) by positivity]
  have hdiag' : |energy W θ G-D₀ Φ W N θ Q| ≤ K*M^(-10:ℝ) :=
    hc.trans (mul_le_mul_of_nonneg_right (by unfold K;linarith) (by positivity))
  have hf : Continuous (F Φ N) := by unfold F e;fun_prop
  have hg : Continuous G := by unfold G block P peak e;fun_prop
  have hfin := combine_scalar ht' ht1 hk.le (by positivity) hd₀ hu0.le hmain
    (energy_nn hw _ _) hsub hdiag' (cross_energy hw hf hg θ ht')
  rw [← ht3] at hfin
  exact hfin

end FreqBlock
end

open FreqBlock in
theorem Conjectures.TriangleLogSaving.F02eV2 :
∀ Φ W : ℝ → ℝ, (∀ n : ℕ, ContDiff ℝ n Φ) → (∀ n : ℕ, ContDiff ℝ n W) →
 (∀ x : ℝ, (x ∉ Set.Ioo (1:ℝ) 2 → Φ x = 0) ∧
  (x ∉ Set.Ioo (1:ℝ) 2 → W x = 0) ∧ 0 ≤ W x ∧ W x ≤ 1) →
 (∃ x, Φ x ≠ 0) → (∃ x, 0 < W x) →
let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x:ℂ))
let b : ℕ → ℝ := fun p => if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1
let C₂ : ℝ := ∏' p, b p
let S : ℕ → ℝ := fun n => if 2 ∣ n then
 2*C₂*(∏ p ∈ n.primeFactors, if 2 < p then 1+1/((p:ℝ)-2) else 1) else 0
let I := Set.Icc (0:ℝ) 1
let w : ℝ → ℝ → ℝ := fun θ x => W (x/θ)
let F : ℕ → ℝ → ℂ := fun N x =>
 ∑ n ∈ Finset.Icc 1 (2*N), ((Φ ((n:ℝ)/(N:ℝ))*(S n-1):ℝ):ℂ)*e (2*Real.pi*(n:ℝ)*x)
let energy : ℝ → (ℝ → ℂ) → ℝ := fun θ f => ∫ x in I, w θ x * ‖f x‖^2
let a : ℕ → ℝ := fun q => if 2 ≤ q ∧ Squarefree q then 1/(Nat.totient q:ℝ)^2 else 0
let d : ℝ → ℕ → ℝ := fun θ q =>
 a q^2 * ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q), w θ ((r:ℝ)/(q:ℝ))
let D : ℕ → ℝ → ℝ := fun N θ => (N:ℝ)*(∫ t : ℝ, Φ t^2)*(∑' q, d θ q)
Multipliable b ∧ 0 < C₂ ∧
(∀ θ : ℝ, 0 < θ → θ ≤ 1/8 → Summable (d θ) ∧ 0 < D 1 θ) ∧
let P : ℕ → ℕ → ℕ → ℝ → ℂ := fun N q r x =>
 (a q:ℂ)*∑ n ∈ Finset.Icc 1 (2*N),
  (Φ ((n:ℝ)/(N:ℝ)):ℂ)*e (2*Real.pi*(n:ℝ)*(x-(r:ℝ)/(q:ℝ)))
let index : ℕ → ℕ → Finset (ℕ × ℕ) := fun u v =>
 ((Finset.Icc u v) ×ˢ (Finset.range v)).filter
 (fun p => 0 < p.2 ∧ p.2 < p.1 ∧ Nat.Coprime p.2 p.1)
let block : ℕ → ℕ → ℕ → ℝ → ℂ := fun N u v x =>
 ∑ p ∈ index u v, P N p.1 p.2 x
∀ ε : ℝ, 0 < ε → ε < 1/10 →
∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ (N : ℕ) (θ : ℝ), N₀ ≤ N →
 (N:ℝ)^(-1/2+3*ε) ≤ θ → θ ≤ 1/8 →
 let Q := ⌊(N:ℝ)^(1/2-ε)⌋₊
 let B := block N 2 Q
 let D₀ := ∑ p ∈ index 2 Q, energy θ (P N p.1 p.2)
 let U := (N:ℝ)*θ^3
 |D₀-D N θ|+energy θ (fun x => F N x-B x) ≤ C*U*(N:ℝ)^(-3*ε) ∧
 |energy θ B-D₀| ≤ C*(N:ℝ)^(-10:ℝ) ∧
 |energy θ (F N)-D N θ| ≤ C*U*(N:ℝ)^(-ε) := by
  intro Φ W hs hw hz hnΦ hnw
  have hΦ : valid Φ := ⟨hs,fun t => (hz t).1⟩
  have hW : weight W := ⟨(hw 0).continuous,fun t => (hz t).2⟩
  obtain ⟨hd,he⟩ := D_estimate Φ W hΦ hW hw hnΦ hnw
  exact ⟨ram.1,ram.2.1,hd,combine_all Φ W hΦ hW he⟩
