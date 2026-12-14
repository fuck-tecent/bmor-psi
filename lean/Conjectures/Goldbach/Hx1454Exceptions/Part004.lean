import Conjectures.Goldbach.Hx1454Exceptions.Part003

/- Copyright 2026 Tianbao Zhou, Lutong Zou, Kairui Yang, Xu Miao and Tong Yang
CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
Adapted from https://github.com/czynb666/goldbach-19-8/tree/a1e203b0e313cec3c4027392e8e6724ce1237891/lean
Changed module layout, namespaces and large power calculations.
Omitted diagnostic commands. -/

/- Goldbach19.ArcChoice -/
section
namespace HXEX19.ArcChoice

open GoldbachDensityCircle AddCircle Finset MeasureTheory
open scoped Classical

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

noncomputable def cost (i : ℕ × ℕ) (x : AddCircle (1 : ℝ)) : ℝ :=
  (i.1 : ℝ) * |arcCoordinate i x|

def Preferred (Q : ℕ) (i : ℕ × ℕ) (x : AddCircle (1 : ℝ)) : Prop :=
  i ∈ majorArcIndices Q ∧ ∀ j ∈ majorArcIndices Q, cost i x < cost j x ∨
    (cost i x = cost j x ∧ arcCoordinate i x ≤ arcCoordinate j x)

theorem preferred_exists {Q : ℕ} (hQ : 0 < Q) (x : AddCircle (1 : ℝ)) :
    ∃ i, Preferred Q i x := by
  have h1 : (1, 0) ∈ majorArcIndices Q := mem_majorArcIndices.mpr ⟨by decide, hQ,
    by decide, by decide⟩
  obtain ⟨a, ha, hmin⟩ := exists_min_image (majorArcIndices Q) (fun j => cost j x) ⟨_, h1⟩
  let candidates := (majorArcIndices Q).filter fun j => cost j x = cost a x
  have ha' : a ∈ candidates := mem_filter.mpr ⟨ha, rfl⟩
  obtain ⟨i, hi, htie⟩ := exists_min_image candidates (fun j => arcCoordinate j x) ⟨a, ha'⟩
  obtain ⟨hiQ, hic⟩ := mem_filter.mp hi
  refine ⟨i, hiQ, ?_⟩
  intro j hj
  rcases (hmin j hj).lt_or_eq with hlt | heq
  · exact Or.inl (hic.trans_lt hlt)
  · exact Or.inr ⟨hic.trans heq, htie j (mem_filter.mpr ⟨hj, heq.symm⟩)⟩

theorem measurable_preferred (Q : ℕ) (i : ℕ × ℕ) :
    MeasurableSet {x | Preferred Q i x} := by
  have hc (j : ℕ × ℕ) : Measurable (cost j) :=
    measurable_const.mul (measurable_arcCoordinate j).abs
  simp only [Preferred, Set.ofPred_and, Set.ofPred_forall, Set.ofPred_or]
  apply (MeasurableSet.const _).inter
  refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ?_
  exact (measurableSet_lt (hc i) (hc j)).union
    ((measurableSet_eq_fun (hc i) (hc j)).inter
      (measurableSet_le (measurable_arcCoordinate i) (measurable_arcCoordinate j)))

theorem measurable_choice {Q : ℕ} (hQ : 0 < Q) :
    ∃ pick : AddCircle (1 : ℝ) → ℕ × ℕ,
      Measurable pick ∧ ∀ t, Preferred Q (pick t) t := by
  let p := fun k t => Preferred Q (Nat.unpair k) t
  have hp (t) : ∃ k, p k t := by
    obtain ⟨⟨q, a⟩, h⟩ := preferred_exists hQ t
    exact ⟨Nat.pair q a, by simpa only [p, Nat.unpair_pair]⟩
  refine ⟨fun t => Nat.unpair (Nat.find (hp t)), ?_, fun t => Nat.find_spec (hp t)⟩
  exact Measurable.find (f := fun k _ => Nat.unpair k) (p := p)
    (fun _ => measurable_const) (fun k => measurable_preferred Q (Nat.unpair k)) hp

variable {Q : ℕ} {i : ℕ × ℕ} {x : AddCircle (1 : ℝ)}

theorem Preferred.min (h : Preferred Q i x) (j) (hj : j ∈ majorArcIndices Q) :
    cost i x ≤ cost j x :=
  (h.2 j hj).elim (fun hlt => hlt.le) (fun he => he.1.le)

theorem Preferred.upper (h : Preferred Q i x) (hQ : 2 ≤ Q) :
    cost i x ≤ 1 / ((Q : ℝ) + 1) := by
  obtain ⟨j, hj, β, hβ, hb⟩ := exists_rational_arc_approximation x Q (by omega)
  have hj' : 1 ≤ (j.1 : ℝ) := by exact_mod_cast (mem_majorArcIndices.mp hj).1
  have hQ' : 2 ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hjp : 0 < (j.1 : ℝ) := by linarith
  have hhalf : |β| < 1 / 2 :=
    hb.trans_lt (one_div_lt_one_div_of_lt (by norm_num) (by nlinarith))
  apply (h.min j hj).trans
  rw [cost, arcCoordinate_of_lift hhalf hβ]
  apply (mul_le_mul_of_nonneg_left hb hjp.le).trans
  exact le_of_eq (by field_simp)

theorem Preferred.other (h : Preferred Q i x) (hQ : 0 < Q)
    (j : ℕ × ℕ) (hj : j ∈ majorArcIndices Q) (hne : j ≠ i) :
    1 / (2 * (Q : ℝ)) ≤ cost j x := by
  by_contra! hsmall
  have hsep : 2 * cost j x * (Q : ℝ) < 1 := by
    linarith only [(lt_div_iff₀ (by positivity : 0 < 2 * (Q : ℝ))).mp hsmall]
  have hb (k : ℕ × ℕ) (hk : k ∈ majorArcIndices Q) (hkj : cost k x ≤ cost j x) :
      |arcCoordinate k x| ≤ arcWidth 1 (cost j x) k.1 := by
    have hk' : 0 < (k.1 : ℝ) := by exact_mod_cast (mem_majorArcIndices.mp hk).1
    rw [arcWidth, mul_one, le_div_iff₀ hk', mul_comm]
    exact hkj
  exact hne (unique_arc_of_equal_lifts zero_lt_one (by unfold cost; positivity)
    hsep hj h.1 (hb j hj le_rfl) (hb i h.1 (h.min j hj))
    ((lift_arcCoordinate j x).trans (lift_arcCoordinate i x).symm))

open ExtendedModel

noncomputable def pick (Q : ℕ) : AddCircle (1 : ℝ) → ℕ × ℕ :=
  if hQ : 0 < Q then (measurable_choice hQ).choose else fun _ => (1, 0)

theorem pick_spec (hQ : 0 < Q) :
    Measurable (pick Q) ∧ ∀ t, Preferred Q (pick Q t) t := by
  rw [pick, dite_eq_left hQ]
  exact (measurable_choice hQ).choose_spec

theorem order_ge_two {X : ℕ} (hX : 0 < X) : 2 ≤ order X := by
  apply Nat.le_floor
  apply Real.le_sqrt_of_sq_le
  have hx : 1 ≤ (X : ℝ) := by exact_mod_cast hX
  push_cast
  linarith

theorem widths {X : ℕ} (hX : 0 < X) (t : AddCircle (1 : ℝ)) :
    let Q := order X
    cost (pick Q t) t ≤ 1 / Real.sqrt (4 * (X : ℝ)) ∧
    ∀ j ∈ majorArcIndices Q, j ≠ pick Q t → 1 / (2 * (Q : ℝ)) ≤ cost j t := by
  have hQ := order_ge_two hX
  have hp : 0 < order X := by omega
  have h := (pick_spec hp).2 t
  exact ⟨(h.upper hQ).trans (one_div_le_one_div_of_le (by positivity)
    (Nat.lt_floor_add_one _).le), h.other hp⟩

def Bounds (ψ : ℝ → ℝ) (ε : ℝ) : Prop :=
  ∃ A : ℝ, ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    let D := discrepancy ψ X (pick (order X))
    let M := localModel ψ X (pick (order X))
    let G := model (weights ψ X) (order X)
    let B := A * (X : ℝ) ^ (19 / 8 + ε)
    (∫ t, ‖D t‖ ^ 4 ∂haarAddCircle) ≤ B ∧
    (∫ t, ‖M t * D t‖ ^ 2 ∂haarAddCircle) ≤ B ∧
    (∫ t, ‖M t ^ 2 - G t‖ ^ 2 ∂haarAddCircle) ≤ B

theorem momentInput_of_bounds {ψ : ℝ → ℝ} (hψ : Cutoff ψ)
    {ε : ℝ} (h : Bounds ψ ε) : MomentInput ψ ε := by
  obtain ⟨A, N, hb⟩ := h
  refine ⟨A, max 1 N, ?_⟩
  intro X hX
  obtain ⟨hx, hn⟩ := max_le_iff.mp hX
  have h2 := order_ge_two hx
  obtain ⟨hm, hp⟩ := pick_spec (show 0 < order X by omega)
  obtain ⟨hD, hMix, hRest⟩ := cell_integrability hψ hx (majorArcIndices (order X))
    (pick (order X)) (fun t => (hp t).1) (fun i _ => measurableSet_eq_fun hm measurable_const)
  exact ⟨pick (order X), hD, hMix, hRest, hb X hn⟩

end HXEX19.ArcChoice
end

/- Goldbach19.ArcPacking -/
section
namespace HXEX19.ArcChoice

open GoldbachDensityCircle AddCircle Finset

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem step_log {d r : ℝ} (hd : 0 < d) (hr : 0 < r) (h : r ≤ d) :
    r / d ≤ 2 * (Real.log (d+r) - Real.log d) := by
  have hdr : 0 < d+r := by positivity
  have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hdr hd)
  rw [Real.log_div hdr.ne' hd.ne', inv_div] at hlog
  calc
    _ ≤ 2 * (1 - d / (d+r)) := by field_simp; nlinarith
    _ ≤ _ := by linarith

theorem interval_sum_first {ι : Type*} (s : Finset ι) (d r : ι → ℝ)
    {L U : ℝ} (hL : 0 < L) (hLU : L ≤ U)
    (hb : ∀ i ∈ s, L ≤ d i ∧ d i + r i ≤ U ∧ 0 < r i ∧ r i ≤ d i)
    (hs : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → d i ≤ d j → d i + r i ≤ d j) :
    ∑ i ∈ s, (r i / d i) ≤ 2 * (Real.log U - Real.log L) := by
  classical
  induction s using Finset.strongInductionOn generalizing L with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h | h
    · rw [h, sum_empty]
      linarith [Real.log_le_log hL hLU]
    obtain ⟨i, hi, hmin⟩ := exists_min_image s d h
    obtain ⟨hl, hu, hr, hd⟩ := hb i hi
    have hdi := lt_of_lt_of_le hL hl
    have ht := ih (s.erase i) (erase_ssubset hi)
      (show 0 < d i + r i by positivity) hu (by
        intro j hj
        obtain ⟨hne, hj'⟩ := mem_erase.mp hj
        exact ⟨hs i hi j hj' hne.symm (hmin j hj'), (hb j hj').2⟩)
      (fun a ha b hb' => hs a (mem_of_mem_erase ha) b (mem_of_mem_erase hb'))
    rw [← sum_erase_add _ _ hi]
    linarith only [ht, step_log hdi hr hd, Real.log_le_log hL hl]

theorem interval_sum {ι : Type*} (s : Finset ι) (d r : ι → ℝ)
    {L U : ℝ} (hL : 0 < L) (hLU : L ≤ U)
    (hb : ∀ i ∈ s, L ≤ d i ∧ d i + r i ≤ U ∧ 0 < r i ∧ r i ≤ d i)
    (hs : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → d i ≤ d j → d i + r i ≤ d j) :
    ∑ i ∈ s, (r i / d i) ^ 2 ≤ 2 * (Real.log U - Real.log L) := by
  apply le_trans _ (interval_sum_first s d r hL hLU hb hs)
  apply sum_le_sum
  intro i hi
  obtain ⟨hl, _, hr, hd⟩ := hb i hi
  have hp := hL.trans_le hl
  have ht : r i / d i ≤ 1 := (div_le_one hp).mpr hd
  nlinarith [div_nonneg hr.le hp.le]

variable {Q : ℕ} {i j : ℕ × ℕ} {x : AddCircle (1 : ℝ)}

theorem coordinate_gap (hi : i ∈ majorArcIndices Q) (hj : j ∈ majorArcIndices Q)
    (hne : i ≠ j) (x : AddCircle (1 : ℝ)) :
    1 / (4 * (Q : ℝ) * i.1) < |arcCoordinate i x - arcCoordinate j x| := by
  have hQ : 0 < (Q : ℝ) := by
    exact_mod_cast (mem_majorArcIndices.mp hi).1.trans_le (mem_majorArcIndices.mp hi).2.1
  by_contra! hsmall
  apply hne
  apply unique_arc_of_equal_lifts (X := 4 * (Q : ℝ)) (P := 1)
    (by positivity) zero_le_one (by linarith) hi hj
    (s := arcCoordinate i x - arcCoordinate j x) (t := 0)
  · simpa only [arcWidth, mul_comm (i.1 : ℝ)] using hsmall
  · rw [abs_zero, arcWidth]
    positivity
  · rw [show arcCoordinate i x - arcCoordinate j x + arcCenter i =
        (arcCoordinate i x + arcCenter i) - arcCoordinate j x by ring,
      AddCircle.coe_sub, lift_arcCoordinate, zero_add]
    have he := lift_arcCoordinate j x
    rw [AddCircle.coe_add] at he
    exact sub_eq_of_eq_add' he.symm

theorem coordinate_half (i : ℕ × ℕ) (x : AddCircle (1 : ℝ)) :
    |arcCoordinate i x| ≤ 1 / 2 := by
  have h := (AddCircle.equivIoc 1 (-1/2)
    (x - (arcCenter i : AddCircle (1 : ℝ)))).property
  change -1 / 2 < arcCoordinate i x ∧ arcCoordinate i x ≤ -1 / 2 + 1 at h
  rw [abs_le]
  constructor <;> linarith

theorem omitted_sum (hp : Preferred Q i x) (hQ : 0 < Q) :
    ∑ j ∈ (majorArcIndices Q).erase i, (1 / cost j x) ^ 2 ≤
      64 * (Q : ℝ) ^ 2 * Real.log (2 * (Q : ℝ) ^ 2) := by
  let s := (majorArcIndices Q).erase i
  let d := fun j => |arcCoordinate j x|
  let r := fun j : ℕ × ℕ => 1 / (4 * (Q : ℝ) * j.1)
  let L := 1 / (2 * (Q : ℝ) ^ 2)
  have hq : 1 ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hpos : 0 < (Q : ℝ) := by linarith
  have hl : 0 < L := by unfold L; positivity
  have hu : L ≤ 1 := (div_le_one (by positivity : 0 < 2 * (Q : ℝ) ^ 2)).mpr (by nlinarith)
  have hb (j) (hj : j ∈ s) : L ≤ d j ∧ d j + r j ≤ 1 ∧ 0 < r j ∧ r j ≤ d j := by
    obtain ⟨hne, hj'⟩ := mem_erase.mp hj
    have hjp : 0 < (j.1 : ℝ) := by exact_mod_cast (mem_majorArcIndices.mp hj').1
    have hjq : (j.1 : ℝ) ≤ Q := by exact_mod_cast (mem_majorArcIndices.mp hj').2.1
    have hh := hp.other hQ j hj' hne
    change 1 / (2 * (Q : ℝ)) ≤ (j.1 : ℝ) * d j at hh
    have ha : 1 / (2 * (Q : ℝ) * j.1) ≤ d j := by
      rw [← div_div, div_le_iff₀ hjp, mul_comm (d j)]
      exact hh
    have hr : r j ≤ d j :=
      (one_div_le_one_div_of_le (by positivity) (by nlinarith [mul_pos hpos hjp] :
        2 * (Q : ℝ) * j.1 ≤ 4 * (Q : ℝ) * j.1)).trans ha
    refine ⟨?_, ?_, by unfold r; positivity, hr⟩
    · exact (one_div_le_one_div_of_le (by positivity)
        (show 2 * (Q : ℝ) * j.1 ≤ 2 * (Q : ℝ) ^ 2 by nlinarith)).trans ha
    · have : d j ≤ 1 / 2 := coordinate_half _ _
      linarith
  have hside (a : Finset (ℕ × ℕ)) (ha : a ⊆ s)
      (hs : ∀ j ∈ a, ∀ k ∈ a, |arcCoordinate j x - arcCoordinate k x| = |d j - d k|) :
      ∑ j ∈ a, (r j / d j) ^ 2 ≤ 2 * (Real.log 1 - Real.log L) := by
    refine interval_sum a d r hl hu (fun j hj => hb j (ha hj)) ?_
    intro j hj k hk hne hle
    have hg := coordinate_gap (mem_of_mem_erase (ha hj)) (mem_of_mem_erase (ha hk)) hne x
    rw [hs j hj k hk, abs_of_nonpos (sub_nonpos.mpr hle)] at hg
    change r j < _ at hg
    linarith
  let p := fun j => 0 ≤ arcCoordinate j x
  have hplus := hside (s.filter p) (filter_subset _ _) (by
    intro j hj k hk
    dsimp only [d]
    rw [abs_of_nonneg (show 0 ≤ arcCoordinate j x from (mem_filter.mp hj).2),
      abs_of_nonneg (show 0 ≤ arcCoordinate k x from (mem_filter.mp hk).2)])
  have hminus := hside (s.filter fun j => ¬ p j) (filter_subset _ _) (by
    intro j hj k hk
    have hj' : arcCoordinate j x < 0 := lt_of_not_ge (mem_filter.mp hj).2
    have hk' : arcCoordinate k x < 0 := lt_of_not_ge (mem_filter.mp hk).2
    dsimp only [d]
    rw [abs_of_neg hj', abs_of_neg hk', neg_sub_neg, abs_sub_comm])
  have hsum : ∑ j ∈ s, (r j / d j) ^ 2 ≤ 4 * Real.log (2 * (Q : ℝ) ^ 2) := by
    rw [← sum_filter_add_sum_filter_not s p]
    simp only [L, one_div, Real.log_inv, Real.log_one] at hplus hminus
    linarith
  calc
    _ = (4 * (Q : ℝ)) ^ 2 * ∑ j ∈ s, (r j / d j) ^ 2 := by
      rw [mul_sum]
      refine sum_congr rfl fun j hj => ?_
      have hjp : 0 < (j.1 : ℝ) := by
        exact_mod_cast (mem_majorArcIndices.mp (mem_of_mem_erase hj)).1
      have hd := lt_of_lt_of_le hl (hb j hj).1
      change (1 / ((j.1 : ℝ) * d j)) ^ 2 = _ * (r j / d j) ^ 2
      unfold r
      field_simp
    _ ≤ (4 * (Q : ℝ)) ^ 2 * (4 * Real.log (2 * (Q : ℝ) ^ 2)) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

end HXEX19.ArcChoice
end

/- Goldbach19.WeightDecay -/
section
namespace HXEX19.ExtendedModel

open GoldbachDensityCircle AddCircle Finset

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem chord {b : ℝ} (hb : |b| ≤ 1 / 2) :
    4 * |b| ≤ ‖fourier 1 (b : AddCircle (1 : ℝ)) - 1‖ := by
  have hpi := Real.pi_pos
  have h := Real.mul_abs_le_abs_sin (x := Real.pi * b) (by
    rw [abs_mul, abs_of_pos hpi]
    nlinarith)
  rw [abs_mul, abs_of_pos hpi, ← mul_assoc, div_mul_cancel₀ _ hpi.ne'] at h
  rw [fourier_coe_apply, show 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) * (b : ℂ) /
    ((1 : ℝ) : ℂ) = Complex.I * ((2 * Real.pi * b : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_exp_I_mul_ofReal_sub_one, show 2 * Real.pi * b / 2 = Real.pi * b by ring,
    Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

private theorem finite_variation (n : ℕ) (a : ℕ → ℝ) (ha : Antitone a)
    (h0 : a 0 = 1) (hn : a n = 0) (t : AddCircle (1 : ℝ)) :
    ‖(fourier 1 t - 1) * (∑ j ∈ range n, (a (j+1) : ℂ) * fourier ((j+1 : ℕ) : ℤ) t)‖ ≤ 2 := by
  let F := fun j : ℕ => (a j : ℂ) * fourier (j : ℤ) t
  let B := fun j : ℕ => ((a j - a (j+1) : ℝ) : ℂ) * fourier ((j+1 : ℕ) : ℤ) t
  have hB : ‖∑ j ∈ range n, B j‖ ≤ 1 := by
    apply (norm_sum_le _ _).trans
    calc
      _ = ∑ j ∈ range n, (a j - a (j+1)) := by
        apply sum_congr rfl
        intro j _
        have hh := sub_nonneg.mpr (ha (Nat.le_succ j))
        unfold B
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hh]
        simp
      _ ≤ 1 := by rw [sum_range_sub', h0, hn, sub_zero]
  have hsum : ∑ j ∈ range n, F j = ∑ j ∈ range n, F (j+1) + 1 := by
    have h := (sum_range_succ F n).symm.trans (sum_range_succ' F n)
    simpa [F, hn, h0] using h
  have hdiff : ∑ j ∈ range n, B j =
      fourier 1 t * ∑ j ∈ range n, F j - ∑ j ∈ range n, F (j+1) := by
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    simp only [F, B, Nat.cast_add, Nat.cast_one, fourier_add, Complex.ofReal_sub]
    ring
  rw [hsum] at hdiff
  change ‖(fourier 1 t - 1) * (∑ j ∈ range n, F (j+1))‖ ≤ 2
  rw [show (fourier 1 t - 1) * (∑ j ∈ range n, F (j+1)) =
      (∑ j ∈ range n, B j) - fourier 1 t by rw [hdiff]; ring]
  apply (norm_sub_le _ _).trans
  simpa using (show ‖∑ j ∈ range n, B j‖ + 1 ≤ 2 by linarith)

theorem kernel_decay {ψ : ℝ → ℝ} (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0))
    {X : ℕ} (hX : 0 < X) {b : ℝ} (hb : |b| ≤ 1 / 2) :
    2 * |b| * ‖positiveFrequencySeries (weights ψ X) (b : AddCircle (1 : ℝ))‖ ≤ 1 := by
  let a := fun j : ℕ => ψ ((j : ℝ) / (4 * X))
  let t := (b : AddCircle (1 : ℝ))
  have hx : 0 < (4 : ℝ) * X := by positivity
  have hanti : Antitone a := by
    intro j k hjk
    exact hm (show 0 ≤ (j : ℝ) / (4 * X) by positivity)
      (show 0 ≤ (k : ℝ) / (4 * X) by positivity)
      (div_le_div_of_nonneg_right (by exact_mod_cast hjk) hx.le)
  have h0 : a 0 = 1 := by simpa [a] using hψ.one 0 le_rfl (by norm_num)
  have hn : a (4*X) = 0 := by
    unfold a
    push_cast
    rw [div_self hx.ne', hψ.zero _ le_rfl]
  have he : positiveFrequencySeries (weights ψ X) t =
      ∑ j ∈ range (4*X), (a (j+1) : ℂ) * fourier ((j+1 : ℕ) : ℤ) t := by
    rw [positiveFrequencySeries, tsum_eq_sum (s := range (4*X + 1)), sum_range_succ']
    · simp [weights, a]
    · intro j hj
      have hle : (4 : ℝ) * X ≤ j := by
        have h := mt mem_range.mpr hj
        exact_mod_cast (show 4 * X ≤ j by omega)
      simp [weights, hψ.zero _ ((one_le_div hx).mpr hle)]
  have hh := finite_variation (4*X) a hanti h0 hn t
  rw [← he, norm_mul] at hh
  have ht := (mul_le_mul_of_nonneg_right (chord hb)
    (norm_nonneg (positiveFrequencySeries (weights ψ X) t))).trans hh
  change 2 * |b| * ‖positiveFrequencySeries (weights ψ X) t‖ ≤ 1
  linarith

end HXEX19.ExtendedModel
end

/- Goldbach19.ModelExtension -/
section
namespace HXEX19.ArcChoice

open GoldbachDensityCircle GoldbachDensity AddCircle Finset MeasureTheory
open ExtendedModel

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem model_by_centres (w : ℕ → ℂ) (Q : ℕ) (t : AddCircle (1 : ℝ)) :
    model w Q t = ∑ j ∈ majorArcIndices Q, translate w j.1 j.2 t := by
  rw [model, Finset.sum_apply, sum_arcIndices]
  have hq : ∑ q ∈ Icc 1 Q, block w q t = ∑ q ∈ range (Q+1), block w q t := by
    apply sum_subset
    · intro q h
      exact mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp h).2)
    · intro q h he
      rw [mem_range] at h
      rw [mem_Icc] at he
      have : q = 0 := by omega
      simp [this, block]
  rw [← hq]
  simp only [block, Finset.sum_apply]

variable {ψ : ℝ → ℝ} {X Q : ℕ} {j : ℕ × ℕ} {t : AddCircle (1 : ℝ)}

private theorem translate_bound (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0))
    (hX : 0 < X) (hj : j ∈ majorArcIndices Q) (hb : 0 < cost j t) :
    ‖translate (weights ψ X) j.1 j.2 t‖ ≤
      ((j.1 : ℝ) / j.1.totient) ^ 2 * (1 / cost j t) ^ 2 := by
  have hjp : 0 < (j.1 : ℝ) := by exact_mod_cast (mem_majorArcIndices.mp hj).1
  have hφ : 0 < (j.1.totient : ℝ) := Nat.cast_pos.mpr
    (Nat.totient_pos.mpr (mem_majorArcIndices.mp hj).1)
  have hd : 0 < |arcCoordinate j t| := pos_of_mul_pos_right hb hjp.le
  have he : t - (arcCenter j : AddCircle (1 : ℝ)) =
      (arcCoordinate j t : AddCircle (1 : ℝ)) := by
    have h := lift_arcCoordinate j t
    rw [AddCircle.coe_add] at h
    exact sub_eq_of_eq_add h.symm
  let F := positiveFrequencySeries (weights ψ X) (arcCoordinate j t : AddCircle (1 : ℝ))
  have hF : ‖F‖ ≤ 1 / |arcCoordinate j t| := by
    have hh := kernel_decay hψ hm hX (coordinate_half j t)
    apply (le_div_iff₀ hd).mpr
    change 2 * |arcCoordinate j t| * ‖F‖ ≤ 1 at hh
    nlinarith only [hh, mul_nonneg hd.le (norm_nonneg F)]
  rw [ExtendedModel.translate, ExtendedModel.square, show (j.1,j.2) = j from rfl, he, norm_mul, norm_pow, norm_div,
    Complex.norm_natCast, norm_pow, ← mul_pow, ← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  calc
    _ ≤ (1 / (j.1.totient : ℝ)) * (1 / |arcCoordinate j t|) :=
      mul_le_mul (div_le_div_of_nonneg_right (norm_moebius_le j.1) hφ.le)
        hF (norm_nonneg _) (by positivity)
    _ = _ := by unfold cost; field_simp

theorem other_centres (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0))
    (hX : 0 < X) (hQ : 0 < Q) {A : ℝ}
    (hA : ∀ q : ℕ, 0 < q → q ≤ Q → (q : ℝ) / q.totient ≤ A)
    (t : AddCircle (1 : ℝ)) :
    ‖localModel ψ X (pick Q) t ^ 2 - model (weights ψ X) Q t‖ ≤
      A ^ 2 * (64 * (Q : ℝ) ^ 2 * Real.log (2 * (Q : ℝ) ^ 2)) := by
  let F := fun i : ℕ × ℕ => translate (weights ψ X) i.1 i.2 t
  have hp := (pick_spec hQ).2 t
  have he : localModel ψ X (pick Q) t ^ 2 = F (pick Q t) := by
    simp only [F, localModel, ExtendedModel.translate, ExtendedModel.square, mul_pow, Prod.mk.eta]
  rw [norm_sub_rev, he, model_by_centres, ← sum_erase_add _ F hp.1, add_sub_cancel_right]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (omitted_sum hp hQ) (sq_nonneg A))
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨hne, hi'⟩ := mem_erase.mp hi
  have hpos : 0 < cost i t := (by positivity : 0 < 1 / (2 * (Q : ℝ))).trans_le
    (hp.other hQ i hi' hne)
  apply (translate_bound hψ hm hX hi' hpos).trans
  have h := mem_majorArcIndices.mp hi'
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (hA i.1 h.1 h.2.1) 2) (sq_nonneg _)

theorem extension_pointwise {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ψ : ℝ → ℝ), Cutoff ψ → AntitoneOn ψ (Set.Ici 0) →
      ∀ (X Q : ℕ), 0 < X → 0 < Q → ∀ t,
        ‖localModel ψ X (pick Q) t ^ 2 - model (weights ψ X) Q t‖ ≤
          C * (Q : ℝ) ^ (2 + η) := by
  let δ := η / 3
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨B, hB, hφ⟩ := totient_ratio_bound hδ
  refine ⟨B ^ 2 * 64 * (1 + 2/δ), by positivity, ?_⟩
  intro ψ hψ hm X Q hX hQ t
  have hq : 1 ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hp : 0 < (Q : ℝ) := by positivity
  have hA (q : ℕ) (hq' : 0 < q) (hqQ : q ≤ Q) :
      (q : ℝ) / q.totient ≤ B * (Q : ℝ) ^ δ := by
    exact (hφ q hq').trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hqQ) hδ.le) hB.le)
  have hlog : Real.log (2 * (Q : ℝ) ^ 2) ≤ (1 + 2/δ) * (Q : ℝ) ^ δ := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast
    have hlog2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    have h1 := Real.one_le_rpow hq hδ.le
    have ht := Real.log_le_rpow_div hp.le hδ
    rw [add_mul, one_mul, div_mul_eq_mul_div, mul_div_assoc]
    linarith
  apply (other_centres hψ hm hX hQ hA t).trans
  calc
    _ ≤ (B * (Q : ℝ) ^ δ) ^ 2 * (64 * (Q : ℝ) ^ 2 * ((1 + 2/δ) * (Q : ℝ) ^ δ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog (by positivity)) (by positivity)
    _ = _ := by
      rw [show 2 + η = 2 + δ + δ + δ by unfold δ; ring,
        Real.rpow_add hp, Real.rpow_add hp, Real.rpow_add hp, Real.rpow_two]
      ring

theorem extension_integral {η : ℝ} (hη : 0 < η) :
    ∃ K : ℝ, 0 < K ∧ ∀ (ψ : ℝ → ℝ), Cutoff ψ → AntitoneOn ψ (Set.Ici 0) →
      ∀ X : ℕ, 0 < X →
      let M := localModel ψ X (pick (order X))
      let G := model (weights ψ X) (order X)
      (∫ t, ‖M t ^ 2 - G t‖ ^ 2 ∂haarAddCircle) ≤ K * (X : ℝ) ^ (2 + η) := by
  obtain ⟨C, hC, h⟩ := extension_pointwise hη
  refine ⟨C ^ 2 * (4 : ℝ) ^ (2 + η), by positivity, ?_⟩
  intro ψ hψ hm X hX
  have hQ : 0 < order X := by have := order_ge_two hX; omega
  have hs : (order X : ℝ) ^ 2 ≤ 4 * (X : ℝ) := by
    apply (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le
      (Real.sqrt_nonneg (4 * (X : ℝ)))) 2).trans
    exact (Real.sq_sqrt (by positivity)).le
  have hpow : ((order X : ℝ) ^ (2 + η)) ^ 2 ≤ (4 : ℝ) ^ (2 + η) * (X : ℝ) ^ (2 + η) := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (Nat.cast_nonneg X),
      ← Real.rpow_mul_natCast (Nat.cast_nonneg _), mul_comm (2 + η),
      Real.rpow_natCast_mul (Nat.cast_nonneg _)]
    exact Real.rpow_le_rpow (by positivity) hs (by linarith)
  obtain ⟨hsel, hp⟩ := pick_spec hQ
  have hmem := (cell_integrability hψ hX (majorArcIndices (order X))
    (pick (order X)) (fun t => (hp t).1)
    (fun i _ => measurableSet_eq_fun hsel measurable_const)).2.2
  let D := C ^ 2 * (4 : ℝ) ^ (2 + η) * (X : ℝ) ^ (2 + η)
  refine (integral_mono hmem.norm.integrable_sq (integrable_const D) ?_).trans_eq ?_
  · intro t
    apply (pow_le_pow_left₀ (norm_nonneg _) (h ψ hψ hm X _ hX hQ t) 2).trans
    change _ ≤ D
    rw [mul_pow]
    unfold D
    rw [mul_assoc (C ^ 2)]
    exact mul_le_mul_of_nonneg_left hpow (sq_nonneg _)
  · rw [integral_const, probReal_univ, one_smul]

end HXEX19.ArcChoice
end

/- Goldbach19.TwoBounds -/
section
namespace HXEX19.ArcChoice

open AddCircle MeasureTheory ExtendedModel

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def TwoBounds (ψ : ℝ → ℝ) (ε : ℝ) : Prop :=
  ∃ A : ℝ, ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    let D := discrepancy ψ X (pick (order X))
    let M := localModel ψ X (pick (order X))
    let B := A * (X : ℝ) ^ (19 / 8 + ε)
    (∫ t, ‖D t‖ ^ 4 ∂haarAddCircle) ≤ B ∧
    (∫ t, ‖M t * D t‖ ^ 2 ∂haarAddCircle) ≤ B

theorem bounds_of_two {ψ : ℝ → ℝ} (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0))
    {ε : ℝ} (hε : 0 < ε) (h : TwoBounds ψ ε) : Bounds ψ ε := by
  obtain ⟨A, N, ha⟩ := h
  obtain ⟨K, hK, hk⟩ := extension_integral hε
  refine ⟨max A K, max 1 N, ?_⟩
  intro X hX
  obtain ⟨hx, hn⟩ := max_le_iff.mp hX
  obtain ⟨hf, hi⟩ := ha X hn
  have hb : A * (X : ℝ) ^ (19 / 8 + ε) ≤ max A K * (X : ℝ) ^ (19 / 8 + ε) :=
    mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)
  refine ⟨hf.trans hb, hi.trans hb, (hk ψ hψ hm X hx).trans ?_⟩
  exact mul_le_mul (le_max_right ..)
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hx) (by linarith))
    (by positivity) (hK.le.trans (le_max_right ..))

end HXEX19.ArcChoice
end
