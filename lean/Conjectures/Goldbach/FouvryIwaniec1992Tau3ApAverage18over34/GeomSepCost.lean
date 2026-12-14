import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomSepDefs

/-! An elementary projective tensor estimate for the exchange of levels.
The absolute coefficient mass is kept exactly, and signs are carried by the factors. -/

noncomputable section
open MeasureTheory ComplexConjugate
namespace Dwork.Tau.Mean.Geom.Separation

abbrev Plane := ℝ × ℝ
abbrev Kernel := Plane → Plane → ℝ → ℝ

def Cost (C : ℝ) (F : Kernel) : Prop :=
  ∃ (ι : Type) (_ : Countable ι) (c : ι → ℝ)
    (p q : ι → Plane → ℝ) (w : ι → ℝ → ℝ),
    (∀ i, 0 ≤ c i) ∧ HasSum c C ∧
    (∀ i, Measurable (p i) ∧ Measurable (q i)) ∧
    (∀ i t, |p i t| ≤ 1 ∧ |q i t| ≤ 1) ∧
    (∀ i z, |w i z| ≤ 1) ∧
    ∀ t u z, HasSum (fun i => c i * w i z * (p i t * q i u)) (F t u z)

lemma Cost.atom {p q : Plane → ℝ} {w : ℝ → ℝ} {C : ℝ} (hC : 0 < C)
    (hp : Measurable p) (hq : Measurable q) (bp : ∀ t, |p t| ≤ 1)
    (bq : ∀ t, |q t| ≤ C) (bw : ∀ z, |w z| ≤ 1) :
    Cost C (fun t u z => p t * q u * w z) := by
  refine ⟨Unit, inferInstance, fun _ => C, fun _ => p, fun _ u => q u / C, fun _ => w,
    fun _ => hC.le, hasSum_unique _, fun _ => ⟨hp, hq.div_const _⟩, ?_, fun _ => bw, ?_⟩
  · intro _ t
    refine ⟨bp t, ?_⟩
    rw [abs_div, abs_of_pos hC, div_le_iff₀ hC, one_mul]
    exact bq t
  · intro t u z
    convert hasSum_unique (fun _ : Unit => C * w z * (p t * (q u / C))) using 1
    field_simp

lemma Cost.const (a : ℝ) : Cost (|a| + 1) (fun _ _ _ => a) := by
  simpa using Cost.atom (p := fun _ => 1) (q := fun _ => a) (w := fun _ => 1)
    (C := |a| + 1) (by positivity) measurable_const measurable_const
    (by simp) (by simp) (by simp)

lemma Cost.congr {C : ℝ} {F G : Kernel} (hf : Cost C F)
    (h : ∀ t u z, F t u z = G t u z) : Cost C G := by
  rwa [← (show F = G by funext t u z; exact h t u z)]

lemma Cost.add {C D : ℝ} {F G : Kernel} (hf : Cost C F) (hg : Cost D G) :
    Cost (C+D) (fun t u z => F t u z + G t u z) := by
  obtain ⟨I, hI, c, p, q, w, hc, hcs, hm, hb, hw, hs⟩ := hf
  obtain ⟨J, hJ, d, p', q', w', hd, hds, hm', hb', hw', hs'⟩ := hg
  refine ⟨I ⊕ J, inferInstance, Sum.elim c d, Sum.elim p p', Sum.elim q q',
    Sum.elim w w', Sum.rec hc hd, HasSum.sum hcs hds, Sum.rec hm hm', Sum.rec hb hb',
    Sum.rec hw hw', fun t u z => HasSum.sum (hs t u z) (hs' t u z)⟩

private lemma atom_dom {c x y z : ℝ} (hc : 0 ≤ c) (hx : |x| ≤ 1)
    (hy : |y| ≤ 1) (hz : |z| ≤ 1) : ‖c * z * (x * y)‖ ≤ c := by
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg hc]
  calc
    _ ≤ c * 1 * (1 * 1) := by gcongr
    _ = c := by ring

lemma Cost.mul {C D : ℝ} {F G : Kernel} (hf : Cost C F) (hg : Cost D G) :
    Cost (C*D) (fun t u z => F t u z * G t u z) := by
  obtain ⟨I, hI, c, p, q, w, hc, hcs, hm, hb, hw, hs⟩ := hf
  obtain ⟨J, hJ, d, p', q', w', hd, hds, hm', hb', hw', hs'⟩ := hg
  have hmul := hcs.summable.mul_of_nonneg hds.summable hc hd
  have hone {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x*y| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul hx hy (abs_nonneg _) zero_le_one).trans (by norm_num)
  refine ⟨I × J, inferInstance, fun i => c i.1 * d i.2, fun i t => p i.1 t * p' i.2 t,
    fun i t => q i.1 t * q' i.2 t, fun i z => w i.1 z * w' i.2 z,
    fun i => mul_nonneg (hc _) (hd _), hcs.mul hds hmul,
    fun i => ⟨(hm _).1.mul (hm' _).1, (hm _).2.mul (hm' _).2⟩,
    fun i t => ⟨hone (hb _ _).1 (hb' _ _).1, hone (hb _ _).2 (hb' _ _).2⟩,
    fun i z => hone (hw _ _) (hw' _ _), ?_⟩
  intro t u z
  refine ((hs t u z).mul (hs' t u z) ?_).congr_fun ?_
  · refine hmul.of_norm_bounded ?_
    intro i
    rw [norm_mul]
    exact mul_le_mul (atom_dom (hc _) (hb _ _).1 (hb _ _).2 (hw _ _))
      (atom_dom (hd _) (hb' _ _).1 (hb' _ _).2 (hw' _ _)) (norm_nonneg _) (hc _)
  · intro i
    ring

lemma Cost.pow {C : ℝ} {F : Kernel} (hf : Cost C F) (n : ℕ) :
    Cost (C^n) (fun t u z => F t u z ^ n) := by
  induction n with
  | zero =>
    simp only [pow_zero]
    simpa using Cost.atom (p := fun _ => 1) (q := fun _ => 1) (w := fun _ => 1)
      zero_lt_one measurable_const measurable_const (by simp) (by simp) (by simp)
  | succ n ih =>
    simp only [pow_succ]
    exact ih.mul hf

lemma Cost.series {I : Type} [Countable I] {F : I → Kernel} {C : I → ℝ} {G : Kernel}
    {D : ℝ} (hf : ∀ i, Cost (C i) (F i)) (hC : HasSum C D)
    (hF : ∀ t u z, HasSum (fun i => F i t u z) (G t u z)) : Cost D G := by
  choose J hJ c p q w hc hcs hm hb hw hs using hf
  let cc := fun i : Σ i, J i => c i.1 i.2
  have htot : Summable cc := by
    rw [summable_sigma_of_nonneg (fun i => hc i.1 i.2)]
    refine ⟨fun i => (hcs i).summable, ?_⟩
    exact hC.summable.congr (fun i => (hcs i).tsum_eq.symm)
  refine ⟨Σ i, J i, inferInstance, cc, fun i => p i.1 i.2, fun i => q i.1 i.2,
    fun i => w i.1 i.2, fun i => hc i.1 i.2, hC.sigma_of_hasSum hcs htot,
    fun i => hm i.1 i.2, fun i => hb i.1 i.2, fun i => hw i.1 i.2, ?_⟩
  intro t u z
  refine (hF t u z).sigma_of_hasSum (fun i => hs i t u z) ?_
  exact htot.of_norm_bounded fun i =>
    atom_dom (hc i.1 i.2) (hb i.1 i.2 t).1 (hb i.1 i.2 u).2 (hw i.1 i.2 z)

lemma Cost.fin {I : Type} [Fintype I] {F : I → Kernel} {C : ℝ}
    (hf : ∀ i, Cost C (F i)) :
    Cost ((Fintype.card I:ℝ)*C) (fun t u z => ∑ i, F i t u z) := by
  refine Cost.series (C := fun _ : I => C) hf ?_ (fun _ _ _ => hasSum_fintype _)
  simpa using hasSum_fintype (fun _ : I => C)

end Dwork.Tau.Mean.Geom.Separation
