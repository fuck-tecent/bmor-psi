import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Algebra.QuadraticDiscriminant

open MeasureTheory
namespace SourceMom
variable {I : Type} [MeasurableSpace I] {f g : I → ℝ}
def Bdd (f : I → ℝ) : Prop := Measurable f ∧ ∃ M : ℝ, ∀ s, |f s| ≤ M
lemma bdd_const (a : ℝ) : Bdd (fun _ : I => a) :=
  ⟨measurable_const, |a|, fun _ => le_rfl⟩
lemma Bdd.add (hf : Bdd f) (hg : Bdd g) : Bdd (fun s => f s + g s) := by
  obtain ⟨m,a,ha⟩ := hf
  obtain ⟨n,b,hb⟩ := hg
  exact ⟨m.add n, a+b, fun s => (abs_add_le _ _).trans (by linarith [ha s,hb s])⟩
lemma Bdd.sub (hf : Bdd f) (hg : Bdd g) : Bdd (fun s => f s - g s) := by
  obtain ⟨m,a,ha⟩ := hf
  obtain ⟨n,b,hb⟩ := hg
  exact ⟨m.sub n, a+b, fun s => (abs_sub _ _).trans (by linarith [ha s,hb s])⟩
lemma Bdd.mul (hf : Bdd f) (hg : Bdd g) : Bdd (fun s => f s * g s) := by
  obtain ⟨m,a,ha⟩ := hf
  obtain ⟨n,b,hb⟩ := hg
  refine ⟨m.mul n, a*b, fun s => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (ha s) (hb s) (abs_nonneg _) ((abs_nonneg _).trans (ha s))
lemma Bdd.divc (hf : Bdd f) (a : ℝ) : Bdd (fun s => f s / a) := by
  simpa only [div_eq_mul_inv] using hf.mul (bdd_const a⁻¹)
lemma Bdd.pow (hf : Bdd f) (k : ℕ) : Bdd (fun s => f s ^ k) := by
  obtain ⟨m,a,ha⟩ := hf
  refine ⟨m.pow_const _, a^k, fun s => ?_⟩
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (ha s) k
lemma Bdd.intg (hf : Bdd f) (μ : Measure I) [IsFiniteMeasure μ] : Integrable f μ := by
  obtain ⟨m,a,ha⟩ := hf
  exact Integrable.mono' (integrable_const a) m.aestronglyMeasurable
    (Filter.Eventually.of_forall fun s => by rw [Real.norm_eq_abs]; exact ha s)
end SourceMom

namespace SourceMom

theorem point (v w y : ℝ) (hv : 0 ≤ v) (hu : v ≤ 1) (hy : 0 ≤ y)
    (hw : w = y + v^4*y^5) (hb : (1-v)*w ≤ 12/25) :
    (5*v*y^3)^2 ≤ 25*((47/50)*(v^5*y^8) + (541/1000)*(v*y^4)) := by
  let z := v*y
  have hz : 0 ≤ z := mul_nonneg hv hy
  have hq : z ≤ (57/100)*(1 + z^4) := by
    have hr := mul_nonneg (sq_nonneg (z - 3799/5000))
      (add_nonneg (sq_nonneg (z + 3799/5000)) (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num)
        (sq_nonneg ((3799:ℝ)/5000))))
    linarith only [hr, hz]
  have hs : (v*y^2 - z^2) * (1 + z^4) = (1-v)*w*z := by
    rw [hw]
    unfold z
    ring
  have h1 : v*y^2 - z^2 ≤ 2736/10000 := by
    have hp : 0 < 1 + z^4 := add_pos_of_pos_of_nonneg zero_lt_one (pow_nonneg hz _)
    apply le_of_mul_le_mul_right _ hp
    rw [hs]
    linarith only [mul_le_mul_of_nonneg_right hb hz, hq]
  have h2 : v*y^2 ≤ (47/50)*z^4 + 541/1000 := by
    linarith only [h1, sq_nonneg (z^2 - 25/47)]
  have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hv (pow_nonneg hy 4))
  unfold z at h3
  linarith only [h3]

end SourceMom

open MeasureTheory
namespace SourceMom

theorem cs {I : Type} [MeasurableSpace I] (μ : Measure I) {f g h : I → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ)
    (hpos : ∀ t u, 0 ≤ f t * (u * u) + 2 * g t * u + h t) :
    (∫ t, g t ∂μ) ^ 2 ≤ (∫ t, f t ∂μ) * (∫ t, h t ∂μ) := by
  have quad : ∀ u : ℝ, 0 ≤ (∫ t, f t ∂μ) * (u * u) +
      (2 * ∫ t, g t ∂μ) * u + (∫ t, h t ∂μ) := by
    intro u
    have hu : 0 ≤ ∫ t, ((u * u) * f t + (2 * u) * g t) + h t ∂μ := by
      apply integral_nonneg
      intro t
      change 0 ≤ u * u * f t + 2 * u * g t + h t
      linarith only [hpos t u]
    have hi : Integrable (fun t => (u * u) * f t + (2 * u) * g t) μ :=
      (hf.const_mul (u * u)).add (hg.const_mul (2 * u))
    rw [integral_add hi hh, integral_add (hf.const_mul _) (hg.const_mul _),
      integral_const_mul, integral_const_mul] at hu
    linarith only [hu]
  have H := discrim_le_zero quad
  unfold discrim at H
  linarith only [H]

theorem holder4 {I : Type} [MeasurableSpace I] (μ : Measure I) [IsProbabilityMeasure μ]
    (v y p : I → ℝ) (hv : ∀ s, 0 ≤ v s) (_hy : ∀ s, 0 ≤ y s)
    (bv : Bdd v) (by' : Bdd y) (bp : Bdd p) :
    |∫ s, v s * y s ^ 3 * p s ∂μ| ^ 4 ≤
      (∫ s, v s * y s ^ 4 ∂μ) ^ 3 * (∫ s, v s * p s ^ 4 ∂μ) := by
  have ha := (bv.mul (by'.pow 4)).intg μ
  have hb := ((bv.mul (by'.pow 3)).mul bp).intg μ
  have hc := ((bv.mul (by'.pow 2)).mul (bp.pow 2)).intg μ
  have hd := (bv.mul (bp.pow 4)).intg μ
  have h1 := cs μ ha hb hc (by
    intro s u
    convert mul_nonneg (hv s) (sq_nonneg (u * y s ^ 2 + y s * p s)) using 1
    ring)
  have h2 := cs μ ha hc hd (by
    intro s u
    convert mul_nonneg (hv s) (sq_nonneg (u * y s ^ 2 + p s ^ 2)) using 1
    ring)
  rw [Even.pow_abs (by decide : Even 4)]
  calc
    _ = ((∫ s, v s * y s ^ 3 * p s ∂μ) ^ 2) ^ 2 := by ring
    _ ≤ ((∫ s, v s * y s ^ 4 ∂μ) * (∫ s, v s * y s ^ 2 * p s ^ 2 ∂μ)) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ = (∫ s, v s * y s ^ 4 ∂μ) ^ 2 * (∫ s, v s * y s ^ 2 * p s ^ 2 ∂μ) ^ 2 := mul_pow _ _ _
    _ ≤ (∫ s, v s * y s ^ 4 ∂μ) ^ 2 *
        ((∫ s, v s * y s ^ 4 ∂μ) * (∫ s, v s * p s ^ 4 ∂μ)) :=
      mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = _ := by ring

theorem holder3 {I : Type} [MeasurableSpace I] (μ : Measure I) [IsProbabilityMeasure μ]
    (v y : I → ℝ) (hv : ∀ s, 0 ≤ v s) (hy : ∀ s, 0 ≤ y s)
    (bv : Bdd v) (by' : Bdd y) :
    (∫ s, v s * y s ^ 3 ∂μ) ^ 3 ≤
      (∫ s, v s * y s ∂μ) * (∫ s, v s * y s ^ 4 ∂μ) ^ 2 := by
  have ha := (bv.mul by').intg μ
  have hb := (bv.mul (by'.pow 2)).intg μ
  have hc := (bv.mul (by'.pow 3)).intg μ
  have hd := (bv.mul (by'.pow 4)).intg μ
  have h1 := cs μ ha hb hc (by
    intro s u
    convert mul_nonneg (mul_nonneg (hv s) (hy s)) (sq_nonneg (u + y s)) using 1
    ring)
  have h2 := cs μ hb hc hd (by
    intro s u
    convert mul_nonneg (hv s) (sq_nonneg (y s * u + y s ^ 2)) using 1
    ring)
  let a := ∫ s, v s * y s ∂μ
  let b := ∫ s, v s * y s ^ 2 ∂μ
  let c := ∫ s, v s * y s ^ 3 ∂μ
  let d := ∫ s, v s * y s ^ 4 ∂μ
  have ha0 : 0 ≤ a := integral_nonneg fun s => mul_nonneg (hv s) (hy s)
  have hc0 : 0 ≤ c := integral_nonneg fun s => mul_nonneg (hv s) (pow_nonneg (hy s) _)
  change c ^ 3 ≤ a * d ^ 2
  rcases hc0.eq_or_lt with he | he
  · rw [← he, zero_pow (by decide : 3 ≠ 0)]
    exact mul_nonneg ha0 (sq_nonneg _)
  apply le_of_mul_le_mul_left _ he
  calc
    _ = (c ^ 2) ^ 2 := by ring
    _ ≤ (b * d) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h2 2
    _ = b ^ 2 * d ^ 2 := mul_pow _ _ _
    _ ≤ (a * c) * d ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    _ = _ := by ring

end SourceMom

namespace SourceMom
open MeasureTheory

theorem matrix {I : Type} [MeasurableSpace I] (μ : Measure I) [IsProbabilityMeasure μ]
    (t w y : I → ℝ) (x : Fin 3 → ℝ) (bt : Bdd t) (bw : Bdd w) (by' : Bdd y) :
    let v := fun s => (1+t s)/2
    let N := fun s => 5*v s*(y s)^3
    (∀ s, -1 ≤ t s ∧ t s ≤ 1 ∧ 0 ≤ y s ∧ w s = y s+(v s)^4*(y s)^5 ∧
      (1-v s)*w s ≤ 12/25) →
    (∫ s, N s ∂μ) = x 0 → (∫ s, t s*N s ∂μ) = x 1 →
    (∫ s, (t s)^2*N s ∂μ) = (x 0+3*x 2)/4 →
    (∫ s, v s*w s ∂μ) = x 0/2+x 1/4 →
    0 ≤ x 0+3*x 2 ∧ 4*(x 1)^2 ≤ x 0*(x 0+3*x 2) ∧
      (5*x 0-8*x 1+3*x 2)/16 ≤ 5*(12/25)^2*(x 0/2+x 1/4) := by
  intro v N h h0 h1 h2 hw
  have bv : Bdd v := ((bdd_const (I := I) 1).add bt).divc 2
  have bN : Bdd N := ((bdd_const 5).mul bv).mul (by'.pow 3)
  have hN (s : I) : 0 ≤ N s := by
    have hv : 0 ≤ v s := by dsimp [v]; linarith [(h s).1]
    have hy := (h s).2.2.1
    dsimp [N]
    positivity
  have e (c d : ℝ) :
      (∫ s, (c+d*t s)^2 * N s ∂μ) =
        c^2 * x 0 + 2*c*d * x 1 + d^2 * ((x 0+3*x 2)/4) := by
    have eq : (fun s => (c+d*t s)^2 * N s) =
        (fun s => c^2 * N s + 2*c*d * (t s * N s) + d^2 * ((t s)^2 * N s)) := by
      funext s
      ring
    have ia := (bN.intg μ).const_mul (c^2)
    have ib := ((bt.mul bN).intg μ).const_mul (2*c*d)
    have ic := (((bt.pow 2).mul bN).intg μ).const_mul (d^2)
    have iab : Integrable (fun s => c^2 * N s + 2*c*d * (t s * N s)) μ := ia.add ib
    rw [eq, integral_add iab ic, integral_add ia ib, integral_const_mul,
      integral_const_mul, integral_const_mul, h0, h1, h2]
  have pos (c d : ℝ) : 0 ≤ c^2 * x 0 + 2*c*d * x 1 + d^2 * ((x 0+3*x 2)/4) := by
    rw [← e]
    exact integral_nonneg (fun s => mul_nonneg (sq_nonneg _) (hN s))
  have hp0 : 0 ≤ x 0 := by rw [← h0]; exact integral_nonneg hN
  have hp2 : 0 ≤ x 0+3*x 2 := by linarith [pos 0 1]
  refine ⟨hp2, ?_, ?_⟩
  · rcases hp0.eq_or_lt with hzero|hpos
    · have hh := pos (-(x 0+3*x 2+1)) (4*x 1)
      have hzero' := hzero.symm
      rw [hzero'] at hh ⊢
      rw [hzero'] at hp2
      linarith only [hh, mul_nonneg hp2 (sq_nonneg (x 1)), sq_nonneg (x 1)]
    · apply le_of_mul_le_mul_left _ hpos
      linarith [pos (-(x 1)) (x 0)]
  · have lower (s : I) :
        (1/2 + (-1/2) * t s)^2 * N s ≤ 5*(12/25)^2 * (v s*w s) := by
      obtain ⟨hl, hr, hy, hyw, hc⟩ := h s
      have hv : 0 ≤ v s := by dsimp [v]; linarith
      have hv' : 0 ≤ 1 - v s := by dsimp [v]; linarith
      have hle : y s ≤ w s := by rw [hyw]; exact le_add_of_nonneg_right (by positivity)
      have hh := (mul_le_mul_of_nonneg_left hle hv').trans hc
      have hs := pow_le_pow_left₀ (mul_nonneg hv' hy) hh 2
      rw [show (1/2 + (-1/2) * t s) = 1 - v s by dsimp [v]; ring]
      calc
        _ = 5 * v s * (((1-v s)*y s)^2 * y s) := by dsimp [N]; ring
        _ ≤ 5 * v s * ((12/25)^2 * w s) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hs hle hy (sq_nonneg _)) (by positivity)
        _ = _ := by ring
    have hle := integral_mono
      ((((bdd_const (I := I) (1/2)).add ((bdd_const (-1/2)).mul bt)).pow 2 |>.mul bN).intg μ)
      (((bv.mul bw).intg μ).const_mul (5*(12/25)^2)) lower
    rw [e, integral_const_mul, hw] at hle
    linarith

end SourceMom

open MeasureTheory
namespace SourceMom

theorem last {I : Type} [MeasurableSpace I] (μ : MeasureTheory.Measure I)
    [MeasureTheory.IsProbabilityMeasure μ] (t N : I → ℝ) (x : Fin 3 → ℝ)
    (bt : Bdd t) (bn : Bdd N) (h0 : (∫ s, N s ∂μ) = x 0)
    (h1 : (∫ s, t s*N s ∂μ) = x 1)
    (h2 : (∫ s, (t s)^2*N s ∂μ) = (x 0+3*x 2)/4) (p : Fin 3 → ℝ) :
    (∫ s, N s*(p 0+2*p 1*t s+p 2*(4*(t s)^2-1)) ∂μ) =
      p 0*x 0+2*p 1*x 1+3*p 2*x 2 := by
  have i0 := (bn.intg μ).const_mul (p 0 - p 2)
  have i1 := ((bt.mul bn).intg μ).const_mul (2 * p 1)
  have i2 := (((bt.pow 2).mul bn).intg μ).const_mul (4 * p 2)
  have he : (fun s => N s*(p 0+2*p 1*t s+p 2*(4*(t s)^2-1))) =
      (fun s => (p 0 - p 2)*N s + 2*p 1*(t s*N s) + 4*p 2*((t s)^2*N s)) := by
    funext s
    ring
  have i01 : Integrable (fun s => (p 0 - p 2)*N s + 2*p 1*(t s*N s)) μ := i0.add i1
  rw [he, integral_add i01 i2, integral_add i0 i1,
    integral_const_mul, integral_const_mul, integral_const_mul, h0, h1, h2]
  ring

end SourceMom

open SourceMom in
theorem Conjectures.Tfc.Q4CandidateSourceMoments : (by
  classical
  exact
    ∀ (I : Type) [MeasurableSpace I] (μ : MeasureTheory.Measure I) [MeasureTheory.IsProbabilityMeasure μ]
       (t w y : I → ℝ) (x : Fin 3 → ℝ),
      let v := fun s => (1+t s)/2
      let N := fun s => 5*v s*(y s)^3
      let a := ∫ s, v s*(y s)^4 ∂μ
      (∀ f ∈ ({t,w,y} : Set (I → ℝ)), Measurable f ∧ ∃ M : ℝ, ∀ s, |f s| ≤ M) →
      (∀ s, -1 ≤ t s ∧ t s ≤ 1 ∧ 0 ≤ y s ∧ w s = y s+(v s)^4*(y s)^5 ∧
        (1-v s)*w s ≤ 12/25) →
      (∫ s, N s ∂μ) = x 0 → (∫ s, t s*N s ∂μ) = x 1 →
      (∫ s, (t s)^2*N s ∂μ) = (x 0+3*x 2)/4 →
      (∫ s, v s*w s ∂μ) = x 0/2+x 1/4 →
      (∫ s, (v s)^5*(y s)^8 ∂μ) = 2*a/7 →
      a ≤ 41827/1000000 →
      (∫ s, (N s)^2 ∂μ) ≤ (63/20)*(45*a/7) ∧
      0 ≤ x 0+3*x 2 ∧ 4*(x 1)^2 ≤ x 0*(x 0+3*x 2) ∧
      (x 0/5)^3 ≤ (x 0/2+x 1/4)*(41827/1000000)^2 ∧
      (5*x 0-8*x 1+3*x 2)/16 ≤ 5*(12/25)^2*(x 0/2+x 1/4) ∧
      ∀ p : Fin 3 → ℝ, |p 0*x 0+2*p 1*x 1+3*p 2*x 2|^4 ≤
        625*(41827/1000000)^3 *
          (∫ s, v s*(p 0+2*p 1*t s+p 2*(4*(t s)^2-1))^4 ∂μ)) := by
  classical
  intro I m μ hm t w y x v N a hb h h0 h1 h2 hw h8 ha
  have bt : Bdd t := hb t (by simp)
  have bw : Bdd w := hb w (by simp)
  have by' : Bdd y := hb y (by simp)
  have bv : Bdd v := ((bdd_const 1).add bt).divc 2
  have bn : Bdd N := ((bdd_const 5).mul bv).mul (by'.pow 3)
  have hv (s : I) : 0 ≤ v s := by unfold v; linarith [(h s).1]
  have hu (s : I) : v s ≤ 1 := by unfold v; linarith [(h s).2.1]
  have hy (s : I) : 0 ≤ y s := (h s).2.2.1
  have hA : 0 ≤ a := integral_nonneg fun s => mul_nonneg (hv s) (by positivity)
  obtain ⟨hfirst, hsecond, hbound⟩ := SourceMom.matrix μ t w y x bt bw by' h h0 h1 h2 hw
  refine ⟨?_, hfirst, hsecond, ?_, hbound, ?_⟩
  · have fI := ((bv.pow 5).mul (by'.pow 8)).intg μ
    have gI := (bv.mul (by'.pow 4)).intg μ
    have fi := fI.const_mul (47/50 : ℝ)
    have gi := gI.const_mul (541/1000 : ℝ)
    have he := integral_mono ((bn.pow 2).intg μ) ((fi.add gi).const_mul 25)
      (fun s => point (v s) (w s) (y s) (hv s) (hu s) (hy s) (h s).2.2.2.1 (h s).2.2.2.2)
    simp only [Pi.add_apply, integral_const_mul, integral_add fi gi, h8] at he
    change (∫ s, N s ^ 2 ∂μ) ≤ 25 * (47/50 * (2*a/7) + 541/1000 * a) at he
    linarith
  · have E : x 0 / 5 = ∫ s, v s * y s ^ 3 ∂μ := by
      have e (s : I) : N s = 5 * (v s * y s ^ 3) := mul_assoc ..
      simp_rw [← h0, e, integral_const_mul]
      ring
    have le : (∫ s, v s * y s ∂μ) ≤ (∫ s, v s * w s ∂μ) := by
      refine integral_mono ((bv.mul by').intg μ) ((bv.mul bw).intg μ) fun s => ?_
      apply mul_le_mul_of_nonneg_left _ (hv s)
      rw [(h s).2.2.2.1]
      exact le_add_of_nonneg_right (mul_nonneg (pow_nonneg (hv s) _) (pow_nonneg (hy s) _))
    have np : 0 ≤ (∫ s, v s * y s ∂μ) := integral_nonneg fun s => mul_nonneg (hv s) (hy s)
    rw [E, ← hw]
    exact (holder3 μ v y hv hy bv by').trans
      (mul_le_mul le (pow_le_pow_left₀ hA ha 2) (sq_nonneg _) (np.trans le))
  · intro p
    let u := fun s => p 0 + 2*p 1*t s + p 2*(4*(t s)^2-1)
    have bu : Bdd u := ((bdd_const (p 0)).add ((bdd_const (2*p 1)).mul bt)).add
      ((bdd_const (p 2)).mul (((bdd_const 4).mul (bt.pow 2)).sub (bdd_const 1)))
    have e : p 0*x 0+2*p 1*x 1+3*p 2*x 2 = 5*(∫ s, v s*y s^3*u s ∂μ) := by
      rw [← SourceMom.last μ t N x bt bn h0 h1 h2 p, ← integral_const_mul]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun s => by unfold u N; ring
    rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5), mul_pow]
    have np : 0 ≤ ∫ s, v s*(u s)^4 ∂μ := integral_nonneg fun s => mul_nonneg (hv s) (by positivity)
    have H := (holder4 μ v y u hv hy bv by' bu).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hA ha 3) np)
    rw [show (5 : ℝ)^4 = 625 by norm_num, mul_assoc]
    exact mul_le_mul_of_nonneg_left H (by norm_num)
