import Conjectures.TriangleLogSaving.SF9.Profile

noncomputable section
open MeasureTheory Finset
namespace SquareWindow

def A (D : ℕ) (d : ℕ) : ℂ :=
  if D < d then (muR d:ℂ) / (d:ℂ) else 0

def poly (D N : ℕ) (u : ℝ) :=
  ∑ d ∈ Icc 1 N, A D d * ((d:ℂ) ^ (-(u:ℂ) * Complex.I))

def stretch (D N : ℕ) (v x : ℝ) := big D N (x*(1+v)) - big D N x

lemma mellin_finset {ι : Type} (S : Finset ι) (f : ι → ℝ → ℂ) (s : ℂ)
    (hf : ∀ i ∈ S, MellinConvergent (f i) s) :
    HasMellin (fun x => ∑ i ∈ S, f i x) s (∑ i ∈ S, mellin (f i) s) := by
  unfold HasMellin MellinConvergent mellin
  simp only [Finset.smul_sum]
  exact ⟨integrable_finsetSum S hf,integral_finsetSum S hf⟩

lemma dilate {a : ℝ} (ha : 0 < a) {s : ℂ} {f : ℝ → ℂ} {z : ℂ} (h : HasMellin f (-s) z) :
    HasMellin (fun x => f (x*a)) (-s) ((a:ℂ)^s * z) := by
  refine ⟨?_,by rw [mellin_comp_mul_right f _ ha,neg_neg,h.2,smul_eq_mul]⟩
  simp_rw [mul_comm _ a]
  exact (MellinConvergent.comp_mul_left ha).mpr h.1

lemma power_line {d : ℕ} (hd : 0 < d) (t : ℝ) :
    Complex.ofReal (1/(d:ℝ)^2) ^ line t =
    (1/(d:ℂ)) * (d:ℂ) ^ (-((2*t:ℝ):ℂ) * Complex.I) := by
  have hbase : 1 / (d:ℝ)^2 = (d:ℝ) ^ (-(2:ℝ)) := by
    rw [Real.rpow_neg (by positivity), Real.rpow_two, one_div]
  rw [hbase, ← Complex.cpow_mul_ofReal_nonneg (by positivity : (0:ℝ) ≤ d)]
  rw [show Complex.ofReal (-(2:ℝ)) * line t = -(1:ℂ) + -((2*t:ℝ):ℂ)*Complex.I by
    unfold line;push_cast;ring, Complex.cpow_add _ _ (by exact_mod_cast hd.ne' : Complex.ofReal (d:ℝ) ≠ 0), Complex.cpow_neg,
    Complex.cpow_one,one_div,Complex.ofReal_natCast]

lemma poly_alt (D N : ℕ) (u : ℝ) :
    poly D N u = ∑ d ∈ Ioc D N, (muR d:ℂ)/(d:ℂ) * (d:ℂ) ^ (-(u:ℂ) * Complex.I) := by
  have ht : {d ∈ Icc 1 N | D < d} = Ioc D N := by
    ext
    simp only [mem_filter,mem_Icc,mem_Ioc]
    omega
  unfold poly A
  simp only [ite_mul,zero_mul,← sum_filter,ht]

lemma single_mellin (t : ℝ) {d : ℕ} (hd : 0 < d) :
    HasMellin (fun x => (muR d:ℂ)*saw (x/(d:ℝ)^2)) (-(line t))
      (((muR d:ℂ)/(d:ℂ) * (d:ℂ) ^ (-((2*t:ℝ):ℂ)*Complex.I)) *
        (riemannZeta (line t)/line t)) := by
  have hs := hasMellin_saw (s := line t) (by rw [line_re]; norm_num) (by rw [line_re]; norm_num)
  have hdil := dilate (by positivity : 0 < 1/(d:ℝ)^2) hs
  have hh := hasMellin_const_smul hdil.1 (muR d:ℂ)
  rw [hdil.2,power_line hd] at hh
  simp only [smul_eq_mul,← mul_div_assoc,mul_one] at hh
  convert hh using 1
  ring

lemma big_mellin (D N : ℕ) (t : ℝ) :
    HasMellin (big D N) (-(line t)) (poly D N (2*t) * (riemannZeta (line t)/line t)) := by
  let F (d : ℕ) (x : ℝ) := (muR d:ℂ)*saw (x/(d:ℝ)^2)
  have hd {d : ℕ} (h : d ∈ Ioc D N) := (Nat.zero_le D).trans_lt (mem_Ioc.mp h).1
  have hb := mellin_finset (Ioc D N) F (-(line t)) (fun _ h => (single_mellin t (hd h)).1)
  refine ⟨hb.1, hb.2.trans ?_⟩
  rw [poly_alt,sum_mul]
  exact sum_congr rfl (fun _ h => (single_mellin t (hd h)).2)

lemma spec_stretch {v : ℝ} (hv : 0 ≤ v) (D N : ℕ) (t : ℝ) :
    spec (stretch D N v) t = ((((1+v:ℝ):ℂ)^line t - 1) / line t) *
      riemannZeta (line t) * poly D N (2*t) := by
  have h := big_mellin D N t
  have hd := dilate (by positivity : 0 < 1+v) h
  unfold spec stretch
  rw [(hasMellin_sub hd.1 h.1).2,hd.2,h.2]
  ring


lemma saw_small {x : ℝ} (hx : 0 < x) : ‖saw x‖ ≤ x := by
  unfold saw
  rw [norm_neg,Complex.norm_real, Real.norm_eq_abs,abs_of_nonneg (Int.fract_nonneg x)]
  unfold Int.fract
  exact sub_le_self _ (by exact_mod_cast (Int.floor_nonneg.mpr hx.le))

lemma big_small (D N : ℕ) {x : ℝ} (hx : 0 < x) : ‖big D N x‖ ≤ N*x := by
  unfold big
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _d ∈ Ioc D N, x := by
      apply sum_le_sum
      intro d hd
      have hd' := (Nat.zero_le D).trans_lt (mem_Ioc.mp hd).1
      have hd₁ : (1:ℝ) ≤ d := by exact_mod_cast hd'
      rw [norm_mul,Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (muAbs d)).trans
        ((saw_small (by positivity)).trans (div_le_self hx.le (one_le_pow₀ hd₁)))
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,Nat.card_Ioc]
      gcongr
      exact Nat.sub_le _ _

lemma stretch_reg (D N : ℕ) {v : ℝ} (hv : 0 ≤ v) : Regular (stretch D N v) := by
  refine ⟨((big_meas D N).comp (measurable_id.mul_const (1+v))).sub (big_meas D N),
    (N:ℝ)*(2+v),by positivity,?_⟩
  intro x hx
  unfold stretch
  constructor
  · apply (norm_sub_le _ _).trans
    apply (add_le_add (big_norm _ _ _) (big_norm _ _ _)).trans
    nlinarith [Nat.cast_nonneg (α:=ℝ) N]
  · apply (norm_sub_le _ _).trans
    apply (add_le_add (big_small _ _ (by positivity)) (big_small _ _ hx)).trans
    exact le_of_eq (by ring)

lemma line_ne (t : ℝ) : line t ≠ 0 := by
  intro h
  have hh := line_re t
  rw [h,Complex.zero_re] at hh
  norm_num at hh

end SquareWindow
end
