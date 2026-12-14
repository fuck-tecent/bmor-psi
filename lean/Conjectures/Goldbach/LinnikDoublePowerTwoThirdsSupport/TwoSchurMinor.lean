import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoDetectDefs
import Conjectures.Goldbach.LinnikK3GrhOutsideL2Mass.BadMinorArc
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoMinorKernel

/- TwoSchurCircle -/
section

/-! Transfer the Fejér row estimate of kronos-00,
LinnikK3GrhOutsideL2Mass.BadMinorArc, to a real fundamental interval
and a detector with an arbitrary finite spectrum. -/
namespace Lin2.Schur
open Finset MeasureTheory LinnikK3Outside.SteppedVariance
open LinnikK3Outside.BadMinorArc (T boxKernel boxRowReal boxSymbol dirichletBlock)
noncomputable section
variable {N : ℕ} {A : Set ℝ}

theorem phase_eq (r : ℤ) (x : ℝ) : fourier r (x : T) = phase ((r:ℝ)*x) := by
  rw [phase, fourier_coe_apply, Complex.ofReal_one, div_one]
  congr 1
  push_cast
  ring

def sym (P : Detector N A) (r : ℤ) : ℂ :=
  if r ∈ P.freq then P.coeff r else 0

def circ (P : Detector N A) (x : T) : ℝ :=
  (∑ h ∈ P.freq, P.coeff h * fourier h x).re

theorem circ_cont (P : Detector N A) : Continuous (circ P) := by
  exact Complex.continuous_re.comp (continuous_finsetSum _ fun i _ =>
    continuous_const.mul (fourier i).continuous)

theorem circ_coe (P : Detector N A) (x : ℝ) : circ P (x : T) = P.val x := by
  rw [circ]
  simp_rw [phase_eq, ← P.expansion]
  rfl

theorem val_cont (P : Detector N A) : Continuous P.val := by
  rw [show P.val = fun x : ℝ => circ P ↑x by ext x; exact (circ_coe P x).symm]
  exact (circ_cont P).comp (by fun_prop)

theorem sym_eq (P : Detector N A) : boxSymbol (circ P) = sym P := by
  unfold boxSymbol
  apply fourierCoeff_eq_of_hasSum
  intro y
  induction y using QuotientAddGroup.induction_on with
  | _ x =>
    change HasSum (fun i : ℤ => fourier i (x : T) • sym P i) (circ P (x : T) : ℂ)
    have hh : (circ P (x : T) : ℂ) =
        ∑ i ∈ P.freq, fourier i (x : T) • sym P i := by
      rw [circ_coe, P.expansion]
      apply sum_congr rfl
      intro i hi
      rw [smul_eq_mul, phase_eq, sym, ite_eq_left hi, mul_comm]
    rw [hh]
    exact hasSum_sum_of_ne_finset_zero fun i hi => by rw [sym, ite_eq_right hi, smul_zero]

theorem dirichlet_eq (Z : ℕ) (r : ℤ) (x : ℝ) :
    ‖dirichletBlock Z (r • (x:T))‖ = ‖B Z ((r.natAbs:ℝ)*x)‖ := by
  have h : dirichletBlock Z (r • (x:T)) = B Z ((r:ℝ)*x) := by
    rw [dirichletBlock, B_eq_sum, ← AddCircle.coe_zsmul, zsmul_eq_mul]
    exact sum_congr rfl fun j _ => by rw [phase_eq, Int.cast_natCast]
  rw [h]
  rw [← Int.cast_natCast (R := ℝ)]
  rcases le_total 0 r with hr | hr
  · rw [show (r.natAbs:ℤ) = r by omega]
  · rw [show (r.natAbs:ℤ) = -r by omega, Int.cast_neg, neg_mul, norm_B_neg]

def kernel (M Z : ℕ) (x y : ℝ) : ℝ := boxKernel M Z (x : T) (y : T)

theorem kernel_cont (M Z : ℕ) : Continuous (Function.uncurry (kernel M Z)) := by
  let co : ℝ → T := fun x => ↑x
  have hc : Continuous co := by unfold co; fun_prop
  change Continuous (Function.uncurry (boxKernel M Z) ∘
    (fun p : ℝ × ℝ => (co p.1, co p.2)))
  apply (LinnikK3Outside.BadMinorArc.boxKernel_continuous M Z).comp
  exact (hc.comp continuous_fst).prodMk (hc.comp continuous_snd)

theorem kernel_nn (M Z : ℕ) (x y : ℝ) : 0 ≤ kernel M Z x y :=
  LinnikK3Outside.BadMinorArc.boxKernel_nonneg _ _ _ _

theorem kernel_symm (M Z : ℕ) (x y : ℝ) : kernel M Z x y = kernel M Z y x :=
  LinnikK3Outside.BadMinorArc.boxKernel_symmetric _ _ _ _

def row (M Z : ℕ) (P : Detector N A) (x : ℝ) : ℝ :=
  ∫ y in line, kernel M Z x y * P.val y

theorem row_eq (M Z : ℕ) (P : Detector N A) (x : ℝ) :
    row M Z P x = boxRowReal M Z (circ P) (x : T) := by
  rw [row, boxRowReal, AddCircle.integral_haarAddCircle, inv_one, one_smul,
    ← UnitAddCircle.integral_preimage 0, zero_add]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y => by dsimp only; rw [circ_coe, kernel]

def modes (M : ℕ) : Finset ℤ := (LinnikK3Outside.BadMinorArc.band (2*M)).erase 0

theorem row_bound {M : ℕ} (hM : 0 < M) (Z : ℕ) (P : Detector N A) (x : ℝ) :
    row M Z P x ≤ (Z : ℝ)^2 * ‖P.coeff 0‖ +
      ∑ p ∈ Ico Z (2*Z), ∑ r ∈ modes M,
        ‖sym P (r*(p:ℤ))‖ * ‖B Z ((r.natAbs:ℝ)*x)‖ := by
  have h := LinnikK3Outside.BadMinorArc.rowDeviation M Z hM (circ P) (circ_cont P) (x : T)
  rw [← row_eq] at h
  simp_rw [sym_eq, dirichlet_eq] at h
  have hz : ‖(Z:ℂ)^2 * sym P 0‖ = (Z:ℝ)^2 * ‖P.coeff 0‖ := by
    rw [norm_mul, norm_pow, Complex.norm_natCast, sym, ite_eq_left P.zero_mem]
  rw [← hz, add_comm]
  exact (Complex.re_le_norm (row M Z P x : ℂ)).trans
    ((norm_le_norm_sub_add _ _).trans (add_le_add_left h _))

end
end Lin2.Schur

end

/- TwoSchurRow -/
section

/-! Integrating a Schur row against the input signal directly.
Each nonzero frequency is charged once per possible positive divisor. -/
namespace Lin2.Schur
open Finset MeasureTheory LinnikK3Outside.SteppedVariance
noncomputable section

variable {N M Z : ℕ} {A : Set ℝ}

theorem int_on {E : Type} [NormedAddCommGroup E] {g : ℝ → E}
    (ha : A ⊆ line) (hg : Continuous g) : IntegrableOn g A := by
  exact (hg.integrableOn_Icc (a := 0) (b := 1)).mono_set (ha.trans Set.Ioc_subset_Icc_self)

theorem int_pair {E : Type} [NormedAddCommGroup E] {g : ℝ × ℝ → E}
    {C : Set ℝ} (ha : A ⊆ line) (hc : C ⊆ line) (hg : Continuous g) :
    Integrable g ((volume.restrict A).prod (volume.restrict C)) := by
  rw [Measure.prod_restrict]
  apply (hg.integrableOn_Icc (a := (0,0)) (b := (1,1))).mono_set
  intro p hp
  obtain ⟨a,b⟩ := ha hp.1
  obtain ⟨c,d⟩ := hc hp.2
  exact ⟨⟨a.le,c.le⟩,⟨b,d⟩⟩

theorem row_integrable (ha : A ⊆ line) (M Z : ℕ) (P : Detector N A)
    {f : ℝ → ℂ} (hf : Continuous f) :
    IntegrableOn (fun x => ‖f x‖ ^ 2 * row M Z P x) A := by
  have hg : Continuous (fun p : ℝ × ℝ => ‖f p.1‖ ^ 2 * (kernel M Z p.1 p.2 * P.val p.2)) :=
    ((hf.comp continuous_fst).norm.pow 2).mul
      ((kernel_cont M Z).mul ((val_cont P).comp continuous_snd))
  have h := (int_pair ha (Set.Subset.refl line) hg).integral_prod_left
  simp only [integral_const_mul] at h
  exact h

theorem count_pairs (hZ : 0 < Z) (M : ℕ) (h : ℤ) :
    (((Ico Z (2*Z)) ×ˢ modes M).filter (fun i => h = i.2 * (i.1:ℤ))).card ≤
      h.natAbs.divisors.card := by
  apply card_le_card_of_injOn Prod.fst
  · rintro ⟨p,r⟩ hi
    obtain ⟨hpr,he⟩ := mem_filter.mp hi
    obtain ⟨hp,hr⟩ := mem_product.mp hpr
    change h = r * (p:ℤ) at he
    have hpl : 0 < p := hZ.trans_le (mem_Ico.mp hp).1
    have hrn : r ≠ 0 := (mem_erase.mp hr).1
    have hn : (p:ℤ) ≠ 0 := by omega
    change p ∈ h.natAbs.divisors
    rw [Nat.mem_divisors]
    constructor
    · rw [he, Int.natAbs_mul, Int.natAbs_natCast]
      exact dvd_mul_left p r.natAbs
    · rw [he]
      exact Int.natAbs_ne_zero.mpr (mul_ne_zero hrn hn)
  · rintro ⟨p,r⟩ hi ⟨q,s⟩ hj h
    change p = q at h
    subst q
    have hp : 0 < p := hZ.trans_le (mem_Ico.mp (mem_product.mp (mem_filter.mp hi).1).1).1
    have hr : r * (p:ℤ) = s * (p:ℤ) := (mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2
    exact Prod.ext rfl (mul_right_cancel₀ (by omega : (p:ℤ) ≠ 0) hr)

theorem sym_total (hZ : 0 < Z) (M : ℕ) (P : Detector N A) :
    (∑ p ∈ Ico Z (2*Z), ∑ r ∈ modes M, ‖sym P (r*(p:ℤ))‖) ≤
      ∑ h ∈ P.freq, (h.natAbs.divisors.card:ℝ) * ‖P.coeff h‖ := by
  have hh (q : ℤ) : ‖sym P q‖ =
      ∑ h ∈ P.freq, if h = q then ‖P.coeff h‖ else 0 := by
    rw [sum_ite_eq']
    unfold sym
    split <;> simp
  simp_rw [hh]
  rw [← sum_product', sum_comm]
  refine sum_le_sum fun h _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast count_pairs hZ M h) (norm_nonneg _)

theorem row_charge (hM : 0 < M) (hZ : 0 < Z)
    (hA : MeasurableSet A) (ha : A ⊆ line) (P : Detector N A)
    {f : ℝ → ℂ} (hf : Continuous f) {K : ℝ}
    (h0 : (∫ x in A, ‖f x‖ ^ 2) ≤ K)
    (h1 : ∀ r : ℕ, 0 < r → r*Z ≤ N →
      (∫ x in A, ‖f x‖ ^ 2 * ‖B Z ((r:ℝ)*x)‖) ≤ K) :
    (∫ x in A, ‖f x‖ ^ 2 * row M Z P x) ≤ K * P.cost Z := by
  have hK : 0 ≤ K := (integral_nonneg fun x => sq_nonneg ‖f x‖).trans h0
  let I := Ico Z (2*Z)
  let J := modes M
  let c := (Z:ℝ)^2 * ‖P.coeff 0‖
  let g := fun (p : ℕ) (r : ℤ) (x : ℝ) =>
    (‖f x‖ ^ 2 * ‖B Z ((r.natAbs:ℝ)*x)‖) * ‖sym P (r*(p:ℤ))‖
  have ig (p : ℕ) (r : ℤ) : IntegrableOn (g p r) A := by
    apply int_on ha
    exact ((hf.norm.pow 2).mul ((continuous_B Z).comp
      (continuous_const.mul continuous_id')).norm).mul continuous_const
  have i0 : IntegrableOn (fun x => ‖f x‖ ^ 2 * c) A :=
    int_on ha ((hf.norm.pow 2).mul continuous_const)
  have i1 (p : ℕ) : IntegrableOn (fun x => ∑ r ∈ J, g p r x) A :=
    integrable_finsetSum _ fun r _ => ig p r
  have hstep (p : ℕ) (hp : p ∈ I) (r : ℤ) (hr : r ∈ J) :
      (∫ x in A, g p r x) ≤ K * ‖sym P (r*(p:ℤ))‖ := by
    dsimp [g]
    rw [integral_mul_const]
    by_cases h : r * (p:ℤ) ∈ P.freq
    · have hn : r * (p:ℤ) ∈ P.freq := h
      have hs := P.small _ hn
      rw [Int.natAbs_mul, Int.natAbs_natCast] at hs
      have hl := (Nat.mul_le_mul_left r.natAbs (mem_Ico.mp hp).1).trans hs
      exact mul_le_mul_of_nonneg_right (h1 _ (Int.natAbs_pos.mpr (mem_erase.mp hr).1) hl)
        (norm_nonneg _)
    · rw [sym, ite_eq_right h, norm_zero, mul_zero, mul_zero]
  calc
    _ ≤ ∫ x in A, (‖f x‖ ^ 2 * c + ∑ p ∈ I, ∑ r ∈ J, g p r x) := by
      refine setIntegral_mono_on (row_integrable ha M Z P hf)
        (i0.add (integrable_finsetSum I fun p _ => i1 p)) hA fun x _ => ?_
      apply (mul_le_mul_of_nonneg_left (row_bound hM Z P x) (sq_nonneg ‖f x‖)).trans_eq
      simp only [mul_add, mul_sum, I, J, g, c, mul_comm, mul_left_comm]
    _ ≤ K * c + ∑ p ∈ I, ∑ r ∈ J, K * ‖sym P (r*(p:ℤ))‖ := by
      rw [integral_add i0 (integrable_finsetSum I fun p _ => i1 p), integral_mul_const,
        integral_finsetSum I (fun p _ => i1 p)]
      refine add_le_add (mul_le_mul_of_nonneg_right h0 (by unfold c; positivity)) ?_
      refine sum_le_sum fun p hp => ?_
      rw [integral_finsetSum J (fun r _ => ig p r)]
      exact sum_le_sum (hstep p hp)
    _ ≤ K * P.cost Z := by
      simp only [← mul_sum, Detector.cost, mul_add, c]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sym_total hZ M P) hK)

end
end Lin2.Schur

end

/- TwoSchurMinor -/
section

/-! A single bound for all pairs of rational translates on the minor arcs.
Only the model integral over the entire minor region is translated. -/
namespace Lin2
open Finset Filter MeasureTheory LinnikK3Outside.SteppedVariance
noncomputable section
namespace Schur

private lemma phase_integer (r : ℕ) : phase r = 1 := by
  unfold phase
  convert Complex.exp_int_mul_two_pi_mul_I (r : ℤ) using 2
  push_cast
  ring

private lemma translated_periodic (N r Z : ℕ) (s : ℝ) : Function.Periodic
    (fun x : ℝ => ‖SΛ N x‖^2 * ‖B Z ((r:ℝ)*(x+s))‖) 1 := by
  intro x
  have h₁ : SΛ N (x+1) = SΛ N x := by
    simp only [SΛ, sharpSum, mul_add, mul_one, phase_add, phase_integer]
  have h₂ : B Z ((r:ℝ)*(x+1+s)) = B Z ((r:ℝ)*(x+s)) := by
    rw [show (r:ℝ)*(x+1+s) = (r:ℝ)*(x+s)+r by ring]
    simp only [B, phase_add, phase_integer, mul_one]
  simp only [h₁, h₂]

theorem kernel_translate {H : ℕ} (hH : 0 < H) (N r Z i : ℕ) (j : ℤ) :
    (∫ x in minor H N, ‖SΛ N (x+(i:ℝ)/H)‖^2 * ‖B Z ((r:ℝ)*(x+(j:ℝ)/H))‖) =
      ∫ x in minor H N, ‖SΛ N x‖^2 * ‖B Z ((r:ℝ)*(x+((j-i:ℤ):ℝ)/H))‖ := by
  rw [← minor_shift N hH (i:ℤ) (translated_periodic N r Z (((j-i:ℤ):ℝ)/H))]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [Int.cast_sub, Int.cast_natCast]
  rw [show x + (i:ℝ)/H + ((j:ℝ)-i)/H = x + (j:ℝ)/H by ring]

theorem translate_B_cont (r Z : ℕ) (s : ℝ) :
    Continuous (fun x : ℝ => ‖B Z ((r:ℝ)*(x+s))‖) :=
  ((continuous_B Z).comp (continuous_const.mul (continuous_id'.add continuous_const))).norm

private theorem kernel_cs {H N : ℕ} {D : ℝ} {A : Set ℝ} (hA : MeasurableSet A)
    (ha : A ⊆ minor H N) {f : ℝ → ℂ} (hf : Continuous f)
    (hs : ∀ x ∈ A, ‖f x‖ ≤ D * ∑ i ∈ range H, ‖SΛ N (x+(i:ℝ)/H)‖)
    (r Z : ℕ) (j : ℤ) :
    (∫ x in A, ‖f x‖ ^ 2 * ‖B Z ((r:ℝ)*(x+(j:ℝ)/H))‖) ≤
      D ^ 2 * H * ∑ i ∈ range H,
        ∫ x in minor H N, ‖SΛ N (x+(i:ℝ)/H)‖^2 * ‖B Z ((r:ℝ)*(x+(j:ℝ)/H))‖ := by
  let b (x : ℝ) := ‖B Z ((r:ℝ)*(x+(j:ℝ)/H))‖
  let g (i : ℕ) (x : ℝ) := ‖SΛ N (x+(i:ℝ)/H)‖
  have hS : Continuous (SΛ N) := continuous_sharpSum _ _
  have hb : Continuous b := translate_B_cont r Z _
  have hg (i : ℕ) : Continuous (g i) := (hS.comp (continuous_id'.add continuous_const)).norm
  have hi (i : ℕ) : IntegrableOn (fun x => g i x ^ 2 * b x) (minor H N) :=
    int_on (minor_subset _ _) (((hg i).pow 2).mul hb)
  have hh (x : ℝ) (hx : x ∈ A) : ‖f x‖ ^ 2 * b x ≤
      D ^ 2 * H * ∑ i ∈ range H, g i x ^ 2 * b x := by
    have hcs : (∑ i ∈ range H, g i x)^2 ≤ (H:ℝ) * ∑ i ∈ range H, g i x ^ 2 := by
      simpa only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, card_range] using
        sum_mul_sq_le_sq_mul_sq (range H) (fun _ => (1:ℝ)) (fun i => g i x)
    have hs' : ‖f x‖ ≤ D * ∑ i ∈ range H, g i x := hs x hx
    have h := pow_le_pow_left₀ (norm_nonneg _) hs' 2
    rw [mul_pow] at h
    rw [← sum_mul, ← mul_assoc, mul_assoc (D^2)]
    exact mul_le_mul_of_nonneg_right (h.trans (mul_le_mul_of_nonneg_left hcs (sq_nonneg D)))
      (norm_nonneg _)
  have hsum : IntegrableOn (fun x => D^2*(H:ℝ)*∑ i ∈ range H, g i x ^ 2 * b x)
      (minor H N) := (integrable_finsetSum (range H) (fun i _ => hi i)).const_mul (D^2*(H:ℝ))
  refine (setIntegral_mono_on (int_on (ha.trans (minor_subset H N)) ((hf.norm.pow 2).mul hb))
    (hsum.mono_set ha) hA hh).trans ?_
  have hn : 0 ≤ᵐ[volume.restrict (minor H N)]
      (fun x => D^2*(H:ℝ)*∑ i ∈ range H, g i x ^ 2 * b x) :=
    ae_of_all _ fun x => mul_nonneg (by positivity)
      (sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (norm_nonneg _))
  refine (setIntegral_mono_set hsum hn (ae_of_all _ ha)).trans_eq ?_
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => hi i)]

end Schur

theorem shifted_kernel (H : ℕ) (hH : 0 < H) (D : ℝ) (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ {A : Set ℝ}, MeasurableSet A → A ⊆ minor H N →
      ∀ {f : ℝ → ℂ}, Continuous f →
      (∀ x ∈ A, ‖f x‖ ≤ D * ∑ i ∈ range H, ‖SΛ N (x+(i:ℝ)/H)‖) →
      ∀ r Z : ℕ, 0 < r → 0 < Z → r*Z ≤ N → ∀ j : ℤ,
      (∫ x in A, ‖f x‖^2 * ‖B Z ((r:ℝ)*(x+(j:ℝ)/H))‖) ≤
        C * ((N:ℝ) * logScale N ^ 6 + (Z:ℝ)*(N:ℝ)^(0.51:ℝ))
    := by
  obtain ⟨C,hC,hev⟩ := minor_kernel H hH
  refine ⟨(D+1)^2 * H^2 * C, by positivity, ?_⟩
  filter_upwards [hev] with N hN
  intro A hA ha f hf hs r Z hr hZ hz j
  refine (Schur.kernel_cs (D := D+1) hA ha hf (fun x hx =>
    (hs x hx).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))) r Z j).trans ?_
  let V := (N:ℝ) * logScale N ^ 6 + (Z:ℝ)*(N:ℝ)^(0.51:ℝ)
  calc
    _ ≤ (D+1)^2 * H * ∑ _i ∈ range H, C * V := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (by positivity)
      rw [Schur.kernel_translate hH]
      exact hN r Z hr hZ hz _
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; unfold V; ring

end
end Lin2

end
