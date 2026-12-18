import Mathlib
import Conjectures.TriangleLogSaving.F04a

-- The verified F04a gives the Dirichlet series and its Euler factorization.
-- We supply a compact majorant and remove the simple pole at one.

namespace EulerExtension

open Filter Topology

noncomputable section

private def f2 (p : ℕ) : ℝ := ((p:ℝ) / ((p:ℝ)-1))^2
private def H (a : ℕ) (p : Nat.Primes) (s : ℂ) : ℂ :=
  if (p:ℕ) ∣ a then (1+(p:ℂ)^(-s))⁻¹
  else 1 + (((f2 p - 1:ℝ):ℂ)*(p:ℂ)^(-s))/(1+(p:ℂ)^(-s))

private lemma pe (p : Nat.Primes) {s : ℂ} {δ : ℝ} (h : δ ≤ s.re) :
    ‖(p:ℂ)^(-s)‖ ≤ 1/((p:ℕ):ℝ)^δ := by
  have hp : 1 ≤ ((p:ℕ):ℝ) := by exact_mod_cast p.property.one_lt.le
  rw [Complex.norm_natCast_cpow_of_pos p.property.pos, Complex.neg_re,
    Real.rpow_neg (by linarith), ← one_div]
  exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by linarith) _)
    (Real.rpow_le_rpow_of_exponent_le hp h)

private lemma denom (p : Nat.Primes) {s : ℂ} {δ : ℝ} (hd : 0 < δ) (h : δ ≤ s.re) :
    0 < 1-1/(2:ℝ)^δ ∧ 1-1/(2:ℝ)^δ ≤ ‖1+(p:ℂ)^(-s)‖ := by
  have ha := pe p h
  have hb := ha.trans (one_div_le_one_div_of_le (by positivity : (0:ℝ)<2^δ)
    (Real.rpow_le_rpow (by norm_num) (by exact_mod_cast p.property.two_le) hd.le))
  have hc := norm_sub_le (1+(p:ℂ)^(-s)) ((p:ℂ)^(-s))
  rw [add_sub_cancel_right, norm_one] at hc
  exact ⟨sub_pos.mpr ((div_lt_one (by positivity)).mpr
    (Real.one_lt_rpow (by norm_num) hd)), by linarith⟩

private lemma hnz (p : Nat.Primes) {s : ℂ} (hs : 0 < s.re) : 1 + (p:ℂ)^(-s) ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (denom p hs (s:=s) le_rfl).1 (denom p hs le_rfl).2)

private lemma diffH (a : ℕ) (p : Nat.Primes) (s : ℂ) (hs : 0 < s.re) :
    DifferentiableAt ℂ (H a p) s := by
  have hp : (p:ℂ) ≠ 0 := by exact_mod_cast p.property.ne_zero
  have hh : DifferentiableAt ℂ (fun z : ℂ => (p:ℂ)^(-z)) s :=
    differentiableAt_id.neg.const_cpow (Or.inl hp)
  unfold H
  by_cases h : (p:ℕ) ∣ a
  · simp only [h, ite_true]
    exact (hh.const_add 1).inv (hnz p hs)
  · simp only [h, ite_false]
    exact ((hh.const_mul _).div (hh.const_add 1) (hnz p hs)).const_add 1
private lemma fb {x : ℝ} (hx : 2 ≤ x) : |(x/(x-1))^2-1| ≤ 8/x := by
  have h : 0 < x-1 := by linarith
  have he : 1 ≤ x/(x-1) := (one_le_div h).mpr (by linarith)
  rw [abs_of_nonneg (by nlinarith : 0 ≤ (x/(x-1))^2-1)]
  have hp : 0 < x := by linarith
  field_simp
  nlinarith [sq_nonneg (x-2)]

private lemma uniform (a : ℕ) (ha : 0 < a) (K : Set ℂ)
    (hc : IsCompact K) (hk : ∀ s ∈ K, 0 < s.re) :
    ∃ b : Nat.Primes → ℝ, Summable b ∧ ∀ p : Nat.Primes, ∀ s ∈ K, ‖H a p s - 1‖ ≤ b p := by
  rcases K.eq_empty_or_nonempty with rfl | h
  · exact ⟨0,summable_zero,by simp⟩
  obtain ⟨w,hw,hmin⟩ := hc.exists_isMinOn h Complex.continuous_re.continuousOn
  have hw0 := hk w hw
  let c := 1-1/(2:ℝ)^w.re
  have sm := ((Real.summable_one_div_nat_rpow.mpr (show 1 < w.re+1 by linarith)).mul_left
    (((a:ℝ)+8)/c)).subtype (fun n : ℕ => n.Prime)
  refine ⟨_,sm,?_⟩
  intro p s hs
  have hp : 0 < ((p:ℕ):ℝ) := by exact_mod_cast p.property.pos
  have h2 : 2 ≤ ((p:ℕ):ℝ) := by exact_mod_cast p.property.two_le
  have hw' : w.re ≤ s.re := hmin hs
  obtain ⟨hc0,hden⟩ := denom p hw0 hw'
  let z := (p:ℂ)^(-s)
  let b : ℝ := if (p:ℕ) ∣ a then -1 else f2 p-1
  have hb : |b| ≤ ((a:ℝ)+8)/((p:ℕ):ℝ) := by
    unfold b
    split
    · rename_i h
      have hpa : ((p:ℕ):ℝ) ≤ (a:ℝ) := by exact_mod_cast Nat.le_of_dvd ha h
      rw [abs_neg, abs_one]
      exact (one_le_div hp).mpr (by linarith)
    · exact (fb h2).trans (div_le_div_of_nonneg_right (by simp) hp.le)
  have he : H a p s - 1 = ((b:ℂ)*z)/(1+z) := by
    have hn : 1+z ≠ 0 := hnz p (hk s hs)
    dsimp only [H,b,z]
    split
    · push_cast
      unfold z at hn
      field_simp
      ring
    · ring
  change _ ≤ ((a:ℝ)+8)/c * (1/((p:ℕ):ℝ)^(w.re+1))
  rw [he, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ (((a:ℝ)+8)/((p:ℕ):ℝ) * (1/((p:ℕ):ℝ)^w.re))/c :=
      div_le_div₀ (by positivity) (mul_le_mul hb (pe p hw') (norm_nonneg _) (by positivity)) hc0 hden
    _ = _ := by rw [Real.rpow_add_one hp.ne']; ring
private lemma nonzero (a : ℕ) (h : Summable fun p : Nat.Primes => ‖H a p 1 - 1‖) :
    (∏' p : Nat.Primes, H a p 1) ≠ 0 := by
  have hp : ∀ p : Nat.Primes, H a p 1 ≠ 0 := by
    intro p
    have hd := hnz p (s := 1) (by norm_num)
    unfold H
    split
    · exact inv_ne_zero hd
    · rw [Complex.cpow_neg_one] at hd ⊢
      have hi : 0 < 1 + f2 p * ((p:ℕ):ℝ)⁻¹ := by
        unfold f2
        positivity
      have hu : (1:ℂ) + (f2 p:ℂ) * (p:ℂ)⁻¹ ≠ 0 := by
        simpa using (Complex.ofReal_ne_zero.mpr hi.ne')
      intro he
      apply hu
      calc
        _ = (1 + ((f2 p - 1:ℝ):ℂ) * (p:ℂ)⁻¹ / (1 + (p:ℂ)⁻¹)) *
            (1 + (p:ℂ)⁻¹) := by
              rw [add_mul, div_mul_cancel₀ _ hd, Complex.ofReal_sub, Complex.ofReal_one]
              ring
        _ = 0 := by rw [he, zero_mul]
  have hi : ∀ p : Nat.Primes, 1 + (H a p 1 - 1) ≠ 0 := by
    intro p
    simpa only [add_sub_cancel] using hp p
  simpa only [add_sub_cancel] using
    (tprod_one_add_ne_zero_of_summable (f := fun p => H a p 1 - 1) hi h)
private lemma analyticProd (f : Nat.Primes → ℂ → ℂ)
    (hd : ∀ p : Nat.Primes, ∀ z : ℂ, 0 < z.re → DifferentiableAt ℂ (f p) z)
    (hu : ∀ K : Set ℂ, IsCompact K → (∀ s ∈ K, 0 < s.re) →
      ∃ b : Nat.Primes → ℝ, Summable b ∧ ∀ p : Nat.Primes, ∀ s ∈ K, ‖f p s - 1‖ ≤ b p) :
    AnalyticAt ℂ (fun z : ℂ => ∏' p : Nat.Primes, f p z) 1 := by
  classical
  let U := {z : ℂ | 0 < z.re}
  have ho : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU : (1:ℂ) ∈ U := by simp [U]
  have hp : HasProdLocallyUniformlyOn f (fun z => ∏' p, f p z) U := by
    apply hasProdLocallyUniformlyOn_of_forall_compact ho
    intro K hsub hc
    obtain ⟨b, hb, hbound⟩ := hu K hc (fun z hz => hsub hz)
    have hcts : ∀ p, ContinuousOn (fun z => f p z - 1) K := fun p z hz =>
      ((hd p z (hsub hz)).continuousAt.sub continuousAt_const).continuousWithinAt
    simpa only [add_sub_cancel] using
      (Summable.hasProdUniformlyOn_one_add (f := fun p z => f p z - 1)
        hc hb (.of_forall hbound) hcts)
  have ht := hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp hp
  refine (ht.differentiableOn ?_ ho).analyticAt (ho.mem_nhds hU)
  exact .of_forall fun u => DifferentiableOn.fun_finsetProd
    (fun p _ z hz => (hd p z hz).differentiableWithinAt)

private lemma zetaAnalytic : AnalyticAt ℂ
    (Function.update (fun s : ℂ => (s-1)*riemannZeta s) 1 1) 1 := by
  classical
  apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
  · filter_upwards [self_mem_nhdsWithin] with s hs
    change s ≠ 1 at hs
    apply DifferentiableAt.congr_of_eventuallyEq
    · exact (differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hs)
    · filter_upwards [eventually_ne_nhds hs] with t ht using Function.update_of_ne ht ..
  · simpa only [continuousAt_update_same] using riemannZeta_residue_one
private def pert (a : ℕ) (s : ℂ) (p : Nat.Primes) :=
  if (p:ℕ) ∣ a then (0:ℂ) else ((f2 p-1:ℝ):ℂ) * (p:ℂ)^(-s) / (1+(p:ℂ)^(-s))

private lemma prod (a : ℕ) (ha : 0 < a) (s : ℂ)
    (hs : Summable fun p => ‖pert a s p‖) :
    (∏' p : Nat.Primes, H a p s) =
      (∏ p ∈ a.primeFactors, (1 + (p:ℂ)^(-s))⁻¹) *
      ∏' p : Nat.Primes, if (p:ℕ) ∣ a then (1:ℂ)
        else 1 + ((f2 p-1:ℝ):ℂ) * (p:ℂ)^(-s) / (1+(p:ℂ)^(-s)) := by
  let A := fun p : ℕ => if p ∈ a.primeFactors then (1 + (p:ℂ)^(-s))⁻¹ else 1
  have hp : HasProd (fun p : Nat.Primes => A p)
      (∏ p ∈ a.primeFactors, (1 + (p:ℂ)^(-s))⁻¹) := by
    have hh : HasProd A (∏ p ∈ a.primeFactors, A p) :=
      hasProd_prod_of_ne_finset_one fun p h => by simp only [A,h,ite_false]
    have hm : (∏ p ∈ a.primeFactors, A p) = ∏ p ∈ a.primeFactors, (1 + (p:ℂ)^(-s))⁻¹ :=
      Finset.prod_congr rfl fun p h => by simp only [A,h,ite_true]
    rw [hm] at hh
    change HasProd (A ∘ (Subtype.val : {p : ℕ // p ∈ {n | Nat.Prime n}} → ℕ)) _
    rw [hasProd_subtype_iff_mulIndicator]
    apply hh.congr_fun
    intro p
    by_cases h : p.Prime
    · simp [Set.mulIndicator,h]
    · simp [Set.mulIndicator,A,h,Nat.mem_primeFactors]
  have hz := (multipliable_one_add_of_summable hs).hasProd
  have he (p : Nat.Primes) : 1 + pert a s p =
      if (p:ℕ) ∣ a then (1:ℂ)
      else 1 + ((f2 p-1:ℝ):ℂ) * (p:ℂ)^(-s) / (1+(p:ℂ)^(-s)) := by
    unfold pert
    split <;> simp
  simp_rw [← he]
  apply HasProd.tprod_eq
  apply (hp.mul hz).congr_fun
  intro p
  have hmem : (p:ℕ) ∈ a.primeFactors ↔ (p:ℕ) ∣ a :=
    ⟨fun h => (Nat.mem_primeFactors.mp h).2.1, fun h => Nat.mem_primeFactors.mpr ⟨p.property,h,ha.ne'⟩⟩
  by_cases h : (p:ℕ) ∣ a <;>
    simp only [A, H,pert, hmem,h,ite_true,ite_false,add_zero,mul_one,one_mul]
private lemma zeta2 {z : ℂ} (hz : 1 ≤ z.re) : riemannZeta (2*z) ≠ 0 := by
  apply riemannZeta_ne_zero_of_one_lt_re
  rw [two_mul, Complex.add_re]
  linarith

private lemma denomAnalytic : AnalyticAt ℂ (fun z : ℂ => riemannZeta (2*z)) 1 := by
  have hd : DifferentiableOn ℂ riemannZeta {z : ℂ | z ≠ 1} :=
    fun _ hs => (differentiableAt_riemannZeta hs).differentiableWithinAt
  have h : AnalyticAt ℂ (fun z : ℂ => 2*z) 1 := analyticAt_const.mul analyticAt_id
  exact (hd.analyticAt (isOpen_ne_fun continuous_id continuous_const |>.mem_nhds
    (show (2:ℂ)*1 ≠ 1 by norm_num))).comp h

private def value (a : ℕ) (s : ℂ) :=
  Function.update (fun z : ℂ => (z-1)*riemannZeta z) 1 1 s *
    (∏' p : Nat.Primes, H a p s) / riemannZeta (2*s)

private lemma atOne (a : ℕ) (ha : 0 < a) :
    AnalyticAt ℂ (value a) 1 ∧ value a 1 = (∏' p : Nat.Primes, H a p 1) / riemannZeta 2 ∧
      value a 1 ≠ 0 := by
  have hz := zeta2 (z:=1) (by simp)
  have he : value a 1 = (∏' p : Nat.Primes, H a p 1) / riemannZeta 2 := by
    simp only [value, Function.update_self, mul_one, one_mul]
  refine ⟨(zetaAnalytic.mul (analyticProd _ (diffH a) (uniform a ha))).div denomAnalytic hz,he,?_⟩
  obtain ⟨b,hb,h⟩ := uniform a ha {1} isCompact_singleton (by simp)
  have hh := nonzero a (hb.of_nonneg_of_le (fun _ => norm_nonneg _) fun p => h p 1 rfl)
  rw [he]
  rw [mul_one] at hz
  exact div_ne_zero hh hz
end
end EulerExtension

theorem Conjectures.TriangleLogSaving.F04aV2 : (∀ (a : ℕ), 0 < a →
  let f2 : ℕ → ℝ := fun p => ((p : ℝ) / ((p : ℝ) - 1)) ^ 2
  let va : ℕ → ℝ := fun q =>
    if q = 0 then 0
    else (if Squarefree q then 1 else 0) *
      ((q : ℝ) / (Nat.totient q : ℝ)) ^ 2 *
      (if Nat.Coprime q a then 1 else 0)
  let H : Nat.Primes → ℂ → ℂ := fun p s =>
    if (p:ℕ) ∣ a then (1+(p:ℂ)^(-s))⁻¹
    else 1 + (((f2 (p:ℕ) - 1 : ℝ) : ℂ) * (p:ℂ)^(-s)) / (1+(p:ℂ)^(-s))
  let term := fun (s : ℂ) (n : ℕ) => (va (n+1):ℂ) * ((n+1:ℕ):ℂ)^(-s)
  (∀ K : Set ℂ, IsCompact K → (∀ s ∈ K, 0 < s.re) →
    ∃ b : Nat.Primes → ℝ, Summable b ∧ ∀ p : Nat.Primes, ∀ s ∈ K, ‖H p s - 1‖ ≤ b p) ∧
  (∃ G : ℂ → ℂ, AnalyticAt ℂ G 1 ∧
    (∀ s : ℂ, 1 < s.re → Summable (fun n => ‖term s n‖) ∧ G s = (s-1) * ∑' n, term s n) ∧
    G 1 = (∏' p : Nat.Primes, H p 1) / riemannZeta 2 ∧ G 1 ≠ 0)) := by
  intro a ha f2 va H term
  obtain ⟨hi, hv, hn⟩ := EulerExtension.atOne a ha
  refine ⟨EulerExtension.uniform a ha, EulerExtension.value a, hi, ?_, hv, hn⟩
  intro s hs
  obtain ⟨hc, he⟩ := Conjectures.TriangleLogSaving.F04a a ha
  obtain ⟨hh, ht⟩ := he s hs
  refine ⟨hh, ?_⟩
  have hu : Summable fun p => ‖EulerExtension.pert a s p‖ := by
    have h := hc s (by linarith)
    convert h using 1
    funext p
    unfold EulerExtension.pert EulerExtension.f2
    split <;> simp only [norm_zero]
  have hp := EulerExtension.prod a ha s hu
  have h1 : s ≠ 1 := by
    intro h
    rw [h,Complex.one_re] at hs
    exact lt_irrefl _ hs
  unfold EulerExtension.value
  rw [Function.update_of_ne h1, div_eq_iff (EulerExtension.zeta2 hs.le), hp]
  rw [mul_assoc (s-1) (∑' n : ℕ, term s n)]
  unfold term va
  rw [ht]
  unfold EulerExtension.f2
  ring
