import Conjectures.Goldbach.ZwsSpectral.BoxBilinearGroup
import Conjectures.Goldbach.ZwsSpectral.BoxDataGroup
import Conjectures.Goldbach.ZwsSpectral.FixedDivisorsGroup

-- Adapted and regrouped from Zhe Wei (nabla), Higgsinos/goldbach, commit
-- 8e970333c7954715e4d7825edcc587d08663c950, chen-spectral/lean/SpectralChen.
-- Apache License 2.0. This port uses local options and explicit proof steps.

-- BoxMain.lean
section
noncomputable section
namespace SpectralChen.Boxes
open Finset Real LargeSieve SpectralChen.Matrix DirichletCharacter
open scoped Classical ComplexConjugate

variable {N Q q r : ℕ}

def phaseSum (N h : ℕ) (f : ℕ → ℝ) (r : ℕ) (χ : DirichletCharacter ℂ r) :=
  conj (χ N) * sample N h f r χ

def selected (S : Star N Q) (r : ℕ) (χ : DirichletCharacter ℂ r) :=
  r = 1 ∨ (⟨r,χ⟩ : PrimitiveIndex) = ⟨S.r,S.ξ⟩

def mainTerm (S : Star N Q) (f : ℕ → ℝ) (r : ℕ) (χ : DirichletCharacter ℂ r) :=
  if selected S r χ then phaseSum N 1 f r χ else 0

def primitiveTotal (q : ℕ) (G : Spectrum) :=
  ∑ r ∈ q.divisors.attach, ∑ ξ ∈ primitiveChars r.val, G r.val ξ

theorem Star.above (S : Star N Q) (hN : 0 < N) : 1 < S.r := by
  rcases S.valid with h|h
  · omega
  · exact h.1

theorem Star.active (S : Star N Q) (hq : 0 < q) (hq' : q ≤ N) (hr : S.r ∣ q) :
    1 < S.r ∧ S.r ≤ Q ∧ S.ξ.IsPrimitive := by
  have := Nat.le_of_dvd hq hr
  exact S.valid.resolve_left (by omega)

theorem primitive_total_point (q s : ℕ) (χ : DirichletCharacter ℂ s) (z : ℂ) :
    primitiveTotal q
      (fun r ξ => if (⟨r,ξ⟩ : PrimitiveIndex) = ⟨s,χ⟩ then z else 0) =
      if s ∈ q.divisors ∧ χ.IsPrimitive then z else 0 := by
  unfold primitiveTotal
  by_cases hs : s ∈ q.divisors
  · let i : {r // r ∈ q.divisors} := ⟨s,hs⟩
    rw [sum_eq_single_of_mem i (mem_attach _ _)]
    · change (∑ ξ ∈ primitiveChars s, if (⟨s,ξ⟩ : PrimitiveIndex) = ⟨s,χ⟩ then z else 0) = _
      have he (ξ : DirichletCharacter ℂ s) :
          ((⟨s,ξ⟩ : PrimitiveIndex) = ⟨s,χ⟩) ↔ ξ = χ := by simp
      simp only [he, sum_ite_eq', primitiveChars,mem_filter,mem_univ,true_and,hs]
    · intro j _ hji
      refine sum_eq_zero fun ξ _ => ite_eq_right (fun he => hji ?_)
      exact Subtype.ext (congrArg Sigma.fst he)
  · rw [ite_eq_right (fun h => hs h.1)]
    refine sum_eq_zero fun j _ => sum_eq_zero fun ξ _ => ite_eq_right (fun he => hs ?_)
    have he' : j.val = s := congrArg Sigma.fst he
    rw [← he']; exact j.property

theorem principal_value (hN : 0 < N) (f : ℕ → ℝ) :
    phaseSum N 1 f 1 (1 : DirichletCharacter ℂ 1) =
      ((∑ i ∈ center N, f i : ℝ):ℂ) := by
  have h (i : ℕ) : (1 : DirichletCharacter ℂ 1) i = 1 :=
    MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr (Nat.coprime_one_right _))
  simp [phaseSum,sample_eq hN,h]

theorem phase_eq (N : ℕ) (f : ℕ → ℝ) {a b : PrimitiveIndex} (h : a = b) :
    phaseSum N 1 f a.1 a.2 = phaseSum N 1 f b.1 b.2 := by rw [h]
theorem main_total (hN : 0 < N) (hq : 0 < q) (hq' : q ≤ N)
    (S : Star N Q) (f : ℕ → ℝ) :
    primitiveTotal q (mainTerm S f) =
      ((∑ i ∈ center N, f i : ℝ):ℂ) +
        if S.r ∣ q then phaseSum N 1 f S.r S.ξ else 0 := by
  let ι : PrimitiveIndex := ⟨1,1⟩
  let σ : PrimitiveIndex := ⟨S.r,S.ξ⟩
  have he (r : ℕ) (χ : DirichletCharacter ℂ r) :
      mainTerm S f r χ =
        (if (⟨r,χ⟩ : PrimitiveIndex) = ι then phaseSum N 1 f 1 1 else 0) +
        (if (⟨r,χ⟩ : PrimitiveIndex) = σ then phaseSum N 1 f S.r S.ξ else 0) := by
    have hn := S.above hN
    by_cases hr : r = 1
    · subst r
      have hχ := level_one' χ rfl
      have hd : ι ≠ σ := fun hh => hn.ne (congrArg Sigma.fst hh)
      subst χ
      rw [mainTerm,ite_eq_left (show selected S 1 1 from Or.inl rfl), ite_eq_left (show (⟨1,1⟩ : PrimitiveIndex) = ι from rfl),ite_eq_right (show (⟨1,1⟩ : PrimitiveIndex) ≠ σ from hd), add_zero]
    have h₁ : (⟨r,χ⟩ : PrimitiveIndex) ≠ ι := fun hh => hr (congrArg Sigma.fst hh)
    rw [ite_eq_right h₁,zero_add,mainTerm]
    by_cases hh : (⟨r,χ⟩ : PrimitiveIndex) = σ
    · rw [ite_eq_left (show selected S r χ from Or.inr hh),ite_eq_left hh]
      have hz := phase_eq N f hh
      change phaseSum N 1 f r χ = phaseSum N 1 f S.r S.ξ at hz
      exact hz
    · rw [ite_eq_right (fun h => hh (h.resolve_left hr)),ite_eq_right hh]
  unfold primitiveTotal
  simp_rw [he,sum_add_distrib]
  have hp : (1 : DirichletCharacter ℂ 1).IsPrimitive := conductor_one
  have ha := primitive_total_point q 1 1 (phaseSum N 1 f 1 1)
  have hb := primitive_total_point q S.r S.ξ (phaseSum N 1 f S.r S.ξ)
  unfold primitiveTotal at ha hb
  unfold ι σ
  rw [ha,hb,ite_eq_left (And.intro (Nat.mem_divisors.mpr ⟨one_dvd _,hq.ne'⟩) hp),
    principal_value hN]
  by_cases hd : S.r ∣ q
  · rw [ite_eq_left hd,ite_eq_left (And.intro (Nat.mem_divisors.mpr ⟨hd,hq.ne'⟩)
      (S.active hq hq' hd).2.2)]
  · rw [ite_eq_right hd,ite_eq_right (fun h => hd (Nat.dvd_of_mem_divisors h.1))]

theorem whole_orthogonal [NeZero q] (hN : 0 < N) (hq : q.Coprime N) (f : ℕ → ℝ) :
    (((∑ i ∈ center N, if q ∣ N-i then f i else 0):ℝ):ℂ) * q.totient =
    primitiveTotal q (fun r χ => phaseSum N (q/r) f r χ) := by
  have hu := (ZMod.isUnit_iff_coprime _ _).mpr hq.symm
  have he (i : ℕ) (hi : i ∈ center N) : (N:ZMod q) = (i:ZMod q) ↔ q ∣ N-i := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (mem_center.mp hi).1.le,sub_eq_zero]
  calc
    _ = ∑ χ : DirichletCharacter ℂ q, conj (χ N) *
          ∑ i ∈ center N, (f i:ℂ) * χ i := by
      simp only [mul_sum]
      rw [sum_comm,Complex.ofReal_sum,sum_mul]
      refine sum_congr rfl fun i hi => ?_
      have h (χ : DirichletCharacter ℂ q) :
          conj (χ N) * ((f i:ℂ) * χ i) = f i * (conj (χ N) * χ i) := mul_left_comm _ _ _
      simp_rw [h]
      rw [← mul_sum,char_delta hu]
      by_cases hv : q ∣ N-i
      · rw [ite_eq_left hv,ite_eq_left ((he i hi).mpr hv)]
      · rw [ite_eq_right hv,ite_eq_right (mt (he i hi).mp hv)]; simp
    _ = _ := by
      rw [conductor_sum,primitiveTotal]
      refine sum_congr rfl fun r _ => sum_congr rfl fun χ _ => ?_
      have hd := Nat.dvd_of_mem_divisors r.property
      have ht : q = r.val*(q/r.val) := (Nat.mul_div_cancel' hd).symm
      have hc := hq.symm.of_dvd_right (Nat.div_dvd_of_dvd hd)
      rw [phaseSum,sample_eq hN,induced_nat χ ht,ite_eq_left hc,sum_filter]
      apply congrArg (fun z : ℂ => conj (χ N) * z)
      refine sum_congr rfl fun i _ => ?_
      rw [induced_nat χ ht,mul_ite,mul_zero]

def defect (S : Star N Q) (f : ℕ → ℝ) (q : ℕ) : Spectrum :=
  fun r χ => phaseSum N (q/r) f r χ - mainTerm S f r χ

theorem residual_bound (hN : 1 < N) (hq : q ∈ moduli N) (S : Star N Q) (f : ℕ → ℝ) :
    |residual S f q| ≤ ‖primitiveTotal q (defect S f q)‖ / q.totient := by
  obtain ⟨⟨hp,ht⟩,hc,_⟩ := (show (1 ≤ q ∧ q ≤ N) ∧ q.Coprime N ∧ _ from
    ⟨mem_Icc.mp (mem_filter.mp hq).1,(mem_filter.mp hq).2⟩)
  have hn : 0 < N := by omega
  let _ : NeZero q := ⟨(show 0 < q from hp).ne'⟩
  have hv : 0 < volume N := by
    have := log_pos (show 1 < (N:ℝ) by exact_mod_cast hN)
    unfold volume; positivity
  have hq' : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hp
  have he : primitiveTotal q (defect S f q) =
      primitiveTotal q (fun r χ => phaseSum N (q/r) f r χ) - primitiveTotal q (mainTerm S f) := by
    simp only [primitiveTotal,defect,sum_sub_distrib]
  rw [le_div_iff₀ hq', ← abs_of_pos hq', ← abs_mul]
  refine le_trans (le_of_eq ?_) (Complex.abs_re_le_norm _)
  rw [he,← whole_orthogonal hn hc,main_total hn hp ht,residual,
    sub_mul, div_mul_cancel₀ _ hq'.ne', Complex.sub_re,Complex.add_re,Complex.mul_re]
  by_cases hd : S.r ∣ q <;>
    simp [hd,phaseSum,sample_eq hn,amplitude,mul_div_cancel₀ _ hv.ne']

end SpectralChen.Boxes
end
end

-- BoxInputs.lean
section
noncomputable section
namespace SpectralChen.Boxes
open Finset Real Filter LargeSieve SpectralChen.Matrix
open scoped Classical ComplexConjugate

variable {N Q q r : ℕ} {δ B Z W : ℝ} {S : Star N Q} {f : ℕ → ℝ}

structure Inputs (N Q : ℕ) (Z W δ B : ℝ) (S : Star N Q) : Prop extends Frame N Z W where
  hq : Q = ⌊Z^40⌋₊
  hb : B ≤ Z
  hd : W^4 ≤ (N:ℝ)^δ
  hs : ∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), 1 < r → r ≤ Q →
    χ.IsPrimitive → ¬selected S r χ → PrimeBound N Z W χ

theorem uniform_inputs (h : SmallInput) {D : ℕ} (hD : 10 ≤ D) {δ : ℝ} (hd : 0 < δ) (B : ℝ) :
    ∃ S : ∀ N, Star N (cutoff (D*40) N), Tendsto (fun N => (S N).r) atTop atTop ∧
    ∀ᶠ N : ℕ in atTop,
      Inputs N (cutoff (D*40) N) ((log N)^D) ((N:ℝ)^(powerIndex δ)) δ B (S N) := by
  obtain ⟨S,ht,hS⟩ := h (D*40) (D*200) _ (power_pos hd)
  refine ⟨S,ht,?_⟩
  have hl := (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).atTop_pow₀
    (by omega : D ≠ 0)
  filter_upwards [hS,frame_eventually hd D hD,hl.eventually (eventually_ge_atTop B),
    eventually_ge_atTop 1] with N hn p hb hN
  refine ⟨p,?_,hb,?_,?_⟩
  · rw [cutoff,pow_mul]
  · rw [← rpow_natCast _ 4,← rpow_mul (by positivity)]
    apply rpow_le_rpow_of_exponent_le (by exact_mod_cast hN)
    unfold powerIndex
    push_cast
    linarith [min_le_left (δ/2000) Mixed.exponent]
  · intro r _ χ hr hr' hc hne
    have hx := hn r χ hr hr' hc (fun he => hne (Or.inr he))
    unfold PrimeBound
    simpa only [pow_mul] using hx

theorem low_defect (p : Inputs N Q Z W δ B S) (hf : IsBox N δ B f)
    (hq : q ∈ moduli N) (hr : r ∈ q.divisors) (hQ : r ≤ Q)
    (χ : DirichletCharacter ℂ r) (hχ : χ ∈ primitiveChars r) :
    ‖defect S f q r χ‖ ≤ 3*N/Z^198 := by
  have hv := p.toFrame
  have hp := (mem_Icc.mp (mem_filter.mp hq).1)
  have hr' := Nat.pos_of_mem_divisors hr
  have hl : q/r ∈ Icc 1 N :=
    mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hp.1 (Nat.dvd_of_mem_divisors hr)) hr',
      (Nat.div_le_self _ _).trans hp.2⟩
  let _ : NeZero r := ⟨hr'.ne'⟩
  unfold defect mainTerm phaseSum
  by_cases hs : selected S r χ
  · rw [ite_eq_left hs, ← mul_sub, norm_mul,RCLike.norm_conj]
    refine (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans ?_
    refine (omitted_norm hv hl χ hf p.hb p.hd).trans ?_
    exact div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) N]) (by positivity)
  · rw [ite_eq_right hs,sub_zero,norm_mul,RCLike.norm_conj]
    have ht : 1 < r := by
      have : r ≠ 1 := fun hh => hs (Or.inl hh)
      omega
    exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans
      (sample_low hv hl χ (p.hs r χ ht hQ (mem_filter.mp hχ).2 hs) hf p.hb p.hd)

end SpectralChen.Boxes
end
end

-- BoxAggregate.lean
section
noncomputable section
namespace SpectralChen.Boxes
open Finset Real LargeSieve SpectralChen.Matrix DirichletCharacter Mixed
open scoped Classical ComplexConjugate

variable {N Q q : ℕ} {δ B Z W : ℝ} {S : Star N Q} {f : ℕ → ℝ}

def highCost (N Q q : ℕ) (f : ℕ → ℝ) :=
  ∑ r ∈ q.divisors.attach with Q < r.val,
    (∑ ξ ∈ primitiveChars r.val, ‖sample N (q/r.val) f r.val ξ‖) / q.totient

def lowCost (S : Star N Q) (q : ℕ) (f : ℕ → ℝ) :=
  ∑ r ∈ q.divisors.attach with ¬Q < r.val,
    (∑ ξ ∈ primitiveChars r.val, ‖defect S f q r.val ξ‖) / q.totient

theorem split_cost (p : Inputs N Q Z W δ B S) (hq : q ∈ moduli N) (f : ℕ → ℝ) :
    |residual S f q| ≤ highCost N Q q f + lowCost S q f := by
  have hn : 1 < N := (by have := p.hn; omega)
  have hp := mem_Icc.mp (mem_filter.mp hq).1
  have ht : 1 ≤ Q := by
    rw [p.hq]
    exact Nat.le_floor (by simpa using one_le_pow₀ p.toFrame.zone (n:=40))
  refine (residual_bound hn hq S f).trans ?_
  rw [primitiveTotal]
  refine (div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans ?_
  rw [sum_div, ← sum_filter_add_sum_filter_not _ (fun r => Q < r.val)]
  refine add_le_add (sum_le_sum ?_) (sum_le_sum fun r _ =>
    div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity))
  intro r hr
  refine div_le_div_of_nonneg_right ((norm_sum_le _ _).trans (sum_le_sum ?_)) (by positivity)
  intro χ _
  have h₁ := (mem_filter.mp hr).2
  have hs : ¬selected S r.val χ := by
    rintro (h|h)
    · omega
    · have he : r.val = S.r := congrArg Sigma.fst h
      have hd := Nat.dvd_of_mem_divisors r.property
      rw [he] at hd
      exact h₁.not_ge (he.le.trans (S.active hp.1 hp.2 hd).2.1)
  rw [defect,mainTerm,ite_eq_right hs,sub_zero,phaseSum,norm_mul,RCLike.norm_conj]
  exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)

theorem low_total (p : Inputs N Q Z W δ B S) (hf : IsBox N δ B f) :
    (∑ q ∈ moduli N, lowCost S q f) ≤ 3*N/Z^117 := by
  have hz := p.toFrame.zpos
  have ht : (Q:ℝ) ≤ Z^40 := by rw [p.hq]; exact Nat.floor_le (by positivity)
  have hm : moduli N ⊆ Icc 1 N := filter_subset _ _
  calc
    _ ≤ ∑ q ∈ moduli N, 1/(q.totient:ℝ) * (3*N/Z^118) := by
      refine sum_le_sum fun q hq => ?_
      let T := q.divisors.attach.filter (fun r => ¬Q < r.val)
      have hc : (T.card:ℝ) ≤ Z^40 := by
        rw [← card_image_of_injective T Subtype.val_injective]
        refine card_real _ (by positivity) fun i hi => ?_
        obtain ⟨r,hr,rfl⟩ := mem_image.mp hi
        exact ⟨Nat.pos_of_mem_divisors r.property,(Nat.cast_le.mpr
          (le_of_not_gt (mem_filter.mp hr).2)).trans ht⟩
      rw [lowCost, ← sum_div, one_div,inv_mul_eq_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      calc
        _ ≤ ∑ _ ∈ T, Z^40*(3*N/Z^198) := by
          refine sum_le_sum fun r hr => ?_
          have hQ := le_of_not_gt (mem_filter.mp hr).2
          let _ : NeZero r.val := ⟨(Nat.pos_of_mem_divisors r.property).ne'⟩
          have hχ : (primitiveChars r.val).card ≤ r.val.totient := by
            refine (card_le_univ _).trans_eq ?_
            rw [← Nat.card_eq_fintype_card,card_eq_totient_of_hasEnoughRootsOfUnity]
          refine (sum_le_sum fun χ h => low_defect p hf hq r.property hQ χ h).trans ?_
          rw [sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr
            (hχ.trans ((Nat.totient_le _).trans hQ))).trans ht) (by positivity)
        _ ≤ _ := by
          rw [sum_const,nsmul_eq_mul]
          exact (mul_le_mul_of_nonneg_right hc (by positivity :
            0 ≤ Z^40*(3*N/Z^198))).trans_eq (by field_simp)
    _ ≤ _ := by
      rw [← sum_mul]
      have h1 := (sum_le_sum_of_subset_of_nonneg (f := fun q : ℕ => 1/(q.totient:ℝ))
        hm (by intros; positivity)).trans p.toFrame.harmonic
      exact (mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 3*N/Z^118)).trans_eq
        (by field_simp)

def active (N Q : ℕ) : Finset Occurrence :=
  (moduli N).sigma (fun q => q.divisors.attach.filter (fun r => Q < r.val))

def highSet (N Q : ℕ) := (active N Q).image fun x => (separate x).2

theorem active_bound (p : Inputs N Q Z W δ B S) {x : Occurrence} (hx : x ∈ active N Q) :
    (separate x).1 ∈ Icc 1 N ∧ ((separate x).2:ℕ) ≤ N ∧
    Z^40 ≤ ((separate x).2:ℕ) ∧ W^80*(((separate x).2:ℕ):ℝ)^2 ≤ N := by
  obtain ⟨hq,hr⟩ := mem_sigma.mp hx
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp (mem_filter.mp hq).1
  have he := Nat.dvd_of_mem_divisors x.2.property
  have h₃ := Nat.le_of_dvd h₁ he
  refine ⟨mem_Icc.mpr ⟨Nat.div_pos h₃ (separate x).2.pos,
    (Nat.div_le_self _ _).trans h₂⟩,h₃.trans h₂,?_,?_⟩
  · have h := (mem_filter.mp hr).2
    rw [p.hq] at h
    exact le_of_lt (Nat.lt_of_floor_lt h)
  · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (Nat.cast_le.mpr h₃) 2) (by positivity)).trans (p.hR _ hq)

theorem high_total (p : Inputs N Q Z W δ B S) (hf : IsBox N δ B f) :
    (∑ q ∈ moduli N, highCost N Q q f) ≤ 5120*N/Z^34 := by
  have hz := p.toFrame.zpos
  let G (z : ℕ × ℕ+) :=
    (∑ χ ∈ primitiveChars (z.2:ℕ), ‖sample N z.1 f z.2 χ‖) / (z.1*(z.2:ℕ)).totient
  have hr : Sharp N Z W (highSet N Q) := by
    intro r hr
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
    exact (active_bound p hx).2
  have hd : Z^80 ≤ (N:ℝ)^δ :=
    (pow_le_pow_right₀ p.toFrame.zone (by decide : 80 ≤ 500)).trans
      (p.hw.trans ((le_self_pow₀ p.toFrame.wone (by decide : (4:ℕ) ≠ 0)).trans p.hd))
  calc
    _ = ∑ x ∈ active N Q, G (separate x) := by
      rw [active,sum_sigma]
      refine sum_congr rfl fun q _ => sum_congr rfl fun r _ => ?_
      unfold G
      rw [separate_mul]
      rfl
    _ ≤ ∑ z ∈ Icc 1 N ×ˢ highSet N Q, G z := by
      apply sum_le_sum_of_injOn separate separate_injective.injOn
      · intro z hz
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
        exact mem_product.mpr ⟨(active_bound p hx).1,mem_image_of_mem _ hx⟩
      · exact fun _ _ => le_rfl
      · intro z _ _
        unfold G
        positivity
    _ ≤ ∑ h ∈ Icc 1 N, 16 * cap N h Z := by
      rw [sum_product]
      exact sum_le_sum fun h hh => sample_high p.toFrame hr hh hf p.hb hd
    _ ≤ _ := by
      simp only [cap,← mul_sum,← sum_mul]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right p.toFrame.harmonic
        (by positivity : 0 ≤ 320*Z^5*N/Z^40)) (by norm_num : (0:ℝ) ≤ 16)).trans_eq ?_
      field_simp
      ring

theorem raw_error (p : Inputs N Q Z W δ B S) (hf : IsBox N δ B f) :
    (∑ q ∈ moduli N, |residual S f q|) ≤ N/Z^30 := by
  have hp := p.toFrame
  have hz := hp.zpos
  refine (sum_le_sum fun q hq => split_cost p hq f).trans ?_
  rw [sum_add_distrib]
  refine (add_le_add (high_total p hf) (low_total p hf)).trans ?_
  have ht : 5123 ≤ Z^4 :=
    (by nlinarith only [hp.hz] : 5123 ≤ Z^2).trans (pow_le_pow_right₀ hp.zone (by decide))
  calc
    _ ≤ 5120*N/Z^34 + 3*N/Z^34 := by
      gcongr
      · exact hp.zone
      · norm_num
    _ = 5123*N/Z^34 := by ring
    _ ≤ Z^4*N/Z^34 := by gcongr
    _ = _ := by field_simp

end SpectralChen.Boxes
end
end

-- BoxWeights.lean
section
noncomputable section
namespace SpectralChen.Boxes
open Finset Real LargeSieve SpectralChen.Matrix
open scoped Classical ComplexConjugate

variable {N Q q : ℕ} {δ B : ℝ} {f : ℕ → ℝ}

theorem rough_residual (S : Star N Q) (hN : 1 < N) (hq : q ∈ moduli N)
    (hb : 0 ≤ B) (hf : ∀ i ∈ center N, |f i| ≤ B) :
    |residual S f q| ≤ 4*B*N * (tau q / q) := by
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp (mem_filter.mp hq).1
  let _ : NeZero q := ⟨(show 0 < q from h₁).ne'⟩
  have hq' : 0 < (q:ℝ) := by positivity
  have hp : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr h₁
  have ht : (q.totient:ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
  have hv : 0 < volume N := by
    have := log_pos (show 1 < (N:ℝ) by exact_mod_cast hN)
    unfold volume; positivity
  have ha : (∑ i ∈ center N, |f i|) ≤ (N:ℝ)*B := by
    refine (sum_le_sum hf).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      ((card_filter_le _ _).trans_eq (card_range N))) hb
  have he : |volume N * amplitude S f| ≤ N*B := by
    have h := amplitude_bound S f (C:= N*B/volume N) hN
      (by rw [div_mul_cancel₀ _ hv.ne']; exact ha)
    rw [abs_mul,abs_of_pos hv,mul_comm]
    exact (le_div_iff₀ hv).mp h
  have hc : |∑ i ∈ center N, if q ∣ N-i then f i else 0| ≤ 2*N*B / q.totient := by
    rw [← sum_filter]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i hi =>
      hf i (mem_filter.mp hi).1).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    have hu : (center N).filter (fun i => q ∣ N-i) ⊆
        (Icc 1 N).filter (fun i => (i:ZMod q) = N) := by
      intro i hi
      obtain ⟨hi,hd⟩ := mem_filter.mp hi
      have h := (mem_center.mp hi).1.le
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero (center_nonzero hi),h⟩,?_⟩
      rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub h,sub_eq_zero] at hd
      exact hd.symm
    refine (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card hu)).trans
      (fixed_fiber N (N:ZMod q))) hb).trans ?_
    have h₃ : 1 ≤ (N:ℝ)/q := (one_le_div hq').mpr (by exact_mod_cast h₂)
    calc
      _ ≤ (2*((N:ℝ)/q))*B := mul_le_mul_of_nonneg_right (by linarith) hb
      _ = 2*N*B/q := by ring
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hp ht
  have hm : |(∑ i ∈ center N, f i) + if S.r ∣ q then volume N*amplitude S f else 0| ≤
      2*N*B := by
    refine (abs_add_le _ _).trans ?_
    have hu := (abs_sum_le_sum_abs _ _).trans ha
    split
    · linarith only [hu,he]
    · rw [abs_zero]
      linarith only [hu,show 0 ≤ N*B by positivity]
  rw [residual]
  refine (abs_sub _ _).trans ?_
  rw [abs_div,abs_of_pos hp]
  refine (add_le_add hc (div_le_div_of_nonneg_right hm hp.le)).trans ?_
  have hw : 1/(q.totient:ℝ) ≤ tau q/q := by
    rw [div_le_div_iff₀ hp hq',one_mul,tau]
    exact_mod_cast totient_card_lower q
  exact (le_of_eq (by ring : 2*N*B/(q.totient:ℝ) + 2*N*B/q.totient =
    4*B*N*(1/q.totient))).trans (mul_le_mul_of_nonneg_left hw (by positivity))

theorem rough_moment (S : Star N Q) (hN : 1 < N) (j : ℕ)
    (hb : 0 ≤ B) (hf : ∀ i ∈ center N, |f i| ≤ B) :
    weightedError S f j ≤ 4*B*N*(1+log N)^(2^(j+1)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (tau_harmonic N (j+1))
    (by positivity : 0 ≤ 4*B*N))
  rw [mul_sum]
  refine sum_le_sum_of_subset_of_nonneg (s:=moduli N) ?_ ?_ |>.trans' ?_
  · exact filter_subset _ _
  · intro i _ _
    unfold tau; positivity
  · refine sum_le_sum fun q hq => ?_
    refine (mul_le_mul_of_nonneg_left (rough_residual S hN hq hb hf)
      (by positivity : 0 ≤ (q.divisors.card:ℝ)^j)).trans_eq ?_
    unfold tau
    ring

theorem weighted_cauchy (S : Star N Q) (f : ℕ → ℝ) (j : ℕ) :
    weightedError S f j ^ 2 ≤ (∑ q ∈ moduli N, |residual S f q|) *
      weightedError S f (2*j) := by
  let a (q : ℕ) := √|residual S f q|
  have h := sum_mul_sq_le_sq_mul_sq (moduli N) a (fun q => (q.divisors.card:ℝ)^j * a q)
  have he (q : ℕ) : a q * ((q.divisors.card:ℝ)^j * a q) =
      (q.divisors.card:ℝ)^j * |residual S f q| := by
    unfold a
    rw [mul_left_comm,← sq,Real.sq_sqrt (abs_nonneg _)]
  simp only [he,mul_pow,← pow_mul,mul_comm j 2] at h
  simpa only [a,Real.sq_sqrt (abs_nonneg _),weightedError] using h

end SpectralChen.Boxes
end
end

-- Box.lean
section
noncomputable section
namespace SpectralChen.Boxes
open Finset Real Filter SpectralChen.Matrix
open scoped Classical Topology

theorem boxes (h : SmallInput) : Uniform := by
  intro A j δ B hδ hB
  let k := 2^(2*j+1)
  let D := 10 + A + k
  obtain ⟨S,ht,hS⟩ := uniform_inputs h (D:=D) ((Nat.le_add_right 10 A).trans (Nat.le_add_right _ k)) hδ B
  refine ⟨D*40,S,ht,?_⟩
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hS,hl.eventually (eventually_ge_atTop 2)] with N p hn
  intro f hf
  change 2 ≤ log N at hn
  let Z := (log N)^D
  have hz : 1000 ≤ Z := p.hz
  have hz' : 0 < Z := p.toFrame.zpos
  have hb : 0 ≤ B := zero_le_one.trans hB
  have hL : 1 ≤ log N := by linarith
  have h₁ : (1+log N)^k ≤ Z^2 := by
    refine (pow_le_pow_left₀ (by linarith) (by nlinarith : 1+log N ≤ (log N)^2) k).trans ?_
    unfold Z
    rw [← pow_mul,← pow_mul]
    exact pow_le_pow_right₀ hL (by unfold D; omega)
  have h₂ : weightedError (S N) f (2*j) ≤ N*Z^4 := by
    refine (rough_moment _ (by have := p.hn; omega) _ hb hf.bounded).trans ?_
    have h₃ : 4*B ≤ Z*Z :=
      mul_le_mul (by linarith only [hz]) p.hb hb hz'.le
    exact (mul_le_mul (mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg N)) h₁
      (by positivity) (by positivity)).trans_eq (by ring)
  have h₃ : weightedError (S N) f j ^ 2 ≤ ((N:ℝ)/Z)^2 := by
    refine (weighted_cauchy _ _ _).trans ?_
    refine (mul_le_mul (raw_error p hf) h₂ (by unfold weightedError; positivity)
      (by positivity)).trans ?_
    calc
      _ ≤ (N:ℝ)/Z^6 * (N*Z^4) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_right₀ p.toFrame.zone (by decide : 6 ≤ 30))
      _ = _ := by field_simp
  refine (le_of_sq_le_sq h₃ (by positivity : 0 ≤ (N:ℝ)/Z)).trans ?_
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ hL ((Nat.le_add_left A 10).trans (Nat.le_add_right _ k)))

theorem family_uniform (h : SmallInput) (A j J : ℕ) (δ B : ℝ) (hδ : 0 < δ) (hB : 1 ≤ B) :
    ∃ C : ℕ, ∃ S : ∀ N, Star N (cutoff C N),
      Tendsto (fun N => (S N).r) atTop atTop ∧
      ∀ᶠ N : ℕ in atTop, ∀ f : ℕ → ℝ, IsFamily N δ B J f →
        weightedError (S N) f j ≤ N/(log N)^A :=
  (boxes h).family A j J δ B hδ hB

theorem family_estimate (h : SmallInput) (f : Sample) {δ B C : ℝ} {J : ℕ}
    (hδ : 0 < δ) (hB : 1 ≤ B)
    (hf : ∀ᶠ N in evenInfinity, IsFamily N δ B J (f N))
    (hm : ∀ᶠ N in evenInfinity, (∑ m ∈ center N, |f N m|) ≤ C*volume N) :
    ∃ (r : ℕ → ℕ) (E : ℕ → ℝ), Tendsto r evenInfinity atTop ∧
      (∀ᶠ N in evenInfinity, |E N| ≤ C) ∧
      Tendsto (normError (error f r E)) evenInfinity (𝓝 0) :=
  (boxes h).estimate f hδ hB hf hm

end SpectralChen.Boxes
end
end
