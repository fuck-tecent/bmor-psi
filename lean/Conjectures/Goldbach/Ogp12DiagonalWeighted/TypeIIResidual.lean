import Conjectures.Goldbach.Ogp12DiagonalWeighted.TypeIICentres
import Conjectures.Goldbach.Ogp12DiagonalWeighted.TypeIIShortCover
import Conjectures.Goldbach.Ogp12DiagonalWeighted.TypeIIScales

namespace Conjectures.Goldbach.Ogp12DiagonalWeighted_aux

open Finset ComplexConjugate Matrix
open scoped Classical
noncomputable section

-- Section 1: Sheet pairing and residual decomposition for a fixed quadruple Q

def bracket (x y : ℂ) : ℝ := (x * conj y).re

lemma bracket_self (x : ℂ) : bracket x x = ‖x‖ ^ 2 := by
  rw [bracket, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

lemma bracket_cost (x y : ℂ) : ‖x‖ ^ 2 ≤ ‖x - y‖ ^ 2 + 2 * bracket y x := by
  rw [← bracket_self, ← bracket_self, bracket, bracket, bracket]
  simp only [map_sub, sub_mul, mul_sub, Complex.sub_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  nlinarith [sq_nonneg y.re, sq_nonneg y.im]

lemma bracket_sum {ι : Type*} (x : ℂ) (S : Finset ι) (A : ι → ℂ) :
    bracket x (∑ j ∈ S, A j) = ∑ j ∈ S, bracket x (A j) := by
  simp only [bracket, map_sum, mul_sum, Complex.re_sum]

lemma bracket_real (x y : ℂ) (r : ℝ) : bracket x (r * y) = r * bracket x y := by
  rw [bracket, map_mul, Complex.conj_ofReal, mul_left_comm, Complex.re_ofReal_mul, bracket]

lemma sheet_bracket {q : ℕ} (hq : 0 < q) (A B : ℕ × ℕ → ℂ) :
    ∑ i ∈ grid q, bracket (sheetDFT q A i) (sheetDFT q B i) =
      (q : ℝ) ^ 2 * ∑ j ∈ grid q, bracket (A j) (B j) := by
  unfold bracket sheetDFT
  rw [← Complex.re_sum, grid_pairing (grid_separated hq).neg, ← Complex.re_sum,
    ← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.re_ofReal_mul]

lemma sheet_sub (q : ℕ) (A B : ℕ × ℕ → ℂ) (i : ℕ × ℕ) :
    sheetDFT q (A - B) i = sheetDFT q A i - sheetDFT q B i := by
  simp only [sheetDFT, gridDFT, Pi.sub_apply, sub_mul, sum_sub_distrib]

def crossCostQ (Q : FormQuad) (q c : ℕ) (W : Finset (ℤ × ℤ)) (p : ℤ → ℂ)
    (f : ℤ × ℤ → ℂ) (g : ℝ × ℝ → ℂ) (t : ℝ × ℝ) : ℝ :=
  ∑ w ∈ W, responseQ Q.2.2.2 q w p t * bracket (g t) (sample (maskQ Q q c w f) t)

lemma crossCost_sheet_Q {a b : ℤ} {Q : FormQuad} (hA : IsReduced a b Q.1)
    {q : ℕ} (hq : 0 < q) (c : ℕ) (W : Finset (ℤ × ℤ)) (p : ℤ → ℂ)
    {f : ℤ × ℤ → ℂ} (hf : (Function.support f).Finite) (g : ℝ × ℝ → ℂ) (t : ℝ × ℝ) :
    (q : ℝ) ^ 2 * ∑ j ∈ grid q, crossCostQ Q q c W p f g (t + point q j) =
      ∑ i ∈ grid q, sheetWeightQ Q q c W p t i *
        bracket (sheetDFT q (fun j => g (t + point q j)) i) (sheetDFT q (sheetQ q t f) i) := by
  unfold crossCostQ sheetWeightQ
  simp only [responseQ_sheet Q.2.2.2 hq, sum_mul]
  rw [sum_comm, mul_sum, sum_comm (s := grid q)]
  refine sum_congr rfl fun w _ => ?_
  let B := fun j => g (t + point q j)
  change (q : ℝ) ^ 2 * (∑ j ∈ grid q, responseQ Q.2.2.2 q w p t *
    bracket (B j) (sheetQ q t (maskQ Q q c w f) j)) = _
  rw [← mul_sum, mul_left_comm, ← sheet_bracket hq, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sheet_mask_Q hA hq c w t hf]; split <;> simp [bracket, B]

def removed (keep : ℝ × ℝ → Prop) (f : ℤ × ℤ → ℂ) (t : ℝ × ℝ) : ℂ :=
  if keep t then 0 else sample f t

def selections (q : ℕ) (keep : ℝ × ℝ → Prop) (t : ℝ × ℝ) : Finset (ℕ × ℕ) :=
  (grid q).filter fun j => keep (t + point q j)

def CapturedQ (Q : FormQuad) (Y D U E Z V ρ : ℝ) (Qset : Finset ℕ) (W : Finset (ℤ × ℤ))
    (keep : ℝ × ℝ → Prop) : Prop :=
  ∀ q ∈ Qset, ∀ t, Grouping Y U E Z V ρ q t (wingsQ Q.2.2.2 q W D t) (selections q keep t)

lemma sheet_cut_Q {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    {Q : FormQuad} (hA : IsReduced a b Q.1) (hprimA : IsPrimitiveForm Q.1)
    (hB : IsReduced a b Q.2.1)
    {X R Y T D U E Z V ρ : ℝ} {Qset : Finset ℕ} {c : ℕ → ℕ}
    {W : Finset (ℤ × ℤ)} {f : ℤ × ℤ → ℂ} {q : ℕ} {keep : ℝ × ℝ → Prop}
    (p : PacketQ a b Q X R Y T D Qset c W f) (hz : 0 < Z) (hq : q ∈ Qset)
    (hg : CapturedQ Q Y D U E Z V ρ Qset W keep) (t : ℝ × ℝ) :
    ∑ j ∈ grid q, maskCostQ Q q (c q) W (bandKernel X D) f (t + point q j) ≤
      (∑ j ∈ grid q, freqWeight a b X R Y T U E Z V ρ W q (t + point q j) *
          ‖sample f (t + point q j)‖ ^ 2) +
        2 * ∑ j ∈ grid q, crossCostQ Q q (c q) W (bandKernel X D) f (removed keep f) (t + point q j) := by
  have hq' := p.pos q hq
  have hf := (discQ Q.1 X).finite_toSet.subset p.support
  let A := sheetQ q t f
  let B := fun j => removed keep f (t + point q j)
  let L := sheetWeightQ Q q (c q) W (bandKernel X D) t
  have ha' (j : ℕ × ℕ) (hj : j ∈ grid q) (hn : j ∉ selections q keep t) : (A - B) j = 0 := by
    have hh : ¬ keep (t + point q j) := fun h => hn (mem_filter.mpr ⟨hj, h⟩)
    simp [A, B, sheetQ, removed, hh]
  have he := sheet_charge_Q ha hb hA hprimA hB p hz hq (filter_subset _ _) (hg q hq t) _ ha'
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < (q : ℝ) ^ 2)).mp
  rw [maskCost_sheet_Q hA hq' _ _ _ hf, mul_add, mul_left_comm _ 2,
    crossCost_sheet_Q hA hq' _ _ _ hf]
  calc
    _ ≤ ∑ i ∈ grid q, L i * (‖sheetDFT q (A - B) i‖ ^ 2 +
        2 * bracket (sheetDFT q B i) (sheetDFT q A i)) := by
      refine sum_le_sum fun i _ => ?_
      have hl : 0 ≤ L i := by
        unfold L sheetWeightQ
        exact sum_nonneg fun w _ => by split <;> simp [responseQ]
      rw [sheet_sub]; exact mul_le_mul_of_nonneg_left (bracket_cost _ _) hl
    _ ≤ _ := by
      simp only [mul_add, mul_left_comm (L _) 2, sum_add_distrib, ← mul_sum]
      refine add_le_add (he.trans ?_) le_rfl
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      refine sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left ?_ (freqWeight_nonneg ha hb p hz)
      simp only [A, B, Pi.sub_apply, sheetQ, removed]; split <;> simp

def packetAggregateQ (Q : FormQuad) (X D : ℝ) (Qset : Finset ℕ) (c : ℕ → ℕ)
    (f : ℤ × ℤ → ℂ) : ℤ × ℤ → ℤ × ℤ → ℂ :=
  aggregateQ Q Qset c (fun _ _ => bandKernel X D) (fun _ => f)

def sheetResidualQ (Q : FormQuad) (X D : ℝ) (Qset : Finset ℕ) (c : ℕ → ℕ) (W : Finset (ℤ × ℤ))
    (f : ℤ × ℤ → ℂ) (keep : ℝ × ℝ → Prop) (t : ℝ × ℝ) : ℝ :=
  ∑ w ∈ W, bracket (removed keep f t) (sample (packetAggregateQ Q X D Qset c f w) t)

lemma residual_eq_Q {a b : ℕ} {Q : FormQuad} {X R Y T D : ℝ} {Qset : Finset ℕ} {c : ℕ → ℕ}
    {W : Finset (ℤ × ℤ)} {f : ℤ × ℤ → ℂ}
    (p : PacketQ a b Q X R Y T D Qset c W f) (keep : ℝ × ℝ → Prop) (t : ℝ × ℝ) :
    ∑ q ∈ Qset, crossCostQ Q q (c q) W (bandKernel X D) f (removed keep f) t =
      sheetResidualQ Q X D Qset c W f keep t := by
  unfold crossCostQ sheetResidualQ packetAggregateQ
  rw [sum_comm]
  refine sum_congr rfl fun w hw => ?_
  rw [sample_aggregate_Q c (fun q hq => p.normal q hq w hw)
    ((discQ Q.1 X).finite_toSet.subset p.support), bracket_sum]
  exact sum_congr rfl fun _ _ => (bracket_real _ _ _).symm

-- Section 2: Residual cost and cut energy for a fixed quadruple Q

def boxUnit : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1

def incidentQ (C : Matrix (Fin 2) (Fin 2) ℤ) (Qset : Finset ℕ) (D : ℝ)
    (w : ℤ × ℤ) (t : ℝ × ℝ) : Prop :=
  ∃ q ∈ Qset, NearInteger D (lineArgQ C q w t)

def scarceQ (C : Matrix (Fin 2) (Fin 2) ℤ) (K D : ℝ) (Qset : Finset ℕ)
    (W : Finset (ℤ × ℤ)) (keep : ℝ × ℝ → Prop) : Prop :=
  ∀ t ∈ boxUnit, ¬ keep t → ((W.filter fun w => incidentQ C Qset D w t).card : ℝ) ≤ K

lemma bracket_young (x y : ℂ) {L : ℝ} (hl : 0 < L) :
    2 * bracket x y ≤ L * ‖x‖ ^ 2 + ‖y‖ ^ 2 / L := by
  have he : bracket x y ≤ ‖x‖ * ‖y‖ := by
    simpa only [bracket, norm_mul, RCLike.norm_conj] using Complex.re_le_norm (x * conj y)
  rw [← sub_le_iff_le_add', le_div_iff₀ hl]
  nlinarith only [mul_le_mul_of_nonneg_right he hl.le, sq_nonneg (L * ‖x‖ - ‖y‖)]

def offCostQ (Q : FormQuad) (Qset : Finset ℕ) (c : ℕ → ℕ) (w : ℤ × ℤ)
    (f : ℤ × ℤ → ℂ) (t : ℝ × ℝ) : ℝ :=
  ∑ q ∈ Qset, (‖sample f t‖ ^ 2 + ‖sample (maskQ Q q (c q) w f) t‖ ^ 2)

lemma residual_one_Q {a b : ℕ} {Q : FormQuad} {X R Y T D L : ℝ} {Qset : Finset ℕ} {c : ℕ → ℕ}
    {W : Finset (ℤ × ℤ)} {f : ℤ × ℤ → ℂ}
    (p : PacketQ a b Q X R Y T D Qset c W f) {w : ℤ × ℤ} (hw : w ∈ W) (hl : 0 < L)
    (t : ℝ × ℝ) :
    2 * bracket (sample f t) (sample (packetAggregateQ Q X D Qset c f w) t) ≤
      (if incidentQ Q.2.2.2 Qset D w t then L * ‖sample f t‖ ^ 2 else 0) +
      ‖sample (packetAggregateQ Q X D Qset c f w) t‖ ^ 2 / L +
      (1 / X ^ 16) ^ 2 * offCostQ Q Qset c w f t := by
  split
  · exact le_add_of_le_of_nonneg (bracket_young _ _ hl)
      (mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => by positivity))
  next hn =>
    apply le_add_of_nonneg_of_le (by positivity)
    unfold packetAggregateQ offCostQ
    rw [sample_aggregate_Q c (fun q hq => p.normal q hq w hw)
      ((discQ Q.1 X).finite_toSet.subset p.support), bracket_sum, mul_sum, mul_sum]
    refine sum_le_sum fun q hq => ?_
    rw [bracket_real, mul_left_comm]
    have hn' : ¬ NearInteger D (lineArgQ Q.2.2.2 q w t) := fun h => hn ⟨q, hq, h⟩
    have hresp : responseQ Q.2.2.2 q w (bandKernel X D) t ≤ (1 / X ^ 16) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (bandKernel_decay p.size p.width hn') 2
    have h := bracket_young (sample f t) (sample (maskQ Q q (c q) w f) t) zero_lt_one
    rw [one_mul, div_one] at h
    exact (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hresp (by positivity))

lemma residual_one_site_Q {a b : ℕ} {Q : FormQuad} {X R Y T D L K : ℝ} {Qset : Finset ℕ}
    {c : ℕ → ℕ} {W : Finset (ℤ × ℤ)} {f : ℤ × ℤ → ℂ} {keep : ℝ × ℝ → Prop}
    (p : PacketQ a b Q X R Y T D Qset c W f) (hl : 0 < L) (hk : 0 ≤ K)
    (hs : scarceQ Q.2.2.2 K D Qset W keep) {t : ℝ × ℝ} (ht : t ∈ boxUnit) :
    2 * sheetResidualQ Q X D Qset c W f keep t ≤ K * L * ‖sample f t‖ ^ 2 +
      (∑ w ∈ W, ‖sample (packetAggregateQ Q X D Qset c f w) t‖ ^ 2) / L +
      (1 / X ^ 16) ^ 2 * ∑ w ∈ W, offCostQ Q Qset c w f t := by
  unfold sheetResidualQ removed
  by_cases h : keep t
  · simp only [ite_eq_left h, bracket, zero_mul, Complex.zero_re, sum_const_zero, mul_zero]
    unfold offCostQ; positivity
  simp only [ite_eq_right h, mul_sum]
  refine (sum_le_sum fun w hw => residual_one_Q p hw hl t).trans ?_
  rw [sum_add_distrib, sum_add_distrib, ← sum_div, ← mul_sum, ← sum_filter, sum_const,
    nsmul_eq_mul, ← mul_assoc]
  exact add_le_add_left (add_le_add_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hs t ht h) hl.le) (sq_nonneg _)) _) _

lemma maskQ_norm_cost {a b : ℕ} {Q : FormQuad} {X R Y T D : ℝ} {Qset : Finset ℕ}
    {c : ℕ → ℕ} {W : Finset (ℤ × ℤ)} {f : ℤ × ℤ → ℂ}
    (p : PacketQ a b Q X R Y T D Qset c W f) (q r : ℕ) (w : ℤ × ℤ) :
    ∑' z, ‖maskQ Q q r w f z‖ ^ 2 ≤ ∑' z, ‖f z‖ ^ 2 := by
  have h (g : ℤ × ℤ → ℂ) (hs : Function.support g ⊆ discQ Q.1 X) :
      ∑' z, ‖g z‖ ^ 2 = ∑ z ∈ discQ Q.1 X, ‖g z‖ ^ 2 := by
    apply tsum_eq_sum; intro z hz
    simp [show g z = 0 from not_ne_iff.mp (fun h => hz (hs h))]
  rw [h _ (maskQ_support p.support _ _ _), h _ p.support]
  refine sum_le_sum fun z _ => ?_; unfold maskQ; split <;> simp

lemma off_grid_Q {a b : ℕ} {Q : FormQuad} (hA : IsReduced a b Q.1)
    {X R Y T D : ℝ} {Qset : Finset ℕ} {c : ℕ → ℕ} {W : Finset (ℤ × ℤ)} {f : ℤ × ℤ → ℂ}
    (p : PacketQ a b Q X R Y T D Qset c W f) {m : ℕ} (hm : 4 * ⌊X⌋₊ < m) (w : ℤ × ℤ) :
    ∑ j ∈ grid m, offCostQ Q Qset c w f (point m j) ≤
      R * (2 * (m : ℝ) ^ 2 * ∑' z, ‖f z‖ ^ 2) := by
  unfold offCostQ; rw [sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right p.card (by positivity))
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun q _ => ?_
  rw [sum_add_distrib, sample_parseval_Q hA hm p.support,
    sample_parseval_Q hA hm (maskQ_support p.support _ _ _)]
  linarith only [mul_le_mul_of_nonneg_left (maskQ_norm_cost p q (c q) w) (sq_nonneg (m : ℝ))]

structure BlockQ (a b : ℕ) (Q : FormQuad) (X θ R Y T D : ℝ) (Qset : Finset ℕ) (c : ℕ → ℕ)
    (W : Finset (ℤ × ℤ)) (f : ℤ × ℤ → ℂ) : Prop extends PacketQ a b Q X R Y T D Qset c W f where
  exponent : θ < 1 / 8
  upper : R ≤ X
  units : Qset ⊆ unitModuli X θ c
  dirs : W ⊆ directionsQ a b Q X θ
  coeff : ∀ z, ‖f z‖ ≤ 1
  range : ∀ w ∈ W, ∀ z, f z ≠ 0 → (radForm Q.2.1 w : ℝ) * radForm Q.1 z ≤ X

lemma grid_mono_Q {Y Z : ℝ} {m : ℕ} (hm : 4 * ⌊Y⌋₊ < m) (hz : Z ≤ Y) : 4 * ⌊Z⌋₊ < m :=
  lt_of_le_of_lt (Nat.mul_le_mul_left 4 (Nat.floor_mono hz)) hm

def physLossQ (a b : ℕ) (X : ℝ) : ℝ :=
  (18 + 30 * repConst a b ^ 2) * X * (1 + Real.log (10 * X)) ^ energyExp

lemma aggregate_grid_Q {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {Q : FormQuad} (hA : IsReduced a b Q.1) (hB : IsReduced a b Q.2.1)
    (hQ : IsFormQuadruple a b Q.1 Q.2.1 Q.2.2.1 Q.2.2.2)
    {X θ R Y T D : ℝ} {Qset : Finset ℕ} {c : ℕ → ℕ} {W : Finset (ℤ × ℤ)} {f : ℤ × ℤ → ℂ}
    (p : BlockQ a b Q X θ R Y T D Qset c W f) {m : ℕ} (hm : 4 * ⌊10 * X⌋₊ < m) :
    ∑ j ∈ grid m, ∑ w ∈ W, ‖sample (packetAggregateQ Q X D Qset c f w) (point m j)‖ ^ 2 ≤
      (m : ℝ) ^ 2 * physLossQ a b X := by
  have hbnd (w : ℤ × ℤ) (hw : w ∈ W) :
      Function.support (packetAggregateQ Q X D Qset c f w) ⊆ discQ Q.1 (10 * X) := by
    intro z hz
    obtain ⟨q, hq, hn⟩ := exists_ne_zero_of_sum_ne_zero hz
    exact bounded_support_Q hA (p.norms w hw).1
      (bounded_gram_Q ha hb hab hA hB hQ q (c q) (p.normal q hq w hw) p.coeff (p.range w hw)) hn
  have hpl : physLossQ a b X =
      (18 + 30 * (56 * (a * b) ^ 3 : ℝ) ^ 2) * X * (1 + Real.log (10 * X)) ^ energyExp := by
    unfold physLossQ repConst; push_cast; rfl
  rw [sum_comm, hpl]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (physical_space_Q ha hb hab hA hB hQ p.size p.exponent p.units p.dirs
      (p := fun _ _ => bandKernel X D) (f := fun _ => f) p.normal (fun _ _ => p.coeff) p.range)
    (sq_nonneg _))
  rw [mul_sum]
  exact sum_le_sum fun w hw => (sample_parseval_Q hA hm (hbnd w hw)).le

theorem residual_cost_Q {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {Q : FormQuad} (hA : IsReduced a b Q.1) (hB : IsReduced a b Q.2.1)
    (hQ : IsFormQuadruple a b Q.1 Q.2.1 Q.2.2.1 Q.2.2.2)
    {X θ R Y T D L K : ℝ} {Qset : Finset ℕ} {c : ℕ → ℕ}
    {W : Finset (ℤ × ℤ)} {f : ℤ × ℤ → ℂ} {keep : ℝ × ℝ → Prop}
    (p : BlockQ a b Q X θ R Y T D Qset c W f) (hl : 0 < L) (hk : 0 ≤ K)
    (hs : scarceQ Q.2.2.2 K D Qset W keep) {m : ℕ} (hm : 4 * ⌊10 * X⌋₊ < m) :
    2 * ∑ j ∈ grid m, sheetResidualQ Q X D Qset c W f keep (point m j) ≤
      (m : ℝ) ^ 2 * ((K * L + 2 * R * W.card * (1 / X ^ 16) ^ 2) * (∑' z, ‖f z‖ ^ 2) +
        physLossQ a b X / L) := by
  have hm' := grid_mono_Q hm (by linarith [p.size] : X ≤ 10 * X)
  rw [mul_sum]
  refine (sum_le_sum fun j hj => residual_one_site_Q p.toPacketQ hl hk hs (grid_point hj)).trans ?_
  rw [sum_add_distrib, sum_add_distrib, ← sum_div, ← mul_sum, ← mul_sum,
    sample_parseval_Q hA hm' p.support,
    sum_comm (s := grid m) (t := W) (f := fun j w => offCostQ Q Qset c w f (point m j))]
  have ho := sum_le_sum (s := W) (fun w _ => off_grid_Q hA p.toPacketQ hm' w)
  rw [sum_const, nsmul_eq_mul] at ho
  refine (add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_right
    (aggregate_grid_Q ha hb hab hA hB hQ p hm) hl.le))
    (mul_le_mul_of_nonneg_left ho (sq_nonneg _))).trans_eq ?_
  ring

lemma cut_grid_Q {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {Q : FormQuad} (hA : IsReduced a b Q.1) (hprimA : IsPrimitiveForm Q.1)
    (hB : IsReduced a b Q.2.1) (hQ : IsFormQuadruple a b Q.1 Q.2.1 Q.2.2.1 Q.2.2.2)
    {X R Y T D U E Z V ρ : ℝ} {Qset : Finset ℕ} {c : ℕ → ℕ}
    {W : Finset (ℤ × ℤ)} {f : ℤ × ℤ → ℂ} {keep : ℝ × ℝ → Prop}
    (p : PacketQ a b Q X R Y T D Qset c W f) (hz : 0 < Z)
    (hg : CapturedQ Q Y D U E Z V ρ Qset W keep)
    {m q : ℕ} (hm : 4 * ⌊4 * X⌋₊ < m) (hq : q ∈ Qset) (hd : q ∣ m) :
    (m : ℝ) ^ 2 * ∑ w ∈ W, packetEnergyQ Q q (c q) w (bandKernel X D) f ≤
      (∑ j ∈ grid m, freqWeight a b X R Y T U E Z V ρ W q (point m j) *
          ‖sample f (point m j)‖ ^ 2) +
        2 * ∑ j ∈ grid m, crossCostQ Q q (c q) W (bandKernel X D) f (removed keep f) (point m j) := by
  have hq' := p.pos q hq
  have hm' : 0 < m := by omega
  calc
    _ = ∑ j ∈ grid m, maskCostQ Q q (c q) W (bandKernel X D) f (point m j) := by
      unfold maskCostQ; rw [mul_sum, sum_comm (s := grid m)]
      exact sum_congr rfl fun w hw => packet_samples_Q ha hb hab hA hB hQ (c q)
        (p.norms w hw).1 (p.normal q hq w hw) (p.maskBound q hq w hw) hm
    _ ≤ _ := by
      rw [grid_partition hm' hq' hd, grid_partition hm' hq' hd
        (fun t => freqWeight a b X R Y T U E Z V ρ W q t * ‖sample f t‖ ^ 2),
        grid_partition hm' hq' hd (crossCostQ _ _ _ _ _ _ _), mul_sum, ← sum_add_distrib]
      exact sum_le_sum fun i _ => sheet_cut_Q ha hb hA hprimA hB p hz hq hg _

def blockMinorQ (a b : ℕ) (X R Y T U E F Z K L : ℝ) (W : Finset (ℤ × ℤ)) : ℝ :=
  freqMinor a b X R Y T U E F Z W + (K * L + 2 * R * W.card * (1 / X ^ 16) ^ 2)

lemma freqMinor_nonneg_Q {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    {Q : FormQuad} {X R Y T D U E F Z : ℝ} {Qset : Finset ℕ} {c : ℕ → ℕ}
    {W : Finset (ℤ × ℤ)} {f : ℤ × ℤ → ℂ}
    (p : PacketQ a b Q X R Y T D Qset c W f) (b' : Crowd R U E F Z) :
    0 ≤ freqMinor a b X R Y T U E F Z W := by
  have := p.norm; have := p.cutoff; have := b'.rate; have := b'.radius; have := b'.order
  have := b'.saving; have := b'.error; have := b'.divisors; have := Real.log_nonneg p.size
  have := (repConst_pos ha hb).le
  unfold freqMinor crowdLoss; positivity

theorem cut_energy_Q {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {Q : FormQuad} (hA : IsReduced a b Q.1) (hprimA : IsPrimitiveForm Q.1)
    (hB : IsReduced a b Q.2.1) (hQ : IsFormQuadruple a b Q.1 Q.2.1 Q.2.2.1 Q.2.2.2)
    {X θ R Y T D U E F Z V ρ K L M A : ℝ} {Qset : Finset ℕ} {c : ℕ → ℕ}
    {W : Finset (ℤ × ℤ)} {f : ℤ × ℤ → ℂ} {keep : ℝ × ℝ → Prop}
    (p : BlockQ a b Q X θ R Y T D Qset c W f) (b' : Crowd R U E F Z)
    (hg : CapturedQ Q Y D U E Z V ρ Qset W keep) (hl : 0 < L) (hk : 0 ≤ K)
    (hs : scarceQ Q.2.2.2 K D Qset W keep) (hv : 1 ≤ V) (hρ : 0 < ρ)
    (hdisk : diskSaving V ρ M f) (ha' : (∑' z, ‖f z‖ ^ 2) ≤ A) :
    totalEnergyQ Q Qset c W (bandKernel X D) f ≤
      blockMinorQ a b X R Y T U E F Z K L W * A +
        2 * repConst a b * T ^ 6 * Y * (36 * V ^ 3 * ρ ^ 2 * M ^ 2) +
        physLossQ a b X / L := by
  obtain ⟨m, hm, hmd, hdiv⟩ := grid_exists_Q Qset p.pos (10 * X) hρ
  have hm' : 0 < m := by omega
  have hmX := grid_mono_Q hm (by linarith [p.size] : X ≤ 10 * X)
  have hm4 := grid_mono_Q hm (by linarith [p.size] : 4 * X ≤ 10 * X)
  have ht := p.cutoff
  have hy := p.norm
  have hr := p.radius
  have hrc := (repConst_pos ha hb).le
  have hn := freqMinor_nonneg_Q ha hb p.toPacketQ b'
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < (m : ℝ) ^ 2)).mp
  rw [totalEnergyQ, mul_sum]
  refine (sum_le_sum fun q hq =>
    cut_grid_Q ha hb hab hA hprimA hB hQ p.toPacketQ b'.saving hg hm4 hq (hdiv q hq)).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_comm, sum_comm (s := Qset)]
  simp only [← sum_mul, residual_eq_Q p.toPacketQ]
  have hr' := residual_cost_Q ha hb hab hA hB hQ p hl hk hs hm
  refine (add_le_add (sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
    (freq_sum_Q ha hb (V := V) (ρ := ρ) p.toPacketQ b' p.upper (point m j))
    (sq_nonneg (‖sample f (point m j)‖))) hr').trans ?_
  rw [show (∑ j ∈ grid m, (freqMinor a b X R Y T U E F Z W +
      (if point m j ∈ diskCover V ρ then 2 * repConst a b * T ^ 6 * Y else 0)) *
        ‖sample f (point m j)‖ ^ 2) =
      freqMinor a b X R Y T U E F Z W * ((m : ℝ) ^ 2 * ∑' z, ‖f z‖ ^ 2) +
      2 * repConst a b * T ^ 6 * Y * ∑ j ∈ majorSites m V ρ, ‖sample f (point m j)‖ ^ 2 by
        simp only [add_mul, ite_mul, zero_mul, sum_add_distrib, ← sum_filter, ← mul_sum,
          sample_parseval_Q hA hmX p.support, majorSites]; rfl]
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha'
    (sq_nonneg _)) hn) (mul_le_mul_of_nonneg_left (sampled_major_Q hm' hv hρ hmd hdisk)
      (by positivity : 0 ≤ 2 * repConst a b * T ^ 6 * Y)))
    (mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_left ha'
      (by positivity : 0 ≤ K * L + 2 * R * W.card * (1 / X ^ 16) ^ 2)) (physLossQ a b X / L))
      (sq_nonneg (m : ℝ)))).trans_eq ?_
  unfold blockMinorQ; ring

-- Section 3: Medium/short capture geometry and dense rows for turnQ

def LowOrdersQ (b : ℕ) (Y U Z H V : ℝ) : Prop :=
  ∀ u h : ℕ, 0 < u → (u : ℝ) ≤ U → 0 < h →
    ((u : ℝ) ≤ 36 * (b : ℝ) ^ 3 * Z * h ^ 2 ∨ Y ≤ 2 * (b : ℝ) * Z * h) →
    Z * tau u ≤ h ∨ ((u : ℝ) ≤ V ∧ (h : ℝ) ≤ H)

lemma displacement_pos (t s : ℝ × ℝ) : 0 ≤ displacement t s := le_max_of_le_left (abs_nonneg _)

lemma displacement_zero {t s : ℝ × ℝ} (he : displacement t s ≤ 0) : t = s := by
  obtain ⟨hx, hy⟩ := max_le_iff.mp he
  exact Prod.ext (sub_eq_zero.mp (abs_nonpos_iff.mp hx)) (sub_eq_zero.mp (abs_nonpos_iff.mp hy))

lemma in_disk {t s : ℝ × ℝ} {V ρ : ℝ} (ht : t ∈ boxUnit) {u : ℕ} (hu : 0 < u)
    (hs : RationalPoint u s) (hv : (u : ℝ) ≤ V) (hd : displacement t s ≤ ρ) :
    t ∈ diskCover V ρ := by
  obtain ⟨⟨r, hr⟩, ⟨v, hv'⟩⟩ := hs
  have hp : (u : ℝ) ≠ 0 := by positivity
  rw [mul_comm, ← eq_div_iff hp] at hr hv'
  obtain ⟨hx, hy⟩ := max_le_iff.mp hd
  rw [hr] at hx; rw [hv'] at hy
  exact mem_diskCover ht hu hv hx hy

lemma turnQ_gcd_dvd {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {Q : FormQuad} (hQ : IsFormQuadruple a b Q.1 Q.2.1 Q.2.2.1 Q.2.2.2)
    {w : ℤ × ℤ} (hprim : Int.gcd w.1 w.2 = 1) :
    Int.gcd (turnQ Q.2.2.2 w).1 (turnQ Q.2.2.2 w).2 ∣ b := by
  obtain ⟨_, hdetC, _, _⟩ := quadruple_identities (by exact_mod_cast ha) (by exact_mod_cast hb)
    (by exact_mod_cast hab) hQ
  set T := JMat * Q.2.2.2
  have hdetT : T.det = b := by
    rw [Matrix.det_mul, show JMat.det = 1 from by rw [Matrix.det_fin_two]; decide, one_mul, hdetC]
  have hadj : adj2 T * T = (b : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
    rw [Matrix.det_fin_two] at hdetT
    ext i j; fin_cases i <;> fin_cases j <;> simp [adj2, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination hdetT
    · ring
    · ring
    · linear_combination hdetT
  have hmul : (adj2 T).mulVec (vec2 (turnQ Q.2.2.2 w)) = (b : ℤ) • vec2 w := by
    have hvec : vec2 (turnQ Q.2.2.2 w) = T.mulVec (vec2 w) := by
      simp [T, turnQ, vec2_vecToPair]
    rw [hvec, Matrix.mulVec_mulVec, hadj, Matrix.smul_mulVec, Matrix.one_mulVec]
  set g : ℕ := Int.gcd (turnQ Q.2.2.2 w).1 (turnQ Q.2.2.2 w).2
  have hg1 : (g : ℤ) ∣ (turnQ Q.2.2.2 w).1 := Int.gcd_dvd_left _ _
  have hg2 : (g : ℤ) ∣ (turnQ Q.2.2.2 w).2 := Int.gcd_dvd_right _ _
  have hbw1 : (g : ℤ) ∣ (b : ℤ) * w.1 := by
    have h0 := congrFun hmul 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, vec2, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul] at h0
    rw [← h0]; exact dvd_add (dvd_mul_of_dvd_right hg1 _) (dvd_mul_of_dvd_right hg2 _)
  have hbw2 : (g : ℤ) ∣ (b : ℤ) * w.2 := by
    have h1 := congrFun hmul 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, vec2, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul] at h1
    rw [← h1]; exact dvd_add (dvd_mul_of_dvd_right hg1 _) (dvd_mul_of_dvd_right hg2 _)
  have hg_dvd : g ∣ Int.gcd ((b : ℤ) * w.1) ((b : ℤ) * w.2) := Int.dvd_gcd hbw1 hbw2
  rw [Int.gcd_mul_left, Int.natAbs_natCast, hprim, mul_one] at hg_dvd
  exact hg_dvd

lemma medium_covering_turnQ {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {Q : FormQuad} (hA : IsReduced a b Q.1) (hB : IsReduced a b Q.2.1)
    (hQ : IsFormQuadruple a b Q.1 Q.2.1 Q.2.2.1 Q.2.2.2)
    {X θ R Y T D : ℝ} {Qset : Finset ℕ} {c : ℕ → ℕ}
    {W B : Finset (ℤ × ℤ)} {f : ℤ × ℤ → ℂ} {t : ℝ × ℝ}
    (p : BlockQ a b Q X θ R Y T D Qset c W f) (hBW : B ⊆ W)
    {D' : ℝ} (_hD' : 0 ≤ D')
    (hc : 2 * b < B.card)
    (hbig : 162 * 2 * (b : ℝ) ^ 2 * Y * D' < (B.card : ℝ))
    (he : ∀ w ∈ B, NearInteger D' (phaseDot (turnQ Q.2.2.2 w) t)) :
    ∃ d : ℕ, 0 < d ∧ ∃ s : ℝ × ℝ, RationalPoint d s ∧
      (B.card : ℝ) * d ≤ 36 * (b : ℝ) ^ 3 * Y ∧
      (B.card : ℝ) * d * displacement t s ≤ 18 * (b : ℝ) * Real.sqrt (2 * (b : ℝ) * Y) * D' := by
  let gfun : ℤ × ℤ → ℕ := fun w => Int.gcd (turnQ Q.2.2.2 w).1 (turnQ Q.2.2.2 w).2
  have hmaps : Set.MapsTo gfun B b.divisors := by
    intro w hw
    have hprim : Int.gcd w.1 w.2 = 1 := (mem_filter.mp (p.dirs (hBW hw))).2.2.2.1
    exact Nat.mem_divisors.mpr ⟨turnQ_gcd_dvd ha hb hab hQ hprim, hb.ne'⟩
  have hdiv_le : b.divisors.card ≤ b := by
    have hsub : b.divisors ⊆ Icc 1 b := fun d hd =>
      mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, Nat.le_of_dvd hb (Nat.dvd_of_mem_divisors hd)⟩
    exact (card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
  have hne_div : b.divisors.Nonempty := ⟨1, Nat.one_mem_divisors.mpr hb.ne'⟩
  obtain ⟨g, hg_mem, hg_max⟩ := exists_max_image b.divisors
    (fun d => (B.filter fun w => gfun w = d).card) hne_div
  set Bg := B.filter fun w => gfun w = g
  have hB_le : B.card ≤ b * Bg.card := by
    rw [card_eq_sum_card_fiberwise hmaps]
    calc
      _ ≤ ∑ _d ∈ b.divisors, Bg.card := sum_le_sum hg_max
      _ = b.divisors.card * Bg.card := by rw [sum_const, smul_eq_mul]
      _ ≤ b * Bg.card := Nat.mul_le_mul_right _ hdiv_le
  have hg_pos : 0 < g := Nat.pos_of_mem_divisors hg_mem
  have hg_le : g ≤ b := Nat.le_of_dvd hb (Nat.dvd_of_mem_divisors hg_mem)
  have hBg_gt2 : 2 < Bg.card := by nlinarith
  let primTurn : ℤ × ℤ → ℤ × ℤ := fun w => ((turnQ Q.2.2.2 w).1 / (g : ℤ), (turnQ Q.2.2.2 w).2 / (g : ℤ))
  have hmul_prim (w : ℤ × ℤ) (hw : w ∈ Bg) :
      ((g : ℤ) * (primTurn w).1 = (turnQ Q.2.2.2 w).1) ∧
      ((g : ℤ) * (primTurn w).2 = (turnQ Q.2.2.2 w).2) := by
    have hgw : gfun w = g := (mem_filter.mp hw).2
    have h1 : (g : ℤ) ∣ (turnQ Q.2.2.2 w).1 := hgw ▸ Int.gcd_dvd_left _ _
    have h2 : (g : ℤ) ∣ (turnQ Q.2.2.2 w).2 := hgw ▸ Int.gcd_dvd_right _ _
    exact ⟨Int.mul_ediv_cancel' h1, Int.mul_ediv_cancel' h2⟩
  have hinj : Set.InjOn primTurn Bg := by
    intro w₁ hw₁ w₂ hw₂ heq
    apply turnQ_injective ha hb hab hQ
    have h1 := hmul_prim w₁ hw₁
    have h2 := hmul_prim w₂ hw₂
    exact Prod.ext (by rw [← h1.1, ← h2.1, congrArg Prod.fst heq])
      (by rw [← h1.2, ← h2.2, congrArg Prod.snd heq])
  have hcard : (Bg.image primTurn).card = Bg.card := card_image_of_injOn hinj
  have hprimSet : PrimitiveSet (Bg.image primTurn) := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
    apply Nat.eq_of_mul_eq_mul_left hg_pos
    rw [mul_one]
    have h := Int.gcd_mul_left (g : ℤ) (primTurn w).1 (primTurn w).2
    rw [Int.natAbs_natCast, (hmul_prim w hw).1, (hmul_prim w hw).2] at h
    exact h.symm.trans (mem_filter.mp hw).2
  set M := Real.sqrt (2 * (b : ℝ) * Y)
  have hEncl : Enclosed (Bg.image primTurn) M := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
    have hcoords := turnQ_coords ha hb hab hA hB hQ (p.norms w (hBW (mem_filter.mp hw).1)).2.1
    have hg1 : (1 : ℝ) ≤ (g : ℝ) := Nat.one_le_cast.mpr hg_pos
    have h1 : (g : ℝ) * ((primTurn w).1 : ℝ) = ((turnQ Q.2.2.2 w).1 : ℝ) := by
      exact_mod_cast (hmul_prim w hw).1
    have h2 : (g : ℝ) * ((primTurn w).2 : ℝ) = ((turnQ Q.2.2.2 w).2 : ℝ) := by
      exact_mod_cast (hmul_prim w hw).2
    constructor
    · have habs : (g : ℝ) * |((primTurn w).1 : ℝ)| = |((turnQ Q.2.2.2 w).1 : ℝ)| := by
        rw [← abs_of_pos (by positivity : (0 : ℝ) < g), ← abs_mul, h1]
      nlinarith [abs_nonneg ((primTurn w).1 : ℝ), hcoords.1]
    · have habs : (g : ℝ) * |((primTurn w).2 : ℝ)| = |((turnQ Q.2.2.2 w).2 : ℝ)| := by
        rw [← abs_of_pos (by positivity : (0 : ℝ) < g), ← abs_mul, h2]
      nlinarith [abs_nonneg ((primTurn w).2 : ℝ), hcoords.2]
  have hMsq : M ^ 2 = 2 * (b : ℝ) * Y := Real.sq_sqrt (by have := p.norm; positivity)
  have hbig_Bg : 162 * M ^ 2 * D' < ((Bg.image primTurn).card : ℝ) := by
    rw [hcard, hMsq]
    have hB_leR : (B.card : ℝ) ≤ (b : ℝ) * (Bg.card : ℝ) := by exact_mod_cast hB_le
    have hb_pos : (0 : ℝ) < b := by positivity
    apply (mul_lt_mul_iff_left₀ hb_pos).mp
    nlinarith
  have hnear (z : ℤ × ℤ) (hz : z ∈ Bg.image primTurn) : NearInteger D' (phaseDot z (g • t)) := by
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
    have hdot : phaseDot (primTurn w) (g • t) = phaseDot (turnQ Q.2.2.2 w) t := by
      have h1 : (g : ℝ) * ((primTurn w).1 : ℝ) = ((turnQ Q.2.2.2 w).1 : ℝ) := by
        exact_mod_cast (hmul_prim w hw).1
      have h2 : (g : ℝ) * ((primTurn w).2 : ℝ) = ((turnQ Q.2.2.2 w).2 : ℝ) := by
        exact_mod_cast (hmul_prim w hw).2
      simp only [phaseDot, Prod.smul_fst, Prod.smul_snd]
      simp only [nsmul_eq_mul]
      linear_combination t.1 * h1 + t.2 * h2
    rw [hdot]
    exact he w (mem_filter.mp hw).1
  obtain ⟨d₀, hd₀, s₀, hs₀, hc₀, hx₀, _⟩ :=
    medium_covering hprimSet hEncl (by rwa [hcard]) hbig_Bg hnear
  rw [hcard, hMsq] at hc₀
  rw [hcard] at hx₀
  refine ⟨d₀ * g, Nat.mul_pos hd₀ hg_pos, (g : ℝ)⁻¹ • s₀, ?_, ?_, ?_⟩
  · have hrat (x : ℝ) (hx : whole (d₀ * x)) : whole (↑(d₀ * g) * ((g : ℝ)⁻¹ * x)) := by
      have hg0 : (g : ℝ) ≠ 0 := by positivity
      convert hx using 1; push_cast; field_simp
    exact ⟨hrat s₀.1 hs₀.1, hrat s₀.2 hs₀.2⟩
  · have hB_leR : (B.card : ℝ) ≤ (b : ℝ) * (Bg.card : ℝ) := by exact_mod_cast hB_le
    have hg_leR : (g : ℝ) ≤ (b : ℝ) := by exact_mod_cast hg_le
    push_cast
    calc
      (B.card : ℝ) * ((d₀ : ℝ) * (g : ℝ))
          ≤ ((b : ℝ) * (Bg.card : ℝ)) * ((d₀ : ℝ) * (b : ℝ)) := by gcongr
      _ = (b : ℝ) ^ 2 * ((Bg.card : ℝ) * (d₀ : ℝ)) := by ring
      _ ≤ (b : ℝ) ^ 2 * (18 * (2 * (b : ℝ) * Y)) := by gcongr
      _ = 36 * (b : ℝ) ^ 3 * Y := by ring
  · have hdisp : displacement t ((g : ℝ)⁻¹ • s₀) * (g : ℝ) = displacement (g • t) s₀ := by
      have hcoord (x y : ℝ) : |x - (g : ℝ)⁻¹ * y| * (g : ℝ) = |(g : ℝ) * x - y| := by
        have hg0 : (0 : ℝ) < (g : ℝ) := by positivity
        rw [show (g : ℝ) * x - y = (x - (g : ℝ)⁻¹ * y) * (g : ℝ) by field_simp,
          abs_mul, abs_of_pos hg0]
      simp only [displacement, Prod.smul_fst, Prod.smul_snd]
      simp only [smul_eq_mul, nsmul_eq_mul,
        max_mul_of_nonneg _ _ (Nat.cast_nonneg (α := ℝ) g), hcoord]
    have hB_leR : (B.card : ℝ) ≤ (b : ℝ) * (Bg.card : ℝ) := by exact_mod_cast hB_le
    push_cast
    calc
      (B.card : ℝ) * ((d₀ : ℝ) * (g : ℝ)) * displacement t ((g : ℝ)⁻¹ • s₀)
          = (B.card : ℝ) * (d₀ : ℝ) * (displacement t ((g : ℝ)⁻¹ • s₀) * (g : ℝ)) := by ring
      _ = (B.card : ℝ) * (d₀ : ℝ) * displacement (g • t) s₀ := by rw [hdisp]
      _ ≤ ((b : ℝ) * (Bg.card : ℝ)) * (d₀ : ℝ) * displacement (g • t) s₀ := by
            have := displacement_pos (g • t) s₀; gcongr
      _ = (b : ℝ) * ((Bg.card : ℝ) * (d₀ : ℝ) * displacement (g • t) s₀) := by ring
      _ ≤ (b : ℝ) * (18 * M * D') := by gcongr
      _ = 18 * (b : ℝ) * Real.sqrt (2 * (b : ℝ) * Y) * D' := by ring

lemma wingsQ_near {C : Matrix (Fin 2) (Fin 2) ℤ} {q : ℕ} {W : Finset (ℤ × ℤ)} {D : ℝ}
    {t : ℝ × ℝ} {w : ℤ × ℤ} (hw : w ∈ wingsQ C q W D t) :
    NearInteger D (phaseDot (turnQ C w) (q • t)) := by
  have h := near_neg.mp (show NearInteger D (-(q * phaseDot (turnQ C w) t)) from (mem_filter.mp hw).2)
  rw [show phaseDot (turnQ C w) (q • t) = q * phaseDot (turnQ C w) t by
    simp only [phaseDot, Prod.smul_fst, Prod.smul_snd]; simp only [nsmul_eq_mul]; ring]
  exact h

lemma lift_grouping_Q {Y U E Z V ρ : ℝ} {q : ℕ} {t s : ℝ × ℝ} {B : Finset (ℤ × ℤ)}
    {S : Finset (ℕ × ℕ)} (hq : 0 < q) {d : ℕ} (hd : 0 < d) (hs : RationalPoint d s)
    (he : ∀ j ∈ S, ∀ h : ℕ, (orderPoint (centreLift q s j)).gcd q = h →
      Y / Z < B.card * (h : ℝ) → h ∈ exceptional U E Z V ρ (t + point q j) q) :
    Grouping Y U E Z V ρ q t B S :=
  ⟨fun j => (orderPoint (centreLift q s j)).gcd q, fun _ _ => Nat.gcd_dvd_right _ _,
    fun _ _ => lift_friends hq hd hs (fun _ hj => (mem_filter.mp hj).2), fun j hj => he j hj _ rfl⟩

lemma exceptional_of_lift_Q {b : ℕ} {Y U E Z H V ρ : ℝ} {t a : ℝ × ℝ} {q h : ℕ}
    (low : LowOrdersQ b Y U Z H V) (hq : 0 < q) (ht : t ∈ boxUnit)
    (ha : NearCentre t U (E * h) a) (he : (orderPoint a).gcd q = h)
    (hu : (orderPoint a : ℝ) ≤ 36 * (b : ℝ) ^ 3 * Z * h ^ 2 ∨ Y ≤ 2 * (b : ℝ) * Z * h)
    (hd : (h : ℝ) ≤ H → displacement t a ≤ ρ) : h ∈ exceptional U E Z V ρ t q := by
  have hp : 0 < h := he ▸ Nat.gcd_pos_of_pos_right _ hq
  refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨he ▸ Nat.gcd_dvd_right _ _, hq.ne'⟩,
    a, ha, he ▸ Nat.gcd_dvd_left _ _, ?_⟩
  rcases low _ h ha.1 ha.2.2.1 hp hu with hτ | ⟨hv, hh⟩
  · exact Or.inr hτ
  · exact Or.inl (in_disk ht ha.1 ha.2.1 hv (hd hh))

structure MediumRangeQ (b : ℕ) (R Y D U E Z H V ρ : ℝ) : Prop where
  positive : 0 < Z
  wide : 2 * (b : ℝ) * R * Z < Y
  thin : 324 * (b : ℝ) ^ 2 * R * Z * D < 1
  order : 36 * (b : ℝ) ^ 3 * Z * R ^ 2 ≤ U
  error : 36 * (b : ℝ) * Z * D * Real.sqrt (2 * (b : ℝ)) ≤ E * Real.sqrt Y
  radius : 36 * (b : ℝ) * Z * D * Real.sqrt (2 * (b : ℝ)) * H ≤ ρ * R * Real.sqrt Y
  low : LowOrdersQ b Y U Z H V

lemma medium_charge_bound_Q {b : ℕ} (hb : 0 < b) {R Y D U E Z H V ρ : ℝ}
    (b' : MediumRangeQ b R Y D U E Z H V ρ) (hr : 0 < R) (hd : 0 < D)
    {m d u h r x : ℝ} (hm : 0 < m) (hu : h ≤ u) (hh : 0 < h) (hhr : h ≤ r) (hr' : r ≤ R)
    (hr₀ : R / 2 ≤ r) (hx : 0 ≤ x) (he : u ≤ d * h) (hk : m * d ≤ 36 * (b : ℝ) ^ 3 * Y)
    (hx' : m * d * (x * r) ≤ 18 * (b : ℝ) * Real.sqrt (2 * (b : ℝ) * Y) * D)
    (hm' : Y / Z < m * h) :
    u ≤ U ∧ u * x ≤ E * h ∧ u ≤ 36 * (b : ℝ) ^ 3 * Z * h ^ 2 ∧ (h ≤ H → x ≤ ρ) := by
  have hz := b'.positive
  have hy := lt_trans (by positivity : 0 < 2 * (b : ℝ) * R * Z) b'.wide
  have hy' := Real.sqrt_pos.mpr hy
  have hyq := Real.sq_sqrt hy.le
  have hrp : 0 < r := by linarith
  have hmz := (div_lt_iff₀ hz).mp hm'
  have hd' : d ≤ 36 * (b : ℝ) ^ 3 * Z * h :=
    (mul_le_mul_iff_right₀ hm).mp (by linarith only [hk, mul_le_mul_of_nonneg_left hmz.le (by positivity : 0 ≤ 36 * (b : ℝ) ^ 3)])
  have hdh : u ≤ 36 * (b : ℝ) ^ 3 * Z * h ^ 2 := he.trans (by rw [sq, ← mul_assoc]; gcongr)
  have hh' := hhr.trans hr'
  have hsqrt_mul : Real.sqrt (2 * (b : ℝ) * Y) = Real.sqrt (2 * (b : ℝ)) * Real.sqrt Y :=
    Real.sqrt_mul (by positivity) Y
  have hx₁ : u * x * (R * Real.sqrt Y) ≤ 36 * (b : ℝ) * Z * D * Real.sqrt (2 * (b : ℝ)) * h ^ 2 := by
    apply (mul_le_mul_iff_right₀ hy').mp
    calc
      _ = Y * u * x * R := by linear_combination u * x * R * hyq
      _ ≤ m * h * Z * (d * h) * x * (2 * r) := by
        have hu' : 0 ≤ u := by linarith
        have hd₀ : 0 < d := pos_of_mul_pos_left ((hh.trans_le hu).trans_le he) hh.le
        gcongr; linarith
      _ = (m * d * (x * r)) * (2 * Z * h ^ 2) := by ring
      _ ≤ (18 * (b : ℝ) * Real.sqrt (2 * (b : ℝ) * Y) * D) * (2 * Z * h ^ 2) := by gcongr
      _ = Real.sqrt Y * (36 * (b : ℝ) * Z * D * Real.sqrt (2 * (b : ℝ)) * h ^ 2) := by
        rw [hsqrt_mul]; ring
  refine ⟨hdh.trans ((show 36 * (b : ℝ) ^ 3 * Z * h ^ 2 ≤ 36 * (b : ℝ) ^ 3 * Z * R ^ 2 by gcongr).trans b'.order),
    ?_, hdh, ?_⟩
  · apply (mul_le_mul_iff_left₀ (by positivity : 0 < R * Real.sqrt Y)).mp
    linarith only [hx₁, mul_le_mul_of_nonneg_right b'.error (mul_nonneg hh.le hr.le),
      mul_le_mul_of_nonneg_left hh' (by positivity : 0 ≤ 36 * (b : ℝ) * Z * D * Real.sqrt (2 * (b : ℝ)) * h)]
  · intro hh₀
    apply (mul_le_mul_iff_left₀ (by positivity : 0 < R * Real.sqrt Y)).mp
    apply (mul_le_mul_iff_left₀ hh).mp
    linarith only [hx₁, mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ x * (R * Real.sqrt Y)),
      mul_le_mul_of_nonneg_left hh₀ (by positivity : 0 ≤ 36 * (b : ℝ) * Z * D * Real.sqrt (2 * (b : ℝ)) * h),
      mul_le_mul_of_nonneg_right b'.radius hh.le]

theorem medium_capture_Q {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {Q : FormQuad} (hA : IsReduced a b Q.1) (hB : IsReduced a b Q.2.1)
    (hQ : IsFormQuadruple a b Q.1 Q.2.1 Q.2.2.1 Q.2.2.2)
    {X θ R Y T D U E H V ρ Z : ℝ} {Qset : Finset ℕ} {c : ℕ → ℕ}
    {W : Finset (ℤ × ℤ)} {f : ℤ × ℤ → ℂ}
    (p : BlockQ a b Q X θ R Y T D Qset c W f) (b' : MediumRangeQ b R Y D U E Z H V ρ) :
    CapturedQ Q Y D U E Z V ρ Qset W (fun t => t ∈ boxUnit) := by
  intro q hq t
  let A := wingsQ Q.2.2.2 q W D t
  have hq' := p.pos q hq
  have hz := b'.positive
  have hr := p.radius
  have hy := lt_trans (by positivity : 0 < 2 * (b : ℝ) * R * Z) b'.wide
  obtain ⟨hr₀, hr'⟩ := (p.moduli q hq).1
  rcases le_or_gt (A.card * (q : ℝ)) (Y / Z) with hsm | hsm
  · exact grouping_small hq' hsm
  have hn := (div_lt_iff₀ hz).mp hsm
  have hn' : Y < A.card * R * Z := hn.trans_le (by gcongr)
  have hm : 2 * b < A.card := by
    have h₁ : (2 * (b : ℝ)) * (R * Z) < A.card * (R * Z) := by linarith [b'.wide]
    exact_mod_cast (lt_of_mul_lt_mul_right h₁ (by positivity))
  have hbig : 162 * 2 * (b : ℝ) ^ 2 * Y * D < (A.card : ℝ) := by
    apply (mul_lt_mul_iff_left₀ (by positivity : 0 < R * Z)).mp
    have hthin := mul_lt_mul_of_pos_left b'.thin hy
    linarith only [hn', hthin]
  obtain ⟨d, hd, s, hs, hc, hx⟩ := medium_covering_turnQ ha hb hab hA hB hQ p
    (filter_subset _ _) p.width.le hm hbig (fun _ hw => wingsQ_near hw)
  apply lift_grouping_Q hq' hd hs
  intro j hj h heq hm'
  let u := centreLift q s j
  obtain ⟨hu, he'⟩ := lift_order hq' hd hs j
  rw [heq] at he'
  have hle : orderPoint u ≤ d * h := he' ▸ Nat.mul_le_mul_right h (Nat.le_of_dvd hd (order_min hs))
  have hhr : h ≤ q := Nat.le_of_dvd hq' (heq ▸ Nat.gcd_dvd_right _ _)
  have hhu : h ≤ orderPoint u := Nat.le_of_dvd hu (heq ▸ Nat.gcd_dvd_left _ _)
  have hh : 0 < h := heq ▸ Nat.gcd_pos_of_pos_right _ hq'
  rw [← lift_displacement hq' t s j] at hx
  obtain ⟨hu', hd', hsmall, hnear⟩ := medium_charge_bound_Q hb b' hr p.width
    (by exact_mod_cast (show 0 < A.card by omega) : 0 < (A.card : ℝ)) (Nat.cast_le.mpr hhu)
    (Nat.cast_pos.mpr hh) (Nat.cast_le.mpr hhr) hr' hr₀ (displacement_pos _ _)
    (by exact_mod_cast hle) hc hx hm'
  exact exceptional_of_lift_Q b'.low hq' (mem_filter.mp hj).2
    ⟨hu, (order_spec (Nat.mul_pos hd hq') (order_translate hq' hs j)).2.1, hu', hd'⟩
    heq (Or.inl hsmall) hnear

-- ShortGeometry for fixed quadruple Q

def covered (P σ : ℝ) (t : ℝ × ℝ) : Prop :=
  t ∈ boxUnit ∧ ∃ u : ℕ, 0 < u ∧ (u : ℝ) ≤ P ∧
    ∃ a : ℝ × ℝ, RationalPoint u a ∧ displacement t a ≤ σ

structure ShortRangeQ (b : ℕ) (R Y D U E Z H V ρ P σ : ℝ) : Prop where
  positive : 0 < Z
  width : 0 < σ
  order : P ≤ U
  error : P * σ ≤ E
  radius : σ ≤ ρ
  unique : 2 * P * (P * (σ * R)) < 1
  lock : P * (2 * Real.sqrt (2 * (b : ℝ) * Y) * (σ * R) + D) < 1
  low : LowOrdersQ b Y U Z H V

lemma covered_preimage {R P σ : ℝ} {q : ℕ} {t : ℝ × ℝ} (hq : 0 < q) (hr : (q : ℝ) ≤ R)
    (hσ : 0 < σ) (j : ℕ × ℕ) (hj : covered P σ (t + point q j)) :
    ∃ s : ℝ × ℝ,
      NearCentre (q • t) P (P * (σ * R)) s ∧ (orderPoint (centreLift q s j) : ℝ) ≤ P ∧
        displacement (t + point q j) (centreLift q s j) ≤ σ ∧ displacement (q • t) s ≤ σ * R := by
  obtain ⟨_, u, hu, hu', a, ha, hd⟩ := hj
  let s := q • (a - point q j)
  have he : centreLift q s j = a := by
    have h (x y : ℝ) : (q : ℝ)⁻¹ * (q * (x - y)) + y = x := by field_simp; ring
    rw [Prod.ext_iff]
    simp only [centreLift, s, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_sub, Prod.snd_sub]
    simp only [smul_eq_mul, nsmul_eq_mul, h, and_self]
  have hs : RationalPoint u s := by
    have h (x : ℝ) (k : ℕ) (hx : whole (u * x)) : whole (u * (q * (x - k / (q : ℝ)))) := by
      have hk : whole (u * (k : ℝ)) := ⟨(u : ℤ) * k, by push_cast; rfl⟩
      convert (hx.nat_mul q).sub hk using 1; field_simp
    simp only [RationalPoint, s, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, point]
    simp only [nsmul_eq_mul]
    exact ⟨h _ _ ha.1, h _ _ ha.2⟩
  obtain ⟨hp, hrat, hdiv⟩ := order_spec hu hs
  have hle : (orderPoint s : ℝ) ≤ P := (Nat.cast_le.mpr (Nat.le_of_dvd hu hdiv)).trans hu'
  have hr' := (Nat.cast_pos.mpr hq).trans_le hr
  have hd' : displacement (q • t) s ≤ σ * R := by
    rw [← lift_displacement hq t s j, he]; gcongr
  refine ⟨s, ⟨hp, hrat, hle, mul_le_mul hle hd' (displacement_pos _ _)
    ((Nat.cast_nonneg _).trans hle)⟩, ?_, ?_, hd'⟩
  · rw [he]; exact (Nat.cast_le.mpr (Nat.le_of_dvd hu (order_min ha))).trans hu'
  · rwa [he]

lemma unique_centre {t s a : ℝ × ℝ} {P E : ℝ} (hs : NearCentre t P E s) (ha : NearCentre t P E a)
    (hu : 2 * P * E < 1) : s = a := by
  obtain ⟨hx, hy⟩ := crossLabel_coords hs ha
  have hp := hs.1
  have hp' := ha.1
  have hn : (orderPoint s : ℝ) * orderPoint a ≠ 0 := by positivity
  exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp (hx.1.small (hx.2.trans_lt hu))).resolve_left hn)).symm
    (sub_eq_zero.mp ((mul_eq_zero.mp (hy.1.small (hy.2.trans_lt hu))).resolve_left hn)).symm

lemma lock_dot_Q {M P σ D : ℝ} {d : ℕ} {t s : ℝ × ℝ} (hd : 0 < d) (hd' : (d : ℝ) ≤ P)
    (hs : RationalPoint d s) (ht : displacement t s ≤ σ) {w : ℤ × ℤ}
    (hw : |(w.1 : ℝ)| ≤ M ∧ |(w.2 : ℝ)| ≤ M)
    (hn : NearInteger D (phaseDot w t)) (hlock : P * (2 * M * σ + D) < 1) :
    whole (phaseDot w s) := by
  obtain ⟨k, hk⟩ := hn
  have hM : 0 ≤ M := (abs_nonneg _).trans hw.1
  have hσ := (displacement_pos _ _).trans ht
  have hi : whole (d * (phaseDot w s - k)) := by
    have h : whole (d * (k : ℝ)) := ⟨(d : ℤ) * k, by push_cast; rfl⟩
    convert ((hs.1.int_mul w.1).add (hs.2.int_mul w.2)).sub h using 1; unfold phaseDot; ring
  refine ⟨k, sub_eq_zero.mp ((mul_eq_zero.mp (hi.small ?_)).resolve_left (by positivity))⟩
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)]
  apply lt_of_le_of_lt _ hlock
  refine mul_le_mul hd' ?_ (abs_nonneg _) ((Nat.cast_nonneg _).trans hd')
  rw [show phaseDot w s - k = phaseDot w t - k -
    (w.1 * (t.1 - s.1) + w.2 * (t.2 - s.2)) by unfold phaseDot; ring, add_comm _ D]
  refine (abs_sub _ _).trans (add_le_add hk ((abs_add_le _ _).trans ?_))
  rw [abs_mul, abs_mul, two_mul, add_mul]
  exact add_le_add (mul_le_mul hw.1 (max_le_iff.mp ht).1 (abs_nonneg _) hM)
    (mul_le_mul hw.2 (max_le_iff.mp ht).2 (abs_nonneg _) hM)

lemma whole_order_Q {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {Q : FormQuad} (hA : IsReduced a b Q.1) (hB : IsReduced a b Q.2.1)
    (hQ : IsFormQuadruple a b Q.1 Q.2.1 Q.2.2.1 Q.2.2.2)
    {X θ R Y T D : ℝ} {Qset : Finset ℕ} {c : ℕ → ℕ}
    {W B : Finset (ℤ × ℤ)} {f : ℤ × ℤ → ℂ} {s : ℝ × ℝ}
    (p : BlockQ a b Q X θ R Y T D Qset c W f) (hBW : B ⊆ W) (hc : 2 * b < B.card)
    (hs : ∀ w ∈ B, whole (phaseDot (turnQ Q.2.2.2 w) s)) :
    (B.card : ℝ) * orderPoint s ≤ 36 * (b : ℝ) ^ 3 * Y := by
  have hn (w : ℤ × ℤ) (hw : w ∈ B) : NearInteger 0 (phaseDot (turnQ Q.2.2.2 w) s) := by
    obtain ⟨k, hk⟩ := hs w hw
    exact ⟨k, by rw [hk, sub_self, abs_zero]⟩
  have hpos : 0 < (B.card : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨d, hd, u, hu, hm, hx⟩ := medium_covering_turnQ ha hb hab hA hB hQ p hBW le_rfl hc
    (by simpa using hpos) hn
  rw [mul_zero] at hx
  have heq : s = u := displacement_zero (nonpos_of_mul_nonpos_right hx (by positivity))
  rw [heq]
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_of_dvd hd (order_min hu)))
    (by positivity)).trans hm

lemma short_order_Q {b : ℕ} {Y Z m u d h : ℝ} (hz : 0 < Z) (hm : Y / Z < m * h) (hh : 0 ≤ h)
    (hu : d * h = u) (hbnd : 2 * (b : ℝ) < m → m * d ≤ 36 * (b : ℝ) ^ 3 * Y) :
    u ≤ 36 * (b : ℝ) ^ 3 * Z * h ^ 2 ∨ Y ≤ 2 * (b : ℝ) * Z * h := by
  have hm' := (div_lt_iff₀ hz).mp hm
  rcases le_or_gt m (2 * (b : ℝ)) with hc | hc
  · right; linarith only [hm', mul_le_mul_of_nonneg_right hc (mul_nonneg hz.le hh)]
  · left; rw [← hu, sq, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hh
    have hm_pos : 0 < m := lt_of_le_of_lt (by positivity : 0 ≤ 2 * (b : ℝ)) hc
    exact (mul_le_mul_iff_right₀ hm_pos).mp
      (by linarith only [mul_le_mul_of_nonneg_left hm'.le (by positivity : 0 ≤ 36 * (b : ℝ) ^ 3), hbnd hc])

theorem short_capture_Q {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {Q : FormQuad} (hA : IsReduced a b Q.1) (hB : IsReduced a b Q.2.1)
    (hQ : IsFormQuadruple a b Q.1 Q.2.1 Q.2.2.1 Q.2.2.2)
    {X θ R Y T D U E H P Z V ρ σ : ℝ} {Qset : Finset ℕ} {c : ℕ → ℕ}
    {W : Finset (ℤ × ℤ)} {f : ℤ × ℤ → ℂ}
    (p : BlockQ a b Q X θ R Y T D Qset c W f) (b' : ShortRangeQ b R Y D U E Z H V ρ P σ) :
    CapturedQ Q Y D U E Z V ρ Qset W (covered P σ) := by
  intro q hq t
  let S := selections q (covered P σ) t
  let A := wingsQ Q.2.2.2 q W D t
  have hq' := p.pos q hq
  rcases S.eq_empty_or_nonempty with he | ⟨k, hk⟩
  · change Grouping _ _ _ _ _ _ _ _ _ S
    rw [he]
    exact ⟨fun _ => q, by simp, fun d _ i hi => by simp at hi, by simp⟩
  have hpre (j : ℕ × ℕ) (hj : j ∈ S) := covered_preimage hq' (p.moduli q hq).1.2 b'.width j
    (show covered P σ (t + point q j) from (mem_filter.mp hj).2)
  obtain ⟨s, hs, _, _, hd⟩ := hpre k hk
  have he (w : ℤ × ℤ) (hw : w ∈ A) : whole (phaseDot (turnQ Q.2.2.2 w) s) :=
    lock_dot_Q hs.1 hs.2.2.1 hs.2.1 hd
      (turnQ_coords ha hb hab hA hB hQ (p.norms w (mem_filter.mp hw).1).2.1)
      (wingsQ_near hw) b'.lock
  apply lift_grouping_Q hq' hs.1 hs.2.1
  intro j hj h heq hm
  obtain ⟨u, hu, hu', hx, _⟩ := hpre j hj
  obtain rfl := unique_centre hs hu b'.unique
  obtain ⟨hp, horder⟩ := lift_order hq' hs.1 hs.2.1 j
  rw [heq] at horder
  have hh : 1 ≤ h := heq ▸ Nat.gcd_pos_of_pos_right _ hq'
  have hsize := short_order_Q (b := b) (m := A.card) b'.positive hm (Nat.cast_nonneg h)
    (show (orderPoint s : ℝ) * h = orderPoint (centreLift q s j) by exact_mod_cast horder)
    (fun hc => whole_order_Q ha hb hab hA hB hQ p (filter_subset _ _) (by exact_mod_cast hc) he)
  have hbound := mul_le_mul hu' hx (displacement_pos _ _) ((Nat.cast_nonneg _).trans hu')
  have he' := (hbound.trans b'.error).trans (le_mul_of_one_le_right
    ((mul_nonneg (Nat.cast_nonneg _) (displacement_pos _ _)).trans (hbound.trans b'.error))
    (Nat.one_le_cast.mpr hh))
  exact exceptional_of_lift_Q b'.low hq' (mem_filter.mp hj).2.1 ⟨hp,
    (order_spec (Nat.mul_pos hs.1 hq') (order_translate hq' hs.2.1 j)).2.1, hu'.trans b'.order, he'⟩
    heq hsize (fun _ => hx.trans b'.radius)

-- DenseRows for fixed quadruple Q

structure RowsRangeQ (b : ℕ) (R Y D F Z P σ : ℝ) : Prop where
  saving : 1 ≤ Z
  loss : 128 * (b : ℝ) * Z ≤ F
  side : F ^ 2 ≤ Real.sqrt (2 * (b : ℝ) * Y)
  narrow : 6 * F ^ 2 * D * R ^ 2 < 1
  close : 10 * D * Real.sqrt (2 * (b : ℝ) * Y) * R * F ^ 4 < 1
  order : R * F ^ 4 ≤ P
  error : 64 * (b : ℝ) * D * Z ≤ σ * Real.sqrt (2 * (b : ℝ) * Y) * R
  divisors : ∀ n : ℕ, 0 < n → (n : ℝ) ≤ F ^ 2 * R * R → tau n ≤ F

lemma half_floor {x : ℝ} (hx : 1 ≤ x) : x ≤ 2 * (⌊x⌋₊ : ℝ) := by
  have h₁ : 1 ≤ (⌊x⌋₊ : ℝ) := Nat.one_le_cast.mpr (Nat.floor_pos.mpr hx)
  linarith [Nat.lt_floor_add_one x]

lemma row_losses {B F Z : ℝ} (hz : 1 ≤ Z) (hf : 64 * Z ≤ F) (hb : F ^ 2 ≤ B) :
    0 < ⌊B / (4 * Z)⌋₊ ∧
    (↑(2 * (⌊F⌋₊ * ((2 * ⌊B⌋₊ / ⌊F ^ 2⌋₊ + 1) * (2 * ⌊B⌋₊ + 1)))) : ℝ) ≤ B ^ 2 / Z ∧
    (↑(⌊B / (4 * Z)⌋₊ * (2 * ⌊B⌋₊ + 1)) : ℝ) ≤ B ^ 2 / Z := by
  have hp : 0 < Z := by linarith
  have hF : 1 ≤ F := by linarith
  have hF' := one_le_pow₀ hF (n := 2)
  have hB := hF'.trans hb
  have hB' : 0 < B := by linarith
  have hl : 1 ≤ B / (4 * Z) := (one_le_div (by positivity)).mpr (by nlinarith)
  have he : (↑(2 * ⌊B⌋₊ + 1) : ℝ) ≤ 3 * B := by push_cast; linarith [Nat.floor_le hB'.le]
  have hh : 0 < (⌊F ^ 2⌋₊ : ℝ) := Nat.cast_pos.mpr (Nat.floor_pos.mpr hF')
  have hq : (↑(2 * ⌊B⌋₊ / ⌊F ^ 2⌋₊ + 1) : ℝ) ≤ 5 * B / F ^ 2 := by
    rw [Nat.cast_add, Nat.cast_one]
    refine (add_le_add_left Nat.cast_div_le _).trans ?_
    rw [Nat.cast_mul, Nat.cast_ofNat, le_div_iff₀ (by positivity)]
    have hdiv : 2 * (⌊B⌋₊ : ℝ) / ⌊F ^ 2⌋₊ * F ^ 2 ≤ 4 * B := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hh]
      nlinarith only [mul_le_mul_of_nonneg_left (half_floor hF') hB'.le,
        mul_le_mul_of_nonneg_right (Nat.floor_le hB'.le) (sq_nonneg F)]
    linarith
  refine ⟨Nat.floor_pos.mpr hl, ?_, ?_⟩
  · rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_mul]
    refine le_trans (show _ ≤ 2 * (F * (5 * B / F ^ 2 * (3 * B))) by
      gcongr; exact Nat.floor_le (by linarith)) ?_
    have hfp : 0 < F := by linarith
    field_simp; linarith
  · rw [Nat.cast_mul]
    refine (mul_le_mul (Nat.floor_le (by positivity)) he (by positivity) (by positivity)).trans ?_
    field_simp; norm_num

lemma incident_approx_Q {a b : ℕ} {Q : FormQuad} {X R Y T D : ℝ} {Qset : Finset ℕ}
    {c : ℕ → ℕ} {W : Finset (ℤ × ℤ)} {f : ℤ × ℤ → ℂ} {t : ℝ × ℝ}
    (p : PacketQ a b Q X R Y T D Qset c W f) {w : ℤ × ℤ} (hi : incidentQ Q.2.2.2 Qset D w t) :
    ∃ r : ℚ, r.den ≤ ⌊R⌋₊ ∧
      |t.1 * (turnQ Q.2.2.2 w).1 + t.2 * (turnQ Q.2.2.2 w).2 - r| ≤ 2 * D / R := by
  obtain ⟨q, hq, hh⟩ := hi
  obtain ⟨k, hk⟩ := near_turn_Q.mp hh
  have hq' := p.pos q hq
  have hr := p.radius
  have hq₀ : 0 < (q : ℝ) := by positivity
  refine ⟨(k : ℚ) / q, (Nat.le_of_dvd hq' (Int.natCast_dvd_natCast.mp (by
    simpa only [Rat.divInt_eq_div, Int.cast_natCast] using Rat.den_dvd k q))).trans
      (Nat.le_floor (p.moduli q hq).1.2), ?_⟩
  push_cast
  rw [sub_div' hq₀.ne', abs_div, abs_of_pos hq₀, mul_comm _ (q : ℝ)]
  refine (div_le_div_of_nonneg_right hk hq₀.le).trans ((div_le_div_iff₀ hq₀ hr).mpr ?_)
  linarith only [mul_le_mul_of_nonneg_left (p.moduli q hq).1.1 p.width.le]

theorem rows_scarce_Q {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {Q : FormQuad} (hA : IsReduced a b Q.1) (hB : IsReduced a b Q.2.1)
    (hQ : IsFormQuadruple a b Q.1 Q.2.1 Q.2.2.1 Q.2.2.2)
    {X R Y T D F Z P σ : ℝ} {Qset : Finset ℕ} {c : ℕ → ℕ}
    {W : Finset (ℤ × ℤ)} {f : ℤ × ℤ → ℂ}
    (p : PacketQ a b Q X R Y T D Qset c W f) (b' : RowsRangeQ b R Y D F Z P σ) :
    scarceQ Q.2.2.2 (Y / Z) D Qset W (covered P σ) := by
  intro t ht hn
  let S := W.filter fun w => incidentQ Q.2.2.2 Qset D w t
  let B := Real.sqrt (2 * (b : ℝ) * Y)
  let Z' := 2 * (b : ℝ) * Z
  let H := ⌊F ^ 2⌋₊
  let L := ⌊B / (4 * Z')⌋₊
  let δ := 2 * D / R
  change (S.card : ℝ) ≤ _
  by_contra! hc
  apply hn
  have hr := p.radius
  have hd := p.width
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := Nat.one_le_cast.mpr hb
  have hz' : 1 ≤ Z' := by unfold Z'; nlinarith [b'.saving]
  have hf_loss : 64 * Z' ≤ F := by unfold Z'; linarith [b'.loss]
  have hf : 1 ≤ F := by linarith
  have hF := one_le_pow₀ hf (n := 2)
  have hB1 : 1 ≤ B := hF.trans b'.side
  have hB_pos : 0 < B := by linarith
  have hh := Nat.floor_pos.mpr hF
  have hδ : 0 < δ := by unfold δ; positivity
  have hnr : 3 * (H : ℝ) * δ * ⌊R⌋₊ ^ 3 < 1 := by
    refine lt_of_le_of_lt ?_ b'.narrow
    calc
      _ ≤ 3 * F ^ 2 * δ * R ^ 3 := by unfold H; gcongr <;> exact Nat.floor_le (by positivity)
      _ = _ := by unfold δ; field_simp; ring
  have hord : (↑(⌊R⌋₊ * H * H) : ℝ) ≤ R * F ^ 4 := by
    rw [Nat.cast_mul, Nat.cast_mul, show R * F ^ 4 = R * F ^ 2 * F ^ 2 by ring]
    unfold H; gcongr <;> exact Nat.floor_le (by positivity)
  have hclose : (2 * δ * ⌊B⌋₊ + 2 * δ * ⌊B⌋₊ + δ) * ↑(⌊R⌋₊ * H * H) * ⌊R⌋₊ < 1 := by
    refine lt_of_le_of_lt ?_ b'.close
    have he : 2 * δ * ⌊B⌋₊ + 2 * δ * ⌊B⌋₊ + δ ≤ 5 * δ * B := by
      nlinarith [mul_le_mul_of_nonneg_left (Nat.floor_le hB_pos.le) hδ.le]
    calc
      _ ≤ 5 * δ * B * (R * F ^ 4) * R := by gcongr; exact Nat.floor_le hr.le
      _ = _ := by unfold δ B; field_simp; ring
  have hdiv (n : ℕ) (hn : 0 < n) (h : n ≤ H * ⌊R⌋₊ * ⌊R⌋₊) : n.divisors.card ≤ ⌊F⌋₊ := by
    apply Nat.le_floor; apply b'.divisors n hn
    refine (Nat.cast_le.mpr h).trans ?_
    unfold H; push_cast; gcongr <;> exact Nat.floor_le (by positivity)
  have hxy (w : ℤ × ℤ) (hw : w ∈ S) :
      |(turnQ Q.2.2.2 w).1| ≤ (⌊B⌋₊ : ℤ) ∧ |(turnQ Q.2.2.2 w).2| ≤ (⌊B⌋₊ : ℤ) := by
    have h {k : ℤ} (hk : |(k : ℝ)| ≤ B) : |k| ≤ (⌊B⌋₊ : ℤ) := by
      rw [← Int.natCast_natAbs]; exact_mod_cast Nat.le_floor (by simpa using hk : (k.natAbs : ℝ) ≤ B)
    have he := turnQ_coords ha hb hab hA hB hQ (p.norms w (mem_filter.mp hw).1).2.1
    exact ⟨h he.1, h he.2⟩
  choose! r hden he using fun w (hw : w ∈ S) =>
    incident_approx_Q p (show incidentQ Q.2.2.2 Qset D w t from (mem_filter.mp hw).2)
  obtain ⟨hl, h₁, h₂⟩ := row_losses hz' hf_loss b'.side
  have hBsq_Z : B ^ 2 / Z' = Y / Z := by
    have h1 : B ^ 2 = 2 * (b : ℝ) * Y := Real.sq_sqrt (by have := p.norm; positivity)
    rw [h1]; unfold Z'; field_simp
  rw [hBsq_Z] at h₁ h₂
  have h1_lt : 2 * (⌊F⌋₊ * ((2 * ⌊B⌋₊ / H + 1) * (2 * ⌊B⌋₊ + 1))) < S.card :=
    Nat.cast_lt.mp (h₁.trans_lt hc)
  have h2_lt : L * (2 * ⌊B⌋₊ + 1) < S.card :=
    Nat.cast_lt.mp (h₂.trans_lt hc)
  obtain ⟨u, hu, hu', x₀, y₀, hx₀, hy₀, _⟩ := direction_covering S (fun w => (turnQ Q.2.2.2 w).1)
    (fun w => (turnQ Q.2.2.2 w).2) r hδ.le hnr hclose hh (Nat.floor_pos.mpr hf) hdiv
    (turnQ_injective ha hb hab hQ).injOn
    (fun w hw => (hxy w hw).1) (fun w hw => (hxy w hw).2) hden he h1_lt hl h2_lt
  have hZ'_pos : 0 < Z' := by unfold Z'; have := b'.saving; positivity
  have hl' : 1 ≤ B / (4 * Z') := (one_le_div (by positivity)).mpr (by
    have h : F ^ 2 ≤ B := b'.side; nlinarith)
  have hl₀ : 0 < (L : ℝ) := Nat.cast_pos.mpr hl
  have hσ : 2 * δ ≤ σ * L := by
    have hσ_pos : 0 < σ := pos_of_mul_pos_left (pos_of_mul_pos_left
      ((by have := b'.saving; positivity : 0 < 64 * (b : ℝ) * D * Z).trans_le b'.error) hr.le) hB_pos.le
    have hB' : B ≤ 8 * L * Z' := by
      linarith only [(div_le_iff₀ (by positivity : 0 < 4 * Z')).mp (half_floor hl')]
    apply (mul_le_mul_iff_left₀ (by positivity : 0 < 8 * Z' * R)).mp
    have he' : 2 * δ * (8 * Z' * R) = 64 * (b : ℝ) * D * Z := by unfold δ Z'; field_simp; ring
    rw [he']; apply b'.error.trans
    change σ * B * R ≤ _
    linarith only [mul_le_mul_of_nonneg_left hB' (by positivity : 0 ≤ σ * R)]
  refine ⟨ht, u, hu, (Nat.cast_le.mpr hu').trans (hord.trans b'.order),
    (x₀ / (u : ℝ), y₀ / (u : ℝ)), ?_, ?_⟩
  · exact ⟨⟨x₀, by dsimp; field_simp⟩, ⟨y₀, by dsimp; field_simp⟩⟩
  · exact max_le ((mul_le_mul_iff_left₀ hl₀).mp (hx₀.trans hσ))
      ((mul_le_mul_iff_left₀ hl₀).mp (hy₀.trans hσ))

-- Section 4: Scales wiring and packet_saving_Q

def formConst (a b : ℕ) : ℝ := 1000000 * (repConst a b + 1) ^ 2 * ((a * b + 1 : ℕ) : ℝ) ^ 8

lemma formConst_ge {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    1000000 ≤ formConst a b ∧ repConst a b ≤ formConst a b ∧ (b : ℝ) ^ 4 ≤ formConst a b := by
  have hrc := (repConst_pos ha hb).le
  have hab1 : (1 : ℝ) ≤ ((a * b + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ a * b + 1)
  have hb_le : (b : ℝ) ≤ ((a * b + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show b ≤ a * b + 1 by nlinarith)
  have h1 : (1 : ℝ) ≤ (repConst a b + 1) ^ 2 := one_le_pow₀ (by linarith)
  have h2 : (1 : ℝ) ≤ ((a * b + 1 : ℕ) : ℝ) ^ 8 := one_le_pow₀ hab1
  have h3 : repConst a b ≤ (repConst a b + 1) ^ 2 := by nlinarith
  have h4 : (b : ℝ) ^ 4 ≤ ((a * b + 1 : ℕ) : ℝ) ^ 8 :=
    (pow_le_pow_left₀ (by positivity) hb_le 4).trans (pow_le_pow_right₀ hab1 (by decide))
  refine ⟨?_, ?_, ?_⟩ <;> unfold formConst <;> nlinarith

set_option maxRecDepth 4096 in
lemma Scales.low_bound_Q {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {X R A B F L : ℝ}
    (s : Scales X R A B F L) (hL : formConst a b ≤ L) {u h : ℕ} (hu : 0 < u)
    (hu' : (u : ℝ) ≤ F ^ 4 * R ^ 2) (hh : 1 ≤ h)
    (he : (u : ℝ) ≤ 36 * (b : ℝ) ^ 3 * L ^ 20 * (h : ℝ) ^ 2 ∨
      B ^ 2 ≤ 2 * (b : ℝ) * L ^ 20 * (h : ℝ)) :
    L ^ 20 * tau u ≤ (h : ℝ) ∨ (u : ℝ) ≤ L ^ 320 ∧ (h : ℝ) ≤ L ^ 140 := by
  obtain ⟨hl, hf, hb1, _, _, _⟩ := s.ones
  have ht := s.divisor _ hu (hu'.trans s.small)
  have hh' : 0 < (h : ℝ) := by positivity
  have hb4 : (b : ℝ) ^ 4 ≤ L := (formConst_ge ha hb).2.2.trans hL
  have hb3 : (b : ℝ) ^ 3 ≤ L :=
    (pow_le_pow_right₀ (Nat.one_le_cast.mpr hb) (by decide : 3 ≤ 4)).trans hb4
  have hb_le : (b : ℝ) ≤ L :=
    (le_self_pow₀ (Nat.one_le_cast.mpr hb) (by decide : (4 : ℕ) ≠ 0)).trans hb4
  rcases he with h₁ | h₁
  · rcases le_or_gt (h : ℝ) (L ^ 140) with h₂ | h₂
    · right; refine ⟨h₁.trans ?_, h₂⟩
      calc
        _ ≤ 36 * L * L ^ 20 * (L ^ 140) ^ 2 := by gcongr
        _ = 36 * L ^ 301 := by ring
        _ ≤ _ := pow_coeff s.log (by norm_num) (by decide)
    left
    apply le_of_pow_le_pow_left₀ (n := 4) (by decide) hh'.le
    rw [mul_pow]
    calc
      _ ≤ (L ^ 20) ^ 4 * (L * (36 * L * L ^ 20 * (h : ℝ) ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ((s.quarter u hu (hu'.trans s.small)).trans ?_) (by positivity)
        refine mul_le_mul_of_nonneg_left (h₁.trans ?_) (by positivity)
        gcongr
      _ = 36 * L ^ 102 * (h : ℝ) ^ 2 := by ring
      _ ≤ (h : ℝ) ^ 2 * (h : ℝ) ^ 2 := by
        exact mul_le_mul_of_nonneg_right
          ((pow_coeff s.log (by norm_num) (by decide : 102 < 140)).trans
            (h₂.le.trans (le_self_pow₀ (Nat.one_le_cast.mpr hh) (by decide)))) (sq_nonneg _)
      _ = _ := by ring
  · left
    have he : 2 * L ^ 41 * F ^ 1 ≤ F ^ 5 :=
      s.absorb 41 1 5 2 (by norm_num) (by decide) (by decide)
    rw [pow_one] at he
    have he' := (he.trans s.side).trans (le_self_pow₀ hb1 (by decide : (2 : ℕ) ≠ 0))
    have h1' : B ^ 2 ≤ 2 * L ^ 21 * (h : ℝ) := by
      refine h₁.trans ?_
      calc
        2 * (b : ℝ) * L ^ 20 * (h : ℝ) ≤ 2 * L * L ^ 20 * (h : ℝ) := by gcongr
        _ = 2 * L ^ 21 * (h : ℝ) := by ring
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < 2 * L ^ 21)).mp
    linarith only [he', h1', mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2 * L ^ 41)]

private lemma sqrt_le_self_of_one_le {x : ℝ} (hx : 1 ≤ x) : Real.sqrt x ≤ x :=
  (Real.sqrt_le_left (by linarith)).mpr (by nlinarith)

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma Scales.long_Q {a b : ℕ} (_ha : 0 < a) (hb : 0 < b) {X R A B F L : ℝ}
    (s : Scales X R A B F L) (_hL : formConst a b ≤ L) (h : R * L ^ 16 < B) :
    LongRangeQ b R (B ^ 2) (packetWidth R A B L) (4 * Real.sqrt (2 * (b : ℝ)) * B / R)
      (L ^ 10) (L ^ 20) (L ^ 30 * R ^ 2 / A) (L ^ 320) (L ^ 320 / A) := by
  obtain ⟨hl, hf, hb1, hr, ha1, _⟩ := s.ones
  have hb_ge1 : (1 : ℝ) ≤ (b : ℝ) := Nat.one_le_cast.mpr hb
  have hsq2b_ge1 : 1 ≤ Real.sqrt (2 * (b : ℝ)) :=
    (Real.le_sqrt zero_le_one (by positivity)).mpr (by linarith)
  refine ⟨?_, one_le_pow₀ hl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), mul_div_cancel₀ _ (by positivity)]
    linarith
  · rw [lt_div_iff₀ (by positivity)]
    have h1 : 4 * L ^ 10 * R ≤ R * L ^ 16 := by
      rw [mul_comm (4 * L ^ 10)]
      exact mul_le_mul_of_nonneg_left (pow_coeff s.log (by norm_num) (by decide)) (by positivity)
    have h2 : 4 * R * L ^ 16 < 4 * Real.sqrt (2 * (b : ℝ)) * B := by nlinarith
    nlinarith
  · exact pow_coeff s.log (by norm_num) (by decide)
  · unfold packetWidth; rw [mul_div_assoc', div_le_iff₀ (by positivity), one_mul]
    calc
      64 * (L ^ 10) ^ 2 * (L * R * B) = 64 * L ^ 21 * R * B := by ring
      _ ≤ F ^ 100 * R * B := by
        gcongr; simpa using s.absorb 21 0 100 64 (by norm_num) (by decide) (by decide)
      _ ≤ _ := s.width
  · unfold packetWidth
    rw [show 24 * (L ^ 10) ^ 2 * (L * R * B / A) = 24 * L ^ 21 * (R * B / A) by ring,
      show 4 * Real.sqrt (2 * (b : ℝ)) * B / R * (L ^ 30 * R ^ 2 / A) =
        (4 * Real.sqrt (2 * (b : ℝ)) * L ^ 30) * (R * B / A) by field_simp]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have h1 : 24 * L ^ 21 ≤ L ^ 30 := pow_coeff s.log (by norm_num) (by decide)
    have hL30 : 0 ≤ L ^ 30 := by positivity
    nlinarith
  · rw [mul_div_assoc', div_le_iff₀ (by positivity), one_mul]
    calc
      98304 * (L ^ 20) ^ 5 * (L ^ 30 * R ^ 2) = 98304 * L ^ 130 * R ^ 2 := by ring
      _ ≤ F ^ 100 * R * B := by
        have h1 : 98304 * L ^ 130 ≤ F ^ 100 := by
          simpa using s.absorb 130 0 100 98304 (by norm_num) (by decide) (by decide)
        have hR : R ≤ B := (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl)).trans h.le
        rw [sq, ← mul_assoc]; gcongr
      _ ≤ _ := s.width
  · rw [mul_pow, ← pow_mul, ← pow_mul]
    have h1 : (1024 : ℝ) ^ 2 ≤ L ^ 2 := by
      have : (1024 : ℝ) ≤ L := by linarith [s.log]
      nlinarith
    have h2 : L ^ 2 * L ^ 200 = L ^ 202 := by ring
    have h3 : L ^ 202 ≤ L ^ 320 := pow_le_pow_right₀ hl (by decide)
    calc
      (1024 : ℝ) ^ 2 * L ^ 200 ≤ L ^ 2 * L ^ 200 := by gcongr
      _ = L ^ 202 := h2
      _ ≤ L ^ 320 := h3
  · rw [show 36864 * (L ^ 20) ^ 5 * (L ^ 30 * R ^ 2 / A) / R ^ 2 =
        (36864 * L ^ 130) / A by field_simp]
    exact div_le_div_of_nonneg_right (pow_coeff s.log (by norm_num) (by decide)) (by positivity)

set_option maxRecDepth 4096 in
lemma Scales.crowd_Q {X R A B F L : ℝ} (s : Scales X R A B F L) (h : B ≤ R * L ^ 16) :
    Crowd R (F ^ 4 * R ^ 2) (F ^ 5 * R / A) F (L ^ 20) := by
  obtain ⟨hl, hf, hb, hr, ha, _⟩ := s.ones
  refine ⟨by positivity, by positivity, by positivity, by positivity, by positivity, ?_,
    fun u hu hu' => s.divisor u hu (hu'.trans s.small)⟩
  rw [show 6 * (F ^ 4 * R ^ 2) * (F ^ 5 * R / A * R) ^ 2 =
      (6 * F ^ 14 * R ^ 6) / A ^ 2 by ring, div_lt_one (by positivity)]
  have h1 : 6 * F ^ 14 ≤ F ^ 15 := by
    have := s.absorb 0 14 15 6 (by norm_num) (by decide) (by decide)
    simpa [pow_zero, mul_one] using this
  have hF2 : (2 : ℝ) ≤ F := by linarith [s.log, s.large]
  have hlt : F ^ 15 < (F ^ 90) ^ 2 := by
    have hpow : (F ^ 90) ^ 2 = F ^ 15 * F ^ 165 := by rw [← pow_mul, ← pow_add]
    rw [hpow]
    calc
      F ^ 15 = F ^ 15 * 1 := (mul_one _).symm
      _ < F ^ 15 * F ^ 165 := mul_lt_mul_of_pos_left
        (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (hF2.trans (le_self_pow₀ hf (by decide))))
        (by positivity)
  have hmid := pow_le_pow_left₀ (by positivity) (s.mid_size h) 2
  calc
    6 * F ^ 14 * R ^ 6 ≤ F ^ 15 * R ^ 6 := by gcongr
    _ < (F ^ 90) ^ 2 * R ^ 6 := mul_lt_mul_of_pos_right hlt (by positivity)
    _ = (F ^ 90 * R ^ 3) ^ 2 := by rw [mul_pow, ← pow_mul, ← pow_mul]
    _ ≤ A ^ 2 := hmid

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma Scales.medium_Q {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {X R A B F L : ℝ}
    (s : Scales X R A B F L) (hL : formConst a b ≤ L) (h : B ≤ R * L ^ 16)
    (hw : 2 * (b : ℝ) * R * L ^ 20 < B ^ 2) :
    MediumRangeQ b R (B ^ 2) (packetWidth R A B L) (F ^ 4 * R ^ 2) (F ^ 5 * R / A)
      (L ^ 20) (L ^ 140) (L ^ 320) (L ^ 320 / A) := by
  obtain ⟨hl, hf, hb1, hr, ha1, _⟩ := s.ones
  have hb4 : (b : ℝ) ^ 4 ≤ L := (formConst_ge ha hb).2.2.trans hL
  have hb_ge1 : (1 : ℝ) ≤ (b : ℝ) := Nat.one_le_cast.mpr hb
  have hb_le : (b : ℝ) ≤ L := (le_self_pow₀ hb_ge1 (by decide : (4 : ℕ) ≠ 0)).trans hb4
  have hb2 : (b : ℝ) ^ 2 ≤ L := (pow_le_pow_right₀ hb_ge1 (by decide : 2 ≤ 4)).trans hb4
  have hb3 : (b : ℝ) ^ 3 ≤ L := (pow_le_pow_right₀ hb_ge1 (by decide : 3 ≤ 4)).trans hb4
  have hsq2b : Real.sqrt (2 * (b : ℝ)) ≤ 2 * L :=
    (sqrt_le_self_of_one_le (by linarith)).trans (by linarith)
  refine ⟨by positivity, hw, ?_, ?_, ?_, ?_,
    fun u k hu hu' hk he => s.low_bound_Q ha hb hL hu hu' hk he⟩
  · unfold packetWidth; rw [mul_div_assoc', div_lt_iff₀ (by positivity), one_mul]
    calc
      324 * (b : ℝ) ^ 2 * R * L ^ 20 * (L * R * B)
          ≤ 324 * L * R * L ^ 20 * (L * R * B) := by gcongr
      _ = 324 * L ^ 22 * R ^ 2 * B := by ring
      _ ≤ 324 * L ^ 22 * R ^ 2 * (R * L ^ 16) := by gcongr
      _ = 324 * L ^ 38 * R ^ 3 := by ring
      _ < F ^ 90 * R ^ 3 := by
        have h1 : 324 * L ^ 38 < F ^ 90 := by
          have h2 : 324 * L ^ 38 ≤ F ^ 1 := by
            simpa using s.absorb 38 0 1 324 (by norm_num) (by decide) (by decide)
          have hF2 : (2 : ℝ) ≤ F := by linarith [s.log, s.large]
          have h3 : F ^ 1 < F ^ 90 := by
            rw [pow_one]
            calc
              F = F * 1 := (mul_one F).symm
              _ < F * F ^ 89 := mul_lt_mul_of_pos_left
                (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (hF2.trans (le_self_pow₀ hf (by decide))))
                (by positivity)
              _ = F ^ 90 := by ring
          exact h2.trans_lt h3
        exact mul_lt_mul_of_pos_right h1 (by positivity)
      _ ≤ A := s.mid_size h
  · calc
      36 * (b : ℝ) ^ 3 * L ^ 20 * R ^ 2 ≤ 36 * L * L ^ 20 * R ^ 2 := by gcongr
      _ = 36 * L ^ 21 * R ^ 2 := by ring
      _ ≤ F ^ 4 * R ^ 2 := by
        gcongr; simpa using s.absorb 21 0 4 36 (by norm_num) (by decide) (by decide)
  · rw [Real.sqrt_sq (by positivity), packetWidth,
      show 36 * (b : ℝ) * L ^ 20 * (L * R * B / A) * Real.sqrt (2 * (b : ℝ)) =
        (36 * (b : ℝ) * Real.sqrt (2 * (b : ℝ)) * L ^ 21) * (R * B / A) by ring,
      show F ^ 5 * R / A * B = F ^ 5 * (R * B / A) by ring]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    calc
      36 * (b : ℝ) * Real.sqrt (2 * (b : ℝ)) * L ^ 21
          ≤ 36 * L * (2 * L) * L ^ 21 := by gcongr
      _ = 72 * L ^ 23 := by ring
      _ ≤ F ^ 5 := by simpa using s.absorb 23 0 5 72 (by norm_num) (by decide) (by decide)
  · rw [Real.sqrt_sq (by positivity), packetWidth,
      show 36 * (b : ℝ) * L ^ 20 * (L * R * B / A) * Real.sqrt (2 * (b : ℝ)) * L ^ 140 =
        (36 * (b : ℝ) * Real.sqrt (2 * (b : ℝ)) * L ^ 161) * (R * B / A) by ring,
      show L ^ 320 / A * R * B = L ^ 320 * (R * B / A) by ring]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    calc
      36 * (b : ℝ) * Real.sqrt (2 * (b : ℝ)) * L ^ 161
          ≤ 36 * L * (2 * L) * L ^ 161 := by gcongr
      _ = 72 * L ^ 163 := by ring
      _ ≤ L ^ 320 := pow_coeff s.log (by norm_num) (by decide)

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma Scales.short_Q {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {X R A B F L : ℝ}
    (s : Scales X R A B F L) (hL : formConst a b ≤ L) (h : B ≤ R * L ^ 16) :
    ShortRangeQ b R (B ^ 2) (packetWidth R A B L) (F ^ 4 * R ^ 2) (F ^ 5 * R / A)
      (L ^ 20) (L ^ 140) (L ^ 320) (L ^ 320 / A) (R * F ^ 4) (L ^ 25 / A) := by
  obtain ⟨hl, hf, hb1, hr, ha1, _⟩ := s.ones
  have hb4 : (b : ℝ) ^ 4 ≤ L := (formConst_ge ha hb).2.2.trans hL
  have hb_ge1 : (1 : ℝ) ≤ (b : ℝ) := Nat.one_le_cast.mpr hb
  have hb_le : (b : ℝ) ≤ L := (le_self_pow₀ hb_ge1 (by decide : (4 : ℕ) ≠ 0)).trans hb4
  have hsq2b : Real.sqrt (2 * (b : ℝ)) ≤ 2 * L :=
    (sqrt_le_self_of_one_le (by linarith)).trans (by linarith)
  refine ⟨by positivity, by positivity, ?_, ?_, ?_, ?_, ?_,
    fun u k hu hu' hk he => s.low_bound_Q ha hb hL hu hu' hk he⟩
  · rw [sq, mul_comm R]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hr) (by positivity)
  · rw [show R * F ^ 4 * (L ^ 25 / A) = (1 * L ^ 25 * F ^ 4) * (R / A) by ring,
      show F ^ 5 * R / A = F ^ 5 * (R / A) by ring]
    exact mul_le_mul_of_nonneg_right
      (s.absorb 25 4 5 1 (by norm_num) (by decide) (by decide)) (by positivity)
  · exact div_le_div_of_nonneg_right (pow_le_pow_right₀ hl (by decide)) (by positivity)
  · rw [show 2 * (R * F ^ 4) * (R * F ^ 4 * (L ^ 25 / A * R)) =
        ((2 * L ^ 25 * F ^ 8) * R ^ 3) / A by ring, div_lt_one (by positivity)]
    calc
      (2 * L ^ 25 * F ^ 8) * R ^ 3 ≤ F ^ 9 * R ^ 3 := by
        gcongr; exact s.absorb 25 8 9 2 (by norm_num) (by decide) (by decide)
      _ < F ^ 90 * R ^ 3 := by
        have hF2 : (2 : ℝ) ≤ F := by linarith [s.log, s.large]
        have hlt : F ^ 9 < F ^ 90 := by
          calc
            F ^ 9 = F ^ 9 * 1 := (mul_one _).symm
            _ < F ^ 9 * F ^ 81 := mul_lt_mul_of_pos_left
              (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (hF2.trans (le_self_pow₀ hf (by decide))))
              (by positivity)
            _ = F ^ 90 := by ring
        exact mul_lt_mul_of_pos_right hlt (by positivity)
      _ ≤ A := s.mid_size h
  · rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), packetWidth,
      show R * F ^ 4 * (2 * (Real.sqrt (2 * (b : ℝ)) * B) * (L ^ 25 / A * R) + L * R * B / A) =
        (R * F ^ 4 * ((2 * Real.sqrt (2 * (b : ℝ)) * L ^ 25 + L) * R * B)) / A by ring,
      div_lt_one (by positivity)]
    calc
      R * F ^ 4 * ((2 * Real.sqrt (2 * (b : ℝ)) * L ^ 25 + L) * R * B)
          ≤ R * F ^ 4 * ((2 * (2 * L) * L ^ 25 + L) * R * (R * L ^ 16)) := by gcongr
      _ ≤ R * F ^ 4 * ((5 * L ^ 26) * R * (R * L ^ 16)) := by
        have hL1 : L ≤ L ^ 26 := le_self_pow₀ hl (by decide)
        gcongr; linarith
      _ = (5 * L ^ 42 * F ^ 4) * R ^ 3 := by ring
      _ ≤ F ^ 5 * R ^ 3 := by gcongr; exact s.absorb 42 4 5 5 (by norm_num) (by decide) (by decide)
      _ < F ^ 90 * R ^ 3 := by
        have hF2 : (2 : ℝ) ≤ F := by linarith [s.log, s.large]
        have hlt : F ^ 5 < F ^ 90 := by
          calc
            F ^ 5 = F ^ 5 * 1 := (mul_one _).symm
            _ < F ^ 5 * F ^ 85 := mul_lt_mul_of_pos_left
              (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (hF2.trans (le_self_pow₀ hf (by decide))))
              (by positivity)
            _ = F ^ 90 := by ring
        exact mul_lt_mul_of_pos_right hlt (by positivity)
      _ ≤ A := s.mid_size h

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma Scales.rows_Q {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {X R A B F L : ℝ}
    (s : Scales X R A B F L) (hL : formConst a b ≤ L) (h : B ≤ R * L ^ 16)
    (hw : B ^ 2 ≤ 2 * (b : ℝ) * R * L ^ 20) :
    RowsRangeQ b R (B ^ 2) (packetWidth R A B L) F (L ^ 20) (R * F ^ 4) (L ^ 25 / A) := by
  obtain ⟨hl, hf, hb1, hr, ha1, _⟩ := s.ones
  have hb4 : (b : ℝ) ^ 4 ≤ L := (formConst_ge ha hb).2.2.trans hL
  have hb_ge1 : (1 : ℝ) ≤ (b : ℝ) := Nat.one_le_cast.mpr hb
  have hb_le : (b : ℝ) ≤ L := (le_self_pow₀ hb_ge1 (by decide : (4 : ℕ) ≠ 0)).trans hb4
  have hsq2b_ge1 : 1 ≤ Real.sqrt (2 * (b : ℝ)) :=
    (Real.le_sqrt zero_le_one (by positivity)).mpr (by linarith)
  have hsq2b_le : Real.sqrt (2 * (b : ℝ)) ≤ 2 * L :=
    (sqrt_le_self_of_one_le (by linarith)).trans (by linarith)
  have hsq_eq : Real.sqrt (2 * (b : ℝ) * B ^ 2) = Real.sqrt (2 * (b : ℝ)) * B := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  refine ⟨one_le_pow₀ hl, ?_, ?_, ?_, ?_, le_rfl, ?_, ?_⟩
  · calc
      128 * (b : ℝ) * L ^ 20 ≤ 128 * L * L ^ 20 := by gcongr
      _ = 128 * L ^ 21 := by ring
      _ ≤ L ^ 1000 := pow_coeff s.log (by norm_num) (by decide)
      _ ≤ F := s.big
  · rw [hsq_eq]
    have hF25 : F ^ 2 ≤ F ^ 5 := pow_le_pow_right₀ hf (by decide)
    exact (hF25.trans s.side).trans (le_mul_of_one_le_left (by positivity) hsq2b_ge1)
  · rw [packetWidth, show 6 * F ^ 2 * (L * R * B / A) * R ^ 2 =
        (6 * F ^ 2 * L * R ^ 3 * B) / A by ring, div_lt_one (by positivity)]
    apply (mul_lt_mul_iff_left₀ (by positivity : 0 < B)).mp
    calc
      6 * F ^ 2 * L * R ^ 3 * B * B = 6 * F ^ 2 * L * R ^ 3 * B ^ 2 := by ring
      _ ≤ 6 * F ^ 2 * L * R ^ 3 * (2 * (b : ℝ) * R * L ^ 20) := by gcongr
      _ ≤ 6 * F ^ 2 * L * R ^ 3 * (2 * L * R * L ^ 20) := by gcongr
      _ = (12 * L ^ 22 * F ^ 2) * R ^ 4 := by ring
      _ ≤ F ^ 3 * R ^ 4 := by gcongr; exact s.absorb 22 2 3 12 (by norm_num) (by decide) (by decide)
      _ < F ^ 100 * R ^ 4 := by
        have hF2 : (2 : ℝ) ≤ F := by linarith [s.log, s.large]
        have hlt : F ^ 3 < F ^ 100 := by
          calc
            F ^ 3 = F ^ 3 * 1 := (mul_one _).symm
            _ < F ^ 3 * F ^ 97 := mul_lt_mul_of_pos_left
              (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (hF2.trans (le_self_pow₀ hf (by decide))))
              (by positivity)
            _ = F ^ 100 := by ring
        exact mul_lt_mul_of_pos_right hlt (by positivity)
      _ ≤ A * B := s.fourth
  · rw [hsq_eq, packetWidth,
      show 10 * (L * R * B / A) * (Real.sqrt (2 * (b : ℝ)) * B) * R * F ^ 4 =
        (10 * L * R ^ 2 * B ^ 2 * Real.sqrt (2 * (b : ℝ)) * F ^ 4) / A by ring,
      div_lt_one (by positivity)]
    calc
      10 * L * R ^ 2 * B ^ 2 * Real.sqrt (2 * (b : ℝ)) * F ^ 4
          ≤ 10 * L * R ^ 2 * (2 * (b : ℝ) * R * L ^ 20) * (2 * L) * F ^ 4 := by gcongr
      _ ≤ 10 * L * R ^ 2 * (2 * L * R * L ^ 20) * (2 * L) * F ^ 4 := by gcongr
      _ = (40 * L ^ 23 * F ^ 4) * R ^ 3 := by ring
      _ ≤ F ^ 5 * R ^ 3 := by gcongr; exact s.absorb 23 4 5 40 (by norm_num) (by decide) (by decide)
      _ < F ^ 90 * R ^ 3 := by
        have hF2 : (2 : ℝ) ≤ F := by linarith [s.log, s.large]
        have hlt : F ^ 5 < F ^ 90 := by
          calc
            F ^ 5 = F ^ 5 * 1 := (mul_one _).symm
            _ < F ^ 5 * F ^ 85 := mul_lt_mul_of_pos_left
              (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (hF2.trans (le_self_pow₀ hf (by decide))))
              (by positivity)
            _ = F ^ 90 := by ring
        exact mul_lt_mul_of_pos_right hlt (by positivity)
      _ ≤ A := s.mid_size h
  · rw [hsq_eq, packetWidth,
      show 64 * (b : ℝ) * (L * R * B / A) * L ^ 20 =
        (64 * (b : ℝ) * L ^ 21) * (B * R / A) by ring,
      show L ^ 25 / A * (Real.sqrt (2 * (b : ℝ)) * B) * R =
        (L ^ 25 * Real.sqrt (2 * (b : ℝ))) * (B * R / A) by ring]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have h1 : 64 * (b : ℝ) * L ^ 21 ≤ L ^ 25 := by
      calc
        64 * (b : ℝ) * L ^ 21 ≤ 64 * L * L ^ 21 := by gcongr
        _ = 64 * L ^ 22 := by ring
        _ ≤ L ^ 25 := pow_coeff s.log (by norm_num) (by decide)
    exact h1.trans (le_mul_of_one_le_right (by positivity) hsq2b_ge1)
  · intro n hn hle
    apply s.divisor n hn
    refine hle.trans (le_trans ?_ s.small)
    rw [mul_assoc, ← sq]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hf (by decide)) (sq_nonneg _)

lemma Scales.tail_Q {a b : ℕ} {Q : FormQuad} (hB : IsReduced a b Q.2.1)
    {X θ R A B F L : ℝ} {Qset : Finset ℕ} {c : ℕ → ℕ} {W : Finset (ℤ × ℤ)} {f : ℤ × ℤ → ℂ}
    (s : Scales X R A B F L) (p : BlockQ a b Q X θ R (B ^ 2) L (packetWidth R A B L) Qset c W f) :
    R * (W.card * (1 / X ^ 16) ^ 2) ≤ B ^ 2 / L ^ 20 := by
  obtain ⟨hl, hf, hb, hr, ha, hx⟩ := s.ones
  have hw := (Nat.cast_le.mpr (card_le_card p.dirs)).trans (directionQ_card hB hx)
  have hL : L ≤ X := s.large.trans ((le_self_pow₀ hf (by decide : (4 : ℕ) ≠ 0)).trans
    ((le_mul_of_one_le_right (by positivity) (one_le_pow₀ hr)).trans s.small))
  calc
    _ ≤ X * (18 * X * (1 / X ^ 16) ^ 2) := by gcongr; exact p.upper
    _ ≤ 1 / X ^ 20 := by
      field_simp
      exact le_trans (by linarith [s.log] : (18 : ℝ) ≤ X) (le_self_pow₀ hx (by decide))
    _ ≤ _ := by gcongr; exact one_le_pow₀ hb

lemma Scales.crowd_cost_Q {X R A B F L : ℝ} (s : Scales X R A B F L) (h : B ≤ R * L ^ 16) :
    crowdLoss X R (B ^ 2) (F ^ 4 * R ^ 2) (F ^ 5 * R / A) F (L ^ 20) ≤ B ^ 2 / L ^ 17 := by
  obtain ⟨hl, hf, hb, hr, ha, hx⟩ := s.ones
  have hL := s.log
  have hc : 8 * (F ^ 4 * R ^ 2) * (F ^ 5 * R / A) * F ≤ 1 / L ^ 20 := by
    field_simp
    refine le_trans ?_ (s.mid_size h)
    linarith only [mul_le_mul_of_nonneg_right
      (s.absorb 20 10 90 8 (by norm_num) (by decide) (by decide))
      (by positivity : 0 ≤ R ^ 3)]
  have he : 4 * (F ^ 4 * R ^ 2) * (F ^ 5 * R / A * R) * F ≤ B / L ^ 20 := by
    field_simp
    linarith only [s.fourth, mul_le_mul_of_nonneg_right
      (s.absorb 20 10 100 4 (by norm_num) (by decide) (by decide)) (by positivity : 0 ≤ R ^ 4)]
  have he' : F ≤ B / L ^ 20 := by
    rw [le_div_iff₀ (by positivity), mul_comm]; apply le_trans _ s.side
    simpa using s.absorb 20 1 5 1 (by norm_num) (by decide) (by decide)
  unfold crowdLoss crowdRate
  rw [add_mul _ 1, one_mul]
  calc
    _ ≤ B ^ 2 * (1 / L ^ 20 + 1 / L ^ 20) * L + (B / L ^ 20 + B / L ^ 20) := by
      have := Real.log_nonneg hx
      exact add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add_right hc _) (sq_nonneg _))
        s.logs (by positivity) (by positivity)) (add_le_add he he')
    _ ≤ B ^ 2 * (1 / L ^ 20 + 1 / L ^ 20) * L + (B ^ 2 / L ^ 20 + B ^ 2 / L ^ 20) := by
      have hB := le_self_pow₀ hb (by decide : (2 : ℕ) ≠ 0)
      gcongr
    _ ≤ _ := by
      field_simp
      linarith only [hl, le_self_pow₀ hl (by decide : (3 : ℕ) ≠ 0),
        pow_coeff hL (by norm_num : (4 : ℝ) ≤ 1000000) (by decide : 1 < 3)]

set_option maxRecDepth 4096 in
lemma Scales.block_cost_Q {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    {Q : FormQuad} (hB : IsReduced a b Q.2.1)
    {X θ R A B F L : ℝ} {Qset : Finset ℕ} {c : ℕ → ℕ} {W : Finset (ℤ × ℤ)} {f : ℤ × ℤ → ℂ}
    (s : Scales X R A B F L) (hL : formConst a b ≤ L)
    (p : BlockQ a b Q X θ R (B ^ 2) L (packetWidth R A B L) Qset c W f)
    (h : B ≤ R * L ^ 16) :
    blockMinorQ a b X R (B ^ 2) L (F ^ 4 * R ^ 2) (F ^ 5 * R / A)
      F (L ^ 20) (B ^ 2 / L ^ 20) (L ^ 4) W ≤ B ^ 2 / L ^ 5 := by
  obtain ⟨hl, hf, hb1, hr, ha1, hx⟩ := s.ones
  have hl' := s.log
  have ht := s.tail_Q hB p
  have hrc_le : repConst a b ≤ L := (formConst_ge ha hb).2.1.trans hL
  have hrc0 := (repConst_pos ha hb).le
  unfold blockMinorQ freqMinor
  have ht' : 2 * R * W.card * (1 / X ^ 16) ^ 2 ≤ 2 * (B ^ 2 / L ^ 20) := by linarith only [ht]
  calc
    _ ≤ 2 * L ^ 4 * (B ^ 2 / L ^ 20 + L * L ^ 2 * (B ^ 2 / L ^ 17)) + B ^ 2 / L ^ 20 +
        (B ^ 2 / L ^ 20 * L ^ 4 + 2 * (B ^ 2 / L ^ 20)) := by
      have hcc := s.crowd_cost_Q h
      have hcc0 : 0 ≤ crowdLoss X R (B ^ 2) (F ^ 4 * R ^ 2) (F ^ 5 * R / A) F (L ^ 20) := by
        have := Real.log_nonneg hx; unfold crowdLoss crowdRate; positivity
      have hmid : repConst a b * L ^ 2 *
          crowdLoss X R (B ^ 2) (F ^ 4 * R ^ 2) (F ^ 5 * R / A) F (L ^ 20) ≤
          L * L ^ 2 * (B ^ 2 / L ^ 17) := by gcongr
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (add_le_add_right hmid _)
        (by positivity)) ht) (add_le_add_right ht' _)
    _ ≤ _ := by
      field_simp
      linarith only [one_le_pow₀ hl (n := 10), pow_le_pow_right₀ hl (by decide : 4 ≤ 10),
        pow_coeff hl' (by norm_num : (8 : ℝ) ≤ 1000000) (by decide : 10 < 15)]

lemma Scales.cap_Q {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {X R A B F L : ℝ}
    (s : Scales X R A B F L) (hL : formConst a b ≤ L) (h : R * L ^ 16 < B) :
    R * capWeightQ a b R (B ^ 2) L ≤ 3 * L ^ 3 * B ^ 2 := by
  obtain ⟨hl, hf, hb1, hr, ha1, _⟩ := s.ones
  have hR : R ≤ B ^ 2 := (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl)).trans
    (h.le.trans (le_self_pow₀ hb1 (by decide)))
  have hrc_le : repConst a b ≤ L := (formConst_ge ha hb).2.1.trans hL
  have hrc0 := (repConst_pos ha hb).le
  unfold capWeightQ
  calc
    R * (repConst a b * L ^ 2 * (2 * B ^ 2 / R + 1))
        = repConst a b * L ^ 2 * (2 * B ^ 2 + R) := by field_simp
    _ ≤ L * L ^ 2 * (2 * B ^ 2 + B ^ 2) := by gcongr
    _ = 3 * L ^ 3 * B ^ 2 := by ring

set_option maxRecDepth 4096 in
lemma Scales.long_cost_Q {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    {Q : FormQuad} (hB : IsReduced a b Q.2.1)
    {X θ R A B F L : ℝ} {Qset : Finset ℕ} {c : ℕ → ℕ} {W : Finset (ℤ × ℤ)} {f : ℤ × ℤ → ℂ}
    (s : Scales X R A B F L) (hL : formConst a b ≤ L)
    (p : BlockQ a b Q X θ R (B ^ 2) L (packetWidth R A B L) Qset c W f)
    (h : R * L ^ 16 < B) :
    longMinorQ a b X R (B ^ 2) L (4 * Real.sqrt (2 * (b : ℝ)) * B / R) (L ^ 10) (L ^ 20) W ≤
      B ^ 2 / L ^ 5 := by
  obtain ⟨hl, hf, hb1, hr, ha1, _⟩ := s.ones
  have hl' := s.log
  have hR : R ≤ B := (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl)).trans h.le
  have hb_ge1 : (1 : ℝ) ≤ (b : ℝ) := Nat.one_le_cast.mpr hb
  have hsq2b_ge1 : 1 ≤ Real.sqrt (2 * (b : ℝ)) :=
    (Real.le_sqrt zero_le_one (by positivity)).mpr (by linarith)
  have h2b_le : 2 * (b : ℝ) ≤ L := by
    have hb4 : (b : ℝ) ^ 4 ≤ L := (formConst_ge ha hb).2.2.trans hL
    have hb_le : (b : ℝ) ≤ L := (le_self_pow₀ hb_ge1 (by decide : (4 : ℕ) ≠ 0)).trans hb4
    have hrc := (repConst_pos ha hb).le
    have hab1 : (1 : ℝ) ≤ ((a * b + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ a * b + 1)
    have hb_le' : (b : ℝ) ≤ ((a * b + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show b ≤ a * b + 1 by nlinarith)
    have hpow : (b : ℝ) ≤ ((a * b + 1 : ℕ) : ℝ) ^ 8 :=
      hb_le'.trans (le_self_pow₀ hab1 (by decide : (8 : ℕ) ≠ 0))
    have hrc1 : (1 : ℝ) ≤ (repConst a b + 1) ^ 2 := one_le_pow₀ (by linarith)
    exact le_trans (by unfold formConst; nlinarith) hL
  unfold longMinorQ rareWeightQ
  rw [mul_add R, show (2 * L ^ 10 * R / L ^ 20) * capWeightQ a b R (B ^ 2) L =
    (2 * L ^ 10 / L ^ 20) * (R * capWeightQ a b R (B ^ 2) L) by ring]
  have hu : 4 * Real.sqrt (2 * (b : ℝ)) * B / R + 1 ≤ 5 * Real.sqrt (2 * (b : ℝ)) * B / R := by
    field_simp; nlinarith
  have hsq2b_sq : Real.sqrt (2 * (b : ℝ)) * Real.sqrt (2 * (b : ℝ)) = 2 * (b : ℝ) :=
    Real.mul_self_sqrt (by positivity)
  calc
    _ ≤ R * (L ^ 3 * R * (5 * Real.sqrt (2 * (b : ℝ)) * B / R) *
          (4 * Real.sqrt (2 * (b : ℝ)) * B / R) / L ^ 10) + B ^ 2 / L ^ 20 +
        2 * L ^ 10 / L ^ 20 * (3 * L ^ 3 * B ^ 2) := by
      exact add_le_add (add_le_add (by gcongr) (s.tail_Q hB p))
        (mul_le_mul_of_nonneg_left (s.cap_Q ha hb hL h) (by positivity))
    _ = 20 * (2 * (b : ℝ)) * L ^ 3 * B ^ 2 / L ^ 10 + B ^ 2 / L ^ 20 +
        6 * L ^ 13 * B ^ 2 / L ^ 20 := by
      have hneR : R ≠ 0 := by positivity
      have hneL : L ≠ 0 := by positivity
      have h1 : R * (L ^ 3 * R * (5 * Real.sqrt (2 * (b : ℝ)) * B / R) *
          (4 * Real.sqrt (2 * (b : ℝ)) * B / R) / L ^ 10) =
          20 * (Real.sqrt (2 * (b : ℝ)) * Real.sqrt (2 * (b : ℝ))) * L ^ 3 * B ^ 2 / L ^ 10 := by
        field_simp; ring
      rw [h1, hsq2b_sq]; ring
    _ ≤ 20 * L * L ^ 3 * B ^ 2 / L ^ 10 + B ^ 2 / L ^ 20 + 6 * L ^ 13 * B ^ 2 / L ^ 20 := by
      gcongr
    _ ≤ _ := by
      field_simp
      linarith only [one_le_pow₀ hl (n := 14), pow_le_pow_right₀ hl (by decide : 13 ≤ 14),
        pow_coeff hl' (by norm_num : (27 : ℝ) ≤ 1000000) (by decide : 14 < 15)]

def packetDiskCost (A L : ℝ) : ℝ :=
  36 * (L ^ 320) ^ 3 * (L ^ 320 / A) ^ 2 * (A ^ 2 / L ^ 1000) ^ 2

set_option maxRecDepth 4096 in
lemma Scales.disk_cost_Q {X R A B F L : ℝ} (s : Scales X R A B F L) :
    3 * L ^ 7 * B ^ 2 * packetDiskCost A L ≤ X / L ^ 3 := by
  obtain ⟨hl, _, hb, _, ha, _⟩ := s.ones
  rw [← s.size, packetDiskCost]
  field_simp
  exact le_trans (by norm_num) (s.log.trans (le_self_pow₀ hl (by decide)))

lemma Scales.final_cost_Q {a b : ℕ} {X R A B F L : ℝ} (s : Scales X R A B F L)
    (hphys : physLossQ a b X ≤ X * L ^ 2) :
    B ^ 2 / L ^ 5 * (20 * A ^ 2) + X / L ^ 3 + physLossQ a b X / L ^ 4 ≤ X / L := by
  obtain ⟨hl, _, hb, _, ha, hx⟩ := s.ones
  refine (add_le_add_right (div_le_div_of_nonneg_right hphys (by positivity)) _).trans ?_
  rw [← s.size]; field_simp
  linarith only [one_le_pow₀ hl (n := 3), pow_le_pow_right₀ hl (by decide : 2 ≤ 3),
    pow_coeff s.log (by norm_num : (22 : ℝ) ≤ 1000000) (by decide : 3 < 4)]

set_option maxRecDepth 4096 in
theorem packet_saving_Q {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {Q : FormQuad} (hA : IsReduced a b Q.1) (hprimA : IsPrimitiveForm Q.1)
    (hB : IsReduced a b Q.2.1) (hQ : IsFormQuadruple a b Q.1 Q.2.1 Q.2.2.1 Q.2.2.2)
    {X R A B F L θ : ℝ} {Qset : Finset ℕ} {c : ℕ → ℕ} {W : Finset (ℤ × ℤ)} {f : ℤ × ℤ → ℂ}
    (s : Scales X R A B F L) (hL : formConst a b ≤ L) (hphys : physLossQ a b X ≤ X * L ^ 2)
    (p : BlockQ a b Q X θ R (B ^ 2) L (packetWidth R A B L) Qset c W f)
    (hs : diskSaving (L ^ 320) (L ^ 320 / A) (A ^ 2 / L ^ 1000) f)
    (ha' : (∑' z, ‖f z‖ ^ 2) ≤ 20 * A ^ 2) :
    totalEnergyQ Q Qset c W (bandKernel X (packetWidth R A B L)) f ≤ X / L := by
  obtain ⟨hl, _, hb1, hr, ha1, hx⟩ := s.ones
  have hv := one_le_pow₀ hl (n := 320)
  have hρ : 0 < L ^ 320 / A := by positivity
  have hc : 0 ≤ packetDiskCost A L := by unfold packetDiskCost; positivity
  have hrc_le : repConst a b ≤ L := (formConst_ge ha hb).2.1.trans hL
  have hrc0 := (repConst_pos ha hb).le
  refine le_trans ?_ (s.final_cost_Q hphys)
  rcases lt_or_ge (R * L ^ 16) B with h | h
  · have hlog : 0 ≤ 1 + Real.log (10 * X) := by
      linarith [Real.log_nonneg (by linarith : 1 ≤ 10 * X)]
    have hphys0 : 0 ≤ physLossQ a b X / L ^ 4 := by
      unfold physLossQ
      exact div_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity))
        (pow_nonneg hlog _)) (by positivity)
    apply le_add_of_le_of_nonneg _ hphys0
    refine (long_energy_Q ha hb hab hA hB hQ p.toPacketQ (s.long_Q ha hb hL h) hv hρ hs ha').trans
      (add_le_add (mul_le_mul_of_nonneg_right (s.long_cost_Q ha hb hB hL p h) (by positivity)) ?_)
    refine le_trans (mul_le_mul_of_nonneg_right ((s.cap_Q ha hb hL h).trans ?_) hc) s.disk_cost_Q
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (by decide)) (by norm_num)) (sq_nonneg _)
  have hbudget (keep : ℝ × ℝ → Prop)
      (hg : CapturedQ Q (B ^ 2) (packetWidth R A B L) (F ^ 4 * R ^ 2) (F ^ 5 * R / A) (L ^ 20)
        (L ^ 320) (L ^ 320 / A) Qset W keep)
      (hk : scarceQ Q.2.2.2 (B ^ 2 / L ^ 20) (packetWidth R A B L) Qset W keep) :=
    cut_energy_Q ha hb hab hA hprimA hB hQ p (s.crowd_Q h) hg (by positivity : 0 < L ^ 4)
      (by positivity) hk hv hρ hs ha'
  have he : 2 * repConst a b * L ^ 6 * B ^ 2 * packetDiskCost A L ≤ X / L ^ 3 := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hc) s.disk_cost_Q
    calc
      2 * repConst a b * L ^ 6 * B ^ 2 ≤ 2 * L * L ^ 6 * B ^ 2 := by gcongr
      _ = 2 * L ^ 7 * B ^ 2 := by ring
      _ ≤ 3 * L ^ 7 * B ^ 2 := by linarith [show 0 ≤ L ^ 7 * B ^ 2 by positivity]
  refine le_trans ?_ (add_le_add_left (add_le_add
    (mul_le_mul_of_nonneg_right (s.block_cost_Q ha hb hB hL p h)
      (by positivity : 0 ≤ 20 * A ^ 2)) he) (physLossQ a b X / L ^ 4))
  rcases lt_or_ge (2 * (b : ℝ) * R * L ^ 20) (B ^ 2) with hw | hw
  · exact hbudget _ (medium_capture_Q ha hb hab hA hB hQ p (s.medium_Q ha hb hL h hw))
      (fun _ ht hn => (hn ht).elim)
  · exact hbudget _ (short_capture_Q ha hb hab hA hB hQ p (s.short_Q ha hb hL h))
      (rows_scarce_Q ha hb hab hA hB hQ p.toPacketQ (s.rows_Q ha hb hL h hw))

end
end Conjectures.Goldbach.Ogp12DiagonalWeighted_aux
