import Conjectures.Goldbach.AlpogeAquilaSourceVaughanRamanujanQuotientDenseDivisors.DenseRegime2

open Finset
open scoped Classical

namespace GoldbachDenseDivisors

noncomputable section

namespace RegimeTwo

structure Row where
  N : ℕ
  a : ℕ
  h : ℕ
  U : ℕ
  V : ℕ
  W : ℕ
  M : ℕ
  J : ℕ
  K : ℕ
  R : ℕ
  G : ℕ
  G₀ : ℕ
  H : ℕ

def frozenRow (N a h V W R : ℕ) : Row :=
  ⟨N,a,h,⌊(N : ℝ)^(1/100 : ℝ)⌋₊,V,W,⌊(N : ℝ)^(11/20 : ℝ)⌋₊,
    ⌊(N : ℝ)^(1/2000 : ℝ)⌋₊,max ⌊(N : ℝ)^(1/250 : ℝ)⌋₊ ⌊(N : ℝ)^(3/100 : ℝ)⌋₊,
    R,⌊(N : ℝ)^(1/10000 : ℝ)⌋₊,⌊(N : ℝ)^(1/20000 : ℝ)⌋₊,⌊(N : ℝ)^(1/10 : ℝ)⌋₊⟩

variable (s : Row)

def X := (s.N-1)/(s.a*s.R)
def Q := (Icc 1 (X s)).filter (fun q : ℕ => q.Coprime s.N ∧ (s.N : ℝ)^(49/100 : ℝ) < q)
def divis (q : ℕ) := q.divisors.filter (fun v => s.V ≤ v ∧ v ≤ s.W ∧ v.Coprime s.N)
def allowed (q t : ℕ) : Prop := q.gcd t ≤ s.U ∧ (q+s.H < t ∨ t+s.H < q)
def test (q v r : ℕ) : Prop := s.M < (q/v)*r ∧ s.a*r*q < s.N
instance (q t : ℕ) : Decidable (allowed s q t) := by unfold allowed; infer_instance
instance (q v r : ℕ) : Decidable (test s q v r) := by unfold test; infer_instance
def window (q t v z : ℕ) := (Ico s.R (2*s.R)).filter (fun r => test s q v r ∧ test s t z r)
def A (q v : ℕ) := A_fn s.N s.h s.U q v
def form (q t : ℕ) := pairForm s.N s.a q t s.J s.K s.R s.G s.G₀

def countOne (q t k l r : ℕ) : ℝ :=
  if k.lcm l ≤ s.R ∧ s.R < k.lcm l*⌊(s.N : ℝ)^(1/100000 : ℝ)⌋₊ ∧
      r.Coprime (s.h*s.N) ∧ (s.a*q*r) % k = s.N % k ∧ (s.a*t*r) % l = s.N % l
    then 1 else 0

def unitOne (k l r : ℕ) : ℝ :=
  if k.lcm l ≤ s.R ∧ s.R < k.lcm l*⌊(s.N : ℝ)^(1/100000 : ℝ)⌋₊ ∧
      r.Coprime (s.h*s.N*k.lcm l) then 1/((k.lcm l).totient : ℝ) else 0

def atom (q t r : ℕ) := form s q t (fun k l => countOne s q t k l r - unitOne s k l r)

private theorem cast_filter (I : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((I.filter P).card : ℝ) = ∑ r ∈ I, if P r then 1 else 0 := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]

theorem entry_sum (q t k l : ℕ) (hk : 0 < k) (hl : 0 < l) (I : Finset ℕ) :
    nonprincipalAt s.N s.a q t (s.h*s.N) k l s.R I =
      ∑ r ∈ I, (countOne s q t k l r - unitOne s k l r) := by
  rw [nonprincipalAt, countAt_simultaneous_all I hk hl, principalAt, sum_sub_distrib]
  by_cases hs : k.lcm l ≤ s.R
  · by_cases ht : s.R < k.lcm l*⌊(s.N : ℝ)^(1/100000 : ℝ)⌋₊
    · simp only [hs,ht,true_and,ite_true,countOne,unitOne,cast_filter,sum_div]
      congr 1
      apply sum_congr rfl
      intro r _
      split_ifs <;> simp only [zero_div]
    · simp only [hs,ht,true_and,false_and,ite_false,countOne,unitOne,sum_const_zero]
  · simp only [hs,false_and,ite_false,countOne,unitOne,sum_const_zero]

theorem form_sum (q t : ℕ) (I : Finset ℕ) :
    form s q t (fun k l => nonprincipalAt s.N s.a q t (s.h*s.N) k l s.R I) =
      ∑ r ∈ I, atom s q t r := by
  unfold atom form pairForm
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y hy => ?_
  dsimp only
  rw [entry_sum s q t _ _ (prod_source hx).1 (prod_source (mem_filter.mp hy).1).1, mul_sum]

def original : ℝ :=
  ∑ q ∈ Q s, ∑ t ∈ (Q s).filter (allowed s q),
    ∑ v ∈ divis s q, ∑ z ∈ divis s t,
      (A s q v*A s t z)*∑ r ∈ window s q t v z, atom s q t r

theorem frozen_original (N a h V W R : ℕ) :
    frozenMoment (regime2Mask nonprincipalAt) N a h V W R = original (frozenRow N a h V W R) := by
  let s := frozenRow N a h V W R
  change _ = original s
  unfold original frozenMoment totalForm
  refine sum_congr rfl fun q _ => sum_congr rfl fun t _ => sum_congr rfl fun v _ =>
    sum_congr rfl fun z _ => ?_
  rw [← form_sum]
  let I := window s q t v z
  have he : (Ico R (2*R)).filter (fun r => ⌊(N : ℝ)^(11/20 : ℝ)⌋₊ < (q/v)*r ∧
      ⌊(N : ℝ)^(11/20 : ℝ)⌋₊ < (t/z)*r ∧ a*r*q < N ∧ a*r*t < N) = I := by
    ext r
    simp only [I,window,test,s,frozenRow,mem_filter]; tauto
  rw [he]
  let k₀ := ⌊(N : ℝ)^(1/250 : ℝ)⌋₊
  let j := ⌊(N : ℝ)^(1/2000 : ℝ)⌋₊
  let f := fun k l => nonprincipalAt N a q t (h*N) k l R I
  let md := fun k l => regime2Mask nonprincipalAt N a q t (h*N) k l R I
  have hh : pairForm N a q t j k₀ R s.G s.G₀ md = form s q t f :=
    pairForm_cutoff N a q t j k₀ R s.G s.G₀ _ f
  change _ = _ * form s q t f
  rw [← hh]
  unfold pairForm sourcePairs
  simp only [filter_filter, mul_sum, mul_assoc]
  rfl

private theorem rect {N a q J K : ℕ} : sourcePairs N a q J K ⊆
    (Icc 1 N ×ˢ Icc 1 N).filter (fun x : ℕ × ℕ => prodNat x ≤ N) := by
  intro x hx
  obtain ⟨hp,hn,_⟩ := mem_filter.mp (mem_filter.mp hx).1
  obtain ⟨hu,hv⟩ := mem_product.mp hp
  exact mem_filter.mpr ⟨mem_product.mpr ⟨Icc_subset_Icc_left (by omega : 1 ≤ J+1) hu,
    Icc_subset_Icc_left (by omega : 1 ≤ J+1) hv⟩,hn⟩

theorem recip_totient {m : ℕ} (hm : 0 < m) :
    1/(m.totient : ℝ) ≤ (m.divisors.card : ℝ)/m := by
  have hp := Nat.totient_pos.mpr hm
  have he : m ≤ m.divisors.card*m.totient := by
    calc
      m = ∑ d ∈ m.divisors, d.totient := (Nat.sum_totient _).symm
      _ ≤ ∑ _d ∈ m.divisors, m.totient := sum_le_sum fun d hd =>
        Nat.le_of_dvd hp (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
      _ = _ := by rw [sum_const,nsmul_eq_mul,Nat.cast_id]
  rw [div_le_div_iff₀ (by exact_mod_cast hp) (by exact_mod_cast hm),one_mul]
  exact_mod_cast he

theorem unit_form_le {B : ℝ} (q t r : ℕ) (hn : 3 ≤ s.N) (hB : 0 ≤ B)
    (hdiv : ∀ m ≤ s.N^2, (m.divisors.card : ℝ) ≤ B) :
    |form s q t (fun k l => unitOne s k l r)| ≤
      B*(1+Real.log (s.G₀ : ℝ))*(2*(Real.log (s.N : ℝ))^2)^2 := by
  apply weighted_pairs_single_g s.N s.G₀ hn B hB _ _ _ rect
    (fun _ _ => (filter_subset _ _).trans rect)
  intro x hx y hy
  obtain ⟨hy,hp⟩ := mem_filter.mp hy
  obtain ⟨hk,hkn,_⟩ := prod_source hx
  obtain ⟨hl,hln,_⟩ := prod_source hy
  let k := prodNat x
  let l := prodNat y
  have hg := Nat.gcd_pos_of_pos_left l hk
  have hs := Nat.lcm_pos hk hl
  refine ⟨mem_Icc.mpr ⟨hg,hp.2.1⟩,?_⟩
  dsimp only [unitOne]
  split_ifs
  · rw [abs_of_nonneg (by positivity)]
    have hsn := (Nat.lcm_le_mul hk hl).trans ((Nat.mul_le_mul hkn hln).trans_eq (sq s.N).symm)
    apply (recip_totient hs).trans ((div_le_div_of_nonneg_right (hdiv _ hsn) (Nat.cast_nonneg _)).trans_eq ?_)
    have hid : (k : ℝ)*(l : ℝ) = (k.gcd l : ℝ)*(k.lcm l : ℝ) := by exact_mod_cast (Nat.gcd_mul_lcm k l).symm
    change B/(k.lcm l : ℝ) = B*((k.gcd l : ℝ)/((k : ℝ)*(l : ℝ)))
    rw [hid]
    field_simp [show (k.gcd l : ℝ) ≠ 0 by exact_mod_cast hg.ne']
  · rw [abs_zero]; positivity

theorem count_form_le (q t r : ℕ) (hq : s.a*q*r < s.N) (ht : s.a*t*r < s.N) :
    |form s q t (fun k l => countOne s q t k l r)| ≤
      ((s.N-s.a*q*r).divisors.card * Real.log (s.N-s.a*q*r : ℕ)) *
        ((s.N-s.a*t*r).divisors.card * Real.log (s.N-s.a*t*r : ℕ)) := by
  let F := sourcePairs s.N s.a q s.J s.K
  let Y := fun x : ℕ × ℕ => (sourcePairs s.N s.a t s.J s.K).filter
    (fun y => pairOK s.R s.G s.G₀ (max q t-min q t) (prodNat x) (prodNat y))
  apply le_trans _ (fixed_r_pair_mass hq ht F Y)
  unfold form pairForm
  apply (abs_sum_le_sum_abs _ _).trans
  conv_rhs => rw [sum_filter]
  refine sum_le_sum fun x _ => ?_
  by_cases hx : s.a*q*r % prodNat x = s.N % prodNat x
  · rw [ite_eq_left (show s.a*q*r ≡ s.N [MOD prodNat x] from hx)]
    conv_rhs => rw [sum_filter]
    apply (abs_sum_le_sum_abs _ _).trans
    refine sum_le_sum fun y _ => ?_
    by_cases hy : s.a*t*r % prodNat y = s.N % prodNat y
    · rw [ite_eq_left (show s.a*t*r ≡ s.N [MOD prodNat y] from hy)]
      dsimp only [countOne]; split_ifs <;> simp only [mul_one,mul_zero,abs_zero,abs_nonneg,le_refl]
    · simp only [countOne,hy,and_false,ite_false,mul_zero,abs_zero,
        show ¬s.a*t*r ≡ s.N [MOD prodNat y] from hy,le_refl]
  · simp only [countOne,hx,false_and,and_false,ite_false,mul_zero,sum_const_zero,abs_zero,
      show ¬s.a*q*r ≡ s.N [MOD prodNat x] from hx,le_refl]

theorem atom_le {B : ℝ} (q t r : ℕ) (hn : 3 ≤ s.N) (hB : 1 ≤ B)
    (hlog : Real.log (s.N : ℝ) ≤ B) (hg : 1+Real.log (s.G₀ : ℝ) ≤ B)
    (hdiv : ∀ m ≤ s.N^2, (m.divisors.card : ℝ) ≤ B)
    (hq : s.a*q*r < s.N) (ht : s.a*t*r < s.N) :
    |atom s q t r| ≤ 5*B^6 := by
  have hB₀ := zero_le_one.trans hB
  have hrow (q : ℕ) (hh : s.a*q*r < s.N) :
      ((s.N-s.a*q*r).divisors.card : ℝ)*Real.log (s.N-s.a*q*r : ℕ) ≤ B^2 := by
    apply (mul_le_mul (hdiv _ ((Nat.sub_le _ _).trans (Nat.le_self_pow (by decide) _)))
      ((Real.log_le_log (by exact_mod_cast (show 0 < s.N-s.a*q*r by omega))
        (by exact_mod_cast (Nat.sub_le s.N (s.a*q*r)))).trans hlog) (Real.log_natCast_nonneg _) hB₀).trans_eq
    ring
  have hz : atom s q t r = form s q t (fun k l => countOne s q t k l r) -
      form s q t (fun k l => unitOne s k l r) := by
    unfold atom form pairForm
    simp only [mul_sub,sum_sub_distrib]
  rw [hz,sub_eq_add_neg]
  apply (abs_add_le ..).trans
  rw [abs_neg]
  apply (add_le_add (count_form_le s q t r hq ht) (unit_form_le s q t r hn hB₀ hdiv)).trans
  have h₁ := mul_le_mul (hrow q hq) (hrow t ht)
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)) (sq_nonneg _)
  have h₂ : (2*(Real.log (s.N : ℝ))^2)^2 ≤ (2*B^2)^2 :=
    pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.log_natCast_nonneg _) hlog _) (by norm_num)) _
  have h₃ := mul_le_mul (mul_le_mul_of_nonneg_left hg hB₀) h₂ (sq_nonneg _) (by positivity)
  have h₄ := pow_le_pow_right₀ hB (by decide : 4 ≤ 6)
  linarith only [h₁,h₃,h₄]

def cell (w j : ℕ) := Ico (j*w) ((j+1)*w)
def cells (R w : ℕ) := range (2*R/w+1)

private theorem mem_cell {r w j : ℕ} (hw : 0 < w) : r ∈ cell w j ↔ r/w = j := by
  rw [cell,mem_Ico,← Nat.le_div_iff_mul_le hw,← Nat.div_lt_iff_lt_mul hw]
  omega

def rounded (R w : ℕ) (I : Finset ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ j ∈ cells R w, if cell w j ⊆ I then ∑ r ∈ cell w j, f r else 0

private theorem rounded_eq {I : Finset ℕ} {R w : ℕ} (hw : 0 < w) (hI : I ⊆ Ico R (2*R))
    (f : ℕ → ℝ) : rounded R w I f = ∑ r ∈ I.filter (fun r => cell w (r/w) ⊆ I), f r := by
  let T := (cells R w).filter (fun j => cell w j ⊆ I)
  have hmem (r : ℕ) (hr : r ∈ I) : r/w ∈ cells R w :=
    mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Ico.mp (hI hr)).2.le))
  unfold rounded
  rw [← sum_filter]
  change ∑ j ∈ T, ∑ r ∈ cell w j, f r = _
  calc
    _ = ∑ j ∈ T, ∑ r ∈ I.filter (fun r => r/w = j), f r := by
      refine sum_congr rfl fun j hj => sum_congr ?_ fun _ _ => rfl
      ext r
      rw [mem_filter]
      exact ⟨fun h => ⟨(mem_filter.mp hj).2 h,(mem_cell hw).mp h⟩,
        fun h => (mem_cell hw).mpr h.2⟩
    _ = _ := by
      rw [sum_fiberwise_eq_sum_filter]
      apply sum_congr _ fun _ _ => rfl
      ext r
      simp only [T,mem_filter]
      exact ⟨fun hr => ⟨hr.1,hr.2.2⟩,fun hr => ⟨hr.1,hmem r hr.1,hr.2⟩⟩

private theorem abs_sum_card {S : Finset ℕ} {f : ℕ → ℝ} {B : ℝ} (h : ∀ i ∈ S, |f i| ≤ B) :
    |∑ i ∈ S, f i| ≤ (S.card : ℝ)*B :=
  (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h).trans_eq (by rw [sum_const,nsmul_eq_mul]))

/-- Inward rounding on the common grid loses at most two cell widths in each row,
independently of the four moving endpoints and without enlarging the reflected range. -/
theorem rounded_error {R w L U : ℕ} {Z : ℝ} (hw : 0 < w) (hI : Ico L U ⊆ Ico R (2*R))
    (f : ℕ → ℝ) (hZ : 0 ≤ Z) (hf : ∀ r ∈ Ico L U, |f r| ≤ Z) :
    |(∑ r ∈ Ico L U, f r) - rounded R w (Ico L U) f| ≤ 2*w*Z := by
  rw [rounded_eq hw hI]
  let P := fun r : ℕ => cell w (r/w) ⊆ Ico L U
  have he := sum_filter_add_sum_filter_not (Ico L U) P f
  have hsum : (∑ r ∈ Ico L U, f r) - (∑ r ∈ (Ico L U).filter P, f r) =
      ∑ r ∈ (Ico L U).filter (fun r => ¬P r), f r := by linarith only [he]
  rw [hsum]
  have hs : (Ico L U).filter (fun r => ¬P r) ⊆ Ico L (L+w) ∪ Ico (U-w) U := by
    intro r hr
    obtain ⟨hr,hp⟩ := mem_filter.mp hr
    obtain ⟨hL,hU⟩ := mem_Ico.mp hr
    by_contra h
    apply hp
    intro n hn
    have hr' := mem_Ico.mp (show r ∈ cell w (r/w) from (mem_cell hw).mpr rfl)
    have hn' := mem_Ico.mp hn
    simp only [Nat.add_mul,Nat.one_mul] at hr' hn'
    simp only [mem_union,mem_Ico] at h
    exact mem_Ico.mpr (by omega)
  have hc : ((Ico L U).filter fun r => ¬P r).card ≤ 2*w :=
    (card_le_card hs).trans ((card_union_le ..).trans (by simp only [Nat.card_Ico]; omega))
  apply (abs_sum_card fun r hr => hf r (mem_filter.mp hr).1).trans
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hZ

private theorem window_shape {q t : ℕ} (v z : ℕ) (hn : 1 ≤ s.N) (ha : 1 ≤ s.a)
    (hq : 1 ≤ q) (ht : 1 ≤ t) : ∃ L U, window s q t v z = Ico L U := by
  obtain ⟨L,U,he⟩ := interval_I_is_Ico s.R s.M q v t z s.a s.N hn ha hq ht
  refine ⟨L,U,Eq.trans ?_ he⟩
  ext r; simp only [window,mem_filter]; unfold test; tauto

def band (q v : ℕ) := (Ico s.R (2*s.R)).filter (test s q v)

theorem window_inter (q t v z : ℕ) : window s q t v z = band s q v ∩ band s t z := by
  ext r; simp only [window,band,mem_filter,mem_inter]; tauto

def coeff (w j q : ℕ) : ℝ :=
  ∑ v ∈ divis s q, if cell w j ⊆ band s q v then A s q v else 0

def bilinear (I : Finset ℕ) (c f : ℕ → ℝ) : ℝ :=
  ∑ q ∈ Q s, ∑ t ∈ Q s, (c q*f t)*
    form s q t (fun k l => nonprincipalAt s.N s.a q t (s.h*s.N) k l s.R I)

def bulk (w : ℕ) : ℝ :=
  ∑ j ∈ cells s.R w, bilinear s (cell w j) (coeff s w j) (coeff s w j)

private theorem swap4 (Q T : Finset ℕ) (V Z : ℕ → Finset ℕ) (J : Finset ℕ)
    (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) :
    (∑ q ∈ Q, ∑ t ∈ T, ∑ v ∈ V q, ∑ z ∈ Z t, ∑ j ∈ J, f q t v z j) =
      ∑ j ∈ J, ∑ q ∈ Q, ∑ t ∈ T, ∑ v ∈ V q, ∑ z ∈ Z t, f q t v z j := by
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun v _ => sum_comm

theorem bulk_eq (w : ℕ) :
    bulk s w = ∑ q ∈ Q s, ∑ t ∈ Q s, ∑ v ∈ divis s q, ∑ z ∈ divis s t,
      (A s q v*A s t z)*rounded s.R w (window s q t v z) (atom s q t) := by
  unfold rounded
  simp_rw [mul_sum]
  rw [swap4]
  unfold bulk bilinear
  refine sum_congr rfl fun j _ => sum_congr rfl fun q _ => sum_congr rfl fun t _ => ?_
  have expand (V Z : Finset ℕ) (u v : ℕ → ℝ) (E : ℝ) :
      (∑ i ∈ V, u i)*(∑ i ∈ Z, v i)*E = ∑ i ∈ V, ∑ k ∈ Z, (u i*v k)*E := by
    simp only [sum_mul,mul_sum]; exact sum_comm
  rw [coeff,coeff,expand]
  refine sum_congr rfl fun v _ => sum_congr rfl fun z _ => ?_
  rw [form_sum,window_inter]
  simp only [subset_inter_iff]
  split_ifs <;> simp_all only [and_true,and_false,not_true_eq_false,not_false_eq_true,mul_zero,zero_mul]

private def pack (q t : ℕ) (f : ℕ → ℕ → ℝ) :=
  ∑ v ∈ divis s q, ∑ z ∈ divis s t, (A s q v*A s t z)*f v z

private theorem pack_sub (q t : ℕ) (f g : ℕ → ℕ → ℝ) :
    pack s q t f - pack s q t g = pack s q t (fun v z => f v z - g v z) := by
  unfold pack; simp only [mul_sub,sum_sub_distrib]

private theorem q_bounds {q : ℕ} (hq : q ∈ Q s) : 1 ≤ q ∧ q ≤ s.N :=
  let hh := mem_Icc.mp (mem_filter.mp hq).1
  ⟨hh.1,hh.2.trans ((Nat.div_le_self _ _).trans (Nat.sub_le _ _))⟩

private theorem card_q : (Q s).card ≤ X s := by
  have hs : Q s ⊆ Icc 1 (X s) := fun _ h => (mem_filter.mp h).1
  simpa only [Nat.card_Icc,Nat.add_sub_cancel] using card_le_card hs

private theorem pack_le {q t : ℕ} {B Z : ℝ} (hq : q ∈ Q s) (ht : t ∈ Q s)
    (hB : 0 ≤ B) (hZ : 0 ≤ Z) (hdiv : ∀ n ≤ s.N, (n.divisors.card : ℝ) ≤ B)
    (f : ℕ → ℕ → ℝ) (hf : ∀ v ∈ divis s q, ∀ z ∈ divis s t, |f v z| ≤ Z) :
    |pack s q t f| ≤ B^4*Z := by
  have ha {p : ℕ} (hp : p ∈ Q s) (v : ℕ) : |A s p v| ≤ B :=
    (A_fn_abs_le ..).trans (hdiv _ ((Nat.div_le_self _ _).trans (q_bounds s hp).2))
  have hc {p : ℕ} (hp : p ∈ Q s) : ((divis s p).card : ℝ) ≤ B :=
    (by exact_mod_cast card_filter_le _ _ : ((divis s p).card : ℝ) ≤ (p.divisors.card : ℝ)).trans
      (hdiv _ (q_bounds s hp).2)
  have hterm v (hv : v ∈ divis s q) z (hz : z ∈ divis s t) :
      |(A s q v*A s t z)*f v z| ≤ (B*B)*Z := by
    rw [abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul (ha hq v) (ha ht z) (abs_nonneg _) hB)
      (hf v hv z hz) (abs_nonneg _) (mul_nonneg hB hB)
  have hin v (hv : v ∈ divis s q) := (abs_sum_card (hterm v hv)).trans
    (mul_le_mul_of_nonneg_right (hc ht) (by positivity))
  exact (abs_sum_card hin).trans ((mul_le_mul_of_nonneg_right (hc hq)
    (by positivity)).trans_eq (by ring))

theorem coeff_le {B : ℝ} (w j : ℕ) {q : ℕ} (hq : q ∈ Q s) (hB : 0 ≤ B)
    (hdiv : ∀ n ≤ s.N, (n.divisors.card : ℝ) ≤ B) : |coeff s w j q| ≤ B^2 := by
  unfold coeff
  apply (abs_sum_card (B := B) (fun v _ => ?_)).trans
  · have hc : ((divis s q).card : ℝ) ≤ (q.divisors.card : ℝ) := by exact_mod_cast card_filter_le _ _
    exact (mul_le_mul_of_nonneg_right (hc.trans (hdiv _ (q_bounds s hq).2)) hB).trans_eq (sq B).symm
  · split_ifs
    · exact (A_fn_abs_le ..).trans (hdiv _ ((Nat.div_le_self _ _).trans (q_bounds s hq).2))
    · rw [abs_zero]; exact hB

theorem original_bulk_error {B Z : ℝ} {w : ℕ} (hw : 0 < w) (hn : 1 ≤ s.N) (ha : 1 ≤ s.a)
    (hB : 0 ≤ B) (hZ : 0 ≤ Z) (hdiv : ∀ n ≤ s.N, (n.divisors.card : ℝ) ≤ B)
    (hatom : ∀ q t r, s.a*q*r < s.N → s.a*t*r < s.N → |atom s q t r| ≤ Z) :
    |original s - bulk s w| ≤ B^4*Z*((X s : ℝ)^2*(2*w) +
      (X s : ℝ)*(B*((X s/(s.U+1) : ℕ) : ℝ)+(2*s.H+1))*(s.R : ℝ)) := by
  let F q t v z := ∑ r ∈ window s q t v z, atom s q t r
  let K q t v z := rounded s.R w (window s q t v z) (atom s q t)
  let full := ∑ q ∈ Q s, ∑ t ∈ Q s, pack s q t (F q t)
  have hpoint q t v z r (hr : r ∈ window s q t v z) : |atom s q t r| ≤ Z := by
    have h := (mem_filter.mp hr).2
    exact hatom q t r (by simpa only [Nat.mul_right_comm] using h.1.2)
      (by simpa only [Nat.mul_right_comm] using h.2.2)
  have hF q t v z : |F q t v z| ≤ (s.R : ℝ)*Z := by
    have hc : (window s q t v z).card ≤ s.R :=
      (card_filter_le ..).trans (by rw [Nat.card_Ico]; omega)
    exact (abs_sum_card (hpoint q t v z)).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hZ)
  have hcut {q t : ℕ} (hq : q ∈ Q s) (ht : t ∈ Q s) (v z : ℕ) :
      |F q t v z - K q t v z| ≤ 2*w*Z := by
    obtain ⟨L,U,hi⟩ := window_shape s v z hn ha (q_bounds s hq).1 (q_bounds s ht).1
    have hsub : window s q t v z ⊆ Ico s.R (2*s.R) := filter_subset .. 
    have hh := hpoint q t v z
    rw [hi] at hsub hh
    simpa only [F,K,hi] using rounded_error hw hsub (atom s q t) hZ hh
  have hcq : ((Q s).card : ℝ) ≤ X s := by exact_mod_cast card_q s
  have hbad {q : ℕ} (hq : q ∈ Q s) :
      (((Q s).filter fun t => ¬allowed s q t).card : ℝ) ≤
        B*((X s/(s.U+1) : ℕ) : ℝ)+(2*s.H+1) := by
    have hs : (Q s).filter (fun t => ¬allowed s q t) ⊆ (Icc 1 (X s)).filter
        (fun t => ¬(q.gcd t ≤ s.U ∧ (q+s.H < t ∨ t+s.H < q))) :=
      fun _ hh => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hh).1).1,(mem_filter.mp hh).2⟩
    have hd := (card_le_card hs).trans (excluded_outer_row_card (q_bounds s hq).1)
    exact (by exact_mod_cast hd : _ ≤ (q.divisors.card : ℝ)*((X s/(s.U+1) : ℕ) : ℝ)+(2*s.H+1)).trans
      (add_le_add (mul_le_mul_of_nonneg_right (hdiv _ (q_bounds s hq).2) (Nat.cast_nonneg _)) le_rfl)
  have hnmask : full - original s = ∑ q ∈ Q s, ∑ t ∈ (Q s).filter (fun t => ¬allowed s q t),
      pack s q t (F q t) := by
    unfold full original
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun q _ => ?_
    exact sub_eq_of_eq_add ((sum_filter_add_sum_filter_not (Q s) (allowed s q)
      (fun t => pack s q t (F q t))).symm.trans (add_comm ..))
  have hmask : |full-original s| ≤ (X s : ℝ)*(B*((X s/(s.U+1) : ℕ) : ℝ)+(2*s.H+1))*
      (B^4*((s.R : ℝ)*Z)) := by
    rw [hnmask]
    have hh q (hq : q ∈ Q s) := (abs_sum_card (fun t (ht : t ∈ (Q s).filter (fun t => ¬allowed s q t)) =>
      pack_le s hq (mem_filter.mp ht).1 hB (mul_nonneg (Nat.cast_nonneg _) hZ) hdiv (F q t)
        (fun v _ z _ => hF q t v z))).trans
      (mul_le_mul_of_nonneg_right (hbad hq) (by positivity))
    exact (abs_sum_card hh).trans ((mul_le_mul_of_nonneg_right hcq (by positivity)).trans_eq (by ring))
  have hrest : |full-bulk s w| ≤ (X s : ℝ)^2*(B^4*(2*w*Z)) := by
    rw [bulk_eq]
    change |(∑ q ∈ Q s, ∑ t ∈ Q s, pack s q t (F q t)) -
      ∑ q ∈ Q s, ∑ t ∈ Q s, pack s q t (K q t)| ≤ _
    simp only [← sum_sub_distrib,pack_sub]
    have hh q (hq : q ∈ Q s) := (abs_sum_card (fun t (ht : t ∈ Q s) =>
      pack_le s hq ht hB (show 0 ≤ 2*(w : ℝ)*Z by positivity) hdiv _ (fun v _ z _ => hcut hq ht v z))).trans
      (mul_le_mul_of_nonneg_right hcq (by positivity))
    exact (abs_sum_card hh).trans ((mul_le_mul_of_nonneg_right hcq (by positivity)).trans_eq (by ring))
  apply (abs_sub_le (original s) full (bulk s w)).trans
  rw [abs_sub_comm (original s) full]
  exact (add_le_add hmask hrest).trans_eq (by ring)

def budget (N : ℕ) := (N : ℝ)^(1/1000000 : ℝ)

theorem budget_pow (N m : ℕ) : (budget N)^m = (N : ℝ)^((m : ℝ)/1000000) := by
  unfold budget
  rw [← Real.rpow_natCast ((N : ℝ)^(1/1000000 : ℝ)) m,← Real.rpow_mul (Nat.cast_nonneg _)]
  congr 1; ring

theorem budget_eventual : ∃ n₀ : ℕ, 4 ≤ n₀ ∧ ∀ N ≥ n₀,
    1 ≤ budget N ∧ 3+Real.log (N : ℝ) ≤ budget N ∧
      ∀ n ≤ N^50, (n.divisors.card : ℝ) ≤ budget N := by
  let e : ℝ := 1/2000000
  have he : 0 < e := by norm_num [e]
  obtain ⟨A,hA,hτ⟩ := card_divisors_le_const_rpow (e/50) (by positivity)
  have hh := ((tendsto_rpow_atTop he).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop
    (max A (3+1/e))
  obtain ⟨n₀,h₀⟩ := Filter.eventually_atTop.mp hh
  refine ⟨max 4 n₀,le_max_left ..,?_⟩
  intro N hN
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp := zero_lt_one.trans_le hn
  have hh : max A (3+1/e) ≤ (N : ℝ)^e := h₀ N ((le_max_right ..).trans hN)
  have hx := Real.one_le_rpow hn he.le
  have hb : budget N = (N : ℝ)^e*(N : ℝ)^e := by rw [← Real.rpow_add hp]; norm_num [budget,e]
  rw [hb]
  refine ⟨one_le_mul_of_one_le_of_one_le hx hx,?_,?_⟩
  · have hlog := log_le_inv_mul_rpow e he hn
    apply (le_trans _ (mul_le_mul_of_nonneg_right ((le_max_right ..).trans hh) (by positivity)))
    nlinarith only [hx,hlog]
  · intro n hn'
    rcases Nat.eq_zero_or_pos n with rfl | hn₁
    · simp only [Nat.divisors_zero,card_empty,Nat.cast_zero]; positivity
    have hpow : (n : ℝ)^(e/50) ≤ (N : ℝ)^e := by
      apply (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hn' : (n : ℝ) ≤ (N : ℝ)^50)
        (by positivity : 0 ≤ e/50)).trans_eq
      rw [← Real.rpow_natCast (N : ℝ) 50,← Real.rpow_mul hp.le]
      congr 1; push_cast; ring
    exact (hτ n hn₁).trans (mul_le_mul ((le_max_left ..).trans hh) hpow (by positivity) (by positivity))

def width (N R : ℕ) := ⌊(R : ℝ)/(budget N)^1000⌋₊+1

set_option maxRecDepth 8192 in
theorem width_bounds {N R : ℕ} (hB : 1 ≤ budget N) (hR : (budget N)^1000 ≤ R) :
    0 < width N R ∧ (width N R : ℝ) ≤ 2*(R : ℝ)/(budget N)^1000 ∧
      ((cells R (width N R)).card : ℝ) ≤ 3*(budget N)^1000 := by
  let b := budget N
  change 1 ≤ b at hB
  have hb := zero_lt_one.trans_le hB
  have h₁ : 1 ≤ (R : ℝ)/b^1000 := (one_le_div (by positivity)).mpr hR
  have hlo : (R : ℝ)/b^1000 < (width N R : ℝ) := by
    simpa only [width,b,Nat.cast_add,Nat.cast_one] using Nat.lt_floor_add_one ((R : ℝ)/b^1000)
  have hhi := Nat.floor_le (show 0 ≤ (R : ℝ)/b^1000 by positivity)
  have hw : 0 < width N R := Nat.succ_pos _
  refine ⟨hw,?_,?_⟩
  · change ((⌊(R : ℝ)/b^1000⌋₊+1 : ℕ) : ℝ) ≤ 2*(R : ℝ)/b^1000
    push_cast; rw [mul_div_assoc]; linarith only [hhi,h₁]
  · rw [cells,card_range,Nat.cast_add,Nat.cast_one]
    have hd : ((2*R/width N R : ℕ) : ℝ)*(width N R : ℝ) ≤ 2*R := by exact_mod_cast Nat.div_mul_le_self (2*R) (width N R)
    have hr := (div_lt_iff₀ (pow_pos hb 1000)).mp hlo
    have h' : ((2*R/width N R : ℕ) : ℝ) ≤ 2*b^1000 := by
      apply le_of_mul_le_mul_right (a := (width N R : ℝ)) _ (by exact_mod_cast hw)
      linarith only [hd,hr]
    change _ ≤ 3*b^1000
    linarith only [h',one_le_pow₀ hB (n := 1000)]

set_option maxRecDepth 8192 in
theorem frozen_error {N a h V W R : ℕ} (hn : 4 ≤ N) (hr : rowAssumptions N a h V W R)
    (hlong : (N : ℝ)^(1199/20000 : ℝ) < R)
    (hb : 1 ≤ budget N) (hlog : 3+Real.log (N : ℝ) ≤ budget N)
    (hdiv : ∀ n ≤ N^50, (n.divisors.card : ℝ) ≤ budget N) :
    let s := frozenRow N a h V W R
    |original s-bulk s (width N R)| ≤ 40*((N : ℝ)^2/R)/(budget N)^990 := by
  intro s
  let B := budget N
  change 1 ≤ B at hb
  have hb' := zero_lt_one.trans_le hb
  let x := (N : ℝ)/R
  obtain ⟨ha,_,_,_,_,_,_,_,_,hRp,hRN⟩ := hr
  have hx : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp := zero_lt_one.trans_le hx
  have hrp : (0 : ℝ) < R := by exact_mod_cast hRp
  have hR : B^1000 ≤ (R : ℝ) := by
    rw [show B^1000 = _ from budget_pow N 1000]
    exact (Real.rpow_le_rpow_of_exponent_le hx (by norm_num)).trans hlong.le
  obtain ⟨hw,hw',_⟩ := width_bounds hb hR
  change (width N R : ℝ) ≤ 2*(R : ℝ)/B^1000 at hw'
  have hN₁ : 1 ≤ N := by omega
  have hτ (n : ℕ) (hn' : n ≤ N^2) := hdiv n (hn'.trans (Nat.pow_le_pow_right hN₁ (by decide)))
  have hg1 : 1 ≤ s.G₀ := Nat.le_floor (Real.one_le_rpow hx (by norm_num))
  have hgn : s.G₀ ≤ N := Nat.floor_le_of_le (Real.rpow_le_self_of_one_le hx (by norm_num))
  have hhg := Real.log_le_log (by exact_mod_cast hg1 : (0 : ℝ) < s.G₀) (by exact_mod_cast hgn : (s.G₀ : ℝ) ≤ N)
  have herr := original_bulk_error s hw hN₁ ha hb'.le (Z := 5*B^6) (by positivity)
    (fun n hh => hτ n (hh.trans (Nat.le_self_pow (by decide) N)))
    (fun q t r hh hu => atom_le s q t r (by change 3 ≤ N; omega) hb (by change Real.log (N : ℝ) ≤ budget N; linarith)
      (by change 1+Real.log (s.G₀ : ℝ) ≤ budget N; linarith) hτ hh hu)
  have hX : (X s : ℝ) ≤ x := by
    apply (le_div_iff₀ hrp).mpr
    exact_mod_cast ((Nat.mul_le_mul_left (X s) (Nat.le_mul_of_pos_left R ha)).trans
      ((Nat.div_mul_le_self (N-1) (a*R)).trans (Nat.sub_le _ _)))
  have hU : B^1001 ≤ ((s.U+1 : ℕ) : ℝ) := by
    calc B^1001 = _ := budget_pow N 1001
         _ ≤ (N : ℝ)^(1/100 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
         _ ≤ _ := by simpa only [s,frozenRow,Nat.cast_add,Nat.cast_one] using
                       (Nat.lt_floor_add_one ((N : ℝ)^(1/100 : ℝ))).le
  have hd : B*((X s/(s.U+1) : ℕ) : ℝ) ≤ x/B^1000 := by
    apply (le_div_iff₀ (pow_pos hb' _)).mpr
    calc
      _ = ((X s/(s.U+1) : ℕ) : ℝ)*B^1001 := by rw [pow_succ B 1000]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hU (Nat.cast_nonneg _)
      _ ≤ (X s : ℝ) := by exact_mod_cast Nat.div_mul_le_self (X s) (s.U+1)
      _ ≤ x := hX
  have hH : 2*(s.H : ℝ)+1 ≤ 3*x/B^1000 := by
    have hH' : (s.H : ℝ) ≤ (N : ℝ)^(1/10 : ℝ) := Nat.floor_le (by positivity)
    have hprod : (N : ℝ)^(1/10 : ℝ)*B^1000*(R : ℝ) ≤ N := by
      apply (mul_le_mul_of_nonneg_left hRN (by positivity : 0 ≤ (N : ℝ)^(1/10 : ℝ)*B^1000)).trans
      rw [show B^1000 = _ from budget_pow N 1000,← Real.rpow_add hp,← Real.rpow_add hp]
      exact Real.rpow_le_self_of_one_le hx (by norm_num)
    have hsc : (N : ℝ)^(1/10 : ℝ) ≤ x/B^1000 := by
      rw [le_div_iff₀ (pow_pos hb' _),show x = (N : ℝ)/R from rfl,le_div_iff₀ hrp]; exact hprod
    rw [mul_div_assoc]; linarith only [hH',hsc,Real.one_le_rpow hx (by norm_num : (0 : ℝ) ≤ 1/10)]
  have hsc := add_le_add hd hH
  have hx₀ : 0 ≤ x := by positivity
  apply herr.trans
  change B^4*(5*B^6)*((X s : ℝ)^2*(2*(width N R : ℝ))+
    (X s : ℝ)*(B*((X s/(s.U+1) : ℕ) : ℝ)+(2*(s.H : ℝ)+1))*(R : ℝ)) ≤ _
  apply (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hX 2)
    (mul_le_mul_of_nonneg_left hw' (by norm_num : (0 : ℝ) ≤ 2)) (by positivity) (sq_nonneg _))
    (mul_le_mul_of_nonneg_right (mul_le_mul hX hsc (by positivity) hx₀) hrp.le))
    (by positivity : 0 ≤ B^4*(5*B^6))).trans_eq
  change _ = 40*((N : ℝ)^2/R)/B^990
  simp only [x]; field_simp; ring

/-- A fixed interval, two fixed coefficient sequences, and no outer pair mask. -/
def FixedRows : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
    ∀ a h V W R, rowAssumptions N a h V W R → (N : ℝ)^(1199/20000 : ℝ) < R →
    let s := frozenRow N a h V W R
    ∀ L U : ℕ, 0 < L → ∀ c f : ℕ → ℝ,
      (∀ q ∈ Q s, |c q| ≤ (budget N)^2) → (∀ t ∈ Q s, |f t| ≤ (budget N)^2) →
      |bilinear s (Ico L U) c f| ≤ C*((N : ℝ)^2/R)/(budget N)^2000

private theorem short_zero {N a h V W R : ℕ} (hn : 1 ≤ N)
    (hR : (R : ℝ) ≤ (N : ℝ)^(1199/20000 : ℝ)) :
    frozenMoment (regime2Mask nonprincipalAt) N a h V W R = 0 := by
  have hx : (1 : ℝ) ≤ N := by exact_mod_cast hn
  have hRN := hR.trans (Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (1199/20000 : ℝ) ≤ 51/100))
  unfold frozenMoment
  apply (totalForm_congr _ _ _ _ _ _ _ _ _ _ _ _ _ (F' := fun _ _ _ _ _ => 0) ?_).trans
  · unfold totalForm; simp only [mul_zero,sum_const_zero]
  · intro q t k l I _ _ hg
    unfold regime2Mask
    split_ifs with hp
    · have hs : ¬k.lcm l ≤ R := fun hh => hR.not_gt (regime2_real_support hn hp.1 hp.2 hg hh hRN).1
      simp only [nonprincipalAt,countAt,F_AA_count,principalAt,hs,false_and,ite_false,sub_self]
    · rfl

set_option maxRecDepth 8192 in
theorem nonprincipal_of_fixed_rows (H : FixedRows) : frozenBound (regime2Mask nonprincipalAt) := by
  obtain ⟨C,hC,N₀,h₀,hfixed⟩ := H
  obtain ⟨n₀,_,hbudget⟩ := budget_eventual
  refine ⟨40+3*C,by positivity,max N₀ n₀,h₀.trans (le_max_left ..),?_⟩
  intro N hN he a h V W R hr
  have hN' := (le_max_left ..).trans hN
  have hn := h₀.trans hN'
  obtain ⟨hb,hlog,hdiv⟩ := hbudget N ((le_max_right ..).trans hN)
  let B := budget N
  let s := frozenRow N a h V W R
  let w := width N R
  have hb' : 0 < B := zero_lt_one.trans_le hb
  have hx : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  by_cases hlong : (N : ℝ)^(1199/20000 : ℝ) < R
  swap
  · rw [short_zero (by omega) (le_of_not_gt hlong),abs_zero]; positivity
  have hRp := hr.2.2.2.2.2.2.2.2.2.1
  have hrp : (0 : ℝ) < R := by exact_mod_cast hRp
  have hR : B^1000 ≤ (R : ℝ) := by
    rw [show B^1000 = _ from budget_pow N 1000]
    exact (Real.rpow_le_rpow_of_exponent_le hx (by norm_num)).trans hlong.le
  obtain ⟨hw,_,hcard⟩ := width_bounds hb hR
  have hτ (n : ℕ) (hn' : n ≤ N) := hdiv n (hn'.trans (Nat.le_self_pow (by decide) N))
  have hz : 0 ≤ C*((N : ℝ)^2/R)/B^2000 := by positivity
  have hblock (j : ℕ) (_ : j ∈ cells R w) :
      |bilinear s (cell w j) (coeff s w j) (coeff s w j)| ≤ C*((N : ℝ)^2/R)/B^2000 := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · have hnot (q v : ℕ) : ¬cell w 0 ⊆ band s q v := by
        intro hh
        have hmem : 0 ∈ cell w 0 := (mem_cell hw).mpr (Nat.zero_div _)
        have hr₀ := (mem_Ico.mp (mem_filter.mp (hh hmem)).1).1
        change R ≤ 0 at hr₀; omega
      simp only [bilinear,coeff,hnot,ite_false,sum_const_zero,zero_mul,abs_zero]; exact hz
    · exact hfixed N hN' he a h V W R hr hlong (j*w) ((j+1)*w) (Nat.mul_pos hj hw) _ _
        (fun _ hq => coeff_le s w j hq hb'.le hτ) (fun _ hq => coeff_le s w j hq hb'.le hτ)
  have hbulk : |bulk s w| ≤ 3*C*((N : ℝ)^2/R)/B^1000 := by
    apply (abs_sum_card hblock).trans
    apply (mul_le_mul_of_nonneg_right hcard hz).trans_eq
    change 3*B^1000*(C*((N : ℝ)^2/R)/B^2000) = _
    field_simp
  have hE := frozen_error hn hr hlong hb hlog hdiv
  change |original s-bulk s w| ≤ 40*((N : ℝ)^2/R)/B^990 at hE
  have hl := Real.log_pos (by exact_mod_cast (show 1 < N by omega) : (1 : ℝ) < N)
  have hlB : Real.log (N : ℝ) ≤ B := by dsimp only [B]; linarith
  have hpow (m : ℕ) (hm : 52 ≤ m) : (Real.log (N : ℝ))^52 ≤ B^m :=
    (pow_le_pow_left₀ hl.le hlB 52).trans (pow_le_pow_right₀ hb hm)
  rw [frozen_original]
  change |original s| ≤ _
  apply (by simpa only [sub_add_cancel] using abs_add_le (original s-bulk s w) (bulk s w) :
    |original s| ≤ |original s-bulk s w|+|bulk s w|).trans
  apply (add_le_add hE hbulk).trans
  exact (add_le_add (div_le_div_of_nonneg_left (by positivity) (pow_pos hl _) (hpow 990 (by decide)))
    (div_le_div_of_nonneg_left (by positivity) (pow_pos hl _) (hpow 1000 (by decide)))).trans_eq (by ring)

end RegimeTwo

end

end GoldbachDenseDivisors
