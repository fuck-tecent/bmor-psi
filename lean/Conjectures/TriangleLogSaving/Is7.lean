import Mathlib

namespace PrefixTest
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology
def d : (ℕ → Bool) → ℕ → ℕ := fun P n =>
  if n = 0 then 0 else
   ((Finset.univ : Finset (Fin (n-1) → Fin (n+1))).filter (fun f =>
     (∏ i : Fin (n-1), (i.val+2)^(f i).val) = n ∧
     ∀ i, (f i).val ≠ 0 → P (i.val+2))).card
def A : (ℕ → Bool) → ℝ → ℝ := fun P x => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (d P n : ℝ)
def L : (ℕ → Bool) → ℕ → ℝ := fun P n =>
  ∑ p ∈ Finset.Icc 2 n, if P p ∧ ((Finset.Icc 1 n).filter (fun k : ℕ => p^k = n)).card > 0 then Real.log p else 0
def S : (ℕ → ℝ) → ℕ → ℝ := fun f N =>
  ∑ a ∈ Finset.Icc 1 N, (f a-1) * ∑ b ∈ Finset.Icc 1 (N-a), (f b-1)
def R : (ℕ → Bool) → ℕ → ℝ := fun P N =>
  |S (L P) N - S (fun n => ArithmeticFunction.vonMangoldt n) N| / ((N:ℝ)*Real.log N^2)
def f : (ℕ → Bool) → ℂ → ℝ → ℂ := fun P s x => ((A P x - x : ℝ):ℂ)*(x:ℂ)^(-s-1)
def F : (ℕ → Bool) → ℕ → ℂ → ℂ := fun P M s => s+s*(s-1)*
  ∫ x in Set.Ici (1:ℝ), if M = 0 ∨ x ≤ (M:ℝ) then f P s x else 0
def wind : (ℝ → ℂ) → ℤ → Prop := fun h k =>
  ∃ u : ℝ → ℂ, ContinuousOn u (Set.Icc 0 1) ∧
    (∀ t ∈ Set.Icc (0:ℝ) 1, Complex.exp (u t) = h t) ∧
    u 1 - u 0 = 2*(Real.pi:ℂ)*Complex.I*(k:ℂ)
def Z : ℂ → ℂ := fun s => if s = 1 then 1 else (s-1)*riemannZeta s
def test : (ℕ → Bool) → ℕ → ℝ → ℕ → ℕ → ℝ → ℝ → ℝ → Prop := fun P M θ D j T r b =>
  let σ := θ+(1/2-θ)/((j:ℝ)+1)
  let p : ℝ → ℂ := fun t =>
    let x := σ+(2-σ)*max 0 (min 1 (min (4*t) (3-4*t)))
    let y := -T+2*T*max 0 (min 1 (min (4*t-1) (4-4*t)))
    (x:ℂ)+(y:ℂ)*Complex.I
  let J := Set.Icc (0:ℝ) 1
  (∀ s : ℂ, σ ≤ s.re → s.re ≤ 2 → |s.im| ≤ T →
    (1/(j:ℝ) ≤ |s.re-1/2| ∨ s ∈ p '' J) → b*r ≤ ‖F P M s‖) ∧
  ∃ k h : ℤ, wind (F P M ∘ p) k ∧ wind (Z ∘ p) h ∧
    |(k:ℝ)-(h:ℝ)| ≤ (D:ℝ)*Real.log (2+(j:ℝ))
def tail : ℕ → ℝ → ℕ → ℕ → ℝ → ℝ := fun M θ C j T =>
  let u := (1/2-θ)/((j:ℝ)+1)
  (C:ℝ)*(2+T)^2*(M:ℝ)^(-u)/u
def valid : ℚ → ℕ → ℕ → (ℕ → ℚ) → (ℕ → ℚ) → Prop := fun θ C D T r =>
  0 < θ ∧ θ < 1/4 ∧ 1 ≤ C ∧ 1 ≤ D ∧
  ∀ j : ℕ, 1 ≤ j → (j:ℚ) < T j ∧ T j < (j:ℚ)+1 ∧ 0 < r j
def full := fun (P : ℕ → Bool) (θ : ℚ) (C D : ℕ) (T r : ℕ → ℚ) =>
 valid θ C D T r ∧
 (∀ x : ℝ, 1 ≤ x → |A P x-x| ≤ (C:ℝ)*x^(θ:ℝ)) ∧
 ∀ i : ℕ, 1 ≤ i → test P 0 θ D i (T i) (r i) 2

def rect (σ T : ℝ) := {s : ℂ | σ ≤ s.re ∧ s.re ≤ 2 ∧ |s.im| ≤ T}
def box (σ T t : ℝ) : ℂ :=
    let x := σ+(2-σ)*max 0 (min 1 (min (4*t) (3-4*t)))
    let y := -T+2*T*max 0 (min 1 (min (4*t-1) (4-4*t)))
    (x:ℂ)+(y:ℂ)*Complex.I
def sig (θ : ℝ) (j : ℕ) : ℝ := θ+(1/2-θ)/((j:ℝ)+1)
def control (P : ℕ → Bool) (θ : ℝ) (C : ℕ) :=
  ∀ x : ℝ, 1 ≤ x → |A P x-x| ≤ (C:ℝ)*x^θ

def cm (P : ℕ → Bool) (M : ℕ) (θ : ℝ) (C : ℕ) :=
  ∀ x : ℝ, 1 ≤ x → M = 0 ∨ x ≤ (M:ℝ) → |A P x-x| ≤ (C:ℝ)*x^θ
def matchTo (P Q : ℕ → Bool) (m : ℕ) :=
  ∀ i ∈ Finset.Icc 2 m, P i = Q i
def truncP (P : ℕ → Bool) (m : ℕ) := fun i => if 2 ≤ i ∧ i ≤ m then P i else false
def finiteTest (P : ℕ → Bool) (M : ℕ) (θ : ℚ) (C D : ℕ) (T r : ℕ → ℚ)
    (N : ℕ → ℕ) (J : ℕ) :=
  max J (N J) ≤ M ∧ (∀ p : ℕ, P p → 2 ≤ p ∧ p ≤ M) ∧
  (∀ x : ℝ, 1 ≤ x → x ≤ (M:ℝ) → |A P x-x| ≤ (C:ℝ)*x^(θ:ℝ)) ∧
  ∀ j ∈ Finset.Icc 1 J, (j:ℝ) < R P (N j) ∧
    tail M θ C j (T j) ≤ (r j:ℝ) ∧ test P M θ D j (T j) (r j) 2


private lemma prefixD {P Q : ℕ → Bool} {m n : ℕ} (h : matchTo P Q m) (hn : n ≤ m) :
    d P n = d Q n := by
  by_cases hn0 : n = 0
  · simp [d, hn0]
  have hi (i : Fin (n-1)) : P (i.val+2) = Q (i.val+2) := by
    have hv := i.isLt
    exact h _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  simp only [d, ite_eq_right hn0]
  apply congrArg Finset.card
  apply Finset.ext
  intro f
  simp only [Finset.mem_filter, hi]

lemma sameA {P Q : ℕ → Bool} {m : ℕ} (h : matchTo P Q m) {x : ℝ} (hx : x ≤ (m:ℝ)) :
    A P x = A Q x := by
  have hm : ⌊x⌋₊ ≤ m := (Nat.floor_mono hx).trans_eq (Nat.floor_natCast m)
  unfold A
  refine Finset.sum_congr rfl ?_
  intro n hn
  rw [prefixD h ((Finset.mem_Icc.mp hn).2.trans hm)]

private lemma prefixL {P Q : ℕ → Bool} {m n : ℕ} (h : matchTo P Q m) (hn : n ≤ m) :
    L P n = L Q n := by
  unfold L
  refine Finset.sum_congr rfl ?_
  intro p hp
  obtain ⟨hp1,hp2⟩ := Finset.mem_Icc.mp hp
  have he := h p (Finset.mem_Icc.mpr ⟨hp1, hp2.trans hn⟩)
  simp only [he]

lemma sameR {P Q : ℕ → Bool} {m n : ℕ} (h : matchTo P Q m) (hn : n ≤ m) :
    R P n = R Q n := by
  have he : S (L P) n = S (L Q) n := by
    unfold S
    refine Finset.sum_congr rfl ?_
    intro a ha
    rw [prefixL h ((Finset.mem_Icc.mp ha).2.trans hn)]
    apply congrArg (fun t : ℝ => (L Q a - 1) * t)
    refine Finset.sum_congr rfl ?_
    intro b hb
    have hbn : b ≤ m := (Finset.mem_Icc.mp hb).2.trans ((Nat.sub_le n a).trans hn)
    rw [prefixL h hbn]
  unfold R
  rw [he]

lemma truncMatch (P : ℕ → Bool) {k m : ℕ} (hk : k ≤ m) :
    matchTo (truncP P m) P k := by
  intro i hi
  obtain ⟨hl,hr⟩ := Finset.mem_Icc.mp hi
  exact ite_eq_left (show 2 ≤ i ∧ i ≤ m from ⟨hl,hr.trans hk⟩)

lemma truncFinite (P : ℕ → Bool) (m : ℕ) :
    ∀ p : ℕ, truncP P m p → 2 ≤ p ∧ p ≤ m := by
  intro p hp
  by_contra hn
  simp [truncP, hn] at hp


private def mlDom (C : ℕ) (θ σ x : ℝ) := (C:ℝ) * x ^ (θ-σ-1)
private def mlCut (P : ℕ → Bool) (M : ℕ) (s : ℂ) (x : ℝ) :=
  if M = 0 ∨ x ≤ (M:ℝ) then f P s x else 0

private lemma mlInt (C : ℕ) {θ σ : ℝ} (hσ : θ < σ) :
    Integrable (mlDom C θ σ) (volume.restrict (Set.Ici (1:ℝ))) := by
  change IntegrableOn (mlDom C θ σ) (Set.Ici (1:ℝ))
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  exact (integrableOn_Ioi_rpow_of_lt (a := θ-σ-1) (by linarith) zero_lt_one).const_mul (C:ℝ)

private lemma mlMeas (P : ℕ → Bool) (M : ℕ) (s : ℂ) :
    AEStronglyMeasurable (mlCut P M s) (volume.restrict (Set.Ici (1:ℝ))) := by
  have hA : Measurable (A P) :=
    (measurable_of_countable (fun n : ℕ => ∑ j ∈ Icc 1 n, (d P j : ℝ))).comp
      Nat.measurable_floor
  have hp : ContinuousOn (fun x : ℝ => (x:ℂ)^(-s-1)) (Set.Ici (1:ℝ)) := by
    refine continuousOn_of_forall_continuousAt fun x hx => ?_
    exact Complex.continuousAt_ofReal_cpow_const x _ (.inr (by linarith [Set.mem_Ici.mp hx]))
  have hf : AEStronglyMeasurable (f P s) (volume.restrict (Set.Ici (1:ℝ))) :=
    (Complex.measurable_ofReal.comp (hA.sub measurable_id)).aestronglyMeasurable.mul
      (hp.aestronglyMeasurable measurableSet_Ici)
  by_cases hm : M = 0
  · rw [show mlCut P M s = f P s by funext x; simp [mlCut,hm]]
    exact hf
  · have he : mlCut P M s = (Set.Iic (M:ℝ)).indicator (f P s) := by
      funext x
      simp [mlCut, hm, Set.indicator]
    rw [he]
    exact hf.indicator measurableSet_Iic

private lemma mlPoint {P : ℕ → Bool} {θ σ : ℝ} {C : ℕ}
    {s : ℂ} (hs : σ ≤ s.re) {x : ℝ} (hx : 1 ≤ x)
    (h : |A P x - x| ≤ (C:ℝ)*x^θ) :
    ‖f P s x‖ ≤ mlDom C θ σ x := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  rw [f, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.sub_re, Complex.neg_re, Complex.one_re]
  calc
    _ ≤ (C:ℝ) * x^θ * x^(-s.re-1) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = (C:ℝ) * x^(θ + (-s.re-1)) := by rw [mul_assoc, ← Real.rpow_add hx0]
    _ ≤ mlDom C θ σ x := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx (by linarith : θ + (-s.re-1) ≤ θ-σ-1))
      (Nat.cast_nonneg _)

private lemma mlBound {P : ℕ → Bool} {θ σ : ℝ} {C : ℕ}
    {M : ℕ} (h : cm P M θ C) {s : ℂ} (hs : σ ≤ s.re) :
    ∀ᵐ x ∂volume.restrict (Set.Ici (1:ℝ)), ‖mlCut P M s x‖ ≤ mlDom C θ σ x := by
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ici] with x hx
  unfold mlCut
  split
  · rename_i he
    exact mlPoint hs hx (h x hx he)
  · rw [norm_zero]
    have hx0 := zero_lt_one.trans_le (Set.mem_Ici.mp hx)
    unfold mlDom
    positivity

lemma contF {P : ℕ → Bool} {θ σ T : ℝ} {C : ℕ} {M : ℕ} (h : cm P M θ C)
    (hσ : θ < σ) : ContinuousOn (F P M) (rect σ T) := by
  have hi : ContinuousOn
      (fun s : ℂ => ∫ x in Set.Ici (1:ℝ), mlCut P M s x) (rect σ T) := by
    refine continuousOn_of_dominated (F := mlCut P M) (μ := volume.restrict (Set.Ici (1:ℝ)))
      (fun s _ => mlMeas P M s) (fun s hs => mlBound h hs.1) (mlInt C hσ) ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ici] with x hx
    have hx0 : (x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [Set.mem_Ici.mp hx])
    by_cases hm : M = 0 ∨ x ≤ (M:ℝ)
    · simp only [mlCut, ite_eq_left hm, f]
      exact continuousOn_const.mul
        ((continuousOn_id.neg.sub continuousOn_const).const_cpow (.inl hx0))
    · simp only [mlCut, ite_eq_right hm]
      exact continuousOn_const
  exact continuousOn_id.add ((continuousOn_id.mul (continuousOn_id.sub continuousOn_const)).mul hi)

private lemma mlTail {P Q : ℕ → Bool} {θ σ : ℝ} {C M k : ℕ}
    (hp : cm P 0 θ C) (hq : cm Q M θ C) (hσ : θ < σ) (hk : k ≤ M)
    (heq : matchTo Q P k) {s : ℂ} (hs : σ ≤ s.re) :
    ‖(∫ x in Set.Ici (1:ℝ), mlCut Q M s x) -
      (∫ x in Set.Ici (1:ℝ), mlCut P 0 s x)‖ ≤
      2 * ∫ x in Set.Ioi (k:ℝ), mlDom C θ σ x ∂volume.restrict (Set.Ici (1:ℝ)) := by
  have hi := mlInt C hσ
  have hc := hi.mono' (mlMeas Q M s) (mlBound hq hs)
  have hd := hi.mono' (mlMeas P 0 s) (mlBound hp hs)
  rw [← integral_sub hc hd, ← integral_indicator measurableSet_Ioi, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((hi.indicator measurableSet_Ioi).const_mul 2) ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ici, mlBound hq hs, mlBound hp hs]
    with x hx h1 h2
  by_cases hxk : (k:ℝ) < x
  · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hxk)]
    exact (norm_sub_le _ _).trans (by linarith only [h1,h2])
  · have hx' := le_of_not_gt hxk
    have hM := hx'.trans (Nat.cast_le.mpr hk)
    rw [Set.indicator_of_notMem (show x ∉ Set.Ioi (k:ℝ) from hxk)]
    simp [mlCut,hM,f,sameA heq hx']

lemma closeF {θ σ T ε : ℝ} (C : ℕ)
    (hσ : θ < σ) (hs : 0 ≤ σ) (ht : 0 ≤ T) (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ (P Q : ℕ → Bool) (M : ℕ), k ≤ M →
      cm P 0 θ C → cm Q M θ C → matchTo Q P k →
      ∀ s ∈ rect σ T, ‖F Q M s - F P 0 s‖ ≤ ε := by
  let B := (2+T)*(3+T)
  have hl : Tendsto (fun k : ℕ => B * (2 *
      ∫ x in Set.Ioi (k:ℝ), mlDom C θ σ x ∂volume.restrict (Set.Ici (1:ℝ))))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ((tendsto_integral_Ioi_zero (f := mlDom C θ σ) (μ := volume.restrict (Set.Ici (1:ℝ)))
        (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul 2).const_mul B
  filter_upwards [hl.eventually_lt_const he] with k hM
  intro P Q M hk hP hQ heq s hrect
  obtain ⟨hlo, hhi, him⟩ := hrect
  have hsn : ‖s‖ ≤ 2+T := by
    apply (Complex.norm_le_abs_re_add_abs_im s).trans
    rw [abs_of_nonneg (hs.trans hlo)]
    exact add_le_add hhi him
  have hsn' : ‖s-1‖ ≤ 3+T := by
    apply (norm_sub_le s 1).trans
    rw [norm_one]
    linarith
  have hp : ‖s*(s-1)‖ ≤ B := by
    rw [norm_mul]
    exact mul_le_mul hsn hsn' (norm_nonneg _) (by positivity)
  change ‖(s+s*(s-1)*(∫ x in Set.Ici (1:ℝ), mlCut Q M s x)) -
    (s+s*(s-1)*(∫ x in Set.Ici (1:ℝ), mlCut P 0 s x))‖ ≤ ε
  rw [add_sub_add_left_eq_sub, ← mul_sub, norm_mul]
  exact (mul_le_mul hp (mlTail hP hQ hσ hk heq hlo) (norm_nonneg _)
    (show 0 ≤ B by unfold B; positivity)).trans hM.le


private lemma boxIn {σ T : ℝ} (hs : σ ≤ 2) (ht : 0 ≤ T) (t : ℝ) :
    box σ T t ∈ rect σ T := by
  have aux (u v : ℝ) (hu : 0 ≤ u) (hu1 : u ≤ 1) (hv : 0 ≤ v) (hv1 : v ≤ 1) :
      ((σ+(2-σ)*u : ℝ):ℂ) + ((-T+2*T*v : ℝ):ℂ)*Complex.I ∈ rect σ T := by
    simp only [rect,Set.mem_ofPred_eq,Complex.add_re,Complex.add_im,Complex.mul_re,
      Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,mul_one,zero_add,add_zero,sub_zero,abs_le]
    have a := sub_nonneg.mpr hs
    have b : 0 ≤ 2*T := by linarith
    refine ⟨?_,?_,?_,?_⟩
    · linarith only [mul_nonneg a hu]
    · linarith only [mul_le_mul_of_nonneg_left hu1 a]
    · linarith only [mul_nonneg b hv]
    · linarith only [mul_le_mul_of_nonneg_left hv1 b]
  unfold box
  exact aux _ _ (le_max_left _ _) (max_le zero_le_one (min_le_left _ _))
    (le_max_left _ _) (max_le zero_le_one (min_le_left _ _))

lemma moveTest {P Q : ℕ → Bool} {M N D j : ℕ} {θ T r b r' b' ε : ℝ}
    (hs : sig θ j ≤ 2) (ht : 0 ≤ T) (hpos : 0 < b'*r') (hh : b'*r' + ε ≤ b*r)
    (hm : ContinuousOn (F P M) (rect (sig θ j) T))
    (hn : ContinuousOn (F Q N) (rect (sig θ j) T))
    (he : ∀ s ∈ rect (sig θ j) T, ‖F Q N s - F P M s‖ ≤ ε)
    (ha : test P M θ D j T r b) : test Q N θ D j T r' b' := by
  let γ := box (sig θ j) T
  let J := Set.Icc (0:ℝ) 1
  obtain ⟨lb,k,h,⟨u,cu,eu,du⟩,zw,dis⟩ := ha
  change ∀ s : ℂ, sig θ j ≤ s.re → s.re ≤ 2 → |s.im| ≤ T →
    (1/(j:ℝ) ≤ |s.re-1/2| ∨ s ∈ γ '' J) → b*r ≤ ‖F P M s‖ at lb
  change ∀ t ∈ J, Complex.exp (u t) = F P M (γ t) at eu
  constructor
  · intro s lo hi im side
    have err := he s ⟨lo,hi,im⟩
    have rev := norm_sub_norm_le (F P M s) (F Q N s)
    rw [norm_sub_rev] at rev
    linarith only [rev,err,hh,lb s lo hi im side]
  · refine ⟨k,h,?_,zw,dis⟩
    have cγ : Continuous γ := by unfold γ box; fun_prop
    have maps : Set.MapsTo γ J (rect (sig θ j) T) := fun t _ => boxIn hs ht t
    have cl : γ 1 = γ 0 := by norm_num [γ,box,min_def,max_def]
    have less (t : ℝ) (jt : t ∈ J) :
        ‖F Q N (γ t) - F P M (γ t)‖ < ‖F P M (γ t)‖ := by
      obtain ⟨a,b₀,c⟩ := maps jt
      have v := lb (γ t) a b₀ c (Or.inr ⟨t,jt,rfl⟩)
      linarith only [he (γ t) (maps jt),hpos,hh,v]
    have nz (t : ℝ) (jt : t ∈ J) : F P M (γ t) ≠ 0 :=
      norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg _) (less t jt))
    let q := fun t : ℝ => F Q N (γ t) / F P M (γ t)
    have cq : ContinuousOn q J :=
      (hn.comp cγ.continuousOn maps).div (hm.comp cγ.continuousOn maps) nz
    have slit (t : ℝ) (jt : t ∈ J) : q t ∈ Complex.slitPlane := by
      have eq : ‖q t - 1‖ < 1 := by
        unfold q
        rw [div_sub_one (nz t jt),norm_div,div_lt_iff₀ (norm_pos_iff.mpr (nz t jt)),one_mul]
        exact less t jt
      have v := Complex.mem_slitPlane_of_norm_lt_one eq
      rwa [show 1 + (q t - 1) = q t by ring] at v
    refine ⟨fun t => u t + Complex.log (q t), cu.add (cq.clog slit),?_,?_⟩
    · intro t jt
      change Complex.exp (u t + Complex.log (q t)) = F Q N (γ t)
      rw [Complex.exp_add,eu t jt,Complex.exp_log (Complex.slitPlane_ne_zero (slit t jt))]
      exact mul_div_cancel₀ _ (nz t jt)
    · have qe : q 1 = q 0 := by unfold q; rw [cl]
      dsimp only
      rw [qe,← du]
      ring


lemma grow {K : Set (ℕ → Bool)} (hne : K.Nonempty)
    (bad : ¬ ∃ P ∈ K, ∃ (m : ℕ) (B : ℝ), 2 ≤ m ∧
      ∀ Q ∈ K, matchTo Q P m → ∀ N : ℕ, 3 ≤ N → R Q N ≤ B) :
    ∃ N : ℕ → ℕ, StrictMono N ∧ 3 ≤ N 1 ∧
      ∀ J : ℕ, 1 ≤ J → ∃ P ∈ K, ∀ j ∈ Finset.Icc 1 J, (j:ℝ) < R P (N j) := by
  classical
  let T := {P : ℕ → Bool // P ∈ K} × {n : ℕ // 2 ≤ n}
  have step (j : ℕ) (a : T) : ∃ c : T, a.2.val < c.2.val ∧
      matchTo c.1.val a.1.val a.2.val ∧ ((j+1:ℕ):ℝ) < R c.1.val c.2.val := by
    obtain ⟨i,_,hi⟩ := (range (a.2.val+1)).exists_max_image (R a.1.val)
      ⟨0,mem_range.mpr (Nat.succ_pos _)⟩
    let B : ℝ := max ((j+1:ℕ):ℝ) (R a.1.val i)
    have ex : ∃ Q ∈ K, matchTo Q a.1.val a.2.val ∧ ∃ n : ℕ, 3 ≤ n ∧ B < R Q n := by
      by_contra hx
      apply bad
      refine ⟨a.1.val,a.1.property,a.2.val,B,a.2.property,?_⟩
      intro Q hQ hm n hn
      exact le_of_not_gt fun gt => hx ⟨Q,hQ,hm,n,hn,gt⟩
    obtain ⟨Q,hQ,hm,n,hn,gt⟩ := ex
    refine ⟨⟨⟨Q,hQ⟩,⟨n,by omega⟩⟩,?_,hm,lt_of_le_of_lt (le_max_left ((j+1:ℕ):ℝ) (R a.1.val i)) gt⟩
    change a.2.val < n
    by_contra h
    have hn' := le_of_not_gt h
    have hu := hi n (mem_range.mpr (Nat.lt_succ_of_le hn'))
    rw [sameR hm hn'] at gt
    exact (not_lt_of_ge (hu.trans (le_max_right ((j+1:ℕ):ℝ) (R a.1.val i)))) gt
  obtain ⟨P,hP⟩ := hne
  let advance (j : ℕ) (a : T) := Classical.choose (step j a)
  let p : ℕ → T := Nat.rec (motive := fun _ => T) ⟨⟨P,hP⟩,⟨2,le_rfl⟩⟩ advance
  let N (j : ℕ) := (p j).2.val
  have spec (j : ℕ) : N j < N (j+1) ∧
      matchTo (p (j+1)).1.val (p j).1.val (N j) ∧
      ((j+1:ℕ):ℝ) < R (p (j+1)).1.val (N (j+1)) :=
    Classical.choose_spec (step j (p j))
  have inc : StrictMono N := strictMono_nat_of_lt_succ fun j => (spec j).1
  have first : 3 ≤ N 1 := Nat.succ_le_of_lt (lt_of_le_of_lt (p 0).2.property (spec 0).1)
  have keep (J : ℕ) : ∀ j ∈ Finset.Icc 1 J, (j:ℝ) < R (p J).1.val (N j) := by
    induction J with
    | zero =>
      intro j hj
      obtain ⟨hj1,hj2⟩ := mem_Icc.mp hj
      omega
    | succ J ih =>
      intro j hj
      obtain ⟨hj1,hj2⟩ := mem_Icc.mp hj
      by_cases e : j = J+1
      · subst j
        exact (spec J).2.2
      · have hjJ : j ≤ J := by omega
        rw [sameR (spec J).2.1 (inc.monotone hjJ)]
        exact ih j (mem_Icc.mpr ⟨hj1,hjJ⟩)
  exact ⟨N,inc,first,fun J _ => ⟨(p J).1.val,(p J).1.property,keep J⟩⟩


lemma takeLimit {θ : ℚ} {C D : ℕ} {T r : ℕ → ℚ} {N : ℕ → ℕ}
    (h : ∀ J : ℕ, 1 ≤ J → ∃ (P : ℕ → Bool) (M : ℕ), finiteTest P M θ C D T r N J) :
    ∃ P : ℕ → Bool, control P θ C ∧
      (∀ i : ℕ, 1 ≤ i → (i:ℝ) < R P (N i)) ∧
      ∀ i k : ℕ, 1 ≤ i → ∃ (Q : ℕ → Bool) (M : ℕ),
        k ≤ M ∧ matchTo Q P k ∧ cm Q M θ C ∧ test Q M θ D i (T i) (r i) 2 := by
  choose Q M hQM using fun j : ℕ => h (j+1) (Nat.succ_pos j)
  obtain ⟨P, φ, hφ, ht⟩ := CompactSpace.tendsto_subseq Q
  have agree (k : ℕ) : ∀ᶠ j : ℕ in atTop, matchTo (Q (φ j)) P k := by
    unfold matchTo
    rw [eventually_all_finset]
    intro p _
    have hp : Tendsto (fun j => Q (φ j) p) atTop (𝓝 (P p)) := tendsto_pi_nhds.mp ht p
    exact hp.eventually (show ∀ᶠ b in 𝓝 (P p), b = P p by simp [nhds_discrete])
  have sample (i k : ℕ) (hi : 1 ≤ i) :
      ∃ (U : ℕ → Bool) (m : ℕ), k ≤ m ∧ matchTo U P k ∧ cm U m θ C ∧
        (i:ℝ) < R U (N i) ∧ test U m θ D i (T i) (r i) 2 := by
    obtain ⟨j, heq, hj⟩ := ((agree k).and (eventually_ge_atTop (max i k))).exists
    have hidx : max i k ≤ φ j + 1 := hj.trans ((hφ.id_le j).trans (Nat.le_succ _))
    obtain ⟨hsize, _, hcount, htests⟩ := hQM (φ j)
    have hm : φ j + 1 ≤ M (φ j) := (le_max_left _ _).trans hsize
    have htest := htests i (mem_Icc.mpr ⟨hi, (le_max_left _ _).trans hidx⟩)
    refine ⟨Q (φ j), M (φ j), (le_max_right _ _).trans (hidx.trans hm), heq,
      ?_, htest.1, htest.2.2⟩
    intro x hx hxM
    apply hcount x hx
    exact hxM.resolve_left (by omega)
  refine ⟨P, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨k, hk⟩ := exists_nat_gt x
    obtain ⟨U, m, hkm, hmatch, hc, _⟩ := sample 1 k le_rfl
    rw [← sameA hmatch hk.le]
    exact hc x hx (.inr (hk.le.trans (Nat.cast_le.mpr hkm)))
  · intro i hi
    obtain ⟨U, _, _, hmatch, _, hR, _⟩ := sample i (N i) hi
    rw [← sameR hmatch le_rfl]
    exact hR
  · intro i k hi
    obtain ⟨U, m, hkm, hmatch, hc, _, htest⟩ := sample i k hi
    exact ⟨U, m, hkm, hmatch, hc, htest⟩


lemma parameters {θ : ℚ} {C D : ℕ} {T r : ℕ → ℚ} (h : valid θ C D T r)
    {i : ℕ} (hi : 1 ≤ i) :
    (θ:ℝ) < sig θ i ∧ 0 ≤ sig θ i ∧ sig θ i ≤ 2 ∧ 0 ≤ (T i:ℝ) ∧ 0 < (r i:ℝ) := by
  obtain ⟨hp,hq,_,_,hk⟩ := h
  have hp' : 0 < (θ:ℝ) := by exact_mod_cast hp
  have hq' : (θ:ℝ) < 1/4 := by
    have ht0 : (θ:ℝ) < ((1/4:ℚ):ℝ) := Rat.cast_lt.mpr hq
    push_cast at ht0
    exact ht0
  have hv : 0 < 1/2-(θ:ℝ) := by linarith
  have h1 : 0 < (1/2-(θ:ℝ))/((i:ℝ)+1) := by positivity
  have h2 := div_le_self hv.le (show (1:ℝ) ≤ i+1 by simp)
  obtain ⟨ht,_,hr⟩ := hk i hi
  have ht' : (i:ℝ) < (T i:ℝ) := by exact_mod_cast ht
  refine ⟨?_,?_,?_,(Nat.cast_nonneg _).trans ht'.le,by exact_mod_cast hr⟩ <;>
    unfold sig <;> linarith

lemma tailEventually {θ T r : ℝ} (C i : ℕ) (hθ : θ < 1/4) (hr : 0 < r) :
    ∀ᶠ M : ℕ in atTop, tail M θ C i T ≤ r := by
  let u := (1/2-θ)/((i:ℝ)+1)
  have hu : 0 < u := div_pos (by linarith) (by positivity)
  have ht : Tendsto (fun M : ℕ => (M:ℝ)^(-u)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hu).comp tendsto_natCast_atTop_atTop
  have hv : Tendsto (fun M : ℕ => tail M θ C i T) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_div, tail, u] using
      ((ht.const_mul ((C:ℝ)*(2+T)^2)).div_const u)
  exact (hv.eventually (gt_mem_nhds hr)).mono fun _ h => le_of_lt h


def smaller (r : ℕ → ℚ) := fun i => r i / 4

lemma smallerValid {θ : ℚ} {C D : ℕ} {T r : ℕ → ℚ} (hv : valid θ C D T r) :
    valid θ C D T (smaller r) := by
  refine ⟨hv.1,hv.2.1,hv.2.2.1,hv.2.2.2.1,?_⟩
  intro i hi
  obtain ⟨h1,h2,h3⟩ := hv.2.2.2.2 i hi
  exact ⟨h1,h2,div_pos h3 (by norm_num)⟩

lemma smallpos {r : ℕ → ℚ} {i : ℕ} (hr : 0 < (r i:ℝ)) :
    0 < (smaller r i:ℝ) ∧ 2*(smaller r i:ℝ) + (r i:ℝ) ≤ 2*(r i:ℝ) := by
  rw [show (smaller r i:ℝ) = (r i:ℝ)/4 by simp [smaller]]
  constructor <;> linarith

lemma obtainFull {θ : ℚ} {C D : ℕ} {T r : ℕ → ℚ} {N : ℕ → ℕ}
    (hv : valid θ C D T r)
    (h : ∀ J : ℕ, 1 ≤ J → ∃ (P : ℕ → Bool) (M : ℕ), finiteTest P M θ C D T r N J) :
    ∃ P : ℕ → Bool, full P θ C D T (smaller r) ∧
      ∀ i : ℕ, 1 ≤ i → (i:ℝ) < R P (N i) := by
  obtain ⟨P,ha,hl,hp⟩ := takeLimit h
  refine ⟨P,⟨smallerValid hv,ha,?_⟩,hl⟩
  intro i hi
  obtain ⟨hs,hs0,hs2,ht,hr⟩ := parameters hv hi
  obtain ⟨k,hk⟩ := (closeF C hs hs0 ht hr).exists
  obtain ⟨Q,M,hm,hmch,hq,hj⟩ := hp i k hi
  have hp0 : cm P 0 θ C := fun x hx _ => ha x hx
  have he : ∀ s ∈ rect (sig θ i) (T i), ‖F P 0 s - F Q M s‖ ≤ (r i:ℝ) := by
    intro s hmem
    rw [norm_sub_rev]
    exact hk P Q M hm hp0 hq hmch s hmem
  exact moveTest hs2 ht (mul_pos (by norm_num) (smallpos hr).1) (smallpos hr).2
    (contF hq hs) (contF hp0 hs) he hj

lemma truncCM {θ : ℚ} {C : ℕ} {P : ℕ → Bool} (h : control P θ C)
    {M : ℕ} (hm : 1 ≤ M) : cm (truncP P M) M θ C := by
  intro x hx hxm
  have hle := hxm.resolve_left (by omega)
  rw [sameA (truncMatch P le_rfl) hle]
  exact h x hx

lemma fwdTest {θ : ℚ} {C D : ℕ} {T r : ℕ → ℚ} {P : ℕ → Bool}
    (h : full P θ C D T r) {i : ℕ} (hi : 1 ≤ i) :
    ∀ᶠ M : ℕ in atTop, tail M θ C i (T i) ≤ (smaller r i:ℝ) ∧
      test (truncP P M) M θ D i (T i) (smaller r i) 2 := by
  obtain ⟨hv,ha,hj⟩ := h
  have hp0 : cm P 0 θ C := fun x hx _ => ha x hx
  obtain ⟨hs,hs0,hs2,ht,hr⟩ := parameters hv hi
  have hh : (θ:ℝ) < 1/4 := by
    have ht0 : (θ:ℝ) < ((1/4:ℚ):ℝ) := Rat.cast_lt.mpr hv.2.1
    push_cast at ht0
    exact ht0
  filter_upwards [eventually_ge_atTop 1, tailEventually (T := (T i:ℝ)) C i hh (smallpos hr).1,
      closeF C hs hs0 ht hr] with M hm htail hclose
  have hq := truncCM (θ := θ) (P := P) (C := C) ha hm
  exact ⟨htail,moveTest hs2 ht (mul_pos (by norm_num) (smallpos hr).1) (smallpos hr).2
    (contF hp0 hs) (contF hq hs) (hclose P _ M le_rfl hp0 hq (truncMatch P le_rfl)) (hj i hi)⟩

lemma keepFinite {θ : ℚ} {C D : ℕ} {T r : ℕ → ℚ} {P : ℕ → Bool}
    {N : ℕ → ℕ} {J : ℕ} (hJ : 1 ≤ J) (hn : StrictMono N) (h : full P θ C D T r)
    (hr : ∀ j ∈ Finset.Icc 1 J, (j:ℝ) < R P (N j)) :
    ∃ (Q : ℕ → Bool) (M : ℕ), finiteTest Q M θ C D T (smaller r) N J := by
  have hf : ∀ᶠ M : ℕ in atTop, ∀ i ∈ Finset.Icc 1 J,
      tail M θ C i (T i) ≤ (smaller r i:ℝ) ∧
      test (truncP P M) M θ D i (T i) (smaller r i) 2 :=
    (eventually_all_finset _).mpr fun i hi => fwdTest h (mem_Icc.mp hi).1
  obtain ⟨M,hm,hh⟩ := ((eventually_ge_atTop (max J (N J))).and hf).exists
  have hq := truncCM (θ := θ) (P := P) (C := C) h.2.1 (hJ.trans ((le_max_left ..).trans hm))
  refine ⟨truncP P M,M,hm,truncFinite P M,fun x hx h1 => hq x hx (Or.inr h1),?_⟩
  intro i hi
  have hl : N i ≤ M := (hn.monotone (mem_Icc.mp hi).2).trans ((le_max_right ..).trans hm)
  exact ⟨(sameR (truncMatch P le_rfl) hl).symm ▸ hr i hi,hh i hi⟩

def localBound : Prop :=
  ∀ (θ : ℚ) (C D : ℕ) (T r : ℕ → ℚ), valid θ C D T r →
    ∀ K : Set (ℕ → Bool), IsClosed K → K.Nonempty →
    (∀ P ∈ K, control P θ C ∧ ∀ j : ℕ, 1 ≤ j → test P 0 θ D j (T j) (r j) 2) →
    ∃ P ∈ K, ∃ (m : ℕ) (B : ℝ), 2 ≤ m ∧ ∀ Q ∈ K,
      matchTo Q P m → ∀ N : ℕ, 3 ≤ N → R Q N ≤ B

def certificates : Prop :=
  ∃ (θ : ℚ) (C D : ℕ) (T r : ℕ → ℚ) (N : ℕ → ℕ), valid θ C D T r ∧ StrictMono N ∧ 3 ≤ N 1 ∧
    ∀ J : ℕ, 1 ≤ J → ∃ (P : ℕ → Bool) (M : ℕ), finiteTest P M θ C D T r N J

lemma equivalence : localBound ↔ ¬ certificates := by
  constructor
  · rintro hloc ⟨θ,C,D,T,r,N,hv,hn,h3,h⟩
    obtain ⟨P,⟨hv',ha,hj⟩,hl⟩ := obtainFull hv h
    have hs : ∀ Q ∈ ({P} : Set (ℕ → Bool)), control Q θ C ∧
        ∀ j : ℕ, 1 ≤ j → test Q 0 θ D j (T j) (smaller r j) 2 := by
      intro Q hQ
      rw [Set.mem_singleton_iff.mp hQ]
      exact ⟨ha,hj⟩
    obtain ⟨Q,hQ,m,B,_,hb⟩ :=
      hloc θ C D T (smaller r) hv' {P} isClosed_singleton (Set.singleton_nonempty P) hs
    have hq := Set.mem_singleton_iff.mp hQ
    subst Q
    obtain ⟨j,hB⟩ := exists_nat_gt B
    have hu := hb P (Set.mem_singleton P) (fun _ _ => rfl) (N (j+1))
      (h3.trans (hn.monotone (by omega)))
    have hl' := hl (j+1) (by omega)
    push_cast at hl'
    linarith
  · intro h θ C D T r hv K _hneK hne hk
    by_contra bad
    obtain ⟨N,hn,h3,hw⟩ := grow hne bad
    apply h
    refine ⟨θ,C,D,T,smaller r,N,smallerValid hv,hn,h3,?_⟩
    intro J hJ
    obtain ⟨P,hP,hval⟩ := hw J hJ
    exact keepFinite hJ hn (P := P) (θ := θ) (C := C) (D := D) (T := T) (r := r)
      ⟨hv,hk P hP⟩ hval

end
end PrefixTest

open PrefixTest


theorem Conjectures.TriangleLogSaving.Is7 : (RiemannHypothesis →
(
  (
    let d : (ℕ → Bool) → ℕ → ℕ := fun P n =>
      if n = 0 then 0 else
       ((Finset.univ : Finset (Fin (n-1) → Fin (n+1))).filter (fun f =>
         (∏ i : Fin (n-1), (i.val+2)^(f i).val) = n ∧
         ∀ i, (f i).val ≠ 0 → P (i.val+2))).card
    let A : (ℕ → Bool) → ℝ → ℝ := fun P x => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (d P n : ℝ)
    let L : (ℕ → Bool) → ℕ → ℝ := fun P n =>
      ∑ p ∈ Finset.Icc 2 n, if P p ∧ ((Finset.Icc 1 n).filter (fun k : ℕ => p^k = n)).card > 0 then Real.log p else 0
    let S : (ℕ → ℝ) → ℕ → ℝ := fun f N =>
      ∑ a ∈ Finset.Icc 1 N, (f a-1) * ∑ b ∈ Finset.Icc 1 (N-a), (f b-1)
    let R : (ℕ → Bool) → ℕ → ℝ := fun P N =>
      |S (L P) N - S (fun n => ArithmeticFunction.vonMangoldt n) N| / ((N:ℝ)*Real.log N^2)
    let f : (ℕ → Bool) → ℂ → ℝ → ℂ := fun P s x => ((A P x - x : ℝ):ℂ)*(x:ℂ)^(-s-1)
    let F : (ℕ → Bool) → ℕ → ℂ → ℂ := fun P M s => s+s*(s-1)*
      ∫ x in Set.Ici (1:ℝ), if M = 0 ∨ x ≤ (M:ℝ) then f P s x else 0
    let wind : (ℝ → ℂ) → ℤ → Prop := fun h k =>
      ∃ u : ℝ → ℂ, ContinuousOn u (Set.Icc 0 1) ∧
        (∀ t ∈ Set.Icc (0:ℝ) 1, Complex.exp (u t) = h t) ∧
        u 1 - u 0 = 2*(Real.pi:ℂ)*Complex.I*(k:ℂ)
    let Z : ℂ → ℂ := fun s => if s = 1 then 1 else (s-1)*riemannZeta s
    let test : (ℕ → Bool) → ℕ → ℝ → ℕ → ℕ → ℝ → ℝ → ℝ → Prop := fun P M θ D j T r b =>
      let σ := θ+(1/2-θ)/((j:ℝ)+1)
      let p : ℝ → ℂ := fun t =>
        let x := σ+(2-σ)*max 0 (min 1 (min (4*t) (3-4*t)))
        let y := -T+2*T*max 0 (min 1 (min (4*t-1) (4-4*t)))
        (x:ℂ)+(y:ℂ)*Complex.I
      let J := Set.Icc (0:ℝ) 1
      (∀ s : ℂ, σ ≤ s.re → s.re ≤ 2 → |s.im| ≤ T →
        (1/(j:ℝ) ≤ |s.re-1/2| ∨ s ∈ p '' J) → b*r ≤ ‖F P M s‖) ∧
      ∃ k h : ℤ, wind (F P M ∘ p) k ∧ wind (Z ∘ p) h ∧
        |(k:ℝ)-(h:ℝ)| ≤ (D:ℝ)*Real.log (2+(j:ℝ))
    let valid : ℚ → ℕ → ℕ → (ℕ → ℚ) → (ℕ → ℚ) → Prop := fun θ C D T r =>
      0 < θ ∧ θ < 1/4 ∧ 1 ≤ C ∧ 1 ≤ D ∧
      ∀ j : ℕ, 1 ≤ j → (j:ℚ) < T j ∧ T j < (j:ℚ)+1 ∧ 0 < r j
    ∀ (θ : ℚ) (C D : ℕ) (T r : ℕ → ℚ), valid θ C D T r →
      ∀ K : Set (ℕ → Bool), IsClosed K → K.Nonempty →
      (∀ P ∈ K, (∀ x : ℝ, 1 ≤ x → |A P x-x| ≤ (C:ℝ)*x^(θ:ℝ)) ∧
        ∀ j : ℕ, 1 ≤ j → test P 0 θ D j (T j) (r j) 2) →
      ∃ P ∈ K, ∃ (m : ℕ) (B : ℝ), 2 ≤ m ∧ ∀ Q ∈ K,
        (∀ i ∈ Finset.Icc 2 m, Q i = P i) → ∀ N : ℕ, 3 ≤ N → R Q N ≤ B
  ) ↔ ¬ (
    let d : (ℕ → Bool) → ℕ → ℕ := fun P n =>
      if n = 0 then 0 else
       ((Finset.univ : Finset (Fin (n-1) → Fin (n+1))).filter (fun f =>
         (∏ i : Fin (n-1), (i.val+2)^(f i).val) = n ∧
         ∀ i, (f i).val ≠ 0 → P (i.val+2))).card
    let A : (ℕ → Bool) → ℝ → ℝ := fun P x => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (d P n : ℝ)
    let L : (ℕ → Bool) → ℕ → ℝ := fun P n =>
      ∑ p ∈ Finset.Icc 2 n, if P p ∧ ((Finset.Icc 1 n).filter (fun k : ℕ => p^k = n)).card > 0 then Real.log p else 0
    let S : (ℕ → ℝ) → ℕ → ℝ := fun f N =>
      ∑ a ∈ Finset.Icc 1 N, (f a-1) * ∑ b ∈ Finset.Icc 1 (N-a), (f b-1)
    let R : (ℕ → Bool) → ℕ → ℝ := fun P N =>
      |S (L P) N - S (fun n => ArithmeticFunction.vonMangoldt n) N| / ((N:ℝ)*Real.log N^2)
    let f : (ℕ → Bool) → ℂ → ℝ → ℂ := fun P s x => ((A P x - x : ℝ):ℂ)*(x:ℂ)^(-s-1)
    let F : (ℕ → Bool) → ℕ → ℂ → ℂ := fun P M s => s+s*(s-1)*
      ∫ x in Set.Ici (1:ℝ), if M = 0 ∨ x ≤ (M:ℝ) then f P s x else 0
    let wind : (ℝ → ℂ) → ℤ → Prop := fun h k =>
      ∃ u : ℝ → ℂ, ContinuousOn u (Set.Icc 0 1) ∧
        (∀ t ∈ Set.Icc (0:ℝ) 1, Complex.exp (u t) = h t) ∧
        u 1 - u 0 = 2*(Real.pi:ℂ)*Complex.I*(k:ℂ)
    let Z : ℂ → ℂ := fun s => if s = 1 then 1 else (s-1)*riemannZeta s
    let test : (ℕ → Bool) → ℕ → ℝ → ℕ → ℕ → ℝ → ℝ → ℝ → Prop := fun P M θ D j T r b =>
      let σ := θ+(1/2-θ)/((j:ℝ)+1)
      let p : ℝ → ℂ := fun t =>
        let x := σ+(2-σ)*max 0 (min 1 (min (4*t) (3-4*t)))
        let y := -T+2*T*max 0 (min 1 (min (4*t-1) (4-4*t)))
        (x:ℂ)+(y:ℂ)*Complex.I
      let J := Set.Icc (0:ℝ) 1
      (∀ s : ℂ, σ ≤ s.re → s.re ≤ 2 → |s.im| ≤ T →
        (1/(j:ℝ) ≤ |s.re-1/2| ∨ s ∈ p '' J) → b*r ≤ ‖F P M s‖) ∧
      ∃ k h : ℤ, wind (F P M ∘ p) k ∧ wind (Z ∘ p) h ∧
        |(k:ℝ)-(h:ℝ)| ≤ (D:ℝ)*Real.log (2+(j:ℝ))
    let tail : ℕ → ℝ → ℕ → ℕ → ℝ → ℝ := fun M θ C j T =>
      let u := (1/2-θ)/((j:ℝ)+1)
      (C:ℝ)*(2+T)^2*(M:ℝ)^(-u)/u
    let valid : ℚ → ℕ → ℕ → (ℕ → ℚ) → (ℕ → ℚ) → Prop := fun θ C D T r =>
      0 < θ ∧ θ < 1/4 ∧ 1 ≤ C ∧ 1 ≤ D ∧
      ∀ j : ℕ, 1 ≤ j → (j:ℚ) < T j ∧ T j < (j:ℚ)+1 ∧ 0 < r j
    (∃ (θ : ℚ) (C D : ℕ) (T r : ℕ → ℚ) (N : ℕ → ℕ), valid θ C D T r ∧ StrictMono N ∧ 3 ≤ N 1 ∧
      ∀ J : ℕ, 1 ≤ J → ∃ (P : ℕ → Bool) (M : ℕ), max J (N J) ≤ M ∧ (∀ p : ℕ, P p → 2 ≤ p ∧ p ≤ M) ∧
        (∀ x : ℝ, 1 ≤ x → x ≤ (M:ℝ) → |A P x-x| ≤ (C:ℝ)*x^(θ:ℝ)) ∧
        ∀ j ∈ Finset.Icc 1 J, (j:ℝ) < R P (N j) ∧
          tail M θ C j (T j) ≤ (r j:ℝ) ∧ test P M θ D j (T j) (r j) 2)
  )
)) := by
  intro _hRH
  exact PrefixTest.equivalence
