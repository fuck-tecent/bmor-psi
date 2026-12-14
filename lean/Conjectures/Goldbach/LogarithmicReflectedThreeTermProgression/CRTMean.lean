import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.CRTDensity

/-! Weighted correlation averaged over two independently chosen targets. -/

noncomputable section
namespace ShortAP.CRT
open Finset Filter
open scoped BigOperators Classical

variable {X B : ℕ} {η ε : ℝ} {ν : ℤ → ℝ} {E : Finset ℤ}
variable {ι κ ρ : Type}

private theorem prod_bound [Fintype ι] (st : Stage X B η ε ν)
    (hi : Fintype.card ι ≤ 32) {f : ι → ℝ} (hf : ∀ i, |f i| ≤ 43 * (L X:ℝ)) :
    |∏ i, f i| ≤ (43 * (L X:ℝ))^32 := by
  rw [abs_prod]
  refine (prod_le_prod₀ (fun i _ => abs_nonneg (f i)) (fun i _ => hf i)).trans ?_
  rw [prod_const,card_univ]
  exact pow_le_pow_right₀ (by linarith [st.lge]) hi

private theorem crude [Fintype ι] (st : Stage X B η ε ν) (hi : Fintype.card ι ≤ 32)
    (r : ι → ℤ) (rev : ι → Bool) (c : ι → ℝ) (hc : ∀ i, |c i| ≤ 2)
    {J : Finset ℤ} (hJ : Long X J)
    (hv : ∀ x ∈ J, ∀ i, Within X (if rev i then r i - x else x - r i)) :
    |(∑ x ∈ J, ∏ i, (ν (if rev i then r i - x else x - r i) + (c i - 1))) -
      (J.card:ℝ) * ∏ i, c i| ≤ 20 * (43 * (L X:ℝ))^32 * Z X := by
  let C := (43 * (L X:ℝ))^32
  have h₁ : |∑ x ∈ J, ∏ i, (ν (if rev i then r i - x else x - r i) + (c i - 1))|
      ≤ (J.card:ℝ) * C := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun x hx => prod_bound st hi fun i => ?_
    obtain ⟨hf,hg,hν⟩ := st.sieve.2 _ (hv x hx i).1 (hv x hx i).2
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (hf.trans hg)]
    linarith [st.lge,(abs_sub _ (1:ℝ)).trans
      (add_le_add (hc i) (le_of_eq (abs_one (α:=ℝ))))]
  have h₂ : |(J.card:ℝ) * ∏ i, c i| ≤ (J.card:ℝ) * C := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (prod_bound st hi fun i => by linarith [hc i,st.lge])
      (Nat.cast_nonneg _)
  refine (abs_sub _ _).trans ((add_le_add h₁ h₂).trans ?_)
  have hh := mul_le_mul_of_nonneg_right hJ.2 (show 0 ≤ C by unfold C; positivity)
  unfold C at *
  linarith

private def fee (P : Prop) : ℝ := if P then 0 else 1

private theorem uniform [Fintype ι] (st : Stage X B η ε ν) (hi : Fintype.card ι ≤ 32)
    (r : ι → ℤ) (rev : ι → Bool) (c : ι → ℝ) (hc : ∀ i, |c i| ≤ 2)
    {J : Finset ℤ} (hJ : Long X J)
    (hv : ∀ x ∈ J, ∀ i, Within X (if rev i then r i - x else x - r i)) :
    |(∑ x ∈ J, ∏ i, (ν (if rev i then r i - x else x - r i) + (c i - 1))) -
      (J.card:ℝ) * ∏ i, c i| ≤ ε/2 * Z X + 20 * (43 * (L X:ℝ))^32 *
        fee (∀ i j, i ≠ j → EulerGood X η (r i - r j)) * Z X := by
  unfold fee
  split
  next h =>
    simpa only [mul_zero,zero_mul,add_zero] using st.reg hi r h rev c hc hJ
  next =>
    rw [mul_one]
    exact (crude st hi r rev c hc hJ hv).trans (le_add_of_nonneg_left
      (mul_nonneg (half_pos st.small).le st.zpos.le))

namespace Pattern

private def rev (ι κ ρ : Type) : ι ⊕ κ ⊕ ρ → Bool :=
  Sum.elim (fun _ => false) (fun _ => true)

private theorem arg_valid {p : Pattern ι} {q : Pattern κ} {r : Pattern ρ}
    {x n m : ℤ} (hv : p.Valid X x ∧ q.Valid X (n-x) ∧ r.Valid X (m-x))
    (i : ι ⊕ κ ⊕ ρ) :
    Within X (if rev ι κ ρ i then roots p q r n m i - x else x - roots p q r n m i) := by
  rcases i with i|i|i
  · simpa [roots,rev] using hv.1 i
  · simpa [roots,rev,add_sub_right_comm] using hv.2.1 i
  · simpa [roots,rev,add_sub_right_comm] using hv.2.2 i

private theorem raw_val [Fintype ι] [Fintype κ] [Fintype ρ]
    (p : Pattern ι) (q : Pattern κ) (r : Pattern ρ) (ν : ℤ → ℝ) (n m x : ℤ) :
    (∏ i, (ν (if rev ι κ ρ i then roots p q r n m i - x else x - roots p q r n m i)
      + ((p.join (q.join r)).c i - 1))) = p.val ν x * (q.val ν (n-x) * r.val ν (m-x)) := by
  simp only [val,Fintype.prod_sum_type,rev,roots,join,Sum.elim_inl,Sum.elim_inr,
    Bool.false_eq_true,ite_false,ite_true,sub_neg_eq_add,add_sub_right_comm n _ _, add_sub_right_comm m _ _]

private theorem step [Fintype ι] [Fintype κ] [Fintype ρ]
    (st : Stage X B η ε ν)
    {p : Pattern ι} {q : Pattern κ} {r : Pattern ρ}
    (hk : Fintype.card ι + (Fintype.card κ + Fintype.card ρ) ≤ 32)
    (hp : p.Good X η) (hq : q.Good X η) (hr : r.Good X η)
    {J : Finset ℤ} {n m : ℤ} (hJ : Long X J)
    (hv : ∀ x ∈ J, p.Valid X x ∧ q.Valid X (n-x) ∧ r.Valid X (m-x)) :
    |(∑ x ∈ J, p.val ν x * (q.val ν (n-x) * r.val ν (m-x))) -
      (J.card:ℝ) * (p.main * (q.main * r.main))| ≤ ε/2 * Z X + 20 * (43 * (L X:ℝ))^32 *
        fee (∀ i j, i ≠ j → EulerGood X η (roots p q r n m i - roots p q r n m j)) * Z X := by
  have hc (i : ι ⊕ κ ⊕ ρ) : |(p.join (q.join r)).c i| ≤ 2 := by
    rcases i with i|i|i
    · exact hp.coeff i
    · exact hq.coeff i
    · exact hr.coeff i
  have hk' : Fintype.card (ι ⊕ κ ⊕ ρ) ≤ 32 := by simpa only [Fintype.card_sum] using hk
  have he := uniform st hk' (roots p q r n m) (rev ι κ ρ)
    (p.join (q.join r)).c hc hJ (fun x hx => arg_valid (hv x hx))
  have hm : (∏ i, (p.join (q.join r)).c i) = p.main * (q.main * r.main) := by
    rw [← main_join q r,← main_join p]
    rfl
  simp only [raw_val,hm] at he
  exact he

end Pattern

private theorem mean_abs (st : Stage X B η ε ν) (he : Wide X B E)
    (f : ℤ → ℤ → ℝ) (P : ℤ → ℤ → Prop)
    (hb : badProb P E ≤ 32^2 * (1 / (L X:ℝ)^100))
    (hf : ∀ n ∈ E, ∀ m ∈ E, |f n m| ≤ ε/2 * Z X + 20 * (43 * (L X:ℝ))^32 *
      (if P n m then 0 else 1) * Z X) :
    |𝔼 n ∈ E, 𝔼 m ∈ E, f n m| ≤ ε * Z X := by
  let T := 20 * (43 * (L X:ℝ))^32
  have hz := st.zpos
  have ht : 0 ≤ T := by unfold T; positivity
  have hn := st.nonempty he
  calc
    _ ≤ 𝔼 n ∈ E, 𝔼 m ∈ E, |f n m| :=
      (abs_expect_le _ _).trans (expect_le_expect fun n _ => abs_expect_le _ _)
    _ ≤ 𝔼 n ∈ E, 𝔼 m ∈ E, (ε/2 * Z X + T * (if P n m then 0 else 1) * Z X) :=
      expect_le_expect fun n hn => expect_le_expect fun m hm => hf n hn m hm
    _ = ε/2 * Z X + T * badProb P E * Z X := by
      simp only [badProb,expect_add_distrib,expect_const hn,expect_mul,mul_expect]
    _ ≤ ε/2 * Z X + ε/2 * Z X :=
      by exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hb ht).trans st.budget) hz.le)
    _ = _ := by ring1

theorem Stage.mean (st : Stage X B η ε ν) (he : Wide X B E)
    {ι κ ρ : Type} [Fintype ι] [Fintype κ] [Fintype ρ]
    {p : Pattern ι} {q : Pattern κ} {r : Pattern ρ}
    (hk : Fintype.card ι + (Fintype.card κ + Fintype.card ρ) ≤ 32)
    (hp : p.Good X η) (hq : q.Good X η) (hr : r.Good X η)
    (J : ℤ → ℤ → Finset ℤ) (hJ : ∀ n ∈ E, ∀ m ∈ E, Long X (J n m))
    (hv : ∀ n ∈ E, ∀ m ∈ E, ∀ x ∈ J n m, p.Valid X x ∧ q.Valid X (n-x) ∧ r.Valid X (m-x)) :
    |𝔼 n ∈ E, 𝔼 m ∈ E, ((∑ x ∈ J n m,
      p.val ν x * (q.val ν (n-x) * r.val ν (m-x))) -
      ((J n m).card:ℝ) * (p.main * (q.main * r.main)))| ≤ ε * Z X := by
  let P (i j : ι ⊕ κ ⊕ ρ) (n m : ℤ) :=
    i ≠ j → EulerGood X η (Pattern.roots p q r n m i - Pattern.roots p q r n m j)
  have hk' : Fintype.card (ι ⊕ κ ⊕ ρ) ≤ 32 := by simpa only [Fintype.card_sum] using hk
  have hb := union_bound hk' P (Pattern.roots_prob st he hp hq hr)
  exact mean_abs st he _ _ hb fun n hn m hm =>
    Pattern.step st hk hp hq hr (hJ n hn m hm) (hv n hn m hm)

end ShortAP.CRT
