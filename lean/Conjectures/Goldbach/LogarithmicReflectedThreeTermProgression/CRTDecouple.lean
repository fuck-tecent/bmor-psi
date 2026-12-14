import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.CRTVariance
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.CRTStage
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.LongPairs

/-! The two orientations of the majorant after removing the opposite weight. -/

noncomputable section
namespace ShortAP.Decouple
open Filter Finset CRT Pattern
open scoped BigOperators Classical

variable {X B : ℕ} {η ε : ℝ} {ν : ℤ → ℝ} {E J Y : Finset ℤ}
variable {ι : Type} [Fintype ι] {A : ι → ℤ}

private def vShape (A : ι → ℤ) : Pattern (Unit ⊕ ι) :=
  ⟨Sum.elim (fun _ => 0) A,Sum.elim (fun _ => 2) (fun _ => 1)⟩

private theorem v_val (ν : ℤ → ℝ) (x : ℤ) : (vShape A).val ν x = V ν A x := by
  simp [vShape,Pattern.val,Fintype.prod_sum_type,V,add_comm,show (2:ℝ)-1=1 by norm_num]

private theorem v_main : (vShape A).main = 2 := by
  simp [vShape,Pattern.main,Fintype.prod_sum_type]

omit [Fintype ι] in
private theorem v_valid {x : ℤ} (hx : Within X x ∧ ∀ i, Within X (x+A i)) :
    (vShape A).Valid X x := by
  rintro (i|i)
  · simpa [vShape] using hx.1
  · exact hx.2 i

omit [Fintype ι] in
private theorem offset {A : ι → ℤ} (ha : ∀ i, (A i).natAbs ≤ L X ^ 8) (i : Unit ⊕ ι) :
    ((vShape A).a i).natAbs ≤ L X ^ 8 := by
  rcases i with _|i
  · exact Nat.zero_le _
  · exact ha i

omit [Fintype ι] in
private theorem v_good (st : Stage X B η ε ν) (ha : ∀ i, (A i).natAbs ≤ L X ^ 8)
    (hinj : Function.Injective (Sum.elim (fun _ : Unit => (0:ℤ)) A)) :
    (vShape A).Good X η := by
  refine good_of_short st ?_ (offset ha) hinj
  rintro (i|i) <;> norm_num [vShape]

private theorem u_rep (st : Stage X B η ε ν) (hi : Fintype.card ι ≤ 6)
    (ha : ∀ i, (A i).natAbs ≤ L X ^ 8)
    (hinj : Function.Injective (Sum.elim (fun _ : Unit => (0:ℤ)) A)) (e : Bool) :
    ∃ (κ : Type) (_ : Fintype κ) (p : Pattern κ),
      Fintype.card κ ≤ 7 ∧ p.Good X η ∧ p.main = 1 ∧
      (∀ x, p.val ν x = U ν A e x) ∧
      (∀ x, Within X x ∧ (∀ i, Within X (x-A i)) → p.Valid X x) := by
  cases e
  · let p : Pattern ι := ⟨fun i => -A i, fun _ => 1⟩
    refine ⟨ι,inferInstance,p,by omega,?_,?_,?_,?_⟩
    · refine good_of_short st (by intro; norm_num [p]) ?_ ?_
      · intro i
        simpa [p] using ha i
      · intro i j h
        apply Sum.inr.inj (α := Unit)
        apply hinj
        exact neg_injective h
    · simp [Pattern.main,p]
    · intro x
      simp [p,Pattern.val,U,sub_eq_add_neg]
    · intro x hx i
      simpa only [p,sub_eq_add_neg] using hx.2 i
  · let p : Pattern (Unit ⊕ ι) := ⟨fun i => -(vShape A).a i, fun _ => 1⟩
    refine ⟨Unit ⊕ ι,inferInstance,p,?_,?_,?_,?_,?_⟩
    · rw [Fintype.card_sum,Fintype.card_unit]
      omega
    · refine good_of_short st (by intro; norm_num [p]) ?_ ?_
      · intro i
        simpa [p] using offset ha i
      · exact fun _ _ h => hinj (neg_injective h)
    · simp [Pattern.main,p]
    · intro x
      simp [p,Pattern.val,U,vShape,Fintype.prod_sum_type,sub_eq_add_neg]
    · intro x hx
      rintro (i|i)
      · simpa [vShape,p] using hx.1
      · simpa [vShape,p,sub_eq_add_neg] using hx.2 i

private def pairShape (A : ι → ℤ) (h : ℤ) :=
  (vShape A).join ((vShape A).shift h)

omit [Fintype ι] in
private theorem pair_good (st : Stage X B η ε ν) (ha : ∀ i, (A i).natAbs ≤ L X ^ 8)
    (hv : (vShape A).Good X η) {h : ℤ} (hh : Clean X η A h) (hb : |h| ≤ 4*(X:ℤ)) :
    (pairShape A h).Good X η := by
  refine ⟨?_,?_,?_⟩
  · rintro (i|i)
    · exact hv.size i
    · change |h + (vShape A).a i| ≤ _
      have ht := (offset ha i).trans st.medium
      have ht' : |(vShape A).a i| ≤ (X:ℤ) := by rw [abs_le]; omega
      exact (abs_add_le _ _).trans (by linarith)
  · rintro (i|i) <;> exact hv.coeff i
  · rintro (i|i) (j|j) hij
    · exact hv.diff i j (fun he => hij (by rw [he]))
    · change EulerGood X η ((vShape A).a i - (h+(vShape A).a j))
      rw [← neg_sub]
      exact (hh j i).neg
    · exact hh i j
    · change EulerGood X η ((h+(vShape A).a i) - (h+(vShape A).a j))
      rw [add_sub_add_left_eq_sub]
      exact hv.diff i j (fun he => hij (by rw [he]))


private theorem pair_val (ν : ℤ → ℝ) (h x : ℤ) :
    (pairShape A h).val ν x = V ν A x * V ν A (x+h) := by
  rw [pairShape,val_join,val_shift,v_val,v_val]

private theorem pair_main (h : ℤ) : (pairShape A h).main = 4 := by
  rw [pairShape,main_join,main_shift,v_main]
  norm_num

omit [Fintype ι] in
private theorem pair_valid (hv : ∀ x ∈ J, (vShape A).Valid X x)
    (h : ℤ) (x : ℤ) (hx : x ∈ pairs J h) : (pairShape A h).Valid X x :=
  valid_join (hv x (mem_pairs.mp hx).1) (valid_shift (hv _ (mem_pairs.mp hx).2))

private theorem v_variance (st : Stage X B η ε ν) (he : Wide X B E)
    (hi : Fintype.card ι ≤ 6) (hv : (vShape A).Good X η) (hy : Long X Y)
    (hV : ∀ n ∈ E, ∀ y ∈ Y, (vShape A).Valid X (n-y)) :
    ∑ y ∈ Y, (𝔼 n ∈ E, (V ν A (n-y) - 2))^2 ≤ 9 * ε * Z X := by
  have hk : Fintype.card Empty + (Fintype.card (Unit ⊕ ι) + Fintype.card (Unit ⊕ ι)) ≤ 32 := by
    rw [Fintype.card_empty,Fintype.card_sum,Fintype.card_unit]
    omega
  have h := st.variance he hk good_blank hv hy (fun _ _ => valid_blank _) hV
    (by rw [v_main]; norm_num)
  simpa only [v_main,v_val,val_blank,one_mul] using h

private theorem pair_mass (st : Stage X B η ε ν) (he : Wide X B E)
    (hi : Fintype.card ι ≤ 6) (ha : ∀ i, (A i).natAbs ≤ L X ^ 8)
    (hv : (vShape A).Good X η) (hj : Long X J)
    (hV : ∀ x ∈ J, (vShape A).Valid X x)
    (hs : ε ≤ 1) (h : ℤ) (hh : Clean X η A h) (hb : |h| ≤ 4*(X:ℤ)) :
    ∑ x ∈ pairs J h, V ν A x * V ν A (x+h) ≤ 100 * Z X := by
  have hk : Fintype.card ((Unit ⊕ ι) ⊕ (Unit ⊕ ι)) ≤ 32 := by
    simp only [Fintype.card_sum,Fintype.card_unit]
    omega
  have hsum := st.mass he hk (pair_good st ha hv hh hb) (hj.pairs h)
    (pair_valid hV h) (pair_main h).le hs
  simpa only [pair_val] using hsum

private theorem pair_variance (st : Stage X B η ε ν) (he : Wide X B E)
    (hi : Fintype.card ι ≤ 6) (ha : ∀ i, (A i).natAbs ≤ L X ^ 8)
    (hv : (vShape A).Good X η) (hj : Long X J)
    (hV : ∀ x ∈ J, (vShape A).Valid X x)
    {κ : Type} [Fintype κ] {p : Pattern κ} (hk : Fintype.card κ ≤ 7)
    (hp : p.Good X η) (hm : p.main = 1)
    (hU : ∀ n ∈ E, ∀ x ∈ J, p.Valid X (n-x))
    (h : ℤ) (hh : Clean X η A h) (hb : |h| ≤ 4*(X:ℤ))
    (hne : (X:ℝ) ≤ ((pairs E h).card:ℝ) * (L X : ℝ)^B) :
    (∑ x ∈ pairs J h, V ν A x * V ν A (x+h) *
      (𝔼 n ∈ pairs E h, (p.val ν (n-x) - 1))^2) ≤ 9 * ε * Z X := by
  have hc : Fintype.card ((Unit ⊕ ι) ⊕ (Unit ⊕ ι)) + (Fintype.card κ + Fintype.card κ) ≤ 32 := by
    simp only [Fintype.card_sum,Fintype.card_unit]
    omega
  have he' : Wide X B (pairs E h) :=
    ⟨hne, fun n hn => he.sub n (pairs_subset _ _ hn)⟩
  have hsum := st.variance he' hc (pair_good st ha hv hh hb) hp (hj.pairs h)
    (pair_valid hV h) (fun n hn x hx => hU n (pairs_subset _ _ hn) x (pairs_subset _ _ hx))
    (by rw [hm]; norm_num)
  simpa only [hm,pair_val] using hsum

end ShortAP.Decouple

namespace ShortAP.Decouple
open Filter Finset CRT Pattern
open scoped BigOperators Classical

theorem crt_bounds (B : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ X in atTop, ∀ {ν : ℤ → ℝ}, Sieve X ν →
      ∀ {ι : Type} [Fintype ι], Fintype.card ι ≤ 6 →
      ∀ (A : ι → ℤ), (∀ i, (A i).natAbs ≤ L X ^ 8) →
      Function.Injective (Sum.elim (fun _ : Unit => (0:ℤ)) A) →
      ∀ {E J Y : Finset ℤ}, Long X J → Long X Y →
      (X:ℝ) ≤ (E.card:ℝ)*(L X:ℝ)^B → (∀ n ∈ E, |n| ≤ 2*(X:ℤ)) →
      (∀ x ∈ J, Within X x ∧ ∀ i, Within X (x+A i)) →
      (∀ y ∈ Y, Within X y ∧ ∀ i, Within X (y-A i)) →
      (∀ n ∈ E, ∀ y ∈ Y, Within X (n-y) ∧ ∀ i, Within X (n-y+A i)) →
      (∀ n ∈ E, ∀ x ∈ J, Within X (n-x) ∧ ∀ i, Within X (n-x-A i)) →
      ∀ e, Bounds X B ν δ η E J Y A e := by
  let ε := min 1 (min (δ^2/9) (δ^4/9))
  have heps : 0 < ε := by unfold ε; positivity
  have he1 : ε ≤ 1 := min_le_left _ _
  have he2 : 9 * ε ≤ δ^2 := by
    have h : ε ≤ δ^2 / 9 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have he4 : 9 * ε ≤ δ^4 := by
    have h : ε ≤ δ^4 / 9 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  obtain ⟨η,hη,hs⟩ := eventually_stage (2*B+100) heps
  refine ⟨η,hη,?_⟩
  filter_upwards [hs] with X hX
  intro ν hν ι _ hi A ha hinj E J Y hj hy hmany hsub hJ hY hV hU e
  have st := hX hν
  have he : Wide X (2*B+100) E :=
    ⟨hmany.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ st.lge (by omega)) (Nat.cast_nonneg _)),hsub⟩
  have hv := v_good st ha hinj
  obtain ⟨κ,_,p,hk,hp,hm,hpU,hpv⟩ := u_rep st hi ha hinj e
  refine ⟨st.clean_tails he hi A ha,?_,?_,?_,?_⟩
  · have hu := st.mass he (by omega) hp hy (fun x hx => hpv x (hY x hx)) (by rw [hm]; norm_num) he1
    simpa only [hpU] using hu
  · exact (v_variance st he hi hv hy fun n hn y hy' => v_valid (hV n hn y hy')).trans
      (mul_le_mul_of_nonneg_right he2 st.zpos.le)
  · exact pair_mass st he hi ha hv hj (fun x hx => v_valid (hJ x hx)) he1
  · intro h hh hb hmany'
    have ht := pair_variance st he hi ha hv hj (fun x hx => v_valid (hJ x hx)) hk hp hm
      (fun n hn x hx => hpv (n-x) (hU n hn x hx)) h hh hb hmany'
    simpa only [hpU] using ht.trans (mul_le_mul_of_nonneg_right he4 st.zpos.le)

end ShortAP.Decouple
