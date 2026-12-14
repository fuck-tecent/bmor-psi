import Mathlib
import Conjectures.Goldbach.PcPointwiseSieveP4.Core
import Conjectures.Goldbach.ChenProgressionsNThirtieth.SieveDirectAux

namespace Pc4
open Finset BuchstabSwitching SieveDirect ChenCore

/- The product identities and disjoint-support argument below are adapted from
   ChenProgressionsNThirtieth.SieveDirect (zhenzhudingzhen528-cpu, 8f3c205c8).
   The error is now charged to the AP modulus e * ∏ p instead of a divisor sum. -/
private lemma prod_totient_of_prime_finset_sd {R : Finset ℕ} (hR : ∀ p ∈ R, p.Prime) :
    (∏ p ∈ R, p).totient = ∏ p ∈ R, (p - 1) := by
  induction R using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    have hp := hR p (mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hR q (mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) :=
      Nat.Coprime.prod_right fun q hq => (Nat.coprime_primes hp (hs q hq)).mpr (fun h => hps (h ▸ hq))
    rw [prod_insert hps, prod_insert hps, Nat.totient_mul hcop, Nat.totient_prime hp, ih hs]

private lemma gProd_chenG_eq_inv_totient {R : Finset ℕ} (hR : ∀ p ∈ R, p.Prime ∧ 2 < p) :
    gProd chenG (∏ p ∈ R, p) = 1 / (((∏ p ∈ R, p).totient : ℕ) : ℝ) := by
  unfold gProd
  rw [primeFactors_prod_of_prime_sd (fun p hp => (hR p hp).1),
    prod_totient_of_prime_finset_sd (fun p hp => (hR p hp).1), Nat.cast_prod, one_div, ← prod_inv_distrib]
  refine prod_congr rfl fun p hp => by
    have hp2 := (hR p hp).2
    simp only [chenG, hp2, ↓reduceIte, one_div, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]

private lemma prod_union_injOn {Q P' : Finset ℕ} (hdisj : Disjoint Q P')
    (hprime : ∀ p ∈ Q ∪ P', p.Prime) (W : Finset ℕ → Prop) [DecidablePred W] :
    Set.InjOn (fun ST : Finset ℕ × Finset ℕ => ∏ p ∈ ST.1 ∪ ST.2, p)
      ((Q.powerset ×ˢ P'.powerset.filter W : Finset (Finset ℕ × Finset ℕ)) : Set (Finset ℕ × Finset ℕ)) := by
  rintro ⟨S₁, T₁⟩ h₁ ⟨S₂, T₂⟩ h₂ heq
  rcases mem_product.mp h₁ with ⟨hS₁, hT₁⟩; rcases mem_product.mp h₂ with ⟨hS₂, hT₂⟩
  have hS₁Q := mem_powerset.mp hS₁; have hS₂Q := mem_powerset.mp hS₂
  have hT₁P := mem_powerset.mp (mem_filter.mp hT₁).1; have hT₂P := mem_powerset.mp (mem_filter.mp hT₂).1
  have hun : S₁ ∪ T₁ = S₂ ∪ T₂ := by
    rw [← primeFactors_prod_of_prime_sd (fun p hp => hprime p (union_subset_union hS₁Q hT₁P hp)),
      ← primeFactors_prod_of_prime_sd (fun p hp => hprime p (union_subset_union hS₂Q hT₂P hp))]
    exact congrArg Nat.primeFactors heq
  have hS : S₁ = S₂ := by
    ext p; constructor <;> intro hp
    · rcases mem_union.mp (hun ▸ mem_union_left T₁ hp) with h | h
      · exact h
      · exact absurd (hT₂P h) (disjoint_left.mp hdisj (hS₁Q hp))
    · rcases mem_union.mp (hun.symm ▸ mem_union_left T₂ hp) with h | h
      · exact h
      · exact absurd (hT₁P h) (disjoint_left.mp hdisj (hS₂Q hp))
  have hT : T₁ = T₂ := by
    ext p; constructor <;> intro hp
    · rcases mem_union.mp (hun ▸ mem_union_right S₁ hp) with h | h
      · exact absurd (hT₁P hp) (disjoint_left.mp hdisj (hS₂Q h))
      · exact h
    · rcases mem_union.mp (hun.symm ▸ mem_union_right S₂ hp) with h | h
      · exact absurd (hT₂P hp) (disjoint_left.mp hdisj (hS₁Q h))
      · exact h
  rw [hS, hT]

theorem rem_piece {X B e : ℕ} {I : Finset ℕ} {a : ℕ → ℝ} {M z D : ℝ}
    {Q P' : Finset ℕ} (hdisj : Disjoint Q P') (hQP : Q ∪ P' = oddPr B z)
    (he1 : 1 ≤ e) (heB : e.Coprime B) (he : ∀ p ∈ oddPr B z, ¬p ∣ e)
    (hD : (e:ℝ) * ((∏ q ∈ Q, (q:ℝ)) * D) ≤ (X:ℝ)^lev)
    (W : Finset ℕ → Prop) [DecidablePred W]
    (hW : ∀ S ∈ Q.powerset, ∀ T ∈ P'.powerset.filter W,
      ((∏ p ∈ S ∪ T, p : ℕ) : ℝ) < (∏ q ∈ Q, (q : ℝ)) * D) :
    riRemX (I.filter (fun n => e ∣ n)) a (gProd chenG) (M/(e.totient:ℝ)) Q P' W ≤
      piece X B I a M e := by
  have hprime : ∀ p ∈ Q ∪ P', p.Prime := fun p hp => (mem_filter.mp (hQP ▸ hp)).2.1
  set dom := Q.powerset ×ˢ P'.powerset.filter W
  let r (st : Finset ℕ × Finset ℕ) := ∏ p ∈ st.1 ∪ st.2, p
  have hsub : ∀ st ∈ dom, st.1 ∪ st.2 ⊆ oddPr B z := by
    intro st h
    rw [← hQP]
    exact union_subset_union (mem_powerset.mp (mem_product.mp h).1)
      (mem_powerset.mp (mem_filter.mp (mem_product.mp h).2).1)
  have hip : ∀ st ∈ dom, (e * r st) ∈ (mods X B).filter (fun d => e ∣ d) := by
    intro st h
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,?_⟩,?_⟩,dvd_mul_right _ _⟩
    · exact Nat.mul_pos he1 (prod_pos fun p hp => (mem_filter.mp (hsub st h hp)).2.1.pos)
    · apply Nat.le_floor
      rw [Nat.cast_mul]
      exact (mul_le_mul_of_nonneg_left
        (hW _ (mem_product.mp h).1 _ (mem_product.mp h).2).le (Nat.cast_nonneg e)).trans hD
    · apply heB.mul_left
      exact Nat.Coprime.prod_left fun p hp =>
        (mem_filter.mp (hsub st h hp)).2.1.coprime_iff_not_dvd.mpr
          (mem_filter.mp (hsub st h hp)).2.2.2
  have hinj : Set.InjOn (fun st => e * r st) (↑dom : Set (Finset ℕ × Finset ℕ)) :=
    fun _ hu _ hv hh => prod_union_injOn hdisj hprime W hu hv (Nat.eq_of_mul_eq_mul_left he1 hh)
  rw [riRemX, ← sum_product']
  calc
    _ = ∑ st ∈ dom, err I a M (e*r st) := by
      refine sum_congr rfl fun st h => ?_
      have hco : e.Coprime (r st) := Nat.Coprime.prod_right fun p hp =>
        ((mem_filter.mp (hsub st h hp)).2.1.coprime_iff_not_dvd.mpr (he p (hsub st h hp))).symm
      have hg : gProd chenG (r st) = 1/((r st).totient:ℝ) :=
        gProd_chenG_eq_inv_totient fun p hp =>
          ⟨(mem_filter.mp (hsub st h hp)).2.1,(mem_filter.mp (hsub st h hp)).2.2.1⟩
      have hfl : (I.filter fun n => e ∣ n).filter (fun n => r st ∣ n) =
          I.filter (fun n => e * r st ∣ n) := by
        ext n
        simp only [mem_filter,and_assoc]
        exact and_congr_right fun _ => ⟨fun h => hco.mul_dvd_of_dvd_of_dvd h.1 h.2,
          fun h => ⟨dvd_of_mul_right_dvd h,dvd_of_mul_left_dvd h⟩⟩
      change |sieveDivMass _ _ (r st) - gProd chenG (r st) * _| = _
      rw [sieveDivMass,hfl,hg,err,Nat.totient_mul hco,Nat.cast_mul,div_mul_eq_div_div]
      congr 2
      ring
    _ ≤ _ := by
      rw [← sum_image (f := err I a M) hinj]
      exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hip) fun _ _ _ => abs_nonneg _

theorem vp_pos (B : ℕ) (z : ℝ) : 0 < vprod B z := by
  apply prod_pos
  intro p hp
  have hp2 : (2:ℝ) < (p:ℝ) := by exact_mod_cast (mem_filter.mp hp).2.2.1
  exact sub_pos.mpr ((div_lt_one (by linarith : 0 < (p:ℝ)-1)).mpr (by linarith))

theorem vp_eq (B : ℕ) (z : ℝ) : eulerProd chenG (oddPr B z) = vprod B z := by
  refine prod_congr rfl fun p hp => ?_
  rw [chenG,ite_eq_left (mem_filter.mp hp).2.2.1]


def GoodM (u ε : ℝ) : Prop :=
  ∀ B : ℕ, ∀ z : ℝ, AllLevelsMertensCond chenG
    ((oddPr B z).filter (fun p => u ≤ (p:ℝ))) (1+ε)

theorem vp_compare {u ε w z : ℝ} (hm : GoodM u ε) (hw : 1 < w)
    (huw : u ≤ w) (hwz : w ≤ z) (B : ℕ) :
    vprod B w ≤ (1+ε) * (Real.log z / Real.log w) * vprod B z := by
  let P := (oddPr B z).filter (fun p : ℕ => u ≤ (p:ℝ))
  let Q := (oddPr B z).filter (fun p : ℕ => (p:ℝ) < u)
  have aux (y : ℝ) (h : u ≤ y) (hy : y ≤ z) :
      vprod B y = eulerProd chenG Q * sieveV chenG (P.filter (fun p : ℕ => (p:ℝ)<y)) := by
    have he : oddPr B y = Q ∪ P.filter (fun p : ℕ => (p:ℝ) < y) := by
      ext p
      simp only [P,Q,oddPr,mem_union,mem_filter,mem_range,Nat.lt_ceil]
      constructor
      · rintro ⟨hpy,hp⟩
        exact (lt_or_ge (p:ℝ) u).elim
          (fun hu => Or.inl ⟨⟨hpy.trans_le hy,hp⟩,hu⟩)
          (fun hu => Or.inr ⟨⟨⟨hpy.trans_le hy,hp⟩,hu⟩,hpy⟩)
      rintro (⟨⟨_,hp⟩,hu⟩|⟨⟨⟨_,hp⟩,_⟩,hu⟩)
      · exact ⟨hu.trans_le h,hp⟩
      exact ⟨hu,hp⟩
    rw [← vp_eq,he,eulerProd,prod_union]
    · rfl
    exact disjoint_left.mpr fun p hp hq =>
      (not_lt.mpr (mem_filter.mp (mem_filter.mp hq).1).2) (mem_filter.mp hp).2
  have hQ : 0 ≤ eulerProd chenG Q := prod_nonneg fun p hp => by
    have hp2 := (mem_filter.mp (mem_filter.mp hp).1).2.2.1
    have h2 : (2:ℝ) < p := by exact_mod_cast hp2
    rw [chenG,ite_eq_left hp2,sub_nonneg,div_le_one (by linarith)]
    linarith
  rw [aux w huw hwz,aux z (huw.trans hwz) le_rfl,mul_left_comm ((1+ε) * (Real.log z / Real.log w))]
  exact mul_le_mul_of_nonneg_left (hm B z hw hwz) hQ

theorem mass_mono {B e : ℕ} {I : Finset ℕ} {a : ℕ → ℝ} {w z : ℝ}
    (ha : ∀ n ∈ I, 0 ≤ a n) (hw : w ≤ z) :
    smass I a B z e ≤ smass I a B w e := by
  refine sum_le_sum_of_subset_of_nonneg ?_ fun n h _ =>
    ha n (mem_filter.mp (mem_filter.mp h).1).1
  intro n h
  refine mem_filter.mpr ⟨(mem_filter.mp h).1,fun p hp => (mem_filter.mp h).2 p ?_⟩
  exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp (mem_filter.mp hp).1).trans_le
    (Nat.ceil_mono hw)),(mem_filter.mp hp).2⟩

end Pc4

namespace Pc4
open Finset Real Filter BuchstabSwitching SieveDirect ChenCore BjsBridge

structure Admit (u ε : ℝ) : Prop where
  pos : 0 < ε
  small : ε ≤ 0.00001
  lyap : ε * bjsLyapBound ≤ 0.00001
  mert : GoodM u ε

theorem cF_eq {s : ℝ} (hs : 0 < s) : buchstabF cBuchstab s = AA * u_F s / s := by
  rw [buchstabF_cBuchstab_eq,buchstabF_two_eq hs.ne',AA]
  ring

theorem cf_eq {s : ℝ} (hs : 0 < s) : buchstabf cBuchstab s = AA * u_f s / s := by
  rw [buchstabf_cBuchstab_eq,buchstabf_two_eq hs.ne',AA]
  ring

set_option maxHeartbeats 1200000 in
theorem bjs {X B e : ℕ} {I : Finset ℕ} {a : ℕ → ℝ} {u ε z M D : ℝ} (h : Admit u ε)
    (he1 : 1 ≤ e) (heB : e.Coprime B) (he : ∀ p ∈ oddPr B z, ¬p ∣ e)
    (hm : 0 ≤ M) (ha : ∀ n ∈ I, 0 ≤ a n) (hz : 1 < z) (hDz : z ≤ D)
    (hD : (e:ℝ) * (prodSmallPrimes u * D) ≤ (X:ℝ)^lev) :
    let s := log D / log z
    (smass I a B z e ≤ (AA * u_F s / s + 0.00001) * (M / (e.totient:ℝ)) * vprod B z +
      piece X B I a M e) ∧
    (z^2 ≤ D → (AA * u_f s / s - 0.00001) * (M / (e.totient:ℝ)) * vprod B z -
      piece X B I a M e ≤ smass I a B z e) := by
  intro s
  have hs : 0 < s := div_pos (log_pos (hz.trans_le hDz)) (log_pos hz)
  have hx : 0 ≤ M / (e.totient:ℝ) := by positivity
  have hi : ∀ n ∈ I.filter (fun n => e ∣ n), 0 ≤ a n :=
    fun n hn => ha n (mem_filter.mp hn).1
  have hε0 := h.pos
  have hε74 : ε ≤ 1 / 74 := h.small.trans (by norm_num)
  let Q := (oddPr B z).filter (fun p : ℕ => (p:ℝ) < u)
  let P' := (oddPr B z).filter (fun p : ℕ => u ≤ (p:ℝ))
  have hd : Disjoint Q P' := disjoint_left.mpr fun _ hp hq =>
    not_lt_of_ge (mem_filter.mp hq).2 (mem_filter.mp hp).2
  have hqp : Q ∪ P' = oddPr B z := by
    ext p
    simp only [Q,P',mem_union,mem_filter]
    exact ⟨by rintro (⟨h,_⟩|⟨h,_⟩) <;> exact h,
      fun h => (lt_or_ge (p:ℝ) u).elim (fun h' => Or.inl ⟨h,h'⟩) (fun h' => Or.inr ⟨h,h'⟩)⟩
  have hpr : ∀ p ∈ Q ∪ P', p.Prime := fun p hp => (mem_filter.mp (hqp ▸ hp)).2.1
  have hlt : ∀ p ∈ P', (p:ℝ) < z := fun _ hp =>
    Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp (mem_filter.mp hp).1).1)
  have hg : ∀ p ∈ oddPr B z, 0 ≤ chenG p ∧ chenG p ≤ 1 := by
    intro p hp
    have h2 := (mem_filter.mp hp).2.2.1
    have hp2 : (2:ℝ) < p := by exact_mod_cast h2
    rw [chenG,ite_eq_left h2]
    exact ⟨one_div_nonneg.mpr (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
  have hq : 0 ≤ eulerProd chenG Q :=
    prod_nonneg fun p hp => sub_nonneg.mpr (hg p (mem_filter.mp hp).1).2
  have hgp : ∀ p ∈ P', 0 ≤ chenG p ∧ chenG p ≤ 1 := fun p hp => hg p (mem_filter.mp hp).1
  have hsub : Q ⊆ smallPrimeSet u := by
    intro p hp
    obtain ⟨hp',hu⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr hu),
      (mem_filter.mp hp').2.1,(mem_filter.mp hp').2.2.1⟩
  have hqd : (e:ℝ) * ((∏ q ∈ Q, (q:ℝ)) * D) ≤ (X:ℝ)^lev := by
    refine le_trans ?_ hD
    have hd0 : 0 < D := by linarith
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (prod_le_prod_of_subset_of_one_le₀ hsub (fun _ _ => by positivity)
        (fun p hp _ => by exact_mod_cast (mem_filter.mp hp).2.1.one_le)) hd0.le) (Nat.cast_nonneg _)
  have herr (C : ℝ) (hn : 0 ≤ C) (hc : C ≤ bjsLyapBound) :
      ε * C * exp 2 * h_bjs s ≤ 0.00001 := by
    rw [mul_assoc]
    exact (mul_le_of_le_one_right (mul_nonneg hε0.le hn)
      (exp_two_mul_h_bjs_le_one hs.le)).trans
        ((mul_le_mul_of_nonneg_left hc hε0.le).trans h.lyap)
  constructor
  · have hub := upper_explicit_with_X hd a chenG hx hz hDz hε0 hε74 hi hpr hq hlt hgp (h.mert B z)
    dsimp only at hub
    rw [hqp,vp_eq,cF_eq hs] at hub
    have hc1 : 0 ≤ C1_bjs constDecaySeq ε :=
      tsum_nonneg fun _ => tauBJS_nonneg hε0.le (fun m hm => (validDecaySeq_const.1 m hm).1.le) _
    refine hub.trans (add_le_add (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (add_le_add le_rfl
        (herr _ hc1 (C1_bjs_le_lyapBound hε0 hε74))) hx) (vp_pos B z).le) ?_)
    exact rem_piece hd hqp he1 heB he hqd _ fun _ hS _ hT =>
      (riRemPlus_modulus_bounds hd hpr (hz.trans_le hDz) hS hT).2.2
  intro hD2
  have hlb := lower_explicit_with_X hd a chenG hx hz hD2 hε0 hε74 hi hpr hq hlt hgp (h.mert B z)
  dsimp only at hlb
  rw [hqp,vp_eq,cf_eq hs] at hlb
  have hc2 : 0 ≤ C2_bjs constDecaySeq ε :=
    tsum_nonneg fun _ => tauBJS_nonneg hε0.le (fun m hm => (validDecaySeq_const.1 m hm).1.le) _
  refine le_trans (sub_le_sub (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (sub_le_sub le_rfl
      (herr _ hc2 (C2_bjs_le_lyapBound hε0 hε74))) hx) (vp_pos B z).le) ?_) hlb
  exact rem_piece hd hqp he1 heB he hqd _ fun _ hS _ hT =>
    (riRemMinus_modulus_bounds hd hpr (hz.trans_le hDz) (fun p hp => (hlt p hp).trans_le hDz)
      hS hT).2.2

end Pc4

namespace Pc4
open Real Finset Filter SieveDirect BjsBridge ChenMertens

theorem admit_exists : ∃ u ε : ℝ, Admit u ε := by
  let ε : ℝ := 0.00001 / (bjsLyapBound + 1)
  have hb := bjsLyapBound_nonneg
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨u,_,hm⟩ := chen_allLevelsMertensCond he
  refine ⟨u,ε,he,?_,?_,?_⟩
  · exact div_le_self (by norm_num) (by linarith)
  · unfold ε
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith
  · intro B z
    have hh := hm B 1 z
    unfold ChenCore.siftPrimes at hh
    rw [Nat.mul_one] at hh
    exact hh

structure Large (X : ℕ) (u : ℝ) : Prop where
  big : 1 < (X:ℝ)
  small : u ≤ (X:ℝ)^(0.001:ℝ)
  prod : prodSmallPrimes u ≤ (X:ℝ)^(lev-lev')

theorem large_X (u : ℝ) : ∀ᶠ X : ℕ in atTop, Large X u := by
  have ht (v : ℝ) (hv : 0 < v) :
      Tendsto (fun n : ℕ => (n:ℝ)^v) atTop atTop :=
    (tendsto_rpow_atTop hv).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2,(ht 0.001 (by norm_num)).eventually
      (eventually_ge_atTop u),(ht (lev-lev') (by norm_num [lev,lev',z0])).eventually
      (eventually_ge_atTop (prodSmallPrimes u))] with X h h₁ h₂
  exact ⟨by exact_mod_cast (by omega : 1<X),h₁,h₂⟩

theorem level_ok {X e : ℕ} {u : ℝ} (hl : Large X u) (he : 0 < e) :
    (e:ℝ) * (prodSmallPrimes u * (X:ℝ)^(lev'-frac X e)) ≤ (X:ℝ)^lev := by
  have hx := hl.big
  have hx0 : 0 < (X:ℝ) := by linarith
  have he' : (X:ℝ)^(frac X e) = (e:ℝ) := by
    rw [rpow_def_of_pos hx0,frac,mul_div_cancel₀ _ (log_pos hx).ne',exp_log (by positivity)]
  calc
    _ ≤ (X:ℝ)^(frac X e) * ((X:ℝ)^(lev-lev') * (X:ℝ)^(lev'-frac X e)) := by
      rw [he']
      gcongr
      exact hl.prod
    _ = _ := by rw [← rpow_add hx0,← rpow_add hx0]; congr 1; ring

set_option maxHeartbeats 600000 in
theorem main_block {X B : ℕ} {u ε M : ℝ} {I : Finset ℕ} {a : ℕ → ℝ}
    (h : Admit u ε) (hl : Large X u) (hm : 0 ≤ M) (ha : ∀ n ∈ I, 0 ≤ a n) :
    smass I a B (zed X) 1 ≤ 2 * AA * M * vprod B (zed X) + totErr X B I a M ∧
      0.2789 * AA * M * vprod B (zed X) - totErr X B I a M ≤ smass I a B (zed X) 1 := by
  have hx := hl.big
  have hx0 : 0 < (X:ℝ) := by linarith
  have hz : 1 < zed X := one_lt_rpow hx (by norm_num [z0])
  have hd := level_ok hl (show 0 < (1:ℕ) by decide)
  simp only [frac,Nat.cast_one,log_one,zero_div,sub_zero] at hd
  have hzD : zed X ≤ (X:ℝ)^lev' := rpow_le_rpow_of_exponent_le hx.le (by norm_num [lev',z0])
  have hz2 : zed X ^2 ≤ (X:ℝ)^lev' := by
    rw [zed,← Real.rpow_mul_natCast hx0.le]
    exact rpow_le_rpow_of_exponent_le hx.le (by norm_num [lev',z0])
  have h1 : ∀ p ∈ oddPr B (zed X), ¬p ∣ 1 :=
    fun p hp => (mem_filter.mp hp).2.1.not_dvd_one
  obtain ⟨a1,a2⟩ := bjs h le_rfl (Nat.coprime_one_left B) h1 hm ha hz hzD hd
  specialize a2 hz2
  have hs : log ((X:ℝ)^lev') / log (zed X) = 4.99999 := by
    rw [zed,log_rpow hx0,log_rpow hx0,lev',mul_assoc]
    exact mul_div_cancel_right₀ _ (mul_pos (show 0<z0 by norm_num [z0]) (log_pos hx)).ne'
  simp only [hs,Nat.totient_one,Nat.cast_one,div_one,piece_one] at a1 a2
  have hh : 1.395 ≤ u_f 4.99999 :=
    (uf_low u_F u_f u_F_on_zero_three u_f_le_two u_F_integral_eq u_f_integral_eq
      u_F_continuousOn u_f_continuousOn).trans
        (u_f_monotoneOn (by norm_num) (by norm_num) (by norm_num))
  have hb := u_F_le_self (s := 4.99999) (by norm_num)
  have hv := (vp_pos B (zed X)).le
  constructor
  · refine a1.trans (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hm) hv) le_rfl)
    rw [← le_sub_iff_add_le, div_le_iff₀ (by norm_num)]
    linarith only [AA_ge,mul_le_mul_of_nonneg_left hb AA_pos.le]
  refine le_trans (sub_le_sub (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hm) hv) le_rfl) a2
  rw [le_sub_iff_add_le, le_div_iff₀ (by norm_num)]
  linarith only [AA_ge,mul_le_mul_of_nonneg_left hh AA_pos.le]

end Pc4

namespace Pc4
open Real Finset BjsBridge

set_option maxHeartbeats 1100000 in
theorem mark_block {X B : ℕ} {u ε M : ℝ} {I : Finset ℕ} {a : ℕ → ℝ}
    (h : Admit u ε) (hl : Large X u) (hm : 0 ≤ M) (ha : ∀ n ∈ I, 0 ≤ a n) :
    ∀ p ∈ marks X B, wt X p * smass I a B (zed X) p ≤
      0.2002 * AA * M * vprod B (zed X) * ((1 / ((p:ℝ)-1)) * major (frac X p)) +
        wt X p * piece X B I a M p := by
  intro p hp
  have hx := hl.big
  have hx0 : 0 < (X:ℝ) := by linarith
  obtain ⟨ht,ht'⟩ := mark_range hx hp
  obtain ⟨hpp,hpn,hpz,_⟩ := mem_marks.mp hp
  let t := frac X p
  let s := max 1 (slope t)
  let w := (X:ℝ)^(wid t)
  let D := (X:ℝ)^(lev' - t)
  obtain ⟨hw1,hw2,hw3,hs,_⟩ := wid_lem ht'.le
  have hw : 1 < w := one_lt_rpow hx (lt_of_lt_of_le (by norm_num) hw1)
  have huw : u ≤ w := hl.small.trans (rpow_le_rpow_of_exponent_le hx.le hw1)
  have hwz : w ≤ zed X := rpow_le_rpow_of_exponent_le hx.le hw2
  have hwD : w ≤ D := rpow_le_rpow_of_exponent_le hx.le hw3
  have he : ∀ q ∈ oddPr B w, ¬q ∣ p := by
    intro q hq hdiv
    have hlt := Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp hq).1)
    rcases (Nat.dvd_prime hpp).mp hdiv with he|he
    · exact (mem_filter.mp hq).2.1.ne_one he
    · exact not_lt_of_ge (hwz.trans hpz) (he ▸ hlt)
  have hc := hpp.coprime_iff_not_dvd.mpr hpn
  have hB := (bjs h hpp.one_le hc he hm ha hw hwD (level_ok hl hpp.pos)).1
  have hws : log D / log w = s := by
    dsimp only [D,w]
    rw [log_rpow hx0,log_rpow hx0,mul_div_mul_right _ _ (log_pos hx).ne']
    exact hs
  have hzw : log (zed X) / log w = z0 / wid t := by
    dsimp only [zed,w]
    rw [log_rpow hx0,log_rpow hx0,mul_div_mul_right _ _ (log_pos hx).ne']
  rw [hws,Nat.totient_prime hpp,Nat.cast_sub hpp.one_le,Nat.cast_one] at hB
  have hV := vp_compare h.mert hw huw hwz B
  rw [hzw] at hV
  have hs1 : 0 < s := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hs4 : s ≤ 4 := max_le (by norm_num) (slope_bds ht ht'.le).2.1
  have hnum := numeric_upper ht ht' (uF_high u_F u_f u_F_on_zero_three u_f_le_two
    u_F_integral_eq u_f_integral_eq u_f_continuousOn s hs1 hs4)
  have hww := (mark_wt hx hp).1
  have hF : 0 ≤ u_F s := u_F_nonneg hs1
  have hp1 : 0 < (p:ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hpp.one_lt)
  have hA := AA_pos
  have hv := vp_pos B (zed X)
  have hU : vprod B w ≤ 1.00001 * (z0 / wid t) * vprod B (zed X) := by
    have h₀ : 0 ≤ z0 / wid t := by
      rw [← hzw]
      exact div_nonneg (log_pos (hw.trans_le hwz)).le (log_pos hw).le
    exact hV.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith [h.small]) h₀) hv.le)
  refine (mul_le_mul_of_nonneg_left ((mass_mono ha hwz).trans hB) hww).trans ?_
  rw [mul_add]
  refine add_le_add ?_ le_rfl
  calc
    _ ≤ wt X p * ((AA * u_F s / s + 0.00001) * (M/((p:ℝ)-1)) *
        (1.00001 * (z0 / wid t) * vprod B (zed X))) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hU (by positivity)) hww
    _ = (1-t/topP) * ((AA * u_F s / s + 0.00001) * (1.00001 * (z0 / wid t))) *
        (M * vprod B (zed X) / ((p:ℝ)-1)) := by unfold wt; dsimp only [t]; ring
    _ ≤ (0.2002 * AA * major t) * (M * vprod B (zed X) / ((p:ℝ)-1)) :=
      mul_le_mul_of_nonneg_right hnum (by positivity)
    _ = _ := by dsimp only [t]; ring

end Pc4

namespace Pc4

open Finset Real Filter

theorem rich_major_sum : ∀ᶠ X : ℕ in atTop, ∀ B : ℕ,
    (∑ p ∈ marks X B, (1 / ((p:ℝ)-1)) * major (frac X p)) ≤ 1.650 := by
  have hcont : ContinuousOn (fun p : ℝ × ℝ => major p.2)
      ({0} ×ˢ Set.Icc z0 topP) :=
    major_cont.comp continuousOn_snd (fun _ hp => hp.2)
  obtain ⟨N,hN⟩ := ChenMertens.primeBin_weighted_sum_uniform
    (a := z0) (b := topP) (G := fun _ => major)
    (by norm_num [z0]) (by norm_num [z0,topP]) isCompact_singleton hcont 0 0.001 (by norm_num)
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 2] with X hx hx'
  intro B
  have h := (hN X 1 ∅ 0 (Set.mem_singleton 0) hx le_rfl (by rw [one_pow]; omega)
    (by simp)).1
  have hs : marks X B ⊆ ChenMertens.primeBin X z0 topP := by
    intro p hp
    obtain ⟨hpr,_,hl,hu⟩ := mem_marks.mp hp
    exact ChenMertens.mem_primeBin_iff.mpr ⟨hpr,hl,hu⟩
  apply (sum_le_sum_of_subset_of_nonneg hs ?_).trans
  · unfold frac
    have hi : (∫ x in z0..topP, (1/x)*major x) ≤ 1.649 := major_integral
    linarith only [hi, (abs_le.mp h).2]
  intro p hp _
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast (ChenMertens.mem_primeBin_iff.mp hp).1.two_le
  have hu : frac X p < topP := (ChenMertens.log_div_log_mem_Ico_of_mem_primeBin hx' hp).2
  have h0 : 0 < (p:ℝ)-1 := by linarith
  unfold topP at hu
  unfold major
  have h1 : 0 < 1 - frac X p / (6567/25000:ℝ) := by linarith
  have h3 : 0 < 1 - frac X p / (33/125:ℝ) := by linarith
  positivity

theorem rich_sum : ∀ᶠ X : ℕ in atTop, ∀ (B : ℕ) (I : Finset ℕ) (a : ℕ → ℝ) (M : ℝ),
    0 ≤ M → 0 < vprod B (zed X) →
    0.2789 * AA * M * vprod B (zed X) - totErr X B I a M ≤ smass I a B (zed X) 1 →
    (∀ p ∈ marks X B, wt X p * smass I a B (zed X) p ≤
      0.2002 * AA * M * vprod B (zed X) * ((1 / ((p:ℝ)-1)) * major (frac X p)) +
      wt X p * piece X B I a M p) →
    0.001 * AA * M * vprod B (zed X) - 7 * totErr X B I a M ≤
      (119/100) * smass I a B (zed X) 1 -
      (∑ p ∈ marks X B, wt X p * smass I a B (zed X) p) := by
  filter_upwards [rich_major_sum, eventually_gt_atTop 1] with X hX hx
  intro B I a M hm hv hl hu
  have hx' : (1:ℝ) < X := by exact_mod_cast hx
  have hp := mark_piece (B := B) hx' I a M
  have he : 0 ≤ totErr X B I a M := sum_nonneg (fun _ _ => abs_nonneg _)
  have h0 : 0 ≤ AA*M*vprod B (zed X) := mul_nonneg (mul_nonneg AA_pos.le hm) hv.le
  have hw := mul_le_mul_of_nonneg_left (hX B) h0
  have hs := sum_le_sum hu
  rw [sum_add_distrib, ← mul_sum] at hs
  linarith only [hl, hp, he, h0, hw, hs]

end Pc4

namespace Pc4
open Real

theorem finish {b C₀ c₀ c K L D X S V E T G Z U R P M W : ℝ}
    (hb : 100 ≤ b) (hC : 0<C₀) (hc₀ : 0<c₀) (hc : 0<c) (hk : 0<K)
    (hl : 1 ≤ L) (hd : 0<D) (hx : 0<X)
    (hs : 1 ≤ S) (he : 0≤E) (ht : 0≤T) (hz : 0≤Z)
    (hv : c₀ * S / L ≤ V) (hv' : V ≤ C₀ * S / L)
    (hm : D / b ≤ M) (hm' : M ≤ b*D)
    (herr : 2*Z + E + K * X^(98/100:ℝ) + 10*T ≤ (c₀/(100000*b)) * D / L^2)
    (herr' : 2*Z + E + K * X^(98/100:ℝ) + 10*T ≤ D * exp (-(c/2) * sqrt L))
    (hsf : |G - U*M| ≤ E + T + K * X^(98/100:ℝ))
    (hpr : R ≤ 2*Z + E + W / (z0*L))
    (hup : W ≤ 2 * AA * M * V + T)
    (hlo : 0.001 * AA * M * V ≤ 2 * L * P + K * X^(98/100:ℝ) + 7*T) :
    let cb := min (c/2) (c₀/(100000*b))
    let Cb := (c₀/(100000*b)) * (1+1/z0) + 2*AA*b*C₀/z0 + 1
    cb * S * D / L ^ 2 ≤ P ∧ R ≤ Cb * S * D / L ^ 2 ∧
      |D⁻¹ * G - U*(M/D)| ≤ Cb * exp (-cb * sqrt L) := by
  intro cb Cb
  let η := c₀/(100000*b)
  let A := S * D / L^2
  have hb' : 0 < b := by linarith only [hb]
  have hl' := zero_lt_one.trans_le hl
  have hs' := zero_lt_one.trans_le hs
  have hη : 0 < η := by unfold η; positivity
  have hA : 0 < A := by unfold A; positivity
  have hz0 : 0 < z0 := by norm_num [z0]
  have ha := AA_pos
  have hV : 0 ≤ V := le_trans (by positivity) hv
  have hM : 0 ≤ M := le_trans (by positivity) hm
  have hpow : 0 ≤ K * X^(98/100:ℝ) := by positivity
  have hcb : 0 < cb := lt_min (by positivity) hη
  have hCb : 1 ≤ Cb := by
    unfold Cb
    exact le_add_of_nonneg_left (by positivity)
  have hE : 2*Z + E + K * X^(98/100:ℝ) + 10*T ≤ η * A := by
    refine herr.trans ?_
    calc
      _ = η * (1 * D / L ^ 2) := by unfold η; ring
      _ ≤ _ := by unfold A; gcongr
  refine ⟨?_,?_,?_⟩
  · have hlo' : 100 * (η * A) * L ≤ 0.001 * AA * M * V := by
      calc
        _ = 0.001 * 1 * (D/b) * (c₀*S/L) := by unfold η A; field_simp; ring
        _ ≤ _ := by gcongr; exact AA_ge
    have hmL : η * A ≤ η * A * L := le_mul_of_one_le_right (by positivity) hl
    calc
      _ = cb * A := by unfold A; ring
      _ ≤ η * A := mul_le_mul_of_nonneg_right (min_le_right _ _) hA.le
      _ ≤ P := by
        apply le_of_mul_le_mul_left _ hl'
        linarith only [hlo',hlo,hE,he,hz,ht,hmL,mul_nonneg hη.le hA.le]
  · have hW : W / (z0*L) ≤ 2*AA*b*C₀/z0 * A + η * A / z0 := by
      calc
        _ ≤ (2*AA*M*V + T) / (z0*L) := div_le_div_of_nonneg_right hup (by positivity)
        _ = 2*AA*M*V/(z0*L) + T/(z0*L) := add_div _ _ _
        _ ≤ (2*AA*(b*D)*(C₀*S/L))/(z0*L) + η * A / z0 := by
          refine add_le_add ?_ (div_le_div₀ (by positivity)
            (by linarith only [hE,he,hz,ht,hpow]) hz0 (le_mul_of_one_le_right hz0.le hl))
          gcongr
        _ = _ := by unfold A; ring
    calc
      _ ≤ η * A + (2*AA*b*C₀/z0 * A + η * A / z0) :=
        hpr.trans (add_le_add (by linarith only [ht,hpow,hE]) hW)
      _ ≤ Cb * A := by
        rw [show Cb = η * (1+1/z0) + 2*AA*b*C₀/z0 + 1 from rfl]
        simp only [div_eq_mul_inv]
        linarith only [hA]
      _ = _ := by unfold A; ring
  · calc
      _ = |G - U*M| / D := by
        rw [show D⁻¹ * G - U * (M / D) = (G - U*M) / D by ring,
          abs_div,abs_of_pos hd]
      _ ≤ exp (-(c/2) * sqrt L) := by
        rw [div_le_iff₀' hd]
        linarith only [herr',hsf,hz,ht]
      _ ≤ exp (-cb * sqrt L) := by
        rw [Real.exp_le_exp]
        exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (sqrt_nonneg _)
      _ ≤ _ := le_mul_of_one_le_left (Real.exp_pos _).le hCb

end Pc4

namespace Pc4
open Finset Filter Real

def Screen : Prop := ∀ᶠ X : ℕ in Filter.atTop,
    ∀ (B : ℕ) (I : Finset ℕ) (a : ℕ → ℝ) (M : ℝ), 0 ≤ M → (∀ n ∈ I, 0 ≤ a n) →
    (smass I a B (zed X) 1 ≤ 2 * AA * M * vprod B (zed X) + totErr X B I a M) ∧
    (0.001 * AA * M * vprod B (zed X) - 7 * totErr X B I a M ≤
      (119/100) * smass I a B (zed X) 1 -
        (∑ p ∈ marks X B, wt X p * smass I a B (zed X) p))

private theorem main_M {b D : ℕ} {ρ : ℝ} (hb : 0 < b) (hr : 1 / (b:ℝ) ≤ ρ) (hr' : ρ ≤ 1) :
    let M := ρ * ((b : ℝ) / (Nat.totient b : ℝ)) * (D : ℝ)
    (D:ℝ) / b ≤ M ∧ M ≤ (b:ℝ)*D := by
  intro M
  have hr0 : 0 ≤ ρ := le_trans (by positivity) hr
  have hφ := Nat.totient_pos.mpr hb
  have hφ' : 1 ≤ (b.totient:ℝ) := Nat.one_le_cast.mpr hφ
  have h1 : 1 ≤ (b:ℝ) / b.totient :=
    (one_le_div (Nat.cast_pos.mpr hφ)).mpr (Nat.cast_le.mpr (Nat.totient_le _))
  have h2 : (b:ℝ) / b.totient ≤ b :=
    div_le_self (Nat.cast_nonneg _) hφ'
  constructor
  · calc
      _ = (1 / (b:ℝ)) * 1 * D := by ring
      _ ≤ M := by unfold M; gcongr
  · calc
      M ≤ 1 * (b:ℝ) * D := by unfold M; gcongr
      _ = _ := by rw [one_mul]

theorem main_result (screen : Screen) (b : ℕ) (A c : ℝ) (hb : 100 ≤ b)
    (hA : 0<A) (hc : 0<c) : MainResult b A c := by
  obtain ⟨c₀,C₀,hc₀,hC,hvp⟩ := vp_scale ChenMertens.mertens_third_asymptotic b hb
  obtain ⟨K₁,hk₁,hsift⟩ := rich_sift
  obtain ⟨K₂,hk₂,hsf⟩ := sf_est
  let K := K₁+K₂
  let η := c₀/(100000*(b:ℝ))
  have hb' : 0 < b := by omega
  have hbR : (100:ℝ) ≤ b := by exact_mod_cast hb
  have hη : 0 < η := by unfold η; positivity
  have hK : 0 < K := add_pos hk₁ hk₂
  have hz : 0 < z0 := by norm_num [z0]
  have ha := AA_pos
  refine ⟨min (c/2) η, η*(1+1/z0)+2*AA*b*C₀/z0+1, lt_min (by positivity) hη,
    by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2:ℕ),screen,hvp,hsift,
    small_errors hbR hA hc hK hη] with X hx hscreen hvpX hsiftX herrX
  intro N D P R ρ G hn hne B L M E Z hN hr hr' hd hd' I a hi htot hG hP hR
  have hx' : (0:ℝ) < X := Nat.cast_pos.mpr (by omega)
  have hd0 : (0:ℝ) < D := lt_of_lt_of_le (by positivity) hd
  have hm : (D:ℝ)/b ≤ M ∧ M ≤ (b:ℝ)*D := main_M hb' hr hr'
  have hm0 : 0 ≤ M := le_trans (by positivity) hm.1
  obtain ⟨hL,hmax,herr,herr'⟩ := herrX D hd (Nat.cast_le.mpr hd')
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have he : 0 ≤ E := by unfold E; positivity
  have hz' : 0 ≤ Z := Real.rpow_nonneg (Nat.cast_nonneg X) _
  let T := A*(D:ℝ)*exp (-c * sqrt L) + (X:ℝ)^lev * E
  have ht : 0 ≤ T := by unfold T; positivity
  have hp : 0 ≤ (X:ℝ)^(98/100:ℝ) := by positivity
  obtain ⟨hv,hv'⟩ := hvpX N hn hN
  obtain ⟨hup,hlo⟩ := hscreen B I a M hm0 (fun n hn => (hi n hn).2.2.2.1)
  have hsi := hsiftX B I a (hne.mul_right b) hi
  have hsi' : 0.001 * AA * M * vprod B Z ≤
      2 * L * P + K * (X:ℝ)^(98/100:ℝ) + 7*T := by
    have hle := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hP) (show 0 ≤ 2*L by positivity)
    have hK₁ : K₁ ≤ K := le_add_of_nonneg_right hk₂.le
    exact le_trans (sub_le_iff_le_add.mp (hlo.trans hsi))
      (add_le_add (add_le_add hle (mul_le_mul_of_nonneg_right hK₁ hp))
        (mul_le_mul_of_nonneg_left htot (by norm_num)))
  have hsf' : |(∑ n ∈ I.filter Squarefree, a n) - sfC B * M| ≤
      totErr X B I a M + K₂ * (X:ℝ)^(98/100:ℝ) :=
    hsf X B I a M hx hm0 (hm.2.trans hmax)
      (fun n hn => ⟨zero_lt_one.trans (hi n hn).1,(hi n hn).2⟩)
  have hg' : |G - sfC B * M| ≤ E + T + K * (X:ℝ)^(98/100:ℝ) := by
    have hK₂ : K₂ ≤ K := le_add_of_nonneg_left hk₁.le
    rw [add_assoc]
    exact (abs_sub_le G _ _).trans
      (add_le_add hG (hsf'.trans (add_le_add htot (mul_le_mul_of_nonneg_right hK₂ hp))))
  have hzlog : log Z = z0*L := Real.log_rpow hx' _
  rw [hzlog] at hR
  have hfin := finish hbR hC hc₀ hc hK hL hd0 hx' (sing_one N) he ht hz' hv hv'
    hm.1 hm.2 herr herr' hg' hR (hup.trans (add_le_add le_rfl htot)) hsi'
  have hfac : sfC B * (M / D) = ρ * ((b:ℝ)/(Nat.totient b:ℝ)) * sfC B := by
    unfold M
    rw [mul_div_cancel_right₀ _ hd0.ne',mul_comm]
  rw [← hfac]
  exact hfin

end Pc4

namespace Pc4
open Filter

theorem screen : Screen := by
  obtain ⟨u,ε,h⟩ := admit_exists
  filter_upwards [rich_sum,large_X u] with X hx hl
  intro B I a M hm ha
  obtain ⟨hu,hd⟩ := main_block (B := B) h hl hm ha
  exact ⟨hu,hx B I a M hm (vp_pos B (zed X)) hd (mark_block h hl hm ha)⟩

end Pc4
