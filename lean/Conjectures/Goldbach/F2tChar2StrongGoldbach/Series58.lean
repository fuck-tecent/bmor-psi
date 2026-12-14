import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series17
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series20
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series27
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series28
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series40
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series47
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series51
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series53
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series56

-- Adapted for this bundle from SuperPolyChar2.Part63CompactBrunExceptional. See entry for licenses and changes.
section Part63CompactBrunExceptional
namespace SuperPolyChar2.Part63
open Filter Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K]

set_option maxHeartbeats 4000000 in
abbrev compactBrunTau (F : K[X]) : ℝ := (Part36b1b.monicDivisorsK F).card

set_option maxHeartbeats 4000000 in
def compactBrunEnvelope (n R : ℕ) : ℝ := (((R+1)*(n+1)^R : ℕ) : ℝ)

set_option maxHeartbeats 4000000 in
theorem compactBrunEnvelope_one_le (n R : ℕ) : 1 ≤ compactBrunEnvelope n R := by
  unfold compactBrunEnvelope
  exact_mod_cast (show 1 ≤ (R+1)*(n+1)^R from Nat.succ_le_of_lt (by positivity))

set_option maxHeartbeats 4000000 in
private theorem compactBrun_trunc_card {ι : Type*} (J : Finset ι) {n R : ℕ} (hJ : J.card ≤ n) :
    (J.powerset.filter (fun S => S.card ≤ R)).card ≤ (R+1)*(n+1)^R := by
  have hs : J.powerset.filter (fun S => S.card ≤ R) ⊆
      (range (R+1)).biUnion (fun r => J.powersetCard r) := by
    intro S hS
    obtain ⟨hS,hcard⟩ := mem_filter.mp hS
    exact mem_biUnion.mpr ⟨S.card,mem_range.mpr (Nat.lt_succ_of_le hcard),
      mem_powersetCard.mpr ⟨mem_powerset.mp hS,rfl⟩⟩
  calc
    _ ≤ ∑ r ∈ range (R+1),(J.powersetCard r).card :=
      (card_le_card hs).trans card_biUnion_le
    _ ≤ ∑ _ ∈ range (R+1),(n+1)^R := by
      apply sum_le_sum
      intro r hr
      rw [card_powersetCard]
      exact (Nat.choose_le_pow ..).trans <|
        (Nat.pow_le_pow_left (hJ.trans (Nat.le_succ n)) _).trans <|
        Nat.pow_le_pow_right (by omega) (Nat.le_of_lt_succ (mem_range.mp hr))
    _ = _ := by simp

omit [Fintype K] in
set_option maxHeartbeats 4000000 in
private theorem compactBrun_band_dvd_card {I : Finset K[X]} {F : K[X]}
    (hI : ∀ P ∈ I, P.Monic ∧ Irreducible P) (hF : F.Monic) :
    (I.filter (· ∣ F)).card ≤ F.natDegree := by
  let S := I.filter (· ∣ F)
  have facts (P : K[X]) (hp : P ∈ S) := hI P (mem_filter.mp hp).1
  have hM (P : K[X]) (hp : P ∈ S) := (facts P hp).1
  have hprod : (∏ P ∈ S,P) ∣ F := by
    refine Finset.prod_dvd_of_coprime ?_ (fun P hp => (mem_filter.mp hp).2)
    intro P hp Q hq hpq
    apply (facts P hp).2.coprime_iff_not_dvd.mpr
    intro h
    exact hpq (eq_of_monic_of_associated (facts P hp).1 (facts Q hq).1
      ((facts P hp).2.associated_of_dvd (facts Q hq).2 h))
  change S.card ≤ F.natDegree
  refine le_trans ?_ (natDegree_le_of_dvd hprod hF.ne_zero)
  rw [natDegree_prod_of_monic _ _ hM]
  calc
    _ = ∑ _ ∈ S,1 := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro P hp
      exact Irreducible.natDegree_pos (facts P hp).2

omit [Fintype K] in
set_option maxHeartbeats 4000000 in
private theorem compactBrun_select_card {T : Finset (Finset K[X])}
    {J : Finset K[X]} {F : K[X]} {n R : ℕ}
    (hI : ∀ P ∈ J, P.Monic ∧ Irreducible P) (hF : F.Monic) (hn : F.natDegree ≤ n)
    (hs : ∀ S ∈ T, S ⊆ J ∧ S.card ≤ R ∧ (∏ P ∈ S,P) ∣ F) :
    T.card ≤ (R+1)*(n+1)^R := by
  have hsub : T ⊆ (J.filter (· ∣ F)).powerset.filter (fun S => S.card ≤ R) := by
    intro S hS
    obtain ⟨hS,hsc,hdiv⟩ := hs S hS
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_,hsc⟩
    intro P hp
    exact mem_filter.mpr ⟨hS hp,(dvd_prod_of_mem (fun P : K[X] => P) hp).trans hdiv⟩
  exact (card_le_card hsub).trans
    (compactBrun_trunc_card _ ((compactBrun_band_dvd_card hI hF).trans hn))

omit [Fintype K] in
set_option maxHeartbeats 4000000 in
theorem compactBrunU_abs_envelope {I : Finset K[X]} {F : K[X]} {n R : ℕ}
    (hI : ∀ P ∈ I, P.Monic ∧ Irreducible P) (hF : F.Monic) (hn : F.natDegree ≤ n) :
    |compactBrunU I R F| ≤ compactBrunEnvelope n R := by
  simp only [compactBrunU,compactBrunWeight,one_mul,← sum_filter]
  let T := I.powerset.filter (fun S => S.card ≤ R ∧ (∏ P ∈ S,P) ∣ F)
  calc
    _ ≤ ∑ S ∈ T, |(-1:ℝ)^S.card| := abs_sum_le_sum_abs _ _
    _ = T.card := by simp
    _ ≤ _ := by
      unfold compactBrunEnvelope
      exact_mod_cast compactBrun_select_card hI hF hn (R := R) (T := T) (fun S hS => by
        obtain ⟨hs,hcard,hd⟩ := mem_filter.mp hS
        exact ⟨mem_powerset.mp hs,hcard,hd⟩)

omit [Fintype K] in
set_option maxHeartbeats 4000000 in
theorem compactBrunTagsOn_abs_envelope {I : Finset K[X]} {F : K[X]} {n R e : ℕ}
    (hI : ∀ P ∈ I, P.Monic ∧ Irreducible P) (hF : F.Monic) (hn : F.natDegree ≤ n)
    (a : K[X] → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ A, A.Monic → A.natDegree ≤ n → |a A| ≤ C) :
    |compactBrunTagsOn I R e a F| ≤ compactBrunEnvelope n R * C := by
  simp only [compactBrunTagsOn,← sum_filter]
  let T := (compactBrunTags I R e).filter (fun S => (∏ P ∈ S,P) ∣ F)
  calc
    _ ≤ ∑ S ∈ T, |a (F /ₘ (∏ P ∈ S,P))| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ T,C := by
      apply sum_le_sum
      intro S hS
      obtain ⟨hs,hd⟩ := mem_filter.mp hS
      have hS' := (mem_compactBrunTags.mp hs).1
      obtain ⟨hA,_,hdeg⟩ :=
        compactBrun_quotient hF (compactBrun_tag_squarefree I hI hS').1 hd
      exact ha _ hA (by omega)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ hC
      unfold compactBrunEnvelope
      exact_mod_cast compactBrun_select_card hI hF hn (R := R) (T := T) (fun S hS => by
        obtain ⟨hs,hd⟩ := mem_filter.mp hS
        have hs' := mem_compactBrunTags.mp hs
        exact ⟨hs'.1,hs'.2.2.1,hd⟩)

set_option maxHeartbeats 4000000 in
theorem compactBrunRow_envelope {F : K[X]} {n i : ℕ}
    (hF : F.Monic) (hn : F.natDegree ≤ n) (a b : K[X] → ℝ) {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∀ D, D.Monic → D.natDegree ≤ n → |a D| ≤ A)
    (hb : ∀ D, D.Monic → D.natDegree ≤ n → |b D| ≤ B) :
    |compactBrunRow i a b F| ≤ compactBrunTau F * (A*B) := by
  unfold compactBrunRow
  calc
    _ ≤ ∑ D ∈ compactBrunDivs i F, |a D * b (F /ₘ D)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ compactBrunDivs i F,A*B := by
      apply sum_le_sum
      intro D hD
      obtain ⟨hm,_,hd⟩ := mem_compactBrunDivs.mp hD
      obtain ⟨hm',_,hdeg⟩ := compactBrun_quotient hF hm hd
      rw [abs_mul]
      exact mul_le_mul (ha D hm (by omega)) (hb _ hm' (by omega)) (abs_nonneg _) hA
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg hA hB)
      exact_mod_cast card_le_card (fun D hd =>
        (Part36b1b.mem_monicDivisorsK hF.ne_zero).mpr
        ⟨(mem_compactBrunDivs.mp hd).1,(mem_compactBrunDivs.mp hd).2.2⟩ :
          compactBrunDivs i F ⊆ Part36b1b.monicDivisorsK F)

noncomputable local instance localFinite58x0 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


set_option maxHeartbeats 4000000 in
private theorem compactBrun_square_sum_eq (n : ℕ) {Q : K[X]} (hm : Q.Monic)
    (hq : Q.natDegree ≤ n) (f : K[X] → ℝ) :
    (∑ F : MonicDegK K n, if Q ∣ F.val then f F.val else 0) =
      ∑ V : MonicDegK K (n-Q.natDegree), f (Q*V.val) := by
  rw [← sum_filter]
  symm
  apply sum_bij (fun V _ => (⟨Q*V.val, hm.mul V.property.1, by
    rw [hm.natDegree_mul V.property.1,V.property.2]; omega⟩ : MonicDegK K n))
  · intro V _
    exact mem_filter.mpr ⟨mem_univ _,dvd_mul_right ..⟩
  · intro V _ W _ he
    exact Subtype.ext (mul_left_cancel₀ hm.ne_zero (congrArg Subtype.val he))
  · intro F hf
    have h := (mem_filter.mp hf).2
    obtain ⟨hm',he,hd⟩ := compactBrun_quotient F.property.1 hm h
    refine ⟨⟨F.val /ₘ Q,hm',?_⟩,mem_univ _,Subtype.ext he⟩
    have hi := F.property.2
    omega
  · intros
    rfl

set_option maxHeartbeats 4000000 in
theorem compactBrun_square_second_moment (n : ℕ) {P : K[X]}
    (hm : P.Monic) (hp : Irreducible P) :
    (∑ F : MonicDegK K n, if P^2 ∣ F.val then compactBrunTau F.val^2 else 0) ≤
      9 * ((n+1:ℕ):ℝ)^3 * (qK K:ℝ)^n * (compactBrunNorm P)^2 := by
  by_cases hd : (P^2).natDegree ≤ n
  · rw [compactBrun_square_sum_eq n (hm.pow 2) hd (fun G => compactBrunTau G^2)]
    have hdom (V : MonicDegK K (n-(P^2).natDegree)) :
        compactBrunTau (P^2*V.val)^2 ≤ 9 * (compactBrunTau V.val)^2 := by
      have h := pow_le_pow_left₀ (by positivity : 0 ≤ compactBrunTau (P^2*V.val))
        (show compactBrunTau (P^2*V.val) ≤ 3*(compactBrunTau V.val) by
          exact_mod_cast divisor_card_prime_square_mul_le hm hp V.property.1) 2
      nlinarith only [h]
    calc
      _ ≤ ∑ V : MonicDegK K (n-(P^2).natDegree), 9 * compactBrunTau V.val^2 :=
        sum_le_sum fun V _ => hdom V
      _ ≤ 9 * (((n-(P^2).natDegree+1:ℕ):ℝ)^3 * (qK K:ℝ)^(n-(P^2).natDegree)) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (Part48e.divisor_second_moment (K := K)
          (n-(P^2).natDegree)) (by norm_num)
      _ ≤ _ := by
        have hq : (0:ℝ) < qK K := by exact_mod_cast Fintype.card_pos
        have hrate : (qK K:ℝ)^(n-(P^2).natDegree) =
            (qK K:ℝ)^n * (compactBrunNorm P)^2 := by
          rw [compactBrunNorm,one_div_pow, ← pow_mul, mul_comm P.natDegree 2, mul_one_div]
          rw [← natDegree_pow P 2]
          apply (eq_div_iff (by positivity)).mpr
          rw [← pow_add, Nat.sub_add_cancel hd]
        rw [hrate]
        have hk : ((n-(P^2).natDegree+1:ℕ):ℝ)^3 ≤ ((n+1:ℕ):ℝ)^3 :=
          pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show n-(P^2).natDegree+1 ≤ n+1 by omega)) _
        calc
          _ ≤ 9 * (((n+1:ℕ):ℝ)^3 * ((qK K:ℝ)^n * (compactBrunNorm P)^2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk (by positivity)) (by norm_num)
          _ = _ := by ring
  · have hz : ∀ F : MonicDegK K n, ¬ P^2 ∣ F.val := by
      intro F hF
      exact hd ((natDegree_le_of_dvd hF F.property.1.ne_zero).trans_eq F.property.2)
    simp only [hz,ite_false,sum_const_zero]
    positivity

set_option maxHeartbeats 4000000 in
theorem compactBrun_bad_second_moment (n : ℕ) {I : Finset K[X]}
    (hI : ∀ P ∈ I, P.Monic ∧ Irreducible P) :
    (∑ F : MonicDegK K n, if compactBrunGood I F.val then 0 else compactBrunTau F.val^2) ≤
      9 * ((n+1:ℕ):ℝ)^3 * (qK K:ℝ)^n * (∑ P ∈ I,(compactBrunNorm P)^2) := by
  calc
    _ ≤ ∑ F : MonicDegK K n, ∑ P ∈ I, if P^2 ∣ F.val then compactBrunTau F.val^2 else 0 := by
      apply sum_le_sum
      intro F _
      by_cases hg : compactBrunGood I F.val
      · rw [ite_eq_left hg]
        exact sum_nonneg (fun P _ => by split_ifs <;> positivity)
      · rw [ite_eq_right hg]
        unfold compactBrunGood at hg
        push Not at hg
        obtain ⟨P,hP,hd⟩ := hg
        have hz (Q : K[X]) (_ : Q ∈ I) :
            0 ≤ (if Q^2 ∣ F.val then compactBrunTau F.val^2 else (0:ℝ)) := by
          split_ifs <;> positivity
        exact (show (compactBrunTau F.val)^2 =
          (if P^2 ∣ F.val then compactBrunTau F.val^2 else (0:ℝ)) from
          (ite_eq_left hd).symm).le.trans (single_le_sum hz hP)
    _ ≤ _ := by
      rw [sum_comm,mul_sum]
      exact sum_le_sum (fun P hp => compactBrun_square_second_moment n (hI P hp).1 (hI P hp).2)

set_option maxHeartbeats 4000000 in
theorem compactBrun_bad_cross [CharP K 2] {n : ℕ} {h : K[X]} (hd : h.degree < n)
    {I : Finset K[X]} (hI : ∀ P ∈ I, P.Monic ∧ Irreducible P) :
    (∑ F : MonicDegK K n, if compactBrunGood I F.val ∧ compactBrunGood I (F.val+h)
      then 0 else compactBrunTau F.val * compactBrunTau (F.val+h)) ≤
      6 * ((n+1:ℕ):ℝ)^3 * (qK K:ℝ)^n * Real.sqrt (∑ P ∈ I,(compactBrunNorm P)^2) := by
  let a (F : K[X]) : ℝ := if compactBrunGood I F then 0 else compactBrunTau F
  let b (F : K[X]) : ℝ := compactBrunTau F
  let M : ℝ := ((n+1:ℕ):ℝ)^3 * (qK K:ℝ)^n
  let W : ℝ := ∑ P ∈ I,(compactBrunNorm P)^2
  have hW : 0 ≤ W := sum_nonneg fun _ _ => sq_nonneg _
  have hM : 0 ≤ M := by positivity
  have hA : (∑ F : MonicDegK K n, (a F.val)^2) ≤ 9*M*W := by
    have h := compactBrun_bad_second_moment n hI
    rw [mul_assoc 9] at h
    refine le_trans (le_of_eq (sum_congr rfl ?_)) h
    intro F _
    unfold a
    split_ifs <;> simp
  have hB : (∑ F : MonicDegK K n,(b (F.val+h))^2) ≤ M := by
    have hs : (∑ F : MonicDegK K n,(b (F.val+h))^2) = ∑ F : MonicDegK K n,(b F.val)^2 := by
      apply Fintype.sum_equiv (monicMovingShift hd)
      intro F
      rfl
    rw [hs]
    exact Part48e.divisor_second_moment n
  have hleft : (∑ F : MonicDegK K n, a F.val * b (F.val+h)) ≤ 3*M*Real.sqrt W := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (MonicDegK K n))
      (fun F => a F.val) (fun F => b (F.val+h))
    have hb' : (∑ F : MonicDegK K n,a F.val*b (F.val+h))^2 ≤ (3*M*Real.sqrt W)^2 :=
      hcs.trans <| (mul_le_mul hA hB (sum_nonneg fun _ _ => sq_nonneg _)
        (by positivity : 0 ≤ 9*M*W)).trans_eq (by
          rw [mul_pow,Real.sq_sqrt hW]
          ring)
    have he := Real.sqrt_le_sqrt hb'
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity : 0 ≤ 3*M*Real.sqrt W)] at he
    exact (le_abs_self _).trans he
  have hright : (∑ F : MonicDegK K n, b F.val * a (F.val+h)) ≤ 3*M*Real.sqrt W := by
    refine (le_of_eq ?_).trans hleft
    apply Fintype.sum_equiv (monicMovingShift hd)
    intro F
    change b F.val * a (F.val+h) = a (F.val+h) * b ((F.val+h)+h)
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero,mul_comm]
  calc
    _ ≤ ∑ F : MonicDegK K n, (a F.val * b (F.val+h) + b F.val * a (F.val+h)) := by
      apply sum_le_sum
      intro F _
      by_cases hF : compactBrunGood I F.val <;> by_cases hG : compactBrunGood I (F.val+h)
      · simp [a,b,hF,hG]
      · simp [a,b,hF,hG]
      · simp [a,b,hF,hG]
      · simp only [a,b,hF,hG,false_and,ite_false]
        exact le_add_of_nonneg_right (by positivity)
    _ ≤ _ := by
      rw [sum_add_distrib]
      exact (add_le_add hleft hright).trans_eq (by unfold M W; ring)

set_option maxHeartbeats 4000000 in
private theorem compactBrun_row_envelopes {I : Finset K[X]} {F : K[X]} {n R i e : ℕ}
    (hI : ∀ P ∈ I, P.Monic ∧ Irreducible P) (hF : F.Monic) (hn : F.natDegree ≤ n) :
    let C := compactBrunTau F * (compactBrunEnvelope n R)^2
    |compactBrunPlain i F| ≤ C ∧ |compactBrunShort I R i F| ≤ C ∧
      |compactBrunDouble I R i F| ≤ C ∧ |compactBrunDown I R i e F| ≤ C ∧
      |compactBrunUp I R i e F| ≤ C := by
  intro C
  let H := compactBrunEnvelope n R
  have h1 : 1 ≤ H := compactBrunEnvelope_one_le n R
  have h0 : 0 ≤ H := (by norm_num : (0:ℝ) ≤ 1).trans h1
  have h2 : H ≤ H^2 := by simpa only [pow_two,one_mul] using mul_le_mul_of_nonneg_right h1 h0
  have hτ : 0 ≤ compactBrunTau F := by positivity
  have hO : ∀ G : K[X], G.Monic → G.natDegree ≤ n → |(1:ℝ)| ≤ 1 :=
    fun _ _ _ => by norm_num
  have hm (G : K[X]) (_ : G.Monic) (_ : G.natDegree ≤ n) : |compactBrunMu G| ≤ 1 := by
    exact_mod_cast abs_muK_le_one G
  have hU (G : K[X]) (hg : G.Monic) (hGn : G.natDegree ≤ n) :
      |compactBrunU I R G| ≤ H := compactBrunU_abs_envelope hI hg hGn
  have hBoth (G : K[X]) (hg : G.Monic) (hd : G.natDegree ≤ n) :
      |compactBrunMu G * compactBrunU I R G| ≤ H := by
    rw [abs_mul, ← one_mul (a := H)]
    exact mul_le_mul (hm G hg hd) (hU G hg hd) (abs_nonneg _) (by norm_num)
  have hDown (G : K[X]) (hg : G.Monic) (hd : G.natDegree ≤ n) :
      |compactBrunMu G * compactBrunTagsOn I R e (fun _ => 1) G| ≤ H := by
    rw [abs_mul, ← one_mul (a := H)]
    have ht : |compactBrunTagsOn I R e (fun _ => 1) G| ≤ H := by
      simpa only [mul_one] using
        compactBrunTagsOn_abs_envelope (e := e) hI hg hd (fun _ => 1) (by norm_num) hO
    exact mul_le_mul (hm G hg hd) ht (abs_nonneg _) (by norm_num)
  have hUp (G : K[X]) (hg : G.Monic) (hd : G.natDegree ≤ n) :
      |compactBrunTagsOn I R e (compactBrunU I R) G| ≤ H^2 := by
    simpa only [pow_two] using
      compactBrunTagsOn_abs_envelope hI hg hd (compactBrunU I R) h0 hU
  refine ⟨?_,?_,?_,?_,?_⟩
  · refine (compactBrunRow_envelope hF hn _ _ (by norm_num) (by norm_num) hO hm).trans ?_
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (h1.trans h2) hτ
  · refine (compactBrunRow_envelope hF hn _ _ h0 (by norm_num) hU hm).trans ?_
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h2 hτ
  · simpa only [C,pow_two] using compactBrunRow_envelope (i := i) hF hn
      (compactBrunU I R) (fun G => compactBrunMu G * compactBrunU I R G) h0 h0 hU hBoth
  · refine (compactBrunRow_envelope hF hn _ _ (by norm_num) h0 hO hDown).trans ?_
    simpa only [one_mul] using mul_le_mul_of_nonneg_left h2 hτ
  · simpa only [mul_one] using compactBrunRow_envelope hF hn
      (compactBrunTagsOn I R e (compactBrunU I R)) compactBrunMu (sq_nonneg H) (by norm_num) hUp hm

set_option maxHeartbeats 4000000 in
theorem compactBrunCorrection_abs_le {I : Finset K[X]} {n R z i j : ℕ} {F G : K[X]}
    (hI : ∀ P ∈ I, P.Monic ∧ Irreducible P)
    (hF : F.Monic) (hG : G.Monic) (hf : F.natDegree ≤ n) (hg : G.natDegree ≤ n) :
    |compactBrunCorrection I R z i j F G| ≤
      if compactBrunGood I F ∧ compactBrunGood I G then 0 else
        ((4:ℝ)*((R*z+1:ℕ):ℝ)+2) * (compactBrunEnvelope n R)^4 *
          (compactBrunTau F * compactBrunTau G) := by
  let H := compactBrunEnvelope n R
  let A := compactBrunTau F * H^2
  let B := compactBrunTau G * H^2
  have h (x y : ℝ) (hx : |x| ≤ A) (hy : |y| ≤ B) : |x*y| ≤ A*B := by
    rw [abs_mul]
    exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  have hFr (e : ℕ) := compactBrun_row_envelopes (R := R) (i := i) (e := e) hI hF hf
  have hGr (e : ℕ) := compactBrun_row_envelopes (R := R) (i := j) (e := e) hI hG hg
  unfold compactBrunCorrection
  split_ifs with hgood
  · norm_num
  · have hplain := h _ _ (hFr 0).1 (hGr 0).1
    have hdouble := h _ _ (hFr 0).2.2.1 (hGr 0).2.2.1
    have hfour : |compactBrunFourAt I R z i j F G| ≤ ((R*z+1:ℕ):ℝ)*(4*(A*B)) := by
      unfold compactBrunFourAt
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _ ∈ range (R*z+1), 4*(A*B) := by
          apply sum_le_sum
          intro e _
          obtain ⟨_,hFs,hFb,hFd,hFu⟩ := hFr e
          obtain ⟨hGp,hGs,_,hGd,hGu⟩ := hGr e
          have hb1 := h _ _ hFd hGp
          have hb2 := h _ _ hFs hGd
          have hb3 := h _ _ hFu hGs
          have hb4 := h _ _ hFb hGu
          exact ((abs_add_le _ _).trans (add_le_add
            ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hb1 hb2)) hb3))
            hb4)).trans_eq (by ring)
        _ = _ := by simp
    rw [sub_eq_add_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    refine (add_le_add ((abs_add_le _ _).trans (add_le_add hplain hfour)) hdouble).trans_eq ?_
    unfold A B H
    ring

set_option maxHeartbeats 4000000 in
theorem compactBrunActualCorrection_le [CharP K 2] {n : ℕ} {h : K[X]}
    (hd : h.degree < n) {I : Finset K[X]} (hI : ∀ P ∈ I, P.Monic ∧ Irreducible P)
    (R z i j : ℕ) :
    |∑ F : MonicDegK K n, if IsCoprime h F.val then
      compactBrunCorrection I R z i j F.val (F.val+h) else 0| ≤
    (((4:ℝ)*((R*z+1:ℕ):ℝ)+2) * (compactBrunEnvelope n R)^4) *
      (6 * ((n+1:ℕ):ℝ)^3 * (qK K:ℝ)^n * Real.sqrt (∑ P ∈ I,(compactBrunNorm P)^2)) := by
  let C := ((4:ℝ)*((R*z+1:ℕ):ℝ)+2) * (compactBrunEnvelope n R)^4
  have hC : 0 ≤ C := by positivity
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left (compactBrun_bad_cross hd hI) hC)
  rw [mul_sum]
  apply sum_le_sum
  intro F _
  have hF := F.property
  have hG : (F.val+h).Monic ∧ (F.val+h).natDegree = n := (monicMovingShift hd F).property
  have H := compactBrunCorrection_abs_le (R := R) (z := z) (i := i) (j := j)
    hI hF.1 hG.1 hF.2.le hG.2.le
  by_cases hc : IsCoprime h F.val
  · rw [ite_eq_left hc]
    simpa only [mul_ite,mul_zero,C] using H
  · rw [ite_eq_right hc,abs_zero]
    exact mul_nonneg hC (by split_ifs <;> positivity)

set_option maxHeartbeats 4000000 in
theorem compactBrunBand_sqrt_mass [CharP K 2] {n u z : ℕ}
    (hn : 1 ≤ n) (hz : z ≤ n) :
    Real.sqrt (∑ P ∈ compactBrunBand K (30*u^4) z,(compactBrunNorm P)^2) ≤
      ((n+1:ℕ):ℝ) / (2:ℝ)^(15*u^4) := by
  let I := compactBrunBand K (30*u^4) z
  have hq : (2:ℝ) ≤ qK K := qK_cast_ge_two (K := K)
  have h0 : (1:ℝ) < qK K := by linarith
  have hIsub : I ⊆ smoothPrimesK K n := by
    intro P hP
    obtain ⟨hp,hirr,_,hdeg⟩ := mem_compactBrunBand.mp hP
    exact mem_smoothPrimesK_iff.mpr ⟨hp,hirr,hdeg.trans hz⟩
  have hmass := compactBrun_band_mass I hn hIsub
  have hP (P : K[X]) (hp : P ∈ I) :
      compactBrunNorm P ≤ 1 / (2:ℝ)^(30*u^4) := by
    unfold compactBrunNorm
    apply one_div_le_one_div_of_le (by positivity)
    exact (pow_le_pow_left₀ (by norm_num) hq _).trans
      (pow_le_pow_right₀ h0.le (mem_compactBrunBand.mp hp).2.2.1)
  have hsingle : ∑ P ∈ I,(compactBrunNorm P)^2 ≤
      (Real.log n + 1) / (2:ℝ)^(30*u^4) := by
    calc
      _ ≤ ∑ P ∈ I, compactBrunNorm P * (1 / (2:ℝ)^(30*u^4)) := by
        apply sum_le_sum
        intro P hp
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left (hP P hp) (by unfold compactBrunNorm; positivity)
      _ ≤ _ := by
        rw [← sum_mul,mul_one_div]
        exact div_le_div_of_nonneg_right hmass (by positivity)
  have hN : (1:ℝ) ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  have hlog : Real.log n + 1 ≤ ((n+1:ℕ):ℝ)^2 := by
    have h : Real.log n ≤ (n:ℝ)-1 := Real.log_le_sub_one_of_pos (by positivity)
    have hs : ((n+1:ℕ):ℝ) ≤ ((n+1:ℕ):ℝ)^2 := by
      simpa only [pow_two,one_mul] using mul_le_mul_of_nonneg_right hN (by positivity)
    exact (show Real.log n+1 ≤ ((n+1:ℕ):ℝ) by push_cast; linarith).trans hs
  calc
    _ ≤ Real.sqrt (((n+1:ℕ):ℝ)^2 / (2:ℝ)^(30*u^4)) :=
      Real.sqrt_le_sqrt (hsingle.trans (div_le_div_of_nonneg_right hlog (by positivity)))
    _ = _ := by rw [← show ((2:ℝ)^(15*u^4))^2 = (2:ℝ)^(30*u^4) by rw [← pow_mul]; congr 1; omega,
        ← div_pow,Real.sqrt_sq (by positivity)]

set_option maxHeartbeats 4000000 in
theorem compactBrunActualCorrection_scaled [CharP K 2] {n u i j : ℕ} {h : K[X]}
    (hd : h.degree < n) (hn : 1 ≤ n) (hu : 22 ≤ u) (hn2 : n ≤ 2^u) (hbudget : 30*u^7 ≤ n) :
    ((n+1:ℕ):ℝ)^4 * |∑ F : MonicDegK K n, if IsCoprime h F.val then
      compactBrunCorrection (compactBrunBand K (30*u^4) (n/u^3)) (24*u) (n/u^3)
        i j F.val (F.val+h) else 0| / (qK K:ℝ)^n ≤ 36 / (2:ℝ)^u := by
  let R := 24*u
  let z := n/u^3
  let I := compactBrunBand K (30*u^4) z
  let N : ℝ := ((n+1:ℕ):ℝ)
  let Q : ℝ := (qK K:ℝ)^n
  let C := ((4:ℝ)*((R*z+1:ℕ):ℝ)+2) * (compactBrunEnvelope n R)^4
  let S := Real.sqrt (∑ P ∈ I,(compactBrunNorm P)^2)
  have hz : z ≤ n := Nat.div_le_self ..
  have hR : R ≤ n := by
    have hu' : u ≤ u^7 := le_self_pow₀ (by omega : 1 ≤ u) (by decide)
    dsimp only [R]
    omega
  have hN : (1:ℝ) ≤ N := by dsimp [N]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  have hQ : 0 < Q := by dsimp [Q]; exact pow_pos (by exact_mod_cast Fintype.card_pos) n
  have hC : 0 ≤ C := by positivity
  have hRt : ((R*z+1:ℕ):ℝ) ≤ N^2 := by
    dsimp [N]
    exact_mod_cast (show R*z+1 ≤ (n+1)^2 from by
      have h1 := Nat.mul_le_mul hR hz
      nlinarith)
  have hEnv : compactBrunEnvelope n R ≤ N^(R+1) := by
    unfold compactBrunEnvelope N
    push_cast
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hR) (by positivity)
  have hone : 1 ≤ N^2 := one_le_pow₀ hN
  have hEnv0 : 0 ≤ compactBrunEnvelope n R := by unfold compactBrunEnvelope; positivity
  have hC' : C ≤ 6*N^2*(N^(R+1))^4 := by
    apply mul_le_mul (by linarith) (pow_le_pow_left₀ hEnv0 hEnv _)
      (by positivity) (by positivity)
  have hS : S ≤ N / (2:ℝ)^(15*u^4) := compactBrunBand_sqrt_mass hn hz
  have hI (P : K[X]) (hP : P ∈ I) : P.Monic ∧ Irreducible P :=
    ⟨(mem_compactBrunBand.mp hP).1,(mem_compactBrunBand.mp hP).2.1⟩
  have herr := compactBrunActualCorrection_le hd hI R z i j
  let t := 4+2+(R+1)*4+3+1
  have hN2 : N ≤ (2:ℝ)^(u+1) := by
    dsimp [N]
    have hlt : n+1 ≤ 2^(u+1) := by
      rw [pow_succ]
      have hp : 0 < 2^u := by positivity
      omega
    exact_mod_cast hlt
  have ht : t ≤ 110*u := by dsimp [t,R]; omega
  have ht' : (u+1)*t+u ≤ 15*u^4 := by
    have hu2 : 16 ≤ u^2 := Nat.pow_le_pow_left (by omega : 4 ≤ u) 2
    have hlin : u ≤ u^2 := le_self_pow₀ (by omega : 1 ≤ u) (by decide)
    have hU : (u+1)*t ≤ 220*u^2 := by
      exact (Nat.mul_le_mul (by omega : u+1 ≤ 2*u) ht).trans_eq (by ring)
    calc
      _ ≤ 221*u^2 := by omega
      _ ≤ (15*u^2)*u^2 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  calc
    _ ≤ (N^4 * (C * (6*N^3*Q*S))) / Q := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left herr (by positivity)) hQ.le
    _ = N^4 * C * (6*N^3*S) := by field_simp
    _ ≤ N^4 * (6*N^2*(N^(R+1))^4) * (6*N^3*(N/(2:ℝ)^(15*u^4))) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hC' (by positivity))
        (mul_le_mul_of_nonneg_left hS (by positivity)) (by positivity) (by positivity)
    _ = 36 * N^t / (2:ℝ)^(15*u^4) := by
      unfold t
      simp only [pow_add,pow_mul,pow_one]
      ring
    _ ≤ 36 * ((2:ℝ)^(u+1))^t / (2:ℝ)^(15*u^4) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hN2 _) (by norm_num)) (by positivity)
    _ ≤ _ := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      simp only [← pow_mul,mul_assoc,← pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) ht') (by norm_num)

set_option maxHeartbeats 4000000 in
def compactBrunActualCorrection (n u i j : ℕ) (h : K[X]) : ℝ :=
  ∑ F : MonicDegK K n, if IsCoprime h F.val then
    compactBrunCorrection (compactBrunBand K (30*u^4) (n/u^3)) (24*u) (n/u^3)
      i j F.val (F.val+h) else 0

set_option maxHeartbeats 4000000 in
theorem compactBrunActualCorrection_uniform [CharP K 2] {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ h : K[X], h.degree < n →
      ∀ T ⊆ ((range (n+1)) ×ˢ (range (n+1))),
        (n:ℝ)^2 * (∑ p ∈ T, |compactBrunActualCorrection n (Nat.clog 2 n)
          p.1 p.2 h / (qK K:ℝ)^n|) < ε := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ) < 1)).comp compactBrun_clog_atTop
  have ht' := ht.const_mul 36
  rw [mul_zero] at ht'
  filter_upwards [compactBrun_clog_budget, ht'.eventually (gt_mem_nhds hε)] with n H hsmall
  intro h hd T hT
  obtain ⟨hn,hu,hn2,hbud⟩ := H
  let u := Nat.clog 2 n
  let N := ((n+1:ℕ):ℝ)
  let q := (qK K:ℝ)^n
  have hN : 0 < N := by dsimp [N]; positivity
  have hq : 0 < q := pow_pos (by exact_mod_cast Fintype.card_pos) n
  have hsmall' : 36 / (2:ℝ)^u < ε := by simpa only [Function.comp_apply, one_div_pow,mul_one_div] using hsmall
  have hcard : (T.card:ℝ) ≤ N^2 := by
    dsimp only [N]
    exact_mod_cast (show T.card ≤ (n+1)^2 from (card_le_card hT).trans_eq (by simp [pow_two]))
  have hpoint (p : ℕ × ℕ) :
      |compactBrunActualCorrection n u p.1 p.2 h / q| ≤
        36 / ((2:ℝ)^u*N^4) := by
    have hs := compactBrunActualCorrection_scaled (i := p.1) (j := p.2) hd hn hu hn2 hbud
    rw [abs_div,abs_of_pos hq]
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ = (2:ℝ)^u * (N^4 * |compactBrunActualCorrection n u p.1 p.2 h| / q) := by ring
      _ ≤ (2:ℝ)^u * (36 / (2:ℝ)^u) := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = 36 := by field_simp
  have hsum : (∑ p ∈ T, |compactBrunActualCorrection n u p.1 p.2 h / q|) ≤
      N^2 * (36 / ((2:ℝ)^u*N^4)) := by
    calc
      _ ≤ ∑ _ ∈ T, 36 / ((2:ℝ)^u*N^4) := sum_le_sum fun p _ => hpoint p
      _ ≤ _ := by rw [sum_const,nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hcard (by positivity)
  have hnle : (n:ℝ)^2 ≤ N^2 := by
    apply pow_le_pow_left₀ (by positivity)
    dsimp [N]
    exact_mod_cast Nat.le_succ n
  calc
    _ ≤ N^2 * (∑ p ∈ T, |compactBrunActualCorrection n u p.1 p.2 h / q|) :=
      mul_le_mul_of_nonneg_right hnle (sum_nonneg fun _ _ => abs_nonneg _)
    _ ≤ N^2 * (N^2 * (36 / ((2:ℝ)^u*N^4))) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 36 / (2:ℝ)^u := by field_simp
    _ < ε := hsmall'

end
end SuperPolyChar2.Part63

end Part63CompactBrunExceptional

-- Adapted for this bundle from SuperPolyChar2.Part63S86CaseOnePrincipal. See entry for licenses and changes.
section Part63S86CaseOnePrincipal
namespace SuperPolyChar2.Part63.S86.CaseOne
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open SuperPolyChar2.Part63.S86CaseTwo
open SuperPolyChar2.Part52BinMoments SuperPolyChar2.Part52JointBinBound
open SuperPolyChar2.Part52BinnedEventPolynomial SuperPolyChar2.Part52JointEventPolynomial
open SuperPolyChar2.Part52InputBins SuperPolyChar2.Part52LocalDensity
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K]

open SuperPolyChar2.Part33a SuperPolyChar2.Part36b1a SuperPolyChar2.Part36b1b
open SuperPolyChar2.Part46l5 SuperPolyChar2.Part47e
open SuperPolyChar2.Part63.EulerRelative

set_option maxHeartbeats 4000000 in
def ν (P : K[X]) : ℝ := (size P - 1)⁻¹
set_option maxHeartbeats 4000000 in
def charge (P : K[X]) : ℝ := size P / (size P - 1)
set_option maxHeartbeats 4000000 in
def lowProb (D : K[X]) (u : K[X] → ℝ) (P : K[X]) : ℝ :=
  (1-retained D u P) * ν P
set_option maxHeartbeats 4000000 in
def binModel (D : K[X]) (z : ℕ) (u : K[X] → ℝ) : ℝ :=
  modelPoly (primeBand K 1 z) (binCoeff (range (z+1)) (inputBin K z) (depth 1))
    (lowProb D u)

variable [CharP K 2]
noncomputable local instance localFinite58x1 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i
noncomputable local instance localFinite58x2 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


set_option maxHeartbeats 4000000 in
theorem size_two {P : K[X]} (hi : Irreducible P) : 2 ≤ size P := by
  have hq : 2 ≤ (qK K:ℝ) := qK_cast_ge_two
  exact hq.trans ((le_of_eq (pow_one _).symm).trans (pow_le_pow_right₀
    (show 1 ≤ (qK K:ℝ) by linarith) hi.natDegree_pos))

set_option maxHeartbeats 4000000 in
theorem size_four {P : K[X]} (hd : 2 ≤ P.natDegree) : 4 ≤ size P := by
  have hq : 2 ≤ (qK K:ℝ) := qK_cast_ge_two
  calc
    4 = (2:ℝ)^2 := by norm_num
    _ ≤ (qK K:ℝ)^2 := pow_le_pow_left₀ (by norm_num) hq _
    _ ≤ _ := pow_le_pow_right₀ (by linarith) hd

set_option maxHeartbeats 4000000 in
theorem unit_ratio_prime {P : K[X]} (hm : P.Monic) (hi : Irreducible P)
    {e : ℕ} (he : 0 < e) :
    size (P^e) / (residueUnitCount (P^e) : ℝ) = charge P := by
  have hq := qK_cast_pos (K := K)
  have he' : P.natDegree ≤ e * P.natDegree := Nat.le_mul_of_pos_left _ he
  have monot := Nat.pow_le_pow_right (n:=qK K) Fintype.card_pos
    (show e * P.natDegree - P.natDegree ≤ e * P.natDegree by omega)
  have ha : (qK K:ℝ)^(e*P.natDegree) =
      (qK K:ℝ)^(e*P.natDegree-P.natDegree) * size P := by
    rw [size,←pow_add,Nat.sub_add_cancel he']
  have hb := pow_pos hq (e*P.natDegree-P.natDegree)
  rw [Part48e.totient_prime_power hm hi he, Nat.cast_sub monot, Nat.cast_pow,
    Nat.cast_pow,show size (P^e) = (qK K:ℝ)^(e*P.natDegree) by rw [size,hm.natDegree_pow],
    ha,charge]
  rw [show ∀ a b : ℝ, a*b-a=a*(b-1) by intros;ring,mul_div_mul_left _ _ hb.ne']

set_option maxHeartbeats 4000000 in
theorem unit_ratio_prod (D : Finset K[X]) (e : K[X] → ℕ)
    (h : ∀ P ∈ D, P.Monic ∧ Irreducible P ∧ 0 < e P) :
    size (∏ P ∈ D,P^e P) / (residueUnitCount (∏ P ∈ D,P^e P) : ℝ) =
      ∏ P ∈ D, charge P := by
  induction D using Finset.induction_on with
  | empty =>
    simp only [prod_empty, size, natDegree_one, pow_zero]
    rw [residueUnitCount, filter_true_of_mem (fun _ _ => isCoprime_one_right), card_univ,
      card_degreeLTK, natDegree_one, pow_zero]
    norm_num
  | @insert P D hP ih =>
    obtain ⟨pm, pi, pe⟩ := h P (mem_insert_self ..)
    have old Q (hQ : Q ∈ D) := h Q (mem_insert_of_mem hQ)
    have cop : IsCoprime (P ^ e P) (∏ Q ∈ D, Q ^ e Q) :=
      IsCoprime.prod_right (fun Q hQ => IsCoprime.pow_right
        (IsCoprime.pow_left (pi.coprime_iff_not_dvd.mpr (by
          intro dv
          exact hP ((monic_prime_dvd_prime_eq pm (old Q hQ).1 pi.prime
            (old Q hQ).2.1.prime dv) ▸ hQ)))))
    have hm := monic_prod_of_monic D (fun Q => Q ^ e Q)
      (fun Q hQ => (old Q hQ).1.pow _)
    rw [prod_insert hP, prod_insert hP, residue_unit_mul (pm.pow _) hm cop,Nat.cast_mul,
      size,(pm.pow _).natDegree_mul hm,pow_add,mul_div_mul_comm]
    exact congrArg₂ (· * ·) (unit_ratio_prime pm pi pe) (ih old)

set_option maxHeartbeats 4000000 in
theorem unit_ratio {U : K[X]} (hum : U.Monic) :
    size U / (residueUnitCount U : ℝ) = ∏ P ∈ irredSuppK U, charge P := by
  have h := unit_ratio_prod (irredSuppK U) (multK U) (fun _ hp =>
    ⟨monic_of_mem_irredSuppK hp, irreducible_of_mem_irredSuppK hp,
      multK_pos_of_mem_irredSuppK hp⟩)
  rwa [← monic_eq_prod_irredSuppK hum] at h

set_option maxHeartbeats 4000000 in
theorem residue_squarefree (S : Finset K[X]) (hs : ∀ P ∈ S, P.Monic ∧ Irreducible P) :
    (residueUnitCount (tagPoly S) : ℝ)⁻¹ = ∏ P ∈ S, ν P := by
  have hm : ∀ P∈ S, P.Monic := fun P hp => (hs P hp).1
  have e := unit_ratio_prod S (fun _ => 1) (fun P hp => ⟨hm P hp,(hs P hp).2,Nat.one_pos⟩)
  simp only [pow_one] at e
  have ee : size (tagPoly S) = ∏ P∈ S, size P := by
    simp only [size, tagPoly,natDegree_prod_of_monic S (fun P => P) hm,prod_pow_eq_pow_sum]
  have pos : 0 < size (tagPoly S) := pow_pos qK_cast_pos _
  apply mul_left_cancel₀ pos.ne'
  rw [← div_eq_mul_inv]
  exact e.trans (by rw [ee,←prod_mul_distrib]; simp only [charge,ν,div_eq_mul_inv])

set_option maxHeartbeats 4000000 in
theorem principal_exact (h U : K[X]) (n z : ℕ) (u : K[X] → ℝ) :
    (∑ M ∈ moduli (h*U) n z u, upperCoeff (h*U) z u M * density U M) =
      (∑ T ∈ highSets (h*U) n z, tagWeight T * ∏ P ∈ T, ν P) * binModel (h*U) z u := by
  have low : binModel (h*U) z u =
      ∑ S∈ lowSets (h*U) z u, lowCoeff (h*U) z u S * ∏ P∈ S, ν P :=
    (lowModel (h*U) z u ν).symm
  rw [moduli,sum_image (pair_inj (h*U) n z u),pairs,sum_product,low,sum_mul]
  apply sum_congr rfl
  intro T ht
  rw [mul_sum]
  apply sum_congr rfl
  intro S hs
  have hp : (T,S) ∈ pairs (h*U) n z u := mem_product.mpr ⟨ht,hs⟩
  have hc : IsCoprime U (tagged (T,S)) :=
    (modulus_spec (mem_image_of_mem tagged hp)).2.1.of_isCoprime_of_dvd_left (dvd_mul_left ..)
  have et : (residueUnitCount (tagged (T,S)) : ℝ)⁻¹ =
      (∏ P∈ T,ν P) * ∏ P∈ S,ν P := by
    rw [← prod_union (pair_spec hp).2.2.2]
    exact residue_squarefree _ (pair_spec hp).1
  rw [density,ite_eq_left hc,coeff_tag hp,et,mul_mul_mul_comm]

end
end SuperPolyChar2.Part63.S86.CaseOne

end Part63S86CaseOnePrincipal

-- Adapted for this bundle from SuperPolyChar2.Part63S86CaseOneModel. See entry for licenses and changes.
section Part63S86CaseOneModel
namespace SuperPolyChar2.Part63.S86.CaseOne
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open SuperPolyChar2.Part63.S86CaseTwo
open SuperPolyChar2.Part52BinMoments SuperPolyChar2.Part52JointBinBound
open SuperPolyChar2.Part52BinnedEventPolynomial SuperPolyChar2.Part52JointEventPolynomial
open SuperPolyChar2.Part52InputBins SuperPolyChar2.Part52LocalDensity
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K]

open SuperPolyChar2.Part63.EulerRelative
open SuperPolyChar2.Part52ActualJointModel
variable [CharP K 2]

set_option maxHeartbeats 4000000 in
theorem nu_upper {P : K[X]} (hi : Irreducible P) : 0 ≤ ν P ∧ ν P ≤ 2/size P := by
  have hh := size_two hi
  have h1 : 0 < size P - 1 := by linarith
  have hp : 0 < size P := by linarith
  rw [ν, ← one_div]
  exact ⟨by positivity, (div_le_div_iff₀ h1 hp).mpr (by linarith)⟩

set_option maxHeartbeats 4000000 in
theorem prob_bounds (D : K[X]) {u : K[X] → ℝ} (hu : ∀ P, 0 ≤ u P) (P : K[X]) :
    0 ≤ lowProb D u P ∧ lowProb D u P ≤ 2*localProb P ∧ lowProb D u P ≤ 1/2 := by
  by_cases hd : 2 ≤ P.natDegree
  · have h4 := size_four hd
    have hq : 0 < size P := by linarith
    have hq1 : 0 < size P - 1 := by linarith
    have hl : 0 ≤ ν P := by unfold ν; positivity
    have he : lowProb D u P ≤ ν P := mul_le_of_le_one_left hl
      (sub_le_self _ (retained_range D hu P).1)
    refine ⟨mul_nonneg (sub_nonneg.mpr (retained_range D hu P).2) hl, he.trans ?_, he.trans ?_⟩
    · rw [localProb, inv_pow, ← div_eq_mul_inv,ν,←one_div]
      exact (div_le_div_iff₀ hq1 hq).mpr (by linarith)
    · rw [ν, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  · have e : lowProb D u P = 0 := by simp [lowProb, retained, hd]
    rw [e]
    unfold localProb
    exact ⟨le_rfl,by positivity,by norm_num⟩

set_option maxHeartbeats 4000000 in
theorem binModel_upper (D : K[X]) (z : ℕ) {u : K[X] → ℝ} (hu : ∀ P,0 ≤ u P) :
    binModel D z u ≤ (∏ P∈ primeBand K 2 z, (1-lowProb D u P)) * (1+rate 4 1) := by
  let p := lowProb D u
  let J := range (z+1)
  let B := inputBin K z
  have dj (i : ℕ) (_ : i∈ J) (j : ℕ) (_ : j∈ J) (hne : i≠j) :
      Disjoint (B i) (B j) := bins_disjoint K z hne
  have mass (j : ℕ) (_ : j∈ J) : (∑ P ∈ B j, p P) ≤ 4 := by
    calc
      _ ≤ ∑ P ∈ B j,2*localProb P := sum_le_sum fun P _ => (prob_bounds D hu P).2.1
      _ ≤ _ := by
        rw [←mul_sum]
        exact (mul_le_mul_of_nonneg_left (input_mass (K:=K) z j) (by norm_num : (0:ℝ) ≤ 2)).trans
          (by norm_num)
  have mc : binModel D z u = modelUpper J B p 1 := by
    let C := letI : DecidableEq K[X] := Classical.decEq _; J.biUnion B
    have ce : C = primeBand K 1 z := by
      rw [←bins_partition]
      ext P
      simp only [C,J,B,mem_biUnion]
    have H := modelCoeff J B dj p 1
    change modelPoly C _ p = _ at H
    rw [ce] at H
    exact H
  rw [mc]
  apply (upper_le J B p 1 (by norm_num : (0:ℝ)≤4)
    (fun P => (prob_bounds D hu P).1) (fun _ _ P _ => (prob_bounds D hu P).2.2) mass).trans_eq
  have e : J.biUnion B = primeBand K 1 z := bins_partition K z
  rw [←prod_biUnion dj,e,←band_two,prod_filter]
  congr 1
  apply prod_congr rfl
  intro P _
  by_cases hd : 2 ≤ P.natDegree
  · rw [ite_eq_left hd]
  · simp [p,lowProb,retained,hd]

set_option maxHeartbeats 4000000 in
def tagCost : ℝ := 2 * 2^202

set_option maxHeartbeats 4000000 in
theorem high_upper (D : K[X]) {n z : ℕ} (hz : z ≤ n) :
    (∑ T ∈ highSets D n z, tagWeight T * ∏ P ∈ T, ν P) ≤
      (2:ℝ)^(qK K+99) * (Real.exp tagCost * (((n:ℝ)+1)/((z:ℝ)+1))^tagCost) := by
  let V (T : Finset K[X]) := tagCost^T.card * ∏ P∈ T, 1/size P
  have tc : 0 ≤ tagCost := by unfold tagCost; positivity
  have sub : highSets D n z ⊆ (primeBand K (z+1) n).powerset :=
    fun _ ht => (mem_filter.mp (mem_filter.mp ht).1).1
  apply le_trans _ (mul_le_mul_of_nonneg_left (packed_tag_euler (K:=K) hz tc) (by positivity))
  have h : (∑ T ∈ highSets D n z,V T) ≤ ∑ T ∈ (primeBand K (z+1) n).powerset,V T :=
    sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by unfold V size; positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro T ht
  have hu (P) (hp : P ∈ T) := nu_upper (tagMembers (mem_filter.mp ht).1 P hp).2
  have e : (∏ P ∈ T, ν P) ≤ ∏ P ∈ T, (2:ℝ)*(1/size P) :=
    prod_le_prod₀ (fun P hp => (hu P hp).1) (fun P hp =>
      (hu P hp).2.trans_eq (by ring))
  apply (mul_le_mul_of_nonneg_left e (tagWeight_nonneg T)).trans_eq
  rw [prod_mul_distrib,prod_const]
  unfold tagWeight V tagCost
  rw [mul_pow]
  ring

set_option maxHeartbeats 4000000 in
theorem high_nonneg (D : K[X]) (n z : ℕ) :
    0 ≤ ∑ T ∈ highSets D n z, tagWeight T * ∏ P ∈ T, ν P :=
  sum_nonneg (fun T ht => mul_nonneg (tagWeight_nonneg T)
    (prod_nonneg (fun P hp => (nu_upper (tagMembers (mem_filter.mp ht).1 P hp).2).1)))

end
end SuperPolyChar2.Part63.S86.CaseOne

end Part63S86CaseOneModel

-- Adapted for this bundle from SuperPolyChar2.Part63S86CaseOneLocal. See entry for licenses and changes.
section Part63S86CaseOneLocal
namespace SuperPolyChar2.Part63.S86.CaseOne
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open SuperPolyChar2.Part63.S86CaseTwo
open SuperPolyChar2.Part52BinMoments SuperPolyChar2.Part52JointBinBound
open SuperPolyChar2.Part52BinnedEventPolynomial SuperPolyChar2.Part52JointEventPolynomial
open SuperPolyChar2.Part52InputBins SuperPolyChar2.Part52LocalDensity
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K]

open SuperPolyChar2.Part63.EulerRelative
open SuperPolyChar2.Part47e
variable [CharP K 2]

set_option maxHeartbeats 4000000 in
def exception (D P : K[X]) : ℝ := if P∣D then charge P else 1

set_option maxHeartbeats 4000000 in
theorem charge_ge_one {P : K[X]} (hi : Irreducible P) : 1 ≤ charge P := by
  have hs := size_two hi
  rw [charge, le_div_iff₀ (by linarith : 0 < size P - 1)]
  linarith

set_option maxHeartbeats 4000000 in
theorem exception_ge_one (D : K[X]) {P : K[X]} (hi : Irreducible P) :
    1 ≤ exception D P := by
  unfold exception; split
  · exact charge_ge_one hi
  · exact le_rfl

set_option maxHeartbeats 4000000 in
theorem shift_charge {h : K[X]} (h0 : h ≠ 0) (hadm : qK K = 2 → X*(X+1) ∣ h)
    (z : ℕ) :
    (∏ P∈ primeBand K 2 z, exception h P) ≤ 9 * movingSingular h := by
  let S := (primeBand K 2 z).filter (fun P => P ∣ h)
  have hp (P) (hp : P ∈ S) : P.Monic ∧ Irreducible P :=
    ⟨(band_spec (mem_filter.mp hp).1).1,(band_spec (mem_filter.mp hp).1).2.1⟩
  apply le_trans _ (finite_sigma_le_actual h0 hadm hp)
  simp only [exception, ← prod_filter]
  exact le_of_eq (prod_congr rfl (fun P hp => by simp [charge,sigma,(mem_filter.mp hp).2]))

set_option maxHeartbeats 4000000 in
theorem ratio_ge_one {U : K[X]} (hu : U.Monic) :
    1 ≤ size U / (residueUnitCount U : ℝ) := by
  rw [unit_ratio hu]
  rw [←prod_empty (f := fun P : K[X] => charge P)]
  exact prod_le_prod_of_subset_of_one_le₀ (empty_subset _)
    (fun _ h => False.elim (notMem_empty _ h))
    (fun _ hp _ => charge_ge_one (irreducible_of_mem_irredSuppK hp))

set_option maxHeartbeats 4000000 in
theorem cofactor_charge {U : K[X]} (hu : U.Monic) (z : ℕ) :
    (∏ P∈ primeBand K 2 z, exception U P) ≤ (size U / (residueUnitCount U : ℝ))^2 := by
  have he : (primeBand K 2 z).filter (fun P => P∣U) ⊆ irredSuppK U := by
    intro P hp
    obtain ⟨hp,hd⟩ := mem_filter.mp hp
    obtain ⟨hm,hi,_⟩ := band_spec hp
    exact (mem_irredSuppK_iff hu.ne_zero).mpr ⟨hm,hi,hd⟩
  apply le_trans _ (le_self_pow₀ (ratio_ge_one hu) (by decide : (2:ℕ) ≠ 0))
  rw [unit_ratio hu]
  simp only [exception, ← prod_filter]
  apply prod_le_prod_of_subset_of_one_le₀ he
  · intro P hp
    exact zero_le_one.trans (charge_ge_one (irreducible_of_mem_irredSuppK (he hp)))
  · intro P hp _
    exact charge_ge_one (irreducible_of_mem_irredSuppK hp)

set_option maxHeartbeats 4000000 in
theorem base_nonneg {P : K[X]} (hi : Irreducible P) : 0 ≤ 1 - 1/size P := by
  have hs := size_two hi
  exact sub_nonneg.mpr ((div_le_iff₀ (by linarith : 0 < size P)).mpr (by linarith))

set_option maxHeartbeats 4000000 in
theorem base_hit {P : K[X]} (hi : Irreducible P) : (1 - 1/size P)*charge P = 1 := by
  have hs := size_two hi
  have hq : 0 < size P := by linarith
  have hh : 0 < size P - 1 := by linarith
  rw [charge]
  field_simp

set_option maxHeartbeats 4000000 in
theorem low_local {P : K[X]} (hi : Irreducible P) (hd : 2 ≤ P.natDegree)
    (h U : K[X]) {u : K[X] → ℝ} (hu1 : u P ≤ 1)
    {a : ℝ} (ha : 0 ≤ a) (hlin : u P ≤ a * P.natDegree) :
    1-lowProb (h*U) u P ≤
      (1-1/size P)*exception h P*exception U P*Real.exp (bump h (2*a) P) := by
  have hs := size_two hi
  have hq : 0 < size P := by linarith
  have hn : 0 < size P - 1 := by linarith
  have eb : 1 ≤ Real.exp (bump h (2*a) P) :=
    Real.one_le_exp (bump_nonneg h P (by positivity))
  by_cases hh : P ∣ h
  · have dv : P ∣ h*U := dvd_mul_of_dvd_left hh _
    have eh : exception h P = charge P := ite_eq_left hh
    rw [eh,base_hit hi,one_mul]
    have eq : lowProb (h*U) u P = 0 := by simp [lowProb,retained,dv]
    rw [eq,sub_zero]
    exact one_le_mul_of_one_le_of_one_le (exception_ge_one U hi) eb
  by_cases hU : P ∣ U
  · have dv : P ∣ h*U := dvd_mul_of_dvd_right hU _
    have eh : exception h P = 1 := ite_eq_right hh
    have eu : exception U P = charge P := ite_eq_left hU
    rw [eh,eu,mul_one,base_hit hi,one_mul]
    have eq : lowProb (h*U) u P = 0 := by simp [lowProb,retained,dv]
    rwa [eq,sub_zero]
  have hdv : ¬ P ∣ h*U := fun h => (hi.prime.dvd_or_dvd h).elim hh hU
  have he : lowProb (h*U) u P = (1-u P) / (size P-1) := by
    simp [lowProb,retained,hd,hdv,ν,min_eq_right hu1,div_eq_mul_inv]
  have he' : exception h P = 1 := ite_eq_right hh
  have eu : exception U P = 1 := ite_eq_right hU
  rw [he,he',eu,mul_one,mul_one]
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (base_nonneg hi))
  have hd' := div_le_div_of_nonneg_left (sub_nonneg.mpr hu1) hn (sub_le_self _ zero_le_one)
  apply (sub_le_sub_left hd' 1).trans
  rw [bump,ite_eq_right hh]
  have hn' : 0 ≤ a * P.natDegree := by positivity
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right hlin hq.le,
    mul_nonneg (sub_nonneg.mpr hs) hn']

set_option maxHeartbeats 4000000 in
theorem low_main {h U : K[X]} (h0 : h ≠ 0) (hadm : qK K = 2 → X*(X+1) ∣ h)
    (hum : U.Monic) {z : ℕ} {u : K[X] → ℝ} (hu : ∀ P, 0 ≤ u P)
    (hu1 : ∀ P ∈ primeBand K 2 z, u P ≤ 1)
    {a : ℝ} (ha : 0 ≤ a) (hlin : ∀ P ∈ primeBand K 2 z, u P ≤ a * P.natDegree)
    (budget : 2*a*z ≤ 1) :
    binModel (h*U) z u ≤
      (2*Real.exp 4 / ((z:ℝ)+1)) * (9*movingSingular h) *
      (size U / (residueUnitCount U:ℝ))^2 * Real.exp 1 * (1+rate 4 1) := by
  let S := primeBand K 2 z
  have hi (P) (hp : P ∈ S) := (band_spec hp).2.1
  have e0 (D : K[X]) : 0 ≤ ∏ P∈ S, exception D P :=
    prod_nonneg fun P hp => zero_le_one.trans (exception_ge_one D (hi P hp))
  have s0 := zero_le_one.trans (show (1:ℝ) ≤ 9*movingSingular h by
    linarith [movingSingular_ge_ninth hadm])
  apply (binModel_upper (h*U) z hu).trans
  apply mul_le_mul_of_nonneg_right _ (by unfold rate; dsimp; positivity)
  have hupper (P) (hp : P ∈ S) := low_local (hi P hp) (band_spec hp).2.2.1 h U
    (hu1 P hp) ha (hlin P hp)
  apply (prod_le_prod₀ (fun P _ => sub_nonneg.mpr
    ((prob_bounds (h*U) hu P).2.2.trans (by norm_num))) hupper).trans
  rw [prod_mul_distrib,prod_mul_distrib,prod_mul_distrib,←Real.exp_sum]
  refine mul_le_mul ?_ (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le ?_
  · refine mul_le_mul ?_ (cofactor_charge hum z) (e0 U) (mul_nonneg (by positivity) s0)
    exact mul_le_mul (degreeTwo_mertens z) (shift_charge h0 hadm z) (e0 h) (by positivity)
  · exact (sum_bump_le h (by positivity : 0 ≤ 2*a) (fun _ hp => (band_spec hp).1)
      hi (fun _ hp => (band_spec hp).2.2.2)).trans budget
  · exact mul_nonneg (mul_nonneg (by positivity) s0) (sq_nonneg _)

end
end SuperPolyChar2.Part63.S86.CaseOne

end Part63S86CaseOneLocal

-- Adapted for this bundle from SuperPolyChar2.Part63S86CaseOneFrequency. See entry for licenses and changes.
section Part63S86CaseOneFrequency
namespace SuperPolyChar2.Part63.S86.CaseOne
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open SuperPolyChar2.Part63.S86CaseTwo
open SuperPolyChar2.Part52BinMoments SuperPolyChar2.Part52JointBinBound
open SuperPolyChar2.Part52BinnedEventPolynomial SuperPolyChar2.Part52JointEventPolynomial
open SuperPolyChar2.Part52InputBins SuperPolyChar2.Part52LocalDensity
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K]

open SuperPolyChar2.Part63.EulerRelative
open SuperPolyChar2.Part47e
variable [CharP K 2]

set_option maxHeartbeats 4000000 in
def phase (n : ℕ) (t : ℝ) (P : K[X]) := freqWeight n t P.natDegree

set_option maxHeartbeats 4000000 in
def principalCost (K : Type*) [Field K] [Fintype K] : ℝ :=
  ((2:ℝ)^(qK K+99)*Real.exp (YExp:ℝ)) * (2*Real.exp 4) *
    9 * Real.exp 1 * (1+rate 4 1) * 1000 * 2000^YExp

set_option maxHeartbeats 4000000 in
def ratio (U : K[X]) : ℝ := size U / (residueUnitCount U:ℝ)

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem principalCost_nonneg (K : Type*) [Field K] [Fintype K] :
    0 ≤ principalCost K := by unfold principalCost rate; positivity

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem phase_low {n : ℕ} (hn : 0 < n) (t : ℝ) (P : K[X])
    (hp : P ∈ primeBand K 2 (freqCut n t)) : phase n t P ≤ 1 :=
  (freqWeight_small (by positivity : 0 < (n:ℝ)) (t:=t) (band_spec hp).2.2.2).trans (by norm_num)

set_option maxHeartbeats 4000000 in
theorem phase_principal {h U : K[X]} (h0 : h ≠ 0) (hadm : qK K = 2 → X*(X+1) ∣ h)
    (hum : U.Monic) {n : ℕ} (hn : 0 < n) (t : ℝ) :
    let z := freqCut n t
    let u := phase (K:=K) n t
    (n:ℝ) * (∑ M∈ moduli (h*U) n z u, upperCoeff (h*U) z u M * density U M) ≤
      principalCost K * movingSingular h * (ratio U)^2 * (1+|t|)^(YExp+1) := by
  intro z u
  let A := (8:ℝ)*|t|/n
  let L := (z:ℝ)+1
  let Q := 1+|t|
  let σ := movingSingular h
  let C := (2:ℝ)^(qK K+99) * Real.exp (YExp:ℝ)
  let E := 2 * Real.exp 4 * (9*σ) * (ratio U)^2 * Real.exp 1 * (1+rate 4 1)
  have hL : 0 < L := by unfold L; positivity
  have hQ : 0 < Q := by unfold Q; positivity
  have hσ : 0 ≤ σ := (by norm_num : (0:ℝ) ≤ 1/9).trans (movingSingular_ge_ninth hadm)
  have hc : 0 ≤ C := by unfold C; positivity
  have he : 0 ≤ E := by unfold E rate; positivity
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hf := (le_div_iff₀ (by positivity : 0<(1000:ℝ)*(1+|t|))).mp
    (freqCut_fit (x:=n) (t:=t) (by positivity))
  have hz : 1000*z ≤ n := by
    have H := freqCut_degrees (δ:=1) (by norm_num) le_rfl n t t
    unfold z
    omega
  have hb : 2*A*z ≤ 1 := by
    unfold A z
    field_simp
    nlinarith only [hf, abs_nonneg t, show (0:ℝ)≤ freqCut n t by positivity,
      mul_nonneg (abs_nonneg t) (show (0:ℝ)≤ freqCut n t by positivity)]
  have hlin (P : K[X]) (_ : P ∈ primeBand K 2 z) : u P ≤ A*P.natDegree :=
    (freqWeight_le_linear (by positivity : 0 < (n:ℝ)) t P.natDegree).trans_eq
      (by unfold A; ring)
  have hlow : binModel (h*U) z u ≤ E/L := by
    apply (low_main h0 hadm hum (fun _ => freqWeight_nonneg _ _ _)
      (phase_low hn t) (by unfold A; positivity) hlin hb).trans_eq
    unfold E L ratio σ
    ring
  have hhigh : (∑ T ∈ highSets (h*U) n z, tagWeight T * ∏ P∈ T,ν P) ≤
      C * (((n:ℝ)+1)/L)^YExp := by
    have ay : (YExp:ℝ) = tagCost := by
      simp only [YExp,tagCost,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    unfold C L
    rw [mul_assoc,←Real.rpow_natCast (((n:ℝ)+1)/((z:ℝ)+1)) YExp, ay]
    exact high_upper _ (by omega)
  have hY : (n:ℝ)/L ≤ 1000*Q := by
    rw [div_le_iff₀ hL]
    have H := (div_lt_iff₀ (by positivity : (0:ℝ)<1000*(1+|t|))).mp (freqCut_next n t)
    unfold Q L z
    linarith only [H]
  have cutY : ((n:ℝ)+1)/L ≤ 2000*Q := by
    have H := mul_le_mul_of_nonneg_left hY (show (0:ℝ)≤2 by norm_num)
    rw [←mul_div_assoc] at H
    exact (div_le_div_of_nonneg_right (by linarith only [hn']) hL.le).trans
      (H.trans_eq (by ring))
  have h' := mul_le_mul hY (pow_le_pow_left₀ (by positivity) cutY YExp)
    (by positivity) (by positivity)
  rw [principal_exact]
  apply (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left hlow (high_nonneg (h*U) n z)).trans
      (mul_le_mul_of_nonneg_right hhigh (div_nonneg he hL.le))) (Nat.cast_nonneg n)).trans
  calc
    _ = C*E * ((n:ℝ)/L * (((n:ℝ)+1)/L)^YExp) := by ring
    _ ≤ C*E * (1000*Q * (2000*Q)^YExp) :=
      mul_le_mul_of_nonneg_left h' (mul_nonneg hc he)
    _ = _ := by
      rw [mul_pow,pow_succ (1+|t|)]
      unfold C E σ Q principalCost
      ring

end
end SuperPolyChar2.Part63.S86.CaseOne

end Part63S86CaseOneFrequency

-- Adapted for this bundle from SuperPolyChar2.Part64BrunReindex. See entry for licenses and changes.
section Part64BrunReindex
namespace SuperPolyChar2.Part64
open Polynomial Finset Filter Part63 GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A Part36b1b
open scoped Classical Topology
noncomputable section
noncomputable local instance localFinite58x3 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


variable {K : Type*} [Field K] [Fintype K]
  {n d e u y z k : ℕ} {H : K[X]} {I : Finset K[X]}

set_option maxHeartbeats 4000000 in
abbrev goldbachGatedBracket (n : ℕ) (H : K[X]) (A B : K[X] → ℝ) : ℝ :=
  movingGatedBracket (n-1) H A B

set_option maxHeartbeats 4000000 in
def goldbachCofactorCell (n : ℕ) (H : K[X]) (d e : ℕ) : ℝ :=
  goldbachGatedBracket n H (movingMuRow (n-1-d)) (movingMuRow (n-e))

omit [Fintype K] in
set_option maxHeartbeats 4000000 in
theorem brun_short_complement (hn : 1 ≤ n) (hm : H.Monic) (hH : H.natDegree=n) :
    ∀ F : MonicDegK K (n-1), (F.val+H).Monic ∧ (F.val+H).natDegree=n := by
  intro F
  have hd : F.val.degree < H.degree := by
    rw [degree_eq_natDegree F.property.1.ne_zero,degree_eq_natDegree hm.ne_zero,F.property.2,hH]
    exact (WithBot.coe_lt_coe (α:=ℕ)).mpr (by omega : n-1 < n)
  refine ⟨by rw [add_comm]; exact hm.add_of_left hd,?_⟩
  rw [add_comm,natDegree_add_eq_left_of_degree_lt hd,hH]

set_option maxHeartbeats 4000000 in
theorem goldbach_cofactor_plain (hn : 1 ≤ n) (hm : H.Monic) (hH : H.natDegree=n)
    (hd : d ≤ n-1) (he : e ≤ n) :
    goldbachCofactorCell n H d e =
      goldbachGatedBracket n H (compactBrunPlain d) (compactBrunPlain e) := by
  unfold goldbachCofactorCell goldbachGatedBracket movingGatedBracket
  refine sum_congr rfl fun F _ => ?_
  obtain ⟨hgm,hgd⟩ := brun_short_complement hn hm hH F
  rw [compactBrunRow_mu F.property.1 F.property.2 hd,compactBrunRow_mu hgm hgd he]

set_option maxHeartbeats 4000000 in
def goldbachBrunFour (n d e u y z : ℕ) (H : K[X]) : ℝ :=
  let I := compactBrunBand K y z
  ∑ k ∈ range (24*u*z+1),
    (goldbachGatedBracket n H (compactBrunDown I (24*u) d k) (compactBrunPlain e) +
     goldbachGatedBracket n H (compactBrunShort I (24*u) d) (compactBrunDown I (24*u) e k) +
     goldbachGatedBracket n H (compactBrunUp I (24*u) d k) (compactBrunShort I (24*u) e) +
     goldbachGatedBracket n H (compactBrunDouble I (24*u) d) (compactBrunUp I (24*u) e k))

set_option maxHeartbeats 4000000 in
def goldbachBrunRestoration (n d e u y z : ℕ) (H : K[X]) : ℝ :=
  ∑ F : MonicDegK K (n-1), if IsCoprime H F.val then
    compactBrunCorrection (compactBrunBand K y z) (24*u) z d e F.val (F.val+H) else 0

set_option maxHeartbeats 4000000 in
private theorem gb_brun_ite_sum {ι : Type*} (S : Finset ι) (p : Prop) [Decidable p]
    (a : ι → ℝ) : (if p then ∑ x ∈ S,a x else 0) = ∑ x ∈ S, if p then a x else 0 := by
  by_cases hp : p <;> simp [hp]

set_option maxHeartbeats 4000000 in
theorem goldbachBrunFour_eq (n d e u y z : ℕ) (H : K[X]) :
    goldbachBrunFour n d e u y z H =
      ∑ F : MonicDegK K (n-1), if IsCoprime H F.val then
        compactBrunFourAt (compactBrunBand K y z) (24*u) z d e F.val (F.val+H) else 0 := by
  unfold goldbachBrunFour compactBrunFourAt goldbachGatedBracket movingGatedBracket
  simp only [gb_brun_ite_sum,sum_comm (s := (univ : Finset (MonicDegK K (n-1))))]
  apply sum_congr rfl
  intro k _
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun F _ => ?_
  by_cases h : IsCoprime H F.val <;> simp only [h,ite_true,ite_false,add_zero]

set_option maxHeartbeats 4000000 in
theorem goldbach_brun_reindex (hn : 1 ≤ n) (hm : H.Monic) (hH : H.natDegree=n)
    (hd : d ≤ n-1) (he : e ≤ n) (hfit : 24*u*z ≤ min d e) :
    goldbachCofactorCell n H d e =
      compactBrunFifth (n-1) d e u y z H -
        goldbachBrunFour n d e u y z H + goldbachBrunRestoration n d e u y z H := by
  let I := compactBrunBand K y z
  rw [goldbach_cofactor_plain hn hm hH hd he,compactBrun_fifth_eq_bracket,goldbachBrunFour_eq,
    goldbachBrunRestoration]
  simp only [goldbachGatedBracket,movingGatedBracket,←sum_sub_distrib,←sum_add_distrib]
  refine sum_congr rfl fun F _ => ?_
  obtain ⟨hg,_⟩ := brun_short_complement hn hm hH F
  have hI (P : K[X]) (hp : P ∈ I) : P.Monic ∧ Irreducible P ∧ P.natDegree ≤ z := by
    obtain ⟨hm,hi,_,hz⟩ := mem_compactBrunBand.mp hp
    exact ⟨hm,hi,hz⟩
  by_cases hc : IsCoprime H F.val
  · simp only [hc,ite_true]
    exact compactBrun_pointwise hI F.property.1 hg
      ((le_min_iff.mp hfit).1) ((le_min_iff.mp hfit).2)
  · simp [hc]

set_option maxHeartbeats 4000000 in
def goldbachThinSeam (δ : ℝ) (n : ℕ) : Finset (ℕ × ℕ) :=
  ((range n) ×ˢ (range (n+1))).filter fun p =>
    n ≤ 10*p.1 ∧ n ≤ 10*p.2 ∧
    (p.1:ℝ) ≤ (1/2-δ)*((n-1:ℕ):ℝ) ∧ (p.2:ℝ) ≤ (1/2-δ)*(n:ℝ) ∧
    p.1 ≤ p.2 + 6*(Nat.clog 2 n)^4 ∧ p.2 ≤ p.1 + 6*(Nat.clog 2 n)^4

end
end SuperPolyChar2.Part64

end Part64BrunReindex

-- Adapted for this bundle from SuperPolyChar2.Part64BrunAxisOne. See entry for licenses and changes.
section Part64BrunAxisOne
namespace SuperPolyChar2.Part64
open Polynomial Finset Filter Part63 Part36b1b GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open scoped Classical
noncomputable section
noncomputable local instance localFinite58x4 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i

variable {K : Type*} [Field K] [Fintype K] {n d e : ℕ} {H : K[X]}

set_option maxHeartbeats 4000000 in
private theorem gb_brun_axisOne_reindex (hd : d ≤ n-1)
    (f : K[X] → K[X] → ℂ) (D : MonicDegK K d) :
    (∑ F : MonicDegK K (n-1), if D.val ∣ F.val then f (F.val /ₘ D.val) F.val else 0) =
      ∑ A : MonicDegK K (n-1-d), f A.val (D.val*A.val) := by
  rw [←sum_filter]
  symm
  apply sum_bij (fun A _ => (⟨D.val*A.val,D.property.1.mul A.property.1,
    by rw [D.property.1.natDegree_mul A.property.1,D.property.2,A.property.2]; omega⟩ :
      MonicDegK K (n-1)))
  · intro A _
    exact mem_filter.mpr ⟨mem_univ _,dvd_mul_right ..⟩
  · intro A _ B _ hAB
    exact Subtype.ext (mul_left_cancel₀ D.property.1.ne_zero (congrArg Subtype.val hAB))
  · intro F hF
    obtain ⟨hm,hq,hdeg⟩ := compactBrun_quotient F.property.1 D.property.1 (mem_filter.mp hF).2
    rw [D.property.2,F.property.2] at hdeg
    exact ⟨⟨_,hm,by omega⟩,mem_univ _,Subtype.ext hq⟩
  · intro A _
    dsimp only
    rw [mul_divByMonic_cancel_left _ D.property.1]

set_option maxHeartbeats 4000000 in
theorem goldbach_brun_axisOne (hd : d ≤ n-1) (α β γ κ : K[X] → ℝ) :
    ((goldbachGatedBracket n H (compactBrunRow d β α)
      (compactBrunRow e γ (fun B => compactBrunMu B*κ B))) : ℂ) =
      axisOneSourceSum n H d e (fun A => (α A:ℂ)) (fun D => (β D:ℂ))
        (fun M B => (γ M:ℂ)*(κ B:ℂ)) := by
  let w := compactBrunRow e γ (fun B => compactBrunMu B*κ B)
  let g (D A F : K[X]) : ℂ :=
    ((if IsCoprime H F then β D*α A*w (F+H) else 0 : ℝ) : ℂ)
  have key (F : MonicDegK K (n-1)) :
      ((if IsCoprime H F.val then compactBrunRow d β α F.val*w (F.val+H) else 0 : ℝ) : ℂ) =
      ∑ D : MonicDegK K d, if D.val∣F.val then g D.val (F.val /ₘ D.val) F.val else 0 := by
    rw [compactBrunRow_univ d]
    by_cases hc : IsCoprime H F.val
    · rw [ite_eq_left hc,sum_mul,Complex.ofReal_sum]
      refine sum_congr rfl fun D _ => ?_
      by_cases hh : D.val∣F.val <;> simp [hc,hh,g]
    · simp [hc,g]
  rw [goldbachGatedBracket,movingGatedBracket,Complex.ofReal_sum,axisOneSourceSum]
  change (∑ F : MonicDegK K (n-1), ((if IsCoprime H F.val then
    compactBrunRow d β α F.val * w (F.val+H) else 0 : ℝ) : ℂ)) = _
  simp_rw [key]
  rw [sum_comm]
  refine sum_congr rfl fun D _ => ?_
  rw [gb_brun_axisOne_reindex hd (g D.val) D]
  refine sum_congr rfl fun A _ => ?_
  have hh (M : K[X]) (hM : M ∈ compactBrunDivs e (D.val*A.val+H)) :
      IsCoprime H (D.val*A.val) ↔ (IsCoprime D.val M ∧ IsCoprime (D.val*M) H) ∧
        IsCoprime H A.val := by
    simpa only [mul_divByMonic_cancel_left _ D.property.1] using
      compactBrun_crt_gate (D.property.1.mul A.property.1) D.property.1 (dvd_mul_right ..)
        (mem_compactBrunDivs.mp hM).2.2
  rw [sum_filter]
  by_cases hA : IsCoprime H (D.val*A.val)
  · simp only [g,hA,ite_true,w,compactBrunRow,mul_sum,Complex.ofReal_sum]
    refine sum_congr rfl fun M hM => ?_
    have hs := (hh M hM).mp hA
    rw [ite_eq_left hs.1,ite_eq_left hs.2]
    simp only [Complex.ofReal_mul,compactBrunMu,Complex.ofReal_intCast]
    ring
  · simp only [g,hA,ite_false,Complex.ofReal_zero]
    symm
    apply sum_eq_zero
    intro M hM
    by_cases hp : IsCoprime D.val M ∧ IsCoprime (D.val*M) H
    · rw [ite_eq_left hp,ite_eq_right (fun hb => hA ((hh M hM).mpr ⟨hp,hb⟩))]
    · exact ite_eq_right hp

end
end SuperPolyChar2.Part64

end Part64BrunAxisOne

-- Adapted for this bundle from SuperPolyChar2.Part64BrunSmooth. See entry for licenses and changes.
section Part64BrunSmooth
namespace SuperPolyChar2.Part64
open Polynomial Finset Filter Part63 GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open scoped Classical Topology
noncomputable section
noncomputable local instance localFinite58x5 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i

variable {K : Type*} [Field K] [Fintype K]

set_option maxHeartbeats 4000000 in
private theorem goldbach_brun_ite_sum {ι : Type*} (S : Finset ι) (p : Prop) [Decidable p]
    (a : ι → ℝ) : (if p then ∑ x ∈ S,a x else 0) = ∑ x ∈ S, if p then a x else 0 := by
  by_cases hp : p <;> simp [hp]

set_option maxHeartbeats 4000000 in
theorem goldbach_cofactor_expansion (n : ℕ) (H : K[X]) (a b : ℕ → ℝ) :
    goldbachGatedBracket n H (movingSmoothCofactor (n-1) a) (movingSmoothCofactor n b) =
      ∑ d ∈ range (n-1+1), ∑ e ∈ range (n+1), a d*b e*goldbachCofactorCell n H d e := by
  unfold goldbachCofactorCell goldbachGatedBracket movingGatedBracket movingSmoothCofactor
  simp only [sum_mul,mul_sum,goldbach_brun_ite_sum]
  rw [sum_comm (s:=(univ : Finset (MonicDegK K (n-1)))) (t:=range (n+1))]
  simp_rw [sum_comm (s:=(univ : Finset (MonicDegK K (n-1)))) (t:=range (n-1+1))]
  rw [sum_comm (s:=range (n+1)) (t:=range (n-1+1))]
  refine sum_congr rfl fun d _ => sum_congr rfl fun e _ => sum_congr rfl fun F _ => ?_
  by_cases h : IsCoprime H F.val
  · simp only [h,ite_true]
    ring
  · simp [h]

set_option maxHeartbeats 4000000 in
def goldbachSmoothCofactorBox (x : ℝ) (n : ℕ) (H : K[X]) : ℝ :=
  goldbachGatedBracket n H (movingSmoothCofactor (n-1) (s86SmoothDegreeWeight x (n-1)))
    (movingSmoothCofactor n (s86SmoothDegreeWeight x n))

set_option maxHeartbeats 4000000 in
def GoldbachSignedBoxLimit (K : Type*) [Field K] [Fintype K] [CharP K 2] : Prop :=
  ∀ x : ℝ, 20000 < x → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∀ H : K[X], Admissible n H → |goldbachSmoothCofactorBox x n H| / scale n H < ε

set_option maxHeartbeats 4000000 in
theorem goldbach_smooth_cofactor_cells (x : ℝ) (n : ℕ) (H : K[X]) :
    goldbachSmoothCofactorBox x n H =
      ∑ d ∈ range (n-1+1), ∑ e ∈ range (n+1),
        s86SmoothDegreeWeight x (n-1) d * s86SmoothDegreeWeight x n e *
          goldbachCofactorCell n H d e :=
  goldbach_cofactor_expansion n H _ _

set_option maxHeartbeats 4000000 in
def goldbachActiveBox (δ : ℝ) (n : ℕ) : Finset (ℕ × ℕ) :=
  ((range n) ×ˢ (range (n+1))).filter fun p =>
    (p.1:ℝ) ≤ (1/2-δ)*((n-1:ℕ):ℝ) ∧ (p.2:ℝ) ≤ (1/2-δ)*(n:ℝ)

set_option maxHeartbeats 4000000 in
def goldbachBoxOne (δ : ℝ) (n : ℕ) : Finset (ℕ × ℕ) :=
  (goldbachActiveBox δ n).filter fun p => p.2 + 6*(Nat.clog 2 n)^4 ≤ p.1

set_option maxHeartbeats 4000000 in
def goldbachBoxTwo (δ : ℝ) (n : ℕ) : Finset (ℕ × ℕ) :=
  (goldbachActiveBox δ n \ goldbachBoxOne δ n).filter fun p => p.1 + 6*(Nat.clog 2 n)^4 ≤ p.2

set_option maxHeartbeats 4000000 in
def goldbachBoxMiddle (δ : ℝ) (n : ℕ) : Finset (ℕ × ℕ) :=
  (goldbachActiveBox δ n \ goldbachBoxOne δ n) \ goldbachBoxTwo δ n

set_option maxHeartbeats 4000000 in
def goldbachBoxThin (δ : ℝ) (n : ℕ) : Finset (ℕ × ℕ) :=
  goldbachBoxMiddle δ n ∩ goldbachThinSeam δ n

set_option maxHeartbeats 4000000 in
def goldbachBoxLow (δ : ℝ) (n : ℕ) : Finset (ℕ × ℕ) :=
  goldbachBoxMiddle δ n \ goldbachThinSeam δ n

set_option maxHeartbeats 4000000 in
def goldbachBoxPiece [CharP K 2] (x : ℝ) (n : ℕ) (H : K[X]) (S : Finset (ℕ × ℕ)) : ℝ :=
  (∑ p ∈ S, s86SmoothDegreeWeight x (n-1) p.1 *
    s86SmoothDegreeWeight x n p.2 * goldbachCofactorCell n H p.1 p.2) / scale n H

set_option maxHeartbeats 4000000 in
theorem goldbach_boxOne_mem {δ : ℝ} {n : ℕ} {p : ℕ × ℕ} (hp : p ∈ goldbachBoxOne δ n) :
    (p.1:ℝ) ≤ (1/2-δ)*((n-1:ℕ):ℝ) ∧ p.2+6*(Nat.clog 2 n)^4 ≤ p.1 :=
  ⟨(mem_filter.mp (mem_filter.mp hp).1).2.1,(mem_filter.mp hp).2⟩

set_option maxHeartbeats 4000000 in
theorem goldbach_boxTwo_mem {δ : ℝ} {n : ℕ} {p : ℕ × ℕ} (hp : p ∈ goldbachBoxTwo δ n) :
    (p.2:ℝ) ≤ (1/2-δ)*(n:ℝ) ∧ p.1+6*(Nat.clog 2 n)^4 ≤ p.2 :=
  ⟨(mem_filter.mp (Finset.mem_sdiff.mp (mem_filter.mp hp).1).1).2.2,(mem_filter.mp hp).2⟩

set_option maxHeartbeats 4000000 in
theorem goldbach_boxLow_mem {δ : ℝ} {n : ℕ} (hn : 600*(Nat.clog 2 n)^4 ≤ n)
    {p : ℕ × ℕ} (hp : p ∈ goldbachBoxLow δ n) : 100*p.1 ≤ 11*n ∧ 100*p.2 ≤ 11*n := by
  obtain ⟨hmid,hthin⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hrem,hout₂⟩ := Finset.mem_sdiff.mp hmid
  obtain ⟨hb,hout₁⟩ := Finset.mem_sdiff.mp hrem
  obtain ⟨hidx,ha,hb'⟩ := mem_filter.mp hb
  have hleft : p.1 < p.2+6*(Nat.clog 2 n)^4 :=
    lt_of_not_ge fun h => hout₁ (mem_filter.mpr ⟨hb,h⟩)
  have hright : p.2 < p.1+6*(Nat.clog 2 n)^4 :=
    lt_of_not_ge fun h => hout₂ (mem_filter.mpr ⟨hrem,h⟩)
  have hlow : 10*p.1 < n ∨ 10*p.2 < n := by
    by_contra! hc
    exact hthin (mem_filter.mpr ⟨hidx,hc.1,hc.2,ha,hb',hleft.le,hright.le⟩)
  omega

set_option maxHeartbeats 4000000 in
theorem goldbach_low_width_eventually :
    ∀ᶠ n : ℕ in atTop, 600*(Nat.clog 2 n)^4 ≤ n := by
  filter_upwards [eventually_ge_atTop 1,
    (compactBrun_clog_div 4).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/600))] with n hn h
  have ht := (div_lt_iff₀ (by positivity : (0:ℝ) < n)).mp h
  exact_mod_cast (show (600:ℝ)*(Nat.clog 2 n:ℝ)^4 ≤ n by linarith)

set_option maxHeartbeats 4000000 in
private theorem goldbach_brun_vanish {x : ℝ} {m i : ℕ} (hx : 0 < x) (hm : 0 < m)
    (hi : ¬(i:ℝ) ≤ (1/2-1/x)*(m:ℝ)) : s86SmoothDegreeWeight x m i = 0 := by
  apply s86SmoothDegreeWeight_zero_of_near
  rw [← le_div_iff₀ hx]
  have hi' : 1/2-1/x < (i:ℝ)/m :=
    (lt_div_iff₀ (by positivity)).mpr (lt_of_not_ge hi)
  linarith

set_option maxHeartbeats 4000000 in
theorem goldbach_box_split [CharP K 2] {x : ℝ} {n : ℕ} (hx : 0 < x)
    (hn : 2 ≤ n) (H : K[X]) :
    goldbachSmoothCofactorBox x n H / scale n H =
      goldbachBoxPiece x n H (goldbachBoxOne (1/x) n) +
      goldbachBoxPiece x n H (goldbachBoxTwo (1/x) n) +
      goldbachBoxPiece x n H (goldbachBoxThin (1/x) n) +
      goldbachBoxPiece x n H (goldbachBoxLow (1/x) n) := by
  let f := fun p : ℕ × ℕ => s86SmoothDegreeWeight x (n-1) p.1 *
    s86SmoothDegreeWeight x n p.2 * goldbachCofactorCell n H p.1 p.2
  let B := goldbachActiveBox (1/x) n
  let A₁ := goldbachBoxOne (1/x) n
  let A₂ := goldbachBoxTwo (1/x) n
  let M := goldbachBoxMiddle (1/x) n
  let T := goldbachThinSeam (1/x) n
  have hcut : (∑ p ∈ (range n) ×ˢ (range (n+1)), f p) = ∑ p ∈ B, f p := by
    refine (sum_subset (filter_subset _ _) ?_).symm
    intro p hp hout
    by_cases hi : (p.1:ℝ) ≤ (1/2-1/x)*((n-1:ℕ):ℝ)
    · have hj : ¬(p.2:ℝ) ≤ (1/2-1/x)*(n:ℝ) := fun hj => hout (mem_filter.mpr ⟨hp,hi,hj⟩)
      simp only [f,goldbach_brun_vanish hx (show 0 < n by omega) hj,mul_zero,zero_mul]
    · simp only [f,goldbach_brun_vanish hx (show 0 < n-1 by omega) hi,zero_mul]
  have h₁ : A₁ ⊆ B := filter_subset _ _
  have h₂ : A₂ ⊆ B \ A₁ := filter_subset _ _
  have hT : M ∩ T ⊆ M := inter_subset_left
  have hM : M \ (M ∩ T) = M \ T := by ext p; simp only [Finset.mem_sdiff,mem_inter]; tauto
  have h₁' := sum_sdiff (f:=f) h₁
  have h₂' := sum_sdiff (f:=f) h₂
  have hT' := sum_sdiff (f:=f) hT
  change (∑ p ∈ M, f p) + ∑ p ∈ A₂, f p = ∑ p ∈ B \ A₁, f p at h₂'
  rw [hM] at hT'
  rw [goldbach_smooth_cofactor_cells,show n-1+1=n by omega]
  unfold goldbachBoxPiece
  rw [← add_div,← add_div,← add_div]
  apply congrArg (fun a => a / scale n H)
  change (∑ d ∈ range n, ∑ e ∈ range (n+1), f (d,e)) =
    (∑ p ∈ A₁,f p)+(∑ p ∈ A₂,f p)+(∑ p ∈ M ∩ T,f p)+(∑ p ∈ M \ T,f p)
  rw [← sum_product, hcut]
  linarith only [h₁',h₂',hT']

set_option maxHeartbeats 4000000 in
private theorem brun_scale_pos [CharP K 2] {n : ℕ} {H : K[X]} (hH : Admissible n H) :
    0 < scale n H := by
  unfold scale
  have hS := movingSingular_ge_ninth hH.2.2
  exact mul_pos (pow_pos (by exact_mod_cast Fintype.card_pos) _) (by linarith)

set_option maxHeartbeats 4000000 in
theorem goldbach_box_piece_le [CharP K 2] (x : ℝ) {n : ℕ} {H : K[X]}
    (hH : Admissible n H) (S : Finset (ℕ × ℕ)) :
    |goldbachBoxPiece x n H S| ≤
      9*((n:ℝ)^2 * ∑ p ∈ S, |goldbachCofactorCell n H p.1 p.2 / (qK K:ℝ)^(n-1)|) := by
  have hl := movingSingular_ge_ninth hH.2.2
  have hp : 0 < movingSingular H := by linarith
  let f (p : ℕ × ℕ) := goldbachCofactorCell n H p.1 p.2 / (qK K:ℝ)^(n-1)
  let w := s86SmoothDegreeWeight x (n-1)
  let v := s86SmoothDegreeWeight x n
  rw [goldbachBoxPiece,scale,← div_div,abs_div,abs_of_pos hp,div_le_iff₀ hp,sum_div]
  simp only [mul_div_assoc (_ * _ : ℝ)]
  calc
    _ ≤ ∑ p ∈ S, |w p.1 * v p.2 * f p| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ S, (n:ℝ)^2 * |f p| := by
      refine sum_le_sum fun p _ => ?_
      have hw (d : ℕ) : w d ≤ n :=
        (s94_smooth_weight_le_half x (n-1) d).trans (by
          have hN : ((n-1:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
          linarith only [hN,Nat.cast_nonneg (α:=ℝ) n])
      have hv (d : ℕ) : v d ≤ n :=
        (s94_smooth_weight_le_half x n d).trans (by linarith [Nat.cast_nonneg (α:=ℝ) n])
      have hw0 := s94_smooth_weight_nonneg x (n-1) p.1
      have hv0 := s94_smooth_weight_nonneg x n p.2
      rw [abs_mul,abs_of_nonneg (mul_nonneg hw0 hv0),sq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (hw _) (hv _) hv0 (by positivity)) (abs_nonneg _)
    _ = (n:ℝ)^2 * ∑ p ∈ S, |f p| := (mul_sum ..).symm
    _ ≤ _ := by
      have h0 : (1:ℝ) ≤ 9*movingSingular H := by linarith
      have h1 : 0 ≤ (n:ℝ)^2 * ∑ p ∈ S, |f p| :=
        mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _)
      linarith only [mul_le_mul_of_nonneg_right h0 h1]

set_option maxHeartbeats 4000000 in
theorem goldbach_box_piece_power [CharP K 2] (x : ℝ) {n : ℕ} {H : K[X]}
    (hn : 1 ≤ n) (hH : Admissible n H) {S : Finset (ℕ × ℕ)}
    (hS : S ⊆ range n ×ˢ range (n+1))
    (hp : ∀ p ∈ S, |goldbachCofactorCell n H p.1 p.2 / (qK K:ℝ)^(n-1)| * (n:ℝ)^5 ≤ 1) :
    |goldbachBoxPiece x n H S| ≤ 18/(n:ℝ) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hC : (S.card:ℝ) ≤ 2*(n:ℝ)^2 := by
    have hc : S.card ≤ n*(n+1) := (card_le_card hS).trans_eq (by simp)
    have hc' : (S.card:ℝ) ≤ (n:ℝ)*(n+1) := by exact_mod_cast hc
    exact hc'.trans (by nlinarith)
  refine (goldbach_box_piece_le x hH S).trans ?_
  have h : (∑ p ∈ S, |goldbachCofactorCell n H p.1 p.2 / (qK K:ℝ)^(n-1)|) ≤
      2*(n:ℝ)^2/(n:ℝ)^5 := by
    apply (le_div_iff₀ (pow_pos hn0 _)).mpr
    rw [sum_mul]
    exact (sum_le_sum (fun p hp' => hp p hp')).trans (by simpa using hC)
  calc
    _ ≤ 9*((n:ℝ)^2*(2*(n:ℝ)^2/(n:ℝ)^5)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by positivity)) (by norm_num)
    _ = _ := by field_simp; norm_num

end
end SuperPolyChar2.Part64

end Part64BrunSmooth

