import Mathlib

open Finset

private theorem makeWheel (H : Finset ℕ) (Y : ℕ)
    (hH : ∀ p : ℕ, p.Prime → ∃ a < p, ∀ h ∈ H, h % p ≠ a) :
    ∃ M r : ℕ, 0 < M ∧
      (∀ p : ℕ, p.Prime → (p ∣ M ↔ p ≤ Y)) ∧
      ∀ n : ℕ, n ≡ r [MOD M] → ∀ h ∈ H, ∀ p : ℕ, p.Prime → p ≤ Y → ¬ p ∣ n+h := by
  classical
  let S := (Icc 1 Y).filter Nat.Prime
  have memS {p : ℕ} : p ∈ S ↔ p.Prime ∧ p ≤ Y := by
    simp only [S,mem_filter,mem_Icc]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.pos,h.2⟩,h.1⟩⟩
  let a (p : ℕ) := if hp : p.Prime then (hH p hp).choose else 0
  have ha {p : ℕ} (hp : p.Prime) : a p < p ∧ ∀ h ∈ H, h % p ≠ a p := by
    simpa [a,hp] using (hH p hp).choose_spec
  let r := Nat.chineseRemainderOfFinset (fun p => p-a p) id S
    (fun i hi => (memS.mp hi).1.ne_zero)
    (fun i hi j hj hij => (Nat.coprime_primes (memS.mp hi).1 (memS.mp hj).1).mpr hij)
  refine ⟨S.prod id,r.val,prod_pos (fun i hi => (memS.mp hi).1.pos),?_,?_⟩
  · intro p hp
    constructor
    · intro h
      obtain ⟨i,hi,hd⟩ := (hp.prime.dvd_finsetProd_iff id).mp h
      have := (Nat.prime_dvd_prime_iff_eq hp (memS.mp hi).1).mp hd
      exact this ▸ (memS.mp hi).2
    · exact fun hy => dvd_prod_of_mem id (memS.mpr ⟨hp,hy⟩)
  · intro n hn h hh p hp hy hd
    have hs := memS.mpr ⟨hp,hy⟩
    have hm : p ∣ S.prod id := dvd_prod_of_mem id hs
    have hr : n ≡ p-a p [MOD p] := (hn.of_dvd hm).trans (r.property p hs)
    have hz := hr.add_right (a p)
    rw [Nat.sub_add_cancel (ha hp).1.le] at hz
    have heq : n+h ≡ n+a p [MOD p] := (Nat.modEq_zero_iff_dvd.mpr hd).trans
      ((Nat.modEq_zero_iff_dvd.mpr (dvd_refl p)).symm.trans hz.symm)
    have he : h ≡ a p [MOD p] := Nat.ModEq.add_left_cancel' n heq
    exact (ha hp).2 h hh (Eq.trans he (Nat.mod_eq_of_lt (ha hp).1))

open Finset

private theorem classCount (X M r : ℕ) (hM : 0 < M) :
    let c := ((Ioc X (2*X)).filter (fun n => n ≡ r [MOD M])).card
    (X:ℚ)/M - 1 ≤ c ∧ (c:ℚ) ≤ X/M + 1 := by
  intro c
  let a : ℚ := ((X:ℚ)-r)/M
  let b : ℚ := ((2*X:ℕ)- (r:ℚ))/M
  have hc : (c:ℤ) = max (⌊b⌋-⌊a⌋) 0 := Nat.Ioc_filter_modEq_card X (2*X) hM r
  have hab : a ≤ b := by unfold a b; gcongr; norm_cast;omega
  rw [max_eq_left (sub_nonneg.mpr (Int.floor_mono hab))] at hc
  have hc' : (c:ℚ) = (⌊b⌋:ℤ) - (⌊a⌋:ℤ) := by exact_mod_cast hc
  have hdiff : b-a = (X:ℚ)/M := by unfold a b;push_cast;ring
  rw [hc',← hdiff]
  constructor <;> linarith [Int.floor_le a,Int.floor_le b,Int.lt_floor_add_one a,Int.lt_floor_add_one b]

private theorem squareClass (X M r h p : ℕ) (hM : 0 < M) (hp : 0 < p) (hc : M.Coprime (p^2)) :
    (((Ioc X (2*X)).filter (fun n => n ≡ r [MOD M] ∧ p^2 ∣ n+h)).card:ℚ) ≤
       (X:ℚ)/(M*p^2)+1 := by
  let S := (Ioc X (2*X)).filter (fun n => n ≡ r [MOD M] ∧ p^2 ∣ n+h)
  by_cases hn : S.Nonempty
  · obtain ⟨v,hv⟩ := hn
    obtain ⟨_,hrv,hdv⟩ := mem_filter.mp hv
    have hs : S ⊆ (Ioc X (2*X)).filter (fun n => n ≡ v [MOD M*p^2]) := by
      intro n hn
      obtain ⟨hi,hrn,hdn⟩ := mem_filter.mp hn
      refine mem_filter.mpr ⟨hi,?_⟩
      apply (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
      refine ⟨hrn.trans hrv.symm,?_⟩
      exact Nat.ModEq.add_right_cancel' h ((Nat.modEq_zero_iff_dvd.mpr hdn).trans
        (Nat.modEq_zero_iff_dvd.mpr hdv).symm)
    exact (show (S.card:ℚ) ≤ _ from Nat.cast_le.mpr (card_le_card hs)).trans (by
      rw [← Nat.cast_pow, ← Nat.cast_mul]
      exact (classCount X (M*p^2) v (by positivity)).2)
  · change (S.card:ℚ) ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.mp hn]
    simp only [card_empty,Nat.cast_zero]; positivity
open Finset
private theorem inverseSqTail (Y U : ℕ) (hY : 0 < Y) :
    ∑ p ∈ Ioc Y U, (1:ℚ)/(p:ℚ)^2 ≤ 1/Y := by
  by_cases h : Y ≤ U
  · suffices strong : ∑ p ∈ Ioc Y U, (1:ℚ)/(p:ℚ)^2 ≤ 1/Y - 1/U by
      have hu : 0 ≤ (1:ℚ)/U := by positivity
      linarith
    induction U, h using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [Finset.sum_Ioc_succ_top hk]
      have hkp : 0 < (k:ℚ) := by exact_mod_cast (hY.trans_le hk)
      have hx : (1:ℚ)/((k:ℚ)+1)^2 ≤ 1/k - 1/(k+1) := by
        field_simp
        nlinarith
      push_cast
      linarith
  · have he : Ioc Y U = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [he,sum_empty]; positivity
private theorem sumSquareBudget (H : Finset ℕ) (X M r Y U : ℕ) (hM : 0 < M)
    (hY : 0 < Y) (hw : ∀ p : ℕ, p.Prime → (p ∣ M ↔ p ≤ Y)) :
    let P := (Ioc Y U).filter Nat.Prime
    (∑ h ∈ H, ∑ p ∈ P, (((Ioc X (2*X)).filter
      (fun n => n ≡ r [MOD M] ∧ p^2 ∣ n+h)).card:ℚ)) ≤
      H.card*((X:ℚ)/M*(1/Y)+U) := by
  classical
  intro P
  have hpos : 0 ≤ (X:ℚ)/M := by positivity
  have single (h : ℕ) : (∑ p ∈ P, (((Ioc X (2*X)).filter
      (fun n => n ≡ r [MOD M] ∧ p^2 ∣ n+h)).card:ℚ)) ≤ (X:ℚ)/M*(1/Y)+U := by
    have hsub : P ⊆ Ioc Y U := filter_subset _ _
    have hh : ∑ p ∈ P, (1:ℚ)/(p:ℚ)^2 ≤ 1/Y :=
      (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans (inverseSqTail Y U hY)
    have hcard : P.card ≤ U := (card_le_card hsub).trans (by simp)
    calc
      _ ≤ ∑ p ∈ P, ((X:ℚ)/M*(1/(p:ℚ)^2)+1) := by
        apply sum_le_sum
        intro p hpin
        obtain ⟨hi,hp⟩ := mem_filter.mp hpin
        have hd : ¬p ∣ M := fun hd => (not_le_of_gt (mem_Ioc.mp hi).1) ((hw p hp).mp hd)
        have hcop := (hp.coprime_iff_not_dvd.mpr hd).symm.pow_right 2
        convert squareClass X M r h p hM hp.pos hcop using 1 <;> ring
      _ = _ := by rw [sum_add_distrib,← mul_sum];simp
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hh hpos) (Nat.cast_le.mpr hcard)
  simpa [mul_add] using sum_le_sum (fun h (_ : h ∈ H) => single h)

open Finset
private theorem countBad (H : Finset ℕ) (X M r Y : ℕ)
    (hHi : ∀ h ∈ H, h ≤ X ∧ h ≤ Y) (hX : 2 ≤ X)
    (hw : ∀ n : ℕ, n ≡ r [MOD M] → ∀ h ∈ H, ∀ p : ℕ, p.Prime → p ≤ Y → ¬ p ∣ n+h) :
    let I := Ioc X (2*X)
    let G := I.filter (fun n =>
      (∀ h ∈ H, 1 < n+h ∧ ¬(n+h).Prime ∧ Squarefree (n+h)) ∧
        (∀ h ∈ H, ∀ j ∈ H, h ≠ j → Nat.Coprime (n+h) (n+j)))
    let P := (Ioc Y (Nat.sqrt (3*X))).filter Nat.Prime
    let W := I.filter (fun n => n ≡ r [MOD M])
    W.card ≤ G.card + H.card*(3*X).primeCounting +
      ∑ h ∈ H, ∑ p ∈ P, (I.filter (fun n => n ≡ r [MOD M] ∧ p^2 ∣ n+h)).card := by
  classical
  intro I G P W
  let BadP (h : ℕ) := I.filter fun n => (n+h).Prime
  let BadSq (h p : ℕ) := I.filter fun n => n ≡ r [MOD M] ∧ p^2 ∣ n+h
  have hcop (n : ℕ) (hn : n ≡ r [MOD M]) (h j : ℕ) (hh : h ∈ H) (hj : j ∈ H) (hne : h ≠ j) :
      (n+h).Coprime (n+j) := by
    by_contra hc
    obtain ⟨p,hp,ha,hb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hgt := lt_of_not_ge (fun hy => hw n hn h hh p hp hy ha)
    have eqm : n+h ≡ n+j [MOD p] := (Nat.modEq_zero_iff_dvd.mpr ha).trans (Nat.modEq_zero_iff_dvd.mpr hb).symm
    have e : h % p = j % p := Nat.ModEq.add_left_cancel' n eqm
    rw [Nat.mod_eq_of_lt ((hHi h hh).2.trans_lt hgt), Nat.mod_eq_of_lt ((hHi j hj).2.trans_lt hgt)] at e
    exact hne e
  have sub : W ⊆ (G ∪ H.biUnion BadP) ∪ H.biUnion (fun h => P.biUnion (BadSq h)) := by
    intro n hn
    obtain ⟨hnI,hnr⟩ := mem_filter.mp hn
    by_cases hG : n ∈ G
    · exact mem_union_left _ (mem_union_left _ hG)
    by_cases hp : ∃ h ∈ H, (n+h).Prime
    · obtain ⟨h,hh,hp⟩ := hp
      exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨h,hh,mem_filter.mpr ⟨hnI,hp⟩⟩))
    push_neg at hp
    have hns : ∃ h ∈ H, ¬ Squarefree (n+h) := by
      by_contra! hs
      exact hG (mem_filter.mpr ⟨hnI,fun h hh => ⟨by have := (mem_Ioc.mp hnI).1;omega,hp h hh,hs h hh⟩,
        fun h hh j hj hne => hcop n hnr h j hh hj hne⟩)
    obtain ⟨h,hh,hs⟩ := hns
    rw [Nat.squarefree_iff_prime_squarefree] at hs
    push_neg at hs
    obtain ⟨p,hp,hd⟩ := hs
    have hx := mem_Ioc.mp hnI
    have hy : Y < p := lt_of_not_ge fun hle => hw n hnr h hh p hp hle (dvd_trans (dvd_mul_right p p) hd)
    have hu : p ≤ Nat.sqrt (3*X) := Nat.le_sqrt.mpr ((Nat.le_of_dvd (by omega) hd).trans (by have := (hHi h hh).1; omega))
    exact mem_union_right _ (mem_biUnion.mpr ⟨h,hh,mem_biUnion.mpr
      ⟨p,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hy,hu⟩,hp⟩,mem_filter.mpr ⟨hnI,hnr,by simpa [pow_two] using hd⟩⟩⟩)
  have hP (h : ℕ) (hh : h ∈ H) : (BadP h).card ≤ (3*X).primeCounting := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    apply Finset.card_le_card_of_injOn (fun n => n+h)
    · intro n hn
      have hmem := mem_filter.mp hn
      exact Nat.mem_primesLE.mpr ⟨by change n+h ≤ 3*X; have := (mem_Ioc.mp hmem.1).2; have := (hHi h hh).1; omega,hmem.2⟩
    · intro i _ j _ e
      exact Nat.add_right_cancel e
  calc
    W.card ≤ _ := card_le_card sub
    _ ≤ _ := (card_union_le ..).trans (Nat.add_le_add (card_union_le ..) (card_biUnion_le ..))
    _ ≤ _ := by
      have hbound := (card_biUnion_le (s := H) (t := BadP)).trans (sum_le_sum hP)
      simp only [sum_const, smul_eq_mul] at hbound
      exact Nat.add_le_add (Nat.add_le_add_left hbound _) (sum_le_sum fun h _ => card_biUnion_le)

open Filter Asymptotics
open scoped Topology
private theorem primeBudget (D : ℕ) : ∀ᶠ X : ℕ in atTop, D*(3*X).primeCounting ≤ X := by
  have hn : ∀ᶠ x : ℝ in atTop, x / Real.log x ≠ 0 := by
    filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    exact div_ne_zero (by linarith) (Real.log_pos hx).ne'
  have h := (isEquivalent_iff_tendsto_one hn).mp Nat.isEquivalent_primeCounting
  have hx : Tendsto (fun n : ℕ => (3:ℝ)*(n:ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
  have hlog := (Real.tendsto_log_atTop.comp hx).eventually_ge_atTop ((6*D:ℕ):ℝ)
  have ht := hx.eventually_gt_atTop 1
  have hsmall := hx.eventually (h.eventually_lt_const (by norm_num : (1:ℝ)<2))
  filter_upwards [hlog,ht,hsmall] with X hlog ht hsmall
  change ((Nat.primeCounting ⌊(3:ℝ)*(X:ℝ)⌋₊):ℝ)/((3*(X:ℝ))/Real.log (3*(X:ℝ))) < 2 at hsmall
  rw [show (3:ℝ)*(X:ℝ) = ((3*X:ℕ):ℝ) by push_cast;ring, Nat.floor_natCast] at hsmall
  push_cast at hsmall hlog
  change (6:ℝ)*D ≤ Real.log (3*(X:ℝ)) at hlog
  change 1 < 3*(X:ℝ) at ht
  have hpos := Real.log_pos ht
  have h1 := (div_lt_iff₀ (show 0 < 3*(X:ℝ)/Real.log (3*(X:ℝ)) by positivity)).mp hsmall
  have h2 : ((3*X).primeCounting:ℝ)*Real.log (3*(X:ℝ)) < 6*X := by
    have hh : ((3*X).primeCounting:ℝ) < 6*X /Real.log (3*(X:ℝ)) := by linarith only [h1, show 2*(3*(X:ℝ)/Real.log (3*X))=6*X/Real.log (3*X) by ring]
    exact (lt_div_iff₀ hpos).mp hh
  have hb := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (3*X).primeCounting : (0:ℝ) ≤ _)
  exact_mod_cast (show (D:ℝ)*(3*X).primeCounting ≤ X by nlinarith only [hb,h2])


theorem Conjectures.TwinPrimes.RedGapsPositiveDensityIndependentComposites : (by
  classical
  exact
    ∀ H : Finset ℕ, 2 ≤ H.card →
      (∀ l : ℕ, l.Prime → ∃ a : ℕ, a < l ∧ ∀ h ∈ H, h % l ≠ a) →
      ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, 2 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
        let A := (Finset.Ioc X (2*X)).filter (fun n =>
          (∀ h ∈ H, 1 < n+h ∧ (¬ (n+h).Prime) ∧ Squarefree (n+h)) ∧
          (∀ h ∈ H, ∀ j ∈ H, h ≠ j → Nat.Coprime (n+h) (n+j)))
        c*(X : ℝ) ≤ (A.card : ℝ)) := by
  classical
  intro H hH hadm
  let Y := 8*H.card + H.sup id + 1
  have hy : 0 < Y := by dsimp [Y]; omega
  obtain ⟨M,r,hM,hp,hw⟩ := makeWheel H Y hadm
  let D := 8*M*H.card
  obtain ⟨X₁,h₁⟩ := Filter.eventually_atTop.mp (primeBudget D)
  refine ⟨1/(2*(M:ℝ)),by positivity,max X₁ (max Y (max (8*M) (3*D^2+2))),by omega,?_⟩
  intro X hX
  dsimp only
  let U := Nat.sqrt (3*X)
  have hsize : ∀ h ∈ H, h ≤ X ∧ h ≤ Y := by
    intro h hh
    have he : h ≤ H.sup id := Finset.le_sup (f:=id) hh
    dsimp [Y] at *;omega
  have h0 : 2 ≤ X := by omega
  have hβ := countBad H X M r Y hsize h0 hw
  have hσ := sumSquareBudget H X M r Y U hM hy hp
  let I := Ioc X (2*X)
  let Good := I.filter (fun n =>
    (∀ h ∈ H, 1 < n+h ∧ ¬(n+h).Prime ∧ Squarefree (n+h)) ∧
    (∀ h ∈ H, ∀ j ∈ H, h ≠ j → Nat.Coprime (n+h) (n+j)))
  let W := I.filter (fun n => n ≡ r [MOD M])
  let P := (Ioc Y U).filter Nat.Prime
  have hbr : (W.card:ℚ) ≤ Good.card + (H.card:ℚ)*(3*X).primeCounting +
    ∑ h ∈ H, ∑ p ∈ P, (((Ioc X (2*X)).filter (fun n => n ≡ r [MOD M] ∧ p^2 ∣ n+h)).card:ℚ) := by
    exact_mod_cast hβ
  have hbase := (classCount X M r hM).1
  change (X:ℚ)/M-1 ≤ (W.card:ℚ) at hbase
  have hsum := hbase.trans (hbr.trans (add_le_add le_rfl hσ))
  have hsqrt : D*U ≤ X := by
    have ha := Nat.sqrt_le' (3*X)
    have hh : 3*D^2 ≤ X := by omega
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    calc
      (D*U)^2 = D^2*U^2 := by ring
      _ ≤ D^2*(3*X) := Nat.mul_le_mul_left _ ha
      _ = (3*D^2)*X := by ring
      _ ≤ X*X := Nat.mul_le_mul_right X hh
      _ = _ := by ring
  have hsmall := h₁ X (by omega)
  have hpc : (8:ℚ)*M*H.card*(3*X).primeCounting ≤ X := by exact_mod_cast hsmall
  have hsq : (8:ℚ)*M*H.card*U ≤ X := by exact_mod_cast hsqrt
  have hmm : (8:ℚ)*M ≤ X := by exact_mod_cast (show 8*M ≤ X by omega)
  have hyy : (8:ℚ)*H.card ≤ Y := by exact_mod_cast (show 8*H.card ≤ Y by dsimp [Y];omega)
  have htail : (8:ℚ)*H.card*X/Y ≤ X := by
    apply (div_le_iff₀ (by exact_mod_cast hy : (0:ℚ) < Y)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hyy (Nat.cast_nonneg X : (0:ℚ) ≤ _)]
  have hfinal : (X:ℚ) ≤ 2*M*Good.card := by
    have hh := mul_le_mul_of_nonneg_left hsum (show 0 ≤ (8:ℚ)*M by positivity)
    have hm0 : (M:ℚ) ≠ 0 := by positivity
    have hconv : (8:ℚ)*M*((X:ℚ)/M-1) = 8*X-8*M := by field_simp <;> ring
    have hconv' : (8:ℚ)*M*((Good.card:ℚ) + (H.card:ℚ)*(3*X).primeCounting + (H.card:ℚ)*((X:ℚ)/M*(1/Y)+U)) =
        8*M*Good.card+8*M*H.card*(3*X).primeCounting+8*H.card*X/Y+8*M*H.card*U := by field_simp <;> ring
    rw [hconv,hconv'] at hh
    linarith
  change 1/(2*(M:ℝ))*X ≤ Good.card
  rw [one_div_mul_eq_div]
  apply (div_le_iff₀ (by positivity)).mpr
  exact_mod_cast (by linarith only [hfinal] : (X:ℚ) ≤ (Good.card:ℚ)*(2*M))
