import Mathlib
import Conjectures.Cuts.Refutecae1681dd280b9a1ead45d80.Framework

/-
Finite sampling and matching across colors preserve offers after arbitrary small deletions.
-/

section

open Finset

namespace E611
namespace Sampler

variable {A Z : Type} [Fintype A] [Nonempty A]

omit [Nonempty A] in
theorem expectHead {m : ℕ} (g : (Fin (m + 1) → A) → ℝ) :
    univ.expect g = univ.expect fun s : Fin m → A =>
      univ.expect fun a : A => g (Fin.cons a s) := by
  let e := Fin.consEquiv (fun _ : Fin (m + 1) => A)
  calc
    _ = univ.expect (fun p : A × (Fin m → A) => g (e p)) :=
      (Fintype.expect_equiv e _ g (fun _ => rfl)).symm
    _ = univ.expect (fun a : A =>
        univ.expect fun s : Fin m → A => g (Fin.cons a s)) := by
      rw [← univ_product_univ, expect_product]
      rfl
    _ = _ := expect_comm _ _ _

theorem expectAbs (f : A → ℝ) :
    (univ.expect fun a => |f a|)^2 ≤ univ.expect fun a => (f a)^2 := by
  let r := univ.expect fun a => |f a|
  have h : 0 ≤ univ.expect (fun a => (f a)^2 - (2 * r) * |f a| + r^2) := by
    apply expect_nonneg
    intro a _
    nlinarith only [sq_nonneg (|f a| - r), sq_abs (f a)]
  rw [expect_add_distrib, expect_sub_distrib, ← mul_expect, expect_const univ_nonempty] at h
  change 0 ≤ _ - (2 * r) * r + r^2 at h
  change r^2 ≤ _
  linarith only [h]

theorem expectSqSum (g : A → ℝ) (hg : univ.expect g = 0) (m : ℕ) :
    (univ.expect fun s : Fin m → A => (∑ i, g (s i))^2) =
      m * (univ.expect fun a => (g a)^2) := by
  induction m with
  | zero =>
    simp only [Finset.univ_eq_empty, sum_empty, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, expect_const univ_nonempty, Nat.cast_zero, zero_mul]
  | succ m ih =>
    rw [expectHead]
    have h (s : Fin m → A) :
        (univ.expect fun a : A => (∑ i : Fin (m+1), g ((Fin.cons a s : Fin (m + 1) → A) i))^2) =
          (univ.expect fun a => (g a)^2) + (∑ i, g (s i))^2 := by
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, add_sq,
        expect_add_distrib, ← expect_mul, ← mul_expect, hg, mul_zero, zero_mul, add_zero, expect_const univ_nonempty]
    simp_rw [h]
    rw [expect_add_distrib, expect_const univ_nonempty, ih, Nat.cast_succ]
    ring

theorem countDeviation (o : A → Finset Z) (z : Z) {r : ℝ} (hr : offerMean o z = r)
    (m : ℕ) :
    (univ.expect fun s : Fin m → A => |(countOffers o s z : ℝ) - m * r|) ≤
      Real.sqrt m * Real.sqrt r := by
  classical
  let f : A → ℝ := fun a => if z ∈ o a then 1 else 0
  have hf : univ.expect f = r := hr
  have hsq (a : A) : (f a)^2 = f a := by
    unfold f
    split <;> norm_num
  let g : A → ℝ := fun a => f a - r
  have hg : univ.expect g = 0 := by
    unfold g
    rw [expect_sub_distrib, expect_const univ_nonempty, hf, sub_self]
  have hv : (univ.expect fun a => (g a)^2) ≤ r := by
    unfold g
    simp only [sub_sq, hsq, expect_add_distrib, expect_sub_distrib, ← expect_mul,
      ← mul_expect, expect_const univ_nonempty, hf]
    nlinarith only [sq_nonneg r]
  have hc (s : Fin m → A) : (countOffers o s z : ℝ) - m * r = ∑ i, g (s i) := by
    unfold g f countOffers
    rw [sum_sub_distrib, sum_boole, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [hc]
  rw [← Real.sqrt_mul (Nat.cast_nonneg m)]
  apply Real.le_sqrt_of_sq_le
  refine (expectAbs (fun s : Fin m → A => ∑ i, g (s i))).trans ?_
  rw [expectSqSum g hg]
  exact mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg m)

noncomputable def totalError [Fintype Z] (o : A → Finset Z) (mu : Z → ℝ)
    {m : ℕ} (s : Fin m → A) : ℝ :=
  ∑ z, |(countOffers o s z : ℝ) - m * mu z|

theorem meanError [Fintype Z] (o : A → Finset Z) (mu : Z → ℝ)
    (h : ∀ z, offerMean o z = mu z) (m : ℕ) :
    (univ.expect fun s : Fin m → A => totalError o mu s) ≤
      Real.sqrt m * ∑ z, Real.sqrt (mu z) := by
  unfold totalError
  rw [expect_sum_comm, mul_sum]
  exact sum_le_sum fun z _ => countDeviation o z (h z) m

end Sampler
end E611

end

section

open Finset

namespace E611
namespace Sampler

theorem expClip (x : ℝ) (hx : 0 ≤ x) :
    Real.exp (-(min x 100) / 100) ≤ 1 - x / 100 + x^2 / 10000 := by
  rcases le_total x 100 with h | h
  · rw [min_eq_left h, neg_div, Real.exp_neg]
    apply (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr
    have hq : 0 ≤ 1 - x / 100 + x^2 / 10000 := by
      linarith only [sq_nonneg x, h]
    calc
      1 ≤ (x / 100 + 1) * (1 - x / 100 + x^2 / 10000) := by
        linarith only [pow_nonneg hx 3]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) hq
      _ = _ := mul_comm _ _
  · refine (Real.exp_le_one_iff.mpr ?_).trans ?_
    · rw [min_eq_right h]
      norm_num
    · linarith only [mul_nonneg hx (sub_nonneg.mpr h)]

variable {A : Type} [Fintype A] [Nonempty A]

theorem meanClip (f : A → ℝ) {u : ℝ} (hf : ∀ a, 0 ≤ f a)
    (h₁ : univ.expect f = u) (h₂ : (univ.expect fun a => (f a)^2) ≤ 4 * u) :
    (univ.expect fun a => Real.exp (-(min (f a) 100) / 100)) ≤
      Real.exp (-(96 * u) / 10000) := by
  calc
    _ ≤ univ.expect (fun a => 1 - f a / 100 + (f a)^2 / 10000) :=
      expect_le_expect fun a _ => expClip (f a) (hf a)
    _ ≤ -(96 * u) / 10000 + 1 := by
      rw [expect_add_distrib, expect_sub_distrib, expect_const univ_nonempty,
        ← expect_div, ← expect_div, h₁]
      linarith only [h₂]
    _ ≤ _ := Real.add_one_le_exp _

omit [Nonempty A] in
theorem meanProduct (g : A → ℝ) (m : ℕ) :
    (univ.expect fun s : Fin m → A => ∏ i, g (s i)) = (univ.expect g)^m := by
  rw [expect_eq_sum_div_card, expect_eq_sum_div_card, card_univ, card_univ,
    Fintype.card_fun,
    Fintype.card_fin, Nat.cast_pow, div_pow]
  have h := Fintype.prod_sum (κ := fun _ : Fin m => A) (fun _ a => g a)
  rw [prod_const, card_univ, Fintype.card_fin] at h
  rw [h]

noncomputable def charge (f : A → ℝ) (u β : ℝ) {m : ℕ} (s : Fin m → A) : ℝ :=
  Real.exp (m * (96 * u - β) / 10000 - (∑ i, min (f (s i)) 100) / 100)

theorem meanCharge (f : A → ℝ) {u : ℝ} (hf : ∀ a, 0 ≤ f a)
    (h₁ : univ.expect f = u) (h₂ : (univ.expect fun a => (f a)^2) ≤ 4 * u)
    (β : ℝ) (m : ℕ) :
    (univ.expect fun s : Fin m → A => charge f u β s) ≤ Real.exp (-(m * β) / 10000) := by
  let g := fun a => Real.exp (-(min (f a) 100) / 100)
  have eq (s : Fin m → A) : charge f u β s =
      Real.exp (m * (96 * u - β) / 10000) * ∏ i, g (s i) := by
    unfold charge g
    rw [← Real.exp_sum, ← Real.exp_add, ← sum_div, sum_neg_distrib, neg_div, sub_eq_add_neg]
  simp_rw [eq]
  rw [← mul_expect, meanProduct]
  calc
    _ ≤ Real.exp (m * (96 * u - β) / 10000) * Real.exp (-(96 * u) / 10000)^m := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      exact pow_le_pow_left₀ (expect_nonneg fun a _ => Real.exp_nonneg _) (meanClip f hf h₁ h₂) m
    _ = _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring

omit [Fintype A] [Nonempty A] in
theorem survive {m N : ℕ} (f : A → ℝ) (s : Fin m → A) {u β : ℝ}
    (hβ : β ≤ 6 * u) (hm : 6000 * (N : ℝ) ≤ m * β)
    (hc : charge f u β s ≤ 1) (T : Finset (Fin m)) (hT : T.card ≤ N) :
    4 / 5 * m * u ≤ ∑ i ∈ univ \ T, f (s i) := by
  have he := Real.exp_le_one_iff.mp hc
  have hsum : (∑ i ∈ T, min (f (s i)) 100) ≤ (N : ℝ) * 100 := by
    calc
      _ ≤ ∑ _i ∈ T, (100 : ℝ) := sum_le_sum fun i _ => min_le_right _ _
      _ = (T.card : ℝ) * 100 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hT) (by norm_num)
  refine le_trans ?_ (sum_le_sum (s := univ \ T) (fun i _ => min_le_left (f (s i)) 100))
  rw [sum_sdiff_eq_sub (subset_univ T)]
  linarith only [he, hsum, hm, mul_le_mul_of_nonneg_left hβ (Nat.cast_nonneg m)]

theorem budgetScale {K β : ℝ} (hK : 0 < K) (hβ : 0 < β) :
    ∃ L : ℕ, 0 < L ∧ 400 * K ≤ β * Real.sqrt L ∧ 10000 * (K + 3) ≤ L * β := by
  obtain ⟨n, hn⟩ := exists_nat_gt (10000 * (K + 3) / β)
  have hn' : 10000 * (K + 3) < n * β := (div_lt_iff₀ hβ).mp hn
  have hn0 : 0 < (n : ℝ) := lt_trans (by positivity) hn
  have hn1 : 1 ≤ n := Nat.succ_le_of_lt (Nat.cast_pos.mp hn0)
  refine ⟨n^2, by positivity, ?_, ?_⟩
  · rw [Nat.cast_pow, Real.sqrt_sq hn0.le]
    linarith only [hn', hK]
  · have hn2 : (n : ℝ) ≤ ↑(n^2 : ℕ) := Nat.cast_le.mpr (by nlinarith)
    exact hn'.le.trans (mul_le_mul_of_nonneg_right hn2 hβ.le)

theorem budgetTail {K β : ℝ} {N L d : ℕ}
    (hN : 0 < N) (hd : (d : ℝ) ≤ K * N) (hL : 10000 * (K + 3) ≤ L * β) :
    (2 : ℝ)^d * Real.exp (-((L * N : ℕ) * β) / 10000) ≤ 1 / 4 := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (Nat.succ_le_of_lt hN)
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  calc
    _ ≤ (Real.exp 1)^d * Real.exp (-((L * N : ℕ) * β) / 10000) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) htwo d) (Real.exp_nonneg _)
    _ ≤ Real.exp (-3) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp, Nat.cast_mul]
      linarith only [hd, hn, mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg N)]
    _ ≤ _ := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith only [Real.add_one_le_exp 3])

theorem budgetAbs {K β : ℝ} {N L : ℕ} (hL : 400 * K ≤ β * Real.sqrt L)
    {r : ℝ} (hr : r ≤ K * Real.sqrt N) :
    Real.sqrt (L * N : ℕ) * r ≤ β * (L * N : ℕ) / 100 / 4 := by
  rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg L)]
  calc
    _ ≤ Real.sqrt L * Real.sqrt N * (K * Real.sqrt N) :=
      mul_le_mul_of_nonneg_left hr (by positivity)
    _ = Real.sqrt L * N * (400 * K) / 400 := by
      rw [show Real.sqrt L * Real.sqrt N * (K * Real.sqrt N) =
        Real.sqrt L * (Real.sqrt N)^2 * K by ring, Real.sq_sqrt (Nat.cast_nonneg N)]
      ring
    _ ≤ Real.sqrt L * N * (β * Real.sqrt L) / 400 := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL (by positivity))
        (by norm_num)
    _ = _ := by
      rw [show Real.sqrt L * N * (β * Real.sqrt L) =
        (Real.sqrt L)^2 * N * β by ring, Real.sq_sqrt (Nat.cast_nonneg L)]
      ring

theorem jointChoice {Ω B : Type} [Fintype Ω] [Nonempty Ω] [Fintype B]
    (D : Ω → ℝ) (C : Ω → B → ℝ) {q : ℝ} (hq : 0 < q)
    (hD : ∀ s, 0 ≤ D s) (hC : ∀ s b, 0 ≤ C s b)
    (hd : univ.expect D ≤ q / 4) (hc : (univ.expect fun s => ∑ b, C s b) ≤ 1 / 4) :
    ∃ s, D s ≤ q ∧ ∀ b, C s b ≤ 1 := by
  have h : (univ.expect fun s => D s + q * ∑ b, C s b) < q := by
    rw [expect_add_distrib, ← mul_expect]
    linarith only [hd, hq, mul_le_mul_of_nonneg_left hc hq.le]
  obtain ⟨s, hs⟩ : ∃ s, D s + q * ∑ b, C s b < q := by
    by_contra! hh
    exact h.not_ge (le_expect univ_nonempty fun s _ => hh s)
  refine ⟨s, ?_, fun b => ?_⟩
  · have hp : 0 ≤ ∑ b, C s b := sum_nonneg fun b _ => hC s b
    linarith only [hs, mul_nonneg hq.le hp]
  · have hb : C s b ≤ ∑ a, C s a := single_le_sum (fun a _ => hC s a) (mem_univ b)
    refine hb.trans ?_
    apply le_of_mul_le_mul_left _ hq
    linarith only [hs, hD s]

end Sampler

open Sampler in
theorem hasSampler : HasSampler := by
  classical
  intro K β hK hβ
  obtain ⟨L, hL, hscale, hsize⟩ := budgetScale hK hβ
  refine ⟨L, hL, ?_⟩
  intro N hN A Z _ _ _ o mu p w hmom hZ hmu
  obtain ⟨hmean, hw, _, h₁, h₂⟩ := hmom
  let f := fun F => score o (w F)
  have hf (F : Finset Z) (a : A) : 0 ≤ f F a :=
    sum_nonneg fun z _ => (hw F z).1
  let C := fun (s : Fin (L*N) → A) (F : Finset Z) => charge (f F) (p F / 6) β s
  have ht : (univ.expect fun s => ∑ F, C s F) ≤ 1 / 4 := by
    rw [expect_sum_comm]
    calc
      _ ≤ ∑ _F : Finset Z, Real.exp (-((L * N : ℕ) * β) / 10000) :=
        sum_le_sum fun F _ => meanCharge (f F) (hf F) (h₁ F) (h₂ F) β (L*N)
      _ ≤ _ := by
        rw [sum_const, card_univ, Fintype.card_finset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        exact budgetTail hN hZ hsize
  have hd := (meanError o mu hmean (L*N)).trans (budgetAbs hscale hmu)
  have hp : (0 : ℝ) < β * (L * N : ℕ) / 100 := by positivity
  obtain ⟨s, hs, hc⟩ := jointChoice (fun s : Fin (L*N) → A => totalError o mu s) C hp
    (fun s => sum_nonneg fun z _ => abs_nonneg _) (fun s F => Real.exp_nonneg _) hd ht
  refine ⟨s, ?_, ?_⟩
  · unfold totalError at hs
    rw [Nat.cast_mul, ← mul_assoc β] at hs
    exact hs
  · intro F hF T hT
    have hscale' : 6000 * (N : ℝ) ≤ (L * N : ℕ) * β := by
      rw [Nat.cast_mul]
      have h : 6000 ≤ L * β := by linarith only [hK, hsize]
      linarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg N)]
    have h := survive (f F) s (u := p F / 6) (β := β) (by linarith only [hF])
      hscale' (hc F) T hT
    rw [Nat.cast_mul, ← mul_assoc (4 / 5 : ℝ)] at h
    exact h

end E611

end

section

open Finset

namespace E611
namespace Matching

variable {I : Type} [DecidableEq I]

def Links (S T : Finset I) (q : I → I → Prop) : Prop :=
  (∀ i j, q i j → i ∈ S ∧ j ∈ T) ∧
  (∀ i j k, q i j → q i k → j = k) ∧
  (∀ i j k, q i k → q j k → i = j) ∧
  ∀ U V : Finset I, (¬ ∃ i j, q i j ∧ i ∉ U ∧ j ∉ V) →
    (S \ U).card + (T \ V).card ≤ max S.card T.card

theorem linksOfLe (S T : Finset I) (h : S.card ≤ T.card) :
    ∃ q, Links S T q := by
  classical
  obtain ⟨e⟩ : Nonempty (S ↪ T) := Function.Embedding.nonempty_of_card_le (by
    simpa only [Fintype.card_coe] using h)
  let f : I → I := fun i => if hi : i ∈ S then (e ⟨i, hi⟩).val else i
  have hmem (i : I) (hi : i ∈ S) : f i ∈ T := by
    rw [show f i = (e ⟨i, hi⟩).val from dite_eq_left hi]
    exact (e ⟨i, hi⟩).property
  have hinj (i j : I) (hi : i ∈ S) (hj : j ∈ S) (he : f i = f j) : i = j := by
    unfold f at he
    rw [dite_eq_left hi, dite_eq_left hj] at he
    exact congrArg Subtype.val (e.injective (Subtype.ext he))
  refine ⟨fun i j => i ∈ S ∧ f i = j, ?_, ?_, ?_, ?_⟩
  · rintro i _ ⟨hi, rfl⟩
    exact ⟨hi, hmem i hi⟩
  · intro i j k hj hk
    exact hj.2.symm.trans hk.2
  · intro i j k hi hj
    exact hinj i j hi.1 hj.1 (hi.2.trans hj.2.symm)
  · intro U V hbad
    have hc : (S \ U).card ≤ (T ∩ V).card := by
      apply card_le_card_of_injOn f
      · intro i hi
        obtain ⟨hiS, hiU⟩ := mem_sdiff.mp hi
        refine mem_inter.mpr ⟨hmem i hiS, ?_⟩
        by_contra hv
        exact hbad ⟨i, f i, ⟨hiS, rfl⟩, hiU, hv⟩
      · intro i hi j hj he
        exact hinj i j (mem_sdiff.mp hi).1 (mem_sdiff.mp hj).1 he
    rw [max_eq_right h, add_comm]
    exact (add_le_add le_rfl hc).trans_eq (card_sdiff_add_card_inter T V)

theorem links (S T : Finset I) : ∃ q, Links S T q := by
  rcases le_total S.card T.card with h | h
  · exact linksOfLe S T h
  obtain ⟨q, hq, hu, hv, hb⟩ := linksOfLe T S h
  refine ⟨fun i j => q j i, fun i j hij => (hq j i hij).symm,
    fun i j k => hv j k i, fun i j k => hu k i j, ?_⟩
  intro U V hbad
  rw [add_comm, max_comm]
  apply hb V U
  rintro ⟨i, j, hij, hi, hj⟩
  exact hbad ⟨j, i, hij, hj, hi⟩

variable {A Z : Type} {M : ℕ}

noncomputable def indices (o : A → Finset Z) (r : Fin M → A) (z : Z) :
    Finset (Fin M) := by
  classical
  exact univ.filter fun i => z ∈ o (r i)

theorem memIndices {o : A → Finset Z} {r : Fin M → A} {z : Z} {i : Fin M} :
    i ∈ indices o r z ↔ z ∈ o (r i) := by
  classical
  simp only [indices, mem_filter, mem_univ, true_and]

theorem makePairs [Fintype Z] (o : Bool → A → Finset Z) (r : Bool → Fin M → A) :
    ∃ q, Paired o r q ∧ ∀ (T : Bool → Finset (Fin M)) (z : Z), z ∈ lost q T →
      (indices (o false) (r false) z \ T false).card +
      (indices (o true) (r true) z \ T true).card ≤
      max (countOffers (o false) (r false) z) (countOffers (o true) (r true) z) := by
  classical
  choose q hq using fun z => links (indices (o false) (r false) z) (indices (o true) (r true) z)
  refine ⟨q, ⟨?_, fun z => (hq z).2.1, fun z => (hq z).2.2.1⟩, ?_⟩
  · intro z i j h
    obtain ⟨hi, hj⟩ := (hq z).1 i j h
    exact ⟨memIndices.mp hi, memIndices.mp hj⟩
  · intro T z hz
    unfold lost at hz
    exact (hq z).2.2.2 (T false) (T true) (mem_filter.mp hz).2

end Matching
end E611

end

section

open Finset

namespace E611
namespace Matching

variable {A Z : Type} [Fintype Z] {M : ℕ}

theorem scoreEq [DecidableEq Z] (o : A → Finset Z) (w : Z → ℝ) (a : A) :
    score o w a = ∑ z, (if z ∈ o a then (1 : ℝ) else 0) * w z := by
  simp only [score, ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter]

theorem weightedMean [Fintype A] (o : A → Finset Z) (mu w : Z → ℝ)
    (h : ∀ z, offerMean o z = mu z) :
    (∑ z, mu z * w z) = univ.expect (score o w) := by
  classical
  have he : score o w = fun a => ∑ z, (if z ∈ o a then (1 : ℝ) else 0) * w z :=
    funext (scoreEq o w)
  rw [he, expect_sum_comm]
  apply sum_congr rfl
  intro z _
  rw [← expect_mul, ← h z]
  rfl

theorem survivorScore (o : A → Finset Z) (r : Fin M → A) (w : Z → ℝ)
    (T : Finset (Fin M)) :
    (∑ i ∈ univ \ T, score o w (r i)) =
      ∑ z, ((indices o r z \ T).card : ℝ) * w z := by
  classical
  simp_rw [scoreEq]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  have he : ((univ \ T).filter fun i => z ∈ o (r i)) = indices o r z \ T := by
    ext i
    simp only [mem_filter, mem_sdiff, mem_univ, true_and, memIndices, and_comm]
  rw [← sum_mul, sum_boole, he]

theorem cellBound {i j a b : ℕ} (u : ℝ) {w : ℝ} (hw : 0 ≤ w ∧ w ≤ 1)
    (h : w = 0 ∨ i + j ≤ max a b) :
    i * w + j * w ≤ u * w + |(a : ℝ) - u| + |(b : ℝ) - u| := by
  rcases h with h | h
  · rw [h]
    linarith only [abs_nonneg ((a : ℝ) - u), abs_nonneg ((b : ℝ) - u)]
  have hmax : max (a : ℝ) (b : ℝ) ≤ u + |(a : ℝ) - u| + |(b : ℝ) - u| := by
    apply max_le
    · linarith only [le_abs_self ((a : ℝ) - u), abs_nonneg ((b : ℝ) - u)]
    · linarith only [le_abs_self ((b : ℝ) - u), abs_nonneg ((a : ℝ) - u)]
  have hc : (i : ℝ) + j ≤ max (a : ℝ) (b : ℝ) := by
    rw [← Nat.cast_add, ← Nat.cast_max]
    exact Nat.cast_le.mpr h
  linarith only [mul_le_mul_of_nonneg_right (hc.trans hmax) hw.1,
    mul_le_mul_of_nonneg_left hw.2 (abs_nonneg ((a : ℝ) - u)),
    mul_le_mul_of_nonneg_left hw.2 (abs_nonneg ((b : ℝ) - u))]

theorem survivorBound (o : Bool → A → Finset Z) (r : Bool → Fin M → A)
    (T : Bool → Finset (Fin M)) (F : Finset Z) (u w : Z → ℝ)
    (hw : ∀ z, 0 ≤ w z ∧ w z ≤ 1) (hw₀ : ∀ z, z ∉ F → w z = 0)
    (hc : ∀ z ∈ F,
      (indices (o false) (r false) z \ T false).card +
      (indices (o true) (r true) z \ T true).card ≤
      max (countOffers (o false) (r false) z) (countOffers (o true) (r true) z)) :
    (∑ i ∈ univ \ T false, score (o false) w (r false i)) +
      (∑ i ∈ univ \ T true, score (o true) w (r true i)) ≤
      (∑ z, u z * w z) + (∑ z, |(countOffers (o false) (r false) z : ℝ) - u z|) +
        ∑ z, |(countOffers (o true) (r true) z : ℝ) - u z| := by
  classical
  rw [survivorScore, survivorScore]
  simp only [← sum_add_distrib]
  apply sum_le_sum
  intro z _
  apply cellBound _ (hw z)
  by_cases hz : z ∈ F
  · exact Or.inr (hc z hz)
  · exact Or.inl (hw₀ z hz)

theorem gap {L N : ℕ} {β p x y d e : ℝ} (hL : 0 < L) (hN : 0 < N)
    (hβ : 0 < β) (hp : β ≤ p)
    (hx : 4 / 5 * L * N * (p / 6) ≤ x) (hy : 4 / 5 * L * N * (p / 6) ≤ y)
    (hd : d ≤ β * L * N / 100) (he : e ≤ β * L * N / 100)
    (hu : x + y ≤ (L : ℝ) * N * (p / 6) + d + e) : False := by
  have hM : 0 < (L : ℝ) * N := by positivity
  linarith only [hx, hy, hd, he, hu, mul_pos hβ hM, mul_le_mul_of_nonneg_right hp hM.le]

end Matching

open Matching in
theorem hasCouples (s : HasSampler) : HasCouples := by
  classical
  intro K β hK hβ
  obtain ⟨L, hL, hs⟩ := s K β hK hβ
  refine ⟨L, hL, ?_⟩
  intro N hN A Z _ _ _ o mu p w hmom hZ hmu
  choose r hr using fun b => hs N hN A Z (o b) mu p w (hmom b) hZ hmu
  obtain ⟨q, hq, hc⟩ := makePairs o r
  refine ⟨r, q, hq, ?_⟩
  intro T hT
  let F := lost q T
  change p F < β
  by_contra! hp
  obtain ⟨hmean, hw, hw₀, hscore, _⟩ := hmom false
  have hu := survivorBound o r T F (fun z => (L : ℝ) * N * mu z) (w F)
    (hw F) (hw₀ F) (hc T)
  have hm : (∑ z, ((L : ℝ) * N * mu z) * w F z) = (L : ℝ) * N * (p F / 6) := by
    rw [← hscore F, ← weightedMean (o false) mu (w F) hmean, mul_sum]
    exact sum_congr rfl fun z _ => mul_assoc _ _ _
  rw [hm] at hu
  exact gap hL hN hβ hp ((hr false).2 F hp (T false) (hT false))
    ((hr true).2 F hp (T true) (hT true)) (hr false).1 (hr true).1 hu

end E611

end
