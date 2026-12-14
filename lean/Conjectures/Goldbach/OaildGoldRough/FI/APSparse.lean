import Conjectures.Goldbach.OaildGoldRough.FI.APDefs

/- Adapted from Goldbach-Proofs FouvryIwaniec1983GoldbachUpperBound34over9/APSparse.lean, Apache-2.0. -/

/-!
# Sparse changes with a moving endpoint

Adapted from logtrusoul's Dyadic2kLitHighModulusGhClosure, Parts 007–009
(Apache-2.0). Below the target L, the interval discarded next to L
contains the discarded part next to the dyadic endpoint H. This keeps
the same count of exceptions, including the rare smooth factors.
-/

noncomputable section
namespace FIGold
open ArithmeticFunction Finset Filter Goldbach.Dyadic2k.HighModulus

open private Goldbach.Dyadic2k.HighModulus.r3_limit_aux
  from Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part008

private theorem moduli_below_target :
    ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, 2^k ≤ 2*L →
      highModuliAbove (49999/100000) k ⊆ Ioc 0 L := by
  have ht := (tendsto_rpow_atTop (by norm_num : 0 < (1 - 14/25 : ℝ))).comp
    (tendsto_natCast_atTop_atTop.comp
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))))
  filter_upwards [ht.eventually_ge_atTop 2] with k hk L hL
  let H : ℝ := (2^k:ℕ)
  have hH : 0 < H := by unfold H; positivity
  have hd : (hbD k:ℝ) ≤ H^(14/25:ℝ) := Nat.floor_le (by positivity)
  have h2 : 2 * hbD k ≤ 2^k := by
    have hle : (2:ℝ) * hbD k ≤ H := calc
      _ ≤ H^(1 - 14/25:ℝ) * H^(14/25:ℝ) := mul_le_mul hk hd (by positivity) (by positivity)
      _ = H := by rw [← Real.rpow_add hH, sub_add_cancel, Real.rpow_one]
    unfold H at hle
    exact_mod_cast hle
  intro r hr
  obtain ⟨hr₀,hr₁⟩ := mem_Ioc.mp (mem_filter.mp hr).1
  change r ≤ hbD k at hr₁
  exact mem_Ioc.mpr ⟨Nat.zero_lt_of_lt hr₀, by omega⟩

private theorem ap_sparse_finite {H L : ℕ} (hL : 0 < L) (hLH : L ≤ H)
    {S V : Finset ℕ} (hs : S ⊆ Ioc 0 L) (hv : V ⊆ Ico 1 L)
    {c f : ℕ → ℝ} {J b : ℕ} {M : ℝ}
    (hc : ∀ r ∈ S, |c r| ≤ (J+1:ℝ)*(r.divisors.card : ℝ)^J)
    (hM : 0 ≤ M) (hf : ∀ n ∈ V, |f n| ≤ M*(n.divisors.card:ℝ)^b) :
    |weightedError S c (fun r => ∑ n ∈ V, f n * apKernel L r n)| ≤
      4*(J+1:ℝ)*M*Real.sqrt ((V.card:ℝ)*H)*(1+Real.log H)^r3Loss J b := by
  let d : ℕ → ℝ := fun r => if L.Coprime r then c r else 0
  have hd (r : ℕ) (hr : r ∈ S) : |d r| ≤ (J+1:ℝ)*(r.divisors.card : ℝ)^J := by
    unfold d
    split
    · exact hc r hr
    · rw [abs_zero]
      positivity
  have he : weightedError S c (fun r => ∑ n ∈ V, f n * apKernel L r n) =
      weightedError S d (fun r => ∑ n ∈ V, f n * hbKernel L r n) := by
    refine sum_congr rfl fun r _ => ?_
    by_cases h : Nat.Coprime L r <;> simp [d,apKernel,h]
  rw [he]
  refine (r3_sparse_finite hL hs hv hd hM hf).trans ?_
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast hL)
  have hl : Real.log L ≤ Real.log H :=
    Real.log_le_log (by exact_mod_cast hL) (Nat.cast_le.mpr hLH)
  gcongr

private theorem ap_sparse_saving (J b : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ H : ℕ in atTop, ∀ L : ℕ, 0 < L → L ≤ H → ∀ (S V : Finset ℕ) (c f : ℕ → ℝ),
      S ⊆ Ioc 0 L → V ⊆ Ico 1 L →
      (∀ r ∈ S, |c r| ≤ (J+1:ℝ)*(r.divisors.card : ℝ)^J) →
      (∀ n ∈ V, |f n| ≤ (2*Real.log H)*(n.divisors.card:ℝ)^b) →
      (V.card:ℝ) ≤ 4*(H:ℝ)/(Real.log H)^r3Power J b →
      |weightedError S c (fun r => ∑ n ∈ V, f n * apKernel L r n)| ≤
        ε * ((H:ℝ)/Real.log H) := by
  have ht := Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  filter_upwards [eventually_gt_atTop 0, ht.eventually_ge_atTop 1,
    ht.eventually_ge_atTop (16*(J+1:ℝ)*2^r3Loss J b / ε)] with H hH h1 h2
  intro L hL hLH S V c f hs hv hc hf hcard
  have hl : 1 ≤ Real.log H := h1
  exact (ap_sparse_finite hL hLH hs hv hc (by have := zero_lt_one.trans_le hl; positivity) hf).trans
    (Goldbach.Dyadic2k.HighModulus.r3_limit_aux
      (by positivity) hl (by positivity) he J (r3Loss J b) hcard h2)

private theorem bad_card {H L P : ℕ} {V E : Finset ℕ}
    (hLH : L ≤ H) (hv : V ⊆ Ico 1 L) (hH : 1 < H)
    (hr : ((r3Rare H).card:ℝ) ≤ (H:ℝ)/(Real.log H)^P)
    (hE : (E.card:ℝ) ≤ (H:ℝ)/(Real.log H)^P)
    (hbad : ∀ n ∈ V, r3Core H P n → (H:ℝ)/(Real.log H)^P < ((L-n:ℕ):ℝ) → n ∈ E) :
    (V.card:ℝ) ≤ 4*(H:ℝ)/(Real.log H)^P := by
  let U := (H:ℝ)/(Real.log H)^P
  let A := Ioc 0 ⌊U⌋₊
  have hl : 0 < Real.log H := Real.log_pos (by exact_mod_cast hH)
  have hu : 0 ≤ U := by unfold U; positivity
  have ha : (A.card:ℝ) ≤ U := by simpa [A] using Nat.floor_le hu
  have hs : V ⊆ A ∪ (A.image (fun n => L-n)) ∪ r3Rare H ∪ E := by
    intro n hn
    obtain ⟨hn₀,hnL⟩ := mem_Ico.mp (hv hn)
    by_cases h₁ : (n:ℝ) ≤ U
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_Ioc.mpr ⟨hn₀,Nat.le_floor h₁⟩)))
    by_cases h₂ : ((L-n:ℕ):ℝ) ≤ U
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_image.mpr
        ⟨L-n,mem_Ioc.mpr ⟨by omega,Nat.le_floor h₂⟩,by omega⟩)))
    by_cases h₃ : n ∈ r3Rare H
    · exact mem_union_left _ (mem_union_right _ h₃)
    have hh : U < ((H-n:ℕ):ℝ) := (not_le.mp h₂).trans_le
      (Nat.cast_le.mpr (Nat.sub_le_sub_right hLH n))
    exact mem_union_right _ (hbad n hn ⟨not_le.mp h₁,hh,h₃⟩ (not_le.mp h₂))
  have hb : V.card ≤ A.card+A.card+(r3Rare H).card+E.card :=
    (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_right
      ((card_union_le _ _).trans (Nat.add_le_add_right
        ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)) _)) _))
  have hw : (V.card:ℝ) ≤ (A.card:ℝ)+A.card+(r3Rare H).card+E.card := by exact_mod_cast hb
  rw [mul_div_assoc]
  change (V.card:ℝ) ≤ 4*U
  change ((r3Rare H).card:ℝ) ≤ U at hr
  change (E.card:ℝ) ≤ U at hE
  linarith

theorem ap_eventually_transfer (J b : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ H : ℕ in atTop, ∀ L : ℕ, 0 < L → L ≤ H →
      ∀ (S : Finset ℕ) (c : ℕ → ℝ) (A B : ArithmeticFunction ℝ) (f : ℕ → ℝ),
      S ⊆ Ioc 0 L → (∀ r ∈ S, |c r| ≤ (J+1:ℝ)*(r.divisors.card : ℝ)^J) →
      r3Near H (Real.log H) b A B → APValid H L (r3Power J b) b B f →
      |weightedError S c (fun r => apCentered L r A) - weightedError S c (apSum L f)| ≤
        ε * ((H:ℝ)/Real.log H) := by
  classical
  let P := r3Power J b
  filter_upwards [ap_sparse_saving J b he, r3_rare_card P, eventually_gt_atTop 1]
    with H h hr hH L hL hLH S c A B f hs hc hn hf
  obtain ⟨hfb,E,hE,hgood⟩ := hf
  let I := (Ico 1 L).filter Odd
  let V := I.filter (fun n => A n ≠ f n)
  have hvi : V ⊆ Ico 1 L := (filter_subset _ _).trans (filter_subset _ _)
  have hcard : (V.card:ℝ) ≤ 4*(H:ℝ) / (Real.log H)^P := by
    refine bad_card hLH hvi hH hr hE ?_
    intro n ha hcore hfar
    by_contra he'
    obtain ⟨hi,hne⟩ := mem_filter.mp ha
    obtain ⟨hi,ho⟩ := mem_filter.mp hi
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hi
    exact hne (((hn.2 n (mem_Ioc.mpr ⟨h₁,h₂.le.trans hLH⟩)).2.2 hcore.2.2).trans
      (hgood n hi ho hcore hfar he').symm)
  let g (n : ℕ) := A n - f n
  have hg (n : ℕ) (ha : n ∈ V) : |g n| ≤ (2*Real.log H)*(n.divisors.card:ℝ)^b := by
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp (hvi ha)
    exact (abs_sub _ _).trans ((add_le_add (hn.2 n (mem_Ioc.mpr ⟨h₁,h₂.le.trans hLH⟩)).1
      (hfb n (mem_Ico.mpr ⟨h₁,h₂.trans_le hLH⟩))).trans_eq (by ring))
  have hw : weightedError S c (fun r => apCentered L r A) - weightedError S c (apSum L f) =
      weightedError S c (fun r => ∑ n ∈ V, g n * apKernel L r n) := by
    unfold weightedError
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun r _ => ?_
    dsimp only [apCentered,apSum]
    rw [← mul_sub, ← sum_sub_distrib]
    congr 1
    simp only [← sub_mul]
    exact (sum_subset (show V ⊆ I from filter_subset _ _) (fun n hi hv' => by
      have he' : A n = f n := by by_contra hne; exact hv' (mem_filter.mpr ⟨hi,hne⟩)
      simp [he'])).symm
  rw [hw]
  exact h L hL hLH S V c g hs hvi hc hg hcard

theorem ap_of_reduced {b : ℕ} {A B : ℕ → ArithmeticFunction ℝ}
    (hn : ∀ {H : ℕ}, 0 < H → r3Near H (Real.log H) b (A H) (B H))
    (h : APReduced b B) : APSaving (fun H L r => apCentered L r (A H)) := by
  intro hg J ε he
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [h hg J _ (half_pos he),ht.eventually (ap_eventually_transfer J b (half_pos he)),
    moduli_below_target] with k hk htr hmod L heven hlo hhi c hc
  obtain ⟨f,hf,hw⟩ := hk L heven hlo hhi
  have hL : 0 < L := by
    have hp : 0 < (2:ℕ)^k := by positivity
    omega
  have h₁ := htr L hL hhi _ c _ _ f (hmod L hlo)
    (fun r hr => hc.1 r ((hb_modulus_ranges k).2.2 hr)) (hn (by positivity)) hf
  have h₂ := hw c hc.2
  have hsum := (abs_sub_le (weightedError (highModuliAbove (49999/100000) k) c
    (fun r => apCentered L r (A (2^k))))
    (weightedError (highModuliAbove (49999/100000) k) c (apSum L f)) 0)
  rw [sub_zero,sub_zero] at hsum
  exact hsum.trans ((add_le_add h₁ h₂).trans_eq (by unfold scale; ring))

end FIGold
