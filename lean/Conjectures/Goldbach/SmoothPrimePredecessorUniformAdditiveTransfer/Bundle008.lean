import Mathlib
import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle001
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle003
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle007

section
section
open scoped BigOperators
open Finset

namespace SmoothPred.V4

section Budget
variable {F C T L : Type*}











theorem class_row_budget
    (fresh : Finset F) (configs : F → Finset C) (targets : F → C → Finset T)
    (μ : F → ℝ) (cost : F → C → T → ℝ)
    (Bad : F → Prop) [DecidablePred Bad]
    (E : Finset L) (pivot : C → L)
    (Q N rank : ℕ) (A badε : ℝ)
    (hQ : 0 < Q) (hA : 0 ≤ A)
    (hμ : ∀ f ∈ fresh, 0 ≤ μ f) (hMass : ∑ f ∈ fresh, μ f ≤ 1)
    (hBad : ∑ f ∈ fresh.filter Bad, μ f ≤ badε)
    (hPivot : ∀ f ∈ fresh, ∀ c ∈ configs f, pivot c ∈ E)
    (hGood : ∀ f ∈ fresh, ¬ Bad f → Set.InjOn pivot (configs f))
    (hConfig : ∀ f ∈ fresh, (configs f).card ≤ Q * E.card^rank)
    (hTarget : ∀ f ∈ fresh, ∀ c ∈ configs f, (targets f c).card ≤ N)
    (hCost : ∀ f ∈ fresh, ∀ c ∈ configs f, ∀ t ∈ targets f c,
      cost f c t ≤ (A / Q) * μ f) :
    (∑ f ∈ fresh, ∑ c ∈ configs f, ∑ t ∈ targets f c, cost f c t) ≤
      (N : ℝ) * A * ((E.card : ℝ) / Q + (E.card : ℝ)^rank * badε) := by
  let total (f : F) := ∑ c ∈ configs f, ∑ t ∈ targets f c, cost f c t
  let U : ℝ := (N : ℝ) * (A / Q)
  have hQ' : 0 < (Q : ℝ) := by exact_mod_cast hQ
  have hU : 0 ≤ U := mul_nonneg (Nat.cast_nonneg _) (div_nonneg hA hQ'.le)
  have hlocal (f) (hf : f ∈ fresh) {b : ℕ} (hb : (configs f).card ≤ b) :
      total f ≤ (U * b) * μ f := by
    have hc : 0 ≤ (A / Q) * μ f := mul_nonneg (div_nonneg hA hQ'.le) (hμ f hf)
    have hN (c) (hcf : c ∈ configs f) : (∑ t ∈ targets f c, cost f c t) ≤ U * μ f := by
      calc
        _ ≤ ∑ _t ∈ targets f c, (A / Q) * μ f := sum_le_sum fun t ht => hCost f hf c hcf t ht
        _ = ((targets f c).card : ℝ) * ((A / Q) * μ f) := by simp [nsmul_eq_mul]
        _ ≤ (N : ℝ) * ((A / Q) * μ f) := mul_le_mul_of_nonneg_right
          (by exact_mod_cast hTarget f hf c hcf) hc
        _ = _ := by unfold U; ring
    calc
      _ ≤ ∑ _c ∈ configs f, U * μ f := sum_le_sum hN
      _ = ((configs f).card : ℝ) * (U * μ f) := by simp [nsmul_eq_mul]
      _ ≤ (b : ℝ) * (U * μ f) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hb) (mul_nonneg hU (hμ f hf))
      _ = _ := by ring
  let good := fresh.filter (fun f => ¬ Bad f)
  let bad := fresh.filter Bad
  have hGoodMass : ∑ f ∈ good, μ f ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun f hf _ => hμ f hf)).trans hMass
  have hGoodCard (f) (hf : f ∈ good) : (configs f).card ≤ E.card := by
    obtain ⟨hf,hb⟩ := mem_filter.mp hf
    exact card_le_card_of_injOn pivot (fun c hc => hPivot f hf c hc) (hGood f hf hb)
  have hsumGood :
      (∑ f ∈ good, total f) ≤ U * E.card := by
    calc
      _ ≤ ∑ f ∈ good, (U * E.card) * μ f :=
        sum_le_sum (fun f hf => hlocal f (mem_filter.mp hf).1 (hGoodCard f hf))
      _ = (U * E.card) * ∑ f ∈ good, μ f := by rw [mul_sum]
      _ ≤ _ := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hGoodMass
          (mul_nonneg hU (Nat.cast_nonneg _))
  have hsumBad : (∑ f ∈ bad, total f) ≤ (U * ((Q : ℝ) * E.card^rank)) * badε := by
    calc
      _ ≤ ∑ f ∈ bad, (U * ((Q : ℝ) * E.card^rank)) * μ f := by
        apply sum_le_sum
        intro f hf
        have H := (mem_filter.mp hf).1
        simpa only [Nat.cast_mul,Nat.cast_pow] using hlocal f H (hConfig f H)
      _ = (U * ((Q : ℝ) * E.card^rank)) * ∑ f ∈ bad, μ f := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hBad (by positivity)
  calc
    _ = (∑ f ∈ bad, total f) + ∑ f ∈ good, total f :=
      (sum_filter_add_sum_filter_not fresh Bad total).symm
    _ ≤ (U * ((Q : ℝ) * E.card^rank)) * badε + U * E.card := add_le_add hsumBad hsumGood
    _ = _ := by unfold U; field_simp [hQ'.ne']; ring




theorem allfresh_row_budget
    (fresh : Finset F) (configs : F → Finset C) (targets : F → C → Finset T)
    (μ : F → ℝ) (cost : F → C → T → ℝ) (Q N : ℕ)
    (hQ : 0 < Q) (hμ : ∀ f ∈ fresh, 0 ≤ μ f) (hMass : ∑ f ∈ fresh, μ f ≤ 1)
    (hConfig : ∀ f ∈ fresh, (configs f).card ≤ Q)
    (hTarget : ∀ f ∈ fresh, ∀ c ∈ configs f, (targets f c).card ≤ N)
    (hCost : ∀ f ∈ fresh, ∀ c ∈ configs f, ∀ t ∈ targets f c,
      cost f c t ≤ μ f/(Q : ℝ)) :
    (∑ f ∈ fresh, ∑ c ∈ configs f, ∑ t ∈ targets f c, cost f c t) ≤ (N : ℝ) := by
  have hQ' : 0 < (Q : ℝ) := by exact_mod_cast hQ
  have hlocal (f) (hf : f ∈ fresh) :
      (∑ c ∈ configs f, ∑ t ∈ targets f c, cost f c t) ≤ (N : ℝ) * μ f := by
    have hnon : 0 ≤ μ f / (Q : ℝ) := div_nonneg (hμ f hf) hQ'.le
    have hN (c) (hc : c ∈ configs f) :
        (∑ t ∈ targets f c, cost f c t) ≤ (N : ℝ) * (μ f/(Q : ℝ)) := by
      calc
        _ ≤ ∑ _t ∈ targets f c, μ f/(Q : ℝ) :=
          sum_le_sum (fun t ht => hCost f hf c hc t ht)
        _ = ((targets f c).card : ℝ) * (μ f/(Q : ℝ)) := by simp [nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hTarget f hf c hc) hnon
    calc
      _ ≤ ∑ _c ∈ configs f, (N : ℝ) * (μ f/(Q : ℝ)) := sum_le_sum hN
      _ = ((configs f).card : ℝ) * ((N : ℝ) * (μ f/(Q : ℝ))) := by simp [nsmul_eq_mul]
      _ ≤ (Q : ℝ) * ((N : ℝ) * (μ f/(Q : ℝ))) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hConfig f hf) (mul_nonneg (Nat.cast_nonneg _) hnon)
      _ = _ := by field_simp [hQ'.ne']
  calc
    _ ≤ ∑ f ∈ fresh, (N : ℝ) * μ f := sum_le_sum hlocal
    _ = (N : ℝ) * ∑ f ∈ fresh, μ f := by rw [mul_sum]
    _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hMass (Nat.cast_nonneg N)

end Budget

section Configuration
variable {ι P : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq P]

omit [DecidableEq P] in



theorem config_card_le (S : Finset ι) (E : Finset P) (M : ℕ)
    (C : Finset ((ι → Fin M) × (S → P)))
    (hC : ∀ c ∈ C, ∀ i : S, c.2 i ∈ E) :
    C.card ≤ M^(Fintype.card ι) * E.card^S.card := by
  classical
  have hsub : C ⊆ (univ : Finset (ι → Fin M)) ×ˢ (Fintype.piFinset (fun _ : S => E)) :=
    fun c hc => mem_product.mpr ⟨mem_univ _, Fintype.mem_piFinset.mpr (hC c hc)⟩
  calc
    _ ≤ ((univ : Finset (ι → Fin M)) ×ˢ Fintype.piFinset (fun _ : S => E)).card := card_le_card hsub
    _ = _ := by simp [card_product, Fintype.card_piFinset]

omit [DecidableEq P] in


theorem fresh_mass_normalized (S : Finset ι) (B : ι → Finset P) (w : ι → P → ℝ)
    (hn : ∀ i, ∑ p ∈ B i, w i p = 1) :
    (∑ f ∈ Fintype.piFinset (fun i : (univ \ S : Finset ι) => B i.1),
      ∏ i : (univ \ S : Finset ι), w i.1 (f i)) = 1 := by
  rw [← prod_univ_sum]
  simp only [hn, prod_const_one]

end Configuration

section ArithmeticSeparation






theorem pivot_inj_of_good_separation {C L D X : Type*} [PseudoMetricSpace X]
    (S : Finset C) (pivot : C → L) (code : C → D) (point : D → X)
    (anchor : L → X) (r : L → ℝ) (δ : ℝ)
    (hnear : ∀ c ∈ S, dist (point (code c)) (anchor (pivot c)) ≤ r (pivot c))
    (hsep : ∀ c ∈ S, ∀ d ∈ S, code c ≠ code d →
      δ < dist (point (code c)) (point (code d)))
    (hr : ∀ c ∈ S, 2 * r (pivot c) ≤ δ)
    (hrecover : ∀ c ∈ S, ∀ d ∈ S, pivot c = pivot d → code c = code d → c = d) :
    Set.InjOn pivot S := by
  intro c hc d hd hp
  apply hrecover c hc d hd hp
  by_contra hne
  have hg := hsep c hc d hd hne
  have hc' := hnear c hc
  have hd' := hnear d hd
  rw [← hp] at hd'
  have ht := dist_triangle (point (code c)) (anchor (pivot c)) (point (code d))
  rw [dist_comm (anchor (pivot c))] at ht
  linarith [hr c hc]




theorem gcd_code_factors {G D₁ D₂ Z₁ Z₂ : ℕ}
    (hD₁ : 0 < D₁) (hd₁ : D₁ ∣ G) (hd₂ : D₂ ∣ G)
    (hz₁ : Z₁.Coprime G) (hz₂ : Z₂.Coprime G)
    (h : D₁*Z₁ = D₂*Z₂) : D₁ = D₂ ∧ Z₁ = Z₂ := by
  have h₁ : (D₁*Z₁).gcd G = D₁ := by
    rw [Nat.mul_comm D₁ Z₁, hz₁.gcd_mul_left_cancel, Nat.gcd_eq_left hd₁]
  have h₂ : (D₂*Z₂).gcd G = D₂ := by
    rw [Nat.mul_comm D₂ Z₂, hz₂.gcd_mul_left_cancel, Nat.gcd_eq_left hd₂]
  have hD : D₁ = D₂ := h₁.symm.trans ((congrArg (fun n => n.gcd G) h).trans h₂)
  exact ⟨hD, Nat.eq_of_mul_eq_mul_left hD₁ (h.trans (congrArg (· * Z₂) hD).symm)⟩




theorem band_prime_prod_injective {I J : Type*} [Fintype I]
    (owner : ℕ → J) (label : I → J) (hlabel : Function.Injective label)
    (a b : I → ℕ) (ha : ∀ i, (a i).Prime) (hb : ∀ i, (b i).Prime)
    (hoa : ∀ i, owner (a i) = label i) (hob : ∀ i, owner (b i) = label i)
    (hp : (∏ i, a i) = ∏ i, b i) : a = b := by
  funext i
  have hi : a i ∣ ∏ j, b j := hp ▸ (dvd_prod_of_mem a (mem_univ i))
  obtain ⟨j,_,hh⟩ := ((ha i).prime.dvd_finsetProd_iff b).mp hi
  have he : a i = b j := ((Nat.dvd_prime (hb j)).mp hh).resolve_left (ha i).ne_one
  have hij : i = j := hlabel ((hoa i).symm.trans ((congrArg owner he).trans (hob j)))
  simpa only [← hij] using he




theorem retained_product_slot_injective {ι : Type*} [Fintype ι] {J : ℕ}
    (r : ι → Fin (J+1) → ℕ) (owner : ℕ → ι)
    (hprime : ∀ i j, (r i j).Prime) (howner : ∀ i j, owner (r i j) = i)
    (hinj : ∀ i, Function.Injective (r i)) :
    Function.Injective (fun s : ι → Fin (J+1) =>
      ∏ i, ∏ j, (s i).removeNth (r i) j) := by
  intro s t h
  let D (s : ι → Fin (J+1)) := ∏ i, ∏ j, (s i).removeNth (r i) j
  let B (s : ι → Fin (J+1)) := ∏ i, r i (s i)
  have hpos : 0 < D s := prod_pos fun i _ =>
    prod_pos fun j _ => (hprime i ((s i).succAbove j)).pos
  have hprod (x) : B x * D x = ∏ i, ∏ j, r i j := by
    unfold B D
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun i _ => Fin.mul_prod_removeNth (x i) (r i)
  have hB : B s = B t := by
    apply Nat.eq_of_mul_eq_mul_right hpos
    calc
      B s * D s = _ := hprod s
      _ = B t * D t := (hprod t).symm
      _ = B t * D s := by rw [show D s = D t from h]
  have hs := band_prime_prod_injective owner id Function.injective_id
    (fun i => r i (s i)) (fun i => r i (t i)) (fun i => hprime i (s i))
    (fun i => hprime i (t i)) (fun i => howner i (s i)) (fun i => howner i (t i)) hB
  exact funext fun i => hinj i (congrFun hs i)

end ArithmeticSeparation

section ActualTargets
variable {ι L : Type*} {M : ℕ}





theorem registerStep_targets_card_le
    (T : Finset (Frame (ι := ι) (P := ℕ) (L := L) (Z := V5.Position) (M := M)))
    (row : Frame (ι := ι) (P := ℕ) (L := L) (Z := V5.Position) (M := M))
    (pick : ι → Fin M) (S I : Finset ι) (prescribed : V5.Position → ℕ → L)
    (a : ι → ℕ) (hT : ∀ t ∈ T, Legal row t pick S I prescribed)
    (ha : ∀ t ∈ T, selected t pick = a) (w : V5.Position) (d : ℤ) (u v l h : ℝ)
    (N : ℕ) (hprim : V5.det row.pos w = 1)
    (hτ : 0 < V5.rootCoord u v row.pos)
    (hwidth : h-l ≤ N * V5.rootCoord u v row.pos)
    (hgeo : ∀ t ∈ T, V5.det row.pos t.pos = d ∧
      l ≤ V5.rootCoord u v t.pos ∧ V5.rootCoord u v t.pos ≤ h) :
    T.card ≤ N+1 := by
  classical
  let P := T.image Frame.pos
  have hcard := row_fiber_card_le T P row pick S I prescribed a hT
    (fun t ht => mem_image_of_mem Frame.pos ht)
  have hf : (T.filter (fun t => selected t pick = a)) = T :=
    filter_true_of_mem ha
  rw [hf] at hcard
  apply hcard.trans
  apply V5.fixed_det_positions_card_le P row.pos w d u v l h N hprim hτ hwidth
  intro p hp
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hp
  exact hgeo t ht

end ActualTargets

section ActualClass
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev FreshArray (S : Finset ι) := (univ \ S : Finset ι) → ℕ
abbrev Config (S : Finset ι) (M : ℕ) := (ι → Fin M) × (S → ℕ)


def fullLabels (S : Finset ι) (f : FreshArray S) (r : S → ℕ) (i : ι) : ℕ :=
  if h : i ∈ S then r ⟨i,h⟩ else f ⟨i,mem_sdiff.mpr ⟨mem_univ _,h⟩⟩

noncomputable def freshWeight (S : Finset ι) (V : ι → ℝ) (f : FreshArray S) : ℝ :=
  ∏ i : (univ \ S : Finset ι), ((f i : ℝ)*V i.1)⁻¹




theorem actual_ratio_in_bands (D B E U : Finset ℕ)
    (a : ι → ℕ) (S : Finset ι) (hinj : Function.Injective a)
    (hS : choices S a = choices univ a ∩ E)
    (hU : U ⊆ B) (hDB : Disjoint D B) (hDA : Disjoint D (choices univ a))
    (hAB : Disjoint (choices univ a) B) (hEB : Disjoint E B) :
    ((∏ p ∈ choices univ a \ (choices univ a ∩ E), registerAtom p) *
      (∏ p ∈ B \ U, registerAtom p)) *
      ((∏ p ∈ D ∪ choices univ a ∪ ((E \ (choices univ a ∩ E)) ∪ U), registerAtom p) /
       ∏ p ∈ D ∪ B ∪ E, registerAtom p) =
      ∏ i ∈ univ \ S, ((a i : ℝ) + 1)⁻¹ := by
  rw [actual_registerStep_v1_ratio D (choices univ a) B E U hU hDB hDA hAB hEB,
    ← hS, prod_unmarked_tags a hinj S]




theorem v1_factor_le_fresh_mass (S : Finset ι) (V : ι → ℝ) (hV : ∀ i, 0 < V i)
    (f : FreshArray S) (r : S → ℕ) (Q : ℕ) (_hQ : 0 < Q)
    (hf : ∀ i, 0 < f i) :
    (((∏ i, (V i)⁻¹) *
      (∏ i ∈ univ \ S, ((fullLabels S f r i : ℝ)+1)⁻¹)) / (Q : ℝ)) ≤
      ((∏ i ∈ S, (V i)⁻¹) / (Q : ℝ)) * freshWeight S V f := by
  have hsplit : (∏ i ∈ S, (V i)⁻¹) * (∏ i ∈ univ \ S, (V i)⁻¹) =
      ∏ i, (V i)⁻¹ := by
    rw [← prod_union disjoint_sdiff, union_sdiff_of_subset S.subset_univ]
  have hm : (∏ i ∈ univ \ S, (V i)⁻¹) *
      (∏ i ∈ univ \ S, ((fullLabels S f r i : ℝ)+1)⁻¹) ≤ freshWeight S V f := by
    rw [← prod_mul_distrib, ← Finset.prod_coe_sort]
    unfold freshWeight
    apply prod_le_prod₀
    · intro i _
      exact mul_nonneg (inv_nonneg.mpr (hV i).le) (inv_nonneg.mpr (by positivity))
    · intro i _
      have hi : i.1 ∉ S := (mem_sdiff.mp i.2).2
      simp only [fullLabels, dite_eq_right hi]
      rw [mul_inv, mul_comm ((f i : ℝ)⁻¹)]
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (hV i).le)
      exact inv_anti₀ (by exact_mod_cast hf i) (le_add_of_nonneg_right zero_le_one)
  rw [← hsplit, mul_assoc, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact mul_le_mul_of_nonneg_left hm (prod_nonneg (fun i _ => inv_nonneg.mpr (hV i).le))

open scoped Classical in











theorem nonempty_class_product_budget {T : Type*}
    (S : Finset ι) (star : S) (M N : ℕ) (hM : 0 < M)
    (B : ι → Finset ℕ) (V : ι → ℝ) (hV : ∀ i, 0 < V i)
    (hp : ∀ i p, p ∈ B i → 0 < p)
    (hn : ∀ i, ∑ p ∈ B i, ((p : ℝ)*V i)⁻¹ = 1)
    (E : Finset ℕ) (Bad : FreshArray S → Prop) (ε : ℝ)
    (configs : FreshArray S → Finset (Config S M))
    (targets : FreshArray S → Config S M → Finset T)
    (cost : FreshArray S → Config S M → T → ℝ)
    (hActive : ∀ f ∈ Fintype.piFinset (fun i : (univ \ S : Finset ι) => B i.1),
      ∀ c ∈ configs f, ∀ i : S, c.2 i ∈ E)
    (hbad : ∑ f ∈ (Fintype.piFinset (fun i : (univ \ S : Finset ι) => B i.1)).filter Bad,
      freshWeight S V f ≤ ε)
    (hgood : ∀ f ∈ Fintype.piFinset (fun i : (univ \ S : Finset ι) => B i.1), ¬Bad f →
      Set.InjOn (fun c : Config S M => c.2 star) (configs f))
    (hTarget : ∀ f ∈ Fintype.piFinset (fun i : (univ \ S : Finset ι) => B i.1),
      ∀ c ∈ configs f, (targets f c).card ≤ N)
    (hCost : ∀ f ∈ Fintype.piFinset (fun i : (univ \ S : Finset ι) => B i.1),
      ∀ c ∈ configs f, ∀ t ∈ targets f c,
      cost f c t ≤ (((∏ i, (V i)⁻¹) *
        (∏ i ∈ univ \ S, ((fullLabels S f c.2 i : ℝ)+1)⁻¹)) / (M^Fintype.card ι : ℕ))) :
    (∑ f ∈ Fintype.piFinset (fun i : (univ \ S : Finset ι) => B i.1),
      ∑ c ∈ configs f, ∑ t ∈ targets f c, cost f c t) ≤
      (N : ℝ) * (∏ i ∈ S, (V i)⁻¹) *
        ((E.card : ℝ) / (M^Fintype.card ι : ℕ) + (E.card : ℝ)^S.card * ε) := by
  apply class_row_budget _ configs targets (freshWeight S V) cost Bad E
      (fun c : Config S M => c.2 star) (M^Fintype.card ι) N S.card
      (∏ i ∈ S, (V i)⁻¹) ε (pow_pos hM _) (prod_nonneg (fun i _ => inv_nonneg.mpr (hV i).le))
  · intro f _
    exact prod_nonneg (fun i _ => inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (hV i.1).le))
  · exact (fresh_mass_normalized S B (fun i p => ((p : ℝ)*V i)⁻¹) hn).le
  · exact hbad
  · intro f hf c hc
    exact hActive f hf c hc star
  · exact hgood
  · intro f hf
    exact config_card_le S E M (configs f) (hActive f hf)
  · exact hTarget
  · intro f hf c hc t ht
    exact (hCost f hf c hc t ht).trans (v1_factor_le_fresh_mass S V hV f c.2 _ (pow_pos hM _)
      (fun i => hp i.1 (f i) (Fintype.mem_piFinset.mp hf i)))

end ActualClass


end SmoothPred.V4
end


section










open Finset MeasureTheory
open scoped BigOperators ENNReal

namespace SmoothPred.V4

section Angular



def differences (C : Finset ℕ) (t : ℕ) : Finset ℕ :=
  ((C ×ˢ C).filter fun a => a.1 < a.2).image fun a => (a.2-a.1)*t

theorem differences_pos {C : Finset ℕ} {t m : ℕ} (ht : 0 < t)
    (hm : m ∈ differences C t) : 0 < m := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hm
  exact Nat.mul_pos (Nat.sub_pos_of_lt (mem_filter.mp ha).2) ht

theorem differences_card (C : Finset ℕ) (t : ℕ) :
    (differences C t).card ≤ C.card^2 := by
  unfold differences
  refine card_image_le.trans ((card_le_card (filter_subset _ _)).trans ?_)
  simp [card_product, pow_two]

noncomputable def point (t a : ℕ) (θ : ℝ) : UnitAddCircle :=
  (((a*t : ℕ) : ℝ)*θ : ℝ)



theorem collision_in_arcs {C : Finset ℕ} {a b t : ℕ} (ha : a ∈ C) (hb : b ∈ C)
    (hab : a ≠ b) (ht : 0 < t) {θ ε : ℝ} (hθ : θ ∈ Set.Icc (0:ℝ) 1) (hε : ε < 1)
    (h : dist (point t a θ) (point t b θ) ≤ ε) :
    θ ∈ ⋃ m ∈ differences C t, D3.collisionArcs m ε := by
  have ordered {a b : ℕ} (ha : a ∈ C) (hb : b ∈ C) (hab : a < b)
      (h : dist (point t a θ) (point t b θ) ≤ ε) :
      θ ∈ ⋃ m ∈ differences C t, D3.collisionArcs m ε := by
    let m := (b-a)*t
    have hm : m ∈ differences C t := mem_image.mpr
      ⟨(a,b), mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,hab⟩,rfl⟩
    have hdiff : ((b*t : ℕ) : ℝ)*θ - ((a*t : ℕ) : ℝ)*θ = (m:ℝ)*θ := by
      dsimp [m]
      push_cast [Nat.cast_sub hab.le]
      ring
    rw [dist_comm, dist_eq_norm] at h
    unfold point at h
    rw [← AddCircle.coe_sub, hdiff, UnitAddCircle.norm_eq] at h
    exact Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨hm,
      D3.collision_covered (differences_pos ht hm) hε hθ h⟩⟩
  rcases lt_or_gt_of_ne hab with ht'|ht'
  · exact ordered ha hb ht' h
  · exact ordered hb ha ht' ((dist_comm (point t b θ) (point t a θ)).trans_le h)



def BadDraw {F : Type*} (C : F → Finset ℕ) (t : F → ℕ) (θ ε : ℝ) (f : F) : Prop :=
  θ ∈ ⋃ m ∈ differences (C f) (t f), D3.collisionArcs m ε

theorem point_separated {F : Type*} (C : F → Finset ℕ) (t : F → ℕ)
    {f : F} {θ ε : ℝ} (hθ : θ ∈ Set.Icc (0:ℝ) 1) (hε : ε < 1)
    (ht : 0 < t f) (hgood : ¬ BadDraw C t θ ε f)
    {a b : ℕ} (ha : a ∈ C f) (hb : b ∈ C f) (hab : a ≠ b) :
    ε < dist (point (t f) a θ) (point (t f) b θ) := by
  by_contra! H
  exact hgood (collision_in_arcs ha hb hab ht hθ hε H)

open scoped Classical in
noncomputable def exceptionalSlopes {F : Type*}
    (fresh : Finset F) (C : F → Finset ℕ) (t : F → ℕ)
    (w : F → ℝ) (ε δ : ℝ) : Set ℝ :=
  {θ | ENNReal.ofReal δ ≤ ∑ f ∈ fresh,
    ((⋃ m ∈ differences (C f) (t f), D3.collisionArcs m ε) : Set ℝ).indicator
      (fun _ => ENNReal.ofReal (w f)) θ}

open scoped Classical in
theorem real_bad_mass_of_good_slope {F : Type*}
    (fresh : Finset F) (C : F → Finset ℕ) (t : F → ℕ)
    (w : F → ℝ) (ε δ θ : ℝ)
    (hw : ∀ f ∈ fresh, 0 ≤ w f)
    (hθ : θ ∉ exceptionalSlopes fresh C t w ε δ) :
    (∑ f ∈ fresh.filter (BadDraw C t θ ε), w f) ≤ δ := by
  have hn : ∀ f ∈ fresh.filter (BadDraw C t θ ε), 0 ≤ w f :=
    fun f hf => hw f (mem_filter.mp hf).1
  have hcast :
      ENNReal.ofReal (∑ f ∈ fresh.filter (BadDraw C t θ ε), w f) =
        ∑ f ∈ fresh, ((⋃ m ∈ differences (C f) (t f), D3.collisionArcs m ε) : Set ℝ).indicator
          (fun _ => ENNReal.ofReal (w f)) θ := by
    rw [ENNReal.ofReal_sum_of_nonneg hn, sum_filter]
    apply sum_congr rfl
    intro f _
    by_cases h : BadDraw C t θ ε f
    · simp only [h, ite_true]
      exact (Set.indicator_of_mem h (fun _ : ℝ => ENNReal.ofReal (w f))).symm
    · simp only [h, ite_false]
      exact (Set.indicator_of_notMem h (fun _ : ℝ => ENNReal.ofReal (w f))).symm
  have hh :
      ENNReal.ofReal (∑ f ∈ fresh.filter (BadDraw C t θ ε), w f) <
        ENNReal.ofReal δ := by
    rw [hcast]
    exact lt_of_not_ge hθ
  by_contra! hlt
  exact (not_le_of_gt hh) (ENNReal.ofReal_le_ofReal hlt.le)

open scoped Classical in


theorem exceptionalSlopes_volume {F : Type*}
    (fresh : Finset F) (C : F → Finset ℕ) (t : F → ℕ) (w : F → ℝ)
    (K : ℕ) {A c s : ℝ} (hA : 0 ≤ A) (hc : 0 ≤ c)
    (ht : ∀ f ∈ fresh, 0 < t f) (hw : ∀ f ∈ fresh, 0 ≤ w f)
    (hmass : ∑ f ∈ fresh, w f ≤ 1)
    (hK : ∀ f ∈ fresh, (C f).card^2 ≤ K) (hAs : (K:ℝ) ≤ A * Real.exp (4*s/15)) :
    volume (exceptionalSlopes fresh C t w (c*Real.exp (-s)) (Real.exp (-s/4))) ≤
      ENNReal.ofReal (4*c*A*Real.exp (-29*s/60)) := by
  have hmass' : (∑ f ∈ fresh, ENNReal.ofReal (w f)) ≤ 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg hw]
    simpa using ENNReal.ofReal_le_ofReal hmass
  exact D3.bad_state_volume_exp fresh (fun f => differences (C f) (t f))
    (fun f => ENNReal.ofReal (w f)) K hA hc hmass'
    (fun f hf => (differences_card _ _).trans (hK f hf))
    (fun f hf m hm => differences_pos (ht f hf) hm) hAs

end Angular

section OriginalCodes
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {J : ℕ}

def fixedProduct (source : ι → Fin (J+1) → ℕ) : ℕ :=
  ∏ i, ∏ j, source i j

def retained (source : ι → Fin (J+1) → ℕ) (pick : ι → Fin (J+1)) : ℕ :=
  ∏ i, ∏ j, (pick i).removeNth (source i) j

def otherReuse {S : Finset ι} (star : S) (r : S → ℕ) : ℕ :=
  ∏ i ∈ univ.erase star, r i

def profile (source : ι → Fin (J+1) → ℕ) {S : Finset ι} (star : S)
    (c : Config S (J+1)) : ℕ :=
  retained source c.1 * otherReuse star c.2

omit [DecidableEq ι] in
theorem retained_dvd_fixedProduct
    (source : ι → Fin (J+1) → ℕ) (pick : ι → Fin (J+1)) :
    retained source pick ∣ fixedProduct source := by
  refine ⟨∏ i, source i (pick i), ?_⟩
  unfold retained fixedProduct
  rw [mul_comm _ (∏ i, source i (pick i)), ← prod_mul_distrib]
  exact (Finset.prod_congr rfl (fun i _ => Fin.mul_prod_removeNth (pick i) (source i))).symm

omit [DecidableEq ι] in


theorem original_reuse_not_dvd {S : Finset ι} (source : ι → Fin (J+1) → ℕ)
    (owner : ℕ → ι) (hprime : ∀ i j, (source i j).Prime)
    (howner : ∀ i j, owner (source i j) = i)
    (r : S → ℕ) (hp : ∀ i, (r i).Prime) (ho : ∀ i, owner (r i) = i.1)
    (hnew : ∀ (i : S) j, r i ≠ source i.1 j) (i : S) :
    ¬ r i ∣ fixedProduct source := by
  intro h
  obtain ⟨j,_,hj⟩ := ((hp i).prime.dvd_finsetProd_iff (fun j => ∏ k, source j k)).mp h
  obtain ⟨k,_,hk⟩ := ((hp i).prime.dvd_finsetProd_iff (source j)).mp hj
  have he : r i = source j k := ((Nat.dvd_prime (hprime j k)).mp hk).resolve_left (hp i).ne_one
  have hej : i.1 = j := (ho i).symm.trans ((congrArg owner he).trans (howner j k))
  exact hnew i k (hej.symm ▸ he)

theorem original_otherReuse_coprime {S : Finset ι} (star : S) (source : ι → Fin (J+1) → ℕ)
    (owner : ℕ → ι) (hprime : ∀ i j, (source i j).Prime)
    (howner : ∀ i j, owner (source i j) = i)
    (r : S → ℕ) (hp : ∀ i, (r i).Prime) (ho : ∀ i, owner (r i) = i.1)
    (hnew : ∀ (i : S) j, r i ≠ source i.1 j) :
    (otherReuse star r).Coprime (fixedProduct source) := by
  by_contra hn
  obtain ⟨p,hp',hpd,hpG⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  obtain ⟨i,_,hi⟩ := (hp'.prime.dvd_finsetProd_iff r).mp hpd
  have he : p = r i := ((Nat.dvd_prime (hp i)).mp hi).resolve_left hp'.ne_one
  exact original_reuse_not_dvd source owner hprime howner r hp ho hnew i (he ▸ hpG)



theorem original_profile_pivot_injective {S : Finset ι} (star : S)
    (source : ι → Fin (J+1) → ℕ) (owner : ℕ → ι)
    (hprime : ∀ i j, (source i j).Prime) (howner : ∀ i j, owner (source i j) = i)
    (hinj : ∀ i, Function.Injective (source i)) (C : Finset (Config S (J+1)))
    (hp : ∀ c ∈ C, ∀ i, (c.2 i).Prime) (ho : ∀ c ∈ C, ∀ i, owner (c.2 i) = i.1)
    (hnew : ∀ c ∈ C, ∀ (i : S) j, c.2 i ≠ source i.1 j) :
    ∀ c ∈ C, ∀ d ∈ C, c.2 star = d.2 star → profile source star c = profile source star d → c = d := by
  intro c hc d hd hpivot hprofile
  have hDpos : 0 < retained source c.1 := prod_pos fun i _ =>
    prod_pos fun j _ => (hprime i ((c.1 i).succAbove j)).pos
  obtain ⟨hD,hZ⟩ := gcd_code_factors hDpos
    (retained_dvd_fixedProduct source c.1) (retained_dvd_fixedProduct source d.1)
    (original_otherReuse_coprime star source owner hprime howner c.2 (hp c hc) (ho c hc) (hnew c hc))
    (original_otherReuse_coprime star source owner hprime howner d.2 (hp d hd) (ho d hd) (hnew d hd))
    hprofile
  have hslots : c.1 = d.1 := retained_product_slot_injective source owner hprime howner hinj hD
  have hr : (∏ i, c.2 i) = ∏ i, d.2 i := by
    rw [← Finset.mul_prod_erase univ c.2 (mem_univ star),
      ← Finset.mul_prod_erase univ d.2 (mem_univ star), hpivot]
    exact congrArg (d.2 star * ·) hZ
  have htags := band_prime_prod_injective owner (fun i : S => i.1) Subtype.val_injective
    c.2 d.2 (hp c hc) (hp d hd) (ho c hc) (ho d hd) hr
  exact Prod.ext hslots htags

end OriginalCodes

section NearInActualRows

private theorem integer_circle_zero (k : ℤ) : ((k : ℝ) : UnitAddCircle) = 0 := by
  simpa only [zsmul_eq_mul, mul_one, AddCircle.coe_period, zsmul_zero] using
    (AddCircle.coe_zsmul (p := (1:ℝ)) (n := k) (x := (1:ℝ)))



theorem point_fract (t a : ℕ) (θ : ℝ) : point t a (Int.fract θ) = point t a θ := by
  unfold point Int.fract
  rw [mul_sub, AddCircle.coe_sub]
  have H : ((a*t : ℕ) : ℝ)*(⌊θ⌋ : ℝ) = ((a*t : ℕ) * (⌊θ⌋ : ℤ) : ℤ) := by
    push_cast
    rfl
  rw [H, integer_circle_zero, sub_zero]




structure NearWitness (p : ℕ) (G code : ℤ) (tz tw : ℝ) (line : ZMod p × ZMod p) where
  h : ℤ
  j : ℤ
  tq : ℝ
  det_eq : j = G - (p : ℤ)*code
  point_on_line : ∃ c : ZMod p, (h : ZMod p) = c*line.1 ∧ (j : ZMod p) = c*line.2
  t_nonneg : 0 ≤ tq
  t_le : tq ≤ 16
  linear_height : tq = (h : ℝ)*tz + (j : ℝ)*tw

noncomputable def lineAnchor (G : ℕ) (ρ : ℝ) (recorded : (p : ℕ) → ZMod p × ZMod p)
    (p : ℕ) : UnitAddCircle :=
  if hp : p.Prime then
    letI : Fact p.Prime := ⟨hp⟩
    ((((G : ℝ)*ρ + (((G : ZMod p)*(recorded p).1/(recorded p).2).val : ℝ))/(p : ℝ) : ℝ) :
      UnitAddCircle)
  else 0

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {J : ℕ}





theorem original_good_draw_inj {S : Finset ι} (star : S)
    (source : ι → Fin (J+1) → ℕ) (owner : ℕ → ι)
    (hprime : ∀ i j, (source i j).Prime) (howner : ∀ i j, owner (source i j) = i)
    (hinj : ∀ i, Function.Injective (source i)) (C : Finset (Config S (J+1)))
    (hp : ∀ c ∈ C, ∀ i, (c.2 i).Prime) (ho : ∀ c ∈ C, ∀ i, owner (c.2 i) = i.1)
    (hnew : ∀ c ∈ C, ∀ (i : S) j, c.2 i ≠ source i.1 j)
    (Profiles : Finset ℕ) (hP : ∀ c ∈ C, profile source star c ∈ Profiles)
    (t : ℕ) (ht : 0 < t) (w tz tw : ℝ) (htz : (1:ℝ)/16 ≤ tz)
    (hε : 1000 * Real.exp (-w) < 1)
    (hpExp : ∀ c ∈ C, Real.exp w ≤ c.2 star)
    (hgood : ¬ BadDraw (fun _ : Unit => Profiles) (fun _ => t)
      (Int.fract (tw/tz)) (1000 * Real.exp (-w)) ())
    (recorded : (p : ℕ) → ZMod p × ZMod p)
    (hnear : ∀ c ∈ C, Nonempty (NearWitness (c.2 star) (fixedProduct source)
      (profile source star c * t : ℕ) tz tw (recorded (c.2 star)))) :
    Set.InjOn (fun c : Config S (J+1) => c.2 star) C := by
  apply pivot_inj_of_good_separation C (fun c => c.2 star) (profile source star)
    (fun a => point t a (Int.fract (tw/tz))) (lineAnchor (fixedProduct source) (tw/tz) recorded)
    (fun p => (256:ℝ)/p) (1000 * Real.exp (-w))
  · intro c hc
    obtain ⟨m⟩ := hnear c hc
    let : Fact (c.2 star).Prime := ⟨hp c hc star⟩
    rw [point_fract]
    have hn := original_reuse_not_dvd source owner hprime howner c.2
      (hp c hc) (ho c hc) (hnew c hc) star
    have H := good_row_anchor_of_nondvd (fixedProduct source) (profile source star c * t : ℕ)
      m.h m.j (recorded (c.2 star)).1 (recorded (c.2 star)).2 tz tw m.tq
      m.det_eq (fun H => hn (Int.natCast_dvd_natCast.mp H)) m.point_on_line
      htz m.t_nonneg m.t_le m.linear_height
    simpa only [point, lineAnchor, dite_eq_left (hp c hc star), Int.cast_natCast] using H
  · intro c hc d hd hne
    exact point_separated (fun _ : Unit => Profiles) (fun _ => t)
      (f := ()) ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩ hε ht hgood
      (hP c hc) (hP d hd) hne
  · intro c hc
    exact (anchor_radius_lt_separation _ w (hpExp c hc)).le
  · exact original_profile_pivot_injective star source owner hprime howner hinj C hp ho hnew

end NearInActualRows

section UniformClass
variable {ι T : Type*} [Fintype ι] [DecidableEq ι] {J : ℕ}

abbrev freshSpace (S : Finset ι) (B : ι → Finset ℕ) : Finset (FreshArray S) :=
  Fintype.piFinset (fun i : (univ \ S : Finset ι) => B i.1)

open scoped Classical in






theorem fixed_good_original_class_budget
    (S : Finset ι) (star : S) (N : ℕ)
    (B : ι → Finset ℕ) (V : ι → ℝ) (hV : ∀ i, 0 < V i)
    (hpB : ∀ i p, p ∈ B i → 0 < p)
    (hn : ∀ i, ∑ p ∈ B i, ((p : ℝ)*V i)⁻¹ = 1)
    (source : ι → Fin (J+1) → ℕ) (owner : ℕ → ι)
    (hprime : ∀ i j, (source i j).Prime) (howner : ∀ i j, owner (source i j) = i)
    (hinj : ∀ i, Function.Injective (source i))
    (E : Finset ℕ) (configs : FreshArray S → Finset (Config S (J+1)))
    (targets : FreshArray S → Config S (J+1) → Finset T)
    (cost : FreshArray S → Config S (J+1) → T → ℝ)
    (hActive : ∀ f ∈ freshSpace S B, ∀ c ∈ configs f, ∀ i : S, c.2 i ∈ E)
    (hp : ∀ f ∈ freshSpace S B, ∀ c ∈ configs f, ∀ i : S, (c.2 i).Prime)
    (ho : ∀ f ∈ freshSpace S B, ∀ c ∈ configs f, ∀ i : S, owner (c.2 i) = i.1)
    (hnew : ∀ f ∈ freshSpace S B, ∀ c ∈ configs f, ∀ (i : S) j, c.2 i ≠ source i.1 j)
    (Profiles : FreshArray S → Finset ℕ) (t : FreshArray S → ℕ)
    (hP : ∀ f ∈ freshSpace S B, ∀ c ∈ configs f, profile source star c ∈ Profiles f)
    (ht : ∀ f ∈ freshSpace S B, 0 < t f)
    (w tz tw : ℝ) (htz : (1:ℝ)/16 ≤ tz)
    (hε : 1000 * Real.exp (-w) < 1)
    (hpExp : ∀ f ∈ freshSpace S B, ∀ c ∈ configs f, Real.exp w ≤ c.2 star)
    (recorded : (p : ℕ) → ZMod p × ZMod p)
    (hnear : ∀ f ∈ freshSpace S B, ∀ c ∈ configs f,
      Nonempty (NearWitness (c.2 star) (fixedProduct source)
        (profile source star c * t f : ℕ) tz tw (recorded (c.2 star))))
    (hOutside : Int.fract (tw/tz) ∉ exceptionalSlopes (freshSpace S B) Profiles t
      (freshWeight S V) (1000 * Real.exp (-w)) (Real.exp (-w/4)))
    (hTarget : ∀ f ∈ freshSpace S B, ∀ c ∈ configs f, (targets f c).card ≤ N)
    (hCost : ∀ f ∈ freshSpace S B, ∀ c ∈ configs f, ∀ q ∈ targets f c,
      cost f c q ≤ (((∏ i, (V i)⁻¹) *
        (∏ i ∈ univ \ S, ((fullLabels S f c.2 i : ℝ)+1)⁻¹)) / ((J+1)^Fintype.card ι : ℕ))) :
    (∑ f ∈ freshSpace S B, ∑ c ∈ configs f, ∑ q ∈ targets f c, cost f c q) ≤
      (N : ℝ) * (∏ i ∈ S, (V i)⁻¹) *
        ((E.card : ℝ) / ((J+1)^Fintype.card ι : ℕ) + (E.card : ℝ)^S.card * Real.exp (-w/4)) := by
  let bad := BadDraw Profiles t (Int.fract (tw/tz)) (1000 * Real.exp (-w))
  apply nonempty_class_product_budget S star (J+1) N (Nat.succ_pos J) B V hV hpB hn
    E bad (Real.exp (-w/4)) configs targets cost hActive _ _ hTarget hCost
  · apply real_bad_mass_of_good_slope _ _ _ _ _ _ _ _ hOutside
    intro f _
    exact prod_nonneg fun i _ => inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (hV i.1).le)
  · intro f hf hgood
    exact original_good_draw_inj star source owner hprime howner hinj (configs f)
      (hp f hf) (ho f hf) (hnew f hf) (Profiles f) (hP f hf) (t f) (ht f hf)
      w tz tw htz hε (hpExp f hf) hgood recorded (hnear f hf)

end UniformClass

section ReversedSchur





theorem class_schur_through_reverse {I J : Type*}
    (rows : Finset I) (cols : Finset J)
    (K : I → J → ℂ) (Kreverse : J → I → ℂ)
    (hrev : ∀ i ∈ rows, ∀ j ∈ cols, Kreverse j i = star (K i j))
    (wi : I → ℝ) (wj : J → ℝ)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hwi : ∀ i ∈ rows, 0 < wi i) (hwj : ∀ j ∈ cols, 0 < wj j)
    (hr : ∀ i ∈ rows, ∑ j ∈ cols, ‖K i j‖ * wj j ≤ A * wi i)
    (hrr : ∀ j ∈ cols, ∑ i ∈ rows, ‖Kreverse j i‖ * wi i ≤ B * wj j)
    (x : J → ℂ) :
    Real.sqrt (V5.energy rows (V5.applyKernel cols K x)) ≤
      Real.sqrt (A*B) * Real.sqrt (V5.energy cols x) := by
  apply V5.weighted_schur_norm rows cols K wi wj A B hA hB hwi hwj hr
  intro j hj
  calc
    _ = ∑ i ∈ rows, ‖Kreverse j i‖ * wi i := by
      apply sum_congr rfl
      intro i hi
      rw [hrev i hi j hj, Complex.star_def, Complex.norm_conj]
    _ ≤ _ := hrr j hj

end ReversedSchur


end SmoothPred.V4
end


section







open Finset
open scoped BigOperators Matrix

namespace SmoothPred.V5

section CommonDraw
variable {P : Type*} [Fintype P] [DecidableEq P]



noncomputable def lineDrawMass (n : P → ℕ) : ℝ :=
  ∏ p, (n p : ℝ)⁻¹




theorem common_line_probability (n : P → ℕ) (hn : ∀ p, 0 < n p)
    (used : Finset P) (line : ∀ p, Fin (n p)) :
    (∑ a : (∀ p, Fin (n p)), if ∀ p ∈ used, a p = line p then lineDrawMass n else 0) =
      ∏ p ∈ used, (n p : ℝ)⁻¹ := by
  classical
  let S (p : P) : Finset (Fin (n p)) := if p ∈ used then {line p} else univ
  have he : (univ.filter (fun a : ∀ p, Fin (n p) => ∀ p ∈ used, a p = line p)) =
      Fintype.piFinset S := by
    ext a
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h p
      by_cases hp : p ∈ used
      · simpa only [S, hp, ite_true, mem_singleton] using h p hp
      · simp [S,hp]
    · intro h p hp
      simpa only [S, hp, ite_true, mem_singleton] using h p
  rw [← sum_filter,he]
  unfold lineDrawMass
  rw [← prod_univ_sum S (fun p (_ : Fin (n p)) => (n p : ℝ)⁻¹)]
  have H (p : P) :
      (∑ _i ∈ S p, ((n p : ℝ)⁻¹)) = if p ∈ used then (n p : ℝ)⁻¹ else 1 := by
    by_cases hp : p ∈ used
    · simp [S,hp]
    · simp [S,hp,nsmul_eq_mul, (Nat.cast_ne_zero.mpr (hn p).ne' : (n p : ℝ) ≠ 0)]
  simp_rw [H, ← Finset.prod_filter]
  simp




theorem path_line_probability {S : Type*} (n : P → ℕ) (hn : ∀ p, 0 < n p)
    (path : Finset S) (held : S → Finset P) (line : S → ∀ p, Fin (n p))
    (used : Finset P) (hused : ∀ p, p ∈ used ↔ ∃ s ∈ path, p ∈ held s)
    (q : ∀ p, Fin (n p))
    (hcompat : ∀ s ∈ path, ∀ p ∈ held s, line s p = q p) :
    (∑ a : (∀ p, Fin (n p)), if ∀ s ∈ path, ∀ p ∈ held s, a p = line s p
      then lineDrawMass n else 0) = ∏ p ∈ used, (n p : ℝ)⁻¹ := by
  classical
  trans ∑ a : (∀ p, Fin (n p)), if ∀ p ∈ used, a p = q p then lineDrawMass n else 0
  · apply sum_congr rfl
    intro a _
    have H : (∀ s ∈ path, ∀ p ∈ held s, a p = line s p) ↔ ∀ p ∈ used, a p = q p := by
      constructor
      · intro ha p hp
        obtain ⟨s,hs,hh⟩ := (hused p).mp hp
        exact (ha s hs p hh).trans (hcompat s hs p hh)
      · intro ha s hs p hp
        exact (ha p ((hused p).mpr ⟨s,hs,hp⟩)).trans (hcompat s hs p hp).symm
    simp only [H]
  · exact common_line_probability n hn used q

theorem incompatible_path_probability_zero {S : Type*} (n : P → ℕ)
    (path : Finset S) (held : S → Finset P) (line : S → ∀ p, Fin (n p))
    {s t : S} (hs : s ∈ path) (ht : t ∈ path)
    {p : P} (hps : p ∈ held s) (hpt : p ∈ held t) (hne : line s p ≠ line t p) :
    (∑ a : (∀ p, Fin (n p)), if ∀ s ∈ path, ∀ p ∈ held s, a p = line s p
      then lineDrawMass n else 0) = 0 := by
  classical
  apply sum_eq_zero
  intro a _
  have H : ¬ (∀ s ∈ path, ∀ p ∈ held s, a p = line s p) :=
    fun H => hne ((H s hs p hps).symm.trans (H t ht p hpt))
  simp only [H, ite_false]

end CommonDraw

section RootVector
variable {I : Type*} [Fintype I] [DecidableEq I]





theorem root_label_mass_le_one (B : I → Finset ℕ) (V : I → ℝ)
    (hV : ∀ i, 0 < V i) (hp : ∀ i p, p ∈ B i → 0 < p)
    (hMass : ∀ i, ∑ p ∈ B i, ((p : ℝ)*V i)⁻¹ = 1)
    (G : Finset (I → ℕ)) (hG : G ⊆ Fintype.piFinset B) :
    (∑ a ∈ G, ∏ i, (((a i : ℝ)+1)*V i)⁻¹) ≤ 1 := by
  calc
    _ ≤ ∑ a ∈ G, ∏ i, ((a i : ℝ)*V i)⁻¹ := by
      apply sum_le_sum
      intro a ha
      apply prod_le_prod₀
      · intro i _
        exact inv_nonneg.mpr (mul_nonneg (by positivity) (hV i).le)
      · intro i _
        have hi := hp i (a i) (Fintype.mem_piFinset.mp (hG ha) i)
        apply inv_anti₀ (mul_pos (by exact_mod_cast hi) (hV i))
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (hV i).le
    _ ≤ ∑ a ∈ Fintype.piFinset B, ∏ i, ((a i : ℝ)*V i)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg hG (fun a _ _ =>
        prod_nonneg (fun i _ => inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (hV i).le)))
    _ = _ := by
      rw [← prod_univ_sum B (fun i p => ((p : ℝ)*V i)⁻¹)]
      simp only [hMass, prod_const_one]

end RootVector

section TensorRegisters
variable {P : Type*} [Fintype P] [DecidableEq P]

abbrev LineArray (n : P → ℕ) := ∀ p, Fin (n p)

noncomputable def tensorMatrix {n : P → ℕ}
    (A : ∀ p, Matrix (Fin (n p)) (Fin (n p)) ℂ) :
    Matrix (LineArray n) (LineArray n) ℂ :=
  fun s t => ∏ p, A p (s p) (t p)



theorem tensorMatrix_mul {n : P → ℕ}
    (A B : ∀ p, Matrix (Fin (n p)) (Fin (n p)) ℂ) :
    tensorMatrix A * tensorMatrix B = tensorMatrix (fun p => A p * B p) := by
  ext x y
  simp only [tensorMatrix, Matrix.mul_apply, ← prod_mul_distrib]
  rw [Finset.prod_univ_sum (fun p => univ : ∀ p, Finset (Fin (n p)))
    (fun p q => A p (x p) q * B p q (y p))]
  simp only [Fintype.piFinset_univ]

omit [DecidableEq P] in
theorem tensorMatrix_zero_of_factor_zero {n : P → ℕ}
    (A : ∀ p, Matrix (Fin (n p)) (Fin (n p)) ℂ) (p : P) (hp : A p = 0) :
    tensorMatrix A = 0 := by
  ext x y
  apply Finset.prod_eq_zero (i := p) (mem_univ _)
  rw [hp]
  rfl


def fixedCoordinate {n : ℕ} (a : Fin n) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => if i = a ∧ j = a then 1 else 0

noncomputable def constFactor (n : P → ℕ) (held : Finset P) (fixed : LineArray n)
    (p : P) : Matrix (Fin (n p)) (Fin (n p)) ℂ :=
  if p ∈ held then fixedCoordinate (fixed p) else V3.meanProjector (n p)

noncomputable def nonconstFactor (n : P → ℕ) (held : Finset P)
    (p : P) : Matrix (Fin (n p)) (Fin (n p)) ℂ :=
  if p ∈ held then 0 else V3.centeredProjector (n p)

noncomputable def maskFactor (n : P → ℕ) (held : Finset P) (fixed : LineArray n)
    (E : Finset P) (p : P) : Matrix (Fin (n p)) (Fin (n p)) ℂ :=
  if p ∈ E then nonconstFactor n held p else constFactor n held fixed p





theorem tensor_mask_expansion (n : P → ℕ) (held : Finset P) (fixed : LineArray n) :
    (∑ E ∈ (univ : Finset P).powerset, tensorMatrix (maskFactor n held fixed E)) =
    tensorMatrix (fun p => if p ∈ held then fixedCoordinate (fixed p) else 1) := by
  classical
  ext x y
  simp only [Matrix.sum_apply, tensorMatrix]
  let f (p : P) : ℂ := nonconstFactor n held p (x p) (y p)
  let g (p : P) : ℂ := constFactor n held fixed p (x p) (y p)
  calc
    _ = ∑ E ∈ (univ : Finset P).powerset,
      (∏ p ∈ E, f p) * ∏ p ∈ univ \ E, g p := by
      apply sum_congr rfl
      intro E hE
      have H : ∏ p, (if p ∈ E then f p else g p) =
          (∏ p ∈ E, f p) * ∏ p ∈ univ \ E, g p := by
        simpa only [Finset.piecewise, univ_inter] using
          (Finset.prod_piecewise (univ : Finset P) E f g)
      simpa only [maskFactor, f, g, Matrix.ite_apply] using H
    _ = ∏ p, (f p + g p) := (Finset.prod_add f g univ).symm
    _ = _ := by
      apply prod_congr rfl
      intro p _
      by_cases hp : p ∈ held
      · simp [f,g,constFactor,nonconstFactor,hp]
      · simp only [f, g, constFactor, nonconstFactor, hp, ite_false, V3.centeredProjector,
          Matrix.sub_apply, sub_add_cancel]





theorem mask_transition_released
    (n : P → ℕ) (hn : ∀ p, 0 < n p)
    (rowHeld colHeld rowE colE : Finset P) (rowFixed colFixed : LineArray n)
    (hrow : Disjoint rowHeld rowE)
    (h : tensorMatrix (maskFactor n rowHeld rowFixed rowE) *
      tensorMatrix (maskFactor n colHeld colFixed colE) ≠ 0) :
    rowE ⊆ colE ∪ (colHeld \ rowHeld) := by
  intro p hp
  have hrn : p ∉ rowHeld := fun hh => (disjoint_left.mp hrow hh hp)
  by_contra hbad
  have hcn : p ∉ colE := fun hc => hbad (mem_union_left _ hc)
  have hfh : p ∉ colHeld := fun hh => hbad (mem_union_right _ (mem_sdiff.mpr ⟨hh,hrn⟩))
  apply h
  rw [tensorMatrix_mul]
  apply tensorMatrix_zero_of_factor_zero _ p
  simp only [maskFactor, hp, hrn, hcn, hfh, ite_true, ite_false, constFactor, nonconstFactor,
    V3.centeredProjector, sub_mul, one_mul, V3.meanProjector_mul_mean _ (hn p), sub_self]



theorem mask_transition_rank_bound
    (n : P → ℕ) (hn : ∀ p, 0 < n p)
    (rowHeld colHeld rowE colE : Finset P) (rowFixed colFixed : LineArray n)
    (hrow : Disjoint rowHeld rowE) (K : ℕ) (hK : (colHeld \ rowHeld).card ≤ K)
    (h : tensorMatrix (maskFactor n rowHeld rowFixed rowE) *
      tensorMatrix (maskFactor n colHeld colFixed colE) ≠ 0) :
    rowE.card ≤ colE.card+K := by
  have hsub := mask_transition_released n hn rowHeld colHeld rowE colE rowFixed colFixed hrow h
  exact ((card_le_card hsub).trans (card_union_le _ _)).trans (Nat.add_le_add_left hK _)

private theorem coord_mean_centered_zero (n : ℕ) (hn : 0 < n) :
    V3.meanProjector n * V3.centeredProjector n = 0 := by
  simp only [V3.centeredProjector, mul_sub, mul_one, V3.meanProjector_mul_mean n hn, sub_self]

private theorem coord_centered_mean_zero (n : ℕ) (hn : 0 < n) :
    V3.centeredProjector n * V3.meanProjector n = 0 := by
  simp only [V3.centeredProjector, sub_mul, one_mul, V3.meanProjector_mul_mean n hn, sub_self]




theorem tensor_distinct_masks_orthogonal
    (n : P → ℕ) (hn : ∀ p, 0 < n p) (held E F : Finset P)
    (fixed : LineArray n) (hne : E ≠ F) :
    tensorMatrix (maskFactor n held fixed E) * tensorMatrix (maskFactor n held fixed F) = 0 := by
  classical
  obtain ⟨p,hp⟩ : ∃ p, ¬ (p ∈ E ↔ p ∈ F) := by
    by_contra! hh
    exact hne (Finset.ext_iff.mpr hh)
  rw [tensorMatrix_mul]
  apply tensorMatrix_zero_of_factor_zero _ p
  by_cases hE : p ∈ E <;> by_cases hF : p ∈ F
  · exact (hp (by simp [hE,hF])).elim
  · by_cases hheld : p ∈ held <;>
      simp [maskFactor, constFactor, nonconstFactor, hE, hF, hheld, coord_centered_mean_zero, hn p]
  · by_cases hheld : p ∈ held <;>
      simp [maskFactor, constFactor, nonconstFactor, hE, hF, hheld, coord_mean_centered_zero, hn p]
  · exact (hp (by simp [hE,hF])).elim

noncomputable def tensorVector {n : P → ℕ} (v : ∀ p, Fin (n p) → ℂ) (x : LineArray n) : ℂ :=
  ∏ p, v p (x p)



theorem tensor_act {n : P → ℕ}
    (A : ∀ p, Matrix (Fin (n p)) (Fin (n p)) ℂ)
    (v : ∀ p, Fin (n p) → ℂ) (x : LineArray n) :
    (∑ y : LineArray n, tensorMatrix A x y * tensorVector v y) =
      ∏ p, ∑ j : Fin (n p), A p (x p) j * v p j := by
  classical
  simp only [tensorMatrix, tensorVector, ← prod_mul_distrib]
  rw [Finset.prod_univ_sum (fun p => univ : ∀ p, Finset (Fin (n p)))
    (fun p j => A p (x p) j * v p j), Fintype.piFinset_univ]




noncomputable def endpointFactor (n : P → ℕ) (held : Finset P) (fixed : LineArray n)
    (p : P) (j : Fin (n p)) : ℂ :=
  if p ∈ held then
    if j = fixed p then V3.constantCoordinate (n p) j else 0
  else V3.constantCoordinate (n p) j

private theorem centered_kills_constant (n : ℕ) (hn : 0 < n) (i : Fin n) :
    (∑ j : Fin n, V3.centeredProjector n i j * V3.constantCoordinate n j) = 0 := by
  let c := V3.constantCoordinate n i
  have hC (j : Fin n) : V3.constantCoordinate n j = c := rfl
  simp only [hC, ← sum_mul]
  simp only [V3.centeredProjector, Matrix.sub_apply, V3.meanProjector, sum_sub_distrib,
    Matrix.one_apply, sum_ite_eq, mem_univ, ite_true, sum_const, nsmul_eq_mul]
  simp [(Nat.cast_ne_zero.mpr hn.ne' : (n : ℂ) ≠ 0)]




theorem endpoint_nonconstant_mask_zero (n : P → ℕ) (hn : ∀ p, 0 < n p)
    (held E : Finset P) (fixed : LineArray n) (hE : E.Nonempty) (x : LineArray n) :
    (∑ a : LineArray n,
      tensorMatrix (maskFactor n held fixed E) x a *
      tensorVector (endpointFactor n held fixed) a) = 0 := by
  rw [tensor_act]
  obtain ⟨p,hp⟩ := hE
  apply Finset.prod_eq_zero (i := p) (mem_univ _)
  by_cases hh : p ∈ held
  · simp [maskFactor, hp, nonconstFactor, hh]
  · simpa only [maskFactor, nonconstFactor, endpointFactor, hp, hh, ite_true, ite_false] using
      centered_kills_constant (n p) (hn p) (x p)

end TensorRegisters


section Moment
variable {S : Type*}

private theorem iter_eq_d7 (states : Finset S) (T : S → S → ℂ)
    (x : S → ℂ) (r : ℕ) :
    V3.iter states T x r = ((D7.applyKernel states T)^[r]) x := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [V3.iter, Function.iterate_succ_apply', ih]
    rfl

private theorem pairing_swap_iterate (states : Finset S) (T : S → S → ℂ)
    (w : S → ℝ)
    (hsym : ∀ s ∈ states, ∀ t ∈ states,
      (w s : ℂ) * T s t = (w t : ℂ) * star (T t s))
    (r : ℕ) (v x : S → ℂ) :
    D7.wpair states w (((D7.applyKernel states T)^[r]) v) x =
      D7.wpair states w v (((D7.applyKernel states T)^[r]) x) := by
  induction r generalizing x with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', D7.kernel_symmetric states T w hsym, ih,
      ← Function.iterate_succ_apply]

private theorem self_pair_counting_energy (states : Finset S) (mass : ℝ) (x : S → ℂ) :
    D7.wpair states (fun _ => mass) x x = ((mass * energy states x : ℝ) : ℂ) := by
  rw [energy, mul_sum, Complex.ofReal_sum, D7.wpair]
  apply sum_congr rfl
  intro j _
  rw [Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, Complex.star_def]
  ring






theorem even_moment_exact_rank_cut (states : Finset S) (T : S → S → ℂ)
    (rank : S → ℕ) (K R : ℕ) (mass : ℝ) (x : S → ℂ)
    (hT : ∀ s ∈ states, ∀ t ∈ states, T s t = star (T t s))
    (hRise : V3.boundedRise states rank T K)
    (hzero : V3.below states rank x 0) :
    D7.wpair states (fun _ => mass) x ((D7.applyKernel states T)^[2*R] x) =
      ((mass * energy states (V3.iter states (V3.cutKernel rank (R*K) T) x R) : ℝ) : ℂ) := by
  have hbal := D7.constant_weight_balanced states T mass hT
  have Heq := V3.iter_cut_eq states rank T K hRise x hzero (r := R) (R := R) le_rfl
  rw [two_mul, Function.iterate_add_apply,
    ← pairing_swap_iterate states T (fun _ => mass) hbal R, self_pair_counting_energy,
    ← iter_eq_d7]
  congr 2
  apply sum_congr rfl
  intro s hs
  rw [Heq hs]






theorem model_moment_norm_le (states : Finset S) (T : S → S → ℂ)
    (rank : S → ℕ) (K R : ℕ) (mass ε : ℝ) (x : S → ℂ)
    (hmass : 0 ≤ mass) (_hε : 0 ≤ ε)
    (hT : ∀ s ∈ states, ∀ t ∈ states, T s t = star (T t s))
    (hRise : V3.boundedRise states rank T K) (hzero : V3.below states rank x 0)
    (hinit : mass * energy states x ≤ 1)
    (hcut : ∀ v, energy states (V3.act states (V3.cutKernel rank (R*K) T) v) ≤
      ε^2 * energy states v) :
    ‖D7.wpair states (fun _ => mass) x ((D7.applyKernel states T)^[2*R] x)‖ ≤ ε^(2*R) := by
  let Kc := V3.cutKernel rank (R*K) T
  have hb (r : ℕ) : energy states (V3.iter states Kc x r) ≤ (ε^2)^r * energy states x := by
    induction r with
    | zero => simp only [V3.iter, pow_zero, one_mul, le_refl]
    | succ r ih =>
      rw [V3.iter,pow_succ]
      calc
        _ ≤ ε^2 * energy states (V3.iter states Kc x r) := hcut _
        _ ≤ ε^2 * ((ε^2)^r * energy states x) :=
          mul_le_mul_of_nonneg_left ih (sq_nonneg _)
        _ = _ := by ring
  have hnon : 0 ≤ mass*energy states (V3.iter states Kc x R) :=
    mul_nonneg hmass (sum_nonneg (fun s _ => sq_nonneg _))
  rw [even_moment_exact_rank_cut states T rank K R mass x hT hRise hzero]
  change ‖(↑(mass * energy states (V3.iter states Kc x R)) : ℂ)‖ ≤ _
  rw [Complex.norm_of_nonneg hnon, pow_mul]
  calc
    _ ≤ mass * ((ε^2)^R * energy states x) := mul_le_mul_of_nonneg_left (hb R) hmass
    _ = (ε^2)^R * (mass * energy states x) := by ring
    _ ≤ (ε^2)^R * 1 := mul_le_mul_of_nonneg_left hinit (pow_nonneg (sq_nonneg _) _)
    _ = _ := mul_one _





theorem averaged_moment_error_ledger {F : Type*} (roots : Finset F)
    (μ : F → ℝ) (hμ : ∀ a ∈ roots, 0 ≤ μ a) (bound ε err : ℝ) (R : ℕ)
    (hε : 0 ≤ ε) (hb : ∑ a ∈ roots, μ a ≤ bound) (M : F → ℂ)
    (hM : ∀ a ∈ roots, ‖M a‖ ≤ ε^(2*R))
    (actual : ℂ) (hroot : ‖actual - ∑ a ∈ roots, (μ a : ℂ)*M a‖ ≤ err) :
    ‖actual‖ ≤ bound * ε^(2*R) + err := by
  let modeled : ℂ := ∑ a ∈ roots, (μ a : ℂ)*M a
  have hmodel : ‖modeled‖ ≤ bound * ε^(2*R) := by
    calc
      _ ≤ ∑ a ∈ roots, ‖(μ a : ℂ)*M a‖ := norm_sum_le _ _
      _ ≤ ∑ a ∈ roots, μ a * ε^(2*R) := by
        apply sum_le_sum
        intro a ha
        rw [Complex.norm_mul, Complex.norm_of_nonneg (hμ a ha)]
        exact mul_le_mul_of_nonneg_left (hM a ha) (hμ a ha)
      _ = (∑ a ∈ roots, μ a) * ε^(2*R) := by rw [sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hb (pow_nonneg hε _)
  calc
    ‖actual‖ = ‖modeled + (actual-modeled)‖ := by rw [add_sub_cancel]
    _ ≤ ‖modeled‖ + ‖actual-modeled‖ := norm_add_le _ _
    _ ≤ _ := add_le_add hmodel hroot

end Moment

section ClassSum
variable {S : Type*}

noncomputable def finiteVector (states : Finset S) (x : S → ℂ) :
    EuclideanSpace ℂ states := WithLp.toLp 2 (fun s => x s.1)

theorem root_energy_eq_norm (states : Finset S) (x : S → ℂ) :
    Real.sqrt (energy states x) = ‖finiteVector states x‖ := by
  rw [EuclideanSpace.norm_eq,energy,← Finset.sum_coe_sort]
  rfl




theorem root_energy_sum_le {C : Type*} (states : Finset S) (classes : Finset C)
    (v : C → S → ℂ) :
    Real.sqrt (energy states (fun s => ∑ c ∈ classes, v c s)) ≤
      ∑ c ∈ classes, Real.sqrt (energy states (v c)) := by
  simp only [root_energy_eq_norm]
  have H : finiteVector states (fun s => ∑ c ∈ classes, v c s) =
      ∑ c ∈ classes, finiteVector states (v c) := by
    unfold finiteVector
    rw [← WithLp.toLp_sum]
    congr 1
    funext s
    simp
  rw [H]
  exact norm_sum_le _ _



theorem root_energy_sub_le (states : Finset S) (u v : S → ℂ) :
    Real.sqrt (energy states (fun s => u s - v s)) ≤
      Real.sqrt (energy states u) + Real.sqrt (energy states v) := by
  simp only [root_energy_eq_norm]
  have H : finiteVector states (fun s => u s - v s) =
      finiteVector states u - finiteVector states v := rfl
  rw [H]
  exact norm_sub_le _ _









theorem compressed_class_sum_energy {C : Type*}
    (states : Finset S) (classes : Finset C)
    (operator : (S → ℂ) → (S → ℂ))
    (classKernel : C → S → S → ℂ)
    (inFrame outFrame : C → (S → ℂ) → (S → ℂ))
    (wi wj : C → S → ℝ) (A B : C → ℝ)
    (hA : ∀ c ∈ classes, 0 ≤ A c) (hB : ∀ c ∈ classes, 0 ≤ B c)
    (hwi : ∀ c ∈ classes, ∀ i ∈ states, 0 < wi c i)
    (hwj : ∀ c ∈ classes, ∀ j ∈ states, 0 < wj c j)
    (hrow : ∀ c ∈ classes, ∀ i ∈ states,
      ∑ j ∈ states, ‖classKernel c i j‖ * wj c j ≤ A c * wi c i)
    (hcol : ∀ c ∈ classes, ∀ j ∈ states,
      ∑ i ∈ states, ‖classKernel c i j‖ * wi c i ≤ B c * wj c j)
    (hin : ∀ c ∈ classes, ∀ v, Real.sqrt (energy states (inFrame c v)) ≤ Real.sqrt (energy states v))
    (hout : ∀ c ∈ classes, ∀ v, Real.sqrt (energy states (outFrame c v)) ≤ Real.sqrt (energy states v))
    (x : S → ℂ) (err : S → ℂ) (d : ℝ) (hd : 0 ≤ d)
    (herr : Real.sqrt (energy states err) ≤ d * Real.sqrt (energy states x))
    (hdecomp : operator x = fun s => (∑ c ∈ classes,
      outFrame c (applyKernel states (classKernel c) (inFrame c x)) s) - err s) :
    energy states (operator x) ≤
      ((∑ c ∈ classes, Real.sqrt (A c * B c)) + d)^2 * energy states x := by
  let z (c : C) := outFrame c (applyKernel states (classKernel c) (inFrame c x))
  let D := (∑ c ∈ classes, Real.sqrt (A c * B c)) + d
  have hD : 0 ≤ D := add_nonneg (sum_nonneg fun _ _ => Real.sqrt_nonneg _) hd
  have hnon : 0 ≤ energy states x := sum_nonneg fun _ _ => sq_nonneg _
  have hz (c) (hc : c ∈ classes) :
      Real.sqrt (energy states (z c)) ≤ Real.sqrt (A c*B c) * Real.sqrt (energy states x) :=
    (hout c hc _).trans ((weighted_schur_norm states states (classKernel c) (wi c) (wj c)
      (A c) (B c) (hA c hc) (hB c hc) (hwi c hc) (hwj c hc) (hrow c hc) (hcol c hc) _).trans
      (mul_le_mul_of_nonneg_left (hin c hc x) (Real.sqrt_nonneg _)))
  have hnorm : Real.sqrt (energy states (operator x)) ≤ D * Real.sqrt (energy states x) := by
    rw [hdecomp]
    calc
      _ ≤ Real.sqrt (energy states (fun s => ∑ c ∈ classes, z c s)) +
          Real.sqrt (energy states err) := root_energy_sub_le _ _ _
      _ ≤ (∑ c ∈ classes, Real.sqrt (energy states (z c))) +
          d * Real.sqrt (energy states x) := add_le_add (root_energy_sum_le _ _ _) herr
      _ ≤ _ := by
        unfold D
        rw [add_mul,sum_mul]
        exact add_le_add (sum_le_sum hz) le_rfl
  have hOut : 0 ≤ energy states (operator x) := sum_nonneg fun _ _ => sq_nonneg _
  have H := pow_le_pow_left₀ (Real.sqrt_nonneg _) hnorm 2
  rw [Real.sq_sqrt hOut, mul_pow, Real.sq_sqrt hnon] at H
  exact H

end ClassSum


end SmoothPred.V5
end

end


section
open Finset Set
open scoped BigOperators
noncomputable section
namespace SmoothPred.V2.Intrinsic
open SmoothPred.D5 SmoothPred.V5

variable {n R K J P : ℕ}

def PrimeTag (P : ℕ) := {p : Fin (P+1) // p.val.Prime}

instance : Fintype (PrimeTag P) := by
  unfold PrimeTag
  infer_instance

instance : DecidableEq (PrimeTag P) := by
  unfold PrimeTag
  infer_instance

def tagValue (p : PrimeTag P) : ℕ := p.1.val

theorem tag_prime (p : PrimeTag P) : (tagValue p).Prime := p.2

abbrev tagSize (p : PrimeTag P) : ℕ := tagValue p+1

theorem tagValue_inj : Function.Injective (tagValue (P:=P)) :=
  fun _ _ h => Subtype.ext (Fin.ext h)

def tagOf (p : ℕ) (hP : p ≤ P) (hp : p.Prime) : PrimeTag P :=
  ⟨⟨p,Nat.lt_succ_of_le hP⟩,hp⟩

instance (p : PrimeTag P) : NeZero (tagValue p) := ⟨(tag_prime p).ne_zero⟩
instance (p : PrimeTag P) : Fact ((tagValue p).Prime) := ⟨tag_prime p⟩

abbrev Draw (P : ℕ) := V5.LineArray (tagSize (P:=P))

def tagLine (p : PrimeTag P) (z : Point) : Fin (tagSize p) :=
  Fintype.equivFinOfCardEq
    (L5Transition.ProjectiveLine.registered_line_card (tagValue p))
    (L5Transition.ProjectiveLine.line ((z.1:ZMod (tagValue p)),(z.2:ZMod (tagValue p))))

private theorem cast_prim_ne_zero (p : PrimeTag P) {z : Point} (hz : IsCoprime z.1 z.2) :
    ((z.1:ZMod (tagValue p)),(z.2:ZMod (tagValue p))) ≠ (0,0) := by
  have : Fact (1 < tagValue p) := ⟨(tag_prime p).one_lt⟩
  rintro he
  obtain ⟨a,b,h⟩ := hz
  have h1 : (z.1:ZMod (tagValue p))=0 := congrArg Prod.fst he
  have h2 : (z.2:ZMod (tagValue p))=0 := congrArg Prod.snd he
  have h' := congrArg (fun x : ℤ => (x:ZMod (tagValue p))) h
  simp only [Int.cast_add,Int.cast_mul,Int.cast_one,h1,h2,mul_zero,add_zero] at h'
  exact zero_ne_one h'



theorem tagLine_eq_iff (p : PrimeTag P) {z w : Point}
    (hz : IsCoprime z.1 z.2) (hw : IsCoprime w.1 w.2) :
    tagLine p z = tagLine p w ↔ (crossV z w:ZMod (tagValue p)) = 0 := by
  unfold tagLine
  rw [Equiv.apply_eq_iff_eq,L5Transition.ProjectiveLine.line_eq_iff
    (cast_prim_ne_zero p hz) (cast_prim_ne_zero p hw)]
  simp only [crossV,Int.cast_sub,Int.cast_mul]

def usedTags (c : (D5.Code n R K (J+1) P)) : Finset (PrimeTag P) :=
  Finset.univ.filter (fun p => tagValue p ∈ alphabet c)

def heldTags (c : (D5.Code n R K (J+1) P)) (j : ℕ) : Finset (PrimeTag P) :=
  Finset.univ.filter (fun p => tagValue p ∈ active c j)

def pathLine (c : (D5.Code n R K (J+1) P)) (j : ℕ) (p : PrimeTag P) : Fin (tagSize p) :=
  tagLine p (vertex c j)

theorem usedTags_iff (c : (D5.Code n R K (J+1) P)) (p : PrimeTag P) :
    p ∈ usedTags c ↔ ∃ j ∈ range (n+1), p ∈ heldTags c j := by
  simp only [usedTags,heldTags,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_range,
    Nat.lt_succ_iff,alphabet_occurs]

def lineDrawAllows (c : (D5.Code n R K (J+1) P)) (a : Draw P) : Prop :=
  ∀ j ∈ range (n+1), ∀ p ∈ heldTags c j, a p = pathLine c j p

theorem usedTag_mass_eq (c : (D5.Code n R K (J+1) P)) (hprime : ∀ p ∈ alphabet c, p.Prime) :
    (∏ p ∈ usedTags c, (tagSize p:ℝ)⁻¹) = lineMass c := by
  unfold lineMass
  refine Finset.prod_bij (fun p _ => tagValue p) ?_ ?_ ?_ ?_
  · intro p hp
    exact (Finset.mem_filter.mp hp).2
  · intro p _ r _ he
    exact tagValue_inj he
  · intro p hp
    let t := tagOf p (alphabet_range c hp).2 (hprime p hp)
    exact ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩,rfl⟩
  · intro p hp
    simp only [tagSize,Nat.cast_succ]

theorem compatible_of_lineDrawAllows {c : (D5.Code n R K (J+1) P)}
    (hprim : ∀ j ≤ n, IsCoprime (vertex c j).1 (vertex c j).2)
    (hprime : ∀ p ∈ alphabet c, p.Prime)
    (a : Draw P) (ha : lineDrawAllows c a) : Compatible c := by
  intro p hp j hj hact
  let t := tagOf p (alphabet_range c hp).2 (hprime p hp)
  have hrep := rep_occurs c hp
  have h₁ : rep c p ∈ range (n+1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hrep.1)
  have h₂ : j ∈ range (n+1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
  have ht₁ : t ∈ heldTags c (rep c p) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hrep.2⟩
  have ht₂ : t ∈ heldTags c j := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hact⟩
  have h := (ha _ h₁ _ ht₁).symm.trans (ha _ h₂ _ ht₂)
  exact (tagLine_eq_iff t (hprim _ hrep.1) (hprim _ hj)).mp h

open scoped Classical in


theorem intrinsic_line_probability {c : (D5.Code n R K (J+1) P)}
    (hprim : ∀ j ≤ n, IsCoprime (vertex c j).1 (vertex c j).2)
    (hprime : ∀ p ∈ alphabet c, p.Prime) :
    (∑ a : Draw P, if lineDrawAllows c a then lineDrawMass (tagSize (P:=P)) else 0) =
      if Compatible c then lineMass c else 0 := by
  classical
  by_cases hc : Compatible c
  · rw [ite_eq_left hc,← usedTag_mass_eq c hprime]
    have hcompat : ∀ j ∈ range (n+1), ∀ p ∈ heldTags c j,
        pathLine c j p = pathLine c (rep c (tagValue p)) p := by
      intro j hj p hp
      have h₁ := (Finset.mem_filter.mp hp).2
      have h₂ := active_subset c j h₁
      have h₃ := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      have hrep := (rep_occurs c h₂).1
      exact ((tagLine_eq_iff p (hprim _ hrep) (hprim j h₃)).mpr
        (hc _ h₂ j h₃ h₁)).symm
    refine Eq.trans ?_ (path_line_probability tagSize (fun _ => Nat.succ_pos _)
      (range (n+1)) (heldTags c) (pathLine c) (usedTags c) (usedTags_iff c)
      (fun p => pathLine c (rep c (tagValue p)) p) hcompat)
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : lineDrawAllows c a
    · rw [ite_eq_left ha,ite_eq_left (show ∀ j ∈ range (n+1), ∀ p ∈ heldTags c j,
        a p = pathLine c j p from ha)]
    · rw [ite_eq_right ha,ite_eq_right (show ¬ (∀ j ∈ range (n+1), ∀ p ∈ heldTags c j,
        a p = pathLine c j p) from ha)]
  · rw [ite_eq_right hc]
    apply Finset.sum_eq_zero
    intro a _
    exact ite_eq_right (fun ha => hc (compatible_of_lineDrawAllows hprim hprime a ha))

end SmoothPred.V2.Intrinsic
end

end


section
open Finset Set
open scoped BigOperators
noncomputable section
namespace SmoothPred.V2.Intrinsic
open SmoothPred.D5 SmoothPred.D2 SmoothPred.D5.PhysicalWalk
open SmoothPred.V2.Walk

variable {n R K J P : ℕ}

def boxedStates (R P K J : ℕ) : Finset (D5.PhysicalState K J) :=
  ((Finset.univ : Finset (Fin (2*R+1) × Fin (2*R+1))).image
    (fun x => (signedCoord R x.1,signedCoord R x.2))) ×ˢ
  ((Finset.univ : Finset (Fin K → Fin (J+1) → Fin P)).image
    (fun a i m => (a i m).val+1))

theorem mem_boxedStates (s : (D5.PhysicalState K J)) :
    s ∈ boxedStates R P K J ↔ s.1.1.natAbs ≤ R ∧ s.1.2.natAbs ≤ R ∧
      (∀ i m, 0 < s.2 i m ∧ s.2 i m ≤ P) := by
  classical
  rw [boxedStates,Finset.mem_product,Finset.mem_image,Finset.mem_image]
  constructor
  · rintro ⟨⟨x,_,hx⟩,⟨a,_,ha⟩⟩
    have h₁ := congrArg Prod.fst hx
    have h₂ := congrArg Prod.snd hx
    refine ⟨h₁ ▸ signedCoord_bound x.1, h₂ ▸ signedCoord_bound x.2,?_⟩
    intro i m
    have he : (a i m).val+1 = s.2 i m := congrFun (congrFun ha i) m
    rw [← he]
    exact ⟨Nat.succ_pos _, (a i m).isLt⟩
  · rintro ⟨hx,hy,ha⟩
    have hxy {x : ℤ} (h : x.natAbs ≤ R) : signedCoord R (encodeCoord x h) = x := by
      unfold signedCoord encodeCoord
      simp only
      omega
    refine ⟨⟨(encodeCoord _ hx, encodeCoord _ hy),Finset.mem_univ _,Prod.ext (hxy hx) (hxy hy)⟩,
      ⟨(fun i m => encodeLabel _ (ha i m)),Finset.mem_univ _,?_⟩⟩
    funext i m
    unfold encodeLabel
    simp only
    have h := (ha i m).1
    omega


def lineHit (draw : Draw P) (s : (D5.PhysicalState K J)) : Prop :=
  ∀ p : PrimeTag P, (∃ i m, s.2 i m=tagValue p) → draw p = tagLine p s.1

def modelStates (R : ℕ) (gate : (D5.PhysicalState K J) → Prop) (draw : Draw P) : Finset (D5.PhysicalState K J) := by
  classical
  exact (boxedStates R P K J).filter fun s =>
    IsCoprime s.1.1 s.1.2 ∧ gate s ∧ lineHit draw s

theorem mem_modelStates (R : ℕ) (gate : (D5.PhysicalState K J) → Prop) (draw : Draw P) (s : (D5.PhysicalState K J)) :
    s ∈ modelStates R gate draw ↔
      s ∈ boxedStates R P K J ∧ IsCoprime s.1.1 s.1.2 ∧ gate s ∧ lineHit draw s := by
  classical
  simp [modelStates]

def identityRows : RootRows := ⟨(1,0),(0,1)⟩

lemma identityRows_canonical : canonical (start identityRows) (complement identityRows) := by
  norm_num [identityRows,start,complement,canonical,unitRow]

lemma identity_place (z : Point) : place (start identityRows) (complement identityRows) z = z := by
  simp [identityRows,start,complement,place]

def modelPath (c : (D5.Code n R K (J+1) P)) : (D5.PhysicalPath n K (J+1)) := rootPath c identityRows

lemma modelPath_start (c : (D5.Code n R K (J+1) P)) : (modelPath c).start = (1,0) := rfl

lemma modelPath_pos (c : (D5.Code n R K (J+1) P)) {j : ℕ} (hj : j ≤ n) :
    (modelPath c).pos j = vertex c j := by
  rw [modelPath,rootPath_pos _ _ hj,identity_place]

lemma modelPath_state (c : (D5.Code n R K (J+1) P)) {j : ℕ} (hj : j ≤ n) :
    stateAt (modelPath c) j = (vertex c j,listAt c j) :=
  Prod.ext (modelPath_pos c hj) (rootPath_labels c identityRows j)

lemma modelPath_data (c : (D5.Code n R K (J+1) P)) : (modelPath c).data = decodeRecord c := by
  unfold modelPath rootPath PhysicalPath.fromIndex
  simp only [rootIndex,PhysicalPath.startOf,PhysicalPath.complementOf]
  simp [identityRows,place,decodeRecord]

def modelCodes (states : Finset (D5.PhysicalState K J)) (Bands : Fin K → Set ℕ)
    (box shared : ℕ → Prop) : Finset (D5.Code n R K (J+1) P) := by
  classical
  exact (codes Bands (slotEdge box shared)).filter (fun c => present states c identityRows)

theorem mem_modelCodes {states : Finset (D5.PhysicalState K J)} {Bands : Fin K → Set ℕ}
    {box shared : ℕ → Prop} {c : (D5.Code n R K (J+1) P)} :
    c ∈ modelCodes states Bands box shared ↔
      Legal c Bands (slotEdge box shared) ∧ present states c identityRows := by
  classical
  simp only [modelCodes,Finset.mem_filter,mem_codes]

theorem modelPath_mem_iff (states : Finset (D5.PhysicalState K J)) (Bands : Fin K → Set ℕ)
    (box shared : ℕ → Prop)
    (hPrim : ∀ s ∈ states, IsCoprime s.1.1 s.1.2)
    (c : (D5.Code n R K (J+1) P)) :
    modelPath c ∈ paths states (admissibleChoices P Bands box shared) n ↔
      c ∈ modelCodes states Bands box shared := by
  rw [mem_modelCodes,mem_paths_iff (admissibleChoices_respectsLists _ _ _ _)]
  have hclose : (modelPath c).Closed ↔ vertex c n = (1,0) :=
    PhysicalPath.closed_fromIndex _ identityRows_canonical
  rw [hclose]
  constructor
  · rintro ⟨hc,hS,hE⟩
    have hstep j := (admissible_at_rootPath Bands box shared c identityRows
      identityRows_canonical.1 j).mp (hE j)
    refine ⟨⟨hc,?_,fun j => (hstep j).1,fun j => (hstep j).2⟩,hS⟩
    intro j hj
    have h := hPrim _ (hS j hj)
    rw [modelPath_state c hj] at h
    exact h
  · rintro ⟨hc,hS⟩
    exact ⟨hc.closed,hS, fun j =>
      (admissible_at_rootPath Bands box shared c identityRows identityRows_canonical.1 j).mpr
        ⟨hc.slots j,hc.edge j⟩⟩



theorem modelCodes_gate_iff (hR : 1 ≤ R) (gate : (D5.PhysicalState K J) → Prop) (draw : Draw P)
    (Bands : Fin K → Set ℕ) (box shared : ℕ → Prop) (c : (D5.Code n R K (J+1) P)) :
    c ∈ modelCodes (modelStates R gate draw) Bands box shared ↔
      Legal c Bands (slotEdge box shared) ∧
      (∀ j ≤ n, gate (vertex c j,listAt c j)) ∧ lineDrawAllows c draw := by
  rw [mem_modelCodes]
  refine and_congr_right fun hc => ?_
  have hBox {j : ℕ} (hj : j ≤ n) : (vertex c j,listAt c j) ∈ boxedStates R P K J := by
    apply (mem_boxedStates _).mpr
    have hz : (vertex c j).1.natAbs ≤ R ∧ (vertex c j).2.natAbs ≤ R := by
      cases j with
      | zero => simp [vertex,hR]
      | succ k =>
        rw [vertex,dite_eq_left (show k < n by omega)]
        exact ⟨signedCoord_bound _,signedCoord_bound _⟩
    exact ⟨hz.1,hz.2,fun i m => alphabet_range c (list_mem c j i m)⟩
  have hLine (j : ℕ) :
      lineHit draw (vertex c j,listAt c j) ↔
        ∀ p ∈ heldTags c j, draw p = pathLine c j p := by
    simp only [lineHit,heldTags,Finset.mem_filter,Finset.mem_univ,true_and,pathLine]
    refine forall_congr' fun p => ?_
    have heq : (∃ i m, listAt c j i m = tagValue p) ↔ tagValue p ∈ active c j := by
      constructor
      · rintro ⟨i,m,he⟩
        exact Finset.mem_image.mpr ⟨(i,m),Finset.mem_univ _,he⟩
      · intro hp
        obtain ⟨⟨i,m⟩,_,he⟩ := Finset.mem_image.mp hp
        exact ⟨i,m,he⟩
    rw [heq]
  change (∀ j ≤ n, stateAt (modelPath c) j ∈ modelStates R gate draw) ↔ _
  constructor
  · intro h
    have h' (j : ℕ) (hj : j ≤ n) := h j hj
    refine ⟨?_,?_⟩
    · intro j hj
      have hJ := h' j hj
      rw [modelPath_state c hj,mem_modelStates] at hJ
      exact hJ.2.2.1
    · intro j hj
      have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      have hJ := h' j hj'
      rw [modelPath_state c hj',mem_modelStates] at hJ
      exact (hLine j).mp hJ.2.2.2
  · rintro ⟨hG,hL⟩ j hj
    rw [modelPath_state c hj, mem_modelStates]
    exact ⟨hBox hj,hc.primitive j hj,hG j hj,
      (hLine j).mpr (hL j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))⟩

set_option maxHeartbeats 3000000 in


theorem model_matrix_eq_signed_code_sum
    (states : Finset (D5.PhysicalState K J)) (Bands : Fin K → Set ℕ) (box shared : ℕ → Prop)
    (hBox : ∀ s ∈ states, s ∈ boxedStates R P K J)
    (hPrim : ∀ s ∈ states, IsCoprime s.1.1 s.1.2)
    (E : (D5.PhysicalState K J) → (D5.PhysicalState K J) → PhysicalChoice K J → ℂ)
    (w : (D5.PhysicalState K J) → ℝ) :
    D7.wpair states w (D7.positionIndicator Prod.fst (1,0))
      ((D7.applyKernel states (Slots.matrix (admissibleChoices P Bands box shared) E))^[n]
        (D7.positionIndicator Prod.fst (1,0))) =
      ∑ c ∈ modelCodes (R:=R) (P:=P) (n:=n) states Bands box shared, weightedProduct E w (modelPath c) := by
  classical
  let Q := paths states (admissibleChoices P Bands box shared) n
  let Q₀ := Q.filter fun a => a.start=(1,0)
  let S := modelCodes (R:=R) (P:=P) (n:=n) states Bands box shared
  rw [matrix_at_eq_paths (admissibleChoices_respectsLists P Bands box shared)]
  change (∑ a ∈ Q₀, weightedProduct E w a) = ∑ c ∈ S, weightedProduct E w (modelPath c)
  symm
  refine Finset.sum_bij (fun c _ => modelPath c) ?_ ?_ ?_ ?_
  · intro c hc
    exact Finset.mem_filter.mpr ⟨(modelPath_mem_iff states Bands box shared hPrim c).mpr hc,rfl⟩
  · intro c _ d _ e
    have h := congrArg PhysicalPath.data e
    rw [modelPath_data,modelPath_data] at h
    exact (recordEquiv n R K (J+1) P).symm.injective (Subtype.ext h)
  · intro a ha
    obtain ⟨haQ,ha₀⟩ := Finset.mem_filter.mp ha
    have H := (mem_paths_iff (admissibleChoices_respectsLists P Bands box shared) a).mp haQ
    have hb : a.data.Bounded R P := by
      refine ⟨?_,?_,?_⟩
      · intro j
        have hT := (mem_boxedStates _).mp (hBox _ (H.2.1 (j.val+1) j.isLt))
        have hS := And.intro hT.1 hT.2.1
        change ((a.pos (j.val+1)).1).natAbs ≤ R ∧ ((a.pos (j.val+1)).2).natAbs ≤ R at hS
        simpa only [PhysicalPath.pos,dite_eq_left j.isLt,Fin.eta] using hS
      · exact ((mem_boxedStates _).mp (hBox _ (H.2.1 0 (Nat.zero_le _)))).2.2
      · intro j
        exact (mem_admissibleChoices.mp (H.2.2 j)).1
    let c := encodeRecord a.data hb
    have hx : modelPath c = a := by
      have hD : (modelPath c).data=a.data := (modelPath_data c).trans (decode_encode_record _ hb)
      cases a with
      | mk z r =>
        change PhysicalPath.mk (1,0) (modelPath c).data = PhysicalPath.mk z r
        change z=(1,0) at ha₀
        rw [hD,ha₀]
    exact ⟨c,(modelPath_mem_iff states Bands box shared hPrim c).mp (hx.symm ▸ haQ),hx⟩
  · intro c hc
    rfl

end SmoothPred.V2.Intrinsic
end

end


section
open Set MeasureTheory Finset
open scoped ENNReal NNReal BigOperators

noncomputable section
namespace SmoothPred.V2.PhaseBV

def phase (p q t : ℝ) : ℂ := Complex.exp (((p*t+q : ℝ) : ℂ) * Complex.I)

theorem phase_norm (p q t : ℝ) : ‖phase p q t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem phase_derivative (p q t : ℝ) :
    HasDerivAt (phase p q) (phase p q t * ((p : ℂ) * Complex.I)) t := by
  have h2 := ((hasDerivAt_id (t : ℂ)).mul_const (p : ℂ)).add_const (q : ℂ)
  have h3 := ((h2.mul_const Complex.I).cexp).comp_ofReal
  have hf : (fun x : ℝ => Complex.exp ((((x : ℂ) * (p : ℂ)) + (q : ℂ)) * Complex.I)) =
      phase p q := by
    funext x
    simp [phase,mul_comm,add_comm]
  rw [← hf]
  simpa only [id, one_mul] using h3

theorem phase_lipschitz (p q : ℝ) :
    LipschitzWith ⟨|p|, abs_nonneg p⟩ (phase p q) := by
  apply lipschitzWith_of_nnNorm_deriv_le
  · intro t
    exact (phase_derivative p q t).differentiableAt
  · intro t
    rw [(phase_derivative p q t).deriv]
    change ‖phase p q t * ((p : ℂ) * Complex.I)‖ ≤ |p|
    rw [norm_mul, norm_mul, phase_norm, Complex.norm_real, Complex.norm_I, mul_one, one_mul]
    exact Real.norm_eq_abs p |>.le

theorem lipschitz_eVariation {E : Type*} [PseudoEMetricSpace E]
    {k : ℝ≥0} {f : ℝ → E} (hf : LipschitzWith k f) (a b : ℝ) :
    eVariationOn f (Icc a b) ≤ (k : ℝ≥0∞) * ENNReal.ofReal (b-a) := by
  apply iSup_le
  rintro ⟨n,⟨u,hu,hs⟩⟩
  calc
    _ ≤ ∑ i ∈ range n, (k : ℝ≥0∞) * edist (u (i+1)) (u i) :=
      sum_le_sum (fun i _ => hf.edist_le_mul _ _)
    _ = (k : ℝ≥0∞) * ENNReal.ofReal (u n-u 0) := by
      rw [← mul_sum]
      congr 1
      calc
        _ = ∑ i ∈ range n, ENNReal.ofReal (u (i+1)-u i) := by
          apply sum_congr rfl
          intro i hi
          rw [edist_dist, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hu (by omega)))]
        _ = _ := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => sub_nonneg.mpr (hu (by omega))),
            Finset.sum_range_sub u]
    _ ≤ _ := by
      gcongr
      · exact (hs n).2
      · exact (hs 0).1

def leftGate (c t : ℝ) : ℝ := if c ≤ t then 1 else 0
def rightGate (d t : ℝ) : ℝ := if t ≤ d then 1 else 0

private theorem left_mono (c : ℝ) : Monotone (leftGate c) := by
  intro x y hxy
  by_cases h : c ≤ x
  · simp [leftGate, h, h.trans hxy]
  · simp only [leftGate, ite_eq_right h]
    split <;> norm_num

private theorem right_anti (d : ℝ) : Antitone (rightGate d) := by
  intro x y hxy
  by_cases h : y ≤ d
  · simp [rightGate, h, hxy.trans h]
  · simp only [rightGate, ite_eq_right h]
    split <;> norm_num

private theorem bounded_mono_eVariation {f : ℝ → ℝ} (a b : ℝ)
    (hmono : Monotone f) (hrange : ∀ t, f t ∈ Icc (0 : ℝ) 1) :
    eVariationOn f (Icc a b) ≤ 1 := by
  apply iSup_le
  rintro ⟨n,⟨u,hu,_⟩⟩
  have hm (i : ℕ) : f (u i) ≤ f (u (i+1)) := hmono (hu (by omega))
  calc
    _ = ∑ i ∈ range n, ENNReal.ofReal (f (u (i+1))-f (u i)) := by
      apply sum_congr rfl
      intro i hi
      rw [edist_dist, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hm i))]
    _ = ENNReal.ofReal (f (u n)-f (u 0)) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => sub_nonneg.mpr (hm i)),
        Finset.sum_range_sub (fun i => f (u i))]
    _ ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith [(hrange (u n)).2, (hrange (u 0)).1])

private theorem bounded_anti_eVariation {f : ℝ → ℝ} (a b : ℝ)
    (hanti : Antitone f) (hrange : ∀ t, f t ∈ Icc (0 : ℝ) 1) :
    eVariationOn f (Icc a b) ≤ 1 := by
  apply iSup_le
  rintro ⟨n,⟨u,hu,_⟩⟩
  have hm (i : ℕ) : f (u (i+1)) ≤ f (u i) := hanti (hu (by omega))
  calc
    _ = ∑ i ∈ range n, ENNReal.ofReal (f (u i)-f (u (i+1))) := by
      apply sum_congr rfl
      intro i hi
      rw [edist_comm, edist_dist, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hm i))]
    _ = ENNReal.ofReal (f (u 0)-f (u n)) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => sub_nonneg.mpr (hm i))]
      congr 1
      rw [show (∑ i ∈ range n, (f (u i)-f (u (i+1)))) =
        -(∑ i ∈ range n, (f (u (i+1))-f (u i))) by
          rw [← sum_neg_distrib]
          apply sum_congr rfl
          intro i hi
          ring]
      rw [sum_range_sub (fun i => f (u i))]
      ring
    _ ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith [(hrange (u 0)).2, (hrange (u n)).1])

private theorem left_range (c t : ℝ) : leftGate c t ∈ Icc (0 : ℝ) 1 := by
  unfold leftGate
  split <;> norm_num

private theorem right_range (d t : ℝ) : rightGate d t ∈ Icc (0 : ℝ) 1 := by
  unfold rightGate
  split <;> norm_num

def gatePhase (c d p q t : ℝ) : ℂ :=
  if t ∈ Icc c d then phase p q t else 0

private theorem gatePhase_eq (c d p q : ℝ) :
    gatePhase c d p q =
      (fun x => leftGate c x) • ((fun x => rightGate d x) • phase p q) := by
  funext x
  by_cases h₁ : c ≤ x <;> by_cases h₂ : x ≤ d <;>
    simp [gatePhase, leftGate, rightGate, h₁, h₂, Set.mem_Icc]

theorem gatePhase_norm_le (c d p q t : ℝ) : ‖gatePhase c d p q t‖ ≤ 1 := by
  unfold gatePhase
  split <;> simp [phase_norm]



theorem gatePhase_eVariation (a b c d p q : ℝ) :
    eVariationOn (gatePhase c d p q) (Icc a b) ≤
      ENNReal.ofReal |p| * ENNReal.ofReal (b-a) + 2 := by
  let F : ℝ → ℂ := ((fun x => rightGate d x) • phase p q)
  have hnF : ∀ t ∈ Icc a b, ‖F t‖ₑ ≤ 1 := by
    intro t ht
    change ‖(rightGate d t) • phase p q t‖ₑ ≤ 1
    rw [eNorm_smul]
    unfold rightGate
    split <;> simp [← ofReal_norm, phase_norm]
  have hP : ∀ t ∈ Icc a b, ‖phase p q t‖ₑ ≤ 1 := by
    intro t ht
    simp [← ofReal_norm, phase_norm]
  have hR : ∀ t ∈ Icc a b, ‖rightGate d t‖ₑ ≤ 1 := by
    intro t ht
    unfold rightGate
    split <;> simp
  have hL : ∀ t ∈ Icc a b, ‖leftGate c t‖ₑ ≤ 1 := by
    intro t ht
    unfold leftGate
    split <;> simp
  have hvP := lipschitz_eVariation (phase_lipschitz p q) a b
  have hvL := bounded_mono_eVariation a b (left_mono c) (left_range c)
  have hvR := bounded_anti_eVariation a b (right_anti d) (right_range d)
  have hF0 := eVariationOn_smul_le hR hP
  have hG0 := eVariationOn_smul_le hL hnF
  rw [gatePhase_eq]
  calc
    _ ≤ eVariationOn F (Icc a b) + eVariationOn (leftGate c) (Icc a b) := by
      simpa [F] using hG0
    _ ≤ (eVariationOn (phase p q) (Icc a b) + eVariationOn (rightGate d) (Icc a b)) + 1 := by
      gcongr
      simpa [F] using hF0
    _ ≤ (ENNReal.ofReal |p| * ENNReal.ofReal (b-a) + 1) + 1 := by
      gcongr
      let kp : ℝ≥0 := ⟨|p|, abs_nonneg p⟩
      have hc : ENNReal.ofReal (kp : ℝ) = (kp : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
      change _ ≤ ENNReal.ofReal (kp : ℝ) * _
      rw [hc]
      exact hvP
    _ = _ := by rw [add_assoc]; norm_num

theorem gatePhase_BV_integrable (a b c d p q : ℝ) (hab : a ≤ b) :
    BoundedVariationOn (gatePhase c d p q) (Icc a b) ∧
    IntervalIntegrable (gatePhase c d p q) volume a b := by
  have h : BoundedVariationOn (gatePhase c d p q) (Icc a b) :=
    ne_top_of_le_ne_top (by finiteness) (gatePhase_eVariation a b c d p q)
  exact ⟨h, h.intervalIntegrable (by rw [uIcc_of_le hab])⟩




end SmoothPred.V2.PhaseBV
end

end


section
open Set Finset MeasureTheory
open scoped ENNReal BigOperators

noncomputable section
namespace SmoothPred.V2.PhaseBV

def bitReal (a : Bool) : ℝ := if a = true then 1 else 0

private theorem bit_edist_le_one (a b : Bool) : edist (bitReal a) (bitReal b) ≤ 1 := by
  cases a <;> cases b <;> norm_num [bitReal, edist_dist, Real.dist_eq]

private theorem bit_edist_of_ne {a b : Bool} (h : a ≠ b) :
    edist (bitReal a) (bitReal b) = 1 := by
  cases a <;> cases b <;> simp_all [bitReal, edist_dist, Real.dist_eq]




theorem finite_gate_variation {ι : Type*} (S : Finset ι)
    (test : ι → ℝ → Bool) (gate : ℝ → Bool) (J : Set ℝ)
    (h : ∀ x ∈ J, ∀ y ∈ J,
      (∀ i ∈ S, test i x = test i y) → gate x = gate y) :
    eVariationOn (fun t => bitReal (gate t)) J ≤
      ∑ i ∈ S, eVariationOn (fun t => bitReal (test i t)) J := by
  classical
  have hedge (x y : ℝ) (hx : x ∈ J) (hy : y ∈ J) :
      edist (bitReal (gate x)) (bitReal (gate y)) ≤
        ∑ i ∈ S, edist (bitReal (test i x)) (bitReal (test i y)) := by
    by_cases hs : ∀ i ∈ S, test i x = test i y
    · rw [h x hx y hy hs, edist_self]
      positivity
    · push Not at hs
      obtain ⟨i,hi,hn⟩ := hs
      calc
        _ ≤ 1 := bit_edist_le_one _ _
        _ = edist (bitReal (test i x)) (bitReal (test i y)) :=
          (bit_edist_of_ne hn).symm
        _ ≤ _ := Finset.single_le_sum (f := fun i => edist (bitReal (test i x)) (bitReal (test i y)))
          (fun _ _ => by positivity) hi
  apply iSup_le
  rintro ⟨n,⟨u,hu,hJ⟩⟩
  calc
    _ ≤ ∑ j ∈ range n, ∑ i ∈ S, edist (bitReal (test i (u (j+1))))
        (bitReal (test i (u j))) :=
      sum_le_sum (fun j _ => hedge _ _ (hJ _) (hJ _))
    _ = ∑ i ∈ S, ∑ j ∈ range n, edist (bitReal (test i (u (j+1))))
        (bitReal (test i (u j))) := Finset.sum_comm
    _ ≤ _ := sum_le_sum (fun i _ => eVariationOn.sum_le (f := fun t => bitReal (test i t)) (n := n) hu hJ)


theorem bit_monotone_variation {test : ℝ → Bool} (a b : ℝ)
    (hmono : Monotone (fun t => bitReal (test t))) :
    eVariationOn (fun t => bitReal (test t)) (Icc a b) ≤ 1 := by
  by_cases hab : a ≤ b
  · have hmain := (hmono.monotoneOn (Icc a b)).eVariationOn_eq
      (show a ∈ Icc a b from ⟨le_rfl,hab⟩) (show b ∈ Icc a b from ⟨hab,le_rfl⟩)
    have he : (Icc a b ∩ Icc a b) = Icc a b := inter_self _
    rw [he] at hmain
    rw [hmain, ← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    cases ha : test a <;> cases hb : test b <;> norm_num [bitReal,ha,hb]
  · rw [Icc_eq_empty_of_lt (lt_of_not_ge hab), eVariationOn.subsingleton _ subsingleton_empty]
    positivity



theorem gated_enorm_variation {ι : Type*} (S : Finset ι)
    (test : ι → ℝ → Bool) (gate : ℝ → Bool) (f : ℝ → ℂ) (J : Set ℝ)
    (h : ∀ x ∈ J, ∀ y ∈ J,
      (∀ i ∈ S, test i x = test i y) → gate x = gate y)
    (hf : ∀ t ∈ J, ‖f t‖ₑ ≤ 1) :
    eVariationOn (fun t => if gate t then f t else 0) J ≤
      eVariationOn f J + ∑ i ∈ S, eVariationOn (fun t => bitReal (test i t)) J := by
  have equality : (fun t => if gate t then f t else 0) =
      (fun t => bitReal (gate t)) • f := by
    funext x
    cases hx : gate x <;> simp [bitReal, hx]
  have hg : ∀ t ∈ J, ‖bitReal (gate t)‖ₑ ≤ 1 := by
    intro t ht
    cases ht' : gate t <;> simp [bitReal]
  rw [equality]
  have h1 := eVariationOn_smul_le hg hf
  rw [one_mul, one_mul] at h1
  have hgate := finite_gate_variation S test gate J h
  exact h1.trans (by gcongr)




end SmoothPred.V2.PhaseBV
end

end
