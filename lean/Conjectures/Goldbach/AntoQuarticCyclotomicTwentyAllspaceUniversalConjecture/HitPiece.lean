import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.ExactConductor
import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.Selberg

/-!
Expansion of a restricted set of conductors in the ideal divisibility basis.
Adapted from @zhengjieji's seventh cyclotomic proof, Part023 (108bb05fa).
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
-/

open Seven NumberField CMGold Filter Finset
open scoped Classical BigOperators
noncomputable section
namespace Twenty

variable {A : Finset (Ideal O)} {S : Finset (Finset (Ideal O))}
  {b : Finset (Ideal O) → ℝ} {H : ℕ} {C R : ℝ}

private lemma piece_density (hp : ∀ P ∈ A, Prime P) :
    (∑ d ∈ A.powerset, ∏ P ∈ d, 8 * selCost P) ≤ ((primeDensity A)⁻¹)^8 := by
  rw [← prod_add_one,primeDensity,← prod_inv_distrib,← prod_pow]
  refine prod_le_prod₀ (fun P hP => by have := selCost_pos (hp P hP); positivity) fun P hP => ?_
  have h := selCost_pos (hp P hP)
  have he : (1-1/(P.absNorm:ℝ))⁻¹ = selCost P + 1 := by
    apply inv_eq_of_mul_eq_one_right
    rw [mul_add,selCost_cancel (hp P hP),mul_one]
    ring
  rw [he]
  simpa only [Nat.cast_ofNat,add_comm] using
    (one_add_mul_le_pow (by linarith : (-2:ℝ) ≤ selCost P) (8:ℕ))

private def pieceCoeff (S : Finset (Finset (Ideal O))) (b : Finset (Ideal O) → ℝ)
    (e : Finset (Ideal O)) :=
  (∏ P ∈ e, -(1 + selCost P)) *
    (∑ d ∈ S.filter (fun d => e ⊆ d), b d * ∏ P ∈ d \ e, selCost P)

private lemma pieceCoeff_le (hp : ∀ P ∈ A, Prime P) (hS : S ⊆ selPack A H)
    (hb : ∀ d ∈ S, |b d| ≤ C * 8^d.card) (hC : 0 ≤ C) (hR : (primeDensity A)⁻¹ ≤ R)
    {e : Finset (Ideal O)} (he : e ⊆ A) :
    |pieceCoeff S b e| ≤ C * R^8 * 16^e.card := by
  let T := S.filter (fun d => e ⊆ d)
  let u (d : Finset (Ideal O)) := d \ e
  have hr := primeDensity_pos hp
  have hu : T.image u ⊆ A.powerset := by
    intro s h
    obtain ⟨d,hd,rfl⟩ := mem_image.mp h
    exact mem_powerset.mpr (sdiff_subset.trans
      (mem_powerset.mp (mem_filter.mp (hS (mem_filter.mp hd).1)).1))
  have hi : Set.InjOn u (↑T) := by
    intro s hs t ht h
    rw [← sdiff_union_of_subset (mem_filter.mp hs).2,
      ← sdiff_union_of_subset (mem_filter.mp ht).2]
    exact congrArg (fun s => s ∪ e) h
  have h₁ : |∏ P ∈ e, -(1+selCost P)| ≤ 2^e.card := by
    rw [abs_prod, ← prod_const]
    refine prod_le_prod₀ (fun P _ => abs_nonneg _) fun P hP => ?_
    have h := hp P (he hP)
    rw [abs_neg,abs_of_pos (add_pos zero_lt_one (selCost_pos h))]
    linarith [selCost_le_one h]
  have h₂ : |∑ d ∈ T, b d * ∏ P ∈ u d,selCost P| ≤ C * 8^e.card * R^8 := by
    have hsum : (∑ d ∈ T, ∏ P ∈ u d, 8 * selCost P) ≤ R^8 := by
      rw [← sum_image (f := fun s => ∏ P ∈ s, 8 * selCost P) hi]
      refine (sum_le_sum_of_subset_of_nonneg hu ?_).trans
        ((piece_density hp).trans (pow_le_pow_left₀ (by positivity) hR _))
      exact fun s hs _ => prod_nonneg fun P hP => mul_nonneg (by norm_num)
        (selCost_pos (hp P (mem_powerset.mp hs hP))).le
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hsum
      (by positivity : 0 ≤ C * 8^e.card)))
    rw [mul_sum]
    refine sum_le_sum fun d hd => ?_
    have hd' := (mem_filter.mp hd).1
    have hcard : d.card = e.card + (u d).card := by
      rw [add_comm]
      exact (card_sdiff_add_card_eq_card (mem_filter.mp hd).2).symm
    have hnn : 0 ≤ ∏ P ∈ u d,selCost P := prod_nonneg fun P hP =>
      (selCost_pos (hp P (mem_powerset.mp (mem_filter.mp (hS hd')).1
        (mem_sdiff.mp hP).1))).le
    rw [abs_mul,abs_of_nonneg hnn,prod_mul_distrib,prod_const]
    refine (mul_le_mul_of_nonneg_right (hb d hd') hnn).trans_eq ?_
    rw [hcard,pow_add]
    ring
  rw [pieceCoeff,abs_mul]
  refine (mul_le_mul h₁ h₂ (abs_nonneg _) (by positivity)).trans_eq ?_
  rw [show (16:ℝ) = 2*8 by norm_num,mul_pow]
  ring

private lemma piece_basis_expand (B d : Finset (Ideal O)) :
    selBasis d B = ∑ e ∈ d.powerset, (∏ P ∈ e, -(1+selCost P)) *
      (∏ P ∈ d \ e, selCost P) * hitAll (fun P B : _ => P ∈ B) e B := by
  have h (P : Ideal O) : selAtom P B =
      (-(1 + selCost P)) * (if P ∈ B then 1 else 0) + selCost P := by
    by_cases hP : P ∈ B <;> simp [selAtom,hP]
  unfold selBasis
  simp_rw [h]
  rw [prod_add]
  refine sum_congr rfl fun e _ => ?_
  have hi : (∏ P ∈ e, if P ∈ B then (1:ℝ) else 0) =
      hitAll (fun P B => P ∈ B) e B := by
    unfold hitAll
    split
    · rename_i hh
      exact prod_eq_one fun P hP => ite_eq_left (hh P hP)
    · rename_i hh
      push Not at hh
      obtain ⟨P,hP,h⟩ := hh
      exact prod_eq_zero hP (ite_eq_right h)
  rw [prod_mul_distrib,hi]
  ring

theorem selPiece_poly (hp : ∀ P ∈ A, Prime P) (hS : S ⊆ selPack A H)
    (hb : ∀ d ∈ S, |b d| ≤ C * 8^d.card) (hC : 0 ≤ C) (hR : (primeDensity A)⁻¹ ≤ R) :
    HitPoly Ideal.absNorm (fun (P : Ideal O) (B : Finset (Ideal O)) => P ∈ B)
      A H 16 (C * R^8) (selPiece S b) := by
  refine ⟨pieceCoeff S b,fun e he =>
    pieceCoeff_le hp hS hb hC hR (mem_powerset.mp he),?_,?_⟩
  · intro e _ hn
    have hh : (S.filter (fun d => e ⊆ d)).Nonempty := by
      by_contra h
      simp [pieceCoeff,not_nonempty_iff_eq_empty.mp h] at hn
    obtain ⟨d,hd⟩ := hh
    obtain ⟨hd,he⟩ := mem_filter.mp hd
    obtain ⟨h,h'⟩ := mem_filter.mp (hS hd)
    apply le_trans _ h'
    exact prod_le_prod_of_subset_of_one_le₀ he (fun _ _ => Nat.zero_le _) fun P hP _ =>
      absNorm_pos (hp P (mem_powerset.mp h hP)).ne_zero
  · intro B
    simp only [pieceCoeff,selPiece,mul_sum,sum_mul,sum_filter,ite_mul,zero_mul,mul_ite,mul_zero]
    rw [sum_comm (s := A.powerset)]
    refine sum_congr rfl fun d hd => ?_
    have hs : d.powerset ⊆ A.powerset :=
      powerset_mono.mpr (mem_powerset.mp (mem_filter.mp (hS hd)).1)
    have hfil : A.powerset.filter (fun e => e ⊆ d) = d.powerset := by
      ext e
      exact mem_filter.trans (by
        rw [mem_powerset (s := e) (t := d)]
        exact ⟨And.right,fun h => ⟨hs (mem_powerset.mpr h),h⟩⟩)
    rw [piece_basis_expand,← sum_filter,hfil,mul_sum]
    exact sum_congr rfl fun _ _ => by ring

variable {V : Type*} {T : Finset V}

lemma selPiece_lift (hp : ∀ P ∈ A, Prime P) (hS : S ⊆ selPack A H)
    (hb : ∀ d ∈ S, |b d| ≤ C * 8^d.card) (hC : 0 ≤ C) (hR : (primeDensity A)⁻¹ ≤ R)
    {v : V} (hv : v ∈ T) :
    HitPoly placeNorm placeHit (T ×ˢ A) H 16 (C * R^8) (fun x => selPiece S b (x v)) := by
  obtain ⟨c,hc,hd,he⟩ := selPiece_poly hp hS hb hC hR
  let i (P : Ideal O) := (v,P)
  let u (d : Finset (Ideal O)) := d.image i
  let t (d : Finset (V × Ideal O)) := d.image Prod.snd
  have hi : Function.Injective i := by
    intro P Q h
    exact congrArg Prod.snd h
  have ht (d : Finset (Ideal O)) : t (u d) = d := by
    unfold t u i
    simp [image_image]
  have hinj : Function.Injective u := Function.LeftInverse.injective (g := t) ht
  let S := A.powerset.image u
  have hs : S ⊆ (T ×ˢ A).powerset := by
    intro e he
    obtain ⟨d,hd,rfl⟩ := mem_image.mp he
    refine mem_powerset.mpr fun j hj => ?_
    obtain ⟨P,hP,rfl⟩ := mem_image.mp hj
    exact mem_product.mpr ⟨hv,mem_powerset.mp hd hP⟩
  refine ⟨fun e => if e ∈ S then c (t e) else 0,?_,?_,?_⟩
  · intro e _
    dsimp only
    split
    · rename_i he
      obtain ⟨d,hd,rfl⟩ := mem_image.mp he
      rw [ht,show (u d).card = d.card from card_image_of_injective d hi]
      exact hc d hd
    · rw [abs_zero]
      positivity
  · intro e _ h
    dsimp only at h
    split at h
    · rename_i he
      obtain ⟨d,h₁,rfl⟩ := mem_image.mp he
      rw [ht] at h
      unfold u
      rw [prod_image hi.injOn]
      exact hd d h₁ h
    · contradiction
  · intro x
    simp only [ite_mul,zero_mul,← sum_filter]
    have h : (T ×ˢ A).powerset.filter (fun e => e ∈ S) = S := by
      rw [filter_mem_eq_inter,inter_eq_right.mpr hs]
    rw [h,he]
    unfold S
    rw [sum_image hinj.injOn]
    refine sum_congr rfl fun d _ => ?_
    simp [ht,hitAll,u,t,placeHit,i]

theorem selPiece_pair (hp : ∀ P ∈ A, Prime P) (hS : S ⊆ selPack A H)
    (hb : ∀ d ∈ S, |b d| ≤ C * 8^d.card) (hC : 0 ≤ C) (hR : (primeDensity A)⁻¹ ≤ R) :
    HitPoly placeNorm placeHit (univ ×ˢ A) (H*H) 1024 ((C * R^8)*(C * R^8))
      (fun x => selPiece S b (x false) * selPiece S b (x true)) := by
  have h := (selPiece_lift hp hS hb hC hR (mem_univ false)).mul
    (selPiece_lift hp hS hb hC hR (mem_univ true))
    (fun i hi => absNorm_pos (hp i.2 (mem_product.mp hi).2).ne_zero)
    (by norm_num) (by norm_num)
  norm_num at h
  exact h

section Products
variable {Ω X : Type*} [Fintype X] {L : Finset Ω} {w : Ω → ℝ}
  {U : Ω → V → Finset (Ideal O)} {Y : X → V → Finset (Ideal O)}
  {ε B : ℝ} {f : (V → Finset (Ideal O)) → ℝ}

theorem HitPoly.transfer_exact (hf : HitPoly placeNorm placeHit (T ×ˢ A) H B C f)
    (hB : 1 ≤ B) (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hm : ∀ d ⊆ T ×ˢ A, (∏ i ∈ d, placeNorm i) ≤ H →
      |(∑ x ∈ L, w x * hitAll placeHit d (U x)) - (𝔼 x, hitAll placeHit d (Y x))| ≤
        ε * primeMass (placeSupport d)) :
    |(∑ x ∈ L, w x * f (U x)) - (𝔼 x, f (Y x))| ≤
      C * ε * Real.exp ((2*B)^T.card * ∑ P ∈ A, 1/(Ideal.absNorm P:ℝ)) := by
  obtain ⟨c,hc,hd,he⟩ := hf
  let t (d : Finset (V × Ideal O)) :=
    (∑ x ∈ L, w x * hitAll placeHit d (U x)) - (𝔼 x, hitAll placeHit d (Y x))
  have hsum : (∑ x ∈ L, w x * f (U x)) - (𝔼 x, f (Y x)) =
      ∑ d ∈ (T ×ˢ A).powerset, c d * t d := by
    simp only [t,he,mul_sub,sum_sub_distrib,mul_sum]
    rw [sum_comm,expect_sum_comm]
    congr 1
    · exact sum_congr rfl fun d _ => sum_congr rfl fun x _ => by ring
    · exact sum_congr rfl fun d _ => (mul_expect _ _ _).symm
  rw [hsum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (placeSupport_sum hB) (mul_nonneg hC hε))
  rw [mul_sum]
  refine sum_le_sum fun d hd' => ?_
  have hnon := primeMass_nonneg (placeSupport d)
  by_cases h : c d = 0
  · rw [h,zero_mul,abs_zero]
    positivity
  rw [abs_mul]
  have hb := hm d (mem_powerset.mp hd') (hd d hd' h)
  exact (mul_le_mul (hc d hd') hb (abs_nonneg _) (by positivity)).trans_eq (by ring)
end Products

private lemma piece_mk_pattern (A : Finset (Ideal O)) (a t : O) :
    (A.filter fun P => t+a ∈ P) =
      residuePattern A a (fun P => Ideal.Quotient.mk P.val t) := by
  ext P
  by_cases hP : P ∈ A
  · rw [show P ∈ residuePattern A a (fun P => Ideal.Quotient.mk P.val t) ↔
        Ideal.Quotient.mk P t = -Ideal.Quotient.mk P a from
         mem_residuePattern (P:=⟨P,hP⟩) _ _]
    rw [mem_filter,and_iff_right hP,← add_eq_zero_iff_eq_neg,← map_add,Ideal.Quotient.eq_zero_iff_mem]
  simp [residuePattern,hP]

private lemma piece_support_expect [fic : ∀ P : A, Fintype (O ⧸ P.val)]
    {I : Finset (Ideal O)} (hi : I ⊆ A) (y : Ideal O → O) :
    (𝔼 x : ∀ P : A, O ⧸ P.val, if ∀ P : A, P.val ∈ I →
      x P = Ideal.Quotient.mk P.val (y P.val) then (1:ℝ) else 0) = primeMass I := by
  let f (P : A) (z : O ⧸ P.val) := if P.val ∈ I then
    (if z = Ideal.Quotient.mk P.val (y P.val) then (1:ℝ) else 0) else 1
  have he (x : ∀ P : A, O ⧸ P.val) :
      (if ∀ P : A,P.val ∈ I → x P = Ideal.Quotient.mk P.val (y P.val) then (1:ℝ) else 0) =
      ∏ P : A, f P (x P) := by
    split
    · rename_i hx
      refine (prod_eq_one fun P _ => ?_).symm
      by_cases hP : P.val ∈ I
      · simp [f,hP,hx P hP]
      · simp [f,hP]
    · rename_i hx
      push Not at hx
      obtain ⟨P,hi',hx⟩ := hx
      exact (prod_eq_zero (mem_univ P) (by simp [f,hi',hx])).symm
  simp_rw [he,Fintype.expect_eq_sum_div_card]
  rw [← Fintype.prod_sum f,Fintype.card_pi,Nat.cast_prod,← prod_div_distrib,
    primeMass,← inter_eq_right.mpr hi, ← prod_ite_mem, ← prod_attach A _]
  refine prod_congr rfl fun P _ => ?_
  change (∑ z, f P z) / (Fintype.card (O ⧸ P.val):ℝ) =
    if P.val ∈ I then 1 / (P.val.absNorm:ℝ) else 1
  by_cases hP : P.val ∈ I
  · simp [f,hP,← Nat.card_eq_fintype_card,← Submodule.cardQuot_apply,← Ideal.absNorm_apply]
  · simp only [f,hP,ite_false,sum_const,nsmul_eq_mul,card_univ,mul_one]
    exact div_self (by positivity)

private theorem piece_pattern_mono {d : Finset (V × Ideal O)} (hd : d ⊆ T ×ˢ A)
    (a : V → O) (x : ∀ P : A, O ⧸ P.val) (y : Ideal O → O)
    (hy : ∀ i ∈ d, placeHit i (fun v => residuePattern A (a v)
      (fun P => Ideal.Quotient.mk P.val (y P.val)))) :
    (∀ i ∈ d, placeHit i (fun v => residuePattern A (a v) x)) ↔
      ∀ P : A,P.val ∈ placeSupport d → x P = Ideal.Quotient.mk P.val (y P.val) := by
  constructor
  · intro h P hP
    obtain ⟨i,hi,he⟩ := mem_image.mp hP
    have hx : P.val ∈ residuePattern A (a i.1) x := he ▸ h i hi
    have hz : P.val ∈ residuePattern A (a i.1)
        (fun Q => Ideal.Quotient.mk Q.val (y Q.val)) := he ▸ hy i hi
    rw [mem_residuePattern] at hx hz
    exact hx.trans hz.symm
  · intro h i hi
    let P : A := ⟨i.2,(mem_product.mp (hd hi)).2⟩
    have hz : P.val ∈ residuePattern A (a i.1)
        (fun Q => Ideal.Quotient.mk Q.val (y Q.val)) := hy i hi
    change P.val ∈ residuePattern A (a i.1) x
    rw [mem_residuePattern,h P (mem_image_of_mem _ hi)]
    exact (mem_residuePattern (P:=P) _ _).mp hz

namespace ConeSelection

variable {m T₀ h d l r M N : ℕ} {z : O} {ε δ c C₀ η : ℝ} {S₀ : Finset ℕ}
  (q : ConeSelection m z ε δ c C₀ T₀ h S₀)
  [fic : ∀ P : A, Fintype (O ⧸ P.val)]

private theorem selPiece_monomial (hp : ∀ P ∈ A, Prime P)
    (hdis : Disjoint A q.selFixed) (hd : 0 < d) (hl : 0 < l) (hgeo : geoConst K * N ≤ M)
    (hq : H * splitB q.D * q.lattice.index < N^8)
    (hη : (32*M / (l:ℝ))^r * (N:ℝ)^8 ≤ η)
    (a : V → O) (s : Finset (V × Ideal O)) (hs : s ⊆ T ×ˢ A)
    (hn : (∏ i ∈ s, placeNorm i) ≤ H) :
    |(∑ x ∈ q.selSamples d l r, q.selPay d x * hitAll placeHit s
        (fun v => A.filter fun P => selPoint x + a v ∈ P)) -
       (𝔼 x : ∀ P : A, O ⧸ P.val, hitAll placeHit s (fun v => residuePattern A (a v) x))| ≤
      η * primeMass (placeSupport s) := by
  have ht := placeSupport_subset hs
  have hη' : 0 ≤ η := le_trans (by positivity) hη
  let Pred (x : ∀ P : A, O ⧸ P.val) :=
    ∀ i ∈ s, placeHit i (fun v => residuePattern A (a v) x)
  by_cases hx : ∃ x, Pred x
  · obtain ⟨x₀,hx₀⟩ := hx
    choose w hw using fun P : A => Ideal.Quotient.mk_surjective (x₀ P)
    let y (P : Ideal O) := if hP : P ∈ A then w ⟨P,hP⟩ else 0
    have he : (fun P : A => Ideal.Quotient.mk P.val (y P.val)) = x₀ := by
      funext P
      simpa [y,P.property] using hw P
    have hy : Pred (fun P : A => Ideal.Quotient.mk P.val (y P.val)) := he.symm ▸ hx₀
    have hpoly (x : ∀ P : A, O ⧸ P.val) :
        hitAll placeHit s (fun v => residuePattern A (a v) x) =
        if ∀ P : A, P.val ∈ placeSupport s → x P = Ideal.Quotient.mk P.val (y P.val)
          then (1:ℝ) else 0 := by
      rw [hitAll,if_congr (piece_pattern_mono hs a x y hy) rfl rfl]
    have hsample (x : O × CubeDraw l r) :
        hitAll placeHit s (fun v => A.filter fun P => selPoint x + a v ∈ P) =
        if ∀ P ∈ placeSupport s, selBase x P = selRes P (y P) then (1:ℝ) else 0 := by
      simp_rw [piece_mk_pattern]
      rw [hpoly]
      refine if_congr ?_ rfl rfl
      constructor
      · intro h P hP
        exact (selRes_eq (hp P (ht hP)) _ _).mpr
          (Ideal.Quotient.eq.mp (h ⟨P,ht hP⟩ hP))
      · intro h P hP
        exact Ideal.Quotient.eq.mpr ((selRes_eq (hp _ (ht hP)) _ _).mp (h P hP))
    simp_rw [hsample,hpoly]
    rw [piece_support_expect ht]
    have hq' : (∏ P ∈ placeSupport s, Ideal.absNorm P) * splitB q.D * q.lattice.index < N^8 :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ ((placeSupport_norm hp hs).trans hn))) hq
    have hcrt := q.selCRT (I:=placeSupport s) (fun P hP => hp P (ht hP))
      (hdis.mono_left ht) hd hl hgeo hq' hη (fun P => selRes P (y P))
    convert hcrt using 3 <;> unfold primeMass <;> refine prod_congr rfl ?_ <;>
      intro P hP <;> rw [selField_card (hp _ (ht hP))]
  · push Not at hx
    have hzero (x : ∀ P : A, O ⧸ P.val) :
        hitAll placeHit s (fun v => residuePattern A (a v) x) = 0 :=
      ite_eq_right (hx x)
    simp [piece_mk_pattern,hzero]
    exact mul_nonneg hη' (primeMass_nonneg _)

theorem selPiece_CRT (a a' : O) (hp : ∀ P ∈ A, Prime P) (hS : S ⊆ selPack A H)
    (hb : ∀ s ∈ S, |b s| ≤ C * 8^s.card) (hC : 0 ≤ C) (hR : (primeDensity A)⁻¹ ≤ R)
    (hdis : Disjoint A q.selFixed) (hd : 0 < d) (hl : 0 < l) (hgeo : geoConst K * N ≤ M)
    (hq : H*H * splitB q.D * q.lattice.index < N^8)
    (hη : (32*M / (l:ℝ))^r * (N:ℝ)^8 ≤ η) :
    |(∑ x ∈ q.selSamples d l r, q.selPay d x *
       (selPiece S b (A.filter fun P => selPoint x + a ∈ P) *
        selPiece S b (A.filter fun P => selPoint x + a' ∈ P))) -
      (𝔼 x : ∀ P : A, O ⧸ P.val, selPiece S b (residuePattern A a x) *
        selPiece S b (residuePattern A a' x))| ≤
      (C * R^8)*(C * R^8)*η*Real.exp ((2048:ℝ)^2 * ∑ P ∈ A, 1/(Ideal.absNorm P:ℝ)) := by
  let v (i : Bool) := if i then a' else a
  have hh := (selPiece_pair hp hS hb hC hR).transfer_exact (by norm_num) (by positivity)
    (le_trans (by positivity) hη) (q.selPiece_monomial hp hdis hd hl hgeo hq hη v)
  simpa [v,show (2:ℝ)*1024=2048 by norm_num] using hh

end ConeSelection
end Twenty

namespace Twenty

theorem selDensity_inv_pow {A : Finset (Ideal O)} {L : ℝ}
    (hp : ∀ P ∈ A, Prime P) (hL : 0 < L)
    (hs : (∑ P ∈ A, 1/(Ideal.absNorm P:ℝ)) ≤ 2 * Real.log L) :
    (primeDensity A)⁻¹ ≤ L^4 := by
  refine le_trans (b:=Real.exp (2 * ∑ P ∈ A,1/(Ideal.absNorm P:ℝ))) ?_ ?_
  · rw [primeDensity,← prod_inv_distrib,mul_sum,Real.exp_sum]
    have h₀ (P : Ideal O) (h : P ∈ A) : (2:ℝ) ≤ P.absNorm := by
      exact_mod_cast two_le_absNorm_of_prime (hp P h)
    have h₁ (P : Ideal O) (h : P ∈ A) : 0 < 1-1/(P.absNorm:ℝ) :=
      sub_pos.mpr ((div_lt_one (by linarith [h₀ P h])).mpr (by linarith [h₀ P h]))
    refine prod_le_prod₀ (fun P h => (inv_pos.mpr (h₁ P h)).le) fun P h => ?_
    refine le_trans ?_ (Real.add_one_le_exp _)
    have h₂ : (0:ℝ) < P.absNorm := by linarith [h₀ P h]
    rw [inv_le_iff_one_le_mul₀ (h₁ P h)]
    field_simp
    linarith [h₀ P h]
  · rw [← Real.exp_log hL,← Real.exp_nat_mul,Real.exp_le_exp]
    norm_num only [Nat.cast_ofNat]
    linarith

end Twenty
