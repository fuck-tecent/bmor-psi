import Conjectures.TwinPrimes.F3ChowlaSmallSlopeLinearFormsAndGcdStripping.SupportCollisions
import Conjectures.TwinPrimes.F3ChowlaSmallSlopeLinearFormsAndGcdStripping.SupportShort

/- ShortDirect -/
namespace Chowla02
open Finset Polynomial
open scoped Classical

variable {m n D : ℕ} {R c w z v : R3} {T : Finset (R3 × R3)} {B : Finset R3}

/-- A scalar difference of two solutions is too short to contain R.
The modulus can be reducible and need not be squarefree. -/
theorem shortDirect_unique (hd : m+n ≤ R.natDegree)
    (hw : w ∈ V3 m) (hz : z ∈ V3 m) (hv : v ∈ V3 n) (hn : v ≠ 0)
    (hc : R ∣ v*(w+c)) (hc' : R ∣ v*(z+c)) : w = z := by
  have he := dvd_sub hc hc'
  rw [← mul_sub, add_sub_add_right_eq_sub] at he
  by_contra h
  have hs := sub_ne_zero.mpr h
  have hh := natDegree_le_of_dvd he (mul_ne_zero hn hs)
  have hx := (natDegree_lt_iff_degree_lt hs).mpr (mem_degreeLT.mp ((V3 m).sub_mem hw hz))
  have hy := (natDegree_lt_iff_degree_lt hn).mpr (mem_degreeLT.mp hv)
  rw [natDegree_mul hn hs] at hh
  omega

theorem shortDirect_zero (hd : m+n ≤ R.natDegree) (c : R3)
    (hT : ∀ p ∈ T, p.1 ∈ V3 m ∧ p.2 ∈ V3 n)
    (hb : ∀ p ∈ T, p.2 ∈ B ∧ p.2 ≠ 0) :
    ((shortCollisions R c T).filter fun z => z.1.2*(z.2.1-z.1.1) = 0).card ≤
      T.card + B.card^2 := by
  let U := (shortCollisions R c T).filter fun z => z.1.2*(z.2.1-z.1.1) = 0
  have hu (z) (hz : z ∈ U) : z.1 ∈ T ∧ z.2 ∈ T ∧ z.2.1 = z.1.1 ∧
      R ∣ (z.2.2-z.1.2)*(z.1.1+c) := by
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    obtain ⟨hz,hc⟩ := mem_filter.mp hz
    obtain ⟨h₁,h₂⟩ := mem_product.mp hz
    rw [he,zero_sub,dvd_neg] at hc
    exact ⟨h₁,h₂,sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (hb _ h₁).2),hc⟩
  rw [← card_filter_add_card_filter_not (s := U) (fun z => z.2.2 = z.1.2)]
  apply Nat.add_le_add
  · refine card_le_card_of_injOn Prod.fst (fun z hz => (hu z (mem_filter.mp hz).1).1) ?_
    intro x hx y hy h
    obtain ⟨hx,hex⟩ := mem_filter.mp hx
    obtain ⟨hy,hey⟩ := mem_filter.mp hy
    change x.1 = y.1 at h
    exact Prod.ext h (Prod.ext (by rw [(hu x hx).2.2.1, (hu y hy).2.2.1, h])
      (by rw [hex,hey,h]))
  · rw [sq, ← card_product]
    refine card_le_card_of_injOn (fun z => (z.1.2,z.2.2)) ?_ ?_
    · intro z hz
      obtain ⟨h₁,h₂,_⟩ := hu z (mem_filter.mp hz).1
      exact mem_product.mpr ⟨(hb _ h₁).1,(hb _ h₂).1⟩
    · intro x hx y hy h
      obtain ⟨hx,hn⟩ := mem_filter.mp hx
      obtain ⟨hx₁,hx₂,hex,hdx⟩ := hu x hx
      obtain ⟨hy₁,_,hey,hdy⟩ := hu y (mem_filter.mp hy).1
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
      rw [← h₁,← h₂] at hdy
      have hw := shortDirect_unique hd (hT _ hx₁).1 (hT _ hy₁).1
        ((V3 n).sub_mem (hT _ hx₂).2 (hT _ hx₁).2) (sub_ne_zero.mpr hn) hdx hdy
      exact Prod.ext (Prod.ext hw h₁) (Prod.ext (by rw [hex,hey,hw]) h₂)

theorem shortDirect (hR : R ≠ 0) (hd : m+n ≤ R.natDegree) (c : R3)
    (hT : ∀ p ∈ T, p.1 ∈ V3 m ∧ p.2 ∈ V3 n)
    (hb : ∀ p ∈ T, p.2 ∈ B ∧ p.2 ≠ 0)
    (hB : ∀ p ∈ T, ∀ q ∈ T, q.2-p.2 ∈ B)
    (hD : ∀ U ∈ basisBox (m+n), U ≠ 0 → (shortDivs n U).card ≤ D) :
    (shortCollisions R c T).card ≤ T.card + B.card^2 + 3^m * B.card * D := by
  have hH (w : R3) (_ : w ∈ basisBox m) (v : R3) (_ : v ∈ B) :
      (shortReps R c m n w v).card ≤ 1 := by
    simpa only [shortReps, Nat.sub_eq_zero_of_le hd, pow_zero] using shortCRT_nonzero hR (m+n) (v*(w+c))
  rw [← card_filter_add_card_filter_not (s := shortCollisions R c T)
    (fun z => z.1.2*(z.2.1-z.1.1) = 0)]
  refine Nat.add_le_add (shortDirect_zero hd c hT hb) ?_
  simpa only [mul_one] using shortInject hT hB hH hD

end Chowla02

/- ShortGood -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {m t D : ℕ} [Fintype (V3 m)] {B₀ : Submodule (ZMod 3) (V3 (m-t))}
    [Fintype B₀] {S : Finset R3}

/-- Every good multiplier is nonzero modulo every retained prime. -/
theorem shortGood_unit (p : R3 × R3) (hp : p ∈ shortGoodPairs m t B₀ S)
    (P : R3) (hP : P ∈ S) : ¬ P ∣ p.2 := by
  obtain ⟨⟨w,b⟩,ht,rfl⟩ := mem_image.mp hp
  have hb : b ∉ shortBad m t B₀ S := (mem_sdiff.mp (mem_product.mp ht).2).2
  exact fun hd => hb (mem_filter.mpr ⟨mem_univ _,P,hP,hd⟩)

theorem shortGood_coprime (hS : ∀ P ∈ S, Irreducible P)
    (p : R3 × R3) (hp : p ∈ shortGoodPairs m t B₀ S) :
    IsCoprime (∏ P ∈ S, P) p.2 :=
  IsCoprime.prod_left fun P hP =>
    (hS P hP).coprime_iff_not_dvd.mpr (shortGood_unit p hp P hP)

/-- Forgetting the subtype keeps the subspace cardinality. Its polynomial
image still contains all differences of good multipliers. -/
theorem shortGood_data (m t : ℕ) [Fintype (V3 m)]
    (B₀ : Submodule (ZMod 3) (V3 (m-t))) [Fintype B₀] (hne : S.Nonempty) :
    let T := shortGoodPairs m t B₀ S
    ∃ B : Finset R3, B.card = Fintype.card B₀ ∧
      (∀ p ∈ T, p.2 ∈ B ∧ p.2 ≠ 0) ∧ (∀ p ∈ T, ∀ q ∈ T, q.2-p.2 ∈ B) := by
  let B := univ.image (fun b : B₀ => b.val.val)
  have hc : B.card = Fintype.card B₀ := by
    have hi : Function.Injective (fun b : B₀ => b.val.val) :=
      fun _ _ h => Subtype.ext (Subtype.ext h)
    unfold B
    rw [card_image_of_injective _ hi, card_univ]
  have hb (p : R3 × R3) (hp : p ∈ shortGoodPairs m t B₀ S) :
      p.2 ∈ B ∧ p.2 ≠ 0 := by
    obtain ⟨P,hP⟩ := hne
    have hh := shortGood_unit p hp P hP
    refine ⟨?_,fun he => hh (by rw [he]; exact dvd_zero _)⟩
    obtain ⟨⟨w,b⟩,_,rfl⟩ := mem_image.mp hp
    exact mem_image.mpr ⟨b,mem_univ _,rfl⟩
  have hB (p : R3 × R3) (hp : p ∈ shortGoodPairs m t B₀ S)
      (q : R3 × R3) (hq : q ∈ shortGoodPairs m t B₀ S) : q.2-p.2 ∈ B := by
    obtain ⟨b,_,eb⟩ := mem_image.mp (hb p hp).1
    obtain ⟨d,_,ed⟩ := mem_image.mp (hb q hq).1
    rw [← eb, ← ed]
    exact mem_image.mpr ⟨d-b,mem_univ _,rfl⟩
  exact ⟨B,hc,hb,hB⟩

theorem shortGood_collision (m t : ℕ) [Fintype (V3 m)]
    (B₀ : Submodule (ZMod 3) (V3 (m-t))) [Fintype B₀]
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P) (hne : S.Nonempty) (c : R3)
    (hD : ∀ U ∈ basisBox (m+(m-t)), U ≠ 0 → (shortDivs (m-t) U).card ≤ D) :
    (shortCollisions (∏ P ∈ S, P) c (shortGoodPairs m t B₀ S)).card ≤
      2^S.card * 3^(m + (m-t-(∏ P ∈ S, P).natDegree)) * Fintype.card B₀ +
      3^m * Fintype.card B₀ * 3^(m+(m-t)-(∏ P ∈ S, P).natDegree) * D := by
  obtain ⟨B,hc,hb,hB⟩ := shortGood_data m t B₀ hne
  have hT (p : R3 × R3) (hp : p ∈ shortGoodPairs m t B₀ S) :
      p.1 ∈ V3 m ∧ p.2 ∈ V3 (m-t) := by
    obtain ⟨⟨w,b⟩,_,rfl⟩ := mem_image.mp hp
    exact ⟨w.property,b.val.property⟩
  rw [← hc]
  exact shortCollision hS (Nat.sub_le _ _) c hT hb hB hD

theorem shortGood_direct (m t n : ℕ) [Fintype (V3 m)]
    (B₀ : Submodule (ZMod 3) (V3 (m-t))) [Fintype B₀]
    (hcut : ∀ b ∈ B₀, b.val ∈ V3 n)
    (hne : S.Nonempty) (c : R3) (hR : (∏ P ∈ S,P) ≠ 0)
    (hd : m+n ≤ (∏ P ∈ S,P).natDegree)
    (hD : ∀ U ∈ basisBox (m+n), U ≠ 0 → (shortDivs n U).card ≤ D) :
    (shortCollisions (∏ P ∈ S, P) c (shortGoodPairs m t B₀ S)).card ≤
      3^m * Fintype.card B₀ + (Fintype.card B₀)^2 + 3^m * Fintype.card B₀ * D := by
  obtain ⟨B,hc,hb,hB⟩ := shortGood_data m t B₀ hne
  have hT (p : R3 × R3) (hp : p ∈ shortGoodPairs m t B₀ S) :
      p.1 ∈ V3 m ∧ p.2 ∈ V3 n := by
    obtain ⟨⟨w,b⟩,_,rfl⟩ := mem_image.mp hp
    exact ⟨w.property,hcut b.val b.property⟩
  refine (shortDirect hR hd c hT hb hB hD).trans ?_
  rw [hc]
  exact Nat.add_le_add_right (Nat.add_le_add_right (shortGoodPairs_card m t B₀ S) _) _

end Chowla02

/- ShortResidue -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

/-- The common shifted ratio at every active prime. -/
noncomputable def shortResidue (S : Finset R3) [∀ P : S, Fact (Irreducible P.val)]
    (c : R3) (p : R3 × R3) : (P : S) → AdjoinRoot P.val :=
  fun P => AdjoinRoot.mk P.val (p.1+c) / AdjoinRoot.mk P.val p.2

theorem shortResidue_local {P : R3} [Fact (Irreducible P)] {p q : R3 × R3}
    (hp : ¬ P ∣ p.2) (hq : ¬ P ∣ q.2) (c : R3) :
    AdjoinRoot.mk P (p.1+c) / AdjoinRoot.mk P p.2 =
      AdjoinRoot.mk P (q.1+c) / AdjoinRoot.mk P q.2 ↔
    P ∣ p.2*(q.1-p.1) - (q.2-p.2)*(p.1+c) := by
  have hp' : AdjoinRoot.mk P p.2 ≠ 0 := fun h => hp (AdjoinRoot.mk_eq_zero.mp h)
  have hq' : AdjoinRoot.mk P q.2 ≠ 0 := fun h => hq (AdjoinRoot.mk_eq_zero.mp h)
  rw [show p.2*(q.1-p.1) - (q.2-p.2)*(p.1+c) =
        (q.1+c)*p.2 - (p.1+c)*q.2 by ring,
    ← AdjoinRoot.mk_eq_zero, map_sub, map_mul, map_mul, sub_eq_zero, div_eq_div_iff hp' hq']
  exact eq_comm

variable {S : Finset R3} [∀ P : S, Fact (Irreducible P.val)]

theorem shortResidue_eq_iff {p q : R3 × R3}
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    (hp : ∀ P ∈ S, ¬ P ∣ p.2) (hq : ∀ P ∈ S, ¬ P ∣ q.2) (c : R3) :
    shortResidue S c p = shortResidue S c q ↔
      (∏ P ∈ S, P) ∣ p.2*(q.1-p.1) - (q.2-p.2)*(p.1+c) := by
  have he (P : S) : shortResidue S c p P = shortResidue S c q P ↔
      P.val ∣ p.2*(q.1-p.1) - (q.2-p.2)*(p.1+c) :=
    shortResidue_local (p := p) (q := q) (hp P.val P.property) (hq P.val P.property) c
  constructor
  · intro h
    exact varShared_prod_dvd hS fun P hP => (he ⟨P,hP⟩).mp (congrFun h ⟨P,hP⟩)
  · intro h
    exact funext fun P => (he P).mpr ((dvd_prod_of_mem (fun Q => Q) P.property).trans h)

theorem shortResidue_collisions [∀ P : S, DecidableEq (AdjoinRoot P.val)] {T : Finset (R3 × R3)}
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    (hb : ∀ p ∈ T, ∀ P ∈ S, ¬ P ∣ p.2) (c : R3) :
    ((T ×ˢ T).filter fun z => shortResidue S c z.1 = shortResidue S c z.2) =
      shortCollisions (∏ P ∈ S, P) c T := by
  ext z
  rw [shortCollisions, mem_filter, mem_filter]
  apply and_congr_right
  intro hz
  exact shortResidue_eq_iff hS (hb _ (mem_product.mp hz).1) (hb _ (mem_product.mp hz).2) c

end Chowla02

/- ShortCut -/
namespace Chowla02
open Polynomial Module

/-- Restrict the multiplier box before taking the kernel. The t linear
conditions leave at least n − t free dimensions inside this shorter box. -/
theorem shortCut {m t n : ℕ} (hn : n ≤ m-t) (χ : AddChar (V3 m) ℂ) :
    ∃ B₀ : Submodule (ZMod 3) (V3 (m-t)),
      3^(n-t) ≤ Nat.card B₀ ∧ (∀ b ∈ B₀, b.val ∈ V3 n) ∧
      ∀ b ∈ B₀, ∀ (a : V3 t) (x : V3 m), x.val = a.val*b.val → χ x = 1 := by
  have hsub : V3 n ≤ V3 (m-t) :=
    fun _ hu => mem_degreeLT.mpr ((mem_degreeLT.mp hu).trans_le (Nat.cast_le.mpr hn))
  let ι := Submodule.inclusion hsub
  have hi : Function.Injective ι := Submodule.inclusion_injective hsub
  let F := (shortTwistMap m t χ).comp ι
  let _ := boxFintype n
  let _ : Module.Finite (ZMod 3) (V3 n) :=
    Module.Finite.equiv (degreeLTEquiv (ZMod 3) n).symm
  let _ : Module.Finite (ZMod 3) (V3 t) :=
    Module.Finite.equiv (degreeLTEquiv (ZMod 3) t).symm
  let _ : Fintype F.ker := Fintype.ofFinite _
  refine ⟨F.ker.map ι, ?_, ?_, ?_⟩
  · have hdim := F.finrank_range_add_finrank_ker
    have ht := F.range.finrank_le
    rw [Module.finrank_linearMap_self, axis_finrank] at ht
    rw [axis_finrank] at hdim
    rw [← Nat.card_congr (Submodule.equivMapOfInjective ι hi F.ker).toEquiv,
      Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 3), ZMod.card]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · intro b hb
    obtain ⟨u,_,rfl⟩ := Submodule.mem_map.mp hb
    exact u.property
  · intro b hb
    obtain ⟨u,hu,rfl⟩ := Submodule.mem_map.mp hb
    exact shortTwist_trivial m t χ (ι u) (LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp hu))

end Chowla02

/- ShortCutBad -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {m n t : ℕ} {S : Finset R3}

/-- The degree cutoff is applied before counting the bad multipliers. -/
theorem shortBad_cut (B₀ : Submodule (ZMod 3) (V3 (m-t))) [Fintype B₀]
    (hcut : ∀ b ∈ B₀, b.val ∈ V3 n) (hB : 3^(n-t) ≤ Fintype.card B₀)
    (htn : 2*t ≤ n) (hS : ∀ P ∈ S, P ≠ 0 ∧ 2*t ≤ P.natDegree) :
    (shortBad m t B₀ S).card * 3^t ≤ S.card * Fintype.card B₀ := by
  let T (P : R3) := univ.filter fun b : B₀ => P ∣ b.val.val
  have ht (P : R3) (hp : P ∈ S) : (T P).card * 3^t ≤ Fintype.card B₀ := by
    obtain ⟨hn,hd⟩ := hS P hp
    have hu : (T P).card ≤ 3^(n-P.natDegree) := by
      refine le_trans ?_ (countFiber hn n 0)
      refine card_le_card_of_injOn (fun b : B₀ => b.val.val) ?_ ?_
      · intro b hb
        refine mem_filter.mpr ⟨(basisBox_mem _ _).mpr (mem_degreeLT.mp (hcut b.val b.property)), ?_⟩
        rw [sub_zero]
        exact (mem_filter.mp hb).2
      · exact fun _ _ _ _ he => Subtype.ext (Subtype.ext he)
    refine (Nat.mul_le_mul_right _ hu).trans (le_trans ?_ hB)
    rw [← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    omega
  have hs : shortBad m t B₀ S ⊆ S.biUnion T := by
    intro b hb
    obtain ⟨P,hp,hd⟩ := (mem_filter.mp hb).2
    exact mem_biUnion.mpr ⟨P,hp,mem_filter.mpr ⟨mem_univ _,hd⟩⟩
  refine (Nat.mul_le_mul_right _ ((card_le_card hs).trans card_biUnion_le)).trans ?_
  rw [sum_mul]
  refine (sum_le_sum ht).trans ?_
  rw [sum_const,Nat.nsmul_eq_mul]

end Chowla02

/- ShortOneMoment -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

/-- The product of the residue-field sizes is determined by the degree
of the product modulus. This includes the empty product. -/
theorem shortOne_volume (S : Finset R3) [∀ P : S, Fintype (AdjoinRoot P.val)]
    (hS : ∀ P ∈ S, P.Monic) :
    (∏ P : S, (Fintype.card (AdjoinRoot P.val) : ℝ)) = 3^(∏ P ∈ S, P).natDegree := by
  rw [natDegree_prod S _ (fun P hp => (hS P hp).ne_zero),
    ← sum_coe_sort S (fun P => P.natDegree), ← prod_pow_eq_pow_sum]
  refine prod_congr rfl fun P _ => ?_
  rw [Fintype.card_congr (AdjoinRoot.powerBasisAux' (hS P.val P.property)).equivFun.toEquiv,
    Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]

variable (S : Finset R3) [∀ P : S, Fact (Irreducible P.val)]
  [∀ P : S, Fintype (AdjoinRoot P.val)] [∀ P : S, DecidableEq (AdjoinRoot P.val)]

noncomputable def shortOne (t : ℕ) [Fintype (V3 t)]
    (x : (P : S) → AdjoinRoot P.val) : ℝ :=
  ∑ a : V3 t, ∏ P : S, (quadraticChar (AdjoinRoot P.val)
    (x P + AdjoinRoot.mk P.val a.val) : ℝ)

/-- For a single shift take the trivial additive subgroup and one label.
Each local projection of the short box has fibers of size at most one. -/
theorem shortOne_normalized (t r : ℕ) [Fintype (V3 t)] (hS : ∀ P ∈ S, P.Monic)
    (ht : ∀ P ∈ S, t ≤ P.natDegree) (hdeg : (∏ P ∈ S, P).natDegree ≤ 2*r*t) :
    (∑ x, |((3 : ℝ)^t)⁻¹ * shortOne S t x|^(2*r)) ≤
      ((S.card : ℝ) * (r : ℝ)^(2*r) + (33 * (r : ℝ))^S.card) *
        Real.sqrt ((3 : ℝ)^(∏ P ∈ S, P).natDegree) := by
  have hchar (P : S) : ringChar (AdjoinRoot P.val) = 3 := by
    let _ : CharP (AdjoinRoot P.val) 3 :=
      charP_of_injective_algebraMap (algebraMap (ZMod 3) (AdjoinRoot P.val)).injective 3
    exact ringChar.eq (AdjoinRoot P.val) 3
  let φ (a : V3 t) (P : S) := AdjoinRoot.mk P.val a.val
  have hf (P : S) (y : AdjoinRoot P.val) :
      (univ.filter fun a => φ a P = y).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    have hd : P.val ∣ a.val - b.val :=
      AdjoinRoot.mk_eq_mk.mp ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
    apply Subtype.ext
    apply sub_eq_zero.mp
    by_contra hn
    have hlo := (hS P.val P.property).natDegree_le_of_dvd hn hd
    have hhi : (a.val - b.val).natDegree < t :=
      (natDegree_lt_iff_degree_lt hn).mpr (mem_degreeLT.mp ((V3 t).sub_mem a.property b.property))
    exact hhi.not_ge ((ht P.val P.property).trans hlo)
  have ha (P : S) : (univ.image fun a => φ a P).card * 1 ≤ Fintype.card (V3 t) := by
    rw [mul_one, ← card_univ]
    exact card_image_le
  have hq : (∏ P : S, (Fintype.card (AdjoinRoot P.val) : ℝ)) ≤ ((3^t : ℕ) : ℝ)^(2*r) := by
    rw [shortOne_volume S hS, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm t]
    exact pow_le_pow_right₀ (by norm_num) hdeg
  have h := shifted_sqrt_moment (I := ↥S) (X := V3 t) (ι := Unit)
    (F := fun P => AdjoinRoot P.val) r hchar φ (fun _ => 1) hf
    (fun P => (⊥ : AddSubgroup (AdjoinRoot P.val))) (fun _ _ => 0)
    (fun _ _ _ _ => Subsingleton.elim _ _) (fun _ _ => AddSubgroup.zero_mem _)
    1 (3^t) ha (fun _ => by rw [mul_one, degreeLT_card_three])
    (fun _ => by rw [Fintype.card_unique]) hq
  rw [shortOne_volume S hS] at h
  simpa only [φ, shortOne, Fintype.prod_unique, add_zero, Fintype.card_unit,
    Fintype.card_coe, degreeLT_card_three, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, mul_one]
    using h

/-- Unnormalized complete moment for the one-shift short sum. -/
theorem shortOneMoment (t r : ℕ) [Fintype (V3 t)] (hS : ∀ P ∈ S, P.Monic)
    (ht : ∀ P ∈ S, t ≤ P.natDegree) (hdeg : (∏ P ∈ S, P).natDegree ≤ 2*r*t) :
    (∑ x, |shortOne S t x|^(2*r)) ≤
      (3 : ℝ)^(t*(2*r)) * ((S.card : ℝ) * (r : ℝ)^(2*r) + (33 * (r : ℝ))^S.card) *
        Real.sqrt ((3 : ℝ)^(∏ P ∈ S, P).natDegree) := by
  have h := shortOne_normalized S t r hS ht hdeg
  have he (x : (P : S) → AdjoinRoot P.val) :
      |shortOne S t x|^(2*r) = (3 : ℝ)^(t*(2*r)) * |((3 : ℝ)^t)⁻¹ * shortOne S t x|^(2*r) := by
    rw [pow_mul (3 : ℝ) t (2*r), abs_mul, abs_inv, abs_of_pos (by positivity : (0 : ℝ) < 3^t),
      mul_pow, inv_pow, mul_inv_cancel_left₀ (by positivity)]
  simp_rw [he]
  rw [← mul_sum, mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by positivity)

end Chowla02

/- ShortSingle -/
namespace Chowla02
open Finset Polynomial
open scoped Classical

variable (S : Finset R3) [∀ P : S, Fact (Irreducible P.val)]
  [∀ P : S, Fintype (AdjoinRoot P.val)] [∀ P : S, DecidableEq (AdjoinRoot P.val)]

noncomputable def shortSingle (c : R3) {m : ℕ} (w : V3 m) : ℂ :=
  ((∏ P : S, (quadraticChar (AdjoinRoot P.val) (AdjoinRoot.mk P.val (w.val+c)) : ℝ)) : ℝ)

theorem shortSingle_bound (c : R3) {m : ℕ} (w : V3 m) :
    ‖shortSingle S c w‖ ≤ 1 := by
  rw [shortSingle, Complex.norm_real, Real.norm_eq_abs, Finset.abs_prod]
  refine prod_le_one₀ (fun _ _ => abs_nonneg _) fun P _ => ?_
  by_cases he : AdjoinRoot.mk P.val (w.val+c) = 0
  · simp [he]
  · exact le_of_eq (by simpa only [pow_one] using shortRatio_unit he 1)

theorem shortSingle_inner (c : R3) {m t : ℕ} [Fintype (V3 t)] (w : V3 m)
    (b : V3 (m-t)) (hb : ∀ P ∈ S, ¬P ∣ b.val) :
    ‖∑ a : V3 t, shortSingle S c (w+shortMul m t a b)‖ =
      |shortOne S t (shortResidue S c (w.val,b.val))| := by
  have h (P : S) : AdjoinRoot.mk P.val b.val ≠ 0 :=
    fun he => hb P.val P.property (AdjoinRoot.mk_eq_zero.mp he)
  simp only [shortSingle, Submodule.coe_add, shortMul, ← Complex.ofReal_sum,
    Complex.norm_real, Real.norm_eq_abs]
  simp_rw [fun (a : V3 t) (P : S) => shortRatio_term (h P) w.val a.val c,
    Int.cast_mul, prod_mul_distrib]
  rw [← mul_sum, abs_mul, Finset.abs_prod,
    prod_eq_one (fun P _ => by simpa only [pow_one] using shortRatio_unit (h P) 1),one_mul]
  rfl

end Chowla02

/- ShortSingleCut -/
namespace Chowla02
open Finset Polynomial
open scoped Classical

variable (S : Finset R3) [∀ P : S, Fact (Irreducible P.val)]
  [∀ P : S, Fintype (AdjoinRoot P.val)] [∀ P : S, DecidableEq (AdjoinRoot P.val)]
  {m t n r D : ℕ} [Fintype (V3 m)] [Fintype (V3 t)]

/-- Arbitrary additive twist, one common shift. The order is 2r.
The estimate records the positive excess over the exceptional multipliers. -/
theorem shortSingle_cut
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P ∧ 2*t ≤ P.natDegree)
    (hne : S.Nonempty) (c : R3) (χ : AddChar (V3 m) ℂ)
    (B₀ : Submodule (ZMod 3) (V3 (m-t))) [Fintype B₀]
    (hc : 3^(n-t) ≤ Fintype.card B₀) (hcut : ∀ b ∈ B₀, b.val ∈ V3 n)
    (hB : ∀ b ∈ B₀, ∀ (a : V3 t) (x : V3 m), x.val = a.val*b.val → χ x = 1)
    (ht : 2*t ≤ n) (hr : 0 < r) (hd : m+n ≤ (∏ P ∈ S,P).natDegree)
    (hm : (∏ P ∈ S,P).natDegree ≤ 2*r*t)
    (hD : ∀ U ∈ basisBox (m+n), U ≠ 0 → (shortDivs n U).card ≤ D) :
    let N := (3:ℝ)^m * Fintype.card B₀
    let M := (3 : ℝ)^(t*(2*r)) * ((S.card : ℝ) * (r : ℝ)^(2*r) + (33 * (r : ℝ))^S.card) *
        Real.sqrt ((3 : ℝ)^(∏ P ∈ S, P).natDegree)
    (max 0 ((3:ℝ)^t * Fintype.card B₀ * ‖∑ w : V3 m, χ w*shortSingle S c w‖ -
      N * S.card))^(2*r) ≤ N^(2*r-2) * (N + (Fintype.card B₀:ℝ)^2 + N*D) * M := by
  intro N M
  let T := shortGoodPairs m t B₀ S
  let p := shortResidue S c
  let F := shortOne S t
  have hbad : ((shortBad m t B₀ S).card:ℝ) * 3^t ≤ (S.card:ℝ) * Fintype.card B₀ := by
    exact_mod_cast shortBad_cut B₀ hcut hc ht (fun P hp => ⟨(hS P hp).1.ne_zero,(hS P hp).2.2⟩)
  have hsum : max 0 ((3:ℝ)^t * Fintype.card B₀ * ‖∑ w : V3 m, χ w*shortSingle S c w‖ -
      N * S.card) ≤ ∑ z ∈ T, |F (p z)| := by
    apply max_le (sum_nonneg fun _ _ => abs_nonneg _)
    apply sub_le_iff_le_add.mpr
    refine (shortTriangle χ B₀ hB _ (shortSingle_bound S c) S).trans (add_le_add ?_ ?_)
    · unfold T
      rw [shortGoodPairs_sum]
      exact sum_le_sum fun w _ => sum_le_sum fun b hb =>
        (shortSingle_inner S c w b.val (fun P hp hv => (mem_sdiff.mp hb).2
          (mem_filter.mpr ⟨mem_univ _,P,hp,hv⟩))).le
    · unfold N
      rw [mul_assoc, mul_comm ((3:ℝ)^t), mul_assoc _ (Fintype.card B₀:ℝ), mul_comm (Fintype.card B₀:ℝ)]
      exact mul_le_mul_of_nonneg_left hbad (by positivity)
  have hcN : (T.card : ℝ) ≤ N := by
    unfold N T
    exact_mod_cast shortGoodPairs_card m t B₀ S
  have hmod : (∏ P ∈ S,P) ≠ 0 := prod_ne_zero_iff.mpr (fun P hp => (hS P hp).1.ne_zero)
  have hK : (((T ×ˢ T).filter fun z => p z.1 = p z.2).card : ℝ) ≤
      N + (Fintype.card B₀:ℝ)^2 + N*D := by
    unfold p T N
    have he : ((T ×ˢ T).filter fun z => shortResidue S c z.1 = shortResidue S c z.2) =
        shortCollisions (∏ P ∈ S,P) c T := by
      exact shortResidue_collisions (T := T) (fun P hp => ⟨(hS P hp).1,(hS P hp).2.1⟩)
        shortGood_unit c
    rw [he]
    exact_mod_cast shortGood_direct m t n B₀ hcut hne c hmod hd hD
  have hM : (∑ x, |F x|^(2*r)) ≤ M :=
    shortOneMoment S t r (fun P hp => (hS P hp).1) (fun P hp => by
      have := (hS P hp).2.2
      omega) hm
  refine (pow_le_pow_left₀ (le_max_left _ _) hsum _).trans
    ((shortHolder_collision T p F r hr).trans ?_)
  exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ (by positivity) hcN _) hK
    (by positivity) (by unfold N; positivity)) hM
    (sum_nonneg fun _ _ => by positivity) (by unfold N; positivity)

end Chowla02

/- ShortCancel -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

theorem shortSingle_cancel {A B C L U M d s : ℝ} {r : ℕ}
    (ha : 0 < A) (hb : 0 < B) (hx : B ≤ A) (hl : L ≤ B)
    (hm : 0 ≤ M) (hr : 0 < r)
    (h : (max 0 (C * B * U - A * B * s))^(2*r) ≤
      (A*B)^(2*r-2) * (A*B+B^2+A*B*d) * M) :
    L * (max 0 (C * U - A * s))^(2*r) ≤ A^(2*r-1)*(2+d)*M := by
  let x := max 0 (C * U - A * s)
  have he : max 0 (C * B * U - A * B * s) = x * B := by
    unfold x
    rw [max_mul_of_nonneg _ _ hb.le, zero_mul, sub_mul]
    congr 1
    ring
  rw [he,mul_pow] at h
  apply (mul_le_mul_iff_left₀ (pow_pos hb (2*r-1))).mp
  calc
    _ ≤ B * x^(2*r) * B^(2*r-1) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hl (by unfold x; positivity)) (by positivity)
    _ = x^(2*r) * B^(2*r) := by rw [mul_comm B, mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega)]
    _ ≤ _ := h
    _ ≤ (A*B)^(2*r-2) * (A*B*(2+d)) * M := by
      apply mul_le_mul_of_nonneg_right _ hm
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith [mul_le_mul_of_nonneg_right hx hb.le]
    _ = _ := by
      rw [← mul_assoc ((A*B)^(2*r-2)), ← pow_succ, show 2*r-2+1 = 2*r-1 by omega, mul_pow]
      ring

end Chowla02

/- ShortClose -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

variable (S : Finset R3) [∀ P : S, Fact (Irreducible P.val)]
  [∀ P : S, Fintype (AdjoinRoot P.val)] [∀ P : S, DecidableEq (AdjoinRoot P.val)]
  {m t n r D : ℕ} [Fintype (V3 m)] [Fintype (V3 t)]

/-- A single common shift, with no constraint on the additive twist.
The remaining divisor cost is explicit, and the multiplier space no longer
occurs in the bound. -/
theorem shortSingle_bound_cut
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P ∧ 2*t ≤ P.natDegree)
    (hne : S.Nonempty) (c : R3) (χ : AddChar (V3 m) ℂ)
    (hn : n ≤ m-t) (ht : 2*t ≤ n) (hr : 0 < r)
    (hd : m+n ≤ (∏ P ∈ S,P).natDegree) (hm : (∏ P ∈ S,P).natDegree ≤ 2*r*t)
    (hD : ∀ U ∈ basisBox (m+n), U ≠ 0 → (shortDivs n U).card ≤ D) :
    (3:ℝ)^(n-t) * (max 0 (3^t * ‖∑ w : V3 m, χ w*shortSingle S c w‖ -
        3^m * (S.card:ℝ)))^(2*r) ≤ ((3:ℝ)^m)^(2*r-1) * (2+D) *
      ((3:ℝ)^(t*(2*r)) * ((S.card:ℝ)*(r:ℝ)^(2*r) + (33*(r:ℝ))^S.card) *
        Real.sqrt ((3:ℝ)^(∏ P ∈ S,P).natDegree)) := by
  obtain ⟨B₀,hc,hcut,hB⟩ := shortCut hn χ
  let _ := boxFintype (m-t)
  let _ : Fintype B₀ := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card] at hc
  have hb : Fintype.card B₀ ≤ 3^m := by
    refine (Fintype.card_le_of_injective (fun b : B₀ => b.val) Subtype.val_injective).trans ?_
    rw [degreeLT_card_three]
    exact Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  have h := shortSingle_cut S hS hne c χ B₀ hc hcut hB ht hr hd hm hD
  exact shortSingle_cancel (by positivity) (by positivity) (by exact_mod_cast hb)
    (by exact_mod_cast hc) (by positivity) hr h

end Chowla02

/- Local source credit: Chowla02, Task02ShortBound.lean. The proof text is included here. -/
