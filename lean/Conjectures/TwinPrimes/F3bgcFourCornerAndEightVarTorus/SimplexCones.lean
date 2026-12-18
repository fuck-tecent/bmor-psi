import Mathlib
import Conjectures.Goldbach.TgfqtShort.ToricWeight
import Conjectures.TwinPrimes.F3bgcFourCornerAndEightVarTorus.SubConeOps
import Conjectures.TwinPrimes.F3bgcFourCornerAndEightVarTorus.GradedAdjoin

/-
Standard 5D simplex fan, direct orthant free basis, and spread subcones
SCsprPartial (covering both the 1-copy cone SC1 with basis size 16 and
the k+1 copies cone SCspr k via free_adjoin_Y).
-/

noncomputable section

namespace F3bgcFourCorner

open Finset Module
open scoped Classical BigOperators
open Dwork TgfqtShortProof.HilbertStep TgfqtShortProof.Toric

section SimpFanDef

def simpFan : Fan (Fin 5) (Fin 5) where
  ray e := Pi.single e 1
  linear _ := 1
  unit e := by simp [Pi.single_apply]
  full := by
    refine top_unique fun x _ => ?_
    have hx : x = ∑ i : Fin 5, x i • castQ (Fin 5) (Pi.single i 1) := by
      ext j
      simp [castQ, Pi.single_apply]
    rw [hx]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

lemma simpFan_ray_inj : Function.Injective simpFan.ray := by
  intro i j h
  have hi := congrFun h i
  simp only [simpFan, Pi.single_apply, ite_true] at hi
  by_contra hne
  rw [ite_eq_right hne] at hi
  exact one_ne_zero hi

lemma simpFan_unimod : simpFan.unimod := by
  intro P
  let box : Finset (Fin 5) := univ.filter fun e => P.onFace (simpFan.point e)
  let dual (e : Fin 5) : (Fin 5 → ℤ) →+ ℤ :=
    { toFun := fun m => m e
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  refine ⟨⟨box, dual, fun e he => (mem_filter.mp he).2, fun a _ b _ => ?_, fun e he => ?_⟩⟩
  · simp only [dual, AddMonoidHom.coe_mk, ZeroHom.coe_mk, simpFan, Pi.single_apply]
    by_cases h : a = b <;> simp [h]
  · have hmem : e ∈ box := mem_filter.mpr ⟨mem_univ e, he⟩
    have hsum : (∑ a ∈ box, dual a (simpFan.ray e) • simpFan.ray a) =
        ∑ a ∈ box, if a = e then simpFan.ray a else 0 := by
      refine sum_congr rfl fun a _ => ?_
      simp only [dual, AddMonoidHom.coe_mk, ZeroHom.coe_mk, simpFan, Pi.single_apply]
      by_cases h : a = e <;> simp [h]
    rw [hsum, sum_ite_eq' box e, ite_eq_left hmem]

lemma simpFan_ND {k : Type} [Field k] {b : Fin 5 → k} (hb : ∀ i, b i ≠ 0) :
    simpFan.ND b := by
  intro χ _ _ hgrad s
  have hs := hgrad s
  have hterm : ∀ e : Fin 5, ((simpFan.ray e s : k) * b e) * χ (simpFan.point e) =
      if e = s then b s * χ (simpFan.point s) else 0 := by
    intro e
    simp only [simpFan, Pi.single_apply]
    by_cases h : e = s
    · subst h; simp
    · simp [h, Ne.symm h]
  simp_rw [hterm, sum_ite_eq', mem_univ, ite_true] at hs
  exact (mul_eq_zero.mp hs).resolve_left (hb s)

end SimpFanDef

section OrthantFree

def orthantCone (J : Type) [Fintype J] : SubCone J J where
  cone :=
    { carrier := { m : J → ℤ | ∀ j, 0 ≤ m j }
      zero_mem' := fun _ => le_refl 0, add_mem' := fun ha hb j => add_nonneg (ha j) (hb j) }
  w m := (∑ j, m.val j).toNat
  w_zero := by simp
  w_add a b := by
    have ha : 0 ≤ ∑ j, a.val j := sum_nonneg fun j _ => a.property j
    have hb : 0 ≤ ∑ j, b.val j := sum_nonneg fun j _ => b.property j
    change (∑ j, (a.val j + b.val j)).toNat ≤ _
    rw [sum_add_distrib, Int.toNat_add ha hb]
  w_nsmul n a := by
    have ha : 0 ≤ ∑ j, a.val j := sum_nonneg fun j _ => a.property j
    change (∑ j, (n : ℤ) * a.val j).toNat = _
    rw [← mul_sum, Int.toNat_mul (Int.natCast_nonneg n) ha, Int.toNat_natCast]
  w_eq_zero m hm := by
    have hsum : 0 ≤ ∑ j, m.val j := sum_nonneg fun j _ => m.property j
    have h0 : ∑ j, m.val j = 0 := by
      have := Int.toNat_of_nonneg hsum
      omega
    apply Subtype.ext; ext j
    exact (sum_eq_zero_iff_of_nonneg fun i _ => m.property i).mp h0 j (mem_univ j)
  ray e := Pi.single e 1
  ray_mem e j := by
    simp only [Pi.single_apply]
    split_ifs <;> omega
  w_ray e := by simp [Pi.single_apply]
  sublevel n := by
    let box := (j : J) → Set.Icc (0 : ℤ) (n : ℤ)
    let f : {m : { m : J → ℤ // ∀ j, 0 ≤ m j } // (∑ j, m.val j).toNat ≤ n} → box :=
      fun m j => ⟨m.val.val j, m.val.property j, by
        have hsum : 0 ≤ ∑ i, m.val.val i := sum_nonneg fun i _ => m.val.property i
        have hle : m.val.val j ≤ ∑ i, m.val.val i :=
          single_le_sum (fun i _ => m.val.property i) (mem_univ j)
        have htn := Int.toNat_of_nonneg hsum
        have hm := m.property
        omega⟩
    refine Finite.of_injective f fun a b h => Subtype.ext (Subtype.ext (funext fun j => ?_))
    exact congrArg Subtype.val (congrFun h j)
  sat := fun {x n} hn hm j => by
    have hj := hm j
    change 0 ≤ (n : ℤ) * x j at hj
    have hnp : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr hn
    nlinarith

lemma orthantCone_w_add {J : Type} [Fintype J] (a b : (orthantCone J).cone) :
    (orthantCone J).w (a + b) = (orthantCone J).w a + (orthantCone J).w b := by
  have ha : 0 ≤ ∑ j, a.val j := sum_nonneg fun j _ => a.property j
  have hb : 0 ≤ ∑ j, b.val j := sum_nonneg fun j _ => b.property j
  change (∑ j, (a.val j + b.val j)).toNat = (∑ j, a.val j).toNat + (∑ j, b.val j).toNat
  rw [sum_add_distrib, Int.toNat_add ha hb]

theorem orthantCone_free {k J : Type} [Field k] [Fintype J]
    {c : J → k} (hc : ∀ j, c j ≠ 0) :
    Free ((orthantCone J).w ∘ (fun _ : Unit => (0 : (orthantCone J).cone)))
      ((orthantCone J).deriv c)
      (grBasis k (orthantCone J) ∘ (fun _ : Unit => (0 : (orthantCone J).cone)))
      (grGrading k (orthantCone J)) := by
  let C := orthantCone J
  have hderiv : ∀ j : J, C.deriv c j = c j • grBasis k C (C.point j) := by
    intro j
    rw [SubCone.deriv]
    have hterm : ∀ e : J, ((C.ray e j : k) * c e) • grBasis k C (C.point e) =
        if e = j then c j • grBasis k C (C.point j) else 0 := by
      intro e
      change ((((Pi.single e (1 : ℤ) : J → ℤ) j : ℤ) : k) * c e) • _ = _
      simp only [Pi.single_apply]
      by_cases h : e = j
      · subst h; simp
      · simp [h, Ne.symm h]
    simp_rw [hterm, sum_ite_eq', mem_univ, ite_true]
  let emb : (J → ℕ) → C.cone := fun a => ⟨fun j => (a j : ℤ), fun j => Int.natCast_nonneg (a j)⟩
  have hemb_inj : Function.Injective emb := by
    intro a b h
    funext j
    have := congrFun (congrArg Subtype.val h) j
    exact Int.ofNat.inj this
  have hmul_b : ∀ x y : C.cone, grBasis k C x * grBasis k C y = grBasis k C (x + y) := fun x y => by
    rw [grBasis_mul, ite_eq_left (orthantCone_w_add x y)]
  have hprod_b : ∀ (s : Finset J) (g : J → C.cone),
      (∏ j ∈ s, grBasis k C (g j)) = grBasis k C (∑ j ∈ s, g j) := by
    intro s g
    induction s using Finset.induction with
    | empty => simp [grBasis_zero]
    | @insert j s hj ih => rw [prod_insert hj, sum_insert hj, ih, hmul_b]
  have hraised : ∀ a : J → ℕ,
      raised (C.deriv c) (grBasis k C ∘ fun _ : Unit => (0 : C.cone)) (a, ()) =
        (∏ j : J, c j ^ a j) • grBasis k C (emb a) := by
    intro a
    simp only [raised, Function.comp_apply, grBasis_zero, mul_one, hderiv, smul_pow,
      Finset.prod_smul, grBasis_pow, hprod_b]
    congr 2
    apply Subtype.ext; ext j
    rw [show (∑ i : J, a i • C.point i).val = ∑ i : J, a i • (C.point i).val from
      map_sum C.cone.subtype _ univ |>.trans (sum_congr rfl fun i _ => map_nsmul C.cone.subtype _ _)]
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, nsmul_eq_mul]
    have hterm : ∀ i : J, (a i : ℤ) * (C.point i).val j = if i = j then (a j : ℤ) else 0 := fun i => by
      change (a i : ℤ) * (Pi.single i (1 : ℤ) : J → ℤ) j = _
      simp only [Pi.single_apply]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    simp_rw [hterm, sum_ite_eq', mem_univ, ite_true]
    rfl
  refine ⟨C.deriv_mem c, fun _ => slice_basic (grBasis k C) C.w rfl, ?_, ?_⟩
  · intro n
    refine le_antisymm (gens_le _ _ _ (grGrading k C) (C.deriv_mem c)
      (fun _ => slice_basic (grBasis k C) C.w rfl) n) ?_
    change TgfqtShortProof.HilbertStep.slice (grBasis k C) C.w n ≤ _
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨m, hm⟩, rfl⟩
    let a : J → ℕ := fun j => (m.val j).toNat
    have ha_emb : emb a = m := by
      apply Subtype.ext; ext j
      exact Int.toNat_of_nonneg (m.property j)
    have hlev : level (C.w ∘ fun _ : Unit => (0 : C.cone)) (a, ()) = n := by
      simp only [level, Function.comp_apply, C.w_zero, add_zero]
      have hsum : ((∑ j : J, a j : ℕ) : ℤ) = ∑ j : J, m.val j := by
        rw [Nat.cast_sum]
        exact sum_congr rfl fun j _ => Int.toNat_of_nonneg (m.property j)
      have h2 : (∑ j : J, a j) = (∑ j : J, m.val j).toNat := by
        rw [← hsum, Int.toNat_natCast]
      exact h2.trans hm
    have hprod_nz : (∏ j : J, c j ^ a j) ≠ 0 :=
      prod_ne_zero_iff.mpr fun j _ => pow_ne_zero (a j) (hc j)
    have hmem : raised (C.deriv c) (grBasis k C ∘ fun _ : Unit => (0 : C.cone)) (a, ()) ∈
        generations (k := k) (C.w ∘ fun _ : Unit => (0 : C.cone)) (C.deriv c)
          (grBasis k C ∘ fun _ : Unit => (0 : C.cone)) n :=
      Submodule.subset_span ⟨⟨(a, ()), hlev⟩, rfl⟩
    have hsm := Submodule.smul_mem _ (∏ j : J, c j ^ a j)⁻¹ hmem
    rw [hraised a, smul_smul, inv_mul_cancel₀ hprod_nz, one_smul, ha_emb] at hsm
    exact hsm
  · intro n
    have hfn : (fun z : Shell J (C.w ∘ fun _ : Unit => (0 : C.cone)) n =>
        raised (C.deriv c) (grBasis k C ∘ fun _ : Unit => (0 : C.cone)) z.val) =
        fun z => (∏ j : J, c j ^ z.val.1 j) • grBasis k C (emb z.val.1) := by
      funext z
      rcases z with ⟨⟨a, u⟩, hz⟩
      cases u
      exact hraised a
    rw [hfn, linearIndependent_iff']
    intro s g hg z hz
    have hcoeff : ∑ x ∈ s, g x * ((∏ j : J, c j ^ x.val.1 j) *
        if emb x.val.1 = emb z.val.1 then (1 : k) else 0) = 0 := by
      have h1 := congrArg (fun v => (Finsupp.lapply (emb z.val.1) : (C.cone →₀ k) →ₗ[k] k)
        ((grBasis k C).repr v)) hg
      rw [map_sum, map_sum, map_zero, map_zero] at h1
      refine (sum_congr rfl fun x _ => ?_).symm.trans h1
      simp only [map_smul, Basis.repr_self, Finsupp.lapply_apply, smul_eq_mul, Finsupp.single_apply]
    have hterm : ∀ x ∈ s, g x * ((∏ j : J, c j ^ x.val.1 j) *
        if emb x.val.1 = emb z.val.1 then (1 : k) else 0) =
        if x = z then g z * ∏ j : J, c j ^ z.val.1 j else 0 := fun x _ => by
      by_cases hxz : x = z
      · subst hxz; simp
      · have hne : emb x.val.1 ≠ emb z.val.1 := fun h =>
          hxz (Subtype.ext (Prod.ext (hemb_inj h) (Subsingleton.elim _ _)))
        simp [hxz, hne]
    rw [sum_congr rfl hterm, sum_ite_eq' s z, ite_eq_left hz] at hcoeff
    exact (mul_eq_zero.mp hcoeff).resolve_right
      (prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (hc j))

end OrthantFree

section IntHelpers

lemma sum_le_single_of_nonpos {α : Type} (s : Finset α) (f : α → ℤ)
    (hf : ∀ a ∈ s, f a ≤ 0) {i : α} (hi : i ∈ s) :
    ∑ a ∈ s, f a ≤ f i := by
  have h := single_le_sum (f := fun a => -f a) (fun a ha => neg_nonneg.mpr (hf a ha)) hi
  rw [sum_neg_distrib] at h
  omega

lemma sum_subtype_eq_sum_dite {α β : Type} [Fintype α] [AddCommMonoid β]
    (P : α → Prop) [DecidablePred P] [Fintype {a : α // P a}] (f : {a : α // P a} → β) :
    (∑ x : {a : α // P a}, f x) = ∑ a : α, if h : P a then f ⟨a, h⟩ else 0 := by
  rw [← Finset.sum_subset (filter_subset P univ) fun a _ ha => by
    have hnp : ¬ P a := fun hp => ha (mem_filter.mpr ⟨mem_univ a, hp⟩)
    simp [hnp]]
  refine Finset.sum_bij (fun x _ => x.val) (fun x _ => mem_filter.mpr ⟨mem_univ _, x.property⟩)
    (fun _ _ _ _ h => Subtype.ext h)
    (fun a ha => ⟨⟨a, (mem_filter.mp ha).2⟩, mem_univ _, rfl⟩)
    (fun x _ => by simp [x.property])

lemma min_zero_add_le (x y : ℤ) : min x 0 + min y 0 ≤ min (x + y) 0 := by omega

lemma max_zero_add_le (x y : ℤ) : max (x + y) 0 ≤ max x 0 + max y 0 := by omega

lemma min_zero_nsmul (n : ℕ) (x : ℤ) : min ((n : ℤ) * x) 0 = (n : ℤ) * min x 0 := by
  by_cases hx : 0 ≤ x
  · rw [min_eq_right hx, mul_zero, min_eq_right (mul_nonneg (Int.natCast_nonneg n) hx)]
  · have hlt : x ≤ 0 := le_of_not_ge hx
    rw [min_eq_left hlt, min_eq_left (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg n) hlt)]

lemma max_zero_nsmul (n : ℕ) (x : ℤ) : max ((n : ℤ) * x) 0 = (n : ℤ) * max x 0 := by
  by_cases hx : 0 ≤ x
  · rw [max_eq_left hx, max_eq_left (mul_nonneg (Int.natCast_nonneg n) hx)]
  · have hlt : x ≤ 0 := le_of_not_ge hx
    rw [max_eq_right hlt, mul_zero, max_eq_right (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg n) hlt)]

def eraseOptionEquiv {α : Type} [DecidableEq α] {s : Finset α} {a₀ : α} (ha₀ : a₀ ∈ s) :
    { a : α // a ∈ s } ≃ Option { a : α // a ∈ s.erase a₀ } where
  toFun x := if h : x.val = a₀ then none else some ⟨x.val, mem_erase.mpr ⟨h, x.property⟩⟩
  invFun o := match o with
    | none => ⟨a₀, ha₀⟩
    | some x => ⟨x.val, mem_of_mem_erase x.property⟩
  left_inv x := by
    dsimp
    split_ifs with h
    · exact Subtype.ext h.symm
    · rfl
  right_inv o := by
    cases o with
    | none => simp
    | some x => simp [(mem_erase.mp x.property).1]

end IntHelpers

section SpreadSubCones

abbrev Ispr (k : ℕ) (Z : Finset (Fin (k + 1) × Fin 4)) :=
  { u : Fin (k + 1) × Fin 5 // ∀ p ∈ Z, u ≠ (p.1, p.2.succ) }

def kIdx (k : ℕ) (Z : Finset (Fin (k + 1) × Fin 4)) (j : Fin (k + 1)) : Ispr k Z :=
  ⟨(j, 0), fun p _ h => (Fin.succ_ne_zero p.2).symm (Prod.mk.inj h).2⟩

def zIdx (k : ℕ) (Z : Finset (Fin (k + 1) × Fin 4))
    (p : Fin (k + 1) × Fin 4) (hp : p ∉ Z) : Ispr k Z :=
  ⟨(p.1, p.2.succ), fun q hq h => hp (by
    have h1 := Prod.mk.inj h
    have h3 : p = q := Prod.ext h1.1 (Fin.succ_injective _ h1.2)
    exact h3 ▸ hq)⟩

lemma kIdx_inj {k : ℕ} {Z : Finset (Fin (k + 1) × Fin 4)} {j₁ j₂ : Fin (k + 1)}
    (h : kIdx k Z j₁ = kIdx k Z j₂) : j₁ = j₂ :=
  (Prod.mk.inj (congrArg Subtype.val h)).1

lemma zIdx_inj {k : ℕ} {Z : Finset (Fin (k + 1) × Fin 4)}
    {p q : Fin (k + 1) × Fin 4} {hp : p ∉ Z} {hq : q ∉ Z}
    (h : zIdx k Z p hp = zIdx k Z q hq) : p = q := by
  have h1 := Prod.mk.inj (congrArg Subtype.val h)
  exact Prod.ext h1.1 (Fin.succ_injective _ h1.2)

lemma zIdx_eq_of_eq {k : ℕ} {Z : Finset (Fin (k + 1) × Fin 4)}
    {p q : Fin (k + 1) × Fin 4} {hp : p ∉ Z} {hq : q ∉ Z} (h : p = q) :
    zIdx k Z p hp = zIdx k Z q hq := by
  subst h; rfl

lemma zIdx_ne_kIdx {k : ℕ} {Z : Finset (Fin (k + 1) × Fin 4)}
    (p : Fin (k + 1) × Fin 4) (hp : p ∉ Z) (j : Fin (k + 1)) :
    zIdx k Z p hp ≠ kIdx k Z j := fun h =>
  Fin.succ_ne_zero p.2 (Prod.mk.inj (congrArg Subtype.val h)).2

def valAtZ {k : ℕ} {Z : Finset (Fin (k + 1) × Fin 4)}
    (m : Ispr k Z → ℤ) (j : Fin (k + 1)) (i : Fin 4) : ℤ :=
  if h : (j, i) ∈ Z then 0 else m (zIdx k Z (j, i) h)

lemma valAtZ_of_mem {k : ℕ} {Z : Finset (Fin (k + 1) × Fin 4)}
    (m : Ispr k Z → ℤ) {j : Fin (k + 1)} {i : Fin 4} (h : (j, i) ∈ Z) :
    valAtZ m j i = 0 := by
  simp [valAtZ, h]

lemma valAtZ_of_not_mem {k : ℕ} {Z : Finset (Fin (k + 1) × Fin 4)}
    (m : Ispr k Z → ℤ) {j : Fin (k + 1)} {i : Fin 4} (h : (j, i) ∉ Z) :
    valAtZ m j i = m (zIdx k Z (j, i) h) := by
  simp [valAtZ, h]

lemma valAtZ_zero {k : ℕ} {Z : Finset (Fin (k + 1) × Fin 4)}
    (j : Fin (k + 1)) (i : Fin 4) : valAtZ (Z := Z) 0 j i = 0 := by
  simp [valAtZ]

lemma valAtZ_add {k : ℕ} {Z : Finset (Fin (k + 1) × Fin 4)}
    (a b : Ispr k Z → ℤ) (j : Fin (k + 1)) (i : Fin 4) :
    valAtZ (a + b) j i = valAtZ a j i + valAtZ b j i := by
  unfold valAtZ; split_ifs <;> simp

lemma valAtZ_nsmul {k : ℕ} {Z : Finset (Fin (k + 1) × Fin 4)}
    (n : ℕ) (a : Ispr k Z → ℤ) (j : Fin (k + 1)) (i : Fin 4) :
    valAtZ (n • a) j i = (n : ℤ) * valAtZ a j i := by
  unfold valAtZ; split_ifs <;> simp

abbrev Sspr (k : ℕ) (E Z : Finset (Fin (k + 1) × Fin 4)) :=
  Ispr k Z ⊕ { p : Fin (k + 1) × Fin 4 // p ∈ E }

def sprRay (k : ℕ) (E Z : Finset (Fin (k + 1) × Fin 4)) (hEZ : Disjoint E Z) :
    Sspr k E Z → Ispr k Z → ℤ
  | .inl u => Pi.single u 1
  | .inr ⟨p, hp⟩ =>
      Pi.single (kIdx k Z p.1) 1 -
        Pi.single (zIdx k Z p (Finset.disjoint_left.mp hEZ hp)) 1

def sprWeightInt {k : ℕ} {Z : Finset (Fin (k + 1) × Fin 4)} (m : Ispr k Z → ℤ) : ℤ :=
  ∑ j : Fin (k + 1), (m (kIdx k Z j) + ∑ i : Fin 4, max (valAtZ m j i) 0)

def SCsprPartial (k : ℕ) (E Z : Finset (Fin (k + 1) × Fin 4)) (hEZ : Disjoint E Z) :
    SubCone (Ispr k Z) (Sspr k E Z) where
  cone :=
    { carrier :=
        { m : Ispr k Z → ℤ |
          (∀ p : Fin (k + 1) × Fin 4, p ∉ E → 0 ≤ valAtZ m p.1 p.2) ∧
          (∀ j : Fin (k + 1), 0 ≤ m (kIdx k Z j) + ∑ i : Fin 4, min (valAtZ m j i) 0) }
      zero_mem' := ⟨fun _ _ => by simp [valAtZ_zero], fun _ => by simp [valAtZ_zero]⟩, add_mem' := fun {a b} ha hb =>
        ⟨fun p hp => by rw [valAtZ_add]; exact add_nonneg (ha.1 p hp) (hb.1 p hp),
         fun j => by
           have h1 := ha.2 j
           have h2 := hb.2 j
           have hmin : (∑ i : Fin 4, (min (valAtZ a j i) 0 + min (valAtZ b j i) 0)) ≤
               ∑ i : Fin 4, min (valAtZ (a + b) j i) 0 :=
             sum_le_sum fun i _ => by rw [valAtZ_add]; exact min_zero_add_le _ _
           rw [sum_add_distrib] at hmin
           change 0 ≤ a (kIdx k Z j) + b (kIdx k Z j) + _
           omega⟩ }
  w m := (sprWeightInt m.val).toNat
  w_zero := by simp [sprWeightInt, valAtZ_zero]
  w_add a b := by
    have ha_nn : 0 ≤ sprWeightInt a.val := sum_nonneg fun j _ => by
      have h1 := a.property.2 j
      have h2 : ∑ i : Fin 4, min (valAtZ a.val j i) 0 ≤ ∑ i : Fin 4, max (valAtZ a.val j i) 0 :=
        sum_le_sum fun i _ => le_trans (min_le_right _ _) (le_max_right _ _)
      omega
    have hb_nn : 0 ≤ sprWeightInt b.val := sum_nonneg fun j _ => by
      have h1 := b.property.2 j
      have h2 : ∑ i : Fin 4, min (valAtZ b.val j i) 0 ≤ ∑ i : Fin 4, max (valAtZ b.val j i) 0 :=
        sum_le_sum fun i _ => le_trans (min_le_right _ _) (le_max_right _ _)
      omega
    change (sprWeightInt (a.val + b.val)).toNat ≤ (sprWeightInt a.val).toNat + (sprWeightInt b.val).toNat
    rw [← Int.toNat_add ha_nn hb_nn]
    apply Int.toNat_le_toNat
    unfold sprWeightInt
    rw [← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    have hmax : ∑ i : Fin 4, max (valAtZ (a.val + b.val) j i) 0 ≤
        ∑ i : Fin 4, (max (valAtZ a.val j i) 0 + max (valAtZ b.val j i) 0) :=
      sum_le_sum fun i _ => by rw [valAtZ_add]; exact max_zero_add_le _ _
    rw [sum_add_distrib] at hmax
    change a.val (kIdx k Z j) + b.val (kIdx k Z j) + _ ≤ _
    omega
  w_nsmul n a := by
    have ha_nn : 0 ≤ sprWeightInt a.val := sum_nonneg fun j _ => by
      have h1 := a.property.2 j
      have h2 : ∑ i : Fin 4, min (valAtZ a.val j i) 0 ≤ ∑ i : Fin 4, max (valAtZ a.val j i) 0 :=
        sum_le_sum fun i _ => le_trans (min_le_right _ _) (le_max_right _ _)
      omega
    have hrew : sprWeightInt (n • a.val) = (n : ℤ) * sprWeightInt a.val := by
      unfold sprWeightInt
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      have h1 : (n • a.val) (kIdx k Z j) = (n : ℤ) * a.val (kIdx k Z j) := by simp
      rw [h1, mul_add, mul_sum]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      rw [valAtZ_nsmul, max_zero_nsmul]
    change (sprWeightInt (n • a.val)).toNat = n * (sprWeightInt a.val).toNat
    rw [hrew, Int.toNat_mul (Int.natCast_nonneg n) ha_nn, Int.toNat_natCast]
  w_eq_zero m hm := by
    have hj_nn : ∀ j : Fin (k + 1), 0 ≤ m.val (kIdx k Z j) + ∑ i : Fin 4, max (valAtZ m.val j i) 0 :=
      fun j => by
        have h1 := m.property.2 j
        have h2 : ∑ i : Fin 4, min (valAtZ m.val j i) 0 ≤ ∑ i : Fin 4, max (valAtZ m.val j i) 0 :=
          sum_le_sum fun i _ => le_trans (min_le_right _ _) (le_max_right _ _)
        omega
    have hsum_nn : 0 ≤ sprWeightInt m.val := sum_nonneg fun j _ => hj_nn j
    have hsum0 : sprWeightInt m.val = 0 := by
      have := Int.toNat_of_nonneg hsum_nn; omega
    have hj0 : ∀ j : Fin (k + 1), m.val (kIdx k Z j) + ∑ i : Fin 4, max (valAtZ m.val j i) 0 = 0 :=
      fun j => (sum_eq_zero_iff_of_nonneg fun r _ => hj_nn r).mp hsum0 j (mem_univ j)
    have hk0 : ∀ j : Fin (k + 1), m.val (kIdx k Z j) = 0 := fun j => by
      have h1 := m.property.2 j
      have h2 : ∑ i : Fin 4, min (valAtZ m.val j i) 0 ≤ 0 := sum_nonpos fun i _ => min_le_right _ _
      have h3 : 0 ≤ ∑ i : Fin 4, max (valAtZ m.val j i) 0 := sum_nonneg fun i _ => le_max_right _ _
      have h4 := hj0 j
      omega
    have hv0 : ∀ j i, valAtZ m.val j i = 0 := fun j i => by
      have h1 := m.property.2 j
      have h2 := hj0 j
      rw [hk0 j, zero_add] at h1 h2
      have hmax0 : max (valAtZ m.val j i) 0 = 0 :=
        (sum_eq_zero_iff_of_nonneg fun l _ => le_max_right _ _).mp h2 i (mem_univ i)
      have hmin0 : min (valAtZ m.val j i) 0 = 0 := by
        have hle := sum_le_single_of_nonpos univ (fun l => min (valAtZ m.val j l) 0)
          (fun l _ => min_le_right _ _) (mem_univ i)
        have := min_le_right (valAtZ m.val j i) 0
        omega
      omega
    apply Subtype.ext; ext ⟨⟨j, u⟩, hu⟩
    cases u using Fin.cases with
    | zero => exact hk0 j
    | succ i =>
      have hni : (j, i) ∉ Z := fun h => hu (j, i) h rfl
      have h := hv0 j i
      rw [valAtZ_of_not_mem m.val hni] at h
      exact h
  ray := sprRay k E Z hEZ
  ray_mem e := by
    cases e with
    | inl u =>
      constructor
      · intro p _
        unfold valAtZ
        split_ifs
        · exact le_refl 0
        · simp [sprRay, Pi.single_apply]; split_ifs <;> omega
      · intro j
        have hmin0 : ∀ i : Fin 4, min (valAtZ (sprRay k E Z hEZ (.inl u)) j i) 0 = 0 := fun i => by
          unfold valAtZ; split_ifs
          · simp
          · simp [sprRay, Pi.single_apply]; split_ifs <;> omega
        rw [sum_eq_zero fun i _ => hmin0 i, add_zero]
        simp only [sprRay, Pi.single_apply]
        split_ifs <;> omega
    | inr p =>
      rcases p with ⟨⟨j₀, i₀⟩, hp⟩
      have hpZ : (j₀, i₀) ∉ Z := Finset.disjoint_left.mp hEZ hp
      constructor
      · intro q hq
        have hne : q ≠ (j₀, i₀) := fun h => hq (h ▸ hp)
        unfold valAtZ
        split_ifs with hqZ
        · exact le_refl 0
        · simp only [sprRay, Pi.sub_apply, Pi.single_apply]
          rw [ite_eq_right (zIdx_ne_kIdx q hqZ j₀),
            ite_eq_right (fun h => hne (zIdx_inj h)), sub_self]
      · intro j
        have hval : ∀ i : Fin 4, valAtZ (sprRay k E Z hEZ (.inr ⟨(j₀, i₀), hp⟩)) j i =
            if (j, i) = (j₀, i₀) then -1 else 0 := fun i => by
          by_cases hjiZ : (j, i) ∈ Z
          · rw [valAtZ_of_mem _ hjiZ, ite_eq_right (fun h : (j, i) = (j₀, i₀) => hpZ (h ▸ hjiZ))]
          · rw [valAtZ_of_not_mem _ hjiZ]
            simp only [sprRay, Pi.sub_apply, Pi.single_apply,
              ite_eq_right (zIdx_ne_kIdx (j, i) hjiZ j₀), zero_sub]
            by_cases he : (j, i) = (j₀, i₀)
            · rw [ite_eq_left (zIdx_eq_of_eq he), ite_eq_left he]
            · rw [ite_eq_right (fun h => he (zIdx_inj h)), ite_eq_right he, neg_zero]
        have hkval : sprRay k E Z hEZ (.inr ⟨(j₀, i₀), hp⟩) (kIdx k Z j) =
            if j = j₀ then 1 else 0 := by
          simp only [sprRay, Pi.sub_apply, Pi.single_apply,
            ite_eq_right (zIdx_ne_kIdx (j₀, i₀) hpZ j).symm, sub_zero]
          by_cases he : j = j₀
          · subst he; rw [ite_eq_left rfl, ite_eq_left rfl]
          · rw [ite_eq_right (fun h => he (kIdx_inj h)), ite_eq_right he]
        rw [hkval]
        simp_rw [hval]
        by_cases hj : j = j₀
        · subst hj
          have hsum : (∑ i : Fin 4, min (if (j, i) = (j, i₀) then (-1 : ℤ) else 0) 0) = -1 := by
            have hterm : ∀ i : Fin 4, min (if (j, i) = (j, i₀) then (-1 : ℤ) else 0) 0 =
                if i = i₀ then -1 else 0 := fun i => by by_cases hi : i = i₀ <;> simp [hi]
            simp_rw [hterm, sum_ite_eq', mem_univ, ite_true]
          rw [ite_eq_left rfl, hsum]; norm_num
        · have hsum : (∑ i : Fin 4, min (if (j, i) = (j₀, i₀) then (-1 : ℤ) else 0) 0) = 0 :=
            sum_eq_zero fun i _ => by simp [hj]
          rw [ite_eq_right hj, hsum, add_zero]
  w_ray e := by
    cases e with
    | inl u =>
      rcases u with ⟨⟨j₀, v⟩, hv⟩
      cases v using Fin.cases with
      | zero =>
        have hval0 : ∀ j i, valAtZ (sprRay k E Z hEZ (.inl ⟨(j₀, 0), hv⟩)) j i = 0 := fun j i => by
          by_cases hZ : (j, i) ∈ Z
          · exact valAtZ_of_mem _ hZ
          · rw [valAtZ_of_not_mem _ hZ]
            simp only [sprRay, Pi.single_apply]
            exact ite_eq_right (zIdx_ne_kIdx (j, i) hZ j₀)
        have hsum : sprWeightInt (sprRay k E Z hEZ (.inl ⟨(j₀, 0), hv⟩)) = 1 := by
          unfold sprWeightInt
          simp_rw [hval0, max_self, sum_const_zero, add_zero]
          have hterm : ∀ j : Fin (k + 1),
              sprRay k E Z hEZ (.inl ⟨(j₀, 0), hv⟩) (kIdx k Z j) = if j = j₀ then 1 else 0 :=
            fun j => by
              change (Pi.single (kIdx k Z j₀) (1 : ℤ) : Ispr k Z → ℤ) (kIdx k Z j) = _
              simp only [Pi.single_apply]
              by_cases hj : j = j₀
              · subst hj; rw [ite_eq_left rfl, ite_eq_left rfl]
              · rw [ite_eq_right (fun h => hj (kIdx_inj h)), ite_eq_right hj]
          simp_rw [hterm, sum_ite_eq', mem_univ, ite_true]
        change (sprWeightInt _).toNat = 1
        rw [hsum]; rfl
      | succ i₀ =>
        have hni₀ : (j₀, i₀) ∉ Z := fun h => hv (j₀, i₀) h rfl
        have hu_eq : (⟨(j₀, i₀.succ), hv⟩ : Ispr k Z) = zIdx k Z (j₀, i₀) hni₀ := rfl
        have hk0 : ∀ j, sprRay k E Z hEZ (.inl ⟨(j₀, i₀.succ), hv⟩) (kIdx k Z j) = 0 := fun j => by
          simp only [sprRay, Pi.single_apply]
          exact ite_eq_right (zIdx_ne_kIdx (j₀, i₀) hni₀ j).symm
        have hval : ∀ j i, valAtZ (sprRay k E Z hEZ (.inl ⟨(j₀, i₀.succ), hv⟩)) j i =
            if (j, i) = (j₀, i₀) then 1 else 0 := fun j i => by
          by_cases hZ : (j, i) ∈ Z
          · rw [valAtZ_of_mem _ hZ, ite_eq_right (fun h : (j, i) = (j₀, i₀) => hni₀ (h ▸ hZ))]
          · rw [valAtZ_of_not_mem _ hZ, hu_eq]
            simp only [sprRay, Pi.single_apply]
            by_cases hji : (j, i) = (j₀, i₀)
            · rw [ite_eq_left (zIdx_eq_of_eq hji), ite_eq_left hji]
            · rw [ite_eq_right (fun h => hji (zIdx_inj h)), ite_eq_right hji]
        have hsum : sprWeightInt (sprRay k E Z hEZ (.inl ⟨(j₀, i₀.succ), hv⟩)) = 1 := by
          unfold sprWeightInt
          simp_rw [hk0, zero_add, hval]
          have hinner : ∀ j : Fin (k + 1),
              (∑ i : Fin 4, max (if (j, i) = (j₀, i₀) then (1 : ℤ) else 0) 0) =
                if j = j₀ then 1 else 0 := fun j => by
            by_cases hj : j = j₀
            · subst hj
              have hterm : ∀ i : Fin 4, max (if (j, i) = (j, i₀) then (1 : ℤ) else 0) 0 =
                  if i = i₀ then 1 else 0 := fun i => by by_cases hi : i = i₀ <;> simp [hi]
              simp_rw [hterm, sum_ite_eq']; simp
            · rw [ite_eq_right hj]
              exact sum_eq_zero fun i _ => by simp [hj]
          simp_rw [hinner, sum_ite_eq', mem_univ, ite_true]
        change (sprWeightInt _).toNat = 1
        rw [hsum]; rfl
    | inr p =>
      rcases p with ⟨⟨j₀, i₀⟩, hp⟩
      have hpZ : (j₀, i₀) ∉ Z := Finset.disjoint_left.mp hEZ hp
      have hmax0 : ∀ j i, max (valAtZ (sprRay k E Z hEZ (.inr ⟨(j₀, i₀), hp⟩)) j i) 0 = 0 :=
        fun j i => by
          by_cases hZ : (j, i) ∈ Z
          · rw [valAtZ_of_mem _ hZ]; simp
          · rw [valAtZ_of_not_mem _ hZ]
            simp only [sprRay, Pi.sub_apply, Pi.single_apply,
              ite_eq_right (zIdx_ne_kIdx (j, i) hZ j₀), zero_sub]
            split_ifs <;> norm_num
      have hkval : ∀ j, sprRay k E Z hEZ (.inr ⟨(j₀, i₀), hp⟩) (kIdx k Z j) =
          if j = j₀ then 1 else 0 := fun j => by
        simp only [sprRay, Pi.sub_apply, Pi.single_apply,
          ite_eq_right (zIdx_ne_kIdx (j₀, i₀) hpZ j).symm, sub_zero]
        by_cases hj : j = j₀
        · subst hj; rw [ite_eq_left rfl, ite_eq_left rfl]
        · rw [ite_eq_right (fun h => hj (kIdx_inj h)), ite_eq_right hj]
      have hsum : sprWeightInt (sprRay k E Z hEZ (.inr ⟨(j₀, i₀), hp⟩)) = 1 := by
        unfold sprWeightInt
        simp_rw [hmax0, sum_const_zero, add_zero, hkval, sum_ite_eq', mem_univ, ite_true]
      change (sprWeightInt _).toNat = 1
      rw [hsum]; rfl
  sublevel n := by
    let box := (u : Ispr k Z) → Set.Icc (-(n : ℤ)) (n : ℤ)
    let f : { m : { m : Ispr k Z → ℤ //
          (∀ p : Fin (k + 1) × Fin 4, p ∉ E → 0 ≤ valAtZ m p.1 p.2) ∧
          (∀ j : Fin (k + 1), 0 ≤ m (kIdx k Z j) + ∑ i : Fin 4, min (valAtZ m j i) 0) } //
        (sprWeightInt m.val).toNat ≤ n } → box := fun ⟨⟨m, hm⟩, hwn⟩ u => ⟨m u, by
      have hj_nn : ∀ j : Fin (k + 1), 0 ≤ m (kIdx k Z j) + ∑ i : Fin 4, max (valAtZ m j i) 0 :=
        fun j => by
          have h1 := hm.2 j
          have h2 : ∑ i : Fin 4, min (valAtZ m j i) 0 ≤ ∑ i : Fin 4, max (valAtZ m j i) 0 :=
            sum_le_sum fun i _ => le_trans (min_le_right _ _) (le_max_right _ _)
          omega
      have hsum_le : sprWeightInt m ≤ (n : ℤ) := by
        have hnn : 0 ≤ sprWeightInt m := sum_nonneg fun j _ => hj_nn j
        have htn : ((sprWeightInt m).toNat : ℤ) = sprWeightInt m := Int.toNat_of_nonneg hnn
        have hwn' : ((sprWeightInt m).toNat : ℤ) ≤ (n : ℤ) := Int.ofNat_le.mpr hwn
        omega
      rcases u with ⟨⟨j, v⟩, hv⟩
      have hterm_le : m (kIdx k Z j) + ∑ i : Fin 4, max (valAtZ m j i) 0 ≤ n :=
        (single_le_sum (fun r _ => hj_nn r) (mem_univ j)).trans hsum_le
      have hk_nn : 0 ≤ m (kIdx k Z j) := by
        have h1 := hm.2 j
        have h2 : ∑ i : Fin 4, min (valAtZ m j i) 0 ≤ 0 := sum_nonpos fun i _ => min_le_right _ _
        omega
      have hmax_nn : 0 ≤ ∑ i : Fin 4, max (valAtZ m j i) 0 := sum_nonneg fun i _ => le_max_right _ _
      rw [Set.mem_Icc]
      cases v using Fin.cases with
      | zero =>
        change -(n : ℤ) ≤ m (kIdx k Z j) ∧ m (kIdx k Z j) ≤ n
        omega
      | succ i =>
        have hni : (j, i) ∉ Z := fun h => hv (j, i) h rfl
        have heq : m ⟨(j, i.succ), hv⟩ = valAtZ m j i := (valAtZ_of_not_mem m hni).symm
        rw [heq]
        have hle_max : valAtZ m j i ≤ ∑ l : Fin 4, max (valAtZ m j l) 0 :=
          (le_max_left _ _).trans (single_le_sum (fun l _ => le_max_right _ _) (mem_univ i))
        have hge_min : ∑ l : Fin 4, min (valAtZ m j l) 0 ≤ valAtZ m j i :=
          (sum_le_single_of_nonpos univ (fun l => min (valAtZ m j l) 0)
            (fun l _ => min_le_right _ _) (mem_univ i)).trans (min_le_left _ _)
        have h2 := hm.2 j
        omega⟩
    refine Finite.of_injective f fun a b h => Subtype.ext (Subtype.ext (funext fun u => ?_))
    exact congrArg Subtype.val (congrFun h u)
  sat := fun {x n} hn hx => by
    have hnp : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr hn
    constructor
    · intro p hp
      have h1 := hx.1 p hp
      rw [valAtZ_nsmul] at h1
      nlinarith
    · intro j
      have h1 := hx.2 j
      have h2 : (n • x) (kIdx k Z j) + ∑ i : Fin 4, min (valAtZ (n • x) j i) 0 =
          (n : ℤ) * (x (kIdx k Z j) + ∑ i : Fin 4, min (valAtZ x j i) 0) := by
        rw [Pi.smul_apply, nsmul_eq_mul, mul_add, mul_sum]
        congr 1
        refine sum_congr rfl fun i _ => ?_
        rw [valAtZ_nsmul, min_zero_nsmul]
      rw [h2] at h1
      nlinarith

private lemma sprPartial_empty_free {k_f : Type} [Field k_f] (k : ℕ)
    (Z : Finset (Fin (k + 1) × Fin 4))
    (c_pos : Fin (k + 1) × Fin 5 → k_f) (c_neg : Fin (k + 1) × Fin 4 → k_f)
    (hcp : ∀ u, c_pos u ≠ 0) :
    let C := SCsprPartial k ∅ Z (Finset.disjoint_empty_left Z)
    let c : Sspr k ∅ Z → k_f := Sum.elim (fun u => c_pos u.val) (fun p => c_neg p.val)
    ∃ (B : Type) (_ : Fintype B) (r : B → C.cone),
      Fintype.card B = 1 ∧
      Free (C.w ∘ r) (C.deriv c) (grBasis k_f C ∘ r) (grGrading k_f C) := by
  intro C c
  have hmem_iff : ∀ m : Ispr k Z → ℤ, m ∈ C.cone ↔ m ∈ (orthantCone (Ispr k Z)).cone := by
    intro m
    constructor
    · intro hm ⟨⟨j, v⟩, hv⟩
      cases v using Fin.cases with
      | zero =>
        have h1 := hm.2 j
        have h2 : ∑ i : Fin 4, min (valAtZ m j i) 0 ≤ 0 := sum_nonpos fun i _ => min_le_right _ _
        change 0 ≤ m (kIdx k Z j)
        omega
      | succ i =>
        have hni : (j, i) ∉ Z := fun h => hv (j, i) h rfl
        have h1 := hm.1 (j, i) (notMem_empty _)
        rw [valAtZ_of_not_mem m hni] at h1
        exact h1
    · intro hm
      constructor
      · intro p _
        unfold valAtZ; split_ifs
        · exact le_refl 0
        · exact hm _
      · intro j
        have hmin0 : ∀ i : Fin 4, min (valAtZ m j i) 0 = 0 := fun i => by
          unfold valAtZ; split_ifs
          · simp
          · exact min_eq_right (hm _)
        simp_rw [hmin0, sum_const_zero, add_zero]
        exact hm (kIdx k Z j)
  let eC : (orthantCone (Ispr k Z)).cone ≃+ C.cone :=
    { toFun := fun m => ⟨m.val, (hmem_iff m.val).mpr m.property⟩
      invFun := fun m => ⟨m.val, (hmem_iff m.val).mp m.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  have hw : ∀ m : (orthantCone (Ispr k Z)).cone, C.w (eC m) = (orthantCone (Ispr k Z)).w m := by
    intro m
    have hsum : sprWeightInt m.val = ∑ u : Ispr k Z, m.val u := by
      unfold sprWeightInt
      have hmax : ∀ j i, max (valAtZ m.val j i) 0 = valAtZ m.val j i := fun j i => by
        unfold valAtZ; split_ifs
        · simp
        · exact max_eq_left (m.property _)
      simp_rw [hmax]
      have hrhs : (∑ u : Ispr k Z, m.val u) =
          ∑ u : Fin (k + 1) × Fin 5, if h : ∀ p ∈ Z, u ≠ (p.1, p.2.succ) then m.val ⟨u, h⟩ else 0 :=
        sum_subtype_eq_sum_dite (fun u : Fin (k + 1) × Fin 5 => ∀ p ∈ Z, u ≠ (p.1, p.2.succ))
          (fun u => m.val u)
      rw [hrhs, Fintype.sum_prod_type]
      refine sum_congr rfl fun j _ => ?_
      rw [Fin.sum_univ_succ (n := 4)]
      congr 1
      · split_ifs with h
        · rfl
        · exact absurd (kIdx k Z j).property h
      · refine sum_congr rfl fun i _ => ?_
        by_cases hZ : (j, i) ∈ Z
        · rw [valAtZ_of_mem _ hZ]
          split_ifs with h
          · exact absurd rfl (h (j, i) hZ)
          · rfl
        · rw [valAtZ_of_not_mem _ hZ]
          split_ifs with h
          · rfl
          · exact absurd (zIdx k Z (j, i) hZ).property h
    change (sprWeightInt m.val).toNat = (∑ u : Ispr k Z, m.val u).toNat
    rw [hsum]
  let c0 : Ispr k Z → k_f := fun u => c_pos u.val
  have hderiv : ∀ i : Ispr k Z,
      grMap eC.toAddMonoidHom hw ((orthantCone (Ispr k Z)).deriv c0 i) = C.deriv c i := by
    intro i
    simp only [SubCone.deriv, map_sum, map_smul]
    rw [Fintype.sum_sum_type]
    have hempty : (∑ p : { p : Fin (k + 1) × Fin 4 // p ∈ (∅ : Finset _) },
        ((C.ray (.inr p) i : k_f) * c (.inr p)) • grBasis k_f C (C.point (.inr p))) = 0 :=
      sum_eq_zero fun p _ => absurd p.property (notMem_empty _)
    rw [hempty, add_zero]
    have hray_eq : ∀ u v : Ispr k Z, (orthantCone (Ispr k Z)).ray u v = C.ray (.inl u) v :=
      fun u v => by
        simp only [orthantCone, C, SCsprPartial, sprRay, Pi.single_apply]
        by_cases h : v = u <;> simp [h]
    refine sum_congr rfl fun u _ => ?_
    rw [grMap_basis (k := k_f) eC.toAddMonoidHom hw ((orthantCone (Ispr k Z)).point u)]
    have hpt : eC.toAddMonoidHom ((orthantCone (Ispr k Z)).point u) = C.point (.inl u) := by
      apply Subtype.ext; ext v; exact hray_eq u v
    rw [hpt, hray_eq u i]; rfl
  have hfree0 := orthantCone_free (k := k_f) (J := Ispr k Z) (c := c0) (fun u => hcp u.val)
  exact ⟨Unit, inferInstance, eC ∘ fun _ => 0, rfl,
    free_of_subcone_iso (Equiv.refl _) eC hw hderiv hfree0⟩

theorem sprPartial_free {k_f : Type} [Field k_f] (k : ℕ)
    (c_pos : Fin (k + 1) × Fin 5 → k_f) (c_neg : Fin (k + 1) × Fin 4 → k_f)
    (hcp : ∀ u, c_pos u ≠ 0) (hcn : ∀ p, c_neg p ≠ 0)
    (E Z : Finset (Fin (k + 1) × Fin 4)) (hEZ : Disjoint E Z) :
    let C := SCsprPartial k E Z hEZ
    let c : Sspr k E Z → k_f := Sum.elim (fun u => c_pos u.val) (fun p => c_neg p.val)
    ∃ (B : Type) (_ : Fintype B) (r : B → C.cone),
      Fintype.card B = 2 ^ E.card ∧
      Free (C.w ∘ r) (C.deriv c) (grBasis k_f C ∘ r) (grGrading k_f C) := by
  induction hcard : E.card generalizing E Z with
  | zero =>
    have hE : E = ∅ := card_eq_zero.mp hcard
    subst hE
    simpa only [card_empty, pow_zero] using sprPartial_empty_free k Z c_pos c_neg hcp
  | succ m ih =>
    intro C c
    have hne : E.Nonempty := card_pos.mp (by omega)
    obtain ⟨⟨j₀, i₀⟩, hp₀⟩ := hne
    let E' := E.erase (j₀, i₀)
    let Z' := insert (j₀, i₀) Z
    have hp₀Z : (j₀, i₀) ∉ Z := Finset.disjoint_left.mp hEZ hp₀
    have hE'Z : Disjoint E' Z := Finset.disjoint_of_subset_left (erase_subset _ E) hEZ
    have hE'Z' : Disjoint E' Z' := by
      rw [disjoint_insert_right]
      exact ⟨notMem_erase _ E, hE'Z⟩
    have hm_card : E'.card = m := by
      have h1 : E'.card = E.card - 1 := card_erase_of_mem hp₀
      omega
    obtain ⟨B₁, hB₁, r₁, hc₁, hf₁⟩ := ih E' Z hE'Z hm_card
    obtain ⟨B₂, hB₂, r₂, hc₂, hf₂⟩ := ih E' Z' hE'Z' hm_card
    let C_pos := SCsprPartial k E' Z hE'Z
    let C_face := SCsprPartial k E' Z' hE'Z'
    let c_pos' : Sspr k E' Z → k_f := Sum.elim (fun u => c_pos u.val) (fun p => c_neg p.val)
    let c_face' : Sspr k E' Z' → k_f := Sum.elim (fun u => c_pos u.val) (fun p => c_neg p.val)
    let t : Ispr k Z := zIdx k Z (j₀, i₀) hp₀Z
    let eI : Option (Ispr k Z') ≃ Ispr k Z :=
      { toFun := fun o => match o with
          | none => t
          | some ⟨u, hu⟩ => ⟨u, fun q hq => hu q (mem_insert_of_mem hq)⟩
        invFun := fun u => if hu : u = t then none else some ⟨u.val, fun q hq => by
          rcases mem_insert.mp hq with rfl | hqZ
          · intro heq; exact hu (Subtype.ext heq)
          · exact u.property q hqZ⟩
        left_inv := fun o => by
          cases o with
          | none => simp
          | some u =>
            have hne' : (⟨u.val, fun q hq => u.property q (mem_insert_of_mem hq)⟩ : Ispr k Z) ≠ t :=
              fun h => u.property (j₀, i₀) (mem_insert_self _ Z) (congrArg Subtype.val h)
            simp [hne']
        right_inv := fun u => by
          dsimp
          split_ifs with hu
          · exact hu.symm
          · rfl }
    let ins_pos : C_pos.cone →+ C.cone :=
      { toFun := fun m => ⟨m.val,
          ⟨fun q hq => m.property.1 q (fun h => hq (mem_of_mem_erase h)), m.property.2⟩⟩
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hpos_inj : Function.Injective ins_pos := fun a b h =>
      Subtype.ext (congrArg (fun x : C.cone => x.val) h)
    have hpos_w : ∀ m, C.w (ins_pos m) = C_pos.w m := fun _ => rfl
    have hpos_mem : ∀ m : C.cone, 0 ≤ m.val t ↔ m ∈ Set.range ins_pos := fun m => by
      constructor
      · intro ht
        refine ⟨⟨m.val, ⟨fun q hq => ?_, m.property.2⟩⟩, rfl⟩
        by_cases hqp : q = (j₀, i₀)
        · subst hqp; rw [valAtZ_of_not_mem m.val hp₀Z]; exact ht
        · exact m.property.1 q (fun h => hq (mem_erase.mpr ⟨hqp, h⟩))
      · rintro ⟨m₁, rfl⟩
        have h1 := m₁.property.1 (j₀, i₀) (notMem_erase _ E)
        rw [valAtZ_of_not_mem m₁.val hp₀Z] at h1
        exact h1
    let extF : (Ispr k Z' → ℤ) → (Ispr k Z → ℤ) := fun m u =>
      if h : u = t then 0 else m ⟨u.val, fun q hq => by
        rcases mem_insert.mp hq with rfl | hqZ
        · intro heq; exact h (Subtype.ext heq)
        · exact u.property q hqZ⟩
    have hext_val : ∀ (m : Ispr k Z' → ℤ) (j : Fin (k + 1)) (i : Fin 4),
        valAtZ (Z := Z) (extF m) j i = valAtZ (Z := Z') m j i := fun m j i => by
      by_cases hji : (j, i) = (j₀, i₀)
      · have h1 : (j, i) ∈ Z' := hji ▸ mem_insert_self _ Z
        have h2 : (j, i) ∉ Z := hji ▸ hp₀Z
        rw [valAtZ_of_not_mem _ h2, valAtZ_of_mem _ h1]
        have ht_eq : zIdx k Z (j, i) h2 = t := zIdx_eq_of_eq hji
        unfold extF; simp [ht_eq]
      · by_cases hZ : (j, i) ∈ Z
        · rw [valAtZ_of_mem _ hZ, valAtZ_of_mem _ (mem_insert_of_mem hZ)]
        · have hZ' : (j, i) ∉ Z' := fun h => by
            rcases mem_insert.mp h with h1 | h2
            · exact hji h1
            · exact hZ h2
          rw [valAtZ_of_not_mem _ hZ, valAtZ_of_not_mem _ hZ']
          have hne_t : zIdx k Z (j, i) hZ ≠ t := fun h => hji (zIdx_inj h)
          unfold extF; simp only [hne_t, dite_false]
          exact congrArg m (Subtype.ext rfl)
    have hext_k : ∀ (m : Ispr k Z' → ℤ) (j : Fin (k + 1)),
        extF m (kIdx k Z j) = m (kIdx k Z' j) := fun m j => by
      unfold extF
      split_ifs with h
      · exact absurd h.symm (zIdx_ne_kIdx (j₀, i₀) hp₀Z j)
      · rfl
    let ins_face : C_face.cone →+ C.cone :=
      { toFun := fun m => ⟨extF m.val,
          ⟨fun q hq => by rw [hext_val]; exact m.property.1 q (fun h => hq (mem_of_mem_erase h)),
           fun j => by rw [hext_k]; simp_rw [hext_val]; exact m.property.2 j⟩⟩
        map_zero' := by
          apply Subtype.ext; ext u
          change extF 0 u = 0
          unfold extF; split_ifs <;> rfl
        map_add' := fun a b => by
          apply Subtype.ext; ext u
          change extF (a.val + b.val) u = extF a.val u + extF b.val u
          unfold extF; split_ifs <;> simp }
    have hface_inj : Function.Injective ins_face := fun a b h => by
      apply Subtype.ext; ext u
      have hu := congrFun (congrArg (fun x : C.cone => x.val) h) (eI (some u))
      have hne_t : eI (some u) ≠ t := fun he =>
        u.property (j₀, i₀) (mem_insert_self _ Z) (congrArg Subtype.val he)
      change extF a.val (eI (some u)) = extF b.val (eI (some u)) at hu
      unfold extF at hu
      split_ifs at hu with h1
      · exact absurd h1 hne_t
      · exact hu
    have hface_w : ∀ m, C.w (ins_face m) = C_face.w m := fun m => by
      change (sprWeightInt (extF m.val)).toNat = (sprWeightInt m.val).toNat
      unfold sprWeightInt
      simp_rw [hext_k, hext_val]
    have hface_mem : ∀ m : C.cone, m.val t = 0 ↔ m ∈ Set.range ins_face := fun m => by
      constructor
      · intro ht0
        let m₀ : Ispr k Z' → ℤ := fun u => m.val (eI (some u))
        have hm₀_eq : extF m₀ = m.val := by
          ext u
          unfold extF
          split_ifs with hu
          · subst hu; exact ht0.symm
          · rfl
        have hm₀_mem : m₀ ∈ C_face.cone := by
          constructor
          · intro q hq
            rw [← hext_val, hm₀_eq]
            by_cases hqp : q = (j₀, i₀)
            · subst hqp; rw [valAtZ_of_not_mem m.val hp₀Z]; exact ht0.ge
            · exact m.property.1 q (fun h => hq (mem_erase.mpr ⟨hqp, h⟩))
          · intro j
            rw [← hext_k m₀ j]
            simp_rw [← hext_val m₀]
            rw [hm₀_eq]
            exact m.property.2 j
        exact ⟨⟨m₀, hm₀_mem⟩, Subtype.ext hm₀_eq⟩
      · rintro ⟨m₀, rfl⟩
        change extF m₀.val t = 0
        unfold extF; simp
    let yIdx : Sspr k E Z := .inr ⟨(j₀, i₀), hp₀⟩
    have hy_t : C.ray yIdx t = -1 := by
      simp only [C, SCsprPartial, yIdx, sprRay, Pi.sub_apply, Pi.single_apply, t,
        ite_eq_right (zIdx_ne_kIdx (j₀, i₀) hp₀Z j₀), ite_true]
      norm_num
    have hy_w_calc : ∀ m : C.cone,
        sprWeightInt (C.point yIdx + m).val =
          sprWeightInt m.val + (1 + max (m.val t - 1) 0 - max (m.val t) 0) := by
      intro m
      unfold sprWeightInt
      have hkv : ∀ j, (C.point yIdx + m).val (kIdx k Z j) =
          m.val (kIdx k Z j) + if j = j₀ then 1 else 0 := fun j => by
        change sprRay k E Z hEZ yIdx (kIdx k Z j) + m.val (kIdx k Z j) = _
        simp only [yIdx, sprRay, Pi.sub_apply, Pi.single_apply,
          ite_eq_right (zIdx_ne_kIdx (j₀, i₀) hp₀Z j).symm, sub_zero]
        by_cases hj : j = j₀
        · subst hj; rw [ite_eq_left rfl, ite_eq_left rfl]; ring
        · rw [ite_eq_right (fun h => hj (kIdx_inj h)), ite_eq_right hj]; ring
      have hzv : ∀ j i, valAtZ (C.point yIdx + m).val j i =
          valAtZ m.val j i - if (j, i) = (j₀, i₀) then 1 else 0 := fun j i => by
        rw [show (C.point yIdx + m).val = C.ray yIdx + m.val from rfl, valAtZ_add]
        have hy_z : valAtZ (C.ray yIdx) j i = if (j, i) = (j₀, i₀) then -1 else 0 := by
          by_cases hZ : (j, i) ∈ Z
          · rw [valAtZ_of_mem _ hZ, ite_eq_right (fun h : (j, i) = (j₀, i₀) => hp₀Z (h ▸ hZ))]
          · rw [valAtZ_of_not_mem _ hZ]
            simp only [C, SCsprPartial, yIdx, sprRay, Pi.sub_apply, Pi.single_apply,
              ite_eq_right (zIdx_ne_kIdx (j, i) hZ j₀), zero_sub]
            by_cases hji : (j, i) = (j₀, i₀)
            · rw [ite_eq_left (zIdx_eq_of_eq hji), ite_eq_left hji]
            · rw [ite_eq_right (fun h => hji (zIdx_inj h)), ite_eq_right hji, neg_zero]
        rw [hy_z]; split_ifs <;> ring
      have hterm : ∀ j : Fin (k + 1),
          ((C.point yIdx + m).val (kIdx k Z j) +
            ∑ i : Fin 4, max (valAtZ (C.point yIdx + m).val j i) 0) =
          (m.val (kIdx k Z j) + ∑ i : Fin 4, max (valAtZ m.val j i) 0) +
            if j = j₀ then (1 + max (m.val t - 1) 0 - max (m.val t) 0) else 0 := by
        intro j
        rw [hkv j]
        simp_rw [hzv]
        by_cases hj : j = j₀
        · subst hj
          rw [ite_eq_left rfl, ite_eq_left rfl]
          have hdiff : (∑ i : Fin 4, max (valAtZ m.val j i - if (j, i) = (j, i₀) then 1 else 0) 0) -
              (∑ i : Fin 4, max (valAtZ m.val j i) 0) =
              max (m.val t - 1) 0 - max (m.val t) 0 := by
            rw [← sum_sub_distrib]
            have h1 : ∀ i : Fin 4,
                max (valAtZ m.val j i - if (j, i) = (j, i₀) then 1 else 0) 0 - max (valAtZ m.val j i) 0 =
                  if i = i₀ then max (m.val t - 1) 0 - max (m.val t) 0 else 0 := by
              intro i
              by_cases hi : i = i₀
              · subst hi
                rw [ite_eq_left rfl, ite_eq_left rfl, valAtZ_of_not_mem m.val hp₀Z]
              · have hp : (j, i) ≠ (j, i₀) := fun h => hi (Prod.mk.inj h).2
                rw [ite_eq_right hp, sub_zero, sub_self, ite_eq_right hi]
            simp_rw [h1, sum_ite_eq', mem_univ, ite_true]
          omega
        · rw [ite_eq_right hj, ite_eq_right hj, add_zero, add_zero]
          congr 1
          refine sum_congr rfl fun i _ => ?_
          have hp : (j, i) ≠ (j₀, i₀) := fun h => hj (Prod.mk.inj h).1
          rw [ite_eq_right hp, sub_zero]
      simp_rw [hterm, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
    have hm_nn : ∀ m : C.cone, 0 ≤ sprWeightInt m.val := fun m => sum_nonneg fun j _ => by
      have h1 := m.property.2 j
      have h2 : ∑ i : Fin 4, min (valAtZ m.val j i) 0 ≤ ∑ i : Fin 4, max (valAtZ m.val j i) 0 :=
        sum_le_sum fun i _ => le_trans (min_le_right _ _) (le_max_right _ _)
      omega
    have hy_mul_pos : ∀ m : C.cone, 0 < m.val t →
        C.w (C.point yIdx + m) ≠ C.w (C.point yIdx) + C.w m := by
      intro m hmt
      have h1 := hy_w_calc m
      have h2 : 1 + max (m.val t - 1) 0 - max (m.val t) 0 = 0 := by omega
      rw [h2, add_zero] at h1
      change (sprWeightInt (C.point yIdx + m).val).toNat ≠ C.w (C.point yIdx) + C.w m
      rw [h1, C.w_point]
      change C.w m ≠ 1 + C.w m
      omega
    have hy_mul_nonpos : ∀ m : C.cone, m.val t ≤ 0 →
        C.w (C.point yIdx + m) = C.w (C.point yIdx) + C.w m := by
      intro m hmt
      have h1 := hy_w_calc m
      have h2 : 1 + max (m.val t - 1) 0 - max (m.val t) 0 = 1 := by omega
      rw [h2] at h1
      change (sprWeightInt (C.point yIdx + m).val).toNat = C.w (C.point yIdx) + C.w m
      rw [h1, Int.toNat_add (hm_nn m) (by norm_num), C.w_point]
      change C.w m + 1 = 1 + C.w m
      omega
    have hneg_split : ∀ m : C.cone, m.val t < 0 →
        ∃ (m₀ : C_face.cone) (b : ℕ), 1 ≤ b ∧ m = ins_face m₀ + b • C.point yIdx := by
      intro m hlt
      let b : ℕ := (-m.val t).toNat
      have hb_eq : (b : ℤ) = -m.val t := Int.toNat_of_nonneg (by omega)
      have hb1 : 1 ≤ b := by omega
      let m_sub : Ispr k Z → ℤ := fun u => m.val u - (b : ℤ) * C.ray yIdx u
      have hmt0 : m_sub t = 0 := by
        dsimp [m_sub]; rw [hy_t]; omega
      have hm_sub_mem : m_sub ∈ C.cone := by
        constructor
        · intro q hq
          by_cases hqp : q = (j₀, i₀)
          · subst hqp; rw [valAtZ_of_not_mem m_sub hp₀Z]; exact hmt0.ge
          · have hqv : valAtZ m_sub q.1 q.2 = valAtZ m.val q.1 q.2 := by
              by_cases hZ : q ∈ Z
              · rw [valAtZ_of_mem _ hZ, valAtZ_of_mem _ hZ]
              · rw [valAtZ_of_not_mem _ hZ, valAtZ_of_not_mem _ hZ]
                dsimp only [m_sub]
                have hray0 : C.ray yIdx (zIdx k Z q hZ) = 0 := by
                  simp only [C, SCsprPartial, yIdx, sprRay, Pi.sub_apply, Pi.single_apply,
                    ite_eq_right (zIdx_ne_kIdx q hZ j₀),
                    ite_eq_right (fun h => hqp (zIdx_inj h)), sub_self]
                rw [hray0, mul_zero, sub_zero]
            rw [hqv]
            exact m.property.1 q hq
        · intro j
          have hkv : m_sub (kIdx k Z j) = m.val (kIdx k Z j) - if j = j₀ then (b : ℤ) else 0 := by
            dsimp only [m_sub]
            have hray : C.ray yIdx (kIdx k Z j) = if j = j₀ then 1 else 0 := by
              simp only [C, SCsprPartial, yIdx, sprRay, Pi.sub_apply, Pi.single_apply,
                ite_eq_right (zIdx_ne_kIdx (j₀, i₀) hp₀Z j).symm, sub_zero]
              by_cases hj : j = j₀
              · subst hj; rw [ite_eq_left rfl, ite_eq_left rfl]
              · rw [ite_eq_right (fun h => hj (kIdx_inj h)), ite_eq_right hj]
            rw [hray]; split_ifs <;> ring
          have hzv : ∀ i : Fin 4, valAtZ m_sub j i =
              if (j, i) = (j₀, i₀) then 0 else valAtZ m.val j i := fun i => by
            by_cases hji : (j, i) = (j₀, i₀)
            · rw [ite_eq_left hji]
              have hni : (j, i) ∉ Z := hji.symm ▸ hp₀Z
              rw [valAtZ_of_not_mem _ hni, zIdx_eq_of_eq hji]
              exact hmt0
            · rw [ite_eq_right hji]
              by_cases hZ : (j, i) ∈ Z
              · rw [valAtZ_of_mem _ hZ, valAtZ_of_mem _ hZ]
              · rw [valAtZ_of_not_mem _ hZ, valAtZ_of_not_mem _ hZ]
                dsimp only [m_sub]
                have hray0 : C.ray yIdx (zIdx k Z (j, i) hZ) = 0 := by
                  simp only [C, SCsprPartial, yIdx, sprRay, Pi.sub_apply, Pi.single_apply,
                    ite_eq_right (zIdx_ne_kIdx (j, i) hZ j₀),
                    ite_eq_right (fun h => hji (zIdx_inj h)), sub_self]
                rw [hray0, mul_zero, sub_zero]
          rw [hkv]
          simp_rw [hzv]
          have h2 := m.property.2 j
          by_cases hj : j = j₀
          · subst hj
            rw [ite_eq_left rfl]
            have hsum_diff : (∑ i : Fin 4, min (if (j, i) = (j, i₀) then 0 else valAtZ m.val j i) 0) -
                (∑ i : Fin 4, min (valAtZ m.val j i) 0) = (b : ℤ) := by
              rw [← sum_sub_distrib]
              have hterm : ∀ i : Fin 4,
                  min (if (j, i) = (j, i₀) then 0 else valAtZ m.val j i) 0 - min (valAtZ m.val j i) 0 =
                    if i = i₀ then (b : ℤ) else 0 := fun i => by
                by_cases hi : i = i₀
                · subst hi
                  rw [ite_eq_left rfl, ite_eq_left rfl, min_self, zero_sub,
                    valAtZ_of_not_mem m.val hp₀Z]
                  dsimp only [t] at hlt hb_eq
                  omega
                · have hp : (j, i) ≠ (j, i₀) := fun h => hi (Prod.mk.inj h).2
                  rw [ite_eq_right hp, sub_self, ite_eq_right hi]
              simp_rw [hterm, sum_ite_eq', mem_univ, ite_true]
            omega
          · rw [ite_eq_right hj, sub_zero]
            have hsum_eq : (∑ i : Fin 4, min (if (j, i) = (j₀, i₀) then 0 else valAtZ m.val j i) 0) =
                ∑ i : Fin 4, min (valAtZ m.val j i) 0 :=
              sum_congr rfl fun i _ => by rw [ite_eq_right (fun h => hj (Prod.mk.inj h).1)]
            rw [hsum_eq]; exact h2
      obtain ⟨m₀, hm₀⟩ := (hface_mem ⟨m_sub, hm_sub_mem⟩).mp hmt0
      refine ⟨m₀, b, hb1, ?_⟩
      apply Subtype.ext
      ext u
      change m.val u = (ins_face m₀).val u + (b : ℤ) * C.ray yIdx u
      rw [hm₀]
      change m.val u = (m.val u - (b : ℤ) * C.ray yIdx u) + (b : ℤ) * C.ray yIdx u
      ring
    have hderiv_pos : ∀ i : Ispr k Z,
        C.deriv c i = grMap ins_pos hpos_w (C_pos.deriv c_pos' i) +
          ((C.ray yIdx i : k_f) * c yIdx) • grBasis k_f C (C.point yIdx) := by
      intro i
      simp only [SubCone.deriv, Fintype.sum_sum_type, map_add, map_sum, map_smul]
      have hrew1 : (∑ u : Ispr k Z, ((C_pos.ray (.inl u) i : k_f) * c_pos' (.inl u)) •
            grMap ins_pos hpos_w (grBasis k_f C_pos (C_pos.point (.inl u)))) =
          ∑ u : Ispr k Z, ((C.ray (.inl u) i : k_f) * c (.inl u)) •
            grBasis k_f C (C.point (.inl u)) :=
        sum_congr rfl fun u _ => by rw [grMap_basis]; rfl
      rw [hrew1, add_assoc]
      congr 1
      rw [← Equiv.sum_comp (eraseOptionEquiv hp₀).symm, Fintype.sum_option]
      have hswap : ∀ (a b : GrAlg k_f C), a + b = b + a := add_comm
      rw [hswap]
      refine congrArg₂ (· + ·) ?_ rfl
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [grMap_basis]; rfl
    have hY_pos_zero : ∀ m : C.cone, 0 < m.val t →
        grBasis k_f C (C.point yIdx) * grBasis k_f C m = 0 := fun m hm => by
      rw [grBasis_mul, ite_eq_right (hy_mul_pos m hm)]
    have hderiv_face : ∀ i : Ispr k Z',
        grBasis k_f C (C.point yIdx) * C.deriv c (eI (some i)) =
          grBasis k_f C (C.point yIdx) * grMap ins_face hface_w (C_face.deriv c_face' i) +
          ((C.ray yIdx (eI (some i)) : k_f) * c yIdx) •
            (grBasis k_f C (C.point yIdx) * grBasis k_f C (C.point yIdx)) := by
      intro i
      simp only [SubCone.deriv, Fintype.sum_sum_type, map_add, map_sum, map_smul,
        mul_add, Finset.mul_sum, mul_smul_comm]
      have hleft : (∑ u : Ispr k Z, ((C.ray (.inl u) (eI (some i)) : k_f) * c (.inl u)) •
            (grBasis k_f C (C.point yIdx) * grBasis k_f C (C.point (.inl u)))) =
          ∑ u : Ispr k Z', ((C_face.ray (.inl u) i : k_f) * c_face' (.inl u)) •
            (grBasis k_f C (C.point yIdx) * grMap ins_face hface_w (grBasis k_f C_face (C_face.point (.inl u)))) := by
        rw [← Equiv.sum_comp eI, Fintype.sum_option]
        have hnone : ((C.ray (.inl (eI none)) (eI (some i)) : k_f) * c (.inl (eI none))) •
            (grBasis k_f C (C.point yIdx) * grBasis k_f C (C.point (.inl (eI none)))) = 0 := by
          have ht1 : 0 < (C.point (.inl (eI none))).val t := by
            change 0 < (Pi.single t (1 : ℤ) : Ispr k Z → ℤ) t; simp
          rw [hY_pos_zero _ ht1, smul_zero]
        rw [hnone, zero_add]
        refine sum_congr rfl fun u _ => ?_
        rw [grMap_basis]
        have hray : C.ray (.inl (eI (some u))) (eI (some i)) = C_face.ray (.inl u) i := by
          simp only [C, C_face, SCsprPartial, sprRay, Pi.single_apply]
          by_cases h : i = u
          · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]
          · rw [ite_eq_right (fun he => h (Option.some.inj (eI.injective he))), ite_eq_right h]
        have hpt : C.point (.inl (eI (some u))) = ins_face (C_face.point (.inl u)) := by
          apply Subtype.ext; ext v
          change (Pi.single (eI (some u)) (1 : ℤ) : Ispr k Z → ℤ) v = extF (Pi.single u 1) v
          unfold extF
          split_ifs with hv
          · subst hv
            simp only [Pi.single_apply]
            exact ite_eq_right fun h => by
              have := eI.injective (h.symm.trans (show t = eI none from rfl)); cases this
          · simp only [Pi.single_apply]
            by_cases hvu : v = eI (some u)
            · subst hvu
              have hsub : (⟨(eI (some u)).val, fun q hq => by
                rcases mem_insert.mp hq with rfl | hqZ
                · intro heq; exact hv (Subtype.ext heq)
                · exact (eI (some u)).property q hqZ⟩ : Ispr k Z') = u := Subtype.ext rfl
              simp [hsub]
            · have hne : (⟨v.val, fun q hq => by
                rcases mem_insert.mp hq with rfl | hqZ
                · intro heq; exact hv (Subtype.ext heq)
                · exact v.property q hqZ⟩ : Ispr k Z') ≠ u := fun h => by
                have hv_val : v.val = u.val := congrArg Subtype.val h
                exact hvu (Subtype.ext hv_val)
              simp [hvu, hne]
        rw [hray, hpt]; rfl
      have hright : (∑ p : { p : Fin (k + 1) × Fin 4 // p ∈ E },
            ((C.ray (.inr p) (eI (some i)) : k_f) * c (.inr p)) •
              (grBasis k_f C (C.point yIdx) * grBasis k_f C (C.point (.inr p)))) =
          (∑ p : { p : Fin (k + 1) × Fin 4 // p ∈ E' },
            ((C_face.ray (.inr p) i : k_f) * c_face' (.inr p)) •
              (grBasis k_f C (C.point yIdx) * grMap ins_face hface_w (grBasis k_f C_face (C_face.point (.inr p))))) +
          ((C.ray yIdx (eI (some i)) : k_f) * c yIdx) •
            (grBasis k_f C (C.point yIdx) * grBasis k_f C (C.point yIdx)) := by
        rw [← Equiv.sum_comp (eraseOptionEquiv hp₀).symm, Fintype.sum_option]
        have hswap : ∀ (a b : GrAlg k_f C), a + b = b + a := add_comm
        rw [hswap]
        refine congrArg₂ (· + ·) ?_ rfl
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [grMap_basis]
        have hpt : C.point (.inr ((eraseOptionEquiv hp₀).symm (some p))) =
            ins_face (C_face.point (.inr p)) := by
          apply Subtype.ext; ext v
          have hne_p : p.val ≠ (j₀, i₀) := (mem_erase.mp p.property).1
          change sprRay k E Z hEZ (.inr ⟨p.val, mem_of_mem_erase p.property⟩) v =
            extF (sprRay k E' Z' hE'Z' (.inr p)) v
          unfold extF
          split_ifs with hv
          · subst hv
            simp only [sprRay, Pi.sub_apply, Pi.single_apply, t,
              ite_eq_right (zIdx_ne_kIdx (j₀, i₀) hp₀Z p.val.1),
              ite_eq_right (fun h => hne_p (zIdx_inj h).symm), sub_self]
          · simp only [sprRay, Pi.sub_apply, Pi.single_apply]
            congr 1
            · by_cases h : v.val = (p.val.1, 0)
              · rw [ite_eq_left (Subtype.ext h), ite_eq_left (Subtype.ext h)]
              · rw [ite_eq_right (fun he => h (congrArg Subtype.val he)),
                  ite_eq_right (fun he => h (congrArg Subtype.val he))]
            · by_cases h : v.val = (p.val.1, p.val.2.succ)
              · rw [ite_eq_left (Subtype.ext h), ite_eq_left (Subtype.ext h)]
              · rw [ite_eq_right (fun he => h (congrArg Subtype.val he)),
                  ite_eq_right (fun he => h (congrArg Subtype.val he))]
        have hray : C.ray (.inr ((eraseOptionEquiv hp₀).symm (some p))) (eI (some i)) =
            C_face.ray (.inr p) i := by
          have h1 := congrFun (congrArg Subtype.val hpt) (eI (some i))
          have hne_t : eI (some i) ≠ t := fun h =>
            i.property (j₀, i₀) (mem_insert_self _ Z) (congrArg Subtype.val h)
          change _ = extF (C_face.ray (.inr p)) (eI (some i)) at h1
          unfold extF at h1
          split_ifs at h1 with h2
          · exact absurd h2 hne_t
          · exact h1
        rw [hray, hpt]; rfl
      rw [hleft, hright, add_assoc]
    have hderiv_t :
        grBasis k_f C (C.point yIdx) * C.deriv c t =
          (-c yIdx) • (grBasis k_f C (C.point yIdx) * grBasis k_f C (C.point yIdx)) := by
      simp only [SubCone.deriv, Fintype.sum_sum_type, mul_add, Finset.mul_sum, mul_smul_comm]
      have hleft0 : (∑ u : Ispr k Z, ((C.ray (.inl u) t : k_f) * c (.inl u)) •
          (grBasis k_f C (C.point yIdx) * grBasis k_f C (C.point (.inl u)))) = 0 := by
        refine sum_eq_zero fun u _ => ?_
        by_cases hu : u = t
        · subst hu
          have ht1 : 0 < (C.point (.inl t)).val t := by
            change 0 < (Pi.single t (1 : ℤ) : Ispr k Z → ℤ) t; simp
          rw [hY_pos_zero _ ht1, smul_zero]
        · have h0 : C.ray (.inl u) t = 0 := by
            change (Pi.single u (1 : ℤ) : Ispr k Z → ℤ) t = 0; simp [Ne.symm hu]
          rw [h0, Int.cast_zero, zero_mul, zero_smul]
      have hright0 : (∑ p : { p : Fin (k + 1) × Fin 4 // p ∈ E },
            ((C.ray (.inr p) t : k_f) * c (.inr p)) •
              (grBasis k_f C (C.point yIdx) * grBasis k_f C (C.point (.inr p)))) =
          (-c yIdx) • (grBasis k_f C (C.point yIdx) * grBasis k_f C (C.point yIdx)) := by
        have hterm : ∀ p : { p : Fin (k + 1) × Fin 4 // p ∈ E },
            ((C.ray (.inr p) t : k_f) * c (.inr p)) •
              (grBasis k_f C (C.point yIdx) * grBasis k_f C (C.point (.inr p))) =
            if p = ⟨(j₀, i₀), hp₀⟩ then
              (-c yIdx) • (grBasis k_f C (C.point yIdx) * grBasis k_f C (C.point yIdx))
            else 0 := by
          intro p
          by_cases hp : p = ⟨(j₀, i₀), hp₀⟩
          · subst hp
            rw [ite_eq_left rfl]
            change ((C.ray yIdx t : k_f) * c yIdx) • _ = _
            rw [hy_t]; simp; rfl
          · rw [ite_eq_right hp]
            have hne : p.val ≠ (j₀, i₀) := fun h => hp (Subtype.ext h)
            have h0 : C.ray (.inr p) t = 0 := by
              simp only [C, SCsprPartial, sprRay, Pi.sub_apply, Pi.single_apply, t,
                ite_eq_right (zIdx_ne_kIdx (j₀, i₀) hp₀Z p.val.1),
                ite_eq_right (fun h => hne (zIdx_inj h).symm), sub_self]
            rw [h0, Int.cast_zero, zero_mul, zero_smul]
        simp_rw [hterm, sum_ite_eq', mem_univ, ite_true]
      rw [hleft0, zero_add, hright0]
    have hfree_new := free_adjoin_Y C C_pos C_face t eI rfl yIdx c c_pos' c_face'
      (hcn (j₀, i₀)) ins_pos hpos_inj hpos_w hpos_mem ins_face hface_inj hface_w hface_mem
      hy_t hy_mul_pos hy_mul_nonpos hneg_split hderiv_pos hderiv_face hderiv_t r₁ r₂ hf₁ hf₂
    refine ⟨B₁ ⊕ B₂, inferInstance, _, ?_, hfree_new⟩
    rw [Fintype.card_sum, hc₁, hc₂, pow_succ]; ring

end SpreadSubCones

end F3bgcFourCorner
