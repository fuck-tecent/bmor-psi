import Conjectures.Goldbach.Faltings1983HyperellipticCurveRationalPointsFinite.Chunk040

-- FaltMultisetMatchedPairLower
section
namespace DotFaltMumford
open DotFaltActualTensorJet
set_option maxHeartbeats 1300000 in
theorem multiset_pair_sum_ge_matched {X Y : Type*} [DecidableEq X]
    (T : Multiset X) (e : X → Y) (f : X → Y → ℝ) (C : ℝ) (hC : 0≤C)
    (h : ∀ x∈T,∀ y∈T,-C≤f x (e y)) :
    (T.map (fun x => f x (e x))).sum-(T.card:ℝ)^2*C≤
      (T.map (fun x => ((T.map (f x ∘ e)).sum))).sum := by
  have hsum (M : Multiset X) (F : X → ℝ) (a : ℝ) (hF : ∀ x∈M,a≤F x) :
      (M.card:ℝ)*a≤(M.map F).sum := by
    induction M using Multiset.induction_on with
    | empty => simp
    | cons x M ih =>
      simp only [Multiset.card_cons,Nat.cast_add,Nat.cast_one,Multiset.map_cons,Multiset.sum_cons]
      linarith only [hF x (by simp),ih (fun y hy => hF y (Multiset.mem_cons_of_mem hy))]
  have inner (x : X) (hx : x∈T) : f x (e x)-(T.card:ℝ)*C≤(T.map (f x ∘ e)).sum := by
    have hEr : ∀ y∈T.erase x,-C≤f x (e y) := by
      intro y hy
      exact h x hx y (Multiset.mem_of_mem_erase hy)
    have hin := hsum (T.erase x) (fun y : X => f x (e y)) (-C) hEr
    have hcard : ((T.erase x).card:ℝ)≤T.card := by
      exact_mod_cast Multiset.card_le_card (Multiset.erase_le _ _)
    have he : (T.map (f x ∘ e)).sum=f x (e x)+((T.erase x).map (f x ∘ e)).sum := by
      conv_lhs => rw [←Multiset.cons_erase hx,Multiset.map_cons,Multiset.sum_cons]
      rfl
    rw [he]
    change ((T.erase x).card:ℝ)*(-C)≤((T.erase x).map (f x ∘ e)).sum at hin
    linarith only [hin,mul_le_mul_of_nonneg_right hcard hC]
  let n := (T.card:ℝ)
  have hB (M : Multiset X) (hM : ∀ x∈M,x∈T) :
      (M.map (fun x => f x (e x))).sum-(M.card:ℝ)*n*C≤
        (M.map (fun x => (T.map (f x ∘ e)).sum)).sum := by
    induction M using Multiset.induction_on with
    | empty => simp
    | cons x M ih =>
      simp only [Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons,Nat.cast_add,Nat.cast_one]
      linarith only [inner x (hM x (by simp)), ih (fun y hy => hM y (Multiset.mem_cons_of_mem hy))]
  have hh := hB T (fun _ h => h)
  dsimp only [n] at hh
  simpa only [pow_two] using hh
end DotFaltMumford
end

-- FaltWeightedMatchedPairLower
section
open scoped BigOperators
namespace DotFaltMumford
set_option maxHeartbeats 900000 in
theorem multiset_sum_ge_of_pointwise {X : Type*} (T : Multiset X) (f h : X → ℝ)
    (hh : ∀ x∈T,f x≤h x) : (T.map f).sum≤(T.map h).sum := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons a T ih =>
    simp only [Multiset.map_cons,Multiset.sum_cons]
    exact add_le_add (hh a (by simp)) (ih (fun x hx => hh x (Multiset.mem_cons_of_mem hx)))
set_option maxHeartbeats 900000 in
theorem multiset_sum_map_mul_const {X : Type*} (T : Multiset X) (f : X → ℝ) (c : ℝ) :
    (T.map (fun x => c*f x)).sum=c*(T.map f).sum := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons a T ih => simp only [Multiset.map_cons,Multiset.sum_cons,ih,mul_add]
set_option maxHeartbeats 900000 in
theorem multiset_weighted_pair_lower {X : Type*} [DecidableEq X]
    (T : Multiset X) (f : X → X → ℝ) (w h : X → ℝ) (C : ℝ)
    (hPair : ∀ x∈T,∀ y∈T,0≤f x y+C*w x*w y)
    (hDiag : ∀ x∈T,h x≤f x x+C*w x*w x) :
    (T.map h).sum-C*(T.map w).sum^2 ≤
      (T.map (fun x => (T.map (f x)).sum)).sum := by
  let F : X → X → ℝ := fun x y => f x y+C*w x*w y
  have hF (x : X) (hx : x∈T) (y : X) (hy : y∈T) : -(0:ℝ)≤F x (id y) := by
    rw [neg_zero]
    exact hPair x hx y hy
  have h₁ := multiset_pair_sum_ge_matched T id F 0 le_rfl hF
  simp only [id_eq,Function.comp_id,mul_zero,sub_zero] at h₁
  have h₂ := multiset_sum_ge_of_pointwise T h (fun x => F x x) hDiag
  have h₃ := h₂.trans h₁
  have inner (x : X) : (T.map (F x)).sum=(T.map (f x)).sum+(C*w x)*(T.map w).sum := by
    simp only [F,Multiset.sum_map_add,multiset_sum_map_mul_const]
  simp only [inner,Multiset.sum_map_add] at h₃
  have hsum : (T.map (fun x => C*w x*(T.map w).sum)).sum=C*(T.map w).sum^2 := by
    calc
      _ = (T.map (fun x => (C*(T.map w).sum)*w x)).sum := by
        congr 1
        apply Multiset.map_congr rfl
        intro x _
        ring
      _ = _ := by rw [multiset_sum_map_mul_const]; ring
  rw [hsum] at h₃
  linarith only [h₃]
end DotFaltMumford
end

-- FaltTwoInfinityMoveParameters
section
open Polynomial Set
namespace DotFaltIncidence
theorem exists_polynomial_nonzero_value {K : Type*} [Field K] [Infinite K]
    (P : K[X]) (hP : P≠0) : ∃ a : K, P.eval a≠0 := by
  by_contra! h
  have hh := finite_setOfPred_isRoot hP
  exact (Set.infinite_univ : (Set.univ : Set K).Infinite).not_finite
    (hh.subset (fun a _ => h a))
theorem exists_two_disjoint_infinity_move_parameters
    (f : ℚ[X]) (hf : f≠0) (hf0 : f.eval 0≠0) :
    ∃ a b : ℚ, a≠0 ∧ f.eval a≠0 ∧ b≠0 ∧ b^2≠f.eval 0 ∧ b^2≠f.eval a ∧
      ∀ {K : Type*} [Field K] (e : ℚ →+* K) (x y : K),
        y^2=(f.map e).eval x → (x=0 ∨ y=0) →
        ¬ (x=e a ∨ y=e b) := by
  obtain ⟨a,ha⟩ := exists_polynomial_nonzero_value (X*f) (mul_ne_zero X_ne_zero hf)
  rw [eval_mul,eval_X] at ha
  have ha0 : a≠0 := (mul_ne_zero_iff.mp ha).1
  have hfa : f.eval a≠0 := (mul_ne_zero_iff.mp ha).2
  let G : ℚ[X] := X*(X^2-C (f.eval 0))*(X^2-C (f.eval a))
  have hG : G≠0 := mul_ne_zero (mul_ne_zero X_ne_zero
    (monic_X_pow_sub_C _ (by decide)).ne_zero) (monic_X_pow_sub_C _ (by decide)).ne_zero
  obtain ⟨b,hb⟩ := exists_polynomial_nonzero_value G hG
  change (X*(X^2-C (f.eval 0))*(X^2-C (f.eval a)) : ℚ[X]).eval b≠0 at hb
  simp only [eval_mul,eval_sub,eval_pow,eval_X,eval_C] at hb
  obtain ⟨hBL,hBa⟩ := mul_ne_zero_iff.mp hb
  obtain ⟨hb0,hBz⟩ := mul_ne_zero_iff.mp hBL
  have hbz : b^2≠f.eval 0 := sub_ne_zero.mp hBz
  have hba : b^2≠f.eval a := sub_ne_zero.mp hBa
  refine ⟨a,b,ha0,hfa,hb0,hbz,hba,?_⟩
  intro K _ e x y hxy h₀ h₁
  have heval (q : ℚ) : (f.map e).eval (e q)=e (f.eval q) := by
    rw [eval_map,←eval₂_id,hom_eval₂,RingHom.comp_id]
  rcases h₀ with h₀ | h₀ <;> rcases h₁ with h₁ | h₁
  · exact ha0 (e.injective (h₁.symm.trans (h₀.trans (map_zero e).symm)))
  · rw [h₀,h₁,←map_zero e,heval,←map_pow] at hxy
    exact hbz (e.injective hxy)
  · rw [h₀,h₁,zero_pow (by decide),heval] at hxy
    exact hfa (e.injective (hxy.symm.trans (map_zero e).symm))
  · exact hb0 (e.injective (h₁.symm.trans (h₀.trans (map_zero e).symm)))
end DotFaltIncidence
end

-- FaltDisjointSaturatedInfinityParameters
section
open Polynomial
open scoped BigOperators
namespace DotFaltIncidence
def saturatedMoveFiber {K : Type*} [Field K] (ab : K×K) (x y : K) : Prop :=
  x=ab.1 ∨ y^2=ab.2^2
def moveParametersSeparate (f : ℚ[X]) (u v : ℚ×ℚ) : Prop :=
  u.1≠v.1 ∧ u.2^2≠v.2^2 ∧ f.eval u.1≠v.2^2 ∧ f.eval v.1≠u.2^2
theorem exists_new_disjoint_move_parameters (f : ℚ[X]) (hf : f.natDegree>0)
    (S : Finset (ℚ×ℚ)) :
    ∃ a b : ℚ, f.eval a≠0 ∧ b≠0 ∧
      ∀ u∈S, moveParametersSeparate f (a,b) u := by
  classical
  have f0 : f≠0 := fun h => by simp [h] at hf
  have hd (b : ℚ) : f-C (b^2)≠0 := by
    intro hz
    have he := congrArg Polynomial.natDegree (sub_eq_zero.mp hz)
    rw [natDegree_C] at he
    omega
  let A := f*(∏ u∈S,(X-C u.1)*(f-C (u.2^2)))
  have hA : A≠0 := mul_ne_zero f0 (Finset.prod_ne_zero_iff.mpr fun u _ =>
    mul_ne_zero (monic_X_sub_C u.1).ne_zero (hd u.2))
  obtain ⟨a,ha⟩ := exists_polynomial_nonzero_value A hA
  have heA : f.eval a*(∏ u∈S,(a-u.1)*(f.eval a-u.2^2))≠0 := by
    simpa only [A,eval_mul,eval_sub,eval_C,eval_X,eval_prod] using ha
  have hfa : f.eval a≠0 := (mul_ne_zero_iff.mp heA).1
  have hac : ∀ u∈S,(a-u.1)*(f.eval a-u.2^2)≠0 := Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp heA).2
  let B : ℚ[X] := X*(∏ u∈S,(X^2-C (u.2^2))*(X^2-C (f.eval u.1)))
  have hB : B≠0 := mul_ne_zero X_ne_zero (Finset.prod_ne_zero_iff.mpr fun u _ =>
    mul_ne_zero (monic_X_pow_sub_C _ (by decide : (2:ℕ)≠0)).ne_zero
      (monic_X_pow_sub_C _ (by decide : (2:ℕ)≠0)).ne_zero)
  obtain ⟨b,hb⟩ := exists_polynomial_nonzero_value B hB
  have heB : b*(∏ u∈S,(b^2-u.2^2)*(b^2-f.eval u.1))≠0 := by
    simpa only [B,eval_mul,eval_sub,eval_C,eval_X,eval_pow,eval_prod] using hb
  have hbc : ∀ u∈S,(b^2-u.2^2)*(b^2-f.eval u.1)≠0 := Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp heB).2
  refine ⟨a,b,hfa,(mul_ne_zero_iff.mp heB).1,fun u hu => ?_⟩
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp (hac u hu)
  obtain ⟨h₃,h₄⟩ := mul_ne_zero_iff.mp (hbc u hu)
  exact ⟨sub_ne_zero.mp h₁,sub_ne_zero.mp h₃,sub_ne_zero.mp h₂,(sub_ne_zero.mp h₄).symm⟩
theorem separated_move_parameters_have_disjoint_saturated_support
    {K : Type*} [Field K] (e : ℚ →+* K)
    (f : ℚ[X]) (u v : ℚ×ℚ) (h : moveParametersSeparate f u v)
    (x y : K) (hxy : y^2=(f.map e).eval x)
    (hu : saturatedMoveFiber (e u.1,e u.2) x y)
    (hv : saturatedMoveFiber (e v.1,e v.2) x y) : False := by
  have he (a : ℚ) : (f.map e).eval (e a)=e (f.eval a) := by
    rw [eval_map,←eval₂_id,hom_eval₂,RingHom.comp_id]
  rcases hu with hx|hy <;> rcases hv with hx'|hy'
  · exact h.1 (e.injective (hx.symm.trans hx'))
  · rw [hx,he,hy',←map_pow] at hxy
    exact h.2.2.1 (e.injective hxy.symm)
  · rw [hx',he,hy,←map_pow] at hxy
    exact h.2.2.2 (e.injective hxy.symm)
  · rw [←map_pow e] at hy
    rw [←map_pow e] at hy'
    exact h.2.1 (e.injective (hy.symm.trans hy'))
theorem fixed_separated_infinity_move_family (f : ℚ[X])
    (hf : f.natDegree>0) (n : ℕ) :
    ∃ L : List (ℚ×ℚ), L.length=n ∧ L.Pairwise (moveParametersSeparate f) ∧
      ∀ q∈L, f.eval q.1≠0 ∧ q.2≠0 := by
  classical
  induction n with
  | zero => exact ⟨[],rfl,List.Pairwise.nil,by simp⟩
  | succ n ih =>
    obtain ⟨L,hL,hP,hgood⟩ := ih
    obtain ⟨a,b,ha,hb,hnew⟩ := exists_new_disjoint_move_parameters f hf L.toFinset
    refine ⟨(a,b)::L,by simp [hL],List.pairwise_cons.mpr ⟨?_,hP⟩,?_⟩
    · exact fun u hu => hnew u (List.mem_toFinset.mpr hu)
    · intro q hq
      rcases List.mem_cons.mp hq with rfl|hq
      · exact ⟨ha,hb⟩
      · exact hgood q hq
end DotFaltIncidence
end

-- FaltFixedSaturatedTripleFamily
section
open Polynomial
namespace DotFaltIncidence
structure SaturatedMoveTriple where
  a : ℚ
  b : ℚ
  t : ℚ
def saturatedTripleFiber {K : Type*} [Field K] (e : ℚ →+* K)
    (u : SaturatedMoveTriple) (x y : K) : Prop :=
  x=e u.a ∨ y^2=(e u.b)^2 ∨ y^2=(e u.t)^2
theorem fixed_saturated_triple_family (f : ℚ[X]) (hf : 0<f.natDegree) (n : ℕ) :
    ∃ U : Fin n → SaturatedMoveTriple,
      (∀ i,(U i).b + (U i).t ≠ 0) ∧
      ∀ {K : Type*} [Field K] (e : ℚ →+* K) (i j : Fin n), i≠j →
        ∀ x y : K, y^2=(f.map e).eval x →
          saturatedTripleFiber e (U i) x y → ¬saturatedTripleFiber e (U j) x y := by
  obtain ⟨L,hL,hPair,_⟩ := fixed_separated_infinity_move_family f hf (2*n)
  let I (i : Fin n) : Fin L.length := ⟨i.val, by have := i.isLt; omega⟩
  let J (i : Fin n) : Fin L.length := ⟨n+i.val, by have := i.isLt; omega⟩
  let U (i : Fin n) : SaturatedMoveTriple :=
    ⟨(L.get (I i)).1,(L.get (I i)).2,(L.get (J i)).2⟩
  have hsep (i j : Fin L.length) (hij : i≠j) :
      moveParametersSeparate f (L.get i) (L.get j) := by
    rcases lt_or_gt_of_ne hij with h|h
    · exact hPair.rel_get_of_lt h
    · obtain ⟨h1,h2,h3,h4⟩ := hPair.rel_get_of_lt h
      exact ⟨h1.symm,h2.symm,h4,h3⟩
  have hIJ (i j : Fin n) : I i≠J j := by
    intro h
    have hh := congrArg Fin.val h
    change i.val=n+j.val at hh
    have := i.isLt
    omega
  have hIi (i j : Fin n) (h : i≠j) : I i≠I j := by
    intro h'
    apply h
    apply Fin.ext
    have hh := congrArg (fun a : Fin L.length => a.val) h'
    exact hh
  have hJj (i j : Fin n) (h : i≠j) : J i≠J j := by
    intro h'
    apply h
    apply Fin.ext
    have hh := congrArg Fin.val h'
    change n+i.val=n+j.val at hh
    omega
  refine ⟨U,?_,?_⟩
  · intro i h
    have hh := (hsep (I i) (J i) (hIJ i i)).2.1
    apply hh
    change (L.get (I i)).2 + (L.get (J i)).2 = 0 at h
    have he : (L.get (I i)).2 = -(L.get (J i)).2 := by linarith only [h]
    rw [he,neg_sq]
  · intro K _ e i j hij x y hxy hi hj
    have hm (l : Fin n) (hl : saturatedTripleFiber e (U l) x y) :
        saturatedMoveFiber (e (L.get (I l)).1,e (L.get (I l)).2) x y ∨
        saturatedMoveFiber (e (L.get (J l)).1,e (L.get (J l)).2) x y := by
      rcases hl with h|h|h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)
    rcases hm i hi with h₁|h₁ <;> rcases hm j hj with h₂|h₂
    · exact separated_move_parameters_have_disjoint_saturated_support e f _ _ (hsep _ _ (hIi i j hij)) x y hxy h₁ h₂
    · exact separated_move_parameters_have_disjoint_saturated_support e f _ _ (hsep _ _ (hIJ i j)) x y hxy h₁ h₂
    · exact separated_move_parameters_have_disjoint_saturated_support e f _ _ (hsep _ _ (hIJ j i).symm) x y hxy h₁ h₂
    · exact separated_move_parameters_have_disjoint_saturated_support e f _ _ (hsep _ _ (hJj i j hij)) x y hxy h₁ h₂
end DotFaltIncidence
end

-- FaltFixedSupportsAvoidancePigeonhole
section
namespace DotFaltIncidence
theorem exists_two_fixed_supports_avoiding
    {I X : Type*} [DecidableEq I] (S : Finset I) (T : Finset X)
    (P : I → X → Prop)
    (hdis : ∀ i∈S,∀ j∈S,i≠j → ∀ x, P i x → ¬P j x)
    (hcard : T.card+2≤S.card) :
    ∃ i j : I, i∈S ∧ j∈S ∧ i≠j ∧
      (∀ x∈T,¬P i x) ∧ (∀ x∈T,¬P j x) := by
  classical
  let bad := S.filter fun i => ∃ x∈T,P i x
  have hb : bad⊆S := Finset.filter_subset _ _
  have hbT (i : bad) : ∃ x:T,P i.val x.val := by
    obtain ⟨x,hx,hh⟩ := (Finset.mem_filter.mp i.property).2
    exact ⟨⟨x,hx⟩,hh⟩
  choose w hw using hbT
  have hw_inj : Function.Injective w := by
    intro i j h
    apply Subtype.ext
    by_contra hn
    have hi := hb i.property
    have hj := hb j.property
    have hp := hdis i.val hi j.val hj hn (w i).val (hw i)
    apply hp
    rw [h]
    exact hw j
  have hsize := Fintype.card_le_of_injective w hw_inj
  simp only [Fintype.card_coe] at hsize
  have hg : 1<(S\bad).card := by
    rw [Finset.card_sdiff,Finset.inter_eq_left.mpr hb]
    omega
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp hg
  refine ⟨i,j,(Finset.mem_sdiff.mp hi).1,(Finset.mem_sdiff.mp hj).1,hij,?_ ,?_⟩
  · intro x hx hp
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hi).1,x,hx,hp⟩)
  · intro x hx hp
    exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hj).1,x,hx,hp⟩)
end DotFaltIncidence
end

-- FaltActualTripleAvoidance
section
open Polynomial IsDedekindDomain
namespace DotFaltMumford
open DotFaltIncidence DotFaltAffineIntegral
variable (g : ℕ) [Fact (Odd (2*g+1))] (c : ℚ) [Fact (c≠0)]
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 250000 in
noncomputable local instance : DecidableEq (HeightOneSpectrum (CurveAffineIntegers g c)) := Classical.decEq _
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 250000 in
local instance : IsDedekindDomain (CurveAffineIntegers g c) := DotFaltGenusSpanning.model_affine_dedekind (2*g+1) c
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 250000 in
def actualTripleHits (u : SaturatedMoveTriple) (p : (HeightOneSpectrum (CurveAffineIntegers g c))) : Prop :=
  actualXMove g c u.a∈p.asIdeal ∨
  actualYMove g c u.b∈p.asIdeal ∨ actualYMove g c u.t∈p.asIdeal
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem actual_triple_hits_disjoint_of_geometric
    (U V : SaturatedMoveTriple)
    (hsep : ∀ {K : Type} [Field K] (e : ℚ →+* K) (x y : K),
      y^2=(((((X:ℚ[X])^(2*g+1)+C c))).map e).eval x → saturatedTripleFiber e U x y → ¬saturatedTripleFiber e V x y)
    (p : (HeightOneSpectrum (CurveAffineIntegers g c))) : actualTripleHits g c U p → ¬actualTripleHits g c V p := by
  letI : p.asIdeal.IsMaximal := p.isPrime.isMaximal p.ne_bot
  letI : Field ((CurveAffineIntegers g c) ⧸ p.asIdeal) := Ideal.Quotient.field p.asIdeal
  let E := (CurveAffineIntegers g c) ⧸ p.asIdeal
  let e : ℚ →+* E := algebraMap ℚ E
  let φ : (CurveAffineIntegers g c) →ₐ[ℚ] E := Ideal.Quotient.mkₐ ℚ p.asIdeal
  let x := φ (algebraMap ℚ[X] (CurveAffineIntegers g c) (X:ℚ[X]))
  let y := φ (yA (2*g+1) c)
  have hxy : y^2=(((((X:ℚ[X])^(2*g+1)+C c))).map e).eval x := by
    have h := congrArg φ (yA_sq (2*g+1) c)
    rw [map_pow,affine_algHom_eval_polynomial g c φ] at h
    change y^2=aeval x (((X:ℚ[X])^(2*g+1)+C c)) at h
    simpa only [Polynomial.aeval_def,eval_map,e] using h
  have hx (a : ℚ) (ha : actualXMove g c a∈p.asIdeal) : x=e a := by
    have h : φ (actualXMove g c a)=0 := Ideal.Quotient.eq_zero_iff_mem.mpr ha
    rw [actualXMove,affine_algHom_eval_polynomial g c φ,map_sub,aeval_X,aeval_C,sub_eq_zero] at h
    exact h
  have hy (b : ℚ) (hb : actualYMove g c b∈p.asIdeal) : y=e b := by
    have h : φ (actualYMove g c b)=0 := Ideal.Quotient.eq_zero_iff_mem.mpr hb
    rw [actualYMove,map_add,affine_algHom_eval_polynomial g c φ,map_neg,aeval_C] at h
    change -(e b)+y=0 at h
    exact eq_of_sub_eq_zero (by simpa only [sub_eq_add_neg,add_comm] using h)
  have hh (W : SaturatedMoveTriple) (h : actualTripleHits g c W p) :
      saturatedTripleFiber e W x y := by
    rcases h with h|h|h
    · exact Or.inl (hx W.a h)
    · exact Or.inr (Or.inl (congrArg (fun z : E => z^2) (hy W.b h)))
    · exact Or.inr (Or.inr (congrArg (fun z : E => z^2) (hy W.t h)))
  exact fun hU hV => hsep e x y hxy (hh U hU) (hh V hV)
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem replacement_support_subset_triple (u : SaturatedMoveTriple) (p : (HeightOneSpectrum (CurveAffineIntegers g c)))
    (hp : p∈(actualInfinityReplacement g c u.a u.b).support) :
    actualTripleHits g c u p := by
  classical
  by_contra hn
  have hn' := hn
  simp only [actualTripleHits,not_or] at hn'
  exact (Finsupp.mem_support_iff.mp hp)
    (actual_infinity_move_coeff_zero_off g c u.a u.b p hn'.1 hn'.2.1)
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem fixed_actual_triple_avoidance :
    ∃ U : Fin (2*g+2) → SaturatedMoveTriple,
      (∀ i,(U i).b+(U i).t≠0) ∧
      (∀ i j,i≠j → Disjoint
        (actualInfinityReplacement g c (U i).a (U i).b).support
        (actualInfinityReplacement g c (U j).a (U j).b).support) ∧
      ∀ S T : Finset (HeightOneSpectrum (CurveAffineIntegers g c)), S.card+T.card≤2*g →
        ∃ i j,i≠j ∧ (∀ p∈S∪T,¬actualTripleHits g c (U i) p) ∧
          (∀ p∈S∪T,¬actualTripleHits g c (U j) p) := by
  classical
  have hf : 0<((((X:ℚ[X])^(2*g+1)+C c))).natDegree := by rw [natDegree_X_pow_add_C]; omega
  obtain ⟨U,hU,hsep⟩ := fixed_saturated_triple_family (((X:ℚ[X])^(2*g+1)+C c)) hf (2*g+2)
  have hd (i j : Fin (2*g+2)) (hij : i≠j) (p : (HeightOneSpectrum (CurveAffineIntegers g c))) :
      actualTripleHits g c (U i) p → ¬actualTripleHits g c (U j) p :=
    actual_triple_hits_disjoint_of_geometric g c (U i) (U j)
      (fun e x y hxy => hsep e i j hij x y hxy) p
  refine ⟨U,hU,?_,?_⟩
  · intro i j hij
    apply Finset.disjoint_left.mpr
    intro p hi hj
    exact hd i j hij p (replacement_support_subset_triple g c (U i) p hi)
      (replacement_support_subset_triple g c (U j) p hj)
  · intro S T hcard
    have h : (S∪T).card+2 ≤ (Finset.univ : Finset (Fin (2*g+2))).card := by
      rw [Finset.card_univ,Fintype.card_fin]
      have hh := Finset.card_union_le S T
      omega
    obtain ⟨i,j,_,_,hij,hi,hj⟩ := exists_two_fixed_supports_avoiding
      (Finset.univ : Finset (Fin (2*g+2))) (S∪T)
      (fun i p => actualTripleHits g c (U i) p)
      (fun i _ j _ hij p => hd i j hij p) h
    exact ⟨i,j,hij,hi,hj⟩
end DotFaltMumford
end

-- FaltFixedActualCenteringCorrections
section
open scoped BigOperators
open DotFaltIncidence IsDedekindDomain
namespace DotFaltMumford
variable (g : ℕ) [Fact (Odd (2*g+1))] (c : ℤ) [Fact ((c:ℚ)≠0)]
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 250000 in
local instance : IsDedekindDomain (CurveAffineIntegers g (c:ℚ)) := DotFaltGenusSpanning.model_affine_dedekind (2*g+1) (c:ℚ)
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem fixed_actual_centering_corrections (hg : 0<g) :
    ∃ C K : ℝ,0≤C ∧ 0≤K ∧
      ∀ A B : (ActualAffineDivisor g (c:ℚ)), A.support.card+B.support.card≤2*g →
      ∃ u v : SaturatedMoveTriple,
        let U := actualInfinityReplacement g (c:ℚ) u.a u.b
        let V₀ := actualInfinityReplacement g (c:ℚ) v.a v.b
        Disjoint U.support V₀.support ∧
        Disjoint U.support A.support ∧ Disjoint U.support B.support ∧
        Disjoint V₀.support A.support ∧ Disjoint V₀.support B.support ∧
        |rawAdelicAffineDivisorPair g (c:ℚ) U V₀|≤K ∧
        ∀ m : ℕ, AffineDivisorPresentedBound g (c:ℚ) A m →
          AffineDivisorPresentedBound g (c:ℚ) B m →
          |rawAdelicAffineDivisorPair g (c:ℚ) U B+actualDivisorInfinityLog g c B|≤(m:ℝ)*C ∧
          |rawAdelicAffineDivisorPair g (c:ℚ) V₀ A+actualDivisorInfinityLog g c A|≤(m:ℝ)*C := by
  classical
  let N := 2*g+2
  obtain ⟨T,hT,hDisj,hPick⟩ := fixed_actual_triple_avoidance g (c:ℚ)
  let U (i : Fin N) := actualInfinityReplacement g (c:ℚ) (T i).a (T i).b
  choose C hC hComp using (fun i : Fin N => actual_infinity_replacement_raw_comparison g c hg
    (T i).a (T i).b (T i).t (hT i))
  let C₀ := ∑ i : Fin N,C i
  let L := rawAdelicAffineDivisorPair g (c:ℚ)
  let W : Fin N × Fin N → ℝ := fun ij => |L (U ij.1) (U ij.2)|
  let K₀ := ∑ ij : Fin N × Fin N,W ij
  have hC₀ : 0≤C₀ := Finset.sum_nonneg (fun i _ => hC i)
  have hK₀ : 0≤K₀ := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  refine ⟨C₀,K₀,hC₀,hK₀,?_⟩
  intro A B hb
  obtain ⟨i,j,hij,hi,hj⟩ := hPick A.support B.support hb
  have hoff (i : Fin N) (Z : (ActualAffineDivisor g (c:ℚ))) (hh : ∀ p∈Z.support,¬actualTripleHits g (c:ℚ) (T i) p) :
      Disjoint (U i).support Z.support := by
    exact Finset.disjoint_left.mpr (fun p hp hZ =>
      hh p hZ (replacement_support_subset_triple g (c:ℚ) (T i) p hp))
  have hiA := fun p hp => hi p (Finset.mem_union_left _ hp)
  have hiB := fun p hp => hi p (Finset.mem_union_right _ hp)
  have hjA := fun p hp => hj p (Finset.mem_union_left _ hp)
  have hjB := fun p hp => hj p (Finset.mem_union_right _ hp)
  refine ⟨T i,T j,hDisj i j hij,hoff i A hiA,hoff i B hiB,hoff j A hjA,hoff j B hjB,?_,?_⟩
  · have hh : W (i,j)≤K₀ := by
      unfold K₀
      exact Finset.single_le_sum (f:=W) (fun ij _ => show 0≤W ij from abs_nonneg _) (Finset.mem_univ (i,j))
    change |L (U i) (U j)|≤K₀ at hh
    exact hh
  · intro m hA hB
    have hbound (k : Fin N) (Z : (ActualAffineDivisor g (c:ℚ))) (hZ : AffineDivisorPresentedBound g (c:ℚ) Z m)
        (hOff : ∀ p∈Z.support,¬actualTripleHits g (c:ℚ) (T k) p) :
        |L (U k) Z+actualDivisorInfinityLog g c Z|≤(m:ℝ)*C₀ := by
      have hc₀ : C k≤C₀ := Finset.single_le_sum (fun x _ => hC x) (Finset.mem_univ k)
      have hh := hComp k Z m hZ (fun p hp => by
        have he := hOff p hp
        simpa only [actualTripleHits,not_or] using he)
      exact hh.trans (mul_le_mul_of_nonneg_left hc₀ (by positivity))
    exact ⟨hbound i B hB hiB,hbound j A hA hjA⟩
end DotFaltMumford
end

-- FaltActualGraphClassPairing
section
namespace DotFaltMumford
open DotFaltGraphHomogenize
variable (g : ℕ) [Fact (Odd (2*g+1))] (c : ℤ) [Fact ((c:ℚ)≠0)]
set_option maxHeartbeats 1800000 in
local instance : IsDedekindDomain (CurveAffineIntegers g (c:ℚ)) := DotFaltGenusSpanning.model_affine_dedekind (2*g+1) (c:ℚ)
set_option maxHeartbeats 1800000 in
noncomputable def actualDegZeroClass : (ActualDegreeZeroAffineDivisor g (c:ℚ)) →+ Additive (ClassGroup (CurveAffineIntegers g (c:ℚ))) :=
  (affineDivisorClass g (c:ℚ)).comp (affineDivisorDegree g (c:ℚ)).ker.subtype
set_option maxHeartbeats 1800000 in
noncomputable def actualDegZeroRawPair : (ActualDegreeZeroAffineDivisor g (c:ℚ)) →+ (ActualDegreeZeroAffineDivisor g (c:ℚ)) →+ ℝ where
  toFun A := (rawAdelicAffineDivisorPair g (c:ℚ) A.val).comp (affineDivisorDegree g (c:ℚ)).ker.subtype
  map_zero' := by ext Z; change rawAdelicAffineDivisorPair g (c:ℚ) 0 Z.val=0; simp
  map_add' A B := by ext Z; change rawAdelicAffineDivisorPair g (c:ℚ) (A.val+B.val) Z.val=_; simp
set_option maxHeartbeats 1800000 in
theorem actual_graph_class_pairing (hg : 0<g) :
    ∃ C : ℝ, 0≤C ∧ ∃ b : Additive (ClassGroup (CurveAffineIntegers g (c:ℚ))) →+ Additive (ClassGroup (CurveAffineIntegers g (c:ℚ))) →+ ℝ,
      (∀ x y,b x y=b y x) ∧
      ∀ A B : (ActualDegreeZeroAffineDivisor g (c:ℚ)), AffineDivisorPresentedBound g (c:ℚ) A.val (2*(4*(2*g+1)^2)) →
        AffineDivisorPresentedBound g (c:ℚ) B.val (2*(4*(2*g+1)^2)) →
        Disjoint A.val.support B.val.support →
        |rawAdelicAffineDivisorPair g (c:ℚ) A.val B.val-
          b (actualDegZeroClass g c A) (actualDegZeroClass g c B)|≤C := by
  classical
  let n := 4*(2*g+1)^2
  let small : (ActualDegreeZeroAffineDivisor g (c:ℚ)) → Prop := fun A => AffineDivisorPresentedBound g (c:ℚ) A.val n
  let admissible : (ActualDegreeZeroAffineDivisor g (c:ℚ)) → Prop := fun A => AffineDivisorPresentedBound g (c:ℚ) A.val (2*n)
  let disj : (ActualDegreeZeroAffineDivisor g (c:ℚ)) → (ActualDegreeZeroAffineDivisor g (c:ℚ)) → Prop := fun A B => Disjoint A.val.support B.val.support
  obtain ⟨C,hC,hcontrol⟩ := actual_raw_pair_uniform_principal_control g c hg (2*n)
  have hsym (A B : (ActualDegreeZeroAffineDivisor g (c:ℚ))) : actualDegZeroRawPair g c A B = actualDegZeroRawPair g c B A :=
    raw_adelic_affine_divisor_pair_comm g (c:ℚ) A.val B.val
  have hdsym (A B : (ActualDegreeZeroAffineDivisor g (c:ℚ))) (h : disj A B) : disj B A := h.symm
  have hdsum (A B Z : (ActualDegreeZeroAffineDivisor g (c:ℚ))) (h₁ : disj A Z) (h₂ : disj B Z) : disj (A+B) Z := by
    change Disjoint (A.val+B.val).support Z.val.support
    refine Finset.disjoint_left.mpr fun p hp hz => ?_
    have h := Finsupp.support_add hp
    rcases Finset.mem_union.mp h with hA | hB
    · exact Finset.disjoint_left.mp h₁ hA hz
    · exact Finset.disjoint_left.mp h₂ hB hz
  have hsmall (A : (ActualDegreeZeroAffineDivisor g (c:ℚ))) (hA : small A) : admissible A := by
    obtain ⟨I,J,hI,hJ,hDeg,hEq⟩ := hA
    exact ⟨I,J,hI,hJ,by omega,hEq⟩
  have hsum (A B : (ActualDegreeZeroAffineDivisor g (c:ℚ))) (hA : small A) (hB : small B) : admissible (A+B) := by
    change AffineDivisorPresentedBound g (c:ℚ) (A.val+B.val) (2*n)
    obtain ⟨I,J,hI,hJ,hDeg,hEq⟩ := affine_divisor_presented_bound_add g (c:ℚ) A.val B.val n n hA hB
    exact ⟨I,J,hI,hJ,by omega,hEq⟩
  have hmove (x : Additive (ClassGroup (CurveAffineIntegers g (c:ℚ)))) (A B : (ActualDegreeZeroAffineDivisor g (c:ℚ))) :
      ∃ P : (ActualDegreeZeroAffineDivisor g (c:ℚ)), small P ∧ actualDegZeroClass g c P=x ∧ disj P A ∧ disj P B := by
    obtain ⟨P,hP,hPx,havoid⟩ := bounded_degree_zero_representative_avoiding g (c:ℚ)
      (A.val.support∪B.val.support) x
    refine ⟨P,hP,hPx,?_,?_⟩
    · exact Finset.disjoint_left.mpr fun p hp ha => Finsupp.mem_support_iff.mp hp
        (havoid p (Finset.mem_union_left _ ha))
    · exact Finset.disjoint_left.mpr fun p hp hb => Finsupp.mem_support_iff.mp hp
        (havoid p (Finset.mem_union_right _ hb))
  obtain ⟨b,hb,herr⟩ := pairing_of_disjoint_principal_control
    (actualDegZeroClass g c) small admissible disj (actualDegZeroRawPair g c) C hC
    hsym hdsym hdsum hsmall hsum hmove hcontrol
  exact ⟨12*C,by positivity,b,hb,herr⟩
end DotFaltMumford
end

-- FaltCenteredEffectiveAffineDivisor
section
open Polynomial UniqueFactorizationMonoid IsDedekindDomain
namespace DotFaltMumford
variable (g : ℕ) [Fact (Odd (2*g+1))] (c : ℚ) [Fact (c≠0)]
set_option maxHeartbeats 1700000 in
set_option synthInstance.maxHeartbeats 250000 in
local instance : IsDedekindDomain (CurveAffineIntegers g c) := DotFaltGenusSpanning.model_affine_dedekind (2*g+1) c
set_option maxHeartbeats 1700000 in
set_option synthInstance.maxHeartbeats 250000 in
noncomputable def centeredEffectiveAffineDivisor (I : Ideal (CurveAffineIntegers g c)) (a b : ℚ) :
    ActualDegreeZeroAffineDivisor g c := by
  let e := actualAffineIdealDegree g c I
  let A := affineDivisorOfIdeal g c I
  let U := actualInfinityReplacement g c a b
  refine ⟨A-e • U,?_⟩
  change affineDivisorDegree g c (A-e • U)=0
  simp [A,U,e,affine_divisor_of_ideal_degree,actual_infinity_replacement_degree_one]
set_option maxHeartbeats 1700000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem centered_effective_affine_divisor_presented_bound (I : Ideal (CurveAffineIntegers g c)) (hI : I≠⊥) (a b : ℚ) :
    AffineDivisorPresentedBound g c (centeredEffectiveAffineDivisor g c I a b).val
      (2*actualAffineIdealDegree g c I*(2*g+1)) := by
  let e := actualAffineIdealDegree g c I
  let X₀ : Ideal (CurveAffineIntegers g c) := Ideal.span {actualXMove g c a}
  let Y₀ : Ideal (CurveAffineIntegers g c) := Ideal.span {actualYMove g c b}
  have hNX : X₀≠⊥ := fun h => actual_x_move_ne_zero g c a (Ideal.span_singleton_eq_bot.mp h)
  have hNY : Y₀≠⊥ := fun h => actual_y_move_ne_zero g c b (Ideal.span_singleton_eq_bot.mp h)
  refine ⟨I*X₀^(e*g),Y₀^e,mul_ne_zero hI (pow_ne_zero _ hNX),pow_ne_zero _ hNY,?_,?_⟩
  · have hx : actualAffineIdealDegree g c X₀=2 :=
      (affine_degree_span_eq_norm g c _ (actual_x_move_ne_zero g c a)).trans (actual_x_move_norm_degree g c a)
    have hy : actualAffineIdealDegree g c Y₀=2*g+1 :=
      (affine_degree_span_eq_norm g c _ (actual_y_move_ne_zero g c b)).trans (actual_y_move_norm_degree g c b)
    rw [actual_affine_ideal_degree_mul g c _ _ hI (pow_ne_zero _ hNX),
      affine_ideal_degree_pow g c X₀ hNX,affine_ideal_degree_pow g c Y₀ hNY,hx,hy]
    change e+e*g*2+e*(2*g+1)≤2*e*(2*g+1)
    exact (by ring : e+e*g*2+e*(2*g+1)=2*e*(2*g+1)).le
  · rw [affine_divisor_of_ideal_mul g c _ _ hI (pow_ne_zero _ hNX),
      affine_divisor_of_ideal_pow g c X₀ hNX,affine_divisor_of_ideal_pow g c Y₀ hNY]
    change affineDivisorOfIdeal g c I-e • (affineDivisorOfIdeal g c Y₀-g • affineDivisorOfIdeal g c X₀)=_
    rw [nsmul_sub,mul_nsmul,smul_comm e g]
    abel
set_option maxHeartbeats 1700000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem centered_effective_affine_divisor_class (I : Ideal (CurveAffineIntegers g c)) (a b : ℚ) :
    affineDivisorClass g c (centeredEffectiveAffineDivisor g c I a b).val =
      affineDivisorClass g c (affineDivisorOfIdeal g c I) := by
  change affineDivisorClass g c (affineDivisorOfIdeal g c I-
    actualAffineIdealDegree g c I • actualInfinityReplacement g c a b)=_
  simp [actual_infinity_replacement_class_zero]
set_option maxHeartbeats 1700000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem effective_affine_divisor_presented_bound (I : Ideal (CurveAffineIntegers g c)) (hI : I≠⊥) :
    AffineDivisorPresentedBound g c (affineDivisorOfIdeal g c I) (actualAffineIdealDegree g c I) := by
  refine ⟨I,1,hI,one_ne_zero,?_,?_⟩
  · simp only [actualAffineIdealDegree,normalizedFactors_one,Multiset.map_zero,Multiset.sum_zero,add_zero,le_refl]
  · simp only [show affineDivisorOfIdeal g c (1:Ideal (CurveAffineIntegers g c))=0 by
      simp only [affineDivisorOfIdeal,normalizedFactors_one,Multiset.map_zero,Multiset.sum_zero],sub_zero]
end DotFaltMumford
end

-- FaltActualEffectiveHeightErrors
section
open Polynomial UniqueFactorizationMonoid IsDedekindDomain
open scoped BigOperators Padic
namespace DotFaltMumford
variable (g : ℕ) [Fact (Odd (2*g+1))] (c : ℤ) [Fact ((c:ℚ)≠0)]
set_option maxHeartbeats 1700000 in
set_option synthInstance.maxHeartbeats 260000 in
local instance : IsDedekindDomain (CurveAffineIntegers g (c:ℚ)) := DotFaltGenusSpanning.model_affine_dedekind (2*g+1) (c:ℚ)
set_option maxHeartbeats 1700000 in
set_option synthInstance.maxHeartbeats 260000 in
noncomputable def actualEffectiveXOrbitHeight (I : Ideal (CurveAffineIntegers g (c:ℚ))) : ℝ :=
  ((normalizedFactors I).map (actualAdelicXOrbitHeight (g:=g) (c:=(c:ℚ)))).sum
set_option maxHeartbeats 1700000 in
set_option synthInstance.maxHeartbeats 260000 in
theorem actual_effective_x_orbit_height_nonneg (I : Ideal (CurveAffineIntegers g (c:ℚ))) :
    0≤actualEffectiveXOrbitHeight g c I := by
  have arch {K : Type} [NormedField K] [CharZero K] (P : Ideal (CurveAffineIntegers g (c:ℚ))) :
      0≤actualLocalXOrbitHeight (K:=K) P := by
    unfold actualLocalXOrbitHeight
    apply Multiset.sum_nonneg
    intro r hr
    obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hr
    exact Real.log_nonneg (le_max_left _ _)
  unfold actualEffectiveXOrbitHeight
  apply Multiset.sum_nonneg
  intro x hx
  obtain ⟨p,hp,rfl⟩ := Multiset.mem_map.mp hx
  unfold actualAdelicXOrbitHeight
  apply add_nonneg (arch p)
  apply finsum_nonneg
  intro q
  by_cases hq : q.Prime
  · letI : Fact q.Prime := ⟨hq⟩
    rw [actualFiniteXOrbitHeight,dif_pos hq]
    exact arch p
  · simp [actualFiniteXOrbitHeight,hq]
set_option maxHeartbeats 1700000 in
set_option synthInstance.maxHeartbeats 260000 in
theorem actual_effective_infinity_height_error :
    ∃ C : ℝ,0≤C ∧ ∀ I : Ideal (CurveAffineIntegers g (c:ℚ)),
      -actualDivisorInfinityLog g c (affineDivisorOfIdeal g (c:ℚ) I)≤
        actualEffectiveXOrbitHeight g c I/2+
          (actualAffineIdealDegree g (c:ℚ) I:ℝ)*C := by
  obtain ⟨C,hC,h⟩ := actual_adelic_orbit_infinity_half_height (g:=g) c
  refine ⟨C,hC,?_⟩
  intro I
  let T := normalizedFactors I
  have hh := multiset_sum_ge_of_pointwise T (fun p => -actualOrbitInfinityLog p)
    (fun p => actualAdelicXOrbitHeight p/2+(Module.finrank ℚ ((CurveAffineIntegers g (c:ℚ)) ⧸ p):ℝ)*C) (fun p hp => by
      have he := (abs_le.mp (h p (prime_of_normalized_factor _ hp))).2
      linarith only [he])
  rw [actual_divisor_infinity_log_effective,←multiset_sum_map_neg_eq]
  have hW : (T.map (fun p => C*(Module.finrank ℚ ((CurveAffineIntegers g (c:ℚ)) ⧸ p):ℝ))).sum =
      (actualAffineIdealDegree g (c:ℚ) I:ℝ)*C := by
    rw [multiset_sum_map_mul_const]
    unfold actualAffineIdealDegree
    push_cast
    simp only [Multiset.map_map,Function.comp_apply,T]
    ring
  have hm : (T.map (fun p => (Module.finrank ℚ ((CurveAffineIntegers g (c:ℚ)) ⧸ p):ℝ)*C)).sum =
      (actualAffineIdealDegree g (c:ℚ) I:ℝ)*C := by
    simpa only [mul_comm] using hW
  rw [Multiset.sum_map_add,multiset_sum_map_div_two,hm] at hh
  exact hh
end DotFaltMumford
end

-- FaltRawCenteredClassComparison
section
open Polynomial UniqueFactorizationMonoid IsDedekindDomain
open scoped BigOperators
namespace DotFaltMumford
variable (g : ℕ) [Fact (Odd (2*g+1))] (c : ℤ) [Fact ((c:ℚ)≠0)]
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 260000 in
noncomputable local instance : DecidableEq (HeightOneSpectrum (CurveAffineIntegers g (c:ℚ))) := Classical.decEq _
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 260000 in
local instance : IsDedekindDomain (CurveAffineIntegers g (c:ℚ)) := DotFaltGenusSpanning.model_affine_dedekind (2*g+1) (c:ℚ)
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 260000 in
def ModelsActualRawPairing (b : (Additive (ClassGroup (CurveAffineIntegers g (c:ℚ)))) →+ (Additive (ClassGroup (CurveAffineIntegers g (c:ℚ)))) →+ ℝ) : Prop :=
  ∃ K : ℝ,0≤K ∧
    ∀ A B : ActualDegreeZeroAffineDivisor g (c:ℚ),
      AffineDivisorPresentedBound g (c:ℚ) A.val (2*(4*(2*g+1)^2)) →
      AffineDivisorPresentedBound g (c:ℚ) B.val (2*(4*(2*g+1)^2)) →
      Disjoint A.val.support B.val.support →
      |rawAdelicAffineDivisorPair g (c:ℚ) A.val B.val-
        b (actualDegZeroClass g c A) (actualDegZeroClass g c B)|≤K
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 260000 in
theorem centered_support_subset_union (A U : (ActualAffineDivisor g (c:ℚ))) (r : ℕ) :
    (A-r • U).support ⊆ A.support∪U.support := by
  classical
  intro p hp
  by_contra h
  have ha := Finsupp.notMem_support_iff.mp
    (fun hm => h (Finset.mem_union_left _ hm) : p∉A.support)
  have hu := Finsupp.notMem_support_iff.mp
    (fun hm => h (Finset.mem_union_right _ hm) : p∉U.support)
  exact Finsupp.mem_support_iff.mp hp (by rw [Finsupp.sub_apply,Finsupp.smul_apply,ha,hu,smul_zero,sub_zero])
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 260000 in
theorem raw_centered_degree_bounded_class_comparison (hg : 0<g) :
    ∃ (b : (Additive (ClassGroup (CurveAffineIntegers g (c:ℚ)))) →+ (Additive (ClassGroup (CurveAffineIntegers g (c:ℚ)))) →+ ℝ) (C : ℝ),0≤C ∧ (∀ x y,b x y=b y x) ∧ ModelsActualRawPairing g c b ∧
      ∀ (I J : Ideal (CurveAffineIntegers g (c:ℚ))) (r : ℕ), I≠⊥ → J≠⊥ →
        actualAffineIdealDegree g (c:ℚ) I=r → actualAffineIdealDegree g (c:ℚ) J=r →
        r≤g → let A := affineDivisorOfIdeal g (c:ℚ) I
              let B := affineDivisorOfIdeal g (c:ℚ) J
              Disjoint A.support B.support → A.support.card+B.support.card≤2*g →
              affineDivisorClass g (c:ℚ) B= -affineDivisorClass g (c:ℚ) A →
              rawAdelicAffineDivisorPair g (c:ℚ) A B+
                (r:ℝ)*(actualDivisorInfinityLog g c A+actualDivisorInfinityLog g c B)-C≤
                -b (affineDivisorClass g (c:ℚ) A) (affineDivisorClass g (c:ℚ) A) := by
  classical
  obtain ⟨K,hK,b,hSym,hCompare⟩ := actual_graph_class_pairing g c hg
  obtain ⟨M,N,hM,hN,hMove⟩ := fixed_actual_centering_corrections g c hg
  refine ⟨b,(g:ℝ)^2*(2*M+N)+K,by positivity,hSym,⟨K,hK,hCompare⟩,?_⟩
  intro I J r hI hJ hIr hJr hr A B hAB hcard hClass
  obtain ⟨u,v,hUV,hUA,hUB,hVA,hVB,hP,hQ⟩ := hMove A B hcard
  let U := actualInfinityReplacement g (c:ℚ) u.a u.b
  let V₀ := actualInfinityReplacement g (c:ℚ) v.a v.b
  let A₀ := centeredEffectiveAffineDivisor g (c:ℚ) I u.a u.b
  let B₀ := centeredEffectiveAffineDivisor g (c:ℚ) J v.a v.b
  have hA₀ : A₀.val=A-r • U := by
    change A-actualAffineIdealDegree g (c:ℚ) I • U=_
    rw [hIr]
  have hB₀ : B₀.val=B-r • V₀ := by
    change B-actualAffineIdealDegree g (c:ℚ) J • V₀=_
    rw [hJr]
  have hD : Disjoint A₀.val.support B₀.val.support := by
    rw [hA₀,hB₀]
    apply Finset.disjoint_left.mpr
    intro p hp hq
    rcases Finset.mem_union.mp (centered_support_subset_union g c A U r hp) with ha|ha <;>
      rcases Finset.mem_union.mp (centered_support_subset_union g c B V₀ r hq) with hb|hb
    · exact Finset.disjoint_left.mp hAB ha hb
    · exact Finset.disjoint_left.mp hVA hb ha
    · exact Finset.disjoint_left.mp hUB ha hb
    · exact Finset.disjoint_left.mp hUV ha hb
  have hmBound : 2*r*(2*g+1)≤2*(4*(2*g+1)^2) := by
    have hr' : r≤2*g+1 := by omega
    calc
      _ ≤ 2*(2*g+1)*(2*g+1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hr')
      _ = 2*(2*g+1)^2 := by ring
      _ ≤ 2*(4*(2*g+1)^2) := by omega
  have hbound (W : (ActualAffineDivisor g (c:ℚ))) (hW : AffineDivisorPresentedBound g (c:ℚ) W (2*r*(2*g+1))) :
      AffineDivisorPresentedBound g (c:ℚ) W (2*(4*(2*g+1)^2)) := by
    obtain ⟨I,J,hI,hJ,hM,hEq⟩ := hW
    exact ⟨I,J,hI,hJ,hM.trans hmBound,hEq⟩
  have hAb := centered_effective_affine_divisor_presented_bound g (c:ℚ) I hI u.a u.b
  have hBb := centered_effective_affine_divisor_presented_bound g (c:ℚ) J hJ v.a v.b
  rw [hIr] at hAb
  rw [hJr] at hBb
  have hBnd := hCompare A₀ B₀ (hbound _ hAb) (hbound _ hBb) hD
  have ha : actualDegZeroClass g c A₀=affineDivisorClass g (c:ℚ) A :=
    centered_effective_affine_divisor_class g (c:ℚ) I u.a u.b
  have hb : actualDegZeroClass g c B₀=affineDivisorClass g (c:ℚ) B :=
    centered_effective_affine_divisor_class g (c:ℚ) J v.a v.b
  rw [ha,hb,hClass,map_neg,hA₀,hB₀] at hBnd
  have hI₀ := effective_affine_divisor_presented_bound g (c:ℚ) I hI
  have hJ₀ := effective_affine_divisor_presented_bound g (c:ℚ) J hJ
  rw [hIr] at hI₀
  rw [hJr] at hJ₀
  obtain ⟨h₁,h₂⟩ := hQ r hI₀ hJ₀
  have hh := actual_raw_pair_centering_lower_bound g c A B U V₀ r ((r:ℝ)*M) ((r:ℝ)*M) N h₁ h₂ (abs_le.mp hP).1
  have hrR : (r:ℝ)≤g := by exact_mod_cast hr
  have hs := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (show 0≤(r:ℝ) by positivity) hrR 2)
    (show 0≤2*M+N by positivity)
  nlinarith only [hh,hs,(abs_le.mp hBnd).2]
end DotFaltMumford
end

-- FaltActualAffineReflection
section
open Polynomial UniqueFactorizationMonoid IsDedekindDomain
namespace DotFaltMumford
open DotFaltAffineIntegral DotFaltReciprocity DotFaltInvolution
variable (g : ℕ) [Fact (Odd (2*g+1))] (c : ℚ) (hc : c≠0)
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 250000 in
local instance : IsDedekindDomain (CurveAffineIntegers g c) := DotFaltGenusSpanning.model_affine_dedekind (2*g+1) c
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 250000 in
noncomputable def actualAffineReflection : (CurveAffineIntegers g c) ≃+* (CurveAffineIntegers g c) :=
  let E := quadraticAffineIntegralEquiv g c hc
  (E.symm.trans (QuadraticAlgebra.starAlgEquiv : (CurveReducedPairs g c) ≃ₐ[ℚ[X]] (CurveReducedPairs g c)).toRingEquiv).trans E
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem actual_affine_reflection_pair (A B : ℚ[X]) :
    actualAffineReflection g c hc (((algebraMap ℚ[X] (CurveAffineIntegers g c))) A+((algebraMap ℚ[X] (CurveAffineIntegers g c))) B*((yA (2*g+1) c)))=((algebraMap ℚ[X] (CurveAffineIntegers g c))) A-((algebraMap ℚ[X] (CurveAffineIntegers g c))) B*((yA (2*g+1) c)) := by
  let E := quadraticAffineIntegralEquiv g c hc
  rw [←quadraticAffineIntegralEquiv_pair g c hc A B]
  simp only [actualAffineReflection,RingEquiv.trans_apply,RingEquiv.symm_apply_apply]
  change E (star (⟨A,B⟩ : (CurveReducedPairs g c)))=_
  have hstar : star (⟨A,B⟩ : (CurveReducedPairs g c))=(⟨A,-B⟩ : (CurveReducedPairs g c)) := by
    simp [QuadraticAlgebra.star_mk]
  rw [hstar,quadraticAffineIntegralEquiv_pair]
  simp [sub_eq_add_neg]
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 250000 in
@[simp] theorem actual_affine_reflection_coeff (A : ℚ[X]) :
    actualAffineReflection g c hc (((algebraMap ℚ[X] (CurveAffineIntegers g c))) A)=((algebraMap ℚ[X] (CurveAffineIntegers g c))) A := by
  simpa using actual_affine_reflection_pair g c hc A 0
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 250000 in
@[simp] theorem actual_affine_reflection_ordinate :
    actualAffineReflection g c hc ((yA (2*g+1) c))=-((yA (2*g+1) c)) := by
  simpa using actual_affine_reflection_pair g c hc 0 1
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 250000 in
@[simp] theorem actual_affine_reflection_twice (z : (CurveAffineIntegers g c)) :
    actualAffineReflection g c hc (actualAffineReflection g c hc z)=z := by
  let E := quadraticAffineIntegralEquiv g c hc
  change E (star (E.symm (E (star (E.symm z)))))=z
  simp
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 250000 in
noncomputable def actualAffineReflectionAlg : (CurveAffineIntegers g c) ≃ₐ[ℚ] (CurveAffineIntegers g c) where
  __ := actualAffineReflection g c hc
  commutes' a := by
    change actualAffineReflection g c hc (algebraMap ℚ (CurveAffineIntegers g c) a) = algebraMap ℚ (CurveAffineIntegers g c) a
    rw [IsScalarTower.algebraMap_apply ℚ ℚ[X] (CurveAffineIntegers g c),actual_affine_reflection_coeff]
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 250000 in
noncomputable def actualReflectIdeal (P : Ideal (CurveAffineIntegers g c)) : Ideal (CurveAffineIntegers g c) :=
  P.comap (actualAffineReflection g c hc).toRingHom
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 250000 in
@[simp] theorem actual_reflect_ideal_twice (P : Ideal (CurveAffineIntegers g c)) :
    actualReflectIdeal g c hc (actualReflectIdeal g c hc P)=P := by
  ext z
  change actualAffineReflection g c hc (actualAffineReflection g c hc z)∈P ↔ z∈P
  rw [actual_affine_reflection_twice]
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem actual_reflect_ideal_prime (P : Ideal (CurveAffineIntegers g c)) (hP : Prime P) :
    Prime (actualReflectIdeal g c hc P) := by
  apply (Ideal.isPrime_iff_bot_or_prime.mp
    ((Ideal.isPrime_iff_bot_or_prime.mpr (Or.inr hP)).comap
      (actualAffineReflection g c hc).toRingHom)).resolve_left
  intro H
  apply hP.ne_zero
  let E := actualAffineReflection g c hc
  change P.comap E.toRingHom=⊥ at H
  apply Ideal.comap_injective_of_surjective E.toRingHom E.surjective
  exact H.trans (Ideal.comap_bot_of_injective E.toRingHom E.injective).symm
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem actual_reflect_primitive_ideal (u v : ℚ[X]) :
    actualReflectIdeal g c hc (primitiveAffineIdeal g c u v)=primitiveAffineIdeal g c u (-v) := by
  let E := actualAffineReflection g c hc
  have hMap (I : Ideal (CurveAffineIntegers g c)) : I.comap E.toRingHom=I.map E.toRingHom := by
    ext z
    rw [Ideal.mem_map_iff_of_surjective E.toRingHom E.surjective]
    change E z∈I ↔ ∃ a∈I,E a=z
    constructor
    · intro H
      exact ⟨E z,H,actual_affine_reflection_twice g c hc z⟩
    · rintro ⟨a,ha,rfl⟩
      simpa only [E,actual_affine_reflection_twice] using ha
  rw [actualReflectIdeal,hMap]
  unfold primitiveAffineIdeal
  rw [Ideal.map_span,Set.image_insert_eq,Set.image_singleton,map_add]
  change Ideal.span {actualAffineReflection g c hc (((algebraMap ℚ[X] (CurveAffineIntegers g c))) u),
    actualAffineReflection g c hc (((algebraMap ℚ[X] (CurveAffineIntegers g c))) v)+actualAffineReflection g c hc ((yA (2*g+1) c))} = _
  rw [actual_affine_reflection_coeff,actual_affine_reflection_coeff,actual_affine_reflection_ordinate]
  rw [show ((algebraMap ℚ[X] (CurveAffineIntegers g c))) v + -((yA (2*g+1) c))=-(((algebraMap ℚ[X] (CurveAffineIntegers g c))) (-v)+((yA (2*g+1) c))) by rw [map_neg]; ring,
    Ideal.span_insert,Ideal.span_insert,Ideal.span_singleton_neg]
variable {K : Type} [NormedField K] [CharZero K] [IsAlgClosed K]
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem actual_geometric_contraction_reflection (a b : K) (hab : b^2=((((X:K[X])^(2*g+1)+C (c:K)))).eval a) :
    (contentPointIdeal (((X:K[X])^(2*g+1)+C (c:K))) a (-b)).comap ((affineSplitBaseMap (K:=K) g c hc)) =
      actualReflectIdeal g c hc ((contentPointIdeal (((X:K[X])^(2*g+1)+C (c:K))) a b).comap ((affineSplitBaseMap (K:=K) g c hc))) := by
  have hn : (-b)^2=((((X:K[X])^(2*g+1)+C (c:K)))).eval a := by simpa only [neg_sq] using hab
  let F := rational_geometric_eval g c hc a b hab
  let G := rational_geometric_eval g c hc a (-b) hn
  let Rf := actualAffineReflectionAlg g c hc
  have hF := rational_geometric_eval_coordinates g c hc a b hab
  have hG := rational_geometric_eval_coordinates g c hc a (-b) hn
  have hFG : G=F.comp Rf.toAlgHom := by
    apply affine_algHom_ext_coordinates g c hc
    · change G (((algebraMap ℚ[X] (CurveAffineIntegers g c))) (X:ℚ[X]))=F (actualAffineReflection g c hc (((algebraMap ℚ[X] (CurveAffineIntegers g c))) (X:ℚ[X])))
      rw [actual_affine_reflection_coeff]
      exact hG.1.trans hF.1.symm
    · change G ((yA (2*g+1) c))=F (actualAffineReflection g c hc ((yA (2*g+1) c)))
      rw [actual_affine_reflection_ordinate,map_neg,hF.2]
      exact hG.2
  rw [←geometric_point_ideal_kernel (((X:K[X])^(2*g+1)+C (c:K))) a (-b) hn,←geometric_point_ideal_kernel (((X:K[X])^(2*g+1)+C (c:K))) a b hab]
  ext z
  change G z=0 ↔ F (actualAffineReflection g c hc z)=0
  rw [hFG]
  rfl
variable [Fact (c≠0)] in
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem actual_orbit_of_reflect_ideal (P : Ideal (CurveAffineIntegers g c)) (hP : Prime P) :
    actualClosedOrbitPoints (K:=K) g c (actualReflectIdeal g c hc P)=
      (actualClosedOrbitPoints (K:=K) g c P).map (fun z => (z.1,-z.2)) := by
  classical
  let Q₀ := actualReflectIdeal g c hc P
  let T := actualClosedOrbitPoints (K:=K) g c P
  let t : K × K → K × K := fun z => (z.1,-z.2)
  have ht : Function.Involutive t := by intro z; simp [t]
  have hQ := actual_reflect_ideal_prime g c hc P hP
  obtain ⟨hd,hv,hh⟩ := (actualOrbitChart g c P hP).orbit K
  have hT : T.Nodup ∧ (∀ z∈T,z.2^2=((((X:K[X])^(2*g+1)+C (c:K)))).eval z.1) ∧
    (∀ z : K × K,z.2^2=((((X:K[X])^(2*g+1)+C (c:K)))).eval z.1 → (z∈T ↔ (contentPointIdeal (((X:K[X])^(2*g+1)+C (c:K))) z.1 z.2).comap ((affineSplitBaseMap (K:=K) g c hc))=P)) := by
    unfold T
    rw [actualClosedOrbitPoints_prime g c P hP]
    exact ⟨hd,hv,hh⟩
  symm
  apply actualClosedOrbitPoints_matches g c hQ (T.map t)
  · exact hT.1.map ht.injective
  · intro z hz
    obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp hz
    simpa only [t,neg_sq] using hT.2.1 a ha
  · intro z hz
    have hz' : (t z).2^2=((((X:K[X])^(2*g+1)+C (c:K)))).eval (t z).1 := by simpa only [t,neg_sq] using hz
    have hm : z∈T.map t ↔ t z∈T := by
      constructor
      · intro H
        obtain ⟨a,ha,haz⟩ := Multiset.mem_map.mp H
        rw [←haz,ht]
        exact ha
      · intro H
        exact Multiset.mem_map.mpr ⟨t z,H,ht z⟩
    rw [hm,hT.2.2 (t z) hz']
    change (contentPointIdeal (((X:K[X])^(2*g+1)+C (c:K))) z.1 (-z.2)).comap ((affineSplitBaseMap (K:=K) g c hc))=P ↔
      (contentPointIdeal (((X:K[X])^(2*g+1)+C (c:K))) z.1 z.2).comap ((affineSplitBaseMap (K:=K) g c hc))=Q₀
    rw [actual_geometric_contraction_reflection g c hc z.1 z.2 hz]
    constructor
    · intro H
      have H' := congrArg (actualReflectIdeal g c hc) H
      simpa only [actual_reflect_ideal_twice,Q₀] using H'
    · intro H
      rw [H]
      exact actual_reflect_ideal_twice g c hc P
end DotFaltMumford
end
