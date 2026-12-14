import Conjectures.Goldbach.SquareShiftDensityManyCentres.SelectedRoots

/- Adapted from OpenAI math, Apache-2.0, revision 231fff3d84657fd4e36282e32c099d048bbe6b68.
   Original module: OAI.Combinatorics.SquareDifference.IntervalPair. -/

namespace OAI

section

open Finset

open scoped BigOperators ComplexConjugate

namespace SquareDifference

open LiftTheory.SquareDifference PairBridge

section LowPair

variable {S J : Type*} [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J]
  (ps : S → ℕ) (p : J → ℕ) [∀i,Fact (ps i).Prime] [∀j,Fact (p j).Prime]

lemma interval_low_pair (hinj : Function.Injective (extendedPrime ps p)) (hp2 : ∀j,p j≠2)
    (B : Finset J) (a b L N Q H : ℕ) (hN : 1≤N) (hH : 1≤H) (hab : a+L≤b)
    (hHQ : H*(∏j∈B,p j)≤Q)
    (hD : (smallModulus ps*(∏j∈B,p j):ℝ)≤(N:ℝ)^((1:ℝ)/1000))
    (hHn : (H:ℝ)≤(N:ℝ)^((1:ℝ)/1000)) (hlarge : 8≤(N:ℝ)^((1:ℝ)/16))
    (hcover : ∀r : ℕ,r.Prime → r≤N → ∃i,extendedPrime ps p i=r)
    (A : Finset ℕ) (hA : A⊆range N) (hfree : NatSquareFree A)
    (s t : ZMod (smallModulus ps)) (hst : smallStrictPair ps s t)
    (z w : ResidueSpace p) (hzw : ∀j∈B,w j-z j≠0 ∧ IsSquare (w j-z j)) :
    ‖∑ξ∈univ.filter (fun ξ => (supportDenominator (OutsideModulus p B) ξ:ℝ)≤H),
      residueFourier (OutsideModulus p B)
        (fun x => (intervalLift p a L Q (smallResidueInput (smallModulus ps) A s) (assembleOutside p B z x):ℂ)) (-ξ)*
      residueFourier (OutsideModulus p B)
        (fun x => (intervalLift p b L Q (smallResidueInput (smallModulus ps) A t) (assembleOutside p B w x):ℂ)) ξ*
      squareMultiplier (OutsideModulus p B) ξ‖≤
      ((N:ℝ)/L)^2*(smallModulus ps)*(∏j∈B,p j:ℝ)*
        (kernelAbsoluteConstant*(H:ℝ)^(-(1:ℝ)/3)) := by
  classical
  obtain ⟨c,hc,hr⟩ := selectedRoot_witnesses ps p hp2 B s t hst z w hzw
  let q := 2*N+1
  have hq : 2*N<q := by dsimp [q]; omega
  have : NeZero q := ⟨by omega⟩
  let F : ZMod q → ℂ := fun x => (selectedIndicator p (smallModulus ps) a L A s B z x.val:ℂ)
  let G : ZMod q → ℂ := fun x => (selectedIndicator p (smallModulus ps) b L A t B w x.val:ℂ)
  have hF := selectedIndicator_norm p (smallModulus ps) a L N A hA s B z q (by omega)
  have hG := selectedIndicator_norm p (smallModulus ps) b L N A hA t B w q (by omega)
  have hs (x : ZMod q) (hx : F x≠0) := selectedIndicator_mem p (smallModulus ps) a L A s B z x.val (by change ((selectedIndicator p (smallModulus ps) a L A s B z x.val:ℝ):ℂ)≠0 at hx; exact_mod_cast hx)
  have ht (x : ZMod q) (hx : G x≠0) := selectedIndicator_mem p (smallModulus ps) b L A t B w x.val (by change ((selectedIndicator p (smallModulus ps) b L A t B w x.val:ℝ):ℂ)≠0 at hx; exact_mod_cast hx)
  have hco (a : ℕ) (s : ZMod (smallModulus ps)) (z : ResidueSpace p)
      (ξ : ResidueSpace (OutsideModulus p B)) (hξ : (supportDenominator (OutsideModulus p B) ξ:ℝ)≤H) :=
    actual_interval_outside_coefficient p (smallModulus ps) a L N Q H (by omega) A hA s B hHQ z q (by omega) ξ (by exact_mod_cast hξ)
  have hk := extended_kernel_low_pair ps p hinj hp2 B c H (by exact_mod_cast hH) N hN
    hD hHn hlarge hcover hc (by omega : N<q) F G hF hG
    (selectedIndicator_order p (smallModulus ps) a b L N hab A hA s t B z w)
    (selectedIndicator_square p (smallModulus ps) a b L N A hA hfree s t B z w hq)
    (selectedRootLabels ps p s z) (selectedRootLabels ps p t w) hr
    (fun x hx => selectedRootLabels_nat ps p hp2 B s z x.val (hs x hx).2.2.1 (hs x hx).2.2.2)
    (fun x hx => selectedRootLabels_nat ps p hp2 B t w x.val (ht x hx).2.2.1 (ht x hx).2.2.2)
    (fun x => (intervalLift p a L Q (smallResidueInput (smallModulus ps) A s) (assembleOutside p B z x):ℂ))
    (fun x => (intervalLift p b L Q (smallResidueInput (smallModulus ps) A t) (assembleOutside p B w x):ℂ))
    ((N:ℝ)/L*(smallModulus ps*(∏j∈B,p j):ℝ)) ((N:ℝ)/L*(smallModulus ps*(∏j∈B,p j):ℝ))
    (by positivity) (by positivity)
    (by intro ξ hξ; simpa only [F,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_natCast] using hco a s z ξ hξ)
    (by intro ξ hξ; simpa only [G,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_natCast] using hco b t w ξ hξ)
  have hM : (smallModulus ps:ℝ)≠0 := by
    unfold smallModulus
    exact_mod_cast (prod_ne_zero_iff.mpr (fun i _ => (NeZero.ne (smallQuadraticModulus (ps i)))))
  have hB : (∏j∈B,p j:ℝ)≠0 := by
    apply prod_ne_zero_iff.mpr
    intro j _
    exact_mod_cast (Fact.out : (p j).Prime).ne_zero
  convert hk using 1
  change _= ((N:ℝ)/L*(smallModulus ps*(∏j∈B,p j):ℝ))*
    ((N:ℝ)/L*(smallModulus ps*(∏j∈B,p j):ℝ))/((smallModulus ps:ℝ)*(∏j∈B,p j:ℕ))*_
  push_cast
  field_simp

end LowPair

section PairTail

variable {J : Type*} [Fintype J] [DecidableEq J] (p : J → ℕ) [∀j,Fact (p j).Prime]

lemma frozen_pair_tail (hp : ∀j,64≤p j) (B : Finset J) (F G : ResidueSpace p → ℝ)
    (R : ℝ) (hF : (𝔼 x,F x^2)≤R^2) (hG : (𝔼 x,G x^2)≤R^2)
    (z w : ResidueSpace p) (H : ℝ) (hH : 0<H) :
    ‖∑ξ∈univ.filter (fun ξ => H<(supportDenominator (OutsideModulus p B) ξ:ℝ)),
      residueFourier (OutsideModulus p B) (fun x => (F (assembleOutside p B z x):ℂ)) (-ξ)*
      residueFourier (OutsideModulus p B) (fun x => (G (assembleOutside p B w x):ℂ)) ξ*
      squareMultiplier (OutsideModulus p B) ξ‖≤ H^(-(1:ℝ)/3)*(∏j∈B,p j:ℝ)*R^2 := by
  let m := OutsideModulus p B
  have hf := outside_fiber_second_moment p B F z
  have hg := outside_fiber_second_moment p B G w
  have hB : 0≤(∏j∈B,p j:ℝ) := prod_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hfs : (𝔼 x,F (assembleOutside p B z x)^2)≤(∏j∈B,p j:ℝ)*R^2 := hf.trans (mul_le_mul_of_nonneg_left hF hB)
  have hgs : (𝔼 x,G (assembleOutside p B w x)^2)≤(∏j∈B,p j:ℝ)*R^2 := hg.trans (mul_le_mul_of_nonneg_left hG hB)
  have hk := squarePair_tail_bound m (fun j => hp j.val) (fun x => (F (assembleOutside p B z x):ℂ))
    (fun x => (G (assembleOutside p B w x):ℂ)) H hH
  simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs] at hk
  have hh : H^(-(2:ℝ)/3)=(H^(-(1:ℝ)/3))^2 := by
    rw [←Real.rpow_mul_natCast hH.le]; congr 1 ; norm_num
  rw [hh] at hk
  have hb0 : 0≤ H^(-(1:ℝ)/3)*(∏j∈B,p j:ℝ)*R^2 := by positivity
  apply (sq_le_sq₀ (norm_nonneg _) hb0).mp
  calc
    _ ≤ _ := hk
    _ ≤ (H^(-(1:ℝ)/3))^2*((∏j∈B,p j:ℝ)*R^2)*((∏j∈B,p j:ℝ)*R^2) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hfs (sq_nonneg _)
      · exact hgs
      · exact expect_nonneg (fun _ _ => sq_nonneg _)
      · positivity
    _ = _ := by ring

lemma squarePair_split_bound (F G : ResidueSpace p → ℂ) (H e₁ e₂ : ℝ)
    (hlo : ‖∑a∈univ.filter (fun a => (supportDenominator p a:ℝ)≤H),residueFourier p F (-a)*residueFourier p G a*squareMultiplier p a‖≤e₁)
    (hhi : ‖∑a∈univ.filter (fun a => H<(supportDenominator p a:ℝ)),residueFourier p F (-a)*residueFourier p G a*squareMultiplier p a‖≤e₂) :
    ‖squarePairForm p F G‖≤e₁+e₂ := by
  rw [squarePairForm_fourier]
  have he := sum_filter_add_sum_filter_not univ (fun a : ResidueSpace p => (supportDenominator p a:ℝ)≤H)
    (fun a => residueFourier p F (-a)*residueFourier p G a*squareMultiplier p a)
  simp only [not_le] at he
  rw [←he]
  exact (norm_add_le _ _).trans (add_le_add hlo hhi)

end PairTail

end SquareDifference

end

end OAI



/- Adapted from OpenAI math, Apache-2.0, revision 231fff3d84657fd4e36282e32c099d048bbe6b68.
   Original module: OAI.Combinatorics.SquareDifference.ActualIntervalPair. -/

namespace OAI

section

open Finset

open scoped BigOperators

namespace SquareDifference

open LiftTheory.SquareDifference PairBridge

section FullPair

variable {S J : Type*} [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J]
  (ps : S → ℕ) (p : J → ℕ) [∀i,Fact (ps i).Prime] [∀j,Fact (p j).Prime]

lemma actual_interval_pair (hinj : Function.Injective (extendedPrime ps p))
    (hp : ∀j,64≤p j) (hmass : ∀j,tupleMassThreshold≤(p j:ℝ))
    (B : Finset J) (a b L N Q H : ℕ) (hN : 1≤N) (hH : 1≤H) (hab : a+L≤b)
    (hHQ : H*(∏j∈B,p j)≤Q)
    (hD : (smallModulus ps*(∏j∈B,p j):ℝ)≤(N:ℝ)^((1:ℝ)/1000))
    (hHn : (H:ℝ)≤(N:ℝ)^((1:ℝ)/1000)) (hlarge : 8≤(N:ℝ)^((1:ℝ)/16))
    (hcover : ∀r : ℕ,r.Prime → r≤N → ∃i,extendedPrime ps p i=r)
    (A : Finset ℕ) (hA : A⊆range N) (hfree : NatSquareFree A)
    (s t : ZMod (smallModulus ps)) (hst : smallStrictPair ps s t)
    (z w : ResidueSpace p) (hzw : ∀j∈B,w j-z j≠0 ∧ IsSquare (w j-z j))
    (R : ℝ) (hm₁ : (𝔼 x,intervalLift p a L Q (smallResidueInput (smallModulus ps) A s) x^2)≤R^2)
    (hm₂ : (𝔼 x,intervalLift p b L Q (smallResidueInput (smallModulus ps) A t) x^2)≤R^2)
    (k : ℕ) :
    |tensorLaw (fun j => tupleGoodLaw (p:=p j)) (fun x =>
      intervalLift p a L Q (smallResidueInput (smallModulus ps) A s) (freezeCoordinates B z (x (cycleVertex k)))*
      intervalLift p b L Q (smallResidueInput (smallModulus ps) A t) (freezeCoordinates B w (x (cycleVertex (k+1)))))|≤
      (∏j∈B,p j:ℝ)*(H:ℝ)^(-(1:ℝ)/3)*
        (((N:ℝ)/L)^2*(smallModulus ps)*kernelAbsoluteConstant+R^2) := by
  have hlo := interval_low_pair ps p hinj (fun j => by have := hp j; omega) B a b L N Q H hN hH hab hHQ hD hHn hlarge hcover A hA hfree s t hst z w hzw
  have hhi := frozen_pair_tail p hp B _ _ R hm₁ hm₂ z w H (by exact_mod_cast (show 0<H by omega))
  have hb := squarePair_split_bound (OutsideModulus p B) _ _ (H:ℝ) _ _ hlo hhi
  rw [←tensorGood_frozen_pair p hmass k B z w,Complex.norm_real,Real.norm_eq_abs] at hb
  apply hb.trans_eq
  ring

end FullPair

end SquareDifference

end

end OAI



/- Adapted from OpenAI math, Apache-2.0, revision 231fff3d84657fd4e36282e32c099d048bbe6b68.
   Original module: OAI.Combinatorics.SquareDifference.LowProduct. -/

namespace OAI

section

open Finset

open scoped BigOperators

namespace SquareDifference

open LiftTheory.SquareDifference

section GenericLow

variable {J V : Type*} [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V]
  (p : J → ℕ) [∀j,Fact (p j).Prime]

lemma interval_low_product_bound (hinj : Function.Injective p)
    (Llaw : ∀j,((V → ZMod (p j)) → ℝ) →ₗ[ℝ] ℝ)
    (hpos : ∀j F,(∀z,0≤F z) → 0≤Llaw j F) (hmass : ∀j,Llaw j (fun _ => 1)=1)
    (u v : V) (huv : u≠v) (a : V → ℕ) (L : ℕ) (f : V → ℕ → ℝ)
    (M : ℝ) (hM : 0≤M) (hf : ∀v n,|f v n|≤M) (T : ℕ)
    (s : Finset (Finset J)) (hcard : s.card≤T) (hs : ∀U∈s,∏j∈U,p j≤T)
    (F G : ResidueSpace p → ℝ) (E : ℝ) (hE : 0≤E)
    (hpair : ∀(B : Finset J),(∏j∈B,p j)≤T^(Fintype.card (OtherVertices u v)) →
      ∀z,lawDensity (tensorLaw Llaw) z≠0 →
      |tensorLaw Llaw (fun x => F (freezeCoordinates B (z u) (x u))*
        G (freezeCoordinates B (z v) (x v)))|≤E) :
    |multilinearIntegral (tensorLaw Llaw) (fun w => if w=u then F else if w=v then G else
      fun x => ∑U∈s,intervalPiece p (a w) L (f w) U x)|≤
      (M*(T:ℝ)^2)^(Fintype.card (OtherVertices u v))*E := by
  classical
  have he := multilinear_pair_expand (tensorLaw Llaw) u v huv F G
    (fun w (U : s) => intervalPiece p (a w.val) L (f w.val) U.val)
  simp only [dite_eq_ite] at he
  have hsum (w : V) (x : ResidueSpace p) :
      (∑U : s,intervalPiece p (a w) L (f w) U.val x)=∑U∈s,intervalPiece p (a w) L (f w) U x :=
    sum_coe_sort s (fun U => intervalPiece p (a w) L (f w) U x)
  simp_rw [hsum] at he
  rw [he]
  apply (abs_sum_le_sum_abs _ _).trans
  have ht : 0≤(M*T)^(Fintype.card (OtherVertices u v))*E := mul_nonneg (pow_nonneg (mul_nonneg hM (Nat.cast_nonneg T)) _) hE
  calc
    _ ≤ ∑U : OtherVertices u v → s,(M*T)^(Fintype.card (OtherVertices u v))*E := by
      apply sum_le_sum
      intro U _
      have hb := interval_piece_product_bound p hinj Llaw hpos hmass u v a L f M hM hf T
        (fun w => (U w).val) (fun w => hs _ (U w).property) F G E hE hpair
      simpa only [mul_assoc,mul_left_comm,mul_comm] using hb
    _ = (s.card:ℝ)^(Fintype.card (OtherVertices u v))*((M*T)^(Fintype.card (OtherVertices u v))*E) := by
      rw [sum_const,card_univ,Fintype.card_fun,Fintype.card_coe,nsmul_eq_mul,Nat.cast_pow]
    _ ≤ (T:ℝ)^(Fintype.card (OtherVertices u v))*((M*T)^(Fintype.card (OtherVertices u v))*E) := by
      apply mul_le_mul_of_nonneg_right _ ht
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hcard) _
    _ = _ := by rw [←mul_assoc,←mul_pow]; congr 2; ring

end GenericLow

section Retained

variable {J : Type*} [Fintype J] [DecidableEq J] (p : J → ℕ) [instFactNatPrimepj : ∀j,Fact (p j).Prime]

lemma retainedInterval_pair {J : Type*}
    [Fintype J]
    [DecidableEq J]
    (p : J → ℕ)
    [∀ (j : J), Fact (Nat.Prime (p j))] (a : TupleVertex → ℕ) (L Q T : ℕ)
    (u v : TupleVertex) (_ : u≠v) (f : TupleVertex → ℕ → ℝ) (w : TupleVertex) :
    retainedIntervalLift p a L Q T {u,v} f w =
      if w=u then intervalLift p (a u) L Q (f u) else
      if w=v then intervalLift p (a v) L Q (f v) else
      fun x => ∑U∈(liftSupportFamily p Q).filter (fun U => ∏j∈U,p j≤T),intervalPiece p (a w) L (f w) U x := by
  funext x
  by_cases hwu : w=u
  · subst w; simp only [retainedIntervalLift,retainedFamily,mem_insert,mem_singleton,true_or,ite_true,intervalLift]
  by_cases hwv : w=v
  · subst w; simp only [retainedIntervalLift,retainedFamily,mem_insert,mem_singleton,or_true,ite_true,hwu,ite_false,intervalLift]
  · simp only [retainedIntervalLift,retainedFamily,mem_insert,mem_singleton,hwu,hwv,false_or,ite_false]

lemma filteredFamily_card (hinj : Function.Injective p) (Q T : ℕ) :
    ((liftSupportFamily p Q).filter (fun U => ∏j∈U,p j≤T)).card≤T := by
  apply (card_le_card (show (liftSupportFamily p Q).filter (fun U => ∏j∈U,p j≤T)⊆liftSupportFamily p T from ?_)).trans
  · exact liftSupportFamily_card_le p hinj T
  · intro U hU
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hU).2⟩

end Retained

end SquareDifference

end

end OAI



/- Adapted from OpenAI math, Apache-2.0, revision 231fff3d84657fd4e36282e32c099d048bbe6b68.
   Original module: OAI.Combinatorics.SquareDifference.PositiveResidue. -/

namespace OAI

section

open Finset

open scoped BigOperators

namespace SquareDifference

lemma exists_strict_square_steps (p : ℕ) [Fact p.Prime] :
    ∃ δ : ℕ → ZMod p, (∀j, δ j≠0 ∧ IsSquare (δ j)) ∧ ∑j∈range 24, δ j=0 := by
  classical
  by_cases hs : IsSquare (-1 : ZMod p)
  · let δ : ℕ → ZMod p := fun j => if (Nat.mod j 2)=0 then 1 else -1
    refine ⟨δ,?_,?_⟩
    · intro j
      dsimp [δ]
      split_ifs
      · exact ⟨one_ne_zero, ⟨1, by simp⟩⟩
      · exact ⟨neg_ne_zero.mpr one_ne_zero,hs⟩
    · norm_num [δ,Finset.sum_range_succ]
  · obtain ⟨a,b,hab⟩ := ZMod.sq_add_sq p (-1)
    have ha : a^2≠0 := by
      intro h
      have he : -1=b*b := by simpa [h,pow_two] using hab.symm
      exact hs ⟨b,he⟩
    have hb : b^2≠0 := by
      intro h
      have he : -1=a*a := by simpa [h,pow_two] using hab.symm
      exact hs ⟨a,he⟩
    let δ : ℕ → ZMod p := fun j => if (Nat.mod j 3)=0 then a^2 else if (Nat.mod j 3)=1 then b^2 else 1
    refine ⟨δ,?_,?_⟩
    · intro j
      dsimp [δ]
      split_ifs
      · exact ⟨ha,⟨a,by rw [pow_two]⟩⟩
      · exact ⟨hb,⟨b,by rw [pow_two]⟩⟩
      · exact ⟨one_ne_zero,⟨1,by simp⟩⟩
    · norm_num only [δ,Finset.sum_range_succ,Finset.sum_range_zero,
        show ∀ n d : ℕ, Nat.mod n d = n % d from fun _ _ => rfl, Nat.reduceMod,Nat.reduceEqDiff,ite_true,ite_false,zero_add]
      linear_combination 8*hab

lemma prefix_cyclic_difference {G : Type*} [AddCommGroup G]
    (δ : ℕ → G) (hδ : ∑j∈range 24, δ j=0) (j : Fin 24) :
    (∑k∈range (j+1).val, δ k)-(∑k∈range j.val, δ k)=δ j.val := by
  by_cases hj : j.val<23
  · have hval : (j+1).val=j.val+1 := by
      rw [Fin.val_add]
      norm_num only [Fin.val_one]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hval,sum_range_succ,add_sub_cancel_left]
  · have hj23 : j.val=23 := by omega
    have hval : (j+1).val=0 := by rw [Fin.val_add,hj23]; norm_num
    rw [hval,hj23,sum_range_zero,zero_sub]
    have hh := hδ
    rw [show 24=23+1 by rfl,sum_range_succ] at hh
    simpa using congrArg Neg.neg (eq_neg_iff_add_eq_zero.mpr hh)

lemma exists_cyclic_labels {G V : Type*} [AddCommGroup G]
    (ι : Fin 24 → V) (hι : Function.Injective ι) (δ : ℕ → G)
    (hδ : ∑j∈range 24, δ j=0) :
    ∃ s : V → G, ∀j : Fin 24, s (ι (j+1))-s (ι j)=δ j.val := by
  classical
  let f : Fin 24 → G := fun j => ∑k∈range j.val, δ k
  let s : V → G := Function.extend ι f (fun _ => 0)
  refine ⟨s,?_⟩
  intro j
  dsimp [s]
  rw [Function.Injective.extend_apply hι,Function.Injective.extend_apply hι]
  exact prefix_cyclic_difference δ hδ j

lemma exists_product_strict_steps {I : Type*} (p : I → ℕ) [∀i, Fact (p i).Prime]
    {D : ℕ} (e : ZMod D ≃+* (ZMod 8 × ∀i, ZMod (p i))) :
    ∃ δ : ℕ → ZMod D, (∀j, (e (δ j)).1=1 ∧
      ∀i, (e (δ j)).2 i≠0 ∧ IsSquare ((e (δ j)).2 i)) ∧
      (∑j∈range 24, δ j)=0 := by
  classical
  choose d hd hd0 using fun i => exists_strict_square_steps (p i)
  let δ : ℕ → ZMod D := fun j => e.symm (1,fun i => d i j)
  refine ⟨δ,?_,?_⟩
  · intro j
    simp only [δ,e.apply_symm_apply]
    exact ⟨trivial,fun i => hd i j⟩
  · apply e.injective
    rw [map_sum,map_zero]
    simp only [δ,e.apply_symm_apply]
    ext
    · simp only [Prod.fst_sum]
      norm_num only [sum_const,card_range,nsmul_eq_mul,mul_one]
      change (24 : ZMod 8)=0
      decide
    · simp only [Prod.snd_sum,Finset.sum_apply,Prod.snd_zero,Pi.zero_apply]
      exact hd0 _

lemma exists_good_cyclic_labels {I V : Type*} (p : I → ℕ) [∀i, Fact (p i).Prime]
    {D : ℕ} (e : ZMod D ≃+* (ZMod 8 × ∀i, ZMod (p i)))
    (ι : Fin 24 → V) (hι : Function.Injective ι) :
    ∃ s : V → ZMod D, ∀j : Fin 24,
      (e (s (ι (j+1))-s (ι j))).1=1 ∧
      ∀i, (e (s (ι (j+1))-s (ι j))).2 i≠0 ∧
        IsSquare ((e (s (ι (j+1))-s (ι j))).2 i) := by
  obtain ⟨δ,hδ,hδ0⟩ := exists_product_strict_steps p e
  obtain ⟨s,hs⟩ := exists_cyclic_labels ι hι δ hδ0
  exact ⟨s,fun j => by rw [hs j]; exact hδ j.val⟩

end SquareDifference

namespace SquareDifference

lemma tupleCycle_order : orderOf tupleCycle=24 := by
  change orderOf (finRotate 24)=24
  rw [(isCycle_finRotate_of_le (show 2≤24 by decide)).orderOf,
    support_finRotate_of_le (show 2≤24 by decide)]
  simp

lemma cycleVertex_fin_injective : Function.Injective (fun j : Fin 24 => cycleVertex j.val) := by
  intro i j hij
  apply Fin.ext
  have he := congrFun hij (⟨0,by decide⟩ : Fin tupleBlocks)
  change tupleCycle^i.val=tupleCycle^j.val at he
  exact pow_injOn_Iio_orderOf (by simp [tupleCycle_order])
    (by simp [tupleCycle_order]) he

lemma cycleVertex_fin_successor (j : Fin 24) :
    cycleVertex (j+1).val=cycleVertex (j.val+1) := by
  by_cases hj : j.val<23
  · congr 1
    rw [Fin.val_add]
    norm_num only [Fin.val_one]
    exact Nat.mod_eq_of_lt (by omega)
  · have hj23 : j.val=23 := by omega
    have hv : (j+1).val=0 := by rw [Fin.val_add,hj23]; norm_num
    rw [hv,hj23]
    exact (cycleVertex_period 0).symm

lemma exists_good_tuple_residues {I : Type*} (p : I → ℕ) [∀i,Fact (p i).Prime]
    {D : ℕ} (e : ZMod D ≃+* (ZMod 8 × ∀i,ZMod (p i))) :
    ∃s : TupleVertex → ZMod D,∀j : Fin 24,
      (e (s (cycleVertex (j.val+1))-s (cycleVertex j.val))).1=1 ∧
      ∀i,(e (s (cycleVertex (j.val+1))-s (cycleVertex j.val))).2 i≠0 ∧
      IsSquare ((e (s (cycleVertex (j.val+1))-s (cycleVertex j.val))).2 i) := by
  obtain ⟨s,hs⟩ := exists_good_cyclic_labels p e _ cycleVertex_fin_injective
  refine ⟨s,fun j => ?_⟩
  simpa only [cycleVertex_fin_successor] using hs j

lemma uniform_event_positive {X : Type*} [Fintype X] [Nonempty X]
    (P : X → Prop) [DecidablePred P] (hP : ∃x,P x) :
    0<(𝔼 x,if P x then (1:ℝ) else 0) := by
  obtain ⟨x,hx⟩ := hP
  rw [expect_eq_sum_div_card]
  apply div_pos _ (by exact_mod_cast Fintype.card_pos)
  apply sum_pos' (fun _ _ => by positivity)
  exact ⟨x,mem_univ x,by rw [ite_eq_left hx]; norm_num⟩

end SquareDifference

end

end OAI



/- Adapted from OpenAI math, Apache-2.0, revision 231fff3d84657fd4e36282e32c099d048bbe6b68.
   Original module: OAI.Combinatorics.SquareDifference.BlockAverage. -/

namespace OAI

section

open Finset

open scoped BigOperators

namespace SquareDifference

open LiftTheory.SquareDifference

lemma cyclic_ascent_of_start_ne {β : Type*} [LinearOrder β] (f : ℕ → β)
    (hperiod : f 24=f 0) (hne : f 0≠f 1) : ∃k<24,f k<f (k+1) := by
  by_contra hn
  have hd : ∀k<24,f (k+1)≤f k := by
    intro k hk
    exact le_of_not_gt (fun h => hn ⟨k,hk,h⟩)
  have hbound : ∀k,k≤23 → f (k+1)≤f 1 := by
    intro k hk
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact (hd (k+1) (by omega)).trans (ih (by omega))
  have hf := hbound 23 (by omega)
  rw [hperiod] at hf
  exact hne (le_antisymm hf (hd 0 (by omega)))

lemma tuple_interval_ascent (a : TupleVertex → ℕ)
    (ha : a (cycleVertex 0)≠a (cycleVertex 1)) :
    ∃k<24,a (cycleVertex k)<a (cycleVertex (k+1)) := by
  apply cyclic_ascent_of_start_ne (fun k => a (cycleVertex k)) _ ha
  exact congrArg a (cycleVertex_period 0)

lemma cycleVertex_consecutive_ne (k : ℕ) : cycleVertex k≠cycleVertex (k+1) := by
  intro he
  have hpow : tupleCycle^k=tupleCycle^(k+1) := congrFun he (⟨0, by decide⟩ : Fin tupleBlocks)
  rw [pow_succ] at hpow
  exact tupleCycle_ne_one (mul_left_cancel (show tupleCycle^k*tupleCycle=tupleCycle^k*1 by simpa using hpow.symm))

lemma equal_choice_probability {V I : Type*} [Fintype V] [DecidableEq V]
    [Fintype I] [Nonempty I] [DecidableEq I] (u v : V) (huv : u≠v) :
    (𝔼 a : V → I,if a u=a v then (1:ℝ) else 0)=(Fintype.card I:ℝ)⁻¹ := by
  rw [expect_two_evals u v huv (fun x y => if x=y then (1:ℝ) else 0)]
  have he (x : I) : (𝔼 y : I,if x=y then (1:ℝ) else 0)=(Fintype.card I:ℝ)⁻¹ := by
    simp_rw [eq_comm]
    simp [expect_eq_sum_div_card]
  simp only [he,Fintype.expect_const]

lemma choice_average_bound {V I : Type*} [Fintype V] [DecidableEq V]
    [Fintype I] [Nonempty I] [DecidableEq I] (u v : V) (huv : u≠v)
    (F : (V → I) → ℝ) (B E : ℝ) (hE : 0≤E)
    (hb : ∀a,|F a|≤B) (hg : ∀a,a u≠a v → |F a|≤E) :
    |𝔼 a,F a|≤(Fintype.card I:ℝ)⁻¹*B+E := by
  apply (abs_expect_le _ _).trans
  calc
    _ ≤ 𝔼 a : V → I,((if a u=a v then (1:ℝ) else 0)*B+E) := by
      apply expect_le_expect
      intro a _
      by_cases ha : a u=a v
      · simp only [ha,ite_true,one_mul]
        exact (hb a).trans (le_add_of_nonneg_right hE)
      · simp only [ha,ite_false,zero_mul,zero_add]
        exact hg a ha
    _ = _ := by rw [expect_add_distrib,←expect_mul,Fintype.expect_const,equal_choice_probability u v huv]

lemma multilinearIntegral_scale_expect {V X I : Type*} [Fintype V] [DecidableEq V]
    [Fintype I] [Nonempty I] (Llaw : ((V → X) → ℝ) →ₗ[ℝ] ℝ)
    (f : V → I → X → ℝ) (c : ℝ) :
    multilinearIntegral Llaw (fun v x => c*(𝔼 i,f v i x))=
      c^(Fintype.card V)*(𝔼 a : V → I,multilinearIntegral Llaw (fun v => f v (a v))) := by
  unfold multilinearIntegral
  have he (z : V → X) : (∏v,c*(𝔼 i,f v i (z v)))=
      c^(Fintype.card V)*(𝔼 a : V → I,∏v,f v (a v) (z v)) := by
    rw [prod_mul_distrib,prod_const,card_univ]
    congr 1
    exact (expect_prod_pi (fun v i => f v i (z v))).symm
  simp_rw [he]
  rw [show (fun z : V → X => c^(Fintype.card V)*(𝔼 a : V → I,∏v,f v (a v) (z v)))=
    c^(Fintype.card V) • (fun z => 𝔼 a : V → I,∏v,f v (a v) (z v)) by rfl,
    map_smul,smul_eq_mul,linearMap_expect]

end SquareDifference

end

end OAI



/- Adapted from OpenAI math, Apache-2.0, revision 231fff3d84657fd4e36282e32c099d048bbe6b68.
   Original module: OAI.Combinatorics.SquareDifference.OrderedLow. -/

namespace OAI

section

open Finset

open scoped BigOperators

namespace SquareDifference

open LiftTheory.SquareDifference

lemma kernelAbsoluteConstant_nonneg : 0≤kernelAbsoluteConstant := by
  unfold kernelAbsoluteConstant
  positivity

section Low

variable {S J : Type*} [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J]
  (ps : S → ℕ) (p : J → ℕ) [∀i,Fact (ps i).Prime] [∀j,Fact (p j).Prime]

lemma tensorGood_pair_uniform (hinj : Function.Injective (extendedPrime ps p))
    (hp : ∀j,64≤p j) (hmass : ∀j,tupleMassThreshold≤(p j:ℝ))
    (a : TupleVertex → ℕ) (L N Q H T : ℕ) (hN : 1≤N) (hH : 1≤H) (hT : 1≤T)
    (hHQ : H*T^(Fintype.card TupleVertex)≤Q)
    (hD : (smallModulus ps*(T^(Fintype.card TupleVertex)):ℝ)≤(N:ℝ)^((1:ℝ)/1000))
    (hHn : (H:ℝ)≤(N:ℝ)^((1:ℝ)/1000)) (hlarge : 8≤(N:ℝ)^((1:ℝ)/16))
    (hcover : ∀r : ℕ,r.Prime → r≤N → ∃i,extendedPrime ps p i=r)
    (A : Finset ℕ) (hA : A⊆range N) (hfree : NatSquareFree A)
    (s : TupleVertex → ZMod (smallModulus ps)) (k : ℕ)
    (hab : a (cycleVertex k)+L≤a (cycleVertex (k+1)))
    (hst : smallStrictPair ps (s (cycleVertex k)) (s (cycleVertex (k+1))))
    (R : ℝ)
    (hm : ∀v,(𝔼 x,intervalLift p (a v) L Q (smallResidueInput (smallModulus ps) A (s v)) x^2)≤R^2)
    (B : Finset J) (hB : (∏j∈B,p j)≤T^(Fintype.card (OtherVertices (cycleVertex k) (cycleVertex (k+1)))))
    (z : TupleVertex → ResidueSpace p) (hz : lawDensity (tensorLaw (fun j => tupleGoodLaw (p:=p j))) z≠0) :
    |tensorLaw (fun j => tupleGoodLaw (p:=p j)) (fun x =>
      intervalLift p (a (cycleVertex k)) L Q (smallResidueInput (smallModulus ps) A (s (cycleVertex k)))
        (freezeCoordinates B (z (cycleVertex k)) (x (cycleVertex k)))*
      intervalLift p (a (cycleVertex (k+1))) L Q (smallResidueInput (smallModulus ps) A (s (cycleVertex (k+1))))
        (freezeCoordinates B (z (cycleVertex (k+1))) (x (cycleVertex (k+1)))))|≤
      (T:ℝ)^(Fintype.card TupleVertex)*(H:ℝ)^(-(1:ℝ)/3)*
        (((N:ℝ)/L)^2*(smallModulus ps)*kernelAbsoluteConstant+R^2) := by
  have hc := otherVertices_card (cycleVertex k) (cycleVertex (k+1)) (cycleVertex_consecutive_ne k)
  have hq : (∏j∈B,p j)≤T^(Fintype.card TupleVertex) :=
    hB.trans (Nat.pow_le_pow_right hT (by omega))
  have hq' : (∏j∈B,p j:ℝ)≤(T:ℝ)^(Fintype.card TupleVertex) := by exact_mod_cast hq
  have hDB : (smallModulus ps*(∏j∈B,p j):ℝ)≤(N:ℝ)^((1:ℝ)/1000) := by
    exact_mod_cast (mul_le_mul_of_nonneg_left hq' (Nat.cast_nonneg (smallModulus ps))).trans hD
  have hsq := tensorGood_density_square p hmass k z hz
  have hb := actual_interval_pair ps p hinj hp hmass B _ _ L N Q H hN hH hab
    ((Nat.mul_le_mul_left H hq).trans hHQ) hDB hHn hlarge hcover A hA hfree
    _ _ hst _ _ (fun j _ => hsq j) R (hm _) (hm _) k
  apply hb.trans
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hq' (Real.rpow_nonneg (Nat.cast_nonneg H) _))
    (add_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) kernelAbsoluteConstant_nonneg) (sq_nonneg R))

lemma ordered_low_bound (hinj : Function.Injective (extendedPrime ps p))
    (hp : ∀j,64≤p j) (hmass : ∀j,tupleMassThreshold≤(p j:ℝ))
    (a : TupleVertex → ℕ) (L N Q H T : ℕ) (hN : 1≤N) (hH : 1≤H) (hT : 1≤T)
    (hHQ : H*T^(Fintype.card TupleVertex)≤Q)
    (hD : (smallModulus ps*(T^(Fintype.card TupleVertex)):ℝ)≤(N:ℝ)^((1:ℝ)/1000))
    (hHn : (H:ℝ)≤(N:ℝ)^((1:ℝ)/1000)) (hlarge : 8≤(N:ℝ)^((1:ℝ)/16))
    (hcover : ∀r : ℕ,r.Prime → r≤N → ∃i,extendedPrime ps p i=r)
    (A : Finset ℕ) (hA : A⊆range N) (hfree : NatSquareFree A)
    (s : TupleVertex → ZMod (smallModulus ps)) (k : ℕ)
    (hab : a (cycleVertex k)+L≤a (cycleVertex (k+1)))
    (hst : smallStrictPair ps (s (cycleVertex k)) (s (cycleVertex (k+1))))
    (R : ℝ)
    (hm : ∀v,(𝔼 x,intervalLift p (a v) L Q (smallResidueInput (smallModulus ps) A (s v)) x^2)≤R^2) :
    |multilinearIntegral (tensorLaw (fun j => tupleGoodLaw (p:=p j)))
      (retainedIntervalLift p a L Q T {cycleVertex k,cycleVertex (k+1)}
        (fun v => smallResidueInput (smallModulus ps) A (s v)))|≤
      ((smallModulus ps:ℝ)*(T:ℝ)^2)^(Fintype.card (OtherVertices (cycleVertex k) (cycleVertex (k+1))))*
      ((T:ℝ)^(Fintype.card TupleVertex)*(H:ℝ)^(-(1:ℝ)/3)*
        (((N:ℝ)/L)^2*(smallModulus ps)*kernelAbsoluteConstant+R^2)) := by
  have hinjp : Function.Injective p := fun x y h => Sum.inr_injective (hinj h)
  have he : 0≤(T:ℝ)^(Fintype.card TupleVertex)*(H:ℝ)^(-(1:ℝ)/3)*
      (((N:ℝ)/L)^2*(smallModulus ps)*kernelAbsoluteConstant+R^2) := by
    exact mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      (add_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) kernelAbsoluteConstant_nonneg) (sq_nonneg R))
  have hb := interval_low_product_bound p hinjp (fun j => tupleGoodLaw (p:=p j))
    (fun _ => tupleGoodLaw_nonneg) (fun j => tupleGoodLaw_probability (hmass j))
    (cycleVertex k) (cycleVertex (k+1)) (cycleVertex_consecutive_ne k) a L
    (fun v => smallResidueInput (smallModulus ps) A (s v)) (smallModulus ps) (Nat.cast_nonneg _)
    (fun _ n => smallResidueInput_bound _ _ _ n) T _ (filteredFamily_card p hinjp Q T)
    (fun U hU => (mem_filter.mp hU).2) _ _ _ he
    (tensorGood_pair_uniform ps p hinj hp hmass a L N Q H T hN hH hT hHQ hD hHn hlarge hcover A hA hfree s k hab hst R hm)
  convert hb using 1
  congr 2
  funext w
  exact retainedInterval_pair p a L Q T _ _ (cycleVertex_consecutive_ne k) _ w

end Low

end SquareDifference

end

end OAI



/- Adapted from OpenAI math, Apache-2.0, revision 231fff3d84657fd4e36282e32c099d048bbe6b68.
   Original module: OAI.Combinatorics.SquareDifference.IntervalCrude. -/

namespace OAI

section

open Finset

open scoped BigOperators

namespace SquareDifference

open LiftTheory.SquareDifference

lemma pow_le_one_add_pow {x : ℝ} (hx : 0≤x) {m n : ℕ} (hmn : m≤n) :
    x^m≤1+x^n := by
  by_cases h : x≤1
  · exact (pow_le_one₀ hx h).trans (le_add_of_nonneg_right (pow_nonneg hx _))
  · exact (pow_le_pow_right₀ (le_of_not_ge h) hmn).trans (le_add_of_nonneg_left zero_le_one)

lemma uniform_multilinear_crude {V X : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] [Fintype X] [Nonempty X]
    (Llaw : ((V → X) → ℝ) →ₗ[ℝ] ℝ) (hpos : ∀F,(∀z,0≤F z) → 0≤Llaw F)
    (hmar : ∀(v : V) (g : X → ℝ),Llaw (fun z => g (z v))=𝔼 x,g x)
    (F : V → X → ℝ) (R : ℝ) (hR : 1≤R)
    (hm : ∀v r,r+1=Fintype.card V → (𝔼 x,F v x^(2*r))≤R^(2*r)) :
    |multilinearIntegral Llaw F|≤2*R^(2*Fintype.card V) := by
  apply positiveLaw_product_bound Llaw hpos (fun v z => F v (z v)) _
  intro v
  rw [hmar v (fun x => |F v x|^(Fintype.card V))]
  have hd : 2≤Fintype.card V := Fintype.one_lt_card
  have hn : Fintype.card V≤2*(Fintype.card V-1) := by omega
  have hpow : R^(2*(Fintype.card V-1))≤R^(2*Fintype.card V) :=
    pow_le_pow_right₀ hR (by omega)
  calc
    _ ≤ 𝔼 x : X,(1+|F v x|^(2*(Fintype.card V-1))) :=
      expect_le_expect (fun x _ => pow_le_one_add_pow (abs_nonneg _) hn)
    _ = 1+(𝔼 x : X,F v x^(2*(Fintype.card V-1))) := by
      rw [expect_add_distrib,Fintype.expect_const]
      simp only [(even_two_mul _).pow_abs]
    _ ≤ 1+R^(2*(Fintype.card V-1)) := add_le_add le_rfl (hm v (Fintype.card V-1) (by omega))
    _ ≤ _ := by have hp : 1≤R^(2*Fintype.card V) := one_le_pow₀ hR; linarith

lemma interval_multilinear_crude {J : Type*} [Fintype J] [DecidableEq J]
    (p : J → ℕ) [∀j,Fact (p j).Prime]
    (hp : ∀j,max tupleMassThreshold tupleConditionalThreshold≤(p j:ℝ))
    (a : TupleVertex → ℕ) (L Q : ℕ) (f : TupleVertex → ℕ → ℝ) (R : ℝ) (hR : 1≤R)
    (hm : ∀v s,s⊆liftSupportFamily p Q → ∀r,r=1 ∨ r+1=Fintype.card TupleVertex →
      (𝔼 x,(∑U∈s,intervalPiece p (a v) L (f v) U x)^(2*r))≤R^(2*r)) :
    |multilinearIntegral (tensorLaw (fun j => tupleGoodLaw (p:=p j)))
      (fun v => intervalLift p (a v) L Q (f v))|≤2*R^(2*Fintype.card TupleVertex) := by
  exact uniform_multilinear_crude _ (tensorLaw_nonneg _ (fun _ => tupleGoodLaw_nonneg))
    (tensorGood_uniform_marginal p hp) _ R hR (interval_full_moment p a L Q f R hm)

end SquareDifference

end

end OAI



/- Adapted from OpenAI math, Apache-2.0, revision 231fff3d84657fd4e36282e32c099d048bbe6b68.
   Original module: OAI.Combinatorics.SquareDifference.PowerParameters. -/

namespace OAI

section

open Finset Filter

open scoped Topology

namespace SquareDifference

noncomputable def sourceBeta : ℝ := 1/100000

noncomputable def sourceGamma : ℝ := 1/64

noncomputable def sourceTau (d : ℕ) : ℝ := sourceBeta*sourceGamma/(1000*((d:ℝ)+1))

noncomputable def sourceSigma (d : ℕ) : ℝ := sourceGamma*sourceTau d/4

noncomputable def sourceLoss (d : ℕ) : ℝ := sourceGamma*sourceTau d/(100*((d:ℝ)+1))

noncomputable def powerCutoff (N : ℕ) (a : ℝ) : ℕ := ⌊(N:ℝ)^a⌋₊

noncomputable def childLength (N D : ℕ) : ℕ := ⌈(N:ℝ)/(D:ℝ)^2⌉₊

lemma sourceBeta_pos : 0<sourceBeta := by norm_num [sourceBeta]

lemma sourceBeta_le : sourceBeta≤1 := by norm_num [sourceBeta]

lemma sourceGamma_pos : 0<sourceGamma := by norm_num [sourceGamma]

lemma sourceTau_pos (d : ℕ) : 0<sourceTau d := by
  unfold sourceTau
  exact div_pos (mul_pos sourceBeta_pos sourceGamma_pos) (by positivity)

lemma sourceTau_le (d : ℕ) : sourceTau d≤ sourceBeta*sourceGamma/1000 := by
  unfold sourceTau
  apply div_le_div_of_nonneg_left (mul_nonneg sourceBeta_pos.le sourceGamma_pos.le) (by norm_num)
  nlinarith [Nat.cast_nonneg (α:=ℝ) d]

lemma sourceTau_lt_quarter (d : ℕ) : sourceTau d<1/4 :=
  (sourceTau_le d).trans_lt (by norm_num [sourceBeta,sourceGamma])

lemma sourceSigma_pos (d : ℕ) : 0<sourceSigma d := by
  unfold sourceSigma; exact div_pos (mul_pos sourceGamma_pos (sourceTau_pos d)) (by norm_num)

lemma sourceLoss_pos (d : ℕ) : 0<sourceLoss d := by
  unfold sourceLoss; exact div_pos (mul_pos sourceGamma_pos (sourceTau_pos d)) (by positivity)

lemma source_exponent_gap (d : ℕ) :
    sourceTau d+(d:ℝ)*sourceLoss d+sourceSigma d<sourceBeta*sourceGamma/2 := by
  have ht := sourceTau_pos d
  have hd : 0≤(d:ℝ) := Nat.cast_nonneg _
  have hden : 0<100*((d:ℝ)+1) := by positivity
  have hl : (d:ℝ)*sourceLoss d≤ sourceTau d/100 := by
    unfold sourceLoss
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<100)).mpr
    rw [show (d:ℝ)*(sourceGamma*sourceTau d/(100*((d:ℝ)+1)))*100=
        sourceGamma*sourceTau d*((d:ℝ)/((d:ℝ)+1)) by field_simp]
    have hf : (d:ℝ)/((d:ℝ)+1)≤1 := (div_le_one (by positivity)).mpr (by linarith)
    calc
      _ ≤ sourceGamma*sourceTau d := by
        exact mul_le_of_le_one_right (mul_nonneg sourceGamma_pos.le ht.le) hf
      _ ≤ sourceTau d := by unfold sourceGamma; linarith
  have hs : sourceSigma d≤ sourceTau d/4 := by unfold sourceSigma sourceGamma; linarith
  have hb := sourceTau_le d
  have hp : 0<sourceBeta*sourceGamma := mul_pos sourceBeta_pos sourceGamma_pos
  linarith

lemma eventually_rpow_dominate (C a b : ℝ) (hab : a<b) :
    ∀ᶠ N : ℕ in atTop,C*(N:ℝ)^a≤(N:ℝ)^b := by
  have h := ((tendsto_rpow_atTop (sub_pos.mpr hab)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop C
  filter_upwards [h,eventually_ge_atTop 1] with N hN hN1
  have hN0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  calc
    _ ≤ (N:ℝ)^(b-a)*(N:ℝ)^a := mul_le_mul_of_nonneg_right hN (by positivity)
    _ = _ := by rw [←Real.rpow_add hN0]; congr 1; ring

lemma powerCutoff_le (N : ℕ) (a : ℝ) : (powerCutoff N a:ℝ)≤(N:ℝ)^a :=
  Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)

lemma powerCutoff_mono (N L : ℕ) (a b : ℝ) (h : (N:ℝ)^a≤(L:ℝ)^b) :
    powerCutoff N a≤powerCutoff L b := Nat.floor_mono h

lemma powerCutoff_pos (N : ℕ) (hN : 1≤N) (a : ℝ) (ha : 0≤a) : 0<powerCutoff N a := by
  exact Nat.floor_pos.mpr (Real.one_le_rpow (by exact_mod_cast hN) ha)

lemma powerCutoff_le_self (N : ℕ) (hN : 1≤N) (a : ℝ) (ha : a≤1) : powerCutoff N a≤N := by
  have hh := (powerCutoff_le N a).trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) ha)
  rw [Real.rpow_one] at hh
  exact_mod_cast hh

lemma powerCutoff_lower (N : ℕ) (a : ℝ) (h : 2≤(N:ℝ)^a) :
    (N:ℝ)^a/2≤(powerCutoff N a:ℝ) := by
  have hf := Nat.lt_floor_add_one ((N:ℝ)^a)
  change (N:ℝ)^a<(powerCutoff N a:ℝ)+1 at hf
  linarith

lemma childLength_pos (N D : ℕ) (hN : 0<N) (hD : 0<D) : 0<childLength N D := by
  apply Nat.ceil_pos.mpr
  exact div_pos (by exact_mod_cast hN) (pow_pos (by exact_mod_cast hD) _)

lemma childLength_lower (N D : ℕ) : (N:ℝ)/(D:ℝ)^2≤(childLength N D:ℝ) := Nat.le_ceil _

lemma childLength_cover (N D : ℕ) (hD : 0<D) : N≤D^2*childLength N D := by
  have h := (div_le_iff₀ (pow_pos (show (0:ℝ)<D by exact_mod_cast hD) 2)).mp (childLength_lower N D)
  have hh : (N:ℝ)≤(D:ℝ)^2*(childLength N D:ℝ) := by simpa only [mul_comm] using h
  exact_mod_cast hh

lemma childLength_lt (N D : ℕ) (hN : 2≤N) (hD : 2≤D) : childLength N D<N := by
  have h0 : 0≤(N:ℝ)/(D:ℝ)^2 := by positivity
  have h := Nat.ceil_lt_add_one h0
  have hD4 : (4:ℝ)≤(D:ℝ)^2 := by
    have hd : (2:ℝ)≤D := by exact_mod_cast hD
    nlinarith
  have hd := div_le_div_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) N) (by norm_num : (0:ℝ)<4) hD4
  have hn : (2:ℝ)≤N := by exact_mod_cast hN
  have hh : (childLength N D:ℝ)<N := by dsimp only [childLength]; linarith
  exact_mod_cast hh

lemma childLength_factor (N D : ℕ) (hN : 0<N) (hD : 0<D) :
    1≤(D:ℝ)^2*(childLength N D:ℝ)/N ∧
      (D:ℝ)^2*(childLength N D:ℝ)/N<1+(D:ℝ)^2/N := by
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have hd : (0:ℝ)<(D:ℝ)^2 := pow_pos (by exact_mod_cast hD) _
  constructor
  · apply (le_div_iff₀ hn).mpr
    simpa only [one_mul] using (show (N:ℝ)≤(D:ℝ)^2*(childLength N D:ℝ) by exact_mod_cast childLength_cover N D hD)
  · have hh := mul_lt_mul_of_pos_left (Nat.ceil_lt_add_one (show 0≤(N:ℝ)/(D:ℝ)^2 by positivity)) hd
    change (D:ℝ)^2*(childLength N D:ℝ)<(D:ℝ)^2*((N:ℝ)/(D:ℝ)^2+1) at hh
    apply (div_lt_iff₀ hn).mpr
    convert hh using 1; field_simp

end SquareDifference

end

end OAI



/- Adapted from OpenAI math, Apache-2.0, revision 231fff3d84657fd4e36282e32c099d048bbe6b68.
   Original module: OAI.Combinatorics.SquareDifference.TransferParameters. -/

namespace OAI

section

open Finset Filter

open scoped Topology

namespace SquareDifference

lemma sourceTau_lt_halfBeta (d : ℕ) : sourceTau d < sourceBeta/2 :=
  (sourceTau_le d).trans_lt (by norm_num [sourceBeta,sourceGamma])

lemma eventual_cutoff_size (a : ℝ) (ha : 0<a) (ha5 : 5*a<1) :
    ∀ᶠ N : ℕ in atTop,LiftSizeConditions N (powerCutoff N a) := by
  have hh := eventually_rpow_dominate 2 a 1 (by linarith)
  filter_upwards [hh,eventually_ge_atTop 1] with N hN hN1
  refine ⟨by omega,powerCutoff_pos N hN1 a ha.le,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left (powerCutoff_le N a) (by norm_num)).trans (by simpa only [Real.rpow_one] using hN)
  · calc
      (powerCutoff N a:ℝ)^5 ≤ ((N:ℝ)^a)^5 := pow_le_pow_left₀ (Nat.cast_nonneg _) (powerCutoff_le N a) _
      _ = (N:ℝ)^(5*a) := by rw [←Real.rpow_mul_natCast (Nat.cast_nonneg _)]; congr 1; ring
      _ ≤ N := by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) ha5.le

lemma childLength_sqrt_lower (d M N q : ℕ) (hN : 1≤N)
    (hq : (q:ℝ)≤(N:ℝ)^(sourceTau d)) (hD : 0<M*q)
    (hscale : (M:ℝ)^2*(N:ℝ)^(2*sourceTau d+(1:ℝ)/2)≤N) :
    (N:ℝ)^((1:ℝ)/2)≤(childLength N (M*q):ℝ) := by
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hd : (0:ℝ)<(M*q:ℕ) := by exact_mod_cast hD
  apply le_trans _ (childLength_lower N (M*q))
  apply (le_div_iff₀ (pow_pos hd 2)).mpr
  calc
    _ = (M:ℝ)^2*(q:ℝ)^2*(N:ℝ)^((1:ℝ)/2) := by push_cast; ring
    _ ≤ (M:ℝ)^2*((N:ℝ)^(sourceTau d))^2*(N:ℝ)^((1:ℝ)/2) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hq _) (sq_nonneg _)) (by positivity)
    _ = (M:ℝ)^2*(N:ℝ)^(2*sourceTau d+(1:ℝ)/2) := by
      rw [←Real.rpow_mul_natCast hn.le, mul_assoc,←Real.rpow_add hn]
      congr 2; ring
    _ ≤ N := hscale

lemma child_power_cutoff (N L : ℕ) (h : (N:ℝ)^((1:ℝ)/2)≤(L:ℝ)) :
    powerCutoff N (sourceBeta/2)≤powerCutoff L sourceBeta := by
  apply powerCutoff_mono
  calc
    _ = ((N:ℝ)^((1:ℝ)/2))^sourceBeta := by rw [←Real.rpow_mul (Nat.cast_nonneg _)]; congr 1; ring
    _ ≤ _ := Real.rpow_le_rpow (by positivity) h sourceBeta_pos.le

lemma cutoff_product_le (d N q : ℕ) (hq : (q:ℝ)≤(N:ℝ)^(sourceTau d))
    (hN : 1≤N) (hlower : 2≤(N:ℝ)^sourceBeta)
    (hscale : 2*(N:ℝ)^(sourceBeta/2+sourceTau d)≤(N:ℝ)^sourceBeta) :
    powerCutoff N (sourceBeta/2)*q≤powerCutoff N sourceBeta := by
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hh : (powerCutoff N (sourceBeta/2):ℝ)*(q:ℝ)≤(powerCutoff N sourceBeta:ℝ) := by
    calc
      _ ≤ (N:ℝ)^(sourceBeta/2)*(N:ℝ)^(sourceTau d) :=
        mul_le_mul (powerCutoff_le N _) hq (Nat.cast_nonneg _) (by positivity)
      _ = (N:ℝ)^(sourceBeta/2+sourceTau d) := (Real.rpow_add hn _ _).symm
      _ ≤ (N:ℝ)^sourceBeta/2 := by linarith
      _ ≤ _ := powerCutoff_lower N sourceBeta hlower
  exact_mod_cast hh

lemma eventual_transfer_scales (d M : ℕ) (hM : 2≤M) :
    ∀ᶠ N : ℕ in atTop,∀q : ℕ,0<q → (q:ℝ)≤(N:ℝ)^(sourceTau d) →
      let L := childLength N (M*q)
      let Q := powerCutoff N sourceBeta
      let H := powerCutoff N (sourceBeta/2)
      let Qc := powerCutoff L sourceBeta
      0<L ∧ L<N ∧ (N:ℝ)^((1:ℝ)/2)≤L ∧
        LiftSizeConditions N Q ∧ LiftSizeConditions L Qc ∧ Q≤N ∧ Qc≤N ∧
        0<H ∧ H*q≤Q ∧ H≤Qc ∧ N≤(M*q)^2*L ∧
        1≤((M*q:ℕ):ℝ)^2*L/N ∧ ((M*q:ℕ):ℝ)^2*L/N≤2 := by
  have hsz := eventual_cutoff_size sourceBeta sourceBeta_pos (by norm_num [sourceBeta])
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp hsz
  have hs := eventually_rpow_dominate ((M:ℝ)^2) (2*sourceTau d+(1:ℝ)/2) 1 (by have := sourceTau_lt_quarter d; linarith)
  have hcut := eventually_rpow_dominate 2 (sourceBeta/2+sourceTau d) sourceBeta (by have := sourceTau_lt_halfBeta d; linarith)
  have hl := ((tendsto_rpow_atTop sourceBeta_pos).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2
  have hchild := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop N₀
  have hfactor := eventually_rpow_dominate ((M:ℝ)^2) (2*sourceTau d) 1 (by have := sourceTau_lt_quarter d; linarith)
  filter_upwards [hs,hcut,hl,hchild,hfactor,hsz,eventually_ge_atTop 2] with N hs hcut hl hchild hfac hsz hN
  intro q hq hq'
  dsimp only
  have hd : 2≤M*q := (by simpa only [mul_one] using Nat.mul_le_mul hM (show 1≤q by omega))
  have hn : 0<N := by omega
  have hhalf := childLength_sqrt_lower d M N q (by omega) hq' (by omega) (by simpa only [Real.rpow_one] using hs)
  have hL0 := childLength_pos N (M*q) hn (by omega)
  have hLle := childLength_lt N (M*q) hN hd
  have hLc : N₀≤childLength N (M*q) := by exact_mod_cast hchild.trans hhalf
  have hF := childLength_factor N (M*q) hn (by omega)
  refine ⟨hL0,hLle,hhalf,hsz,hN₀ _ hLc,
    powerCutoff_le_self N (by omega) _ sourceBeta_le,
    (powerCutoff_le_self _ (by omega) _ sourceBeta_le).trans hLle.le,
    powerCutoff_pos N (by omega) _ (by have := sourceBeta_pos; linarith),
    cutoff_product_le d N q hq' (by omega) hl hcut,child_power_cutoff N _ hhalf,
    childLength_cover N (M*q) (by omega),hF.1,?_⟩
  have hnorm : ((M*q:ℕ):ℝ)^2≤N := by
    calc
      _ = (M:ℝ)^2*(q:ℝ)^2 := by push_cast; ring
      _ ≤ (M:ℝ)^2*((N:ℝ)^(sourceTau d))^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hq' _) (sq_nonneg _)
      _ = (M:ℝ)^2*(N:ℝ)^(2*sourceTau d) := by
        rw [←Real.rpow_mul_natCast (Nat.cast_nonneg _)]; congr 2; ring
      _ ≤ N := by simpa only [Real.rpow_one] using hfac
  have hr : ((M*q:ℕ):ℝ)^2/N≤1 := (div_le_one (by exact_mod_cast hn)).mpr hnorm
  linarith [hF.2]

end SquareDifference

end

end OAI



/- Adapted from OpenAI math, Apache-2.0, revision 231fff3d84657fd4e36282e32c099d048bbe6b68.
   Original module: OAI.Combinatorics.SquareDifference.TransferRates. -/

namespace OAI

section

open Finset Filter

open scoped Topology

namespace SquareDifference

lemma source_exponent_gap_third (d : ℕ) :
    sourceTau d+(d:ℝ)*sourceLoss d+sourceSigma d<sourceBeta*sourceGamma/3 := by
  have ht := sourceTau_pos d
  have hd : 0≤(d:ℝ) := Nat.cast_nonneg _
  have hl : (d:ℝ)*sourceLoss d≤ sourceTau d/100 := by
    unfold sourceLoss
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<100)).mpr
    rw [show (d:ℝ)*(sourceGamma*sourceTau d/(100*((d:ℝ)+1)))*100=
        sourceGamma*sourceTau d*((d:ℝ)/((d:ℝ)+1)) by field_simp]
    have hf : (d:ℝ)/((d:ℝ)+1)≤1 := (div_le_one (by positivity)).mpr (by linarith)
    calc
      _ ≤ sourceGamma*sourceTau d := mul_le_of_le_one_right (mul_nonneg sourceGamma_pos.le ht.le) hf
      _ ≤ sourceTau d := by unfold sourceGamma; linarith
  have hs : sourceSigma d≤ sourceTau d/4 := by unfold sourceSigma sourceGamma; linarith
  have hb := sourceTau_le d
  have hp : 0<sourceBeta*sourceGamma := mul_pos sourceBeta_pos sourceGamma_pos
  linarith

lemma eventual_cutoff_rpow_lower (a b : ℝ) (hb : 0<b) (hba : b<a) :
    ∀ᶠ N : ℕ in atTop,(N:ℝ)^b≤(powerCutoff N a:ℝ) := by
  have ha : 0<a := hb.trans hba
  have hh := eventually_rpow_dominate 2 b a hba
  have htwo := ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2
  filter_upwards [hh,htwo] with N hh htwo
  exact (by linarith : (N:ℝ)^b≤(N:ℝ)^a/2).trans (powerCutoff_lower N a htwo)

lemma transfer_error_bound (d M N H q : ℕ) (C l : ℝ) (hN : 1≤N) (hC : 0≤C)
    (hl : 0≤l) (hl2 : l≤2)
    (hH : (N:ℝ)^(sourceBeta/3)≤(H:ℝ)) (hq : (q:ℝ)≤(N:ℝ)^(sourceTau d)) :
    (d:ℝ)*(H:ℝ)^(-sourceGamma)*(C*(N:ℝ)^(sourceLoss d))^d*
      (l^d+(q:ℝ)*(M:ℝ)^d)≤
      ((d:ℝ)*C^d*((2:ℝ)^d+(M:ℝ)^d))*(N:ℝ)^(-sourceSigma d) := by
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hnp : (1:ℝ)≤N := by exact_mod_cast hN
  have hg : (H:ℝ)^(-sourceGamma)≤(N:ℝ)^(-(sourceBeta*sourceGamma/3)) := by
    calc
      _ ≤ ((N:ℝ)^(sourceBeta/3))^(-sourceGamma) :=
        Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hn _) hH (neg_nonpos.mpr sourceGamma_pos.le)
      _ = _ := by rw [←Real.rpow_mul hn.le]; congr 1; ring
  have hlq : l^d+(q:ℝ)*(M:ℝ)^d≤((2:ℝ)^d+(M:ℝ)^d)*(N:ℝ)^(sourceTau d) := by
    have ht : 1≤(N:ℝ)^(sourceTau d) := Real.one_le_rpow hnp (sourceTau_pos d).le
    calc
      _ ≤ (2:ℝ)^d+(N:ℝ)^(sourceTau d)*(M:ℝ)^d :=
        by exact add_le_add (pow_le_pow_left₀ hl hl2 _) (mul_le_mul_of_nonneg_right hq (by positivity))
      _ ≤ _ := by nlinarith [pow_nonneg (by norm_num : (0:ℝ)≤2) d]
  calc
    _ ≤ (d:ℝ)*(N:ℝ)^(-(sourceBeta*sourceGamma/3))*(C*(N:ℝ)^(sourceLoss d))^d*
        (((2:ℝ)^d+(M:ℝ)^d)*(N:ℝ)^(sourceTau d)) := by
      apply mul_le_mul _ hlq (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg _)) (by positivity)
    _ = ((d:ℝ)*C^d*((2:ℝ)^d+(M:ℝ)^d))*
        (N:ℝ)^(-(sourceBeta*sourceGamma/3)+sourceLoss d*d+sourceTau d) := by
      rw [mul_pow,←Real.rpow_mul_natCast hn.le]
      rw [Real.rpow_add hn,Real.rpow_add hn]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.rpow_le_rpow_of_exponent_le hnp
      have := source_exponent_gap_third d
      nlinarith

noncomputable def transferFactor (d M N : ℕ) : ℝ :=
  (1+(M:ℝ)^2*(N:ℝ)^(2*sourceTau d-1))^d

lemma transferFactor_nonneg (d M N : ℕ) : 0≤transferFactor d M N := by unfold transferFactor; positivity

lemma transferFactor_limit (d M : ℕ) : Tendsto (fun N : ℕ => transferFactor d M N) atTop (𝓝 1) := by
  have ht : 0<1-2*sourceTau d := by have := sourceTau_lt_quarter d; linarith
  have hh := (tendsto_rpow_neg_atTop ht).comp tendsto_natCast_atTop_atTop
  have he : -(1-2*sourceTau d)=2*sourceTau d-1 := by ring
  have hh' : Tendsto (fun N : ℕ => (N:ℝ)^(2*sourceTau d-1)) atTop (𝓝 0) := by
    simpa only [he,Function.comp_def] using hh
  have h : Tendsto (fun N : ℕ => (1+(M:ℝ)^2*(N:ℝ)^(2*sourceTau d-1))^d) atTop (𝓝 ((1+(M:ℝ)^2*0)^d)) :=
    (tendsto_const_nhds.add (tendsto_const_nhds.mul hh')).pow d
  simpa only [mul_zero,add_zero,one_pow,transferFactor] using h

lemma child_factor_le (d M N q : ℕ) (hN : 0<N) (hD : 0<M*q)
    (hq : (q:ℝ)≤(N:ℝ)^(sourceTau d)) :
    (((M*q:ℕ):ℝ)^2*(childLength N (M*q):ℝ)/N)^d≤transferFactor d M N := by
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  apply pow_le_pow_left₀ (by positivity)
  have hh := (childLength_factor N (M*q) hN hD).2.le
  apply hh.trans
  apply add_le_add_right
  calc
    ((M*q:ℕ):ℝ)^2/(N:ℝ) ≤ ((M:ℝ)^2*((N:ℝ)^(sourceTau d))^2)/N := by
      apply div_le_div_of_nonneg_right _ hn.le
      push_cast
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hq _) (sq_nonneg _)
    _ = (M:ℝ)^2*(N:ℝ)^(2*sourceTau d-1) := by
      rw [←Real.rpow_mul_natCast hn.le,Real.rpow_sub hn,Real.rpow_one]
      ring_nf

end SquareDifference

end

end OAI



/- Adapted from OpenAI math, Apache-2.0, revision 231fff3d84657fd4e36282e32c099d048bbe6b68.
   Original module: OAI.Combinatorics.SquareDifference.IntervalTransfer. -/

namespace OAI

section

open Finset Filter

open scoped Topology

namespace SquareDifference

open LiftTheory.SquareDifference

lemma source_actual_fiber_transfer (M : ℕ) [NeZero M] (hM2 : 2≤M) :
    ∃C : ℝ,0<C ∧ ∀ᶠ N : ℕ in atTop,
      ∀{J : Type} [Fintype J] [DecidableEq J] (p : J → ℕ) [∀j,Fact (p j).Prime],
      Function.Injective p → (∀j,tupleConditionalThreshold≤(p j:ℝ)) →
      (∀j,tupleReflectionThreshold≤(p j:ℝ)) → (∀j,M.Coprime (p j)) →
      ∀(B : Finset J),(∏j∈B,p j:ℝ)≤(N:ℝ)^(sourceTau (Fintype.card TupleVertex)) →
      ∀(s : ZMod M) (z : ResidueSpace p) (A : Finset ℕ),A⊆range N → NatSquareFree A →
      ∀K : ℝ,0≤K →
      (∀A' : Finset ℕ,A'⊆range (childLength N (M*(∏j∈B,p j))) → NatSquareFree A' →
        setFunctional p (childLength N (M*(∏j∈B,p j)))
          (powerCutoff (childLength N (M*(∏j∈B,p j))) sourceBeta) A'≤K) →
      diagonalIntegral (productTupleLaw p)
        (fun x => actualTruncatedLift p N (powerCutoff N sourceBeta)
          (smallResidueInput M A s) (freezeCoordinates B z x))≤
      transferFactor (Fintype.card TupleVertex) M N*K+C*(N:ℝ)^(-sourceSigma (Fintype.card TupleVertex)) := by
  let d := Fintype.card TupleVertex
  obtain ⟨C,hC,hb⟩ := uniform_actual_fiber_transfer (sourceLoss d) (sourceLoss_pos d)
  let E : ℝ := (d:ℝ)*C^d*((2:ℝ)^d+(M:ℝ)^d)
  refine ⟨E+1,by dsimp [E]; positivity,?_⟩
  have he := eventual_cutoff_rpow_lower (sourceBeta/2) (sourceBeta/3)
    (by have := sourceBeta_pos; linarith) (by have := sourceBeta_pos; linarith)
  filter_upwards [eventual_transfer_scales d M hM2,he,eventually_ge_atTop 1] with N hscale he hN
  intro J _ _ p _ hinj hcond href hM B hB s z A hA hfree K hK hchild
  let q := ∏j∈B,p j
  have hq : 0<q := prod_pos (fun j _ => (Fact.out : (p j).Prime).pos)
  have hq' : (q:ℝ)≤(N:ℝ)^(sourceTau d) := by exact_mod_cast hB
  obtain ⟨hL,hLN,hhalf,hsize,hsize',hQN,hQcN,hH,hHQ,hHQc,hcover,hl1,hl2⟩ := hscale q hq hq'
  have ht := hb p hinj hcond href M hM N (powerCutoff N sourceBeta)
    (powerCutoff N (sourceBeta/2)) (childLength N (M*q))
    (powerCutoff (childLength N (M*q)) sourceBeta) B s z hsize hsize' hQN hQcN
    hH hHQ hHQc hcover A hA hfree K hK hchild
  have herr := transfer_error_bound d M N (powerCutoff N (sourceBeta/2)) q C
    (((M*q:ℕ):ℝ)^2*(childLength N (M*q):ℝ)/N) hN hC.le (by positivity) hl2 he hq'
  have hfactor := child_factor_le d M N q (by omega) (Nat.mul_pos (by omega) hq) hq'
  have herr' := herr.trans (mul_le_mul_of_nonneg_right
    (show E≤E+1 from le_add_of_nonneg_right zero_le_one)
    (Real.rpow_nonneg (Nat.cast_nonneg N) (-sourceSigma d)))
  have hb' := add_le_add (mul_le_mul_of_nonneg_right hfactor hK) herr'
  apply ht.trans
  simpa only [d,E,sourceGamma,Nat.cast_prod,q,neg_div] using hb'

end SquareDifference

end

end OAI



/- Adapted from OpenAI math, Apache-2.0, revision 231fff3d84657fd4e36282e32c099d048bbe6b68.
   Original module: OAI.Combinatorics.SquareDifference.BlockParameters. -/

namespace OAI

section

open Finset Filter

open scoped Topology

namespace SquareDifference

noncomputable def blockLength (N K : ℕ) : ℕ := ⌈(N:ℝ)/K⌉₊

lemma blockLength_pos (N K : ℕ) (hN : 0<N) (hK : 0<K) : 0<blockLength N K :=
  Nat.ceil_pos.mpr (div_pos (by exact_mod_cast hN) (by exact_mod_cast hK))

lemma blockLength_cover (N K : ℕ) (hK : 0<K) : N≤K*blockLength N K := by
  have hk : (0:ℝ)<K := by exact_mod_cast hK
  have h := (div_le_iff₀ hk).mp (Nat.le_ceil ((N:ℝ)/K))
  change (N:ℝ)≤(blockLength N K:ℝ)*(K:ℝ) at h
  have h' : N≤blockLength N K*K := by exact_mod_cast h
  simpa only [mul_comm] using h'

lemma blockLength_factor (N K : ℕ) (hN : 0<N) (hK : 0<K) (hKN : K≤N) :
    (K:ℝ)*(blockLength N K:ℝ)/N≤2 ∧ (N:ℝ)/(blockLength N K:ℝ)≤K := by
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have hk : (0:ℝ)<K := by exact_mod_cast hK
  constructor
  · have hc := Nat.ceil_lt_add_one (show 0≤(N:ℝ)/K by positivity)
    change (blockLength N K:ℝ)<(N:ℝ)/K+1 at hc
    have hm := mul_lt_mul_of_pos_left hc hk
    have hK' : (K:ℝ)≤N := by exact_mod_cast hKN
    apply (div_le_iff₀ hn).mpr
    have he : (K:ℝ)*((N:ℝ)/K+1)=N+K := by field_simp
    rw [he] at hm
    linarith
  · apply (div_le_iff₀ (show (0:ℝ)<blockLength N K by exact_mod_cast blockLength_pos N K hN hK)).mpr
    exact_mod_cast blockLength_cover N K hK

lemma source_d_tau (d : ℕ) : (d:ℝ)*sourceTau d≤ sourceBeta*sourceGamma/1000 := by
  unfold sourceTau
  have hd : 0<(d:ℝ)+1 := by positivity
  have hf : (d:ℝ)/((d:ℝ)+1)≤1 := (div_le_one hd).mpr (by linarith)
  calc
    _ = sourceBeta*sourceGamma/1000*((d:ℝ)/((d:ℝ)+1)) := by field_simp
    _ ≤ _ := mul_le_of_le_one_right (by norm_num [sourceBeta,sourceGamma]) hf

lemma source_beta_d_tau_gap (d : ℕ) : sourceBeta/2+(d:ℝ)*sourceTau d<sourceBeta := by
  have hd := source_d_tau d
  norm_num [sourceBeta,sourceGamma] at *
  linarith

lemma blockLength_half_lower (d N : ℕ) (hN : 1≤N) :
    (N:ℝ)^((1:ℝ)/2)≤(blockLength N (powerCutoff N (sourceTau d)):ℝ) := by
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hk : (0:ℝ)<powerCutoff N (sourceTau d) := by exact_mod_cast powerCutoff_pos N hN _ (sourceTau_pos d).le
  apply le_trans _ (Nat.le_ceil _)
  apply (le_div_iff₀ hk).mpr
  calc
    _ ≤ (N:ℝ)^((1:ℝ)/2)*(N:ℝ)^(sourceTau d) :=
      mul_le_mul_of_nonneg_left (powerCutoff_le N _) (by positivity)
    _ = (N:ℝ)^((1:ℝ)/2+sourceTau d) := (Real.rpow_add hn _ _).symm
    _ ≤ N := by
      have h := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ)≤N by exact_mod_cast hN)
        (show (1:ℝ)/2+sourceTau d≤1 by have := sourceTau_lt_quarter d; linarith)
      simpa only [Real.rpow_one] using h

lemma eventual_block_scales (d M : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      let K := powerCutoff N (sourceTau d)
      let L := blockLength N K
      let Q := powerCutoff N sourceBeta
      let H := powerCutoff N (sourceBeta/2)
      1≤N ∧ 0<K ∧ 0<L ∧ N≤K*L ∧ (K:ℝ)*L/N≤2 ∧ (N:ℝ)/L≤K ∧
      LiftSizeConditions L Q ∧ Q≤N ∧ 0<H ∧ H*K^d≤Q ∧
      ((M:ℝ)*(K:ℝ)^d≤(N:ℝ)^((1:ℝ)/1000)) ∧ (H:ℝ)≤(N:ℝ)^((1:ℝ)/1000) ∧
      8≤(N:ℝ)^((1:ℝ)/16) ∧ (N:ℝ)^(sourceTau d/2)≤K ∧ (N:ℝ)^(sourceBeta/3)≤H := by
  have hsize := eventually_rpow_dominate 2 sourceBeta ((1:ℝ)/2) (by norm_num [sourceBeta])
  have hprod := eventually_rpow_dominate 2 (sourceBeta/2+(d:ℝ)*sourceTau d) sourceBeta (source_beta_d_tau_gap d)
  have hQ := ((tendsto_rpow_atTop sourceBeta_pos).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2
  have hD := eventually_rpow_dominate M ((d:ℝ)*sourceTau d) ((1:ℝ)/1000) (by
    apply (source_d_tau d).trans_lt
    norm_num [sourceBeta,sourceGamma])
  have hlarge := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/16)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 8
  have hK := eventual_cutoff_rpow_lower (sourceTau d) (sourceTau d/2) (by have := sourceTau_pos d; linarith) (by have := sourceTau_pos d; linarith)
  have hH := eventual_cutoff_rpow_lower (sourceBeta/2) (sourceBeta/3) (by have := sourceBeta_pos; linarith) (by have := sourceBeta_pos; linarith)
  filter_upwards [hsize,hprod,hQ,hD,hlarge,hK,hH,eventually_ge_atTop 1] with N hsize hprod hQ hD hlarge hK hH hN
  dsimp only
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hk := powerCutoff_pos N hN (sourceTau d) (sourceTau_pos d).le
  have hl := blockLength_pos N _ (by omega) hk
  have hKN := powerCutoff_le_self N hN (sourceTau d) (by have := sourceTau_lt_quarter d; linarith)
  have hfac := blockLength_factor N _ (by omega) hk hKN
  have hhalf := blockLength_half_lower d N hN
  have hpow : (powerCutoff N (sourceTau d):ℝ)^d≤(N:ℝ)^((d:ℝ)*sourceTau d) := by
    calc
      _ ≤ ((N:ℝ)^(sourceTau d))^d := pow_le_pow_left₀ (Nat.cast_nonneg _) (powerCutoff_le N _) _
      _ = _ := by rw [←Real.rpow_mul_natCast hn.le]; congr 1; ring
  refine ⟨hN,hk,hl,blockLength_cover N _ hk,hfac.1,hfac.2,
    ⟨hl,powerCutoff_pos N hN sourceBeta sourceBeta_pos.le,?_,?_⟩,
    powerCutoff_le_self N hN sourceBeta sourceBeta_le,
    powerCutoff_pos N hN _ (by have := sourceBeta_pos; linarith),?_,?_,?_,hlarge,hK,hH⟩
  · exact ((mul_le_mul_of_nonneg_left (powerCutoff_le N sourceBeta) (by norm_num)).trans hsize).trans hhalf
  · apply le_trans _ hhalf
    calc
      _ ≤ ((N:ℝ)^sourceBeta)^5 := pow_le_pow_left₀ (Nat.cast_nonneg _) (powerCutoff_le N _) _
      _ = (N:ℝ)^(5*sourceBeta) := by rw [←Real.rpow_mul_natCast hn.le]; congr 1; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by norm_num [sourceBeta])
  · have hprod' : (powerCutoff N (sourceBeta/2):ℝ)*(powerCutoff N (sourceTau d):ℝ)^d≤(powerCutoff N sourceBeta:ℝ) := by
      calc
        _ ≤ (N:ℝ)^(sourceBeta/2)*(N:ℝ)^((d:ℝ)*sourceTau d) :=
          mul_le_mul (powerCutoff_le N _) hpow (pow_nonneg (Nat.cast_nonneg _) _) (by positivity)
        _ = (N:ℝ)^(sourceBeta/2+(d:ℝ)*sourceTau d) := (Real.rpow_add hn _ _).symm
        _ ≤ (N:ℝ)^sourceBeta/2 := by linarith
        _ ≤ _ := powerCutoff_lower N sourceBeta hQ
    exact_mod_cast hprod'
  · exact (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg M)).trans hD
  · exact (powerCutoff_le N _).trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by norm_num [sourceBeta]))

end SquareDifference

end

end OAI



/- Adapted from OpenAI math, Apache-2.0, revision 231fff3d84657fd4e36282e32c099d048bbe6b68.
   Original module: OAI.Combinatorics.SquareDifference.OrderedBlock. -/

namespace OAI

section

open Finset

open scoped BigOperators

namespace SquareDifference

open LiftTheory.SquareDifference

noncomputable def orderedLowError (d M K H : ℕ) (R : ℝ) : ℝ :=
  (M:ℝ)^d*(K:ℝ)^(3*d)*(H:ℝ)^(-(1:ℝ)/3)*((K:ℝ)^2*M*kernelAbsoluteConstant+R^2)

lemma orderedLowError_nonneg (d M K H : ℕ) (R : ℝ) : 0≤orderedLowError d M K H R := by
  unfold orderedLowError
  exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (Nat.cast_nonneg _) _))
    (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    (add_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) kernelAbsoluteConstant_nonneg) (sq_nonneg R))

lemma ordered_low_cost (d m M N L K H : ℕ) (hm : m≤d) (hM : 1≤M) (hK : 1≤K)
    (hNL : (N:ℝ)/L≤K) (R : ℝ) :
    ((M:ℝ)*(K:ℝ)^2)^m*((K:ℝ)^d*(H:ℝ)^(-(1:ℝ)/3)*
      (((N:ℝ)/L)^2*M*kernelAbsoluteConstant+R^2))≤orderedLowError d M K H R := by
  have hb : 1≤(M:ℝ)*(K:ℝ)^2 := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hM) (one_le_pow₀ (by exact_mod_cast hK))
  have hn : 0≤(N:ℝ)/L := by positivity
  have hs : ((N:ℝ)/L)^2*M*kernelAbsoluteConstant+R^2≤(K:ℝ)^2*M*kernelAbsoluteConstant+R^2 := by
    exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn hNL 2)
      (Nat.cast_nonneg M)) kernelAbsoluteConstant_nonneg) le_rfl
  calc
    _ ≤ ((M:ℝ)*(K:ℝ)^2)^d*((K:ℝ)^d*(H:ℝ)^(-(1:ℝ)/3)*
        ((K:ℝ)^2*M*kernelAbsoluteConstant+R^2)) := by
      apply mul_le_mul (pow_le_pow_right₀ hb hm) _ (by
        exact mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
          (add_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) kernelAbsoluteConstant_nonneg) (sq_nonneg R))) (by positivity)
      exact mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by unfold orderedLowError; rw [mul_pow,←pow_mul,show 3*d=2*d+d by omega,pow_add]; ring

section Ordered

variable {S J : Type*} [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J]
  (ps : S → ℕ) (p : J → ℕ) [∀i,Fact (ps i).Prime] [∀j,Fact (p j).Prime]

lemma ordered_interval_full (hinj : Function.Injective (extendedPrime ps p))
    (hp : ∀j,64≤p j) (hmass : ∀j,max tupleMassThreshold tupleConditionalThreshold≤(p j:ℝ))
    (a : TupleVertex → ℕ) (L N Q H K : ℕ) (hN : 1≤N) (hH : 1≤H) (hK : 1≤K)
    (hHQ : H*K^(Fintype.card TupleVertex)≤Q)
    (hD : (smallModulus ps*(K^(Fintype.card TupleVertex)):ℝ)≤(N:ℝ)^((1:ℝ)/1000))
    (hHn : (H:ℝ)≤(N:ℝ)^((1:ℝ)/1000)) (hlarge : 8≤(N:ℝ)^((1:ℝ)/16))
    (hcover : ∀r : ℕ,r.Prime → r≤N → ∃i,extendedPrime ps p i=r)
    (A : Finset ℕ) (hA : A⊆range N) (hfree : NatSquareFree A)
    (s : TupleVertex → ZMod (smallModulus ps)) (k : ℕ)
    (hab : a (cycleVertex k)+L≤a (cycleVertex (k+1)))
    (hst : smallStrictPair ps (s (cycleVertex k)) (s (cycleVertex (k+1))))
    (hNL : (N:ℝ)/L≤K) (R : ℝ) (hR : 0≤R)
    (hm : ∀v t,t⊆liftSupportFamily p Q → ∀r,r=1 ∨ r+1=Fintype.card TupleVertex →
      (𝔼 x,(∑U∈t,intervalPiece p (a v) L (smallResidueInput (smallModulus ps) A (s v)) U x)^(2*r))≤R^(2*r)) :
    |multilinearIntegral (tensorLaw (fun j => tupleGoodLaw (p:=p j)))
      (fun v => intervalLift p (a v) L Q (smallResidueInput (smallModulus ps) A (s v)))|≤
      (Fintype.card TupleVertex:ℝ)*(K:ℝ)^(-(1:ℝ)/64)*R^(Fintype.card TupleVertex)+
        orderedLowError (Fintype.card TupleVertex) (smallModulus ps) K H R := by
  have ht := interval_truncation_error p hmass a L Q K (by omega) {cycleVertex k,cycleVertex (k+1)}
    (fun v => smallResidueInput (smallModulus ps) A (s v)) R hR hm
  have hl := ordered_low_bound ps p hinj hp (fun j => (le_max_left _ _).trans (hmass j)) a L N Q H K
    hN hH hK hHQ hD hHn hlarge hcover A hA hfree s k hab hst R
    (fun v => interval_two_moment p a L Q _ R hm v _ Subset.rfl)
  have hc := ordered_low_cost (Fintype.card TupleVertex) (Fintype.card (OtherVertices (cycleVertex k) (cycleVertex (k+1)))) (smallModulus ps) N L K H
    (by have := otherVertices_card (cycleVertex k) (cycleVertex (k+1)) (cycleVertex_consecutive_ne k); omega)
    (show 1≤ smallModulus ps from prod_pos (fun i _ => smallQuadraticModulus_pos (Fact.out : (ps i).Prime))) hK hNL R
  have htri (x y : ℝ) : |x|≤|x-y|+|y| := by simpa only [sub_add_cancel] using abs_add_le (x-y) y
  exact (htri _ _).trans (add_le_add ht (hl.trans hc))

lemma blockLift_expect (N K L Q : ℕ) (hN : 0<N) (hK : 0<K) (hL : 0<L) (hcover : N≤K*L)
    (f : ℕ → ℝ) (hf : ∀n,N≤n → f n=0) (x : ResidueSpace p) :
    actualTruncatedLift p N Q f x=((K:ℝ)*L/N)*(𝔼 i : Fin K,intervalLift p (L*i.val) L Q f x) := by
  rw [blockLift_decomposition p N K L Q hN hL hcover f hf,expect_eq_sum_div_card,card_univ,Fintype.card_fin]
  rw [←Fin.sum_univ_eq_sum_range]
  have hk : (K:ℝ)≠0 := Nat.cast_ne_zero.mpr hK.ne'
  field_simp

end Ordered

end SquareDifference

end

end OAI



/- Adapted from OpenAI math, Apache-2.0, revision 231fff3d84657fd4e36282e32c099d048bbe6b68.
   Original module: OAI.Combinatorics.SquareDifference.OrderedGlobal. -/

namespace OAI

section

open Finset

open scoped BigOperators

namespace SquareDifference

open LiftTheory.SquareDifference

section Global

variable {S J : Type} [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J]
  (ps : S → ℕ) (p : J → ℕ) [∀i,Fact (ps i).Prime] [∀j,Fact (p j).Prime]

lemma block_multilinear_identity {V : Type*} [Fintype V] [DecidableEq V]
    (Llaw : ((V → ResidueSpace p) → ℝ) →ₗ[ℝ] ℝ)
    (N K L Q : ℕ) (hN : 0<N) (hK : 0<K) (hL : 0<L) (hNKL : N≤K*L)
    (f : V → ℕ → ℝ) (hf : ∀v n,N≤n → f v n=0) :
    multilinearIntegral Llaw (fun v => actualTruncatedLift p N Q (f v))=
      ((K:ℝ)*L/N)^(Fintype.card V)*(𝔼 a : V → Fin K,
        multilinearIntegral Llaw (fun v => intervalLift p (L*(a v).val) L Q (f v))) := by
  let : NeZero K := ⟨hK.ne'⟩
  have heq : (fun v => actualTruncatedLift p N Q (f v))=
      (fun v x => ((K:ℝ)*L/N)*(𝔼 i : Fin K,intervalLift p (L*i.val) L Q (f v) x)) :=
    funext (fun v => funext (blockLift_expect p N K L Q hN hK hL hNKL (f v) (hf v)))
  rw [heq]
  exact multilinearIntegral_scale_expect (I:=Fin K) Llaw (fun v (i : Fin K) => intervalLift p (L*i.val) L Q (f v)) _

lemma ordered_global_estimate (hinj : Function.Injective (extendedPrime ps p))
    (hp : ∀j,64≤p j) (hmass : ∀j,max tupleMassThreshold tupleConditionalThreshold≤(p j:ℝ))
    (L N Q H K : ℕ) (hN : 1≤N) (hL : 0<L) (hH : 1≤H) (hK : 1≤K)
    (hNKL : N≤K*L) (hfac : (K:ℝ)*L/N≤2) (hNL : (N:ℝ)/L≤K)
    (hHQ : H*K^(Fintype.card TupleVertex)≤Q)
    (hD : (smallModulus ps*(K^(Fintype.card TupleVertex)):ℝ)≤(N:ℝ)^((1:ℝ)/1000))
    (hHn : (H:ℝ)≤(N:ℝ)^((1:ℝ)/1000)) (hlarge : 8≤(N:ℝ)^((1:ℝ)/16))
    (hcover : ∀r : ℕ,r.Prime → r≤N → ∃i,extendedPrime ps p i=r)
    (A : Finset ℕ) (hA : A⊆range N) (hfree : NatSquareFree A)
    (s : TupleVertex → ZMod (smallModulus ps))
    (hgood : ∀k<24,smallStrictPair ps (s (cycleVertex k)) (s (cycleVertex (k+1))))
    (R : ℝ) (hR : 1≤R)
    (hm : ∀a v t,t⊆liftSupportFamily p Q → ∀r,r=1 ∨ r+1=Fintype.card TupleVertex →
      (𝔼 x,(∑U∈t,intervalPiece p a L (smallResidueInput (smallModulus ps) A (s v)) U x)^(2*r))≤R^(2*r)) :
    |multilinearIntegral (tensorLaw (fun j => tupleGoodLaw (p:=p j)))
      (fun v => actualTruncatedLift p N Q (smallResidueInput (smallModulus ps) A (s v)))|≤
      (2:ℝ)^(Fintype.card TupleVertex)*((K:ℝ)⁻¹*(2*R^(2*Fintype.card TupleVertex))+
      ((Fintype.card TupleVertex:ℝ)*(K:ℝ)^(-(1:ℝ)/64)*R^(Fintype.card TupleVertex)+
        orderedLowError (Fintype.card TupleVertex) (smallModulus ps) K H R)) := by
  let : NeZero K := ⟨by omega⟩
  let F (a : TupleVertex → Fin K) : ℝ := multilinearIntegral (tensorLaw (fun j => tupleGoodLaw (p:=p j)))
    (fun v => intervalLift p (L*(a v).val) L Q (smallResidueInput (smallModulus ps) A (s v)))
  let E : ℝ := (Fintype.card TupleVertex:ℝ)*(K:ℝ)^(-(1:ℝ)/64)*R^(Fintype.card TupleVertex)+
    orderedLowError (Fintype.card TupleVertex) (smallModulus ps) K H R
  have hE : 0≤E := add_nonneg (by positivity) (orderedLowError_nonneg _ _ _ _ _)
  have hb : ∀a,|F a|≤2*R^(2*Fintype.card TupleVertex) := by
    intro a
    exact interval_multilinear_crude p hmass (fun v => L*(a v).val) L Q _ R hR (fun v => hm _ v)
  have hg : ∀a,a (cycleVertex 0)≠a (cycleVertex 1) → |F a|≤E := by
    intro a ha
    have ha' : (a (cycleVertex 0)).val≠(a (cycleVertex 1)).val := fun h => ha (Fin.ext h)
    obtain ⟨k,hk,hasc⟩ := tuple_interval_ascent (fun v => (a v).val) ha'
    have hasc' : L*(a (cycleVertex k)).val+L≤L*(a (cycleVertex (k+1))).val := by
      calc
        _ = L*((a (cycleVertex k)).val+1) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hasc)
    exact ordered_interval_full ps p hinj hp hmass (fun v => L*(a v).val) L N Q H K
      hN hH hK hHQ hD hHn hlarge hcover A hA hfree s k hasc' (hgood k hk) hNL R (by linarith)
      (fun v => hm _ v)
  have hav := choice_average_bound (cycleVertex 0) (cycleVertex 1) (cycleVertex_consecutive_ne 0)
    F (2*R^(2*Fintype.card TupleVertex)) E hE hb hg
  simp only [Fintype.card_fin] at hav
  have hid : multilinearIntegral (tensorLaw (fun j => tupleGoodLaw (p:=p j)))
      (fun v => actualTruncatedLift p N Q (smallResidueInput (smallModulus ps) A (s v)))=
      ((K:ℝ)*L/N)^(Fintype.card TupleVertex)*(𝔼 a,F a) := by
    exact block_multilinear_identity p _ N K L Q (by omega) (by omega) hL hNKL
      (fun v => smallResidueInput (smallModulus ps) A (s v))
      (fun v => smallResidueInput_zero _ N A hA _)
  rw [hid,abs_mul,abs_of_nonneg (pow_nonneg (by positivity) _)]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) hfac _) hav (abs_nonneg _) (by positivity)

end Global

end SquareDifference

end

end OAI



/- Adapted from OpenAI math, Apache-2.0, revision 231fff3d84657fd4e36282e32c099d048bbe6b68.
   Original module: OAI.Combinatorics.SquareDifference.OrderedRates. -/

namespace OAI

section

open Finset Filter

open scoped Topology

namespace SquareDifference

lemma source_d_loss (d : ℕ) : (d:ℝ)*sourceLoss d≤ sourceGamma*sourceTau d/100 := by
  unfold sourceLoss
  have hd : 0<(d:ℝ)+1 := by positivity
  have hf : (d:ℝ)/((d:ℝ)+1)≤1 := (div_le_one hd).mpr (by linarith)
  calc
    _ = sourceGamma*sourceTau d/100*((d:ℝ)/((d:ℝ)+1)) := by field_simp
    _ ≤ _ := mul_le_of_le_one_right (by have := sourceGamma_pos; have := sourceTau_pos d; positivity) hf

lemma ordered_exponent_gaps (d : ℕ) :
    2*(d:ℝ)*sourceLoss d-sourceTau d/2≤ -sourceSigma d ∧
    (d:ℝ)*sourceLoss d-sourceGamma*sourceTau d/2≤ -sourceSigma d ∧
    (3*(d:ℝ)+2)*sourceTau d-sourceBeta/9≤ -sourceSigma d ∧
    3*(d:ℝ)*sourceTau d-sourceBeta/9+2*sourceLoss d≤ -sourceSigma d := by
  have hl := source_d_loss d
  have hd := source_d_tau d
  have ht := sourceTau_le d
  have hpos := (sourceTau_pos d).le
  have he : sourceLoss d≤ sourceGamma*sourceTau d/100 := by
    unfold sourceLoss
    apply div_le_div_of_nonneg_left (mul_nonneg sourceGamma_pos.le hpos) (by norm_num)
    have := Nat.cast_nonneg (α:=ℝ) d
    linarith
  unfold sourceSigma
  norm_num [sourceBeta,sourceGamma] at *
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor <;> nlinarith

lemma cutoff_pow_upper (N K d : ℕ) (t : ℝ) (hN : 0<N) (hK : (K:ℝ)≤(N:ℝ)^t) :
    (K:ℝ)^d≤(N:ℝ)^((d:ℝ)*t) := by
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  calc
    _ ≤ ((N:ℝ)^t)^d := pow_le_pow_left₀ (Nat.cast_nonneg _) hK d
    _ = _ := by rw [←Real.rpow_mul_natCast hn.le]; congr 1; ring

lemma cutoff_negative_upper (N K : ℕ) (t b : ℝ) (hN : 0<N) (hb : b≤0)
    (hK : (N:ℝ)^t≤K) : (K:ℝ)^b≤(N:ℝ)^(t*b) := by
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  exact (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hn _) hK hb).trans_eq (Real.rpow_mul hn.le _ _).symm

noncomputable def orderedError (d M N K H : ℕ) (C : ℝ) : ℝ :=
  (K:ℝ)⁻¹*(2*(C*(N:ℝ)^(sourceLoss d))^(2*d))+
    (d:ℝ)*(K:ℝ)^(-sourceGamma)*(C*(N:ℝ)^(sourceLoss d))^d+
    orderedLowError d M K H (C*(N:ℝ)^(sourceLoss d))

noncomputable def orderedErrorConstant (d M : ℕ) (C : ℝ) : ℝ :=
  2*C^(2*d)+(d:ℝ)*C^d+(M:ℝ)^(d+1)*kernelAbsoluteConstant+(M:ℝ)^d*C^2

lemma orderedError_bound (d M N K H : ℕ) (C : ℝ) (hC : 0≤C) (hN : 1≤N)
    (hKu : (K:ℝ)≤(N:ℝ)^(sourceTau d))
    (hKl : (N:ℝ)^(sourceTau d/2)≤K) (hHl : (N:ℝ)^(sourceBeta/3)≤H) :
    orderedError d M N K H C≤orderedErrorConstant d M C*(N:ℝ)^(-sourceSigma d) := by
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hn1 : (1:ℝ)≤N := by exact_mod_cast hN
  have hg := ordered_exponent_gaps d
  have hk := cutoff_negative_upper N K (sourceTau d/2) (-1) (by omega) (by norm_num) hKl
  have hkg := cutoff_negative_upper N K (sourceTau d/2) (-sourceGamma) (by omega) (neg_nonpos.mpr sourceGamma_pos.le) hKl
  have hh := cutoff_negative_upper N H (sourceBeta/3) (-(1:ℝ)/3) (by omega) (by norm_num) hHl
  have hk3 := cutoff_pow_upper N K (3*d) (sourceTau d) (by omega) hKu
  have hk32 := cutoff_pow_upper N K (3*d+2) (sourceTau d) (by omega) hKu
  have hbad : (K:ℝ)⁻¹*(2*(C*(N:ℝ)^(sourceLoss d))^(2*d))≤
      2*C^(2*d)*(N:ℝ)^(-sourceSigma d) := by
    rw [Real.rpow_neg_one] at hk
    calc
      _ ≤ (N:ℝ)^((sourceTau d/2)*(-1))*(2*(C*(N:ℝ)^(sourceLoss d))^(2*d)) :=
        mul_le_mul_of_nonneg_right hk (by positivity)
      _ = 2*C^(2*d)*(N:ℝ)^(2*(d:ℝ)*sourceLoss d-sourceTau d/2) := by
        rw [mul_pow,←Real.rpow_mul_natCast hn.le]
        rw [show 2*(d:ℝ)*sourceLoss d-sourceTau d/2=(sourceTau d/2)*(-1)+sourceLoss d*(2*d:ℕ) by push_cast; ring,Real.rpow_add hn]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 hg.1) (by positivity)
  have htr : (d:ℝ)*(K:ℝ)^(-sourceGamma)*(C*(N:ℝ)^(sourceLoss d))^d≤
      (d:ℝ)*C^d*(N:ℝ)^(-sourceSigma d) := by
    calc
      _ ≤ (d:ℝ)*(N:ℝ)^((sourceTau d/2)*(-sourceGamma))*(C*(N:ℝ)^(sourceLoss d))^d :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkg (Nat.cast_nonneg _)) (by positivity)
      _ = (d:ℝ)*C^d*(N:ℝ)^((d:ℝ)*sourceLoss d-sourceGamma*sourceTau d/2) := by
        rw [mul_pow,←Real.rpow_mul_natCast hn.le]
        rw [show (d:ℝ)*sourceLoss d-sourceGamma*sourceTau d/2=(sourceTau d/2)*(-sourceGamma)+sourceLoss d*d by ring,Real.rpow_add hn]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 hg.2.1) (by positivity)
  have hlo1 : (M:ℝ)^(d+1)*(K:ℝ)^(3*d+2)*(H:ℝ)^(-(1:ℝ)/3)*kernelAbsoluteConstant≤
      (M:ℝ)^(d+1)*kernelAbsoluteConstant*(N:ℝ)^(-sourceSigma d) := by
    calc
      _ ≤ (M:ℝ)^(d+1)*(N:ℝ)^((3*d+2:ℕ)*sourceTau d)*(N:ℝ)^((sourceBeta/3)*(-(1:ℝ)/3))*kernelAbsoluteConstant := by
        apply mul_le_mul_of_nonneg_right _ kernelAbsoluteConstant_nonneg
        exact mul_le_mul (mul_le_mul_of_nonneg_left hk32 (by positivity)) hh (by positivity) (by positivity)
      _ = (M:ℝ)^(d+1)*kernelAbsoluteConstant*(N:ℝ)^((3*(d:ℝ)+2)*sourceTau d-sourceBeta/9) := by
        rw [show (3*(d:ℝ)+2)*sourceTau d-sourceBeta/9=((3*d+2:ℕ):ℝ)*sourceTau d+(sourceBeta/3)*(-(1:ℝ)/3) by push_cast; ring,Real.rpow_add hn]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 hg.2.2.1)
        (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) kernelAbsoluteConstant_nonneg)
  have hlo2 : (M:ℝ)^d*(K:ℝ)^(3*d)*(H:ℝ)^(-(1:ℝ)/3)*(C*(N:ℝ)^(sourceLoss d))^2≤
      (M:ℝ)^d*C^2*(N:ℝ)^(-sourceSigma d) := by
    calc
      _ ≤ (M:ℝ)^d*(N:ℝ)^((3*d:ℕ)*sourceTau d)*(N:ℝ)^((sourceBeta/3)*(-(1:ℝ)/3))*(C*(N:ℝ)^(sourceLoss d))^2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hk3 (by positivity)) hh (by positivity) (by positivity)
      _ = (M:ℝ)^d*C^2*(N:ℝ)^(3*(d:ℝ)*sourceTau d-sourceBeta/9+2*sourceLoss d) := by
        rw [mul_pow,←Real.rpow_mul_natCast hn.le]
        rw [show 3*(d:ℝ)*sourceTau d-sourceBeta/9+2*sourceLoss d=((3*d:ℕ):ℝ)*sourceTau d+(sourceBeta/3)*(-(1:ℝ)/3)+sourceLoss d*2 by push_cast; ring,
          Real.rpow_add hn,Real.rpow_add hn]
        ring_nf
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 hg.2.2.2) (by positivity)
  unfold orderedError orderedErrorConstant orderedLowError
  have halg : (M:ℝ)^d*(K:ℝ)^(3*d)*(H:ℝ)^(-(1:ℝ)/3)*((K:ℝ)^2*M*kernelAbsoluteConstant+(C*(N:ℝ)^(sourceLoss d))^2)=
      (M:ℝ)^(d+1)*(K:ℝ)^(3*d+2)*(H:ℝ)^(-(1:ℝ)/3)*kernelAbsoluteConstant+
      (M:ℝ)^d*(K:ℝ)^(3*d)*(H:ℝ)^(-(1:ℝ)/3)*(C*(N:ℝ)^(sourceLoss d))^2 := by
    rw [pow_succ,pow_add]
    ring
  rw [halg]
  simpa only [add_mul, add_assoc] using add_le_add (add_le_add hbad htr) (add_le_add hlo1 hlo2)

end SquareDifference

end

end OAI



/- Adapted from OpenAI math, Apache-2.0, revision 231fff3d84657fd4e36282e32c099d048bbe6b68.
   Original module: OAI.Combinatorics.SquareDifference.IntervalContraction. -/

namespace OAI

section

open Finset Filter

open scoped BigOperators Topology

namespace SquareDifference

open LiftTheory.SquareDifference

lemma orderedErrorConstant_nonneg (d M : ℕ) (C : ℝ) (hC : 0≤C) : 0≤orderedErrorConstant d M C := by
  unfold orderedErrorConstant
  exact add_nonneg (add_nonneg (add_nonneg (by positivity) (by positivity))
    (mul_nonneg (by positivity) kernelAbsoluteConstant_nonneg)) (by positivity)

lemma source_ordered_contraction {S : Type} [Fintype S] [DecidableEq S]
    (ps : S → ℕ) [∀s,Fact (ps s).Prime] :
    ∃C : ℝ,0<C ∧ ∀ᶠ N : ℕ in atTop,
      ∀{J : Type} [Fintype J] [DecidableEq J] (p : J → ℕ) [∀j,Fact (p j).Prime],
      Function.Injective (extendedPrime ps p) → (∀j,64≤p j) →
      (∀j,max tupleMassThreshold tupleConditionalThreshold≤(p j:ℝ)) →
      (∀r : ℕ,r.Prime → r≤N → ∃i,extendedPrime ps p i=r) →
      ∀(A : Finset ℕ),A⊆range N → NatSquareFree A →
      ∀s : TupleVertex → ZMod (smallModulus ps),
      (∀k<24,smallStrictPair ps (s (cycleVertex k)) (s (cycleVertex (k+1)))) →
      |multilinearIntegral (tensorLaw (fun j => tupleGoodLaw (p:=p j)))
        (fun v => actualTruncatedLift p N (powerCutoff N sourceBeta)
          (smallResidueInput (smallModulus ps) A (s v)))|≤C*(N:ℝ)^(-sourceSigma (Fintype.card TupleVertex)) := by
  let d := Fintype.card TupleVertex
  let M := smallModulus ps
  obtain ⟨C,hC,hb⟩ := uniform_interval_moments (sourceLoss d) (sourceLoss_pos d)
  let C' := (C+1)*((M:ℝ)+1)
  have hC' : 1≤C' := by dsimp only [C']; nlinarith only [Nat.cast_nonneg (α:=ℝ) M, hC.le, mul_nonneg hC.le (Nat.cast_nonneg (α:=ℝ) M)]
  let E := (2:ℝ)^d*orderedErrorConstant d M C'
  have hE : 0≤E := mul_nonneg (by positivity) (orderedErrorConstant_nonneg d M C' (by linarith))
  refine ⟨E+1,?_,?_⟩
  · generalize E = e at hE ⊢
    linarith only [hE]
  filter_upwards [eventual_block_scales d M] with N hscale
  intro J _ _ p _ hinj hp hmass hcover A hA hfree s hgood
  dsimp only at hscale
  obtain ⟨hN,hK,hL,hNKL,hfac,hNL,hsize,hQN,hH,hHQ,hD,hHn,hlarge,hKl,hHl⟩ := hscale
  let K := powerCutoff N (sourceTau d)
  let L := blockLength N K
  let H := powerCutoff N (sourceBeta/2)
  have hinjp : Function.Injective p := fun i j hij => Sum.inr.inj (hinj (show extendedPrime ps p (Sum.inr i)=extendedPrime ps p (Sum.inr j) from hij))
  have hR : 1≤C'*(N:ℝ)^(sourceLoss d) := one_le_mul_of_one_le_of_one_le hC'
    (Real.one_le_rpow (by exact_mod_cast hN) (sourceLoss_pos d).le)
  have hm (a : ℕ) (v : TupleVertex) (t : Finset (Finset J)) (ht : t⊆liftSupportFamily p (powerCutoff N sourceBeta))
      (r : ℕ) (hr : r=1 ∨ r+1=d) :
      (𝔼 x,(∑U∈t,intervalPiece p a L (smallResidueInput M A (s v)) U x)^(2*r))≤
        (C'*(N:ℝ)^(sourceLoss d))^(2*r) := by
    apply (hb p hinjp a L (powerCutoff N sourceBeta) N hsize hQN _ M (Nat.cast_nonneg _) (smallResidueInput_bound M A _) t ht r hr).trans
    apply pow_le_pow_left₀ (mul_nonneg (mul_nonneg hC.le (Nat.cast_nonneg M)) (Real.rpow_nonneg (Nat.cast_nonneg N) _))
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    dsimp only [C']; nlinarith only [Nat.cast_nonneg (α:=ℝ) M, hC.le, mul_nonneg hC.le (Nat.cast_nonneg (α:=ℝ) M)]
  have he := ordered_global_estimate ps p hinj hp hmass L N (powerCutoff N sourceBeta) H K hN hL
    hH hK hNKL hfac hNL hHQ (by simpa only [Nat.cast_mul,Nat.cast_pow] using hD) hHn hlarge hcover
    A hA hfree s hgood _ hR hm
  have hr := orderedError_bound d M N K H C' (by linarith) hN (powerCutoff_le N _) hKl hHl
  have he' : |multilinearIntegral (tensorLaw (fun j => tupleGoodLaw (p:=p j)))
        (fun v => actualTruncatedLift p N (powerCutoff N sourceBeta) (smallResidueInput M A (s v)))|≤
      (2:ℝ)^d*orderedError d M N K H C' := by
    simpa only [orderedError,sourceGamma,neg_div,add_assoc] using he
  calc
    _ ≤ (2:ℝ)^d*(orderedErrorConstant d M C'*(N:ℝ)^(-sourceSigma d)) :=
      he'.trans (mul_le_mul_of_nonneg_left hr (by positivity))
    _ ≤ (E+1)*(N:ℝ)^(-sourceSigma d) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one : E ≤ E+1) (Real.rpow_nonneg (Nat.cast_nonneg N) _)

end SquareDifference

end

end OAI



/- Adapted from OpenAI math, Apache-2.0, revision 231fff3d84657fd4e36282e32c099d048bbe6b68.
   Original module: OAI.Combinatorics.SquareDifference.ExceptionalBasics. -/

namespace OAI

section

open Finset

open scoped BigOperators

namespace SquareDifference

lemma tupleExceptionalLaw_marginal {p : ℕ} [Fact p.Prime]
    (hp : tupleMassThreshold≤(p:ℝ)) (v : TupleVertex) (f : ZMod p → ℝ) :
    tupleExceptionalLaw (fun z => f (z v))=tupleEta p*(𝔼 x,f x) := by
  have h := congrArg (fun L : ((TupleVertex → ZMod p) → ℝ) →ₗ[ℝ] ℝ => L (fun z => f (z v))) (tupleLaw_decomposition hp)
  simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,tupleLaw_marginal hp,tupleGoodLaw_marginal hp] at h
  linarith

lemma tensorLaw_weighted_marginal {J V : Type*} [Fintype J] [DecidableEq J]
    [Fintype V] [DecidableEq V] {X : J → Type*} [∀j,Fintype (X j)]
    [∀j,DecidableEq (X j)]
    (L : ∀j,((V → X j) → ℝ) →ₗ[ℝ] ℝ) (v : V) (c : J → ℝ)
    (hm : ∀j (g : X j → ℝ),L j (fun z => g (z v))=c j*(𝔼 x,g x))
    (f : (∀j,X j) → ℝ) : tensorLaw L (fun z => f (z v))=(∏j,c j)*(𝔼 x,f x) := by
  have hd (a : ∀j,X j) : tensorLaw L (fun z => if z v=a then 1 else 0)=
      (∏j,c j)*(Fintype.card (∀j,X j) : ℝ)⁻¹ := by
    have he (z : V → ∀j,X j) : (if z v=a then (1:ℝ) else 0)=
        ∏j,if z v j=a j then 1 else 0 := by
      rw [prod_indicator_forall]
      congr 1
      exact propext (funext_iff)
    simp_rw [he]
    rw [tensorLaw_fubini L (fun j z => if z v=a j then 1 else 0)]
    have hh (j : J) : L j (fun z => if z v=a j then (1:ℝ) else 0)=
        c j*(𝔼 x : X j, if x=a j then (1:ℝ) else 0) := hm j (fun x => if x=a j then 1 else 0)
    simp_rw [hh]
    simp only [prod_mul_distrib,expect_eq_sum_div_card,card_univ,sum_ite_eq',mem_univ,ite_true,
      one_div,←prod_inv_distrib,Fintype.card_pi,Nat.cast_prod]
  have hf : (fun z : V → ∀j,X j => f (z v))=
      ∑a : ∀j,X j,f a • (fun z => if z v=a then (1:ℝ) else 0) := by
    funext z
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_ite,mul_one,mul_zero]
    simp
  rw [hf,map_sum]
  simp only [map_smul,smul_eq_mul,hd,←mul_assoc,←sum_mul,expect_eq_sum_div_card,card_univ,div_eq_mul_inv]
  ring

lemma weighted_uniform_multilinear_crude {V X : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] [Fintype X] [Nonempty X]
    (Llaw : ((V → X) → ℝ) →ₗ[ℝ] ℝ) (hpos : ∀F,(∀z,0≤F z) → 0≤Llaw F)
    (c : ℝ) (hc : 0≤c)
    (hmar : ∀(v : V) (g : X → ℝ),Llaw (fun z => g (z v))=c*(𝔼 x,g x))
    (F : V → X → ℝ) (R : ℝ) (hR : 1≤R)
    (hm : ∀v r,r+1=Fintype.card V → (𝔼 x,F v x^(2*r))≤R^(2*r)) :
    |multilinearIntegral Llaw F|≤c*(2*R^(2*Fintype.card V)) := by
  apply positiveLaw_product_bound Llaw hpos (fun v z => F v (z v)) _
  intro v
  rw [hmar v (fun x => |F v x|^(Fintype.card V))]
  apply mul_le_mul_of_nonneg_left _ hc
  have hd : 2≤Fintype.card V := Fintype.one_lt_card
  have hn : Fintype.card V≤2*(Fintype.card V-1) := by omega
  have hpow : R^(2*(Fintype.card V-1))≤R^(2*Fintype.card V) := pow_le_pow_right₀ hR (by omega)
  calc
    _ ≤ 𝔼 x : X,(1+|F v x|^(2*(Fintype.card V-1))) :=
      expect_le_expect (fun x _ => pow_le_one_add_pow (abs_nonneg _) hn)
    _ = 1+(𝔼 x : X,F v x^(2*(Fintype.card V-1))) := by
      rw [expect_add_distrib,Fintype.expect_const]
      simp only [(even_two_mul _).pow_abs]
    _ ≤ 1+R^(2*(Fintype.card V-1)) := add_le_add le_rfl (hm v (Fintype.card V-1) (by omega))
    _ ≤ _ := by have hp : 1≤R^(2*Fintype.card V) := one_le_pow₀ hR; linarith

section Mixed

variable {J : Type*} [instFintypeJ : Fintype J] [instDecidableEqJ : DecidableEq J] (p : J → ℕ) [∀j,Fact (p j).Prime]

noncomputable def exceptionalProduct (B : Finset J) : ℝ := ∏j∈B,tupleEta (p j)

noncomputable def actualMixedLaw (B : Finset J) : ((TupleVertex → ∀j,ZMod (p j)) → ℝ) →ₗ[ℝ] ℝ :=
  mixedTensorLaw (fun j => tupleLaw (p:=p j)) (fun j => tupleExceptionalLaw (p:=p j)) B

lemma exceptionalProduct_nonneg {J : Type*}
    [Fintype J]
    [DecidableEq J]
    (p : J → ℕ)
    [∀ (j : J), Fact (Nat.Prime (p j))] (B : Finset J) : 0≤exceptionalProduct p B := prod_nonneg (fun _ _ => tupleEta_nonneg _)

lemma actualMixedLaw_nonneg (B : Finset J) (F : (TupleVertex → ∀j,ZMod (p j)) → ℝ) (hF : ∀z,0≤F z) :
    0≤actualMixedLaw p B F := mixedTensorLaw_nonneg _ _ (fun _ => tupleLaw_nonneg) (fun _ => tupleExceptionalLaw_nonneg) B F hF

lemma actualMixedLaw_marginal (hp : ∀j,tupleMassThreshold≤(p j:ℝ)) (B : Finset J)
    (v : TupleVertex) (g : (∀j,ZMod (p j)) → ℝ) :
    actualMixedLaw p B (fun z => g (z v))=exceptionalProduct p B*(𝔼 x,g x) := by
  have h := tensorLaw_weighted_marginal (fun j => if j∈B then tupleExceptionalLaw (p:=p j) else tupleLaw (p:=p j))
    v (fun j => if j∈B then tupleEta (p j) else 1) (fun j f => by
      by_cases hj : j∈B
      · simp only [hj,ite_true]; exact tupleExceptionalLaw_marginal (hp j) v f
      · simp only [hj,ite_false,one_mul]; exact tupleLaw_marginal (hp j) v f) g
  simpa only [prod_ite_mem,univ_inter,actualMixedLaw,mixedTensorLaw,exceptionalProduct] using h

lemma actualMixedLaw_mass (hp : ∀j,tupleMassThreshold≤(p j:ℝ)) (B : Finset J) :
    actualMixedLaw p B (fun _ : TupleVertex → ∀j,ZMod (p j) => (1:ℝ))=exceptionalProduct p B := by
  have h := actualMixedLaw_marginal p hp B (Classical.arbitrary TupleVertex) (fun _ => (1:ℝ))
  simpa only [Fintype.expect_const,mul_one] using h

lemma actualMixedLaw_crude (hp : ∀j,tupleMassThreshold≤(p j:ℝ)) (B : Finset J)
    (F : TupleVertex → (∀j,ZMod (p j)) → ℝ) (R : ℝ) (hR : 1≤R)
    (hm : ∀v r,r+1=Fintype.card TupleVertex → (𝔼 x,F v x^(2*r))≤R^(2*r)) :
    |multilinearIntegral (actualMixedLaw p B) F|≤exceptionalProduct p B*(2*R^(2*Fintype.card TupleVertex)) :=
  weighted_uniform_multilinear_crude _ (actualMixedLaw_nonneg p B) _ (exceptionalProduct_nonneg p B)
    (actualMixedLaw_marginal p hp B) F R hR hm

end Mixed

end SquareDifference

end

end OAI



/- Adapted from OpenAI math, Apache-2.0, revision 231fff3d84657fd4e36282e32c099d048bbe6b68.
   Original module: OAI.Combinatorics.SquareDifference.MixedTransfer. -/

namespace OAI

section

open Finset Filter

open scoped BigOperators Topology

namespace SquareDifference

open LiftTheory.SquareDifference

lemma signedHolder_uniform_bound {V X : Type*} [Fintype V] [Nonempty V]
    (L : ((V → X) → ℝ) →ₗ[ℝ] ℝ) (hd : ∀g,0≤diagonalIntegral L g)
    (hh : ∀F : V → X → ℝ,|multilinearIntegral L F|≤∏v,diagonalRoot L (F v))
    (F : V → X → ℝ) (K : ℝ) (hK : 0≤K) (hF : ∀v,diagonalIntegral L (F v)≤K) :
    |multilinearIntegral L F|≤K := by
  apply (hh F).trans
  calc
    _ ≤ ∏_v : V,K^(1/(Fintype.card V:ℝ)) := by
      apply prod_le_prod₀ (fun v _ => diagonalRoot_nonneg L hd (F v))
      intro v _
      exact Real.rpow_le_rpow (hd _) (hF v) (by positivity)
    _ = K := by
      rw [prod_const,card_univ,←Real.rpow_mul_natCast hK]
      rw [one_div_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),Real.rpow_one]

lemma positiveLaw_const {X : Type*} (L : (X → ℝ) →ₗ[ℝ] ℝ) (c : ℝ) : L (fun _ => c)=c*L (fun _ => 1) := by
  rw [show (fun _ : X => c)=c • (fun _ : X => (1:ℝ)) by ext; simp]
  exact L.map_smul c (fun _ => (1:ℝ))

section Mixed

variable {J : Type} [Fintype J] [DecidableEq J] (p : J → ℕ) [∀j,Fact (p j).Prime]

lemma actualMixedLaw_freeze (hp : ∀j,tupleMassThreshold≤(p j:ℝ)) (B : Finset J)
    (F : (TupleVertex → ResidueSpace p) → ℝ) :
    actualMixedLaw p B (fun z => productTupleLaw p (fun x => F (fun v => freezeCoordinates B (z v) (x v))))=
      actualMixedLaw p B F := by
  exact tensorLaw_freeze (fun j => if j∈B then tupleExceptionalLaw (p:=p j) else tupleLaw (p:=p j))
    (fun j => tupleLaw (p:=p j)) B (fun j => tupleLaw_probability (hp j))
    (fun j hj => ite_eq_right hj) F

lemma actualMixedLaw_transfer (hp : ∀j,tupleMassThreshold≤(p j:ℝ))
    (href : ∀j,tupleReflectionThreshold≤(p j:ℝ)) (B : Finset J)
    (F : TupleVertex → ResidueSpace p → ℝ) (K : ℝ) (hK : 0≤K)
    (hF : ∀(v : TupleVertex) (z : ResidueSpace p),
      diagonalIntegral (productTupleLaw p) (fun x => F v (freezeCoordinates B z x))≤K) :
    |multilinearIntegral (actualMixedLaw p B) F|≤exceptionalProduct p B*K := by
  unfold multilinearIntegral
  rw [←actualMixedLaw_freeze p hp B]
  apply (positiveLaw_abs _ (actualMixedLaw_nonneg p B) _).trans
  calc
    _ ≤ actualMixedLaw p B (fun _ => K) := by
      apply positiveLaw_mono _ (actualMixedLaw_nonneg p B)
      intro z
      exact signedHolder_uniform_bound _ (productTupleLaw_diagonal_nonneg p href)
        (productTupleLaw_signed_holder p href) (fun v x => F v (freezeCoordinates B (z v) x)) K hK
        (fun v => hF v (z v))
    _ = _ := by rw [positiveLaw_const,actualMixedLaw_mass p hp]; ring

end Mixed

lemma source_mixed_transfer (M : ℕ) [NeZero M] (hM2 : 2≤M) :
    ∃C : ℝ,0<C ∧ ∀ᶠ N : ℕ in atTop,
      ∀{J : Type} [Fintype J] [DecidableEq J] (p : J → ℕ) [∀j,Fact (p j).Prime],
      Function.Injective p → (∀j,max tupleMassThreshold tupleConditionalThreshold≤(p j:ℝ)) →
      (∀j,tupleReflectionThreshold≤(p j:ℝ)) → (∀j,M.Coprime (p j)) →
      ∀(B : Finset J),(∏j∈B,p j:ℝ)≤(N:ℝ)^(sourceTau (Fintype.card TupleVertex)) →
      ∀(s : TupleVertex → ZMod M) (A : Finset ℕ),A⊆range N → NatSquareFree A →
      ∀K : ℝ,0≤K →
      (∀A' : Finset ℕ,A'⊆range (childLength N (M*(∏j∈B,p j))) → NatSquareFree A' →
        setFunctional p (childLength N (M*(∏j∈B,p j)))
          (powerCutoff (childLength N (M*(∏j∈B,p j))) sourceBeta) A'≤K) →
      |multilinearIntegral (actualMixedLaw p B)
        (fun v => actualTruncatedLift p N (powerCutoff N sourceBeta) (smallResidueInput M A (s v)))|≤
      exceptionalProduct p B*(transferFactor (Fintype.card TupleVertex) M N*K+C*(N:ℝ)^(-sourceSigma (Fintype.card TupleVertex))) := by
  obtain ⟨C,hC,hb⟩ := source_actual_fiber_transfer M hM2
  refine ⟨C,hC,?_⟩
  filter_upwards [hb] with N hb
  intro J _ _ p _ hinj hp href hcop B hB s A hA hfree K hK hchild
  exact actualMixedLaw_transfer p (fun j => (le_max_left _ _).trans (hp j)) href B _ _
    (add_nonneg (mul_nonneg (transferFactor_nonneg _ _ _) hK) (mul_nonneg hC.le (Real.rpow_nonneg (Nat.cast_nonneg N) _)))
    (fun v z => hb p hinj (fun j => (le_max_right _ _).trans (hp j)) href hcop B hB (s v) z A hA hfree K hK hchild)

end SquareDifference

end

end OAI



/- Adapted from OpenAI math, Apache-2.0, revision 231fff3d84657fd4e36282e32c099d048bbe6b68.
   Original module: OAI.Combinatorics.SquareDifference.SmallGood. -/

namespace OAI

section

open Finset

open scoped BigOperators

namespace SquareDifference

lemma exists_small_strict_steps (p : ℕ) [Fact p.Prime] :
    ∃δ : ℕ → ZMod (smallQuadraticModulus p),(∀j,smallStrict p (δ j)) ∧ ∑j∈range 24,δ j=0 := by
  by_cases h2 : p=2
  · subst p
    refine ⟨fun _ => 1,fun j => ?_,?_⟩
    · simp only [smallStrict,ite_true]
    · simp only [sum_const,card_range,nsmul_eq_mul,mul_one]
      change (24 : ZMod 8)=0
      decide
  · let e : ZMod (smallQuadraticModulus p) ≃+* ZMod p := RingEquiv.cast (ite_eq_right h2)
    obtain ⟨δ,hδ,h0⟩ := exists_strict_square_steps p
    refine ⟨fun j => e.symm (δ j),?_,?_⟩
    · intro j
      simp only [smallStrict,h2,ite_false]
      refine ⟨fun he => (hδ j).1 (e.symm.injective (he.trans e.symm.map_zero.symm)),?_⟩
      obtain ⟨a,ha⟩ := (hδ j).2
      exact ⟨e.symm a,by rw [ha,map_mul]⟩
    · rw [←map_sum,h0,map_zero]

section Small

variable {S : Type*} [Fintype S] [instDecidableEqS : DecidableEq S] (ps : S → ℕ) [∀s,Fact (ps s).Prime]

lemma smallModulus_pos {S : Type*}
    [Fintype S]
    [DecidableEq S]
    (ps : S → ℕ)
    [∀ (s : S), Fact (Nat.Prime (ps s))] : 0<smallModulus ps := prod_pos (fun s _ => smallQuadraticModulus_pos (Fact.out : (ps s).Prime))

noncomputable def smallResidueEquiv (hinj : Function.Injective ps) :
    ZMod (smallModulus ps) ≃+* (∀s,ZMod (smallQuadraticModulus (ps s))) :=
  ZMod.prodEquivPi _ (smallQuadraticModuli_pairwise ps (fun _ => Fact.out) hinj)

lemma smallResidueEquiv_apply (hinj : Function.Injective ps) (x : ZMod (smallModulus ps)) (s : S) :
    smallResidueEquiv ps hinj x s=smallProjection ps s x := by
  exact ZMod.prodEquivPi_apply (fun s => smallQuadraticModulus (ps s))
    (smallQuadraticModuli_pairwise ps (fun _ => Fact.out) hinj) x s

lemma exists_small_product_steps (hinj : Function.Injective ps) :
    ∃δ : ℕ → ZMod (smallModulus ps),(∀j s,smallStrict (ps s) (smallProjection ps s (δ j))) ∧ ∑j∈range 24,δ j=0 := by
  classical
  choose δ hδ hs using fun s => exists_small_strict_steps (ps s)
  let e := smallResidueEquiv ps hinj
  refine ⟨fun j => e.symm (fun s => δ s j),?_,?_⟩
  · intro j s
    rw [←smallResidueEquiv_apply ps hinj]
    change smallStrict (ps s) (e (e.symm (fun s => δ s j)) s)
    rw [e.apply_symm_apply]
    exact hδ s j
  · apply e.injective
    rw [map_sum,map_zero]
    simp only [e.apply_symm_apply]
    funext s
    simp only [Finset.sum_apply,Pi.zero_apply]
    exact hs s

noncomputable def goodSmallAssignment (s : TupleVertex → ZMod (smallModulus ps)) : Prop :=
  ∀k<24,smallStrictPair ps (s (cycleVertex k)) (s (cycleVertex (k+1)))

lemma exists_goodSmallAssignment (hinj : Function.Injective ps) : ∃s,goodSmallAssignment ps s := by
  obtain ⟨δ,hδ,hδ0⟩ := exists_small_product_steps ps hinj
  obtain ⟨s,hs⟩ := exists_cyclic_labels (fun j : Fin 24 => cycleVertex j.val) cycleVertex_fin_injective δ hδ0
  refine ⟨s,fun k hk i => ?_⟩
  have hh := hs (⟨k,hk⟩ : Fin 24)
  rw [cycleVertex_fin_successor] at hh
  change s (cycleVertex (k+1))-s (cycleVertex k)=δ k at hh
  rw [hh]
  exact hδ k i

noncomputable def goodSmallExpectation : ℝ := by
  classical
  letI : NeZero (smallModulus ps) := ⟨(smallModulus_pos ps).ne'⟩
  exact 𝔼 s : TupleVertex → ZMod (smallModulus ps),if goodSmallAssignment ps s then (1:ℝ) else 0

private theorem good_probability_exists : ∃ x : ℝ, x = goodSmallExpectation ps := ⟨_,rfl⟩

noncomputable def goodSmallProbability : ℝ := Classical.choose (good_probability_exists ps)

lemma goodSmallProbability_spec : goodSmallProbability ps = goodSmallExpectation ps :=
  Classical.choose_spec (good_probability_exists ps)

private lemma positive_probability_of_eq {X : Type*} [Fintype X] [Nonempty X]
    (P : X → Prop) [DecidablePred P] (e : ℝ)
    (he : (𝔼 x, if P x then (1:ℝ) else 0) = e) (hP : ∃ x, P x) : 0 < e := by
  rw [← he]
  exact uniform_event_positive P hP

lemma goodSmallProbability_pos (hinj : Function.Injective ps) : 0<goodSmallProbability ps := by
  classical
  letI : NeZero (smallModulus ps) := ⟨(smallModulus_pos ps).ne'⟩
  rw [goodSmallProbability_spec]
  generalize he : goodSmallExpectation ps = e
  exact @positive_probability_of_eq (TupleVertex → ZMod (smallModulus ps)) _ ⟨fun _ => 0⟩
    (goodSmallAssignment ps) (Classical.decPred _) e he (exists_goodSmallAssignment ps hinj)

lemma goodSmallProbability_le_one : goodSmallProbability ps≤1 := by
  classical
  let : NeZero (smallModulus ps) := ⟨(smallModulus_pos ps).ne'⟩
  rw [goodSmallProbability_spec]
  change (𝔼 s : TupleVertex → ZMod (smallModulus ps),if goodSmallAssignment ps s then (1:ℝ) else 0)≤1
  calc
    _ ≤ 𝔼 _s : TupleVertex → ZMod (smallModulus ps),(1:ℝ) := expect_le_expect (fun _ _ => by split_ifs <;> norm_num)
    _ = 1 := Fintype.expect_const 1

end Small

end SquareDifference

end

end OAI



/- Adapted from OpenAI math, Apache-2.0, revision 231fff3d84657fd4e36282e32c099d048bbe6b68.
   Original module: OAI.Combinatorics.SquareDifference.FunctionalSplit. -/

namespace OAI

section

open Finset

open scoped BigOperators

namespace SquareDifference

open LiftTheory.SquareDifference

lemma multilinear_exceptional_bound {J V : Type*} [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V]
    {X : J → Type*} [∀j,Fintype (X j)] [∀j,DecidableEq (X j)]
    (L E : ∀j,((V → X j) → ℝ) →ₗ[ℝ] ℝ) (hL : ∀j,L j (fun _ => 1)=1)
    (G : ∀j,((V → X j) → ℝ) →ₗ[ℝ] ℝ) (eta : J → ℝ)
    (heta : ∀j,eta j∈Set.Icc (0:ℝ) 1)
    (hdec : ∀j,L j-E j=(1-eta j) • G j) (F : V → (∀j,X j) → ℝ) :
    |multilinearIntegral (tensorLaw L) F|≤|multilinearIntegral (tensorLaw G) F|+
      ∑B∈(univ : Finset (Finset J)).erase ∅,|multilinearIntegral (mixedTensorLaw L E B) F| :=
  tensorLaw_exceptional_bound L E hL G eta heta hdec (fun z => ∏v,F v (z v))

lemma tuple_multilinear_exceptional_bound {J : Type} [Fintype J] [DecidableEq J]
    (p : J → ℕ) [∀j,Fact (p j).Prime]
    (L E : ∀j,((TupleVertex → ZMod (p j)) → ℝ) →ₗ[ℝ] ℝ)
    (hL : ∀j,L j (fun _ => 1)=1)
    (G : ∀j,((TupleVertex → ZMod (p j)) → ℝ) →ₗ[ℝ] ℝ) (eta : J → ℝ)
    (heta : ∀j,eta j∈Set.Icc (0:ℝ) 1)
    (hdec : ∀j,L j-E j=(1-eta j) • G j) (F : TupleVertex → ResidueSpace p → ℝ) :
    |multilinearIntegral (tensorLaw L) F|≤|multilinearIntegral (tensorLaw G) F|+
      ∑B∈(univ : Finset (Finset J)).erase ∅,|multilinearIntegral (mixedTensorLaw L E B) F| :=
  multilinear_exceptional_bound L E hL G eta heta hdec F

section Average

variable {J : Type} [Fintype J] [DecidableEq J] (p : J → ℕ) [∀j,Fact (p j).Prime]

lemma actualLift_expect {I : Type*} [Fintype I] (N Q : ℕ) (f : I → ℕ → ℝ) (x : ResidueSpace p) :
    actualTruncatedLift p N Q (fun n => 𝔼 i,f i n) x=(𝔼 i,actualTruncatedLift p N Q (f i) x) := by
  change (∑U∈liftSupportFamily p Q,(N:ℝ)⁻¹*∑n∈range N,(𝔼 i,f i n)*LiftTheory.SquareDifference.exactGate p U (x-fun j => (n:ZMod (p j))))=_
  simp_rw [expect_mul]
  simp_rw [←expect_sum_comm,mul_expect]
  rw [←expect_sum_comm]
  rfl

lemma setFunctional_small_average (N Q M : ℕ) [NeZero M] (A : Finset ℕ) :
    setFunctional p N Q A=𝔼 s : TupleVertex → ZMod M,
      multilinearIntegral (productTupleLaw p) (fun v => actualTruncatedLift p N Q (smallResidueInput M A (s v))) := by
  have he (x : ResidueSpace p) : actualTruncatedLift p N Q (natIndicator A) x=
      𝔼 s : ZMod M,actualTruncatedLift p N Q (smallResidueInput M A s) x := by
    rw [←actualLift_expect]
    simp only [smallResidueInput_average]
  change multilinearIntegral (productTupleLaw p) (fun _ => actualTruncatedLift p N Q (natIndicator A))=_
  rw [show actualTruncatedLift p N Q (natIndicator A)=(fun x => 𝔼 s : ZMod M,actualTruncatedLift p N Q (smallResidueInput M A s) x) from funext he]
  simpa only [one_mul,one_pow] using multilinearIntegral_scale_expect
    (I:=ZMod M) (productTupleLaw p) (fun (_v : TupleVertex) (s : ZMod M) (x : ResidueSpace p) => actualTruncatedLift p N Q (smallResidueInput M A s) x) 1

lemma actualMixedLaw_empty : actualMixedLaw p ∅=productTupleLaw p := by
  rw [actualMixedLaw,mixedTensorLaw_empty]
  rfl

lemma actual_exceptional_bound (hp : ∀j,tupleMassThreshold≤(p j:ℝ))
    (heta : ∀j,tupleEta (p j)≤1) (F : TupleVertex → ResidueSpace p → ℝ) :
    |multilinearIntegral (productTupleLaw p) F|≤
      |multilinearIntegral (tensorLaw (fun j => tupleGoodLaw (p:=p j))) F|+
      ∑B∈(univ : Finset (Finset J)).erase ∅,|multilinearIntegral (actualMixedLaw p B) F| := by
  exact tuple_multilinear_exceptional_bound p (fun j => tupleLaw (p:=p j)) (fun j => tupleExceptionalLaw (p:=p j))
    (fun j => tupleLaw_probability (p:=p j) (hp j)) (fun j => tupleGoodLaw (p:=p j)) (fun j => tupleEta (p j))
    (fun j => ⟨tupleEta_nonneg (p j),heta j⟩)
    (fun j => sub_eq_iff_eq_add.mpr (tupleLaw_decomposition (p:=p j) (hp j))) F

end Average

lemma event_average_bound {I : Type*} [Fintype I] [Nonempty I] (P : I → Prop) [DecidablePred P]
    (F : I → ℝ) (G B : ℝ) (hg : ∀i,P i → |F i|≤G) (hb : ∀i,¬P i → |F i|≤B) :
    |𝔼 i,F i|≤(𝔼 i,if P i then (1:ℝ) else 0)*G+(1-(𝔼 i,if P i then (1:ℝ) else 0))*B := by
  apply (abs_expect_le _ _).trans
  calc
    _ ≤ 𝔼 i : I,((if P i then (1:ℝ) else 0)*G+(1-(if P i then (1:ℝ) else 0))*B) := by
      apply expect_le_expect
      intro i _
      split_ifs with hi
      · simpa only [one_mul,sub_self,zero_mul,add_zero] using hg i hi
      · simpa only [zero_mul,sub_zero,one_mul,zero_add] using hb i hi
    _ = _ := by rw [expect_add_distrib,←expect_mul,←expect_mul,expect_sub_distrib,Fintype.expect_const]

end SquareDifference

end

end OAI

