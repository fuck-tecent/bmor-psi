import Mathlib
import Conjectures.Goldbach.PolynomialEighthMomentSupport.Cartier
import Conjectures.Goldbach.PolynomialEighthMomentSupport.Congruences
import Conjectures.Goldbach.PolynomialEighthMomentSupport.Extraction
import Conjectures.Goldbach.PolynomialEighthMomentSupport.Frobenius
import Conjectures.Goldbach.PolynomialEighthMomentSupport.Sampling
import Conjectures.Goldbach.PolynomialEighthMomentSupport.Specialization

-- CartierShift
section
/-!
A monomial shift exposes a nonzero Cartier component. The single-variable
argument is an interpolation identity for arbitrary operators. For repeated
entries of a list we also use the p-closedness of the descended derivations.
-/
namespace Cartier
open Filter Finset Polynomial
noncomputable section

section Interpolation
variable (p : ℕ) [Fact p.Prime]

private def w (a : ZMod p) : Polynomial (ZMod p) :=
  1 - (X + C a)^(p-1)

private theorem sum_weights : (∑ a : ZMod p, w p a) = 1 := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ (Function.injective_id (α := ZMod p))
  · intro i
    rw [eval_finsetSum,sum_eq_single (-i)]
    · simp [w,show p-1 ≠ 0 by omega]
    · intro j _ h
      have hj : i + j ≠ 0 := fun e => h (eq_neg_of_add_eq_zero_left (add_comm j i ▸ e))
      simp [w,ZMod.pow_card_sub_one_eq_one hj]
    · simp
  · rw [ZMod.card,natDegree_one]
    refine max_lt ((natDegree_sum_le_of_forall_le _ (w p) (n := p-1) ?_).trans_lt
      (by omega)) (by omega)
    intro a _
    unfold w
    apply (natDegree_sub_le _ _).trans
    rw [natDegree_one,natDegree_pow,natDegree_X_add_C,mul_one]
    omega

variable {A : Type} [CommRing A] [CharP A p]

theorem one_shift (D : Derivation ℤ A A) (u : A) (hu : IsUnit u) (hd : D u = u)
    (x : A) (hx : x ≠ 0) : ∃ k : ℕ, k < p ∧ one p D (u^k * x) ≠ 0 := by
  let _ : Algebra (ZMod p) A := ZMod.algebra A p
  let T : Module.End (ZMod p) A := D.toLinearMap.toAddMonoidHom.toZModLinearMap p
  have hp : (∑ a : ZMod p, (aeval T (w p a)) x) = x := by
    have h := congrArg (fun b : Module.End (ZMod p) A => b x)
      (congrArg (aeval T) (sum_weights p))
    simpa only [map_sum,map_one,LinearMap.sum_apply,one_apply_eq_self] using h
  obtain ⟨a,_,ha⟩ := exists_ne_zero_of_sum_ne_zero (hp.trans_ne hx)
  let k := a.val
  refine ⟨k,a.val_lt,?_⟩
  let T' := T + algebraMap (ZMod p) (Module.End (ZMod p) A) a
  have he : D (u^k) = (k : A) * u^k := by
    cases k with
    | zero => simp [D.map_one_eq_zero]
    | succ m =>
      rw [D.leibniz_pow,nsmul_eq_mul,smul_eq_mul,hd,Nat.add_sub_cancel,← pow_succ]
  have hs : Function.Semiconj (fun y => u^k*y) T' D := by
    intro y
    have h : algebraMap (ZMod p) A a = (k : A) := by
      rw [← map_natCast (algebraMap (ZMod p) A),ZMod.natCast_zmod_val]
    change u^k * (T' y) = D (u^k * y)
    rw [D.leibniz,he,smul_eq_mul,smul_eq_mul]
    unfold T'
    rw [LinearMap.add_apply,Module.algebraMap_end_apply,Algebra.smul_def,h]
    change u^k * (D y + (k : A) * y) = _
    ring
  have h : one p D (u^k * x) = u^k * (aeval T (w p a)) x := by
    rw [one,w,map_sub,map_one,map_pow,map_add,aeval_X,aeval_C,LinearMap.sub_apply,
      one_apply_eq_self,pow_apply_eq_iterate,mul_sub]
    exact congrArg (fun y => u^k*x - y) ((hs.iterate_right (p-1)) x).symm
  rw [h]
  exact fun h0 => ha ((hu.pow _).mul_left_cancel (h0.trans (mul_zero _).symm))

end Interpolation
section Several
variable {A I K : Type} [CommRing A] (p : ℕ) (D : I → Derivation ℤ A A)

theorem run_mul_on (L : List I) {a : A} (ha : ∀ i ∈ L, D i a = 0) (x : A) :
    run p D L (a * x) = a * run p D L x := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    rw [run_cons,run_cons,ih (fun j h => ha _ (List.mem_cons_of_mem _ h)),
      one_mul_const p (D i) (ha i List.mem_cons_self)]

variable [Fintype K] [Fact p.Prime] [CharP A p]

theorem run_shift (ι : K → I) (u : K → A) (hu : ∀ j, IsUnit (u j))
    (hd : ∀ j, D (ι j) (u j) = u j)
    (ho : ∀ j l, l ≠ j → D (ι l) (u j) = 0)
    (cd : ∀ i j x, D i (D j x) = D j (D i x))
    (hp : ∀ i x, (D i)^[p] x = D i x)
    (L : List K) (x : A) (hx : x ≠ 0) :
    ∃ a : K → ℕ, (∀ j, a j < p) ∧ (∀ j ∉ L, a j = 0) ∧
      run p D (L.map ι) ((∏ j, u j ^ a j) * x) ≠ 0 := by
  classical
  induction L with
  | nil =>
    refine ⟨fun _ => 0,fun _ => (Fact.out : p.Prime).pos,fun _ _ => rfl,?_⟩
    simpa using hx
  | cons i L ih =>
    obtain ⟨a,ha,h0,hx'⟩ := ih
    rw [List.map_cons]
    by_cases hi : i ∈ L
    · refine ⟨a,ha,fun j h => h0 _ (fun h' => h (List.mem_cons_of_mem _ h')),?_⟩
      rw [run_cons,one_const p _ _ (deriv_run p D cd hp (L.map ι) (ι i)
        (List.mem_map_of_mem hi) _)]
      exact hx'
    obtain ⟨k,hk,he⟩ := one_shift p _ _ (hu i) (hd i) _ hx'
    let b := Function.update a i k
    have hprod : (∏ j, u j ^ b j) = u i ^ k * (∏ j, u j ^ a j) := by
      conv_lhs => rw [← Finset.mul_prod_erase univ _ (mem_univ i)]
      conv_rhs => rhs; rw [← Finset.mul_prod_erase univ _ (mem_univ i),h0 i hi,
        pow_zero,one_mul]
      rw [show b i = k from Function.update_self ..]
      congr 1
      apply prod_congr rfl
      intro j hj
      rw [show b j = a j from Function.update_of_ne (mem_erase.mp hj).1 ..]
    refine ⟨b,?_,?_,?_⟩
    · intro j
      by_cases h : j = i
      · simpa [b,h] using hk
      · simpa [b,h] using ha j
    · intro j h
      obtain ⟨h,h'⟩ := not_or.mp (mt List.mem_cons.mpr h)
      simp [b,h,h0 j h']
    · rw [run_cons,hprod,mul_assoc,run_mul_on p D (L.map ι)]
      · exact he
      · intro j hj
        obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hj
        have hne : l ≠ i := fun e => hi (e ▸ hl)
        rw [Derivation.leibniz_pow,ho i l hne,smul_zero,smul_zero]
end Several

section Model
variable {F H I K : Type} [Field H] [Field F] [Algebra F H] [CharZero H]
    [Fintype I] [Fintype K] [DecidableEq I] {t : I → H}
    {X : Set H} {S : Subalgebra ℤ H}

omit [CharZero H] in
theorem red_zero_iff (p : ℕ) (y : S) : red S p y = 0 ↔ small S p (y : H) := by
  rw [← map_zero (red S p)]
  constructor
  · intro h
    have h' := small_of_red p y 0 h
    rw [Subalgebra.coe_zero,sub_zero] at h'
    exact h'
  · rintro ⟨z,hz,e⟩
    rw [red_eq,sub_zero]
    refine ⟨⟨z,hz⟩,Subtype.ext ?_⟩
    change (y : H) = S.val ((p : S)*⟨z,hz⟩)
    rw [map_mul,map_natCast]
    exact e

theorem shift_once (h : IsTranscendenceBasis F t) (m : Model F t t X S)
    (hi : ∀ i, (t i)⁻¹ ∈ S) (ι : K → I) (hι : Function.Injective ι)
    (L : List K) (p : ℕ) [Fact p.Prime] (x : H) :
    ∃ a : K → ℕ, (∀ j, a j < p) ∧
      (x ∈ S → small S p (run p (sys h) (L.map ι) ((∏ j, t (ι j) ^ a j) * x)) →
        small S p x) := by
  by_cases hx : x ∈ S
  · by_cases hs : small S p x
    · exact ⟨fun _ => 0,fun _ => (Fact.out : p.Prime).pos,fun _ _ => hs⟩
    let y : S := ⟨x,hx⟩
    have hn : red S p y ≠ 0 := mt (red_zero_iff p y).mp hs
    have : Nontrivial (modRing S p) := ⟨_,_,hn⟩
    have := red_char (A:=S) p
    let v (j : K) : S := (unitS m h hi (ι j) : S)
    let u (j : K) := red S p (v j)
    have hu (j : K) : IsUnit (u j) := (unitS m h hi (ι j)).isUnit.map _
    have hd (j : K) : onRed m h p (ι j) (u j) = u j := by
      unfold u
      rw [onRed_apply]
      exact congrArg (red S p) (Subtype.ext ((euler_apply h (ι j) (ι j)).trans (ite_eq_left rfl)))
    have ho (j l : K) (hne : l ≠ j) : onRed m h p (ι l) (u j) = 0 := by
      unfold u
      rw [onRed_apply,← map_zero (red S p)]
      exact congrArg (red S p) (Subtype.ext ((euler_apply h (ι l) (ι j)).trans
        (ite_eq_right (fun e => hne (hι e)))))
    obtain ⟨a,ha,_,he⟩ := run_shift p (onRed m h p) ι u hu hd ho
      (onRed_commute m h p) (onRed_pow m h p) L (red S p y) hn
    refine ⟨a,ha,?_⟩
    intro _ hr
    exfalso
    apply he
    let z : S := (∏ j, v j ^ a j) * y
    have hz : red S p z = (∏ j, u j ^ a j) * red S p y := by
      unfold z
      rw [map_mul,map_prod]
      simp only [map_pow,u]
    have hz' : (z : H) = (∏ j, t (ι j) ^ a j) * x := by
      change S.val ((∏ j, v j ^ a j) * y) = _
      rw [map_mul,map_prod]
      simp only [map_pow]
      rfl
    rw [← hz,← onRed_run,red_zero_iff,inS_run,hz']
    exact hr
  · exact ⟨fun _ => 0,fun _ => (Fact.out : p.Prime).pos,fun h => (hx h).elim⟩
end Model

theorem shift_ce {F H I K : Type} [Field H] [Field F] [Algebra F H] [CharZero H]
    [Fintype I] [Fintype K] [DecidableEq I] [Algebra ℚ H] [Algebra.EssFiniteType ℚ H]
    {t : I → H} (h : IsTranscendenceBasis F t) (ι : K → I) (hι : Function.Injective ι)
    (L : List K) (P : ℕ → ℕ) (hp : ∀ n, (P n).Prime) (ht : Tendsto P atTop atTop)
    (f : ℕ → H) (hf : CE.Bounded f) (hn : ¬ CE.Vanish P f) :
    ∃ i : ℕ → K → ℕ, (∀ n j, i n j < P n) ∧
      ¬ CE.Vanish P (proj h (L.map ι) P (fun n => (∏ j, t (ι j) ^ i n j) * f n)) := by
  obtain ⟨U,hU,hf⟩ := hf
  obtain ⟨V,hV,full⟩ := CE.full_exists H
  let W := Algebra.adjoin ℤ (Set.range fun j => (t j)⁻¹)
  have hW : W.FG := Subalgebra.fg_def.mpr ⟨_,Set.finite_range _,rfl⟩
  obtain ⟨X,S,hS,hl,m⟩ := model_exists h h ((U ⊔ V) ⊔ W) ((hU.sup hV).sup hW)
  have hs : CE.Full S := full.mono (le_sup_right.trans (le_sup_left.trans hl))
  have hi (j) : (t j)⁻¹ ∈ S := (le_sup_right.trans hl) (Algebra.subset_adjoin ⟨j,rfl⟩)
  have hx : ∀ᶠ n in atTop, f n ∈ S := hf.mono (fun _ hn =>
    (le_sup_left.trans (le_sup_left.trans hl)) hn)
  choose i hi' he using fun n =>
    let _ : Fact (P n).Prime := ⟨hp n⟩
    shift_once h m hi ι hι L (P n) (f n)
  refine ⟨i,hi',?_⟩
  intro hv
  apply hn
  have hmem : ∀ᶠ n in atTop,
      proj h (L.map ι) P (fun n => (∏ j, t (ι j) ^ i n j) * f n) n ∈ S := by
    filter_upwards [hx] with n hn
    exact run_mem (m.euler_stable h) (L.map ι) (P n) (S.mul_mem
      (S.prod_mem (fun j _ => S.pow_mem (m.le (m.left (ι j))) (i n j))) hn)
  refine ⟨S,hS,?_⟩
  filter_upwards [hx,hs.descend hS hp ht hmem hv] with n hf hg
  exact he n hf hg

end
end Cartier

end

-- CartierTower
section
namespace Cartier
open Filter
noncomputable section

variable {I K U F H : Type} [Field H] [CharZero H] [Field F] [Algebra F H]
    [Fintype K] [DecidableEq K] {z u v : K → H}
    (hz : IsTranscendenceBasis F z) (hu : IsTranscendenceBasis F u)
    (hv : IsTranscendenceBasis F v)

omit [DecidableEq K] in
theorem J_mul : J hz hu * J hu hv = J hz hv := by
  ext i j
  rw [Matrix.mul_apply]
  change (∑ k, J hz hu i k * (euler hu k (v j) / v j)) = euler hz i (v j) / v j
  rw [euler_expand hz hu i]
  simp only [Finset.sum_div,mul_div_assoc]

omit [Fintype K] in
theorem J_self : J hz hz = 1 := by
  ext i j
  rw [Matrix.one_apply]
  change euler hz i (z j) / z j = _
  rw [euler_apply]
  split
  · exact div_self (hz.1.ne_zero j)
  · exact zero_div _

theorem J_det_ne : (J hz hu).det ≠ 0 := by
  have h := congrArg Matrix.det ((J_mul hz hu hz).trans (J_self hz))
  rw [Matrix.det_mul,Matrix.det_one] at h
  exact fun e => zero_ne_one (by rw [e,zero_mul] at h; exact h)

section SumBasis
variable [Fintype I] [DecidableEq I] [Algebra ℚ F] [Algebra ℚ H] [IsScalarTower ℚ F H]
    {t : I → F}
    (ha : IsTranscendenceBasis ℚ (Sum.elim (algebraMap F H ∘ t) z))

theorem euler_right (j : K) (x : H) :
    euler ha (Sum.inr j) x = euler hz j x := by
  let b := Sum.elim (algebraMap F H ∘ t) z
  let d := sys ha (Sum.inr j) - sys hz j
  let W := Algebra.adjoin ℤ ({x} : Set H)
  have hw : W.FG := Subalgebra.fg_def.mpr ⟨_,Set.finite_singleton x,rfl⟩
  obtain ⟨X,S,_,hl,m⟩ := model_exists ha ha W hw
  have hb (i) : d (b i) = 0 := by
    change euler ha (Sum.inr j) (b i) - euler hz j (b i) = 0
    unfold b
    rw [euler_apply ha]
    cases i with
    | inl i => simp [Derivation.map_algebraMap]
    | inr i => simp [euler_apply]
  have hc (c : ℚ) : d (algebraMap ℚ H c) = 0 := by
    change euler ha (Sum.inr j) (algebraMap ℚ H c) -
      euler hz j (algebraMap ℚ H c) = 0
    rw [Derivation.map_algebraMap,IsScalarTower.algebraMap_apply ℚ F H,
      Derivation.map_algebraMap,sub_zero]
  exact sub_eq_zero.mp (m.kill S.val.toRingHom d hb (fun c _ => hc c)
    ⟨x,hl (Algebra.subset_adjoin rfl)⟩)

theorem proj_sum (M : List I) (L : List K) (P : ℕ → ℕ) (f : ℕ → H) :
    proj ha (M.map Sum.inl ++ L.map Sum.inr) P f =
      proj ha (M.map Sum.inl) P (proj hz L P f) := by
  funext n
  have h (j : K) : (⇑(euler ha (Sum.inr j))) = (⇑(euler hz j)) :=
    funext (euler_right hz ha j)
  simp only [proj,project,List.foldr_append,List.foldr_map,Function.comp_def,h]

end SumBasis

section Change
variable [Algebra ℚ H] [Fintype U] [DecidableEq U] {b c : U → H}
    (ha : IsTranscendenceBasis ℚ b) (hl : IsTranscendenceBasis ℚ c)

omit [CharZero H] [Algebra ℚ H] in
private theorem congr_pow {P : ℕ → ℕ} {x y : ℕ → H} (h : CE.Cong P x y)
    (hx : CE.Bounded x) (hy : CE.Bounded y) (q : ℕ) :
    CE.Cong P (fun n => x n ^ q) (fun n => y n ^ q) := by
  induction q with
  | zero => simp only [pow_zero]; exact CE.Cong.refl _ _
  | succ q ih =>
    simp only [pow_succ]
    exact ih.mul h (hy.pow _) hx

theorem twice_change (L : List K) (hL : ∀ i, i ∈ L)
    (N : List U) (hN : ∀ i, i ∈ N)
    (P : ℕ → ℕ) (hp : ∀ n, (P n).Prime) (T : ℕ → H) (hT : CE.Bounded T)
    (q : ℕ) (r s : H) :
    CE.Cong P (CE.twice hz ha L N P T q r s)
      (fun n => ((J hz hu).det ^ q * (J ha hl).det) ^ P n *
        CE.twice hu hl L N P T q (r / (J hz hu).det) (s / (J ha hl).det) n) := by
  let a := (J hz hu).det
  let d := (J ha hl).det
  let x := proj hz L P (fun _ => r)
  let y := proj hu L P (fun _ => r / a)
  have ha' : a ≠ 0 := J_det_ne hz hu
  have hd : d ≠ 0 := J_det_ne ha hl
  have hx : CE.Bounded x := bounded_proj hz L P _ (CE.Bounded.const _)
  have hy : CE.Bounded y := bounded_proj hu L P _ (CE.Bounded.const _)
  have hy' := ((CE.Bounded.const a).pow P).mul hy
  have hxy : CE.Cong P x (fun n => a ^ P n * y n) := by
    have h := change_ce hz hu L hL P hp _ (CE.Bounded.const (r/a))
    change CE.Cong P (proj hz L P (fun _ => a * (r/a))) _ at h
    rw [mul_div_cancel₀ _ ha'] at h
    exact h
  let F' := fun n => T n * (y n ^ q * (s/d))
  have hF : CE.Bounded F' := hT.mul ((hy.pow (fun _ => q)).mul (CE.Bounded.const _))
  have hq := (congr_pow hxy hx hy' q).mul (CE.Cong.refl P (fun _ => s))
    (hy'.pow _) (CE.Bounded.const s)
  have h := (CE.Cong.refl P T).mul hq hT ((hx.pow (fun _ => q)).mul (CE.Bounded.const _))
  have e : (fun n => T n * ((a ^ P n * y n) ^ q * s)) =
      fun n => (a ^ q) ^ P n * (d * F' n) := by
    funext n
    unfold F'
    rw [mul_pow,← pow_mul,Nat.mul_comm,pow_mul]
    field_simp
  rw [e] at h
  have e' : (fun n => (a ^ q * d) ^ P n *
      CE.twice hu hl L N P T q (r/a) (s/d) n) =
      fun n => (a ^ q) ^ P n * (d ^ P n * proj hl N P F' n) := by
    funext n
    rw [mul_pow,mul_assoc]
    rfl
  change CE.Cong P _ (fun n => (a ^ q * d) ^ P n *
    CE.twice hu hl L N P T q (r/a) (s/d) n)
  rw [e']
  exact (proj_cong ha N P _ _ h).trans
    ((mul_pow_ce ha N P _ _ ((CE.Bounded.const d).mul hF) (CE.Bounded.const (a^q))).trans
      ((CE.Cong.refl P (fun n => (a ^ q) ^ P n)).mul (change_ce ha hl N hN P hp F' hF)
        ((CE.Bounded.const (a^q)).pow P)
        (bounded_proj ha N P _ ((CE.Bounded.const d).mul hF))))

end Change

section Nonzero

omit [DecidableEq K] in
theorem vanish_proj (L : List K) (P : ℕ → ℕ) (f : ℕ → H) (hf : CE.Vanish P f) :
    CE.Vanish P (proj hz L P f) := by
  have h : CE.Cong P f (fun _ => 0) := by simpa only [CE.Cong,sub_zero] using hf
  exact (proj_cong hz L P _ _ h).vanish
    (CE.Vanish.of_eq_zero (Eventually.of_forall fun n => run_zero (P n) (sys hz) L))

omit [CharZero H] in
private theorem van_deriv_pow (d : Derivation F H H) (P : ℕ → ℕ)
    (x : ℕ → H) (hx : CE.Bounded x) (hd : CE.Vanish P (fun n => d (x n))) (q : ℕ) :
    CE.Vanish P (fun n => d (x n ^ q)) := by
  induction q with
  | zero => exact CE.Vanish.of_eq_zero (Eventually.of_forall fun _ => by
      rw [pow_zero,d.map_one_eq_zero])
  | succ q ih =>
    have h := (hd.mul (hx.pow (fun _ => q))).add (ih.mul hx)
    convert h using 1
    funext n
    rw [pow_succ,d.leibniz,smul_eq_mul,smul_eq_mul]
    ring

variable [Fintype I] [DecidableEq I] [Algebra ℚ F] [Algebra ℚ H] [IsScalarTower ℚ F H]
    {t : I → F}
    (ha : IsTranscendenceBasis ℚ (Sum.elim (algebraMap F H ∘ t) z))
variable [Algebra.EssFiniteType ℚ H]

theorem twice_nonzero (L : List K) (hL : ∀ i, i ∈ L)
    (M : List I) (P : ℕ → ℕ) (hp : ∀ n, (P n).Prime) (ht : Tendsto P atTop atTop)
    (q : ℕ) (g : H) (hg : ¬ CE.Vanish P
      (proj ha (M.map Sum.inl ++ L.map Sum.inr) P (fun _ => g)))
    (A : F) (hA : A ≠ 0) :
    ∃ i : ℕ → I → ℕ, (∀ n j, i n j < P n) ∧
      ¬ CE.Vanish P (CE.twice hz ha L (M.map Sum.inl ++ L.map Sum.inr)
        P (CE.shift (algebraMap F H ∘ t) i) q
        (algebraMap F H A * g) (algebraMap F H A * g)) := by
  let r := algebraMap F H A * g
  let x := proj hz L P (fun _ => r)
  have hx : CE.Bounded x := bounded_proj hz L P _ (CE.Bounded.const r)
  have hn : ¬ CE.Vanish P x := by
    intro hv
    have h' := hv.mul (CE.Bounded.const (algebraMap F H A)⁻¹)
    have e : (fun n => x n * (algebraMap F H A)⁻¹) = proj hz L P (fun _ => g) := by
      have ha' := mul_ground hz L P (fun _ => g) (fun _ => A)
      unfold x r
      rw [ha']
      funext n
      dsimp only
      rw [mul_comm (algebraMap F H A),mul_inv_cancel_right₀ ((map_ne_zero (algebraMap F H)).mpr hA)]
    rw [e] at h'
    apply hg
    rw [proj_sum hz ha]
    exact vanish_proj ha _ P _ h'
  have hne : ¬ CE.Vanish P (fun n => x n ^ (q+1)) :=
    mt (CE.Vanish.of_pow hp ht hx (q+1)) hn
  obtain ⟨i,hi,he⟩ := shift_ce ha Sum.inl Sum.inl_injective M P hp ht _
    (hx.pow (fun _ => q+1)) hne
  refine ⟨i,hi,?_⟩
  let T := CE.shift (algebraMap F H ∘ t) i
  let a := CE.shift t i
  have hT : (fun n => algebraMap F H (a n)) = T := by
    funext n
    simp only [a,T,CE.shift,map_prod,map_pow,Function.comp_apply]
  have hpow := mul_proj_ce hz L P (fun _ => r) (fun n => x n ^ q)
    (CE.Bounded.const r) (fun j => van_deriv_pow (euler hz j) P x hx
      (deriv_proj_ce hz L hL P hp _ (CE.Bounded.const r) j) q)
  have h := (CE.Cong.refl P T).mul hpow (CE.bounded_shift _ _)
      (bounded_proj hz L P _ ((hx.pow (fun _ => q)).mul (CE.Bounded.const r)))
  have eq : (fun n => T n * (x n ^ q * proj hz L P (fun _ => r) n)) =
      (fun n => T n * x n ^ (q+1)) := by
    funext n
    rw [pow_succ]
  rw [eq] at h
  intro hv
  unfold CE.twice at hv
  rw [proj_sum hz ha] at hv
  have hgr := mul_ground hz L P (fun n => x n ^ q * r) a
  simp only [congrFun hT] at hgr
  rw [hgr] at hv
  exact he ((proj_cong ha (M.map Sum.inl) P _ _ h).symm.vanish hv)

end Nonzero

end
end Cartier

end

-- CSpread
section
namespace CE
open Filter
noncomputable section
open scoped Classical
variable {F H I J : Type} [Field F] [Field H] [CharZero F] [CharZero H] [Algebra F H]
  [Algebra ℚ F] [Algebra ℚ H] [IsScalarTower ℚ F H] [Algebra.EssFiniteType ℚ H]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {t : I → F} {z : J → H}
  {P : ℕ → ℕ}

theorem spread (hz : IsTranscendenceBasis F z)
    (ha : IsTranscendenceBasis ℚ (Sum.elim (algebraMap F H ∘ t) z))
    (L : List J) (hL : ∀ i, i ∈ L) (M : List I) (hM : ∀ i, i ∈ M)
    (hp : ∀ n, (P n).Prime) (ht : Tendsto P atTop atTop) (q : ℕ) (g : H)
    (hg : ¬ Vanish P (Cartier.proj ha (M.map Sum.inl ++ L.map Sum.inr) P (fun _ => g)))
    (bad : AbsoluteValue H ℝ → H → Prop)
    (hgood : ∀ v x, bad v x → IsNonarchimedean v ∧
      (∀ a : ℚ, a ≠ 0 → v (algebraMap ℚ H a) = 1))
    (hmono : ∀ v x y, bad v x → v x ≤ v y → bad v y)
    (hlocal : ∀ v x, x ≠ 0 → bad v x →
      ∃ A ∈ Algebra.adjoin ℤ (Set.range t), A ≠ 0 ∧
        ∀ B ∈ Algebra.adjoin ℤ (Set.range t), B ≠ 0 →
        ∀ i : ℕ → I → ℕ, (∀ n j, i n j < P n) →
          Small P v (fun n => twice hz ha L (M.map Sum.inl ++ L.map Sum.inr) P
            (shift (algebraMap F H ∘ t) i) q (algebraMap F H (A*B) * g)
              (algebraMap F H (A*B) * g) n * x⁻¹^P n)) :
    ∃ f : H, f ≠ 0 ∧ ∀ v, ¬ bad v f := by
  let N : List (I ⊕ J) := M.map Sum.inl ++ L.map Sum.inr
  have hN : ∀ i, i ∈ N := by
    rintro (i|j)
    · exact List.mem_append_left _ (List.mem_map_of_mem (hM i))
    · exact List.mem_append_right _ (List.mem_map_of_mem (hL j))
  obtain ⟨U,_,e,he⟩ := twice_uniform hz ha t L N hN hp ht g q
  apply lift_tests hp ht bad hgood hmono e
  intro s hs
  choose a ha' han h using fun r : ↥s =>
    hlocal r.val.1 r.val.2 (hs _ r.2).1 (hs _ r.2).2
  let A := ∏ r, a r
  let D := Algebra.adjoin ℤ (Set.range t)
  have hA : A ∈ D := D.prod_mem (fun i _ => ha' i)
  have hA0 : A ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => han i
  obtain ⟨i,hi,hv⟩ := Cartier.twice_nonzero hz ha L hL M P hp ht q g hg A hA0
  refine ⟨_,hv,he A hA i hi,fun r hr => ?_⟩
  let r' : ↥s := ⟨r,hr⟩
  let B := ∏ j ∈ Finset.univ.erase r', a j
  have hb : B ∈ D := D.prod_mem (fun j _ => ha' j)
  have hb0 : B ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => han j
  have eA : A = a r' * B := (Finset.mul_prod_erase _ _ (Finset.mem_univ r')).symm
  rw [eA]
  exact h r' B hb hb0 i hi

end
end CE

end

-- CartierGeom
section
namespace Cartier
open Filter OAI.NumberTheory.Transcendence.Fields
noncomputable section

variable {I K V F H : Type} [Field H] [CharZero H]

section Equiv
variable [Field F] [Algebra F H] {w : V → H}

theorem proj_equiv (hw : IsTranscendenceBasis F w) (e : I ≃ V)
    (h : IsTranscendenceBasis F (w ∘ e)) (L : List I) (P : ℕ → ℕ) (f : ℕ → H) :
    proj h L P f = proj hw (L.map e) P f := by
  classical
  have he (i : I) : euler h i = euler hw (e i) := by
    apply deriv_ext h
    intro j
    rw [euler_apply]
    simp only [Function.comp_apply,euler_apply,Equiv.apply_eq_iff_eq]
  funext n
  simp only [proj,project,List.foldr_map,Function.comp_def,he]

theorem change_nonzero [Fintype I] [DecidableEq I] {z u : I → H}
    (hz : IsTranscendenceBasis F z) (hu : IsTranscendenceBasis F u)
    (L : List I) (hL : ∀ i, i ∈ L) (P : ℕ → ℕ) (hp : ∀ n, (P n).Prime)
    (f : ℕ → H) (hf : CE.Bounded f) (hn : ¬ CE.Vanish P (proj hu L P f)) :
    ¬ CE.Vanish P (proj hz L P (fun n => (J hz hu).det * f n)) := by
  intro h
  have h' := (change_ce hz hu L hL P hp f hf).symm.vanish h
  have h'' := h'.mul ((CE.Bounded.const (J hz hu).det⁻¹).pow P)
  apply hn
  simpa only [mul_comm _ (proj hu L P f _),mul_assoc,← mul_pow,
    mul_inv_cancel₀ (J_det_ne hz hu),one_pow,mul_one] using h''

end Equiv

section Geometric
open IntermediateField Set
variable [Field F] [Algebra F H] [Algebra ℚ H] [Fintype I]
    (x : Fin 4 → H) (hx : AlgebraicIndependent ℚ x) (j : K → Fin 4) (t : I → F)
    (ha : IsTranscendenceBasis ℚ (Sum.elim (algebraMap F H ∘ t) (x ∘ j)))

omit [CharZero H] in
include hx ha in
theorem extend_four :
    ∃ (V : Type) (_ : Fintype V) (y : V → F),
      IsTranscendenceBasis ℚ (Sum.elim x (algebraMap F H ∘ y)) := by
  let b := algebraMap F H ∘ t
  let D := adjoin ℚ (range x)
  obtain ⟨s,hs,hi,hs'⟩ := D.exists_basis_subset' (range b)
  have h : IsTranscendenceBasis ℚ (Sum.elim x ((↑) : s → H)) := by
    apply tb_iff.mpr
    refine ⟨ai_sum_iff.mpr ⟨hx,hi⟩,?_⟩
    rw [Set.Sum.elim_range, Subtype.range_coe, adjoin_union, ← adjoinSet_eq]
    have hl : adjoin ℚ (range (Sum.elim b (x ∘ j))) ≤ (D.adjoinSet s).acl := by
      apply adjoin_le_iff.mpr
      rw [Set.Sum.elim_range]
      refine Set.union_subset hs' ?_
      rintro _ ⟨k,rfl⟩
      have h0 : D ≤ D.adjoinSet s := by rw [adjoinSet_eq]; exact le_sup_left
      exact (h0.trans (le_acl _)) (subset_adjoin ℚ _ (Set.mem_range_self (j k)))
    have he := acl_mono hl
    rw [(tb_iff.mp ha).2,acl_acl] at he
    exact top_unique he
  have hfin := (Set.finite_range b).subset hs
  choose i hi using (fun a : s => hs a.property)
  let y := t ∘ i
  have he : (algebraMap F H ∘ y) = ((↑) : s → H) := funext hi
  exact ⟨s,hfin.fintype,y,by rw [he];exact h⟩
include hx in
theorem geom [DecidableEq I] [Fintype K] [DecidableEq K] (L : List (I ⊕ K))
    (hL : ∀ i, i ∈ L) (P : ℕ → ℕ) (hp : ∀ n, (P n).Prime)
    (hP : Tendsto P atTop atTop) (Q : Polynomial ℚ) (hd : 4 ≤ Q.natDegree)
    (hcong : ∀ n, P n % Q.natDegree = 1) :
    ∃ (V : Type) (_ : Fintype V) (y : V → F)
      (_ : IsTranscendenceBasis ℚ (Sum.elim x (algebraMap F H ∘ y)))
      (e : (I ⊕ K) ≃ (Fin 4 ⊕ V))
      (hw' : IsTranscendenceBasis ℚ ((Sum.elim x (algebraMap F H ∘ y)) ∘ e)),
      ¬ CE.Vanish P (proj ha L P (fun _ => (J ha hw').det *
        (x 0 ^ (Q.natDegree-3) * x 1 * x 2 * x 3 /
          (Polynomial.aeval (x 0) Q + Polynomial.aeval (x 1) Q -
           Polynomial.aeval (x 2) Q - Polynomial.aeval (x 3) Q)))) := by
  obtain ⟨V,hV,y,hw⟩ := extend_four x hx j t ha
  let e := (kaehlerBasis ha).indexEquiv (kaehlerBasis hw)
  have hw' := (isTranscendenceBasis_equiv e).mpr hw
  refine ⟨V,hV,y,hw,e,hw',change_nonzero ha hw' L hL P hp _ (CE.Bounded.const _) ?_⟩
  rw [proj_equiv hw e hw']
  exact EightEuler.survives hw _ P hp hP Q hd hcong

end Geometric

end
end Cartier

end

-- EightRestrict
section
/-! At places trivial on the base field, absolute logarithmic determinants
are bounded by the relative ones. The proof uses a finite enlargement of
the columns, maximal minors, and the restriction theorem for log lattices. -/
noncomputable section
namespace EightRestrict
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Transcendence.Gauss
open KaehlerDifferential BLRowDeriv BLRowCert Matrix

variable {H I J : Type} [Field H] [Fintype J] [DecidableEq J]

section Maximal
variable {A : Type} [Fintype A]

theorem choose (v : AbsoluteValue H ℝ) (d : J → H → H)
    (u : J → H) (hu : ∀ j, v (u j) = 1)
    (hn : (Matrix.of (fun i j => d i (u j))).det ≠ 0)
    (w : A → H) (hw : ∀ k, v (w k) = 1) :
    ∃ y : J → H, (∀ j, v (y j) = 1) ∧
      ∃ c : J → A → H, (∀ j k, v (c j k) ≤ 1) ∧
        ∀ i k, d i (w k) = ∑ j, d i (y j) * c j k := by
  classical
  let Y := Sum.elim u w
  let M (e : J → J ⊕ A) := Matrix.of (fun i j => d i (Y (e j)))
  obtain ⟨e,_,hmax⟩ := Finset.exists_max_image Finset.univ (fun e => v (M e).det)
    ⟨Sum.inl,Finset.mem_univ _⟩
  let B := M e
  have hb : 0 < v B.det := lt_of_lt_of_le (v.pos hn) (hmax Sum.inl (Finset.mem_univ _))
  let r (k : A) := fun i => d i (w k)
  let C (k : A) := B.det⁻¹ • B.cramer (r k)
  refine ⟨Y ∘ e,?_,fun j k => C k j,?_,?_⟩
  · intro j
    cases h : e j with
    | inl i => simpa only [Function.comp_apply,h,Y,Sum.elim_inl] using hu i
    | inr k => simpa only [Function.comp_apply,h,Y,Sum.elim_inr] using hw k
  · intro j k
    have he : B.updateCol j (r k) = M (Function.update e j (.inr k)) := by
      ext i l
      by_cases h : l = j <;> simp [B, M,h,Y,r]
    change v (B.det⁻¹ * B.cramer (r k) j) ≤ 1
    rw [map_mul,map_inv₀, Matrix.cramer_apply,he]
    exact (inv_mul_le_iff₀ hb).mpr (by rw [mul_one]; exact hmax _ (Finset.mem_univ _))
  · intro i k
    have hn' := (v.ne_zero_iff).mp hb.ne'
    have h : B *ᵥ C k = r k := by
      rw [show C k = _ from rfl, Matrix.mulVec_smul, Matrix.mulVec_cramer,
        inv_smul_smul₀ hn']
    exact (congrFun h i).symm

end Maximal

variable {F : Type} [Field F] [CharZero H] [Algebra F H] {z : J → H}

theorem units (hz : IsTranscendenceBasis F z) (v : AbsoluteValue H ℝ)
    (hv : IsNonarchimedean v) :
    ∃ u : J → H, (∀ j, v (u j) = 1) ∧
      (Matrix.of (fun i j => partialD hz i (u j) / u j)).det ≠ 0 := by
  have get (j : J) : ∃ u a : H, v u = 1 ∧ a ≠ 0 ∧ ∀ i,
      partialD hz i u = if i = j then a else 0 := by
    rcases lt_trichotomy (v (z j)) 1 with h|h|h
    · refine ⟨1+z j,1,?_,one_ne_zero,?_⟩
      · rw [hv.add_eq_left_of_lt (map_neg_eq_map _) (by rwa [map_one]),map_one]
      · intro i; simp [partial_apply]
    · exact ⟨z j,1,h,one_ne_zero,fun i => partial_apply hz i j⟩
    · have hn : z j ≠ 0 := v.ne_zero_iff.mp (one_pos.trans h).ne'
      have hi : v (z j)⁻¹ < v 1 := by rw [map_inv₀,map_one]; exact inv_lt_one_of_one_lt₀ h
      refine ⟨1+(z j)⁻¹,-((z j)⁻¹ ^ 2), ?_, by simp [hn],?_⟩
      · rw [hv.add_eq_left_of_lt (map_neg_eq_map _) hi,map_one]
      · intro i
        by_cases e : i=j <;> simp [Derivation.leibniz_inv,partial_apply,e]
  choose u a hu ha h using get
  refine ⟨u,hu,?_⟩
  have he : Matrix.of (fun i j => partialD hz i (u j) / u j) =
      Matrix.diagonal (fun i => a i / u i) := by
    ext i j
    by_cases hi : i=j <;> simp [h,hi]
  rw [he,Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun i _ =>
    div_ne_zero (ha i) (v.ne_zero_iff.mp (by rw [hu];exact one_ne_zero))

variable [CharZero F] [Algebra ℚ F] [Algebra ℚ H] [IsScalarTower ℚ F H]
  [Fintype I] [DecidableEq I] {t : I → F}

omit [Fintype I] [Fintype J] [IsScalarTower ℚ F H] in
theorem relative (ht : IsTranscendenceBasis ℚ t) (hz : IsTranscendenceBasis F z)
    (ha : IsTranscendenceBasis ℚ (Sum.elim (algebraMap F H ∘ t) z)) (j : J) (w : H) :
    partialD ha (.inr j) w = partialD hz j w := by
  have h (i : I) : partialD ha (.inr j) (algebraMap F H (t i)) = 0 := by
    simpa using partial_apply ha (.inr j) (.inl i)
  apply BLRowDeriv.compare hz (RingHom.id H) (partialD ha (.inr j)) (partialD hz j)
    (BLRowDeriv.on_base ht (algebraMap F H) _ h)
  intro i
  simpa [partial_apply] using partial_apply ha (.inr j) (.inr i)

omit [Fintype I] [Fintype J] in
theorem constant (ht : IsTranscendenceBasis ℚ t)
    (ha : IsTranscendenceBasis ℚ (Sum.elim (algebraMap F H ∘ t) z)) (i : I) (w : F) :
    partialD ha (.inl i) (algebraMap F H w) = algebraMap F H (partialD ht i w) := by
  apply BLRowDeriv.compare ht (algebraMap F H) _ (partialD ht i)
  · intro c
    rw [←IsScalarTower.algebraMap_apply,Derivation.map_algebraMap]
  · intro k
    simpa [partial_apply,apply_ite (algebraMap F H)] using partial_apply ha (.inl i) (.inl k)

omit [Algebra F H] [CharZero F] [Algebra ℚ F] [IsScalarTower ℚ F H] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] in
theorem coord_log {w : J → H} (hw : IsTranscendenceBasis ℚ w) (i : J) (a : H) :
    (kaehlerBasis hw).coord i (dlog ℚ a) = partialD hw i a / a := by
  rw [dlog,map_smul,smul_eq_mul,div_eq_inv_mul]
  rfl

theorem restricted (ht : IsTranscendenceBasis ℚ t)
    (ha : IsTranscendenceBasis ℚ (Sum.elim (algebraMap F H ∘ t) z))
    (O : ValuationSubring H) (hF : ∀ a, algebraMap F H a ∈ O)
    (w : Ω[H⁄ℚ]) (hw : w ∈ logLattice ℚ O)
    (hzero : ∀ j, (kaehlerBasis ha).coord (.inr j) w = 0) :
    ∀ i, (kaehlerBasis ha).coord (.inl i) w ∈ O := by
  have hk (c : ℚ) : algebraMap ℚ H c ∈ O := by
    rw [IsScalarTower.algebraMap_apply ℚ F H]
    exact hF _
  have hs : w ∈ Submodule.span H (Set.range (fun a => dlog ℚ (algebraMap F H a))) := by
    rw [← (kaehlerBasis ha).sum_repr w,Fintype.sum_sum_type]
    have hz : ∀ j, (kaehlerBasis ha).repr w (.inr j) = 0 := hzero
    simp only [hz,zero_smul,Finset.sum_const_zero,add_zero]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    rw [kaehlerBasis_apply,Sum.elim_inl,Function.comp_apply,← self_smul_dlog]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t i,rfl⟩)
  have hr := BLUpstream.iso.restrict ℚ F O hk w hw hs
  clear hw hzero hs
  intro i
  induction hr using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,rfl⟩ := hx
    rw [coord_log,constant ht ha,←map_div₀]
    exact hF _
  | zero => rw [map_zero];exact O.zero_mem
  | add x y _ _ hx hy => rw [map_add]; exact O.add_mem _ _ hx hy
  | smul a x _ hx =>
    change (kaehlerBasis ha).coord _ ((a:H) • x) ∈ O
    rw [map_smul,smul_eq_mul]
    exact O.mul_mem _ _ a.2 hx

omit [CharZero H] [Algebra F H] [CharZero F] [Algebra ℚ F] [Algebra ℚ H]
    [IsScalarTower ℚ F H] [Fintype I] [DecidableEq I] in
theorem det_mem (O : ValuationSubring H) (A : Matrix J J H) (h : ∀ i j, A i j ∈ O) :
    A.det ∈ O := by
  let B : Matrix J J O := Matrix.of (fun i j => ⟨A i j,h i j⟩)
  have he : O.subtype.mapMatrix B = A := by ext i j; rfl
  have e := O.subtype.map_det B
  rw [he] at e
  rw [← e]
  exact (B.det).2

theorem residual (ht : IsTranscendenceBasis ℚ t) (hz : IsTranscendenceBasis F z)
    (ha : IsTranscendenceBasis ℚ (Sum.elim (algebraMap F H ∘ t) z))
    (O : ValuationSubring H) (hF : ∀ a, algebraMap F H a ∈ O)
    (y : J → H) (a : H) (c : J → H) (hc : ∀ j, c j ∈ O)
    (he : ∀ i, partialD hz i a / a = ∑ j, (partialD hz i (y j) / y j) * c j)
    (i : I) :
    partialD ha (.inl i) a / a - (∑ j, (partialD ha (.inl i) (y j) / y j) * c j) ∈ O := by
  let w := dlog ℚ a - ∑ j, c j • dlog ℚ (y j)
  have hw : w ∈ logLattice ℚ O := by
    refine (logLattice ℚ O).sub_mem (Submodule.subset_span ⟨a,rfl⟩) ?_
    apply Submodule.sum_mem
    intro j _
    exact (logLattice ℚ O).smul_mem (⟨c j,hc j⟩ : O) (Submodule.subset_span ⟨y j,rfl⟩)
  have hh (u : I ⊕ J) : (kaehlerBasis ha).coord u w = partialD ha u a / a -
      (∑ j, (partialD ha u (y j) / y j) * c j) := by
    simp only [w,map_sub,map_sum,map_smul,smul_eq_mul,coord_log,mul_comm (c _)]
  rw [←hh]
  apply restricted ht ha O hF w hw
  intro j
  simp only [hh,relative ht hz,he,sub_self]

theorem compare (ht : IsTranscendenceBasis ℚ t) (hz : IsTranscendenceBasis F z)
    (ha : IsTranscendenceBasis ℚ (Sum.elim (algebraMap F H ∘ t) z))
    (v : AbsoluteValue H ℝ) (hv : IsNonarchimedean v)
    (hF : ∀ a : F, a ≠ 0 → v (algebraMap F H a) = 1)
    (R : ℝ) (hr : test v (partialD hz) True R) :
    test v (partialD ha) True R := by
  intro w hw
  obtain ⟨u,hu,hn⟩ := units hz v hv
  obtain ⟨y,hy,c,hc,he⟩ := choose v (fun i a => partialD hz i a / a) u hu hn w (hw trivial)
  let O := (toValuation v hv).valuationSubring
  have hO (a : F) : algebraMap F H a ∈ O := by
    change v (algebraMap F H a) ≤ 1
    by_cases h : a = 0
    · simp [h]
    · exact (hF a h).le
  let B := Matrix.of (fun i j => partialD hz i (y j) / y j)
  let A := Matrix.of (fun i j => partialD ha (.inl i) (y j) / y j)
  let E := Matrix.of (fun i k => partialD ha (.inl i) (w k) / w k -
      (∑ j, A i j * c j k))
  let M := Matrix.of (fun i k => Sum.elim (fun a => E a k) (fun j => c j k) i)
  have hM : v M.det ≤ 1 := by
    apply det_mem O M
    rintro (i|j) k
    · exact residual ht hz ha O hO y (w k) (fun j => c j k) (fun j => hc j k)
        (fun l => he l k) i
    · exact hc j k
  have hf : Matrix.of (fun i k => partialD ha i (w k) / w k) =
      Matrix.fromBlocks (1 : Matrix I I H) A 0 B * M := by
    ext i k
    rw [Matrix.mul_apply,Fintype.sum_sum_type]
    cases i with
    | inl i =>
      simp only [Matrix.of_apply,fromBlocks_apply₁₁,fromBlocks_apply₁₂,
        Matrix.one_apply,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,
        Finset.mem_univ,ite_true,M,Sum.elim_inl,Sum.elim_inr,E,sub_add_cancel]
    | inr i =>
      simp only [Matrix.of_apply,fromBlocks_apply₂₁,fromBlocks_apply₂₂,Matrix.zero_apply,zero_mul,
        Finset.sum_const_zero,zero_add,M,Sum.elim_inr,B,relative ht hz]
      exact he i k
  rw [hf,det_mul,det_fromBlocks_zero₂₁,det_one,one_mul,map_mul]
  exact (mul_le_of_le_one_right (v.nonneg _) hM).trans (hr y (fun _ => hy))

end EightRestrict
end

end

-- EightGeom
section
/-! At a place trivial on the base field, the chosen geometric input has
the required size for every absolute logarithmic unit test. -/
noncomputable section
namespace EightGeom
open BLRowDeriv BLRowCert

variable {F H I J V K : Type} [Field H] [CharZero H] [Algebra ℚ H]
  [Field F] [Algebra F H] [Fintype K] [DecidableEq K] {a : K → H}

theorem absorb (ha : IsTranscendenceBasis ℚ a) (w : K → H) (hw : ∀ i, w i ≠ 0) :
    (Matrix.of fun i j => partialD ha i (w j) / w j).det * (∏ j, w j) =
    (Matrix.of fun i j => partialD ha i (w j)).det := by
  rw [mul_comm,← Matrix.det_mul_row]
  congr 1
  ext i j
  simp only [Matrix.of_apply,mul_div_cancel₀ _ (hw j)]

theorem raw (v : AbsoluteValue H ℝ) (hv : IsNonarchimedean v)
    (ha : IsTranscendenceBasis ℚ a) (w : K → H) (hw : ∀ i, v (w i) ≤ 1)
    (S : ℝ) (hs : test v (partialD ha) True S) :
    v (Matrix.of fun i j => partialD ha i (w j)).det ≤ S := by
  have h (j : K) : ∃ z : H, v z = 1 ∧ ∀ i, partialD ha i z = partialD ha i (w j) := by
    rcases (hw j).eq_or_lt with h|h
    · exact ⟨w j,h,fun _ => rfl⟩
    · refine ⟨1 + w j,?_,fun i => by rw [map_add,Derivation.map_one_eq_zero,zero_add]⟩
      rw [hv.add_eq_left_of_lt (map_neg_eq_map _) (by rwa [map_one]),map_one]
  choose z hz he using h
  have heq : Matrix.of (fun i j => partialD ha i (w j)) =
      Matrix.of (fun i j => partialD ha i (z j)) := by
    ext i j
    exact (he j i).symm
  have hz0 (j : K) : z j ≠ 0 := v.ne_zero_iff.mp ((hz j).trans_ne one_ne_zero)
  rw [heq, ←absorb ha z hz0, map_mul,map_prod]
  simp only [hz,Finset.prod_const_one,mul_one]
  exact hs z (fun _ => hz)

theorem reduce (v : AbsoluteValue H ℝ) (hv : IsNonarchimedean v)
    (ha : IsTranscendenceBasis ℚ a) {w : K → H} (hw : IsTranscendenceBasis ℚ w)
    (hint : ∀ i, v (w i) ≤ 1) (S : ℝ) (hs : test v (partialD ha) True S)
    (f : H) (hf : v f ≤ v (∏ j, w j)) :
    v ((Cartier.J ha hw).det * f) ≤ S * v (∏ i, a i) := by
  have he : (Cartier.J ha hw).det =
      (∏ i, a i) * (Matrix.of (fun i j => partialD ha i (w j) / w j)).det := by
    rw [← Matrix.det_mul_column]
    congr 1
    ext i j
    change a i * partialD ha i (w j) / w j = a i * (partialD ha i (w j) / w j)
    rw [mul_div_assoc]
  rw [map_mul]
  refine (mul_le_mul_of_nonneg_left hf (v.nonneg _)).trans ?_
  rw [← map_mul,he,mul_assoc,absorb ha w hw.1.ne_zero,map_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (raw v hv ha w hint S hs) (v.nonneg _)

variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [Fintype V]

theorem bound (v : AbsoluteValue H ℝ) (hv : IsNonarchimedean v)
    (htr : ∀ a : F, a ≠ 0 → v (algebraMap F H a) = 1)
    (x : Fin 4 → H) (hx : ∀ i, v (x i) ≤ 1)
    (y : V → F) (e : (I ⊕ J) ≃ (Fin 4 ⊕ V))
    (hw' : IsTranscendenceBasis ℚ ((Sum.elim x (algebraMap F H ∘ y)) ∘ e))
    {b : I ⊕ J → H} (ha : IsTranscendenceBasis ℚ b)
    (n : F) (hn : n ≠ 0) (d : ℕ) (hd : 4 ≤ d) (S : ℝ) (_hS : 0 ≤ S)
    (hs : test v (partialD ha) True S) :
    v ((Cartier.J ha hw').det * (x 0 ^ (d - 3) * x 1 * x 2 * x 3 / algebraMap F H n)) ≤
      S * v (∏ i, b i) := by
  have hy (i : V) : v (algebraMap F H (y i)) = 1 := by
    apply htr
    have he := hw'.1.ne_zero (e.symm (.inr i))
    simp only [Function.comp_apply,Equiv.apply_symm_apply,Sum.elim_inr] at he
    exact fun h => he (by rw [h,map_zero])
  refine reduce v hv ha hw' ?_ S hs _ ?_
  · intro i
    simp only [Function.comp_apply]
    cases e i with
    | inl j => exact hx j
    | inr j => exact (hy j).le
  · rw [map_div₀, htr n hn,div_one]
    change _ ≤ v (∏ i, Sum.elim x (algebraMap F H ∘ y) (e i))
    rw [Equiv.prod_comp e,Fintype.prod_sum_type]
    simp only [Sum.elim_inl,Sum.elim_inr,Function.comp_apply,Fin.prod_univ_four,
      map_mul,map_prod,hy,Finset.prod_const_one,mul_one,map_pow]
    have h : v (x 0) ^ (d-3) ≤ v (x 0) := by
      rw [show d-3 = (d-4)+1 by omega,pow_succ]
      exact mul_le_of_le_one_left (v.nonneg _) (pow_le_one₀ (v.nonneg _) (hx _))
    gcongr

end EightGeom
end

end

-- CBad
section
namespace CE
open Filter BLRowDeriv BLRowCert Cartier
noncomputable section
open scoped Classical

variable {F H I J σ : Type} [Field F] [Field H] [CharZero F] [CharZero H]
    [Algebra ℚ F] [Algebra ℚ H] [Algebra F H] [IsScalarTower ℚ F H]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {t : I → F} {z : J → H} {P : ℕ → ℕ}
    {v : AbsoluteValue H ℝ} {x : σ → H}
    {q : ℕ} {g e : H}

def weight (v : AbsoluteValue H ℝ) (t : I → F) : ℝ :=
  ∏ i, max 1 (v (algebraMap F H (t i))) ^ 2

def Bad (x : σ → H) (hz : IsTranscendenceBasis F z)
    (ha : IsTranscendenceBasis ℚ (Sum.elim (algebraMap F H ∘ t) z))
    (q : ℕ) (v : AbsoluteValue H ℝ) (e : H) : Prop :=
  IsNonarchimedean v ∧ (∀ a : ℚ, a ≠ 0 → v (algebraMap ℚ H a) = 1) ∧
    ∃ u : Prop, (u → Gap v) ∧ (u → ∀ i, v (x i) ≤ 1) ∧
    ∃ R : ℝ, 0 ≤ R ∧ test v (partialD hz) u R ∧
    ∃ S : ℝ, 0 ≤ S ∧ test v (partialD ha) u S ∧
      (S * v (∏ j, Sum.elim (algebraMap F H ∘ t) z j)) * (R * v (∏ j, z j)) ^ q *
        weight v t < v e

def Safe (x : σ → H)
    (ha : IsTranscendenceBasis ℚ (Sum.elim (algebraMap F H ∘ t) z)) (g : H) : Prop :=
  ∀ v : AbsoluteValue H ℝ, IsNonarchimedean v → trivialOn v F → (∀ i, v (x i) ≤ 1) →
    ∀ S : ℝ, 0 ≤ S → test v (partialD ha) True S →
      v g ≤ S * v (∏ j, Sum.elim (algebraMap F H ∘ t) z j)

omit [CharZero F] [Algebra ℚ F] [IsScalarTower ℚ F H] in
theorem Bad.mono {hz : IsTranscendenceBasis F z}
    {ha : IsTranscendenceBasis ℚ (Sum.elim (algebraMap F H ∘ t) z)} {e' : H}
    (h : Bad x hz ha q v e) (h' : v e ≤ v e') : Bad x hz ha q v e' := by
  obtain ⟨a,b,u,c,d,R,f,r,S,g,s,w⟩ := h
  exact ⟨a,b,u,c,d,R,f,r,S,g,s,w.trans_le h'⟩

omit [CharZero F] [Algebra ℚ F] [Algebra ℚ H] [IsScalarTower ℚ F H] in
theorem jacobian_le (hz : IsTranscendenceBasis F z)
    {u : Prop} {R : ℝ} (hr : test v (partialD hz) u R)
    {l : J → H} (hl : IsTranscendenceBasis F l) (h : u → ∀ i, v (l i) = 1) :
    v (Cartier.J hz hl).det ≤ R * v (∏ i, z i) := by
  rw [J_det_eq,map_mul,mul_comm R]
  exact mul_le_mul_of_nonneg_left (hr _ h) (v.nonneg _)

theorem Safe.unit {b : I ⊕ J → H} {l : J → H}
    (ht : IsTranscendenceBasis ℚ t) (hz : IsTranscendenceBasis F z)
    (ha : IsTranscendenceBasis ℚ (Sum.elim (algebraMap F H ∘ t) z))
    (h : Safe x ha g) (hv : IsNonarchimedean v) (hx : ∀ i, v (x i) ≤ 1)
    (hl : IsTranscendenceBasis F l) (hb : IsTranscendenceBasis ℚ b)
    (hr : test v (partialD hz) True
      (v (Matrix.of (fun i j => partialD hz i (l j) / l j)).det))
    (hs : test v (partialD ha) True
      (v (Matrix.of (fun i j => partialD ha i (b j) / b j)).det))
    (hf : trivialOn v F) :
    v (g / (Cartier.J hz hl).det) ≤ 1 ∧ v (g / (Cartier.J ha hb).det) ≤ 1 := by
  have h₁ := h v hv hf hx _ (v.nonneg _) (EightRestrict.compare ht hz ha v hv hf _ hr)
  have h₂ := h v hv hf hx _ (v.nonneg _) hs
  have he : v (∏ j, Sum.elim (algebraMap F H ∘ t) z j) = v (∏ j, z j) := by
    rw [Fintype.prod_sum_type,map_mul]
    suffices v (∏ i, algebraMap F H (t i)) = 1 by
      simp only [Sum.elim_inl,Sum.elim_inr,Function.comp_apply,this,one_mul]
    rw [map_prod]
    exact Finset.prod_eq_one fun i _ => hf _ (ht.1.transcendental i).ne_zero
  rw [he] at h₁
  constructor
  · rw [map_div₀,div_le_one (v.pos (J_det_ne hz hl)),J_det_eq,map_mul,mul_comm]
    exact h₁
  · rw [map_div₀,div_le_one (v.pos (J_det_ne ha hb)),J_det_eq,map_mul,mul_comm]
    exact h₂

omit [CharZero F] [Algebra ℚ F] [IsScalarTower ℚ F H] in
theorem of_good (j : J → σ) (hz : IsTranscendenceBasis F (x ∘ j))
    (ha : IsTranscendenceBasis ℚ (Sum.elim (algebraMap F H ∘ t) (x ∘ j)))
    (he : e ≠ 0) (h : ∀ v, ¬ Bad x hz ha q v e) :
    ∃ f : H, f ≠ 0 ∧ EightAbs.Bound x j hz t ha q f := by
  let b := Sum.elim (algebraMap F H ∘ t) (x ∘ j)
  let r := ∏ i, (x ∘ j) i
  let s := ∏ i, b i
  have hr : r ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => (hz.1.transcendental i).ne_zero)
  have hs : s ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => (ha.1.transcendental i).ne_zero)
  have h0 := mul_ne_zero hs (pow_ne_zero q hr)
  refine ⟨e / (s*r^q),div_ne_zero he h0,?_⟩
  intro v hv hQ u hu hx R hR hrt S hS hst
  have h' : v e ≤ S * v s * (R * v r)^q * weight v t := by
    by_contra! hn
    exact h v ⟨hv,hQ,u,hu,hx,R,hR,hrt,S,hS,hst,hn⟩
  rw [map_div₀,div_le_iff₀ (v.pos h0),map_mul,map_pow]
  unfold weight at h'
  rw [mul_pow] at h'
  exact h'.trans_eq (by ring)

end
end CE

end
