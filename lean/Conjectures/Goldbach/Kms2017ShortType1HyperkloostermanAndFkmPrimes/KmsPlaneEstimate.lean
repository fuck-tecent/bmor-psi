import Conjectures.Goldbach.Kms2017ShortType1HyperkloostermanAndFkmPrimes.KmsKernel
import Conjectures.Goldbach.Kms2017ShortType1HyperkloostermanAndFkmPrimes.KmsPencilSmooth

/- Rewrite the four factors as a torus sum. Removing the two coordinate
axes and correcting the values at zero costs at most 11 k⁴ p. For the
exceptional constant modes, use the one-dimensional estimate on rays. -/

section
open Finset Filter KmsFkm.Toric
noncomputable section
namespace KmsFkm.Pencil
variable {n p : ℕ} [Fact p.Prime] {K : Type} [Field K]

def localPhase (v : K) (z : Fin n → Kˣ) :=
  (∑ j, (z j : K)) + v / (∏ j, (z j : K))

def raw (n : ℕ) (v : ZMod p) : ℂ :=
  ∑ z : Fin n → (ZMod p)ˣ, ZMod.stdAddChar (localPhase v z)

def aug (n : ℕ) (v : ZMod p) : ℂ := klFactor (n+1) p * raw n v

lemma raw_zero_rank (v : ZMod p) : raw 0 v = ZMod.stdAddChar v := by
  simp [raw,localPhase]

lemma raw_succ (n : ℕ) (v : ZMod p) :
    raw (n+1) v = ∑ u : (ZMod p)ˣ,
      raw n (v * (u : ZMod p)⁻¹) * ZMod.stdAddChar (u : ZMod p) := by
  rw [raw,← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => (ZMod p)ˣ)),
    Fintype.sum_prod_type]
  refine sum_congr rfl fun u _ => ?_
  rw [raw,sum_mul]
  refine sum_congr rfl fun z _ => ?_
  rw [← AddChar.map_add_eq_mul]
  apply congrArg
  simp only [localPhase,Fin.consEquiv_apply, Fin.sum_univ_succ,Fin.prod_univ_succ,
    Fin.cons_zero,Fin.cons_succ,div_eq_mul_inv,mul_inv]
  ring

lemma raw_unit (n : ℕ) (u : (ZMod p)ˣ) :
    raw n (u : ZMod p) = AddChar.hyperKloostermanSum ZMod.stdAddChar (n+1) u := by
  induction n generalizing u with
  | zero => rw [raw_zero_rank,zero_add, AddChar.hyperKloostermanSum_one]
  | succ n ih =>
    rw [raw_succ,AddChar.hyperKloostermanSum_succ]
    simp only [← ih,Units.val_mul,Units.val_inv_eq_inv_val]

lemma aug_eq (n : ℕ) {v : ZMod p} (hv : v ≠ 0) : aug n v = traceKl (n+1) p v := by
  let u := Units.mk0 v hv
  change klFactor _ _ * raw n (u : ZMod p) = traceKl _ _ (u : ZMod p)
  rw [raw_unit, trace_unit]

lemma raw_zero (n : ℕ) : raw n (0 : ZMod p) = (-1 : ℂ)^n := by
  induction n with
  | zero => simp [raw_zero_rank]
  | succ n ih =>
    have hs : (∑ u : (ZMod p)ˣ, ZMod.stdAddChar (u : ZMod p)) = -1 := by
      have hu := units_sum_of_zero
        (fun x : ZMod p => ZMod.stdAddChar x - if x = 0 then 1 else 0) (by simp)
      have hχ : (ZMod.stdAddChar : AddChar (ZMod p) ℂ) ≠ 1 := by
        simpa using ZMod.isPrimitive_stdAddChar p (a := 1) one_ne_zero
      have ht := AddChar.sum_eq_zero_of_ne_one hχ
      simpa [Units.ne_zero, sum_sub_distrib,ht] using hu
    simp only [raw_succ,zero_mul,ih,← mul_sum,hs,pow_succ]

lemma norm_factor (n : ℕ) (p : ℕ) [Fact p.Prime] :
    ‖klFactor (n+1) p‖ = (Real.sqrt (p:ℝ) ^ n)⁻¹ := by
  induction n with
  | zero => simp [klFactor]
  | succ n ih =>
    rw [klFactor_succ (Nat.succ_pos n),norm_mul,norm_neg,norm_inv, Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),ih,pow_succ,mul_inv,mul_comm]

lemma aug_bound (n : ℕ) (v : ZMod p) : ‖aug n v‖ ≤ ((n+1:ℕ):ℝ) := by
  by_cases hv : v = 0
  · rw [hv,aug,norm_mul,raw_zero,norm_factor,norm_pow,norm_neg,norm_one,one_pow,mul_one]
    have h : 1 ≤ (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
    have hw : 1 ≤ Real.sqrt (p:ℝ) := by simpa using Real.sqrt_le_sqrt h
    exact (inv_le_one_of_one_le₀ (one_le_pow₀ hw)).trans (by exact_mod_cast Nat.succ_pos n)
  rw [aug_eq n hv]
  exact traceKl_bound (Nat.succ_pos n) _
end KmsFkm.Pencil

end
end

section
open Finset Filter KmsFkm.Toric
noncomputable section
namespace KmsFkm.Pencil
open Roots
open scoped ComplexConjugate

variable {n p : ℕ} [Fact p.Prime]

def mix (z : Four → ℂ) := (z 0 * z 1) * conj (z 2 * z 3)

lemma mix_mul (a b : Four → ℂ) :
    mix (fun i => a i * b i) = mix a * mix b := by
  simp only [mix,map_mul]
  ring

lemma mix_norm (z : Four → ℂ) : ‖mix z‖ = ∏ i, ‖z i‖ := by
  rw [mix,norm_mul,Complex.norm_conj,norm_mul,norm_mul,Fin.prod_univ_four,mul_assoc _ ‖z 2‖]

lemma mix_bound {z : Four → ℂ} {C : ℝ} (h : ∀ i, ‖z i‖ ≤ C) :
    ‖mix z‖ ≤ C^4 := by
  rw [mix_norm]
  refine (Finset.prod_le_prod₀ (fun i _ => norm_nonneg (z i)) (fun i _ => h i)).trans_eq ?_
  simp [Four]

def scalar (n p : ℕ) := mix (fun _ => klFactor (n+1) p)

lemma scalar_norm (n p : ℕ) [Fact p.Prime] :
    ‖scalar n p‖ = (Real.sqrt (p:ℝ) ^ (4*n))⁻¹ := by
  rw [scalar,mix_norm]
  simp only [norm_factor,prod_const,card_univ,Four,Fintype.card_fin,inv_pow,← pow_mul]
  rw [Nat.mul_comm]

lemma mix_raw (n : ℕ) (u : Four → ZMod p) :
    mix (fun i => raw n (u i)) =
      ∑ z : Four → Fin n → (ZMod p)ˣ,
        ZMod.stdAddChar (signed (fun i => localPhase (u i) (z i))) := by
  have h := Fintype.prod_sum (fun (i : Four) (v : Fin n → (ZMod p)ˣ) =>
    ZMod.stdAddChar (sign (ZMod p) i * localPhase (u i) v))
  simp only [signed,char_sum]
  rw [← h,Fin.prod_univ_four]
  have hs (x : ZMod p) : ZMod.stdAddChar (-1 * x) = conj (ZMod.stdAddChar x) := by
    rw [neg_one_mul,AddChar.map_neg_eq_conj]
  have h0 : sign (ZMod p) 0 = 1 := by simp [sign]
  have h1 : sign (ZMod p) 1 = 1 := by simp [sign]
  have h2 : sign (ZMod p) 2 = -1 := by simp [sign]
  have h3 : sign (ZMod p) 3 = -1 := by simp [sign]
  simp only [mix,raw,h0,h1,h2,h3,hs,one_mul,map_mul,map_sum,mul_assoc]
end KmsFkm.Pencil

end
end

section
open Finset Filter KmsFkm.Toric
noncomputable section
namespace KmsFkm.Pencil
open Roots
variable {n p : ℕ} [Fact p.Prime] {T K : Type} [Fintype T] [DecidableEq T] [Field K]

def input (a : Four → T → K) (y : T → Kˣ) (i : Four) :=
  ∑ t, a i t * (y t : K)

def twist (l : K) (y : T → Kˣ) := ∑ t, l * (y t : K)

def surface (n : ℕ) (a : Four → T → ZMod p) (l : ZMod p) :=
  ∑ y : T → (ZMod p)ˣ, mix (fun i => aug n (input a y i)) * ZMod.stdAddChar (twist l y)

lemma phase_eq (app : Bool) (a : Four → T → K) (l : K) (hl : app = false → l = 0)
    (z : Four → Fin n → Kˣ) (y : T → Kˣ) :
    Toric.phase (support n T app) (weights n a l) (Sum.elim (Function.uncurry z) y) =
    signed (fun i => localPhase (input a y i) (z i)) + twist l y := by
  let x : Axes n T → Kˣ := Sum.elim (Function.uncurry z) y
  have hZ (i : Four) (j : Fin n) : weights n a l (Z i j) *
      laurent (support n T app (Z i j)) x = sign K i * (z i j : K) := by
    change sign K i * laurent (axis (.inl (i,j))) x = _
    rw [axis_laurent]
    rfl
  have hV (i : Four) : (∑ t, weights n a l (V i t) *
      laurent (support n T app (V i t)) x) =
      sign K i * (input a y i / (∏ j, (z i j : K))) := by
    rw [input,sum_div,mul_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [v_laurent]
    change sign K i * a i t * ((y t : K) / (∏ j, (z i j : K))) = _
    ring
  have hX (t : T) : weights n a l (X t) * laurent (support n T app (X t)) x =
      l * (y t : K) := by
    change l * laurent (if app then axis (.inr t) else 0) x = _
    cases app
    · rw [hl rfl,zero_mul,zero_mul]
    simp only [ite_true,axis_laurent]
    rfl
  change (∑ j, weights n a l j * laurent (support n T app j) x) = _
  rw [total_terms]
  simp only [hZ,hV,hX,signed,localPhase, mul_add, mul_sum,sum_add_distrib,twist,add_assoc]

lemma surface_eq (n : ℕ) (app : Bool) (a : Four → T → ZMod p) (l : ZMod p)
    (hl : app = false → l = 0) :
    surface n a l = scalar n p * torusSum (support n T app) (weights n a l) ZMod.stdAddChar := by
  rw [surface,torusSum,← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow
    (Four × Fin n) T (ZMod p)ˣ).symm,Fintype.sum_prod_type,sum_comm, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  simp only [aug,mix_mul (fun _ => klFactor (n+1) p) (fun i => raw n (input a y i)),
    mix_raw n (input a y),mul_assoc]
  rw [sum_mul]
  change scalar n p * _ = _
  apply congrArg
  refine Fintype.sum_equiv (Equiv.curry Four (Fin n) (ZMod p)ˣ).symm _ _ fun z => ?_
  change _ = ZMod.stdAddChar (Toric.phase (support n T app) (weights n a l)
    (Sum.elim (Function.uncurry z) y))
  rw [phase_eq app a l hl,AddChar.map_add_eq_mul]

def capacity (n t : ℕ) := (dimCap (Axes n (Fin t)) 1 : ℝ)

lemma sqrt_repeat (x : ℝ) (hx : 0 ≤ x) (m : ℕ) :
    Real.sqrt (x ^ m) = Real.sqrt x ^ m := by
  rw [← Real.sqrt_sq (show 0 ≤ Real.sqrt x ^ m by positivity), ← pow_mul,
    Nat.mul_comm m, pow_mul, Real.sq_sqrt hx]

lemma surface_bound (n t : ℕ) (app : Bool) :
    ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N < p →
      ∀ (a : Four → Fin t → ZMod p) (l : ZMod p), (app = false → l = 0) →
        Smooth (support n (Fin t) app) (weights n a l) →
        ‖surface n a l‖ ≤ capacity n t * (Real.sqrt (p:ℝ) ^ t) := by
  obtain ⟨N,hN⟩ := toric_bound (support_coords n (Fin t) app)
    (support_full n (Fin t) app) 1 (support_bound app)
  refine ⟨N,?_⟩
  intro p _ hp a l hl h
  have hpos : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [surface_eq n app a l hl, norm_mul,scalar_norm]
  refine (mul_le_mul_of_nonneg_left (hN p hp _ h) (by positivity)).trans_eq ?_
  rw [sqrt_repeat _ hpos.le]
  simp only [Axes,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,pow_add,capacity]
  rw [mul_left_comm,inv_mul_cancel_left₀ (by positivity)]

lemma both_surfaces (n : ℕ) :
    ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N < p →
      ∀ (a : Four → Fin 2 → ZMod p) (l : ZMod p) (app : Bool), (app = false → l = 0) →
        Smooth (support n (Fin 2) app) (weights n a l) →
        ‖surface n a l‖ ≤ capacity n 2 * p := by
  obtain ⟨N,hN⟩ := surface_bound n 2 true
  obtain ⟨M,hM⟩ := surface_bound n 2 false
  refine ⟨N+M,?_⟩
  intro p _ hp a l app hl h
  cases app
  · simpa only [Real.sq_sqrt (Nat.cast_nonneg p)] using hM p (by omega) a l hl h
  simpa only [Real.sq_sqrt (Nat.cast_nonneg p)] using hN p (by omega) a l hl h
end KmsFkm.Pencil

end
end

section
open Finset Filter KmsFkm.Toric
noncomputable section
namespace KmsFkm.Pencil
open Roots
variable {p n : ℕ} [Fact p.Prime]

lemma split_unit (f : ZMod p → ℂ) :
    ∑ x, f x = (∑ u : (ZMod p)ˣ, f ↑u) + f 0 := by
  have h := units_sum_of_zero (fun x => f x - if x = 0 then f 0 else 0) (by simp)
  simp only [Units.ne_zero,ite_false,sub_zero,sum_sub_distrib,sum_ite_eq',mem_univ,
    ite_true] at h
  exact (eq_sub_iff_add_eq.mp h).symm

lemma field_sum_bound {f : ZMod p → ℂ} {C : ℝ} (h : ∀ x, ‖f x‖ ≤ C) :
    ‖∑ x, f x‖ ≤ p * C := by
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun x _ => h x)).trans_eq ?_)
  rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul]

lemma unit_sum_bound {f : (ZMod p)ˣ → ℂ} {C : ℝ} (hC : 0 ≤ C) (h : ∀ x, ‖f x‖ ≤ C) :
    ‖∑ x, f x‖ ≤ p * C := by
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun x _ => h x)).trans ?_)
  rw [sum_const,card_univ,ZMod.card_units,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le p 1) hC

lemma drop_two {f : ZMod p → ZMod p → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x y, ‖f x y‖ ≤ C) :
    ‖∑ x, ∑ y, f x y‖ ≤ ‖∑ u : (ZMod p)ˣ, ∑ v : (ZMod p)ˣ, f u v‖ + 2 * (p:ℝ) * C := by
  rw [split_unit (fun x => ∑ y, f x y)]
  simp only [split_unit (f _),sum_add_distrib]
  have h0 := field_sum_bound (f := f 0) (h 0)
  rw [split_unit] at h0
  have h1 := unit_sum_bound (f := fun u : (ZMod p)ˣ => f (u : ZMod p) 0) hC (fun u => h u 0)
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) h0).trans ?_)
  linarith

lemma change_axes {K : Type} [Field K] [Fintype K] {d e : K} (h : d ≠ e)
    (f : K → K → ℂ) :
    (∑ s, ∑ x, f s x) = ∑ u, ∑ v, f (u+v) (d*u+e*v) := by
  let g : K × K → K × K := fun r => (r.1+r.2,d*r.1+e*r.2)
  have hg : Function.Injective g := by
    rintro ⟨x,y⟩ ⟨z,t⟩ he
    have h1 : x+y = z+t := congrArg Prod.fst he
    have h2 : d*x+e*y = d*z+e*t := congrArg Prod.snd he
    have hx : x = z := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr h)
      linear_combination h2 - e * h1
    have hy := add_left_cancel ((congrArg (· + y) hx).symm.trans h1)
    exact Prod.ext hx hy
  let E := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg)
  have he := Equiv.sum_comp E (Function.uncurry f)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at he
  exact he.symm

lemma pair_unit (g : (Fin 2 → (ZMod p)ˣ) → ℂ) :
    (∑ y, g y) = ∑ u : (ZMod p)ˣ, ∑ v : (ZMod p)ˣ, g ![u,v] := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin 2 => (ZMod p)ˣ)),Fintype.sum_prod_type]
  refine sum_congr rfl fun u _ => ?_
  refine Fintype.sum_equiv (Equiv.funUnique _ _) _ _ fun y => ?_
  apply congrArg g
  funext i
  fin_cases i <;> rfl
end KmsFkm.Pencil

end
end

section
open Finset Filter KmsFkm.Toric
noncomputable section
namespace KmsFkm.Pencil
open Roots
variable {p n k : ℕ} [Fact p.Prime]

def integrand (f : ZMod p → ℂ) (b : Four → ZMod p) (l s x : ZMod p) :=
  mix (fun i => f (x + b i * s)) * ZMod.stdAddChar (l*s)

def complete (k : ℕ) (b : Four → ZMod p) (l : ZMod p) :=
  ∑ s : (ZMod p)ˣ, ∑ x, integrand (traceKl k p) b l s x

lemma integrand_norm {f : ZMod p → ℂ} {C : ℝ} (h : ∀ y, ‖f y‖ ≤ C)
    (b : Four → ZMod p) (l s x : ZMod p) : ‖integrand f b l s x‖ ≤ C^4 := by
  rw [integrand, norm_mul, AddChar.norm_apply, mul_one]
  exact mix_bound fun i => h _

lemma change_row (n : ℕ) (b : Four → ZMod p) (l s : ZMod p) :
    ‖(∑ x, integrand (traceKl (n+1) p) b l s x) -
        ∑ x, integrand (aug n) b l s x‖ ≤ 8 * ((n+1:ℕ):ℝ)^4 := by
  let D := 2 * ((n+1:ℕ):ℝ)^4
  let exc := univ.image (fun i => -(b i * s))
  let E := fun x => integrand (traceKl (n+1) p) b l s x - integrand (aug n) b l s x
  have hE (x : ZMod p) (_ : x ∈ univ) (hx : x ∉ exc) : E x = 0 := by
    have h (i) : x + b i * s ≠ 0 := by
      intro he
      exact hx (mem_image.mpr ⟨i,mem_univ _,(eq_neg_of_add_eq_zero_left he).symm⟩)
    simp only [E,integrand,aug_eq n (h _),sub_self]
  rw [← sum_sub_distrib,← sum_subset (subset_univ exc) hE]
  have he (x) : ‖E x‖ ≤ D := by
    refine (norm_sub_le _ _).trans ?_
    rw [show D = ((n+1:ℕ):ℝ)^4 + ((n+1:ℕ):ℝ)^4 by exact two_mul _]
    exact add_le_add (integrand_norm (traceKl_bound (Nat.succ_pos n)) _ _ _ _)
      (integrand_norm (aug_bound n) _ _ _ _)
  have hec : (exc.card : ℝ) ≤ 4 := by
    exact_mod_cast (show exc.card ≤ 4 from card_image_le.trans_eq (by simp [Four]))
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun x _ => he x)).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hec (show 0 ≤ D by unfold D; positivity)).trans_eq ?_
  unfold D
  ring

lemma add_back (n : ℕ) (b : Four → ZMod p) (l : ZMod p) :
    ‖complete (n+1) b l‖ ≤
      ‖∑ s, ∑ x, integrand (aug n) b l s x‖ + 9 * p * ((n+1:ℕ):ℝ)^4 := by
  let H := fun s => ∑ x, integrand (aug n) b l s x
  have hH : ‖H 0‖ ≤ p * ((n+1:ℕ):ℝ)^4 :=
    field_sum_bound (integrand_norm (aug_bound n) _ _ _)
  have hd : ‖complete (n+1) b l - ∑ s : (ZMod p)ˣ, H s‖ ≤
      (p:ℝ) * (8 * ((n+1:ℕ):ℝ)^4) := by
    rw [complete,← sum_sub_distrib]
    exact unit_sum_bound (by positivity) fun s => change_row n b l s
  change _ ≤ ‖∑ s, H s‖ + _
  rw [split_unit H]
  have he' := norm_sub_le ((∑ s : (ZMod p)ˣ, H s) + H 0) (H 0)
  rw [add_sub_cancel_right] at he'
  have hf := norm_add_le (complete (n+1) b l - ∑ s : (ZMod p)ˣ, H s)
    (∑ s : (ZMod p)ˣ, H s)
  rw [sub_add_cancel] at hf
  linarith

lemma pair_formula (n : ℕ) (b : Four → ZMod p) (d e l : ZMod p) :
    surface n (axisTwo b d e) l =
      ∑ u : (ZMod p)ˣ, ∑ v : (ZMod p)ˣ, integrand (aug n) b l
        ((u : ZMod p) + v) (d * (u : ZMod p) + e * (v : ZMod p)) := by
  rw [surface, pair_unit]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  have h (i : Four) : input (axisTwo b d e) ![u,v] i =
      d * (u : ZMod p) + e * (v : ZMod p) + b i * ((u : ZMod p) + v) := by
    rw [input,Fin.sum_univ_two]
    change (d+b i)*(u : ZMod p) + (e+b i)*(v : ZMod p) = _
    ring
  have ht : twist l ![u,v] = l * ((u : ZMod p) + v) := by
    rw [twist,Fin.sum_univ_two,mul_add]
    rfl
  simp only [integrand,h,ht]

lemma compete_with_pair (n : ℕ) (b : Four → ZMod p) {d e : ZMod p} (hde : d ≠ e)
    (l : ZMod p) :
    ‖complete (n+1) b l‖ ≤
      ‖surface n (axisTwo b d e) l‖ + 11 * p * ((n+1:ℕ):ℝ)^4 := by
  refine (add_back n b l).trans ?_
  rw [change_axes hde,pair_formula]
  have hd := drop_two (f := fun u v => integrand (aug n) b l (u+v) (d*u+e*v))
    (show 0 ≤ ((n+1:ℕ):ℝ)^4 by positivity) (fun u v => integrand_norm (aug_bound n) _ _ _ _)
  linarith
end KmsFkm.Pencil

end
end

section
open Finset Filter KmsFkm.Toric
noncomputable section
namespace KmsFkm.Pencil
open Roots
variable {p n k : ℕ} [Fact p.Prime] {b : Four → ZMod p}

def ray (k : ℕ) (b : Four → ZMod p) (d : ZMod p) :=
  ∑ s : (ZMod p)ˣ, mix (fun i => traceKl k p ((d+b i) * (s : ZMod p)))

lemma complete_zero (k : ℕ) (b : Four → ZMod p) :
    complete k b 0 = ∑ d, ray k b d := by
  simp only [complete,ray]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [← Equiv.sum_comp (Equiv.mulRight₀ (s : ZMod p) s.ne_zero)]
  simp only [Equiv.mulRight₀_apply,integrand,zero_mul,AddChar.map_zero_eq_one,
    mul_one,add_mul]

lemma ray_eq {d : ZMod p} (hd : Usable (n+1) b d) :
    ray (n+1) b d = surface n (axisOne b d) 0 := by
  rw [ray,surface,← Equiv.sum_comp (Equiv.funUnique (Fin 1) (ZMod p)ˣ).symm]
  refine sum_congr rfl fun s _ => ?_
  have hx (i : Four) : (d+b i) * (s : ZMod p) ≠ 0 := mul_ne_zero (hd.1 i) s.ne_zero
  simp only [input,axisOne,Fintype.sum_unique,twist,zero_mul,AddChar.map_zero_eq_one,
    mul_one,Equiv.funUnique_symm_apply]
  change _ = mix (fun i => aug n ((d+b i) * (s : ZMod p)))
  simp only [aug_eq n (hx _)]

lemma ray_trivial (hk : 1 ≤ k) (b : Four → ZMod p) (d : ZMod p) :
    ‖ray k b d‖ ≤ p * (k:ℝ)^4 :=
  unit_sum_bound (by positivity) fun s => mix_bound fun i => traceKl_bound hk _

lemma sum_on_classes {α : Type} (s t : Finset α) (f : α → ℝ) {A B : ℝ}
    (hA : 0 ≤ A) (ha : ∀ x ∈ s, x ∈ t → f x ≤ A + B)
    (hb : ∀ x ∈ s, x ∉ t → f x ≤ B) :
    ∑ x ∈ s, f x ≤ t.card * A + s.card * B := by
  classical
  have h (x) (hx : x ∈ s) : f x ≤ (if x ∈ t then A else 0) + B := by
    by_cases ht : x ∈ t
    · rw [ite_eq_left ht]; exact ha x hx ht
    rw [ite_eq_right ht,zero_add]; exact hb x hx ht
  refine (sum_le_sum h).trans ?_
  rw [sum_add_distrib,sum_ite_mem,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  exact add_le_add_left (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card inter_subset_right)) hA) _

def rough (n : ℕ) : ℝ :=
  ((4 + countBound (n+1) : ℕ) : ℝ) * ((n+1:ℕ):ℝ)^4 + capacity n 1

lemma ray_bound (hn : 0 < n) :
    ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N < p →
      ∀ (b : Four → ZMod p), Function.Injective b →
      ‖complete (n+1) b 0‖ ≤ rough n * p * Real.sqrt p := by
  classical
  obtain ⟨N,hN⟩ := surface_bound n 1 false
  refine ⟨N+2*(n+1),?_⟩
  intro p _ hp b hb
  have hc := forbidden_card (k := n+1) (by omega) (by omega) hb
  have ha : 0 ≤ capacity n 1 * Real.sqrt p := by unfold capacity; positivity
  have hsq : 1 ≤ Real.sqrt (p:ℝ) := by
    have h1 : 1 ≤ (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_le
    simpa using Real.sqrt_le_sqrt h1
  rw [complete_zero]
  refine (norm_sum_le _ _).trans ((sum_on_classes univ (forbidden (n+1) b)
    (fun d => ‖ray (n+1) b d‖)
    (show 0 ≤ (p:ℝ) * ((n+1:ℕ):ℝ)^4 by positivity)
    (fun d _ _ => (ray_trivial (Nat.succ_pos n) b d).trans (le_add_of_nonneg_right ha))
    (fun d _ hd => ?_)).trans ?_)
  · have hu : Usable (n+1) b d := by
      by_contra hh
      exact hd (mem_filter.mpr ⟨mem_univ _,hh⟩)
    rw [ray_eq hu]
    simpa only [pow_one] using hN p (by omega) _ 0 (fun _ => rfl) (one_smooth hn hu)
  rw [card_univ,ZMod.card,rough,add_mul,add_mul]
  refine add_le_add ?_ (by exact le_of_eq (by ring))
  refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)) ?_
  refine le_trans (le_mul_of_one_le_right (by positivity) hsq) ?_
  exact le_of_eq (by ring)

def fine (n : ℕ) : ℝ := capacity n 2 + 11 * ((n+1:ℕ):ℝ)^4

lemma plane_bound (hn : 0 < n) :
    ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N < p →
      ∀ (b : Four → ZMod p), Function.Injective b → ∀ l : ZMod p,
      (l = 0 → ¬Outlier (n+1) b) →
      ‖complete (n+1) b l‖ ≤ fine n * p := by
  obtain ⟨N,hN⟩ := both_surfaces n
  refine ⟨N + 2*(n+1) + (5 + countBound (n+1)),?_⟩
  intro p _ hp b hb l hl
  obtain ⟨d,e,hd,he,hde⟩ := two_directions (k:=n+1) (by omega) (by omega) (by omega) hb
  have h : ‖surface n (axisTwo b d e) l‖ ≤ capacity n 2 * p := by
    by_cases h0 : l = 0
    · exact hN p (by omega) _ l false (fun _ => h0)
        (two_smooth hn hb hd he hde false l (by simp) (fun _ => hl h0))
    exact hN p (by omega) _ l true (by simp)
      (two_smooth hn hb hd he hde true l (fun _ => h0) (by simp))
  refine (compete_with_pair n b hde l).trans ((add_le_add_left h _).trans_eq ?_)
  unfold fine
  ring
end KmsFkm.Pencil

end
end
