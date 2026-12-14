import Conjectures.Goldbach.AlpogeResearchMixedPowerRarity.DenseBasisGround
import Mathlib

/- HashSelectDefs -/
section

/-! Paired points surviving a linear congruence in their distinguished coordinates. -/

namespace MixPow.Hash
open Finset
open scoped Classical

noncomputable section

def flatten (z : (Index → ℚ) × (Index → ℚ)) (i : Fin 2 × Index) : ℚ :=
  (![z.1,z.2] : Fin 2 → Index → ℚ) i.1 i.2

def key (p : ℕ) (z : (Index → ℚ) × (Index → ℚ)) : ZMod p × ZMod p :=
  ((z.1 none).num, (z.2 none).num)

def hitSet (T : Finset (Index → ℚ)) (p : ℕ) (a : ZMod p × ZMod p × ZMod p) :
    Finset (Fin 2 × Index → ℚ) :=
  ((T ×ˢ T).filter fun z => a.1 + a.2.1 * (key p z).1 + a.2.2 * (key p z).2 = 0).image flatten

def hits (T : ℕ → Finset (Index → ℚ)) (p : ℕ → ℕ)
    (a : ∀ k, ZMod (p k) × ZMod (p k) × ZMod (p k)) (k : ℕ) :
    Finset (Fin 2 × Index → ℚ) :=
  hitSet (T k) (p k) (a k)

theorem mem_hitSet {T : Finset (Index → ℚ)} {p : ℕ} {a : ZMod p × ZMod p × ZMod p}
    {w : Fin 2 × Index → ℚ} :
    w ∈ hitSet T p a ↔ (∀ j, (fun i => w (j,i)) ∈ T) ∧
      a.1 + a.2.1 * (w (0,none)).num + a.2.2 * (w (1,none)).num = 0 := by
  constructor
  · intro h
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp h
    obtain ⟨hxy,he⟩ := mem_filter.mp hxy
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    refine ⟨?_,he⟩
    intro j
    fin_cases j
    · exact hx
    · exact hy
  · rintro ⟨hw,he⟩
    refine mem_image.mpr ⟨(fun i => w (0,i), fun i => w (1,i)),
      mem_filter.mpr ⟨mem_product.mpr ⟨hw 0,hw 1⟩,he⟩,?_⟩
    funext i
    rcases i with ⟨j,i⟩
    fin_cases j <;> rfl

theorem mem_hits {T : ℕ → Finset (Index → ℚ)} {p : ℕ → ℕ}
    {a : ∀ k, ZMod (p k) × ZMod (p k) × ZMod (p k)} {k : ℕ} {w : Fin 2 × Index → ℚ} :
    w ∈ hits T p a k ↔ (∀ j, (fun i => w (j,i)) ∈ T k) ∧
      (a k).1 + (a k).2.1 * (w (0,none)).num + (a k).2.2 * (w (1,none)).num = 0 :=
  mem_hitSet

end
end MixPow.Hash

end

/- HashSelectLimit -/
section

/-! The representation and degree diagonalization arguments adapt
BLLarge.exists_rep and BLLarge.avoid_nat from
PolynomialTripleCollisions.RowFields (Goldbach-Proofs, Apache-2.0).
The same choice works at every fixed degree on the ultrafilter. -/

namespace MixPow.Hash
open Filter BLLarge MvPolynomial
open scoped Classical

variable {σ τ : Type} {l : Ultrafilter ℕ}

private theorem bounded_rep (P : MvPolynomial σ (K l)) :
    ∃ (Q : ℕ → MvPolynomial σ ℚ) (D : ℕ), Represents l P Q ∧
      ∀ k, (Q k).totalDegree ≤ D := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨f,rfl⟩ : ∃ f : ℕ → ℚ, Germ.ofFun f = a :=
      Germ.inductionOn a (fun f => ⟨f,rfl⟩)
    exact ⟨fun k => C (f k), 0, fun x => by simp only [eval_C], fun _ => by simp⟩
  | add P R hp hr =>
    obtain ⟨Q,D,hQ,hD⟩ := hp
    obtain ⟨S,E,hS,hE⟩ := hr
    refine ⟨fun k => Q k + S k, max D E, ?_, fun k =>
      (totalDegree_add _ _).trans (max_le_max (hD k) (hE k))⟩
    intro x
    simp only [map_add, hQ x, hS x]
    rfl
  | mul_X P i hp =>
    obtain ⟨Q,D,hQ,hD⟩ := hp
    refine ⟨fun k => Q k * X i, D + 1, ?_, fun k =>
      (totalDegree_mul _ _).trans (Nat.add_le_add (hD k) (by simp))⟩
    intro x
    simp only [map_mul, eval_X, hQ x]
    rfl

def Detects (π : σ → τ) (S : Finset (τ → ℚ)) (D : ℕ) : Prop :=
  ∀ P : MvPolynomial σ ℚ, P.totalDegree ≤ D →
    (∀ z ∈ S, eval (fun i => z (π i)) P = 0) → P = 0

private theorem lift_dense {π : σ → τ} {S : ℕ → Finset (τ → ℚ)}
    (hd : ∀ D : ℕ, ∀ᶠ k in (l : Filter ℕ), Detects π (S k) D)
    (P : MvPolynomial σ (K l))
    (hP : ∀ z ∈ points l S, eval (fun i => z (π i)) P = 0) : P = 0 := by
  obtain ⟨Q,D,hQ,hD⟩ := bounded_rep P
  have hR : Represents l (rename π P) (fun i => rename π (Q i)) := by
    intro x
    simp only [eval_rename]
    exact hQ (fun i => x i ∘ π)
  have hvan : rename π P ∈ ideal l S := by
    apply mem_vanishingIdeal_iff.mpr
    intro x hx
    change eval x (rename π P) = 0
    rw [eval_rename]
    exact hP x hx
  have hzero : ∀ᶠ k in (l : Filter ℕ), Q k = 0 := by
    filter_upwards [hd D, hR.mem_ideal_iff.mp hvan] with k hdet he
    refine hdet _ (hD k) fun z hz => ?_
    simpa only [eval_rename, Function.comp_def] using he z hz
  apply MvPolynomial.funext
  intro x
  obtain ⟨f,rfl⟩ := BLGerm.representatives l x
  rw [map_zero]
  apply (hQ.eval_eq_zero f).mpr
  filter_upwards [hzero] with k hk
  rw [hk, map_zero]

theorem choose_dense {X : ℕ → ℕ} (hx : Tendsto X (l : Filter ℕ) atTop)
    {α : ℕ → Type} [∀ k, Nonempty (α k)] (π : σ → τ)
    (S : ∀ k, α k → Finset (τ → ℚ)) (good : ∀ k, α k → Prop)
    (h : ∀ D : ℕ, ∀ᶠ k in (l : Filter ℕ),
      ∃ a : α k, good k a ∧ Detects π (S k a) D) :
    ∃ a : ∀ k, α k, (∀ᶠ k in (l : Filter ℕ), good k (a k)) ∧
      ∀ P : MvPolynomial σ (K l),
        (∀ z ∈ points l (fun k => S k (a k)), eval (fun i => z (π i)) P = 0) → P = 0 := by
  let ok (k D : ℕ) := ∃ a : α k, good k a ∧ Detects π (S k a) D
  let d (k : ℕ) := Nat.findGreatest (ok k) (X k)
  let a (k : ℕ) := if he : ok k (d k) then he.choose else Classical.choice inferInstance
  have he (D : ℕ) : ∀ᶠ k in (l : Filter ℕ), good k (a k) ∧ Detects π (S k (a k)) D := by
    filter_upwards [hx.eventually (eventually_ge_atTop D), h D] with k hX hD
    have hl : D ≤ d k := Nat.le_findGreatest (P := ok k) hX hD
    have ho : ok k (d k) := Nat.findGreatest_spec (P := ok k) hX hD
    simp only [a, dite_eq_left ho]
    exact ⟨ho.choose_spec.1, fun P hP => ho.choose_spec.2 P (hP.trans hl)⟩
  exact ⟨a, (he 0).mono fun _ hk => hk.1, lift_dense (π := π) (S := fun k => S k (a k))
    (fun D => (he D).mono fun _ hk => hk.2)⟩

end MixPow.Hash

end

/- HashPruneDefs -/
section

/-! Rational evaluation columns and their Gram matrix. -/

namespace MixPow.Hash
open Matrix
variable {ι α : Type}

def cols (S : Finset α) (v : α → ι → ℚ) : Matrix ι ↥S ℚ :=
  Matrix.of fun i w => v w.1 i

def gram (S : Finset α) (v : α → ι → ℚ) : Matrix ι ι ℚ :=
  cols S v * (cols S v)ᵀ

@[simp] theorem cols_apply (S : Finset α) (v : α → ι → ℚ) (i : ι) (w : ↥S) :
    cols S v i w = v w.1 i := rfl

theorem gram_apply (S : Finset α) (v : α → ι → ℚ) (i j : ι) :
    gram S v i j = ∑ w ∈ S, v w i * v w j := by
  rw [gram, Matrix.mul_apply]
  simp only [cols_apply, transpose_apply]
  exact Finset.sum_attach S (fun w => v w i * v w j)

end MixPow.Hash

end

/- HashPruneGram -/
section

/-! Determinant bounds for integer evaluation vectors, and the effect of removing
one vector on the determinant. -/

namespace MixPow.Hash
open Matrix Finset
variable {ι α : Type} [Fintype ι] [DecidableEq ι] {S : Finset α} {v : α → ι → ℚ}

theorem gram_det_pos (h : ∀ x : ι → ℚ, (∀ w ∈ S, v w ⬝ᵥ x = 0) → x = 0) :
    0 < (gram S v).det := by
  have hker : Function.Injective (cols S v)ᵀ.mulVec := by
    intro x y hxy
    apply sub_eq_zero.mp
    apply h
    intro w hw
    have he : (cols S v)ᵀ *ᵥ (x-y) = 0 := by
      rw [Matrix.mulVec_sub,hxy,sub_self]
    exact congrFun he (⟨w,hw⟩ : ↥S)
  have hh := Matrix.PosDef.conjTranspose_mul_self _ hker
  rw [conjTranspose_eq_transpose_of_trivial,transpose_transpose] at hh
  exact hh.det_pos

theorem gram_det_int (hi : ∀ w ∈ S, ∀ i, ∃ z : ℤ, v w i = z) :
    ∃ z : ℤ, (gram S v).det = z := by
  choose u hu using hi
  let V : Matrix ι ↥S ℤ := Matrix.of fun i w => u w.1 w.2 i
  let f := Int.castRingHom ℚ
  have hv : f.mapMatrix (V * Vᵀ) = gram S v := by
    ext i j
    change f ((V * Vᵀ) i j) = _
    rw [Matrix.mul_apply, map_sum, gram, Matrix.mul_apply]
    refine sum_congr rfl fun w _ => ?_
    rw [map_mul,transpose_apply,transpose_apply,cols_apply,cols_apply,
      hu w.1 w.2 i,hu w.1 w.2 j]
    rfl
  refine ⟨(V * Vᵀ).det, ?_⟩
  change _ = f _
  rw [f.map_det,hv]

theorem gram_det_ge_one (hi : ∀ w ∈ S, ∀ i, ∃ z : ℤ, v w i = z)
    (h : 0 < (gram S v).det) : (1:ℝ) ≤ (gram S v).det := by
  obtain ⟨z,hz⟩ := gram_det_int hi
  rw [hz] at h ⊢
  have hpos : 0 < z := by exact_mod_cast h
  exact_mod_cast (show (1:ℤ) ≤ z by omega)

theorem gram_det_le {B : ℝ} (hb : ∀ w ∈ S, ∀ i, |(v w i : ℝ)| ≤ B) :
    ((gram S v).det : ℝ) ≤
      ((Fintype.card ι).factorial:ℝ) * ((S.card:ℝ)*B^2)^(Fintype.card ι) := by
  have hentry (i j : ι) : |(gram S v i j : ℝ)| ≤ (S.card:ℝ)*B^2 := by
    rw [gram_apply]
    push_cast
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _w ∈ S, B^2 := by
        refine sum_le_sum fun w hw => ?_
        rw [abs_mul,sq]
        exact mul_le_mul (hb w hw i) (hb w hw j) (abs_nonneg _)
          ((abs_nonneg _).trans (hb w hw i))
      _ = _ := by rw [sum_const,nsmul_eq_mul]
  rw [Matrix.det_apply']
  push_cast
  calc
    _ ≤ ∑ _σ : Equiv.Perm ι, ((S.card:ℝ)*B^2)^(Fintype.card ι) := by
      refine sum_le_sum fun σ _ => (le_abs_self _).trans ?_
      rw [abs_mul,abs_unit_intCast,one_mul,Finset.abs_prod]
      exact (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
        (fun i _ => hentry (σ i) i)).trans_eq (by simp)
    _ = _ := by rw [sum_const,card_univ,Fintype.card_perm,nsmul_eq_mul]

theorem gram_det_erase [DecidableEq α] (h : (gram S v).det ≠ 0) (w : ↥S) :
    (gram (S.erase w.1) v).det =
      (gram S v).det * (1 - ((cols S v)ᵀ * (gram S v)⁻¹ * cols S v) w w) := by
  have he : gram (S.erase w.1) v = gram S v +
      (-replicateCol Unit (v w.1)) * replicateRow Unit (v w.1) := by
    ext i j
    rw [gram_apply, sum_erase_eq_sub w.2, Matrix.add_apply,gram_apply]
    simp [Matrix.mul_apply, sub_eq_add_neg]
  rw [he,Matrix.det_add_mul _ _ (isUnit_iff_ne_zero.mpr h),Matrix.det_unique (n := Unit)]
  simp [Matrix.mul_apply,sub_eq_add_neg]

end MixPow.Hash

end

/- HashPrune -/
section

/-! Choosing a subset with small leverage scores. Minimize the log determinant
minus a fixed reward per retained column over sets of at least half the size.
Integrality ensures a minimizer is large enough to remove any one column. -/

namespace MixPow.Hash
open Matrix Finset
variable {ι α : Type} [Fintype ι] [DecidableEq ι]

private theorem log_gram_le {S : Finset α} {v : α → ι → ℚ} {B : ℝ}
    (hB : 1 ≤ B) (hb : ∀ w ∈ S, ∀ i, |(v w i : ℝ)| ≤ B)
    (hS : 2 ≤ S.card) (hd : 0 < (gram S v).det) :
    Real.log ((gram S v).det : ℝ) ≤ Real.log ((Fintype.card ι).factorial:ℝ) +
      Fintype.card ι * (Real.log S.card + 2*Real.log B) := by
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have hS₀ : 0 < S.card := by omega
  have hd₀ : (0 : ℝ) < (gram S v).det := by exact_mod_cast hd
  refine (Real.log_le_log hd₀ (gram_det_le hb)).trans_eq ?_
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_mul (by positivity) (by positivity), Real.log_pow]
  norm_num

private theorem score_le [DecidableEq α] {T : Finset α} {v : α → ι → ℚ}
    {θ : ℝ} (w : ↥T)
    (hd : 0 < (gram T v).det) (he : 0 < (gram (T.erase w.1) v).det)
    (hm : Real.log ((gram T v).det : ℝ) - θ * T.card ≤
      Real.log ((gram (T.erase w.1) v).det : ℝ) - θ * (T.erase w.1).card) :
    (((cols T v)ᵀ * (gram T v)⁻¹ * cols T v) w w : ℝ) ≤ θ := by
  have hd₀ : (0 : ℝ) < (gram T v).det := by exact_mod_cast hd
  have he₀ : (0 : ℝ) < (gram (T.erase w.1) v).det := by exact_mod_cast he
  have hc : ((T.erase w.1).card:ℝ) + 1 = T.card := by
    exact_mod_cast card_erase_add_one w.2
  have hlo : -θ ≤ Real.log (((gram (T.erase w.1) v).det:ℝ) / (gram T v).det) := by
    rw [Real.log_div he₀.ne' hd₀.ne']
    linarith only [hm,congr_arg (θ * ·) hc]
  have h' := hlo.trans (Real.log_le_sub_one_of_pos (div_pos he₀ hd₀))
  rw [gram_det_erase hd.ne' w,Rat.cast_mul,mul_div_cancel_left₀ _ hd₀.ne',
    Rat.cast_sub,Rat.cast_one] at h'
  linarith only [h']

theorem prune {ι α : Type} [Fintype ι] [DecidableEq ι]
    (S : Finset α) (v : α → ι → ℚ) {B θ : ℝ}
    (hB : 1 ≤ B)
    (hi : ∀ w ∈ S, ∀ i, ∃ z : ℤ, v w i = z)
    (hb : ∀ w ∈ S, ∀ i, |(v w i : ℝ)| ≤ B)
    (hs : ∀ T ⊆ S, S.card ≤ 2*T.card →
      ∀ x : ι → ℚ, (∀ w ∈ T, v w ⬝ᵥ x = 0) → x = 0)
    (hθ : 0 < θ)
    (h : 4 * (Real.log ((Fintype.card ι).factorial:ℝ) +
      Fintype.card ι * (Real.log S.card + 2*Real.log B)) < θ*S.card)
    (hS : 2 ≤ S.card) :
    ∃ T ⊆ S, (gram T v).det ≠ 0 ∧
      ∀ w : ↥T, (((cols T v)ᵀ * (gram T v)⁻¹ * cols T v) w w : ℝ) ≤ θ := by
  classical
  let A := S.powerset.filter fun T => S.card ≤ 2*T.card
  have hmem (T : Finset α) : T ∈ A ↔ T ⊆ S ∧ S.card ≤ 2*T.card := by
    simp only [A,mem_filter,mem_powerset]
  have hpos (T : Finset α) (hT : T ∈ A) : 0 < (gram T v).det :=
    gram_det_pos (hs T ((hmem T).mp hT).1 ((hmem T).mp hT).2)
  have h₀ : S ∈ A := (hmem S).mpr ⟨Subset.rfl, by omega⟩
  let cost (T : Finset α) := Real.log ((gram T v).det : ℝ) - θ * T.card
  obtain ⟨T,hT,hmin⟩ := exists_min_image A cost ⟨S,h₀⟩
  have hsub := ((hmem T).mp hT).1
  have hlo := Real.log_nonneg (gram_det_ge_one (fun w hw => hi w (hsub hw)) (hpos T hT))
  have hhi := log_gram_le hB hb hS (hpos S h₀)
  have hsize : 3*S.card < 4*T.card := by
    have ht := hmin S h₀
    unfold cost at ht
    have hc : θ * (3 * (S.card:ℝ)) < θ * (4 * (T.card:ℝ)) := by
      linarith only [ht,hlo,hhi,h]
    exact_mod_cast (lt_of_mul_lt_mul_left hc hθ.le)
  refine ⟨T,hsub,(hpos T hT).ne',fun w => ?_⟩
  have he : T.erase w.1 ∈ A := by
    refine (hmem _).mpr ⟨(erase_subset _ _).trans hsub,?_⟩
    have hc := card_erase_add_one w.2
    omega
  exact score_le w (hpos T hT) (hpos _ he) (hmin _ he)

end MixPow.Hash

end
