import Conjectures.Goldbach.KcShiftThm115RTupleAverage.CofactorWeights
import Conjectures.Goldbach.KcShiftThm115RTupleAverage.PrimePowers
import Conjectures.Goldbach.KcShiftThm115RTupleAverage.VaughanIdentity
import Conjectures.Goldbach.KcShiftThm115RTupleAverage.VaughanSum

open Finset Filter KcShiftTII KcShiftSharp KcShiftP71 KcShiftP71.TypeI

namespace KcShiftTuple

/-- Lemma 15.1 before inserting the logarithmic size of the marking family.
The main term uses the actual square mean of the cofactor weights. -/
theorem weighted_cofactors {θ ζ ι ϱ C E : ℝ} {k : ℕ}
    (hp : ParamHypS θ ζ ι ϱ (1/11) C E ζ k) {N : ℤ} (hN : N ≠ 0) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ x : ℝ in atTop, ∀ (lam : ℕ → ℝ)
      (D S : Finset ℕ) (h c : ℕ → ℂ) (Q M : ℝ), 0 < Q → 0 ≤ M →
      Family x k lam (B0parS (1/11) C E ζ ζ ι ϱ k) θ → 0 ≤ Sbound k lam →
      0 < Vmass x N k lam → Vmass x N k lam ≤ 1 → D ⊆ Aset x N k lam →
      (∀ a ∈ D, 0 < a ∧ ‖h a‖ ≤ 1) → (∀ q ∈ S, Q < (q : ℝ) ∧ ‖c q‖ ≤ M) →
      (D.card : ℝ) ≤ x^(1/6:ℝ) →
      let L := Real.log x
      let z := Real.exp (L^ζ)
      let U := x^(1/10:ℝ)
      let v := fun a q : ℕ => ((a : ℤ)*q+N).toNat
      (∀ a ∈ D, ∀ q ∈ S, 4*x^(3/4:ℝ) ≤ (a:ℝ)*q+N ∧ (a:ℝ)*q+N ≤ x ∧ z < (v a q : ℝ)) →
      ‖∑ q ∈ S, ∑ a ∈ D, h a*c q*((primeLog (v a q) - Phi z U U (v a q) : ℝ) : ℂ)‖ ≤
        A * Sbound k lam * x * L^(2-C-E/2) * Real.sqrt ((∑ q ∈ S, ‖c q‖^2)/Q) + A*x^(2/3:ℝ)*M := by
  classical
  obtain ⟨A,hA,main⟩ := vaughan_typeII_sum hp hN
  obtain ⟨B,hB,hprime⟩ := prime_power_error
  refine ⟨max A B,lt_of_lt_of_le hA (le_max_left _ _),?_⟩
  filter_upwards [main,eventually_ge_atTop (1:ℝ),Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop 1)] with x hsum hx hxL
  intro lam D S h c Q M hQ hM hf hS hV hV1 hD ha hq hsize L z U v hgeo
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hL : 0 < L := zero_lt_one.trans_le hxL
  have h1 := Real.one_le_rpow hx (by norm_num : (0:ℝ) ≤ 1/10)
  have hU : U ≤ x^(3/4:ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have hq' (q : ℕ) (hs : q ∈ S) : 0 < q := by exact_mod_cast hQ.trans (hq q hs).1
  have hgeo' (a : ℕ) (hd : a ∈ D) (q : ℕ) (hs : q ∈ S) :
      0 < (a:ℤ)*q+N ∧ (v a q : ℝ) = (a:ℝ)*q+N := by
    have h := (hgeo a hd q hs).1
    have hpos : 0 < (a:ℝ)*q+N := lt_of_lt_of_le (by positivity) h
    have hz' : (0:ℤ) < (a:ℤ)*q+N := by exact_mod_cast hpos
    refine ⟨hz',?_⟩
    have he := Int.toNat_of_nonneg hz'.le
    exact_mod_cast he
  let w := fun n => ArithmeticFunction.vonMangoldt n*Rz z n-Phi z U U n
  let err := fun n => primeLog n - ArithmeticFunction.vonMangoldt n*Rz z n
  have hpow := hprime hx hM N D S h c ha (fun q hs => (hq q hs).2) hsize
    (fun a had q hqs => ⟨(hgeo' a had q hqs).1,(hgeo a had q hqs).2.2,
      (hgeo' a had q hqs).2.trans_le (hgeo a had q hqs).2.1⟩)
  let M' := max 1 M
  have hMp : 0 < M' := zero_lt_one.trans_le (le_max_left _ _)
  let c' := fun q => if q ∈ S then c q/(M':ℂ) else 0
  let h' := fun a => if a ∈ D then h a else 0
  have h'bd (a) : ‖h' a‖ ≤ 1 := by by_cases had : a ∈ D <;> simp [h',had,(fun h => (ha a h).2)]
  have hcn (q) (hs : q ∈ S) : ‖c' q‖ = ‖c q‖/M' := by simp [c',hs,Complex.norm_real,abs_of_pos hMp]
  have c'bd (q) : ‖c' q‖ ≤ 1 := by
    by_cases hs : q ∈ S
    · rw [hcn _ hs]; exact (div_le_one hMp).mpr ((hq q hs).2.trans (le_max_right _ _))
    · simp [c',hs]
  have c'zero (q) (hs : q ∉ S) : c' q = 0 := by simp [c',hs]
  let F := fun n : ℕ => Gh x N k lam h' c' ((n:ℤ)-N)
  have supp := cofactor_support D S h c' hD (fun a hd => (ha a hd).1) hq' c'zero
    (fun a hd q hs => ⟨(hgeo a hd q hs).1,(hgeo a hd q hs).2.1⟩)
  have hs := hsum lam hf hS h' h'bd c' c'bd Q hQ S (fun q hs => (hq q hs).1) c'zero supp
  have hid := vaughan_identity ⌊x⌋₊ z U h1 F (fun n hn => by
    have h := supp n hn
    have hv : U < (n : ℝ) := by nlinarith only [hU,h.1,Real.rpow_pos_of_pos hx0 (3/4:ℝ)]
    exact ⟨hv,by have := h1.trans hv.le; exact_mod_cast this,Nat.le_floor h.2⟩)
  change ‖∑ m ∈ _, ∑ n ∈ _, _ * F (m*n)‖ ≤ _ at hs
  rw [← hid] at hs
  have hr := cofactor_weights D S h c' hD (fun a hd => (ha a hd).1) hq' c'zero (Icc 1 ⌊x⌋₊)
    (fun a hd q hqs => ⟨(hgeo' a hd q hqs).1.le,mem_Icc.mpr ⟨by have := (hgeo' a hd q hqs).1; omega,
      Nat.le_floor ((hgeo' a hd q hqs).2.trans_le (hgeo a hd q hqs).2.1)⟩⟩) (fun n => (w n:ℂ))
  change ‖∑ n ∈ Icc 1 ⌊x⌋₊, (w n:ℂ)*Gh x N k lam h' c' ((n:ℤ)-N)‖ ≤ _ at hs
  rw [hr,norm_mul, norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hV,norm_one] at hs
  let Z := ∑ q ∈ S, ∑ a ∈ D, h a*c q*(w (v a q):ℂ)
  have hZ : (∑ q ∈ S, ∑ a ∈ D, h a*c' q*(w (v a q):ℂ)) = Z/(M':ℂ) := by
    dsimp only [Z]; simp only [sum_div]
    apply sum_congr rfl; intro q hqs
    apply sum_congr rfl; intro a _
    simp [c',hqs]; ring
  change (1/Vmass x N k lam)*‖∑ q ∈ S, ∑ a ∈ D, h a*c' q*(w (v a q):ℂ)‖ ≤ _ at hs
  rw [hZ,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hMp] at hs
  let σ := Real.sqrt ((∑ q ∈ S, ‖c q‖^2)/Q)
  have hσ : Real.sqrt ((∑ q ∈ S, ‖c' q‖^2)/Q) = σ / M' := by
    have he : ∑ q ∈ S, ‖c' q‖^2 = (∑ q ∈ S, ‖c q‖^2)/M'^2 := by
      rw [sum_div]; exact sum_congr rfl fun q hqs => by rw [hcn q hqs,div_pow]
    rw [he,div_right_comm,Real.sqrt_div (by positivity),Real.sqrt_sq hMp.le]
  rw [hσ] at hs
  let G := Sbound k lam*x*L^(2-C-E/2)*σ
  have hG : 0 ≤ G := by dsimp [G,σ]; positivity
  have hZm : ‖Z‖ ≤ A*G := by
    have hi : 1 ≤ 1/Vmass x N k lam := (one_le_div hV).mpr hV1
    have hle := (le_mul_of_one_le_left (div_nonneg (norm_nonneg Z) hMp.le) hi).trans hs
    apply (div_le_div_iff_of_pos_right hMp).mp
    convert hle using 1; dsimp [G,σ,L]; ring
  have he : (∑ q ∈ S, ∑ a ∈ D, h a*c q*((primeLog (v a q)-Phi z U U (v a q):ℝ):ℂ)) =
      (∑ q ∈ S, ∑ a ∈ D, h a*c q*(err (v a q):ℂ)) + Z := by
    dsimp [Z]; simp only [← sum_add_distrib]
    apply sum_congr rfl; intro q _
    apply sum_congr rfl; intro a _
    dsimp [err,w]; push_cast; ring
  rw [he]
  apply (norm_add_le _ _).trans
  have h := add_le_add (hpow.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_max_right A B) (by positivity)) hM)) (hZm.trans (mul_le_mul_of_nonneg_right (le_max_left A B) hG))
  convert h using 1; dsimp [G,σ,L]; ring

end KcShiftTuple
