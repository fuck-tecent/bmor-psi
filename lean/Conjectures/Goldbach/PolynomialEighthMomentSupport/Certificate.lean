import Mathlib
import Conjectures.Goldbach.PolynomialEighthMomentSupport.Local
import Conjectures.Goldbach.PolynomialEighthMomentSupport.Projection

-- CLocal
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

variable [Algebra.EssFiniteType ℚ H]

omit [CharZero F] [Algebra ℚ F] [IsScalarTower ℚ F H] [Algebra.EssFiniteType ℚ H] in
theorem scaled_change {u : J → H} {b l : I → H}
    (hz : IsTranscendenceBasis F z) (hu : IsTranscendenceBasis F u)
    (ha : IsTranscendenceBasis ℚ b) (hl : IsTranscendenceBasis ℚ l)
    (L : List J) (hL : ∀ j, j ∈ L) (N : List I) (hN : ∀ i, i ∈ N)
    (hp : ∀ n, (P n).Prime) (T : ℕ → H) (hT : Bounded T) (w : H)
    (h : Small P v (fun n =>
      (((Cartier.J hz hu).det ^ q * (Cartier.J ha hl).det) / e) ^ P n *
        twice hu hl L N P T q (w / (Cartier.J hz hu).det) (w / (Cartier.J ha hl).det) n)) :
    Small P v (fun n => twice hz ha L N P T q w w n * e⁻¹ ^ P n) := by
  have hh := Cartier.twice_change hz hu ha hl L hL N hN P hp T hT q w w
  apply Small.change _ hh
  convert h using 1
  funext n
  rw [div_pow _ e,div_eq_mul_inv _ (e^P n),inv_pow,mul_right_comm]

omit [Algebra ℚ F] [IsScalarTower ℚ F H] [DecidableEq I] [DecidableEq J] in
theorem full_test {u : J → H} {l : I → H}
    (hu : IsTranscendenceBasis F u) (hl : IsTranscendenceBasis ℚ l)
    (hv : IsNonarchimedean v) (hQ : ∀ a : ℚ, a ≠ 0 → v (algebraMap ℚ H a) = 1)
    (hn : ∃ y, 0 < v y ∧ v y < 1)
    {c : ℝ} {a d : H} (hc : 1 ≤ c) (ha : a ≠ 0)
    (hsep : (a = 1 ∧ c = 1 ∧ Gap v) ∨ (v a * c < 1 ∧ v a * c * c ≤ 1))
    (hbig : ∀ i, 1 ≤ v (l i))
    (hr : ∀ j y, v (euler hu j y) ≤ c * v y)
    (hs : ∀ i y, v (euler hl i y) ≤ c * v y)
    (L : List J) (N : List I) (ht : Tendsto P atTop atTop)
    {V : Type} [Fintype V] (t' : V → H) (i : ℕ → V → ℕ) (r s : H)
    (ht' : ∀ j, t' j ≠ 0) (hr0 : r ≠ 0) (hs0 : s ≠ 0) (hi : ∀ n j, i n j < P n)
    (hcost : v d * (∏ j, max 1 (v (t' j))^2) < v a ^ (N.length + L.length*q)) :
    Small P v (fun n => d ^ P n * twice hu hl L N P (shift t' i) q r s n) := by
  rcases hsep with ⟨rfl,rfl,hgap⟩|⟨hs₁,hs₂⟩
  · simp only [one_mul] at hr hs
    have hd (i : I) (y : H) (hy : v y ≤ 1) : v (partialD hl i y) ≤ 1 := by
      have h := hs i y
      change v (l i * partialD hl i y) ≤ v y at h
      rw [map_mul] at h
      exact (le_mul_of_one_le_left (v.nonneg _) (hbig i)).trans (h.trans hy)
    exact EightStableRing.small_discrete hv hQ hn hgap hl hd hu hl hr hs L N P ht t' i q r s
      ht' hr0 hs0 hi (by simpa using hcost)
  exact EightStableRing.small_dense hv hQ hu hl hc hr hs ha hs₁ hs₂ L N P ht t' i q r s
    ht' hr0 hs0 hi hcost

set_option maxHeartbeats 1400000 in
theorem local_test
    (ht : IsTranscendenceBasis ℚ t) (hz : IsTranscendenceBasis F z)
    (ha : IsTranscendenceBasis ℚ (Sum.elim (algebraMap F H ∘ t) z))
    (L : List J) (hL : ∀ j, j ∈ L) (N : List (I ⊕ J)) (hN : ∀ i, i ∈ N)
    (hp : ∀ n, (P n).Prime) (hP : Tendsto P atTop atTop)
    (hg : g ≠ 0) (hsafe : Safe x ha g)
    (he : e ≠ 0) (hbad : Bad x hz ha q v e) :
    ∃ A ∈ Algebra.adjoin ℤ (Set.range t), A ≠ 0 ∧
      ∀ B ∈ Algebra.adjoin ℤ (Set.range t), B ≠ 0 →
      ∀ i : ℕ → I → ℕ, (∀ n j, i n j < P n) →
        Small P v (fun n => twice hz ha L N P
          (shift (algebraMap F H ∘ t) i) q (algebraMap F H (A*B) * g)
            (algebraMap F H (A*B) * g) n * e⁻¹^P n) := by
  obtain ⟨hv,hQ,mode,hgap,hx,R,hR,hr,S,hS,hs,hlt⟩ := hbad
  let t' := algebraMap F H ∘ t
  let base := Sum.elim t' z
  let k := N.length + L.length*q
  let Z := S * v (∏ j, base j) * (R * v (∏ j, z j)) ^ q
  have hstrict : Z * weight v t / v e < 1 := (div_lt_one (v.pos he)).mpr hlt
  obtain ⟨a,c,ha0,hcost,hc,hdisc,hsep,hmode⟩ : ∃ (a : H) (c : ℝ), a ≠ 0 ∧
      Z * weight v t / v e < v a ^ k ∧ 1 ≤ c ∧ (c = 1 → Gap v) ∧
      ((a = 1 ∧ c = 1 ∧ Gap v) ∨ (v a * c < 1 ∧ v a * c * c ≤ 1)) ∧ (mode → c = 1) := by
    by_cases h : mode
    · exact ⟨1,1,one_ne_zero,by simpa using hstrict,le_rfl,fun _ => hgap h,
        .inl ⟨rfl,rfl,hgap h⟩,fun _ => rfl⟩
    obtain ⟨a,c,ha,hz,hc,hd,hsep⟩ := choose_scale hstrict v k
    exact ⟨a,c,ha,hz,hc,hd,hsep,fun hu => (h hu).elim⟩
  obtain ⟨u,hu,hunit,_,hru,hur,hfu⟩ := adapt hz v hv mode R hr c hc hdisc hmode
  obtain ⟨l,hl,hlit,hbig,hsl,hul,hfl⟩ := adapt ha v hv mode S hs c hc hdisc hmode
  let r₀ := (Cartier.J hz hu).det
  let s₀ := (Cartier.J ha hl).det
  let D := r₀^q * s₀
  have hD : v D ≤ Z := by
    unfold D Z
    rw [map_mul,map_pow,mul_comm]
    exact mul_le_mul (jacobian_le ha hs hl hlit)
      (pow_le_pow_left₀ (v.nonneg _) (jacobian_le hz hr hu hunit) q)
      (pow_nonneg (v.nonneg _) _) (mul_nonneg hS (v.nonneg _))
  have hW : 1 ≤ weight v t := weight_one t' v
  have hle := mul_le_mul_of_nonneg_right hD (zero_le_one.trans hW)
  have hn := nontrivial_of_gap_test (v := v) (x := e)
    (show D ≠ 0 from mul_ne_zero (pow_ne_zero q (J_det_ne hz hu)) (J_det_ne ha hl)) hW
    (hle.trans_lt hlt)
  let d := D/e
  have hd : v d * weight v t < v a ^ k := by
    rw [show d = D/e from rfl,map_div₀,div_mul_eq_mul_div]
    exact (div_le_div_of_nonneg_right hle (v.nonneg _)).trans_lt hcost
  have h' : ∃ A ∈ Algebra.adjoin ℤ (Set.range t), A ≠ 0 ∧
      ∀ B ∈ Algebra.adjoin ℤ (Set.range t), mode →
      (∀ i, v (t' i) ≤ 1) →
      v (algebraMap F H (A*B) * g / r₀) ≤ 1 ∧ v (algebraMap F H (A*B) * g / s₀) ≤ 1 := by
    by_cases hm : mode
    · have htr : trivialOn v F → v (g/r₀) ≤ 1 ∧ v (g/s₀) ≤ 1 := by
        apply Safe.unit ht hz ha hsafe hv (hx hm) hu hl
        · simpa only [hmode hm,one_mul,show mode = True from eq_true hm] using hru
        · simpa only [hmode hm,one_mul,show mode = True from eq_true hm] using hsl
      obtain ⟨A,hA,h0,h⟩ := multiplier hv hQ ht _ _ htr
      exact ⟨A,hA,h0,fun B hb _ hi => by rw [mul_div_assoc,mul_div_assoc]; exact h _ hb hi⟩
    exact ⟨1,Subalgebra.one_mem _,one_ne_zero,fun _ _ h => (hm h).elim⟩
  obtain ⟨A,hA,hA0,h'⟩ := h'
  refine ⟨A,hA,hA0,fun B hb hb0 i hi => ?_⟩
  let w := algebraMap F H (A*B) * g
  have hw : w ≠ 0 := mul_ne_zero ((map_ne_zero _).mpr (mul_ne_zero hA0 hb0)) hg
  apply scaled_change hz hu ha hl L hL N hN hp _ (bounded_shift t' i) w
  by_cases hm : mode
  · have hd' : v d * weight v t < 1 := by
      rw [show d = D/e from rfl,map_div₀,div_mul_eq_mul_div]
      exact (div_le_div_of_nonneg_right hle (v.nonneg _)).trans_lt hstrict
    exact EightUnit.small hv hQ hn (hgap hm) hu hl (hlit hm) (hur hm) (hul hm) t L N P hp hP q
      i hi (w/r₀) (w/s₀) (h' B hb hm) d hd'
  exact full_test hu hl hv hQ hn hc ha0 hsep (hbig hm) (hfu hm) (hfl hm) L N hP t' i
    (w/r₀) (w/s₀) (fun j => (map_ne_zero _).mpr (ht.1.transcendental j).ne_zero)
    (div_ne_zero hw (J_det_ne hz hu)) (div_ne_zero hw (J_det_ne ha hl)) hi hd

end
end CE

end

-- CRows
section
/-! A single certificate for every positive relative dimension. -/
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

theorem all_dimensions [Algebra.EssFiniteType ℚ H]
    {x : Fin 4 → H} (hx : AlgebraicIndependent ℚ x) (j : J → Fin 4)
    (hz : IsTranscendenceBasis F (x ∘ j))
    (ht : IsTranscendenceBasis ℚ t)
    (ha : IsTranscendenceBasis ℚ (Sum.elim (algebraMap F H ∘ t) (x ∘ j)))
    (Q : Polynomial ℚ) (hd : 4 ≤ Q.natDegree)
    (n : F) (hn : n ≠ 0)
    (eqn : Polynomial.aeval (x 0) Q + Polynomial.aeval (x 1) Q -
      Polynomial.aeval (x 2) Q - Polynomial.aeval (x 3) Q = algebraMap F H n)
    (q : ℕ) : ∃ f : H, f ≠ 0 ∧ EightAbs.Bound x j hz t ha q f := by
  have hd₁ : 1 < Q.natDegree := by omega
  choose P hp hl hc using fun m => Nat.exists_prime_gt_modEq_one m
    (show Q.natDegree ≠ 0 from (zero_lt_one.trans hd₁).ne')
  have hP : Tendsto P atTop atTop := tendsto_atTop_mono (fun m => (hl m).le) tendsto_id
  have hcong (m : ℕ) : P m % Q.natDegree = 1 := Eq.trans (hc m) (Nat.mod_eq_of_lt hd₁)
  let L := (Finset.univ : Finset J).toList
  let M := (Finset.univ : Finset I).toList
  let N := M.map (Sum.inl (β := J)) ++ L.map (Sum.inr (α := I))
  have hL (j : J) : j ∈ L := Finset.mem_toList.mpr (Finset.mem_univ _)
  have hM (i : I) : i ∈ M := Finset.mem_toList.mpr (Finset.mem_univ _)
  have hN : ∀ i, i ∈ N := by
    rintro (i|j)
    · exact List.mem_append_left _ (List.mem_map_of_mem (hM i))
    · exact List.mem_append_right _ (List.mem_map_of_mem (hL j))
  obtain ⟨V,_,y,_,e,hw,hg⟩ := geom x hx j t ha N hN P hp hP Q hd hcong
  rw [eqn] at hg
  let g := (Cartier.J ha hw).det *
    (x 0 ^ (Q.natDegree - 3) * x 1 * x 2 * x 3 / algebraMap F H n)
  have hg0 : g ≠ 0 :=
    mul_ne_zero (J_det_ne ha hw)
      (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (pow_ne_zero _ (hx.transcendental 0).ne_zero)
        (hx.transcendental 1).ne_zero) (hx.transcendental 2).ne_zero) (hx.transcendental 3).ne_zero)
        ((map_ne_zero _).mpr hn))
  have hsafe : Safe x ha g := fun v hv hf hu S hS hs =>
    EightGeom.bound v hv hf x hu y e hw ha n hn _ hd S hS hs
  obtain ⟨a,ha0,hs⟩ := spread hz ha L hL M hM hp hP q g hg (Bad x hz ha q)
    (fun _ _ h => ⟨h.1,h.2.1⟩) (fun _ _ _ h => h.mono)
    (fun _ _ h0 hb => local_test ht hz ha L hL N hN hp hP hg0 hsafe h0 hb)
  exact of_good j hz ha ha0 hs

theorem row [Algebra.EssFiniteType ℚ F] [Algebra.EssFiniteType F H]
    {x : Fin 4 → H} (hx : AlgebraicIndependent ℚ x) (j : J → Fin 4)
    (hz : IsTranscendenceBasis F (x ∘ j))
    (Q : Polynomial ℚ) (hd : 4 ≤ Q.natDegree)
    (n : F) (hn : n ≠ 0)
    (eqn : Polynomial.aeval (x 0) Q + Polynomial.aeval (x 1) Q -
      Polynomial.aeval (x 2) Q - Polynomial.aeval (x 3) Q = algebraMap F H n) :
    EightAbs.Available x j hz := by
  let : Algebra.EssFiniteType ℚ H := Algebra.EssFiniteType.comp ℚ F H
  obtain ⟨s,ht⟩ := exists_finset_isTranscendenceBasis ℚ F
  let t := (Subtype.val : ↥s → F)
  have ha : IsTranscendenceBasis ℚ (Sum.elim (algebraMap F H ∘ t) (x ∘ j)) := by
    have hu := (isTranscendenceBasis_equiv (Equiv.sumComm (↥s) J)).mpr (ht.sumElim_comp hz)
    convert hu using 1
    funext i
    cases i <;> rfl
  exact ⟨↥s,inferInstance,inferInstance,t,ht,ha,fun L =>
    ⟨L,le_rfl,all_dimensions hx j hz ht ha Q hd n hn eqn L⟩⟩

end
end CE

end
