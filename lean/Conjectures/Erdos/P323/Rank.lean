import Mathlib
import Conjectures.Erdos.P323.Charts
import Conjectures.EmberEdisonNumberTheory.OaiHigherAbcRelativeJacobianTransfer.Unbounded_Transfer_JacobianInequalities
import Conjectures.EmberEdisonNumberTheory.OaiHigherAbcAffineNormalization.Unbounded_RamificationMean
import Conjectures.EmberEdisonNumberTheory.OaiVojtaConstantJetEncoding.Transcendence_Arith_AlgHeight_Int
/-
Erdős 323. Peilin Liu and OpenAI Dot, adapted for Goldbach and v4.36.0.
https://github.com/peilinliu66-dev/number-theory-notes/tree/4806cba98f15e64781335a06422da12e14761411/Erdos323
Arithmetic Jacobian results by OpenAI Math, with community ports on Goldbach.
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI
Count and statement copyright 2025–2026 The Formal Conjectures Authors.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Changes include grouping files, expanding local abbreviations, making instances
explicit, updating proofs, and identifying the two counting functions.
-/
-- UPrice
section
noncomputable section
open Module Matrix Finset Real Filter KaehlerDifferential
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open JSP269.Scale
open scoped Classical

namespace JSP269.Vertical
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ}
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
variable {K : Type} [Field K] [CharZero K] [Algebra.EssFiniteType ℚ K]

theorem chart_upper (jac : OAI.NumberTheory.Vojta.Unbounded.RelativeJacobianBound) (φ : K →+* U u)
    (hH : Tendsto H u atTop)
    (hht : ∀ x : K, ∃ C, ∀ᶠ n in u, height (evalK φ x n) ≤ C * H n)
    (b : Basis I K Ω[K⁄ℚ]) (g : J → K) (hg : ∀ j, g j ≠ 0)
    (x : ℕ → J → ℕ) (h : ∀ j, (Ultrafield.mk (fun n => (x n j : ℚ)) : U u) = φ (g j))
    (e₀ : I → J) (hb : ∀ i, b i = D ℚ K (g (e₀ i))) :
    ∀ᶠ n in u, minor (evRows φ (fieldRows b g) n) e₀ ≠ 0 ∧
      ∀ sel : Place ℚ → I → J, (∀ v, minor (evRows φ (fieldRows b g) n) (sel v) ≠ 0) →
        (∑ᶠ v : Place ℚ, v.weight * chart (evRows φ (fieldRows b g) n) (x n) (sel v) v)
         ≤ H n := by
  let M := fieldRows b g
  let A := {e : I → J // minor M e ≠ 0}
  have he₀ : minor M e₀ ≠ 0 := by
    have ht : minor M e₀ = b.det b := by
      change b.det (fun i => D ℚ K (g (e₀ i))) = _
      simp [←hb]
    rw [ht,b.det_self]; exact one_ne_zero
  let : Nonempty A := ⟨e₀,he₀⟩
  let f : A → I → K := fun a i => g (a.val i)
  let Jb : A → K := fun a => b.det (fun i => dlog ℚ (f a i))
  have hf : ∀ a i, f a i ≠ 0 := fun _ _ => hg _
  have hJ : ∀ a, Jb a ≠ 0 := by
    intro a ha
    have he := field_minor b g a.val
    exact a.property (he.trans ((congrArg ((∏ i, g (a.val i)) * ·) ha).trans (mul_zero _)))
  have hdeg : ∃ r, ∀ _i : ℕ, Module.finrank ℚ ℚ ≤ r := ⟨_,fun _ => le_rfl⟩
  have cheap : OAI.NumberTheory.Vojta.Unbounded.NegligibleFieldCost u H (fun _ => ℚ) := by
    refine ⟨fun _ => 1, fun _ => zero_lt_one, fun C => ?_⟩
    exact hH.eventually (eventually_ge_atTop (C 1 * OAI.NumberTheory.Vojta.Unbounded.cost 1 ℚ))
  have hbound := jac (F := fun _ => ℚ) (E := fun _ => ℚ) (isEvalK φ) hdeg hH cheap hht b f hf Jb (fun _ => rfl) hJ
    (show (0:ℝ) < 1 by norm_num)
  have hF (j : J) : ∀ᶠ n in u, (x n j : ℚ) = evalK φ (g j) n :=
    Ultrafield.mk_eq_iff.mp (h j)
  filter_upwards [hbound,eventually_all.mpr (ev_chart φ b g hg x h),eventually_all.mpr hF]
    with n hn he hx
  refine ⟨(he e₀).1.mpr he₀,fun sel hsel => ?_⟩
  let t : Place ℚ → A := fun v => ⟨sel v,(he _).1.mp (hsel v)⟩
  have hh := hn t
  simp only [OAI.NumberTheory.Vojta.Unbounded.charge_self,
    one_mul,zero_add] at hh
  apply le_trans _ hh
  refine le_of_eq (congrArg (fun z : Place ℚ → ℝ => ∑ᶠ v, z v) (funext fun v => ?_))
  change v.weight * chart _ _ _ _ = _
  unfold chart
  rw [(he (sel v)).2, show (fun i => (x n (sel v i) : ℚ)) =
    (fun i => evalK φ (f (t v) i) n) from funext fun i => hx _]

end JSP269.Vertical
end
end

-- RankLimit
section
noncomputable section
open Module Matrix Finset Real Filter KaehlerDifferential
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open JSP269.Scale
open scoped Classical

namespace JSP269.Vertical
variable {u : Ultrafilter ℕ} {P : ℕ → ℕ} {I T : Type} [Fintype I] [DecidableEq I] [Fintype T]
variable {K : Type} [Field K] [CharZero K] [Algebra.EssFiniteType ℚ K] {m k : ℕ}

theorem rank_limit (jac : OAI.NumberTheory.Vojta.Unbounded.RelativeJacobianBound) (φ : K →+* U u)
    (hp : Tendsto P u atTop) (hk : 0 < k)
    {θ δ : ℝ} (hθ : 0 < θ) (hδ : θ + θ ≤ δ) (hθ' : θ + θ < 1)
    (hht : ∀ a : K, ∃ C, ∀ᶠ n in u, height (evalK φ a n) ≤ C * log (P n))
    (b : Basis I K Ω[K⁄ℚ]) (g : Slots T m → K) (hg : ∀ j, g j ≠ 0)
    (x : ℕ → Slots T m → ℕ) (B : ℕ → Fin m → ℕ)
    (hx : ∀ j, (Ultrafield.mk (fun n => (x n j : ℚ)) : U u) = φ (g j))
    (hy : ∀ t, ∑ j, g (some (t,j)) ^ k = g none)
    (hl : ∀ n, Layer k (P n) δ (B n) (x n))
    (e₀ : I → Slots T m) (hb : ∀ i, b i = D ℚ K (g (e₀ i))) :
    (Fintype.card I : ℝ) * θ ≤ (k : ℝ) + 3 := by
  have htop : Tendsto (fun n => (P n : ℝ)) u atTop := tendsto_natCast_atTop_atTop.comp hp
  have hh : Tendsto (fun n => log (P n : ℝ)) u atTop := tendsto_log_atTop.comp htop
  have he := (tendsto_rpow_atTop hθ).comp htop
  have hupper := chart_upper jac φ hh hht b g hg x hx e₀ hb
  let A := evRows φ (fieldRows b g)
  have ht : ∀ᶠ n in u, ∀ i, tangent k (x n) (A n i) :=
    eventually_all.mpr fun i => eventually_all.mpr fun t => ev_kernel φ b g x hx hy i t
  obtain ⟨n, ⟨hn, hn'⟩, htt, hn'', hr⟩ :=
    (hupper.and (ht.and ((hp.eventually (eventually_gt_atTop 1)).and
      (he.eventually (eventually_ge_atTop (Fintype.card I : ℝ)))))).exists
  have hP : (1:ℝ) < P n := by exact_mod_cast hn''
  have hP' : 0 < (P n:ℝ) := zero_lt_one.trans hP
  let C := (P n : ℝ) ^ θ
  have hc : 0 < C := Real.rpow_pos_of_pos hP' _
  have hd : (Fintype.card I:ℝ) * C ≤ (P n:ℝ) ^ (θ+θ) := by
    rw [Real.rpow_add hP']; exact mul_le_mul_of_nonneg_right hr hc.le
  have hd₁ := hd.trans (Real.rpow_le_rpow_of_exponent_le hP.le hδ)
  have hd₂ : (Fintype.card I:ℝ) * C < P n :=
    hd.trans_lt ((Real.rpow_lt_rpow_of_exponent_lt hP hθ').trans_eq (Real.rpow_one _))
  have hl' := hl n
  obtain ⟨sel,hgood,hineq⟩ := weighted_price (A n) e₀ hn (layer_pos hl')
    (widths (P n) (B n)) (widths_pos hn'' hl'.2.1)
    ((P n : ℝ) ^ (k+2)) (by positivity) (layer_bill hn'' hl' (A n)) C hc
    (fun z h₁ h₂ => safe_kernel hn'' hk hl' z (tangent_combination _ _ htt z h₁) hd₁ hd₂ h₂)
  have h : log (C ^ Fintype.card I) - log ((P n:ℝ) ^ (k+2)) ≤ log (P n:ℝ) :=
    hineq.trans (hn' sel hgood)
  unfold C at h
  rw [log_pow,log_pow,log_rpow hP'] at h
  push_cast at h
  apply le_of_mul_le_mul_right _ (log_pos hP)
  linarith

end JSP269.Vertical
end
end

-- URank
section
noncomputable section
open Module Matrix Finset Real Filter KaehlerDifferential IntermediateField
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open JSP269.Scale
open scoped Classical

namespace JSP269.Vertical
variable {u : Ultrafilter ℕ} {P : ℕ → ℕ} {T : Type} [Fintype T]
variable {m k : ℕ}

def uq (u : Ultrafilter ℕ) (f : ℕ → ℕ) : U u :=
  Ultrafield.mk fun n => (f n : ℚ)

theorem rank_cap (jac : OAI.NumberTheory.Vojta.Unbounded.RelativeJacobianBound)
    (hp : Tendsto P u atTop) (hp' : ∀ n, 1 < P n) (hk : 0 < k)
    {θ δ : ℝ} (hθ : 0 < θ) (hδ : θ + θ ≤ δ) (hθ' : θ + θ < 1)
    (x : ℕ → Slots T m → ℕ) (B : ℕ → Fin m → ℕ)
    (hl : ∀ n, Layer k (P n) δ (B n) (x n))
    (s : Fin m)
    (hai : AlgebraicIndependent ℚ (fun t => uq u (fun n => x n (some (t,s))))) :
    (Fintype.card T : ℝ) * θ ≤ (k : ℝ) + 3 := by
  let z : Slots T m → U u := fun j => uq u (fun n => x n j)
  let H : ℕ → ℝ := fun n => log (P n : ℝ)
  have hH : Tendsto H u atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hp)
  have hz (p) : z p ≠ 0 ∧ z p ∈ Ultrafield.bddHeight hH := by
    unfold z uq
    rw [Ultrafield.mk_ne_zero,Ultrafield.mk_mem_bddHeight]
    refine ⟨.of_forall (fun n => Nat.cast_ne_zero.mpr (layer_pos (hl n) p).ne'),
      ⟨((k+1:ℕ):ℝ),.of_forall fun n => ?_⟩⟩
    have h₁ : (1:ℝ) ≤ x n p := by
      exact_mod_cast (show 1 ≤ x n p from layer_pos (hl n) p)
    rw [←Int.cast_natCast (R := ℚ) (x n p),height_intCast,Int.norm_natCast,max_eq_right h₁]
    unfold H
    rw [← Real.log_pow]
    exact log_le_log (zero_lt_one.trans_le h₁) (by exact_mod_cast layer_upper (hp' n) (hl n) p)
  let K := adjoin ℚ (Set.range z)
  let : Algebra.EssFiniteType ℚ K := IntermediateField.essFiniteType_iff.mpr
    (fg_adjoin_of_finite (Set.finite_range z))
  let g : Slots T m → K := fun j => ⟨z j,subset_adjoin _ _ (Set.mem_range_self _)⟩
  have hspan : adjoin ℚ (Set.range g) = ⊤ := by
    apply IntermediateField.map_injective K.val
    rw [adjoin_map, ←Set.range_comp, ←AlgHom.fieldRange_eq_map,fieldRange_val]
    rfl
  let W : IntermediateField ℚ (U u) :=
    (Ultrafield.bddHeight hH).toIntermediateField (fun q => by
      change (q : U u) ∈ _; exact SubfieldClass.ratCast_mem _ _)
  have hK : K ≤ W := by
    apply adjoin_le_iff.mpr
    rintro _ ⟨p,rfl⟩
    exact (hz p).2
  let φ := K.val.toRingHom
  have hne (a) : g a ≠ 0 := fun h => (hz a).1 ((congrArg φ h).trans (map_zero _))
  have hsum (t : T) : ∑ j, g (some (t,j)) ^ k = g none := by
    apply φ.injective
    rw [map_sum]
    simp only [map_pow]
    change (∑ j : Fin m, z (some (t,j)) ^ k) = z none
    unfold z uq
    simp only [← map_pow,←map_sum]
    apply congrArg Ultrafield.mk
    funext n
    simp only [Finset.sum_apply,Pi.pow_apply]
    exact_mod_cast ((hl n).2.2 t).2
  obtain ⟨I,e,he,hsp,hli⟩ := exists_linearIndependent' K (D ℚ K ∘ g)
  let : Finite I := Finite.of_injective e he
  let : Fintype I := Fintype.ofFinite _
  have h := hsp.trans (show Submodule.span K (Set.range (D ℚ K ∘ g)) = ⊤ by
    rw [Set.range_comp]
    change dSpan ℚ (Set.range g) = ⊤
    rw [dSpan_eq_top, hspan]
    exact top_unique (le_acl _))
  let b := Basis.mk hli h.ge
  have hb (i : I) : b i = D ℚ K (g (e i)) := by simp [b]
  have hht := fun a : K => (Ultrafield.mem_bddHeight (h := hH) (x := φ a)).mp (hK a.property)
  have hup := rank_limit jac φ hp hk hθ hδ hθ' hht b g hne x B (fun _ => rfl) hsum hl e hb
  have h₁ : AlgebraicIndependent ℚ (fun t => g (some (t,s))) :=
    AlgebraicIndependent.of_comp K.val hai
  have h₂ := (ai_iff_li_differential.mp h₁).fintype_card_le_finrank
  rw [Module.finrank_eq_card_basis b] at h₂
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h₂) hθ.le).trans hup

end JSP269.Vertical
end
end

-- Escape
section
noncomputable section
open Finset Filter MvPolynomial
open OAI.NumberTheory.Vojta.Geometry
open JSP269.Scale
open scoped Classical NNRat

namespace JSP269.Vertical
variable {u : Ultrafilter ℕ} {m t : ℕ}

lemma escape_grid (q : MvPolynomial (Fin t) ℚ) (hq : q ≠ 0)
    (S : Finset (Fin m → ℕ)) (j : Fin m)
    (hs : q.totalDegree < (S.image (fun x => x j)).card) :
    ∃ a : Fin t → Fin m → ℕ, (∀ i, a i ∈ S) ∧ eval (fun i => (a i j:ℚ)) q ≠ 0 := by
  let A := (S.image (fun x => x j)).image (Nat.cast : ℕ → ℚ)
  have he : A.card = (S.image (fun x => x j)).card :=
    card_image_of_injective _ Nat.cast_injective
  have hx : (q.totalDegree:ℚ≥0) < A.card := by rw [he]; exact_mod_cast hs
  have hp : (0:ℚ≥0) < A.card := (Nat.cast_nonneg _).trans_lt hx
  let W := Fintype.piFinset fun _ : Fin t => A
  have h : ((W.filter (fun x => eval x q = 0)).card:ℚ≥0) / A.card ^ t < 1 :=
    (schwartz_zippel_totalDegree hq A).trans_lt ((div_lt_one hp).mpr hx)
  have hz : ∃ x ∈ W, eval x q ≠ 0 := by
    by_contra! hn
    rw [filter_true_of_mem hn,show W.card = A.card ^ t from Fintype.card_piFinset_const _ t,
      Nat.cast_pow,div_self (by positivity)] at h
    exact (lt_irrefl _ h)
  obtain ⟨x,hx,hnx⟩ := hz
  have hl (i) : ∃ y ∈ S, (y j:ℚ) = x i := by
    obtain ⟨v,hv,hv'⟩ := mem_image.mp (Fintype.mem_piFinset.mp hx i)
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    exact ⟨y,hy,hv'⟩
  choose a ha ha' using hl
  exact ⟨a,ha,by rw [funext ha']; exact hnx⟩

def Escape (q : ℕ → MvPolynomial (Fin t) ℚ) : Prop :=
  (∀ i, q i ≠ 0) ∧
  ∀ p : MvPolynomial (Fin t) ℚ, p ≠ 0 → ∀ᶠ i in atTop, p ∣ q i

lemma escape_exists (t : ℕ) : ∃ q : ℕ → MvPolynomial (Fin t) ℚ, Escape q := by
  let : Countable (MvPolynomial (Fin t) ℚ) := by
    exact (AddMonoidAlgebra.coeff_injective (R := ℚ) (M := Fin t →₀ ℕ)).countable
  obtain ⟨f,hf⟩ := exists_surjective_nat (MvPolynomial (Fin t) ℚ)
  let s (n : ℕ) := (range n).filter fun j => f j ≠ 0
  refine ⟨fun n => ∏ j ∈ s n, f j,fun _ => prod_ne_zero_iff.mpr
    (fun j hj => (mem_filter.mp hj).2),?_⟩
  intro p hp
  obtain ⟨j,rfl⟩ := hf p
  filter_upwards [eventually_gt_atTop j] with n hn
  exact dvd_prod_of_mem _ (mem_filter.mpr ⟨mem_range.mpr hn,hp⟩)

lemma escape_independent {q : ℕ → MvPolynomial (Fin t) ℚ}
    (h : Escape q) (hu : (u : Filter ℕ) ≤ atTop)
    (x : ℕ → Fin t → ℕ) (hx : ∀ n, eval (fun i => (x n i:ℚ)) (q n) ≠ 0) :
    AlgebraicIndependent ℚ (fun i => uq u (fun n => x n i)) := by
  rw [algebraicIndependent_iff]
  intro p hp
  by_contra hn
  let y : Fin t → ℕ → ℚ := fun i n => x n i
  let φ : (ℕ → ℚ) →ₐ[ℚ] U u := Ultrafield.mk.toRatAlgHom
  have he : φ (aeval y p) = 0 := by
    rw [comp_aeval_apply]
    exact hp
  have he' := Ultrafield.mk_eq_zero.mp he
  obtain ⟨n,hn',hd⟩ := (he'.and ((h.2 p hn).filter_mono hu)).exists
  have h₀ : eval (fun i => (x n i : ℚ)) p = 0 := by
    change Pi.evalAlgHom ℚ (fun _ : ℕ => ℚ) n (aeval y p) = 0 at hn'
    rw [comp_aeval_apply,aeval_eq_eval] at hn'
    exact hn'
  obtain ⟨r,hr⟩ := hd
  exact hx n (by rw [hr,map_mul,h₀,zero_mul])

end JSP269.Vertical
end
end

