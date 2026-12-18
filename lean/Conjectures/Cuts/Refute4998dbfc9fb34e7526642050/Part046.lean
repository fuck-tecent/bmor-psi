import Conjectures.Cuts.Refute4998dbfc9fb34e7526642050.Part045

open MvPolynomial

namespace Port322
section Source491
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PolyAction
open MvPolynomial Port322.MvPolynomial
variable {K : Type*} [Field K]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma span_evalVec_of_test {σ : Type*} [Finite σ] (s : Set (σ → K)) (d : ℕ)
    (h : ∀ p : MvPolynomial σ K, p.totalDegree ≤ d → (∀ x ∈ s, eval x p = 0) → p = 0) :
    Submodule.span K (evalVec d '' s) = ⊤ := by
  classical
  let _fm := Mon.monFintype (σ := σ) (d := d)
  by_contra hn
  obtain ⟨f, hf, hmf⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top
    (lt_top_iff_ne_top.mpr hn) inferInstance
  obtain ⟨v, rfl⟩ := (dotProductEquiv K (Mon σ d)).surjective f
  have hp := h (fromCoeffs v) (totalDegree_fromCoeffs v) (by
    intro x hx
    rw [eval_fromCoeffs, ← Submodule.mem_bot K, ← hmf]
    exact ⟨evalVec d x, Submodule.subset_span ⟨x, hx, rfl⟩, rfl⟩)
  have hv : v = 0 := by
    rw [← coeffVec_fromCoeffs v, hp, map_zero]
  exact hf (by rw [hv, map_zero])
variable {σ : Type*} [Finite σ] {d : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma span_evalVec_grid (s : Set (σ → K)) (grid : σ → Finset K)
    (p : MvPolynomial σ K) (hp : p ≠ 0)
    (hd : ∀ i, degreeOf i p + d < (grid i).card)
    (hs : ∀ x, (∀ i, x i ∈ grid i) → eval x p ≠ 0 → x ∈ s) :
    Submodule.span K (evalVec d '' s) = ⊤ := by
  apply span_evalVec_of_test
  intro q hq hv
  have h : p * q = 0 := by
    apply eq_zero_of_eval_zero_at_prod_finset _ grid
    · intro i
      apply lt_of_le_of_lt _ (hd i)
      exact (degreeOf_mul_le _ _ _).trans
        (Nat.add_le_add_left ((degreeOf_le_totalDegree q i).trans hq) _)
    · intro x hx
      rw [map_mul]
      by_cases hz : eval x p = 0
      · rw [hz, zero_mul]
      rw [hv x (hs x hx hz), mul_zero]
  exact (mul_eq_zero.mp h).resolve_left hp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma span_evalVec_open (p : MvPolynomial σ K) (hp : p ≠ 0)
    (hd : Infinite K ∨ p.totalDegree + d < Nat.card K) :
    Submodule.span K (evalVec d '' {x : σ → K | eval x p ≠ 0}) = ⊤ := by
  have hgrid : ∃ grid : Finset K, p.totalDegree + d < grid.card := by
    rcases finite_or_infinite K with h | h
    · let _ := Fintype.ofFinite K
      exact ⟨Finset.univ, by
        simpa only [Finset.card_univ, Nat.card_eq_fintype_card]
          using hd.resolve_left (not_infinite_iff_finite.mpr h)⟩
    · obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq K (p.totalDegree + d + 1)
      exact ⟨s, by rw [hs]; exact Nat.lt_succ_self _⟩
  obtain ⟨grid, hgrid⟩ := hgrid
  exact span_evalVec_grid _ (fun _ => grid) p hp
    (fun i => lt_of_le_of_lt (Nat.add_le_add_right (degreeOf_le_totalDegree p i) _) hgrid)
    (fun _ _ hx => hx)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma span_evalVec [Infinite K] (d : ℕ) :
    Submodule.span K (Set.range (fun x : σ → K => evalVec d x)) = ⊤ := by
  simpa using span_evalVec_open (d := d) (1 : MvPolynomial σ K) one_ne_zero
    (Or.inl inferInstance)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma exists_basis_evalVec {s : Set (σ → K)}
    (hs : Submodule.span K (evalVec d '' s) = ⊤) :
    ∃ x : Mon σ d → σ → K, (∀ i, x i ∈ s) ∧
      ∃ b : Module.Basis (Mon σ d) K (Mon σ d → K), ∀ i, b i = evalVec d (x i) := by
  classical
  let _fm := Mon.monFintype (σ := σ) (d := d)
  let b := Module.Basis.ofSpan hs.ge
  let b' := b.reindex (b.indexEquiv (Pi.basisFun K (Mon σ d)))
  have h : ∀ i, ∃ x ∈ s, evalVec d x = b' i := by
    intro i
    have hr : Set.range b' ⊆ evalVec d '' s := by
      unfold b'
      rw [Module.Basis.range_reindex]
      exact Module.Basis.ofSpan_subset hs.ge
    exact hr ⟨i, rfl⟩
  choose x hx he using h
  exact ⟨x, hx, b', fun i => (he i).symm⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma choose_sample {ι α : Type*} [Nonempty α] [Fintype ι]
    (v : α → ι → K) :
    ∃ t : ι → α, Submodule.span K (Set.range v) ≤ Submodule.span K (Set.range (v ∘ t)) := by
  obtain ⟨f, hf, hs, _⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range v)
  choose t ht using hf
  have hsiz : Fintype.card (Fin (Module.finrank K (Submodule.span K (Set.range v)))) ≤
      Fintype.card ι := by
    rw [Fintype.card_fin, ← Module.finrank_fintype_fun_eq_card K]
    exact Submodule.finrank_le _
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hsiz
  refine ⟨Function.extend e t (fun _ => Classical.ofNonempty), ?_⟩
  apply hs.ge.trans
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨e i, by rw [Function.comp_apply, e.injective.extend_apply, ht]⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma exists_eval_sample {α : Type*} [Nonempty α] (x : α → σ → K) (d : ℕ) :
    ∃ t : Mon σ d → α, ∀ p : MvPolynomial σ K, p.totalDegree ≤ d →
      (∀ i, eval (x (t i)) p = 0) → (∀ a, eval (x a) p = 0) := by
  let _fm := Mon.monFintype (σ := σ) (d := d)
  obtain ⟨t, ht⟩ := choose_sample (fun a => evalVec d (x a))
  use t
  intro p hp hv a
  let f := dotProductBilin K K (coeffVec d p)
  rw [← coeffVec_dotProduct _ hp]
  change evalVec d (x a) ∈ LinearMap.ker f
  refine ((ht.trans (Submodule.span_le.mpr ?_)) (Submodule.subset_span ⟨a, rfl⟩))
  rintro _ ⟨i, rfl⟩
  change coeffVec d p ⬝ᵥ evalVec d (x (t i)) = 0
  rw [coeffVec_dotProduct _ hp, hv]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mem_of_sum_evalVec_mem [Infinite K]
    {V : Type*} [AddCommGroup V] [Module K V]
    (S : Submodule K V) (c : Mon σ d → V)
    (h : letI := @Mon.monFintype; ∀ x : σ → K, (∑ m, evalVec d x m • c m) ∈ S)
    (m : Mon σ d) : c m ∈ S := by
  classical
  let _fm := Mon.monFintype (σ := σ) (d := d)
  have H (u : Mon σ d → K) : (∑ i, u i • c i) ∈ S := by
    have hu : u ∈ Submodule.span K (Set.range (evalVec d)) := by
      rw [span_evalVec]
      exact Submodule.mem_top
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨x, rfl⟩ := hu
      exact h x
    | zero => simp
    | add x y _ _ hx hy =>
      simpa only [Pi.add_apply, add_smul, Finset.sum_add_distrib] using S.add_mem hx hy
    | smul a u _ hu =>
      simpa only [Pi.smul_apply, smul_assoc, Finset.smul_sum] using S.smul_mem a hu
  simpa [Pi.single_apply] using H (Pi.single m 1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma coeff_mem_of_eval_mem [Infinite K]
    {R : Type*} [CommRing R] [Algebra K R]
    (S : Submodule K R) (p : MvPolynomial σ R)
    (h : ∀ x : σ → K, eval (fun i => algebraMap K R (x i)) p ∈ S)
    (m : σ →₀ ℕ) : coeff m p ∈ S := by
  let d := max m.degree p.totalDegree
  let _fm := Mon.monFintype (σ := σ) (d := d)
  refine mem_of_sum_evalVec_mem S (coeffVec d p) ?_ ⟨m, le_max_left ..⟩
  intro x
  specialize h x
  rw [← coeffVec_dotProduct (d := d) _ (le_max_right ..), dotProduct_comm] at h
  simp only [Algebra.smul_def, map_evalVec]
  exact h
end OAI.NumberTheory.Transcendence.PolyAction
end
end
end Source491
section Source492
section
noncomputable section
namespace OAI.NumberTheory.ABC.Rational.Evaluation
open MvPolynomial Port322.MvPolynomial OAI.NumberTheory.Transcendence.PolyAction
variable {σ : Type*} [Finite σ] {d : ℕ}
open scoped Classical in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def evalDet {R : Type*} [CommRing R] (x : Mon σ d → σ → R) : R :=
  letI := @Mon.monFintype
  (Matrix.of fun i ↦ evalVec d (x i)).det
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma map_evalDet {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (x : Mon σ d → σ → R) : f (evalDet x) = evalDet (fun i ↦ f ∘ x i) := by
  classical
  let _fm := Mon.monFintype (σ := σ) (d := d)
  rw [evalDet, evalDet, RingHom.map_det]
  congr 1
  ext i j
  exact map_evalVec f (x i) j
variable {K : Type*} [Field K]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma exists_evalDet (S : Set (σ → K))
    (hS : ∀ q : MvPolynomial σ K, q.totalDegree ≤ d → q ≠ 0 → ∃ x ∈ S, eval x q ≠ 0) :
    ∃ x : Mon σ d → σ → K, evalDet x ≠ 0 ∧ ∀ i, x i ∈ S := by
  classical
  let _fm := Mon.monFintype (σ := σ) (d := d)
  have hspan := span_evalVec_of_test S d fun q hdeg h ↦ by
    by_contra hq
    obtain ⟨x, hx, hne⟩ := hS q hdeg hq
    exact hne (h x hx)
  obtain ⟨x, hx, b, hb⟩ := exists_basis_evalVec hspan
  refine ⟨x, ?_, hx⟩
  rw [evalDet, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_rows_iff_isUnit]
  exact (funext hb) ▸ b.linearIndependent
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma avoids_of_evalDet (x : Mon σ d → σ → K) (hx : evalDet x ≠ 0)
    (q : MvPolynomial σ K) (hq : q ≠ 0) (hdeg : q.totalDegree ≤ d) :
    ∃ i, eval (x i) q ≠ 0 := by
  classical
  let _fm := Mon.monFintype (σ := σ) (d := d)
  by_contra! h
  rw [evalDet, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det] at hx
  suffices coeffVec d q = 0 from hq (by rw [← fromCoeffs_coeffVec hdeg, this, map_zero])
  apply Matrix.mulVec_injective_of_isUnit hx
  rw [Matrix.mulVec_zero]
  funext i
  exact (dotProduct_comm (evalVec d (x i)) _).trans
    ((coeffVec_dotProduct _ hdeg).trans (h i))
end OAI.NumberTheory.ABC.Rational.Evaluation
end
end
end Source492
section Source493
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction
open OAI.NumberTheory.ABC.Witt Filter MvPolynomial Port322.MvPolynomial
open scoped nonZeroDivisors
variable {τ : Type}
open OAI.NumberTheory.Transcendence.PolyAction OAI.NumberTheory.ABC.Rational.Evaluation
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem exists_integer_block [Finite τ] (S : Set (τ → ℤ)) (d : ℕ)
    (hS : ∀ g : MvPolynomial τ ℤ, g ≠ 0 → ∃ x ∈ S, eval x g ≠ 0) :
    ∃ x : Mon τ d → τ → ℤ, evalDet x ≠ 0 ∧ ∀ j, x j ∈ S := by
  let _alg := algebraMvPolynomial (σ := τ) (R := ℤ) (S := ℚ)
  let S' := (fun x => algebraMap ℤ ℚ ∘ x) '' S
  have h (q : MvPolynomial τ ℚ) (_ : q.totalDegree ≤ d) (hq : q ≠ 0) :
      ∃ x ∈ S', eval x q ≠ 0 := by
    obtain ⟨⟨g, b⟩, he⟩ := IsLocalization.surj (ℤ⁰.map (C (σ := τ))) q
    dsimp only at he
    have hg : g ≠ 0 := by
      intro e
      rw [e, map_zero] at he
      exact mul_ne_zero hq (IsLocalization.map_units _ b).ne_zero he
    obtain ⟨x, hx, hne⟩ := hS g hg
    refine ⟨_, ⟨x, hx, rfl⟩, fun e => hne ?_⟩
    apply (FaithfulSMul.algebraMap_injective ℤ ℚ)
    rw [map_eval, ← algebraMap_def, ← he, map_mul, e, zero_mul, map_zero]
  obtain ⟨y, hd, hy⟩ := exists_evalDet S' h
  choose x hx e using hy
  rw [← funext e, ← map_evalDet] at hd
  exact ⟨x, fun h0 => hd (by rw [h0, map_zero]), hx⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem exceptional [Finite τ] {ι : Type} (l : Ultrafilter ι)
    (p : ι → ℕ) [∀ i, Fact (p i).Prime] (hp : Tendsto p l atTop)
    (bad : ι → (τ → ℤ) → Prop) {d : ℕ}
    (h : ∀ᶠ i in l, ∃ q : MvPolynomial τ (ZMod (p i)),
      q ≠ 0 ∧ q.totalDegree ≤ d ∧
      ∀ x, bad i x → eval (Int.castRingHom _ ∘ x) q = 0) :
    ∃ g : MvPolynomial τ ℤ, g ≠ 0 ∧
      ∀ x, eval x g ≠ 0 → ∀ᶠ i in l, ¬ bad i x := by
  let _fm := @Mon.monFintype.{0}
  simp only [Ultrafilter.eventually_not]
  by_contra! hn
  obtain ⟨x, hd, hx⟩ := exists_integer_block {x | ∀ᶠ i in l, bad i x} d (fun g hg => by
    obtain ⟨x, he, hx⟩ := hn g hg
    exact ⟨x, hx, he⟩)
  have hall : ∀ᶠ i in l, ∀ j, bad i (x j) := eventually_all.mpr hx
  obtain ⟨i, ⟨q, hq, hdeg, hz⟩, hi, hbig⟩ := (h.and (hall.and
    (hp.eventually (eventually_gt_atTop (evalDet x).natAbs)))).exists
  have hdet : evalDet (fun j => Int.castRingHom (ZMod (p i)) ∘ x j) ≠ 0 := by
    rw [← map_evalDet, Int.coe_castRingHom, ne_eq, CharP.intCast_eq_zero_iff _ (p i)]
    intro hdvd
    exact hbig.not_ge (by simpa using Int.natAbs_le_of_dvd_ne_zero hdvd hd)
  obtain ⟨j, hj⟩ := avoids_of_evalDet _ hdet q hq hdeg
  exact hj (hz _ (hi j))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem shift_integer_rename {p s t : ℕ} [Fact p.Prime]
    {R : Type} [CommRing R] (h : s ≤ t) (x : τ → ℤ) (f : WP τ s R) :
    let _wr := @W.ringData.{0}
    let j := Prod.map (id : τ → τ) (Fin.castLE h)
    shift (fun i => (x i : W p t R)) (rename j f) =
      rename j (shift (fun i => (x i : W p s R)) f) := by
  intro _wr j
  unfold shift waeval
  rw [aeval_rename]; conv_rhs => rw [← AlgHom.comp_apply, comp_aeval]
  congr 2
  funext ⟨i, k⟩
  simp only [map_intCast, Function.comp_apply, j, Prod.map_apply, id_eq]
  rw [← W.slot_trunc, ← W.slot_map, map_add, map_add, map_intCast, map_intCast]
  congr 2
  apply W.ext
  intro l
  simp [W.slot_map, W.slot_trunc, slot_wx, j]
variable {u B : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem project (τ : Type) [Fintype τ] (hu : 0 < u) (hB : 0 < B) (m : ℕ) :
    letI := @W.ringData.{0}
    ∃ d, ∀ᶠ T : ℕ in atTop, ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      let D := T * p ^ m
      ∀ Ψ : WP τ (m+1) (ZMod p), Ψ ≠ 0 → Deg (wt p) (B * D) Ψ →
      ∃ q : MvPolynomial τ (ZMod p), q ≠ 0 ∧ q.totalDegree ≤ d ∧
        ∀ x : τ → ℤ, Low (wt p) (u * D)
            (shift (fun i => (x i : W p (m+1) (ZMod p))) Ψ) →
          eval (Int.castRingHom _ ∘ x) q = 0 := by
  let _wr := @W.ringData.{0}
  obtain ⟨A, hA⟩ := exists_nat_gt (B/u + B)
  refine ⟨(OAI.NumberTheory.ABC.Zero.rise (Fintype.card τ))^[m+1] A, ?_⟩
  filter_upwards [eventually_gt_atTop 0] with T hT
  filter_upwards [eventually_ge_atTop T, OAI.NumberTheory.ABC.Zero.projection (m+2) τ A] with p hp proj
  intro _ D Ψ hn hd
  let k := ⌈p/(u*T)⌉₊
  let j := Prod.map (id : τ → τ) (Fin.castLE (Nat.le_succ (m+1)))
  have hpow : rename j (Ψ ^ k) ≠ 0 :=
    (map_ne_zero_iff _ (rename_injective _
      (Function.injective_id.prodMap (Fin.castLE_injective _)))).mpr (pow_ne_zero _ hn)
  have hdeg : k * (B * D) ≤ A * (p : ℝ) ^ (m+1) := by
    have h₁ : k*T ≤ p/u + (p : ℝ) := by
      rw [div_add' _ _ _ hu.ne', le_div_iff₀ hu]
      have h₂ : (k : ℝ) - 1 ≤ p/(u*T) :=
        sub_le_iff_le_add.mpr (Nat.ceil_lt_add_one (by positivity)).le
      rw [le_div_iff₀ (by positivity)] at h₂
      linear_combination h₂ + u * ((Nat.cast_le (α := ℝ)).mpr hp)
    unfold D
    push_cast
    linear_combination (B*(p : ℝ)^m) * h₁ + ((p : ℝ)^(m+1)) * hA.le
  obtain ⟨q, hq, hdegq, hz⟩ := proj _ hpow
    (((hd.pow k).rename (j := j) (v := wt p) (fun _ => le_rfl)).mono hdeg)
  refine ⟨q, hq, hdegq, fun x hx => ?_⟩
  have hbase : (Int.castRingHom (ZMod p) ∘ x) =
      fun i => ((x i : W p (m+2) (ZMod p))).slot 0 := by
    funext
    rw [← W.base_apply, map_intCast]
    rfl
  rw [hbase]
  apply hz
  unfold j
  rw [shift_integer_rename, map_pow]
  refine ((hx.pow k).rename (j := j) (v := wt p) (fun _ => le_rfl)).mono ?_
  have hk : p ≤ k * (u*T) := (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
  change (p : ℝ) ^ (m+1) ≤ _
  unfold D
  push_cast
  linear_combination ((p : ℝ)^m) * hk
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private structure Sample (τ : Type) (m : ℕ) (B : ℝ)
    (P : (T p : ℕ) → [Fact p.Prime] → WP τ (m+1) (ZMod p) → Prop) where
  T : ℕ
  p : ℕ
  [prime : Fact p.Prime]
  Ψ : WP τ (m+1) (ZMod p)
  ne : Ψ ≠ 0
  deg : Deg (wt p) (B * ↑(T * p ^ m)) Ψ
  mem : P T p Ψ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem curry_ev {ι : Type} {l : Filter ι} {tp : ι → ℕ × ℕ}
    (ht : Tendsto tp l (atTop.curry atTop)) {Q : ℕ → ℕ → Prop}
    (h : ∀ᶠ t in atTop, ∀ᶠ p in atTop, Q t p) :
    ∀ᶠ i in l, Q (tp i).1 (tp i).2 :=
  ht.eventually (p := fun x => Q x.1 x.2) (eventually_curry_iff.mpr h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem curry_fr {ι : Type} {l : Filter ι} {tp : ι → ℕ × ℕ}
    (ht : Tendsto tp l (atTop.curry atTop)) {Q : ℕ → ℕ → Prop}
    (h : ∃ᶠ i in l, Q (tp i).1 (tp i).2) :
    ∃ᶠ t in atTop, ∃ᶠ p in atTop, Q t p :=
  (frequently_curry_iff (fun x => Q x.1 x.2)).mp (ht.frequently h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem select [Fintype τ] {m : ℕ}
    (hu : 0 < u) (hB : 0 < B)
    (P : (T p : ℕ) → [Fact p.Prime] → WP τ (m+1) (ZMod p) → Prop)
    (h : ∃ᶠ T : ℕ in atTop, ∃ᶠ p : ℕ in atTop, ∃ _ : Fact p.Prime,
      let D := T * p ^ m
      ∃ Ψ : WP τ (m+1) (ZMod p), Ψ ≠ 0 ∧ Deg (wt p) (B * D) Ψ ∧ P T p Ψ) :
    letI := @W.ringData.{0}
    ∃ g : MvPolynomial τ ℤ, g ≠ 0 ∧
      ∀ sel : Finset (τ → ℤ), (∀ x ∈ sel, eval x g ≠ 0) →
        ∃ᶠ T : ℕ in atTop, ∃ᶠ p : ℕ in atTop, ∃ _ : Fact p.Prime,
          let D := T * p ^ m
          ∃ Ψ : WP τ (m+1) (ZMod p), P T p Ψ ∧ ∀ x ∈ sel,
            ¬ Low (wt p) (u * D) (shift (fun i => (x i : W p (m+1) (ZMod p))) Ψ) := by
  let _wr := @W.ringData.{0}
  let _sp (i : Sample τ m B P) := i.prime
  let tp (i : Sample τ m B P) := (i.T, i.p)
  let f := comap tp (atTop.curry atTop)
  have : f.NeBot := by
    apply comap_neBot_iff_frequently.mpr
    rw [frequently_curry_iff]
    refine h.mono fun T hT => hT.mono ?_
    rintro p ⟨hp, Ψ, hn, hd, hP⟩
    exact ⟨⟨T, p, Ψ, hn, hd, hP⟩, rfl⟩
  let l := Ultrafilter.of f
  have ht : Tendsto tp l (atTop.curry atTop) :=
    map_le_iff_le_comap.mpr (Ultrafilter.of_le f)
  have hp : Tendsto (@Sample.p τ m B P) l atTop := by
    intro s hs
    exact curry_ev ht (Q := fun _ p => p ∈ s) (Eventually.of_forall fun _ => hs)
  obtain ⟨d, hd⟩ := project τ hu hB m
  let bad (i : Sample τ m B P) (x : τ → ℤ) :=
    Low (wt i.p) (u * ↑(i.T * i.p ^ m))
      (shift (fun j => (x j : W i.p (m+1) (ZMod i.p))) i.Ψ)
  obtain ⟨g, hg, hx⟩ := exceptional (d := d) l Sample.p hp bad
    ((curry_ev ht hd).mono fun i hi => @hi i.prime i.Ψ i.ne i.deg)
  refine ⟨g, hg, fun sel hs => curry_fr ht ?_⟩
  have hall : ∀ᶠ i in l, ∀ x ∈ sel, ¬ bad i x :=
    (eventually_all_finset sel).mpr fun x he => hx x (hs x he)
  exact hall.frequently.mono fun i hi => ⟨i.prime, i.Ψ, i.mem, hi⟩
end OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction
end
end Source493
end Port322
namespace Port322
section Source405
noncomputable section
namespace OAI.NumberTheory.ABC.Cost.Lift
open NumberField OAI.NumberTheory.Transcendence Arith Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
variable {X Y : Type}
section
variable {R F : Type} [CommRing R] [CommRing F] (f : R →+* F)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma comp_tmul (T : X → R) (U : Y → R) :
    f ∘ tmul T U = tmul (f ∘ T) (f ∘ U) :=
  funext fun _ => map_mul ..
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma comp_tpi {I : Type} [Fintype I] {X : I → Type} (T : ∀ i, X i → R) :
    f ∘ tpi T = tpi (fun i => f ∘ T i) :=
  funext fun _ => map_prod ..
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma comp_wire :
    f ∘ wire X R = wire X F := by
  funext x
  simp [wire]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma comp_sum {I : Type} [Fintype I] (T : I → X → R) :
    f ∘ (∑ i, T i) = ∑ i, f ∘ T i := by
  funext x
  simp
variable {f}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma lift_pure (surj : Function.Surjective f)
    {S : Type} {L : Layout S X} {T : X → F} (h : L.Pure T) :
    ∃ U : X → R, L.Pure U ∧ f ∘ U = T := by
  choose g hg using surj
  obtain ⟨s, c, a, ha, e⟩ := h
  refine ⟨fun x => g c * ∏ i ∈ s, g (a i x),
    ⟨s, g c, fun i => g ∘ a i, fun i => (ha i).then_apply g, fun _ => rfl⟩, ?_⟩
  ext
  simp [e, hg]
end
variable {K F : Type} [Field K] [NumberField K] [Field F]
variable {H : ColdPrice K} {t : ℝ} {v : FinPlace K} {red : 𝓞 K →+* F}
variable (P : H.Sample (RingHom.id K) t v) (surj : Function.Surjective red)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma av_le_one (x : 𝓞 K) : P.av ((algebraMap (𝓞 K) K) x) ≤ 1 :=
  abv_le_one_of_isIntegral P.price.ultra x.property
include surj in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def upperPrice : UpperPrice F where
  Cheap {X} _ L T c := ∃ U, red ∘ U = T ∧ P.price.val L ((algebraMap (𝓞 K) K) ∘ U) ≤ ↑c
  mono' h hb := by
    obtain ⟨T, rfl, hT⟩ := h
    exact ⟨T, rfl, hT.trans (WithBot.coe_le_coe.mpr hb)⟩
  zero L b := ⟨0, by simp, by simp [P.price.val_zero]⟩
  tmul' h h' := by
    obtain ⟨T, rfl, hT⟩ := h
    obtain ⟨U, rfl, hU⟩ := h'
    refine ⟨tmul T U, comp_tmul .., ?_⟩
    rw [comp_tmul, P.price.val_tmul, WithBot.coe_add]
    exact add_le_add hT hU
  tpi h := by
    choose T he hT using h
    cases funext he
    refine ⟨tpi T, comp_tpi .., ?_⟩
    rw [comp_tpi, P.price.val_tpi, WithBot.coe_sum]
    exact Finset.sum_le_sum (fun i _ => hT i)
  sum hs hL _ h := by
    choose T he hT using h
    cases funext he
    refine ⟨_, comp_sum red T, ?_⟩
    rw [comp_sum, WithBot.coe_add]
    exact P.price.val_sum_le hs hL hT
  wire a b X := by
    refine ⟨wire _ _, comp_wire .., ?_⟩
    rw [comp_wire]
    exact price_val_wire_le ..
  res' := by
    intro X Y _ _ L M _ _ _ h hr
    obtain ⟨T, rfl, hT⟩ := h
    let := Fintype.ofFinite X
    obtain ⟨_, hp, e⟩ := (Layout.res_iff ..).mp hr
    obtain ⟨g, hg, rfl⟩ := lift_pure surj hp
    refine ⟨fun y => ∑ x, T x * g (x, y), ?_, le_trans ?_ hT⟩
    · ext; simp [e]
    · exact P.price.mono_kernel (hg.hom ((algebraMap (𝓞 K) K))) (fun _ => av_le_one P _) (by simp)
variable {w : ℝ} {n : ℕ}
variable (unit : ∀ x, red x ≠ 0 → P.av ((algebraMap (𝓞 K) K) x) = 1)
variable (small : ∀ x, red x = 0 → logBot (P.av ((algebraMap (𝓞 K) K) x)) ≤ ↑(-(w * Real.log n)))
section Comparison
variable [Finite X] {L : Layout Plane X} {s : Finset Plane}
include unit in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma val_nonneg (L : Layout Plane X) {T : X → 𝓞 K} (h : red ∘ T ≠ 0) :
    0 ≤ P.price.val L ((algebraMap (𝓞 K) K) ∘ T) := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp h
  refine le_trans ?_ (P.price.entry_le_val L ((algebraMap (𝓞 K) K) ∘ T) x)
  rw [Function.comp_apply, unit _ hx, logBot_one]
include small in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma val_sub_nonpos (hs : s.Nonempty) (hL : L.supp ⊆ s)
    (hw : Flat.width s ≤ w) (hn : Nat.card X ≤ n)
    {T U : X → 𝓞 K} (he : red ∘ T = red ∘ U) :
    P.price.val L (((algebraMap (𝓞 K) K) ∘ T) - ((algebraMap (𝓞 K) K) ∘ U)) ≤ 0 := by
  have logle : Real.log (Nat.card X) ≤ Real.log n := by
    by_cases hz : Nat.card X = 0
    · rw [hz, Nat.cast_zero, Real.log_zero]; exact Real.log_natCast_nonneg _
    exact Real.log_le_log (by positivity) (by exact_mod_cast hn)
  refine le_trans (P.price.val_le_of_entry_le (b := ↑(-(w * Real.log n))) hs hL ?_) ?_
  · intro x
    rw [Pi.sub_apply, Function.comp_apply, Function.comp_apply, ← map_sub]
    exact small _ (by rw [map_sub, sub_eq_zero]; exact congrFun he x)
  rw [← WithBot.coe_add, ← WithBot.coe_zero, WithBot.coe_le_coe, add_comm,
    ← sub_eq_add_neg, sub_nonpos]
  exact mul_le_mul hw logle (Real.log_natCast_nonneg _) ((P.price.width_nonneg _ hs).trans hw)
include unit small in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma val_lift_le {c : ℝ} {T : X → 𝓞 K} (h : red ∘ T ≠ 0)
    (hc : (upperPrice P surj).Cheap L (red ∘ T) c)
    (hs : s.Nonempty) (hL : L.supp ⊆ s) (hw : Flat.width s ≤ w) (hn : Nat.card X ≤ n) :
    P.price.val L ((algebraMap (𝓞 K) K) ∘ T) ≤ ↑(c + Flat.width s * Real.log 2) := by
  obtain ⟨U, he, hU⟩ := hc
  have hu := val_nonneg P unit L (he.symm ▸ h : red ∘ U ≠ 0)
  have herr := (val_sub_nonpos P small hs hL hw hn he.symm).trans hu
  have hadd := P.price.val_add_le hs hL (((algebraMap (𝓞 K) K) ∘ T) - ((algebraMap (𝓞 K) K) ∘ U)) ((algebraMap (𝓞 K) K) ∘ U)
  rw [sub_add_cancel, max_eq_right herr] at hadd
  rw [WithBot.coe_add]
  exact hadd.trans (add_le_add hU le_rfl)
end Comparison
include unit small
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma hasMid : (upperPrice P surj).HasMid w n := by
  intro X I _ L a b U u v ha hb s hs hL hw hn
  rcases eq_or_ne U 0 with rfl | h
  · exact (upperPrice P surj).zero ..
  obtain ⟨T, rfl, ha⟩ := ha
  have hb' := val_lift_le P surj unit small h hb hs hL hw hn
  refine ⟨T, rfl, ?_⟩
  by_cases hz : (algebraMap (𝓞 K) K) ∘ T = 0
  · simp [hz, P.price.val_zero]
  rw [P.price.val_eq_real _ hz, WithBot.coe_le_coe] at ha hb' ⊢
  have h2 : 0 ≤ (2 : ℝ)⁻¹ := by norm_num
  refine le_trans ((P.price.convexOn_real L ((algebraMap (𝓞 K) K) ∘ T)).2
    (Set.mem_univ a) (Set.mem_univ b) h2 h2 (by norm_num)) ?_
  dsimp only [smul_eq_mul]
  linarith only [ha, hb']
include surj in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_recovers [Finite X] {L : Layout Plane X} {T : X → 𝓞 K}
    (hnz : (algebraMap (𝓞 K) K) ∘ T ≠ 0 → red ∘ T ≠ 0)
    (close : H.val L ((algebraMap (𝓞 K) K) ∘ T) ≤ P.price.val L ((algebraMap (𝓞 K) K) ∘ T) + 1) :
    ∃ R : UpperPrice F, R.Recovers w n H red L T := by
  refine ⟨upperPrice P surj, hasMid P surj unit small, ?_, ?_⟩
  · intro Y _ M U _ h
    exact ⟨U, rfl, (P.upper M (fun _ => av_le_one P _)).trans h⟩
  intro Y _ _ a b c hc s hs hL ha hb hw hn
  by_cases hz : (algebraMap (𝓞 K) K) ∘ T = 0
  · simp [hz, H.val_zero]
  have hnzw : tmul (red ∘ T) (wire Y F) ≠ 0 := by
    refine tmul_ne_zero (hnz hz) ?_
    exact Function.ne_iff.mpr ⟨(Classical.ofNonempty, Classical.ofNonempty), by simp [wire]⟩
  have hsupp : (L.prod (Layout.wire a b Y)).supp ⊆ s :=
    (Layout.supp_prod ..).trans (Set.union_subset hL <|
      (Layout.supp_prod ..).trans <| Set.union_subset
        ((Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr ha))
        ((Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr hb)))
  rw [← comp_wire red, ← comp_tmul] at hc hnzw
  have h := val_lift_le P surj unit small hnzw hc hs hsupp hw
    (by simpa [Nat.card_prod, sq] using hn)
  rw [comp_tmul, comp_wire, P.price.val_tmul, price_val_wire] at h
  refine le_trans (add_le_add close le_rfl) ?_
  rw [add_right_comm, WithBot.coe_add, WithBot.coe_one]
  exact add_le_add h le_rfl
end OAI.NumberTheory.ABC.Cost.Lift
end
end Source405
section Source406
namespace OAI.NumberTheory.ABC.Cost
open NumberField Filter OAI.NumberTheory.Transcendence Arith Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
variable {K X : Type} [Field K] [NumberField K]
variable (H : ColdPrice K) (h : H.ProductFormulaAt (RingHom.id K))
include h in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma eventually_close [Finite X] (L : Layout Plane X) {T : X → K}
    (hi : ∀ x, IsIntegral ℤ (T x)) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ v in cofinite, ∃ P : H.Sample (RingHom.id K) t v,
      H.val L T ≤ P.price.val L T + 1 := by
  rcases eq_or_ne T 0 with rfl | hT
  · exact .of_forall fun v => ⟨(h.sample_nonempty ht v).some, by rw [H.val_zero]; exact bot_le⟩
  rw [eventually_cofinite]
  by_contra bad
  let δ : ℝ := (Module.finrank ℚ K : ℝ)⁻¹
  have hδ : 0 < δ := inv_pos.mpr (by exact_mod_cast Module.finrank_pos)
  obtain ⟨m, hm⟩ := exists_nat_gt (t * Price.arch T / δ)
  obtain ⟨s, hs, e⟩ := Set.Infinite.exists_subset_card_eq bad m
  obtain ⟨P, hP⟩ := h L hT hi s ht
  refine hP.not_gt (lt_of_le_of_lt
    (add_le_add (Finset.sum_le_sum (g := fun _ => -δ) ?_) le_rfl) ?_)
  · intro v _
    have gap : (P v).price.real L T - H.real L T ≤ -1 := by
      by_contra! hg
      refine hs v.property ⟨P v, ?_⟩
      rw [H.val_eq_real _ hT, (P v).price.val_eq_real _ hT,
        ← WithBot.coe_one, ← WithBot.coe_add, WithBot.coe_le_coe]
      linarith only [hg]
    refine le_trans (mul_le_mul_of_nonneg_left gap v.val.place.weight_pos.le) ?_
    simpa using neg_le_neg v.val.place.inv_finrank_le_weight
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, e, nsmul_eq_mul]
  linarith only [(div_lt_iff₀ hδ).mp hm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma log_av_le {v : FinPlace K} {t w : ℝ} {D : ℕ}
    (P : H.Sample (RingHom.id K) t v)
    (ht : 0 < t) (hbig : w * D * v.e ≤ t)
    (x : 𝓞 K) (hx : x ∈ v.asIdeal) :
    logBot (P.av (algebraMap _ K x)) ≤ ↑(-(w * Real.log ((v.resPrime.val ^ D : ℕ) : ℝ))) := by
  have bound : v.abv (x : K) ≤ v.step⁻¹ := by
    simpa using (v.mem_pow_iff x 1).mp (by rwa [pow_one])
  change logBot (P.av ((RingHom.id K) (x : K))) ≤ _
  rw [P.av_map]
  refine le_trans (logBot_mono (Real.rpow_nonneg (v.abv.nonneg _) _)
    (Real.rpow_le_rpow (v.abv.nonneg _) bound ht.le)) ?_
  have pos := inv_pos.mpr v.step_pos
  rw [logBot_of_ne_zero (Real.rpow_pos_of_pos pos _).ne', WithBot.coe_le_coe,
    Real.log_rpow pos, Real.log_inv, mul_neg, neg_le_neg_iff, Nat.cast_pow, Real.log_pow,
    ← v.step_pow_e, Real.log_pow, ← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hbig (Real.log_nonneg v.one_lt_step.le)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma eventually_unit_entry (T : X → 𝓞 K) :
    ∀ᶠ v : FinPlace K in cofinite,
      algebraMap _ K ∘ T ≠ 0 → ∃ x, T x ∉ v.asIdeal := by
  rcases eq_or_ne (algebraMap _ K ∘ T) 0 with hz | hn
  · simp [hz]
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hn
  filter_upwards [Place.eventually_iff_fin.mp (Place.eventually_one hx)] with v hv _
  exact ⟨x, (v.abv_eq_one_iff _).mp hv⟩
include h in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_recovers [Finite X]
    (L : Layout Plane X) (T : X → 𝓞 K) (w : ℝ) (D : ℕ) :
    ∀ᶠ v : FinPlace K in cofinite, ∀ {F : Type} [Field F] (red : 𝓞 K →+* F),
      RingHom.ker red = v.asIdeal → Function.Surjective red →
      ∃ R : UpperPrice F, R.Recovers w (v.resPrime.val ^ D) H red L T := by
  let t : ℝ := max (w * D) 1 * Module.finrank ℚ K
  have hmax := zero_lt_one.trans_le (le_max_right (w * D) 1)
  have ht : 0 < t := mul_pos hmax (by exact_mod_cast Module.finrank_pos)
  have hi : ∀ x, IsIntegral ℤ ((algebraMap _ K ∘ T) x) := fun x => (T x).property
  filter_upwards [eventually_close H h L hi ht, eventually_unit_entry T]
    with v hP hnz F _ red ker surj
  obtain ⟨P, hP⟩ := hP
  have kernel (x) : red x = 0 ↔ x ∈ v.asIdeal := by rw [← ker]; rfl
  refine Lift.exists_recovers P surj ?_ ?_ ?_ hP
  · intro x hx
    have hv := (v.abv_eq_one_iff x).mpr ((kernel x).not.mp hx)
    change P.av ((RingHom.id K) (x : K)) = 1
    rw [P.av_map, hv, Real.one_rpow]
  · intro x hx
    refine log_av_le H P ht ?_ x ((kernel x).mp hx)
    have he : v.e ≤ Module.finrank ℚ K :=
      (Nat.le_mul_of_pos_right _ v.f_pos).trans v.place.deg_le_finrank
    exact mul_le_mul (le_max_left ..) (by exact_mod_cast he) (by positivity) hmax.le
  · intro hz
    obtain ⟨x, hx⟩ := hnz hz
    exact Function.ne_iff.mpr ⟨x, (kernel _).not.mpr hx⟩
include h in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem recovery_of_productFormulaAt : Recovery H := by
  intro X _ L T w D
  have hcoe := (eventually_recovers H h L T w D).filter_mono
    (comap_cofinite_le fun v => v.resPrime.val)
  rw [← Nat.cofinite_eq_atTop]
  filter_upwards [eventually_comap.mp hcoe] with p hp _ red
  have prime : p.Prime := Fact.out
  have pmem : (p : 𝓞 K) ∈ RingHom.ker red := by simp
  have nb : RingHom.ker red ≠ ⊥ := by
    intro h
    rw [h, Ideal.mem_bot] at pmem
    exact prime.ne_zero (by exact_mod_cast pmem)
  let v : FinPlace K := ⟨_, RingHom.ker_isPrime red, nb⟩
  have res := (v.prime_mem_iff _ prime).mp pmem
  simpa only [res] using hp v res red rfl (ZMod.ringHom_surjective red)
end OAI.NumberTheory.ABC.Cost
end Source406
end Port322
namespace Port322
section Source428
namespace OAI.NumberTheory.ABC.Cost
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prices (K : Type) [Field K] [NumberField K] :
    ∃ H : ExtendedRiemannHypothesis.ColdPrice K, HeightPrice.Menu H ∧ Recovery H := by
  obtain ⟨H, menu, pf⟩ := HeightPrice.exists_price K
  exact ⟨H, menu, recovery_of_productFormulaAt H pf⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem price_jump : PriceJump :=
  price_jump_of boundSpec markedBound (testSpec tailSpec) activation
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem no_transport : NoTransport :=
  noTransport_of prices boundSpec price_jump
end OAI.NumberTheory.ABC.Cost
end Source428
section Source429
namespace OAI.NumberTheory.ABC
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_obstruction : FiniteObstruction :=
  Assembly.reduction Cost.no_transport
end OAI.NumberTheory.ABC
end Source429
end Port322
namespace Port322
section Source495
section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial
universe u v
variable {p s : ℕ} [Fact p.Prime] {σ : Type v} {τ : Type*} {R : Type u} [CommRing R]
variable {w : σ → ℝ} {d : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem expandW_monomial_scaled
    (m : σ →₀ ℕ) (r : W p s R) :
    let _wr := @W.ringData.{u}
    WHomog (scaledWt p w) (Finsupp.weight w m)
      (expandW (monomial m r)) := by
  intro _wr
  let _ws := @W.ringData.{max u v}
  rw [monomial_eq, map_mul, expandW_C, ← zero_add (Finsupp.weight w m)]
  apply WHomog.map_C.mul
  simp only [Finsupp.prod, map_prod, map_pow, expandW_X,
    Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]
  exact WHomog.prod fun i _ => WHomog.wx_scaled.pow _
section
variable {f : letI := @W.ringData.{u}; MvPolynomial σ (W p s R)}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Deg.expandW_scaled (hf : letI := @W.ringData.{u}; Deg w d f) :
    WDeg (scaledWt p w) d (expandW f) := by
  let _wr := @W.ringData.{u}
  let _ws := @W.ringData.{max u v}
  rw [as_sum f, map_sum]
  exact WDeg.sum fun m hm => (expandW_monomial_scaled m _).deg.mono (hf _ hm)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Low.expandW_scaled (hf : letI := @W.ringData.{u}; Low w d f) :
    WLow (scaledWt p w) d (expandW f) := by
  let _wr := @W.ringData.{u}
  let _ws := @W.ringData.{max u v}
  rw [as_sum f, map_sum]
  exact WLow.sum fun m hm => (expandW_monomial_scaled m _).low.mono (hf _ hm)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Homog.expandW_scaled (hf : letI := @W.ringData.{u}; Homog w d f) :
    WHomog (scaledWt p w) d (expandW f) :=
  letI := @W.ringData.{u}
  WHomog.of hf.deg.expandW_scaled hf.low.expandW_scaled
omit [Fact p.Prime] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem scaledWt_one495 : scaledWt p (σ := σ) (s := s) 1 = wt p := by
  funext; simp [scaledWt]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
protected theorem Deg.expandW (hf : letI := @W.ringData.{u}; Deg 1 d f) :
    WDeg (wt p) d (expandW f) := by
  simpa [scaledWt_one495] using hf.expandW_scaled
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
protected theorem Low.expandW (hf : letI := @W.ringData.{u}; Low 1 d f) :
    WLow (wt p) d (expandW f) := by
  simpa [scaledWt_one495] using hf.expandW_scaled
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
protected theorem Homog.expandW (hf : letI := @W.ringData.{u}; Homog 1 d f) :
    WHomog (wt p) d (expandW f) := by
  simpa [scaledWt_one495] using hf.expandW_scaled
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
protected theorem WEnergy.expandW [CharP R p] (f : letI := @W.ringData.{u}; MvPolynomial σ (W p s R)) :
    WEnergy (energy p) (expandW f) := by
  let _wr := @W.ringData.{u}
  let _ws := @W.ringData.{max u v}
  induction f using MvPolynomial.induction_on with
  | C => rw [expandW_C]; exact WEnergy.map_C
  | add f g hf hg => rw [map_add]; exact hf.add hg
  | mul_X f i hf => rw [map_mul, expandW_X]; exact hf.mul WEnergy.wx
omit [Fact p.Prime] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Deg.to_energy [NeZero s] {f : WP σ s R} (hf : Deg (wt p) d f) :
    Deg (energy p) (((s : ℝ) - 1) * d) f := by
  have hs : 0 ≤ (s : ℝ) - 1 :=
    sub_nonneg.mpr (Nat.one_le_cast.mpr (NeZero.one_le (n := s)))
  refine (hf.scaled hs).mono_weight fun i =>
    mul_le_mul_of_nonneg_right ?_ (wt_nonneg p i)
  rw [le_sub_iff_add_le]
  exact_mod_cast i.2.isLt
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem WLow.expandW_shift_sub (f : letI := @W.ringData.{u}; MvPolynomial σ (W p s R))
    (z : σ → W p s R) :
    letI := @W.ringData.{u}
    letI := @W.ringData.{max u v}
    WLow (wt p) 1 (W.map (shift z) (expandW f) - W.map C (eval z f)) := by
  let _wr := @W.ringData.{u}
  let _ws := @W.ringData.{max u v}
  induction f using MvPolynomial.induction_on with
  | C =>
    rw [expandW_C, W.algHom_map_C, algebraMap_eq, eval_C, sub_self]
    exact WLow.zero
  | add f g hf hg =>
    rw [map_add, map_add, map_add, map_add, add_sub_add_comm]
    exact hf.add hg
  | mul_X f i hf =>
    rw [map_mul, expandW_X, map_mul, map_shift_wx, map_mul, eval_X, map_mul,
      mul_add, add_sub_right_comm, ← sub_mul]
    apply WLow.add
    · rw [← add_zero (1 : ℝ)]
      exact hf.mul WLow.map_C
    · rw [← zero_add (1 : ℝ)]
      exact (WLow.any (wt_nonneg p)).mul WLow.wx
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem WLow.expandW_shift {f : letI := @W.ringData.{u}; MvPolynomial σ (W p s R)}
    {z : σ → W p s R} (h : letI := @W.ringData.{u}; eval z f = 0) :
    WLow (wt p) 1 (W.map (shift z) (expandW f)) := by
  let _wr := @W.ringData.{u}
  let _ws := @W.ringData.{max u v}
  simpa [h] using WLow.expandW_shift_sub f z
variable {z : σ → W p s R} {F : letI := @W.ringData.{u}; τ → MvPolynomial σ (W p s R)}
  {f g : WP τ s R}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem shift_waeval_centered (x : τ → W p s R)
    (z : σ → W p s R) (Y : τ → W p s (WP σ s R)) (f : WP τ s R) :
    let _ws := @W.ringData.{max u v}
    shift z (waeval Y f) =
      waeval (fun i => W.map (shift z) (Y i) - W.map C (x i)) (shift x f) := by
  intro _ws
  simp [waeval_shift, algHom_waeval, algebraMap_eq]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Low.waeval_expandW
    (h : letI := @W.ringData.{u}; Low (wt p) d (shift (fun i => eval z (F i)) f)) :
    Low (wt p) d (shift z (Witt.waeval (fun i => Witt.expandW (F i)) f)) := by
  let _wr := @W.ringData.{u}
  let _ws := @W.ringData.{max u v}
  rw [shift_waeval_centered (fun i => eval z (F i))]
  exact h.waeval_wt fun i => WLow.expandW_shift_sub (F i) z
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
protected theorem Jet.expandW
    (h : letI := @W.ringData.{u}; Jet (fun i => eval z (F i)) d f g) :
    Jet z d (Witt.waeval (fun i => Witt.expandW (F i)) f)
      (Witt.waeval (fun i => Witt.expandW (F i)) g) := by
  let _wr := @W.ringData.{u}
  let _ws := @W.ringData.{max u v}
  unfold Jet at *
  rw [← map_sub, shift_waeval_centered (fun i => eval z (F i))]
  exact h.waeval_wt fun i => WLow.expandW_shift_sub (F i) z
end OAI.NumberTheory.ABC.Witt
end
end Source495
section Source497
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient
open OAI.NumberTheory.ABC.Witt MvPolynomial Port322.MvPolynomial
variable {σ : Type} {p s : ℕ} [Fact p.Prime]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def jetIdeal (z : σ → W p s (ZMod p)) (b : ℝ) : Ideal (WP σ s (ZMod p)) := {
  carrier := {g | Jet z b g 0}
  zero_mem' := Jet.refl _
  , add_mem' {g h} hg hh := by
    change Jet _ _ _ _
    simpa only [add_zero] using Jet.add hg hh
  smul_mem' r _ hg := by
    change Jet _ _ _ _
    simpa only [smul_eq_mul, mul_zero] using Jet.mul_left hg r }
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma jet_test {z : σ → W p s (ZMod p)} {b : ℝ} {F G : (WP σ s (ZMod p))}
    (h : ∀ (T : Type) [CommRing T] [CharP T p] [Algebra (ZMod p) T] (x : σ → W p s T),
      (∀ g₁ g₂ : (WP σ s (ZMod p)), Jet z b g₁ g₂ → waeval x g₁ = waeval x g₂) →
      waeval x F = waeval x G) : Jet z b F G := by
  let T := (WP σ s (ZMod p)) ⧸ jetIdeal z b
  let π : (WP σ s (ZMod p)) →ₐ[(ZMod p)] T := Ideal.Quotient.mkₐ (ZMod p) _
  have hπ {f g} : π f = π g ↔ Jet z b f g :=
    Ideal.Quotient.eq.trans Jet.sub_zero_iff
  apply hπ.mp
  cases subsingleton_or_nontrivial T
  · exact Subsingleton.elim ..
  have := CharP.of_ringHom_of_ne_zero (algebraMap (ZMod p) T) p (Fact.out : p.Prime).ne_zero
  rw [algHom_eq_waeval p π, algHom_eq_waeval p π G]
  exact h T _ fun g₁ g₂ hg => by rw [← algHom_eq_waeval, ← algHom_eq_waeval]; exact hπ.mpr hg
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def wtNat (p : ℕ) (m : σ × Fin s →₀ ℕ) : ℕ :=
  Finsupp.weight (fun i => p ^ i.2.val) m
omit [Fact p.Prime] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma cast_wtNat (m : σ × Fin s →₀ ℕ) :
    (wtNat p m : ℝ) = Finsupp.weight (wt p) m := by
  unfold wt; simp [wtNat, ← weight_natCast]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma scale {T : Type} [CommRing T] [Algebra (ZMod p) T]
    (m : σ × Fin s →₀ ℕ) (a : T) (y : σ → W p s T) :
    letI := @W.ringData.{0}
    waeval (fun i => W.teich a * y i) (monomial m (1 : (ZMod p))) =
      a ^ wtNat p m * waeval y (monomial m (1 : (ZMod p))) := by
  let _wr := @W.ringData.{0}
  rw [waeval_monomial, waeval_monomial, map_one, one_mul, one_mul]
  simp only [W.slot_teich_mul, mul_pow, Finset.prod_mul_distrib, Finsupp.prod, ← pow_mul,
    Finset.prod_pow_eq_pow_sum]
  simp [wtNat, Finsupp.weight_apply, Finsupp.sum, mul_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def cut (f : (WP σ s (ZMod p))) (d : (WP σ s (ZMod p))) (e : σ → W p s (WP σ s (ZMod p))) (b : ℝ) : (WP σ s (ZMod p)) :=
  ∑ m ∈ invSupport p f, if wtNat p m ≤ ⌊b⌋₊ then
    invDeriv p m f * (d ^ (⌊b⌋₊ - wtNat p m) * waeval e (monomial m (1 : (ZMod p))))
    else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma deg_cut {v : σ → ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    {f d : (WP σ s (ZMod p))} {e : σ → W p s (WP σ s (ZMod p))} (b : ℝ) {B C : ℝ}
    (hf : Deg (scaledWt p v) B f)
    (hd : Deg (wt p) C d) (he : ∀ i, WDeg (wt p) C (e i)) :
    Deg (scaledWt p v) (B + ⌊b⌋₊ * C) (cut f d e b) := by
  refine Deg.sum fun m _ => ?_
  split
  · rename_i hm
    apply Deg.mul
    · exact (hf.invDeriv_scaled m).mono (sub_le_self _
        (weight_nonneg (scaledWt_nonneg p hv0) m))
    apply Deg.mono_weight (w := wt p) (h := fun i =>
      mul_le_of_le_one_left (wt_nonneg p _) (hv1 i.1))
    have hmono : Deg (scaledWt p (fun _ => C)) (C * wtNat p m) (monomial m (1 : (ZMod p))) :=
      Deg.monomial (by rw [cast_wtNat, ← weight_smul]; exact le_rfl)
    refine ((hd.pow _).mul (hmono.waeval_scaled he)).mono ?_
    rw [Nat.cast_sub hm]
    exact le_of_eq (by ring)
  · exact Deg.zero
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma eval_cut (f d : (WP σ s (ZMod p))) (e : σ → W p s (WP σ s (ZMod p))) (b : ℝ) {z : σ → W p s (ZMod p)}
    (he : ∀ i, WLow (wt p) 1 (W.map (shift z) (e i)))
    {T : Type} [CommRing T] [Algebra (ZMod p) T] (x : σ → W p s T)
    (hx : ∀ g₁ g₂ : (WP σ s (ZMod p)), Jet z b g₁ g₂ → waeval x g₁ = waeval x g₂)
    {a : T} (ha : waeval x d * a = 1) :
    letI := @W.ringData.{0}
    waeval x (cut f d e b) =
      waeval x d ^ ⌊b⌋₊ *
        waeval (x + fun i => W.teich a * W.map (waeval x) (e i)) f := by
  let _wr := @W.ringData.{0}
  rw [cut, map_sum, waeval_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [scale, ← algHom_waeval]
  split
  · rename_i hm
    have h : waeval x d ^ ⌊b⌋₊ * a ^ wtNat p m = waeval x d ^ (⌊b⌋₊ - wtNat p m) := by
      nth_rw 1 [← Nat.sub_add_cancel hm]; rw [pow_add, mul_assoc, ← mul_pow, ha, one_pow, mul_one]
    rw [map_mul, map_mul, map_pow, ← h]; ac_rfl
  · rename_i hm
    have hw : b < Finsupp.weight (wt p) m := by
      rw [← cast_wtNat]
      exact lt_of_not_ge fun h => hm (Nat.le_floor h)
    have hj : Jet z b (waeval e (monomial m (1 : (ZMod p)))) 0 := by
      rw [Jet, sub_zero, algHom_waeval]
      exact ((Low.monomial le_rfl).waeval_wt he).high hw
    rw [hx _ 0 hj, map_zero, mul_zero, mul_zero, mul_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma zmap {T S F : Type} [CommRing T] [CommRing S] [FunLike F T S]
    [RingHomClass F T S] (φ : F) (x : σ → T) (g : MvPolynomial σ ℤ) :
    φ (aeval x g) = aeval (fun i => φ (x i)) g := by
  refine (map_aeval x (φ : T →+* S) g).trans ?_
  rw [Subsingleton.elim (RingHom.comp ..) (algebraMap ℤ S)]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma expandZ (g : MvPolynomial σ ℤ) :
    letI := @W.ringData.{0}
    expandW (map (algebraMap ℤ (W p s (ZMod p))) g) = aeval wx g := by
  let _wr := @W.ringData.{0}
  rw [expandW, eval₂Hom_map_hom, aeval_eq_eval₂Hom]
  rw [Subsingleton.elim (RingHom.comp ..) (algebraMap ℤ _)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma deg_expandZ {g : MvPolynomial σ ℤ} {C : ℝ} (h : Deg 1 C g) :
    letI := @W.ringData.{0}
    WDeg (wt p) C (aeval wx g : W p s (WP σ s (ZMod p))) := by
  let _wr := @W.ringData.{0}
  rw [← expandZ]
  exact (h.map _).expandW
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma low_expandZ {g : MvPolynomial σ ℤ} {z : σ → W p s (ZMod p)}
    (h : letI := @W.ringData.{0}; aeval z g = 0) :
    letI := @W.ringData.{0}
    WLow (wt p) 1 (W.map (shift z) (aeval wx g : W p s (WP σ s (ZMod p)))) := by
  let _wr := @W.ringData.{0}
  rw [← expandZ]
  exact WLow.expandW_shift ((eval_map ..).trans h)
variable [NeZero s]
variable (p s) in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def basePoly : MvPolynomial σ ℤ →ₐ[ℤ] (WP σ s (ZMod p)) :=
  aeval fun i => X (i, 0)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma basePoly_def (g : MvPolynomial σ ℤ) :
    letI := @W.ringData.{0}
    basePoly p s g = W.base (p := p) (aeval wx g) := by
  let _wr := @W.ringData.{0}
  rw [zmap]; simp_rw [base_wx]; rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma waeval_basePoly {T : Type} [CommRing T] [Algebra (ZMod p) T]
    (x : σ → W p s T) (g : MvPolynomial σ ℤ) :
    letI := @W.ringData.{0}
    waeval x (basePoly p s g) = W.base (aeval x g) := by
  let _wr := @W.ringData.{0}
  rw [basePoly_def, ← W.base_map, zmap]
  simp [map_waeval_wx]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma deg_basePoly {g : MvPolynomial σ ℤ} {C : ℝ}
    (h : Deg 1 C g) : Deg (wt p) C (basePoly p s g) := by
  let _wr := @W.ringData.{0}
  rw [basePoly_def]
  exact (deg_expandZ h).slot_zero
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma exists_multiplier {Z : MvPolynomial σ ℤ} {C : ℝ} (h : Deg 1 C Z) :
    letI := @W.ringData.{0}
    ∃ w : W p s (WP σ s (ZMod p)),
      WDeg (wt p) (((s : ℝ) - 1) * C) w ∧ aeval wx Z * w = W.teich (basePoly p s Z ^ s) := by
  let _wr := @W.ringData.{0}
  let d : W p s (WP σ s (ZMod p)) := W.teich (basePoly p s Z)
  let r := d - aeval wx Z
  refine ⟨∑ i ∈ Finset.range s, d ^ i * r ^ (s - 1 - i), WDeg.sum ?_, ?_⟩
  · intro i hi
    rw [Finset.mem_range] at hi
    have hd : WDeg (wt p) C d := WDeg.teich (deg_basePoly h)
    refine ((hd.pow i).mul ((hd.sub (deg_expandZ h)).pow _)).mono ?_
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    exact le_of_eq (by ring)
  · have hr : r ^ s = 0 := W.pow_s_eq_zero (by simp [r, d, basePoly_def, W.base_teich])
    rw [show aeval wx Z = d - r from (sub_sub_cancel ..).symm, mul_comm,
      geom_sum₂_mul, hr, sub_zero, map_pow]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem retract {C : ℝ} {Z : MvPolynomial σ ℤ} {E : σ → MvPolynomial σ ℤ}
    (hZ : Deg 1 C Z) (hE : ∀ i, Deg 1 C (E i))
    {f Q G : (WP σ s (ZMod p))}
    (hfg : letI := @W.ringData.{0}; ∀ (T : Type) [CommRing T] [CharP T p] [Algebra (ZMod p) T] (x y : σ → W p s T),
      IsUnit (W.base (aeval x Z)) → (∀ i, aeval x Z * y i = aeval x (E i)) →
      waeval x Q * waeval (x + y) f = waeval x G)
    (b : ℝ) :
    letI := @W.ringData.{0}
    ∃ R : (WP σ s (ZMod p)),
      (∀ v : σ → ℝ, 0 ≤ v → v ≤ 1 → ∀ B : ℝ, Deg (scaledWt p v) B f →
        Deg (scaledWt p v) (B + ⌊b⌋₊ * (s * C)) R) ∧
      ∀ z : σ → W p s (ZMod p), IsUnit (W.base (aeval z Z)) → (∀ i, aeval z (E i) = 0) →
        Jet z b (Q * R) (basePoly p s Z ^ (s * ⌊b⌋₊) * G) := by
  let _wr := @W.ringData.{0}
  obtain ⟨w, hw, hzw⟩ := exists_multiplier (p := p) (s := s) hZ
  let d := basePoly p s Z ^ s
  let e := fun i => w * aeval wx (E i)
  refine ⟨cut f d e b, fun v v₀ v₁ B hf =>
    deg_cut v₀ v₁ b hf ((deg_basePoly hZ).pow s) (fun i =>
      (hw.mul (deg_expandZ (hE i))).mono (le_of_eq (by ring))), ?_⟩
  intro z hz hEz
  have he (i) : WLow (wt p) 1 (W.map (shift z) (e i)) := by
    dsimp only [e]
    rw [map_mul, ← zero_add (1 : ℝ)]
    exact (WLow.any (wt_nonneg p)).mul (low_expandZ (hEz i))
  apply jet_test
  intro T _ _ _ x hx
  rw [← waeval_basePoly] at hz
  have hu : IsUnit (waeval x (basePoly p s Z)) := by
    obtain ⟨g, -, hg⟩ := exists_jet_inverse hz b
    exact isUnit_iff_exists_inv.mpr ⟨waeval x g, by rw [← map_mul, hx _ _ hg, map_one]⟩
  have hud : IsUnit (waeval x d) := by unfold d; rw [map_pow]; exact hu.pow _
  rw [waeval_basePoly] at hu
  obtain ⟨a, ha⟩ := hud.exists_right_inv
  rw [map_mul, eval_cut f d e b he x hx ha, pow_mul, map_mul, map_pow _ d,
    mul_left_comm]
  rw [hfg T x _ hu]
  intro i
  have heq : aeval wx Z * e i = W.teich d * aeval wx (E i) := by
    unfold e; rw [← mul_assoc, hzw]
  apply_fun W.map (waeval x) at heq
  simp only [map_mul, zmap, map_waeval_wx, W.map_teich] at heq
  rw [mul_left_comm, heq, ← mul_assoc, ← map_mul, mul_comm a, ha, map_one, one_mul]
end OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient
end
end Source497
section Source498
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient
open OAI.NumberTheory.Transcendence.Arith MvPolynomial Port322.MvPolynomial OAI.NumberTheory.ABC.Witt Filter
variable {I A : Type} (Z : MvPolynomial I ℤ) (N : A → I → MvPolynomial I ℤ)
open Sum (inl inr)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def E : (I ⊕ (A × I)) → MvPolynomial (I ⊕ (A × I)) ℤ
  | .inl _ => 0
  | .inr (a, i) => rename inl (N a i) - rename inl Z * X (inr (a, i))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def pts (p : ℕ) : Set ((I ⊕ (A × I)) → ℤ) :=
  { ξ | (eval (ξ ∘ inl) Z : ZMod p) ≠ 0 ∧ ∀ i, eval ξ (E Z N i) = 0 }
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def cost [DecidableEq A] (δ : ℝ) (a : A) : (I ⊕ (A × I)) → ℝ :=
  fun i => Sum.elim (fun _ => 0) (fun j => if j.1 = a then 1 else 0) i + δ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma zEval {T : Type} [CommRing T] (x : I → ℤ) (g : MvPolynomial I ℤ) :
    aeval (fun i => (x i : T)) g = ↑(eval x g) := by
  rw [← aeval_eq_eval]
  exact (zmap (Int.castRingHom T) ..).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma red_ne {x : ℤ} (hx : x ≠ 0) :
    ∀ᶠ p : ℕ in atTop, (x : ZMod p) ≠ 0 := by
  filter_upwards [eventually_gt_atTop x.natAbs] with p hp h
  apply hp.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hx) _)
  simpa using Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma eventually_basePoly_ne (s : ℕ) [NeZero s] {g : MvPolynomial I ℤ} (hg : g ≠ 0) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], basePoly p s g ≠ 0 := by
  let _wr := @W.ringData.{0}
  obtain ⟨x, hx⟩ : ∃ x, eval x g ≠ 0 := by
    by_contra! he
    exact hg (MvPolynomial.funext fun z => by simp [he])
  filter_upwards [red_ne hx] with p hp _ h
  apply_fun waeval (fun i => (x i : W p s (ZMod p))) at h
  rw [map_zero, waeval_basePoly, zEval, map_intCast] at h
  exact hp h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma waeval_rename {p s : ℕ} {T : Type} [CommRing T] [Algebra (ZMod p) T]
    (pr : I → A) (x : A → W p s T) (f : WP I s (ZMod p)) :
    waeval x (rename (Prod.map pr id) f) = waeval (x ∘ pr) f :=
  aeval_rename ..
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma rename_basePoly {p s : ℕ} [NeZero s] [Fact p.Prime]
    (pr : I → A) (g : MvPolynomial I ℤ) :
    rename (Prod.map pr id) (basePoly p s g) = basePoly p s (rename pr g) := by
  let _wr := @W.ringData.{0}
  rw [← waeval_wx (p := p) (rename _ _), waeval_rename,
    ← waeval_wx (p := p) (basePoly p s (rename pr g)),
    waeval_basePoly, waeval_basePoly, aeval_rename]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def index (a : A) : I ⊕ I → (I ⊕ (A × I)) :=
  Sum.elim inl (fun i => inr (a, i))
variable [DecidableEq I] [DecidableEq A]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma rename_cost {p s : ℕ} {f : WP (I ⊕ I) s (ZMod p)} {δ d : ℝ}
    (hx : Deg (scaledWt p (Sum.elim (fun _ => 1) (fun _ => 0))) (δ * d) f)
    (hy : ∀ i, Deg (scaledWt p (fun j => if j = Sum.inr i then 1 else 0)) ((1 + δ) * d) f)
    (a : A) (i : (I ⊕ (A × I))) :
    Deg (scaledWt p (Pi.single i (1 : ℝ))) (cost δ a i * d)
      (rename (Prod.map (index a) id) f) := by
  rcases i with i | ⟨b, i⟩
  · simp only [cost, Sum.elim_inl, zero_add]
    apply hx.rename
    rintro ⟨j | j, k⟩ <;>
      simp [scaledWt, wt, Pi.single_apply, index]
    split <;> simp
  · by_cases e : b = a
    · subst b
      simp only [cost, Sum.elim_inr, ↓reduceIte]
      apply (hy i).rename
      rintro ⟨j | j, k⟩ <;> simp [scaledWt, wt, Pi.single_apply, index]
    · simp only [cost, Sum.elim_inr, ite_eq_right e, zero_add]
      apply hx.rename
      rintro ⟨j | j, k⟩ <;> simp [scaledWt, wt, index, Ne.symm e]
variable [Fintype I] [Fintype A]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def other (a : A) : MvPolynomial I ℤ :=
  ∏ b ∈ Finset.univ.erase a, ((fun a => clearedJacobian Z (N a))) b
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def allJ : MvPolynomial I ℤ :=
  ∏ a, ((fun a => clearedJacobian Z (N a))) a
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def q (a : A) : MvPolynomial (I ⊕ (A × I)) ℤ :=
  rename inl (other Z N a * Z ^ ((2 * Fintype.card I)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma others (a : A) :
    allJ Z N = other Z N a * ((fun a => clearedJacobian Z (N a))) a :=
  (Finset.prod_erase_mul _ _ (Finset.mem_univ a)).symm
section reps
variable {Z N}
variable {m D p : ℕ} [Fact p.Prime] {C δ : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma uncorrected
    {F : WP I (((m+1 : ℕ))) (ZMod p)} {a : A} (ha : ChartRep Z (N a) δ D F) :
    letI := @W.ringData.{0}
    ∃ f : (WP (I ⊕ (A × I)) (((m+1 : ℕ))) (ZMod p)),
      (∀ i, Deg (scaledWt p (Pi.single i (1 : ℝ))) (cost δ a i * D) f) ∧
      ∀ (T : Type) [CommRing T] [CharP T p] [Algebra (ZMod p) T] (x y : (I ⊕ (A × I)) → W p (((m+1 : ℕ))) T),
        IsUnit (W.base (aeval x (rename inl Z))) →
        (∀ i, aeval x (rename inl Z) * y i = aeval x (E Z N i)) →
        waeval x (basePoly p (((m+1 : ℕ))) (q Z N a) ^ D) * waeval (x + y) f =
          waeval x (rename (Prod.map inl id) (basePoly p (((m+1 : ℕ))) (allJ Z N) ^ D * F)) := by
  let _wr := @W.ringData.{0}
  obtain ⟨f, _, hf₁, hf₂, hf⟩ := ha
  refine ⟨_, rename_cost hf₁ hf₂ a, ?_⟩
  intro T _ _ _ x y hu hy
  rw [aeval_rename] at hu hy
  let v := fun i => (x + y) (inr (a, i))
  have hxy : (x + y) ∘ index a = Sum.elim (x ∘ inl) v := by
    funext j
    cases j with
    | inr => rfl
    | inl i =>
      have h0 : y (inl i) = 0 := ((W.isUnit_iff _).mpr hu).mul_left_cancel (by
        rw [hy, E, map_zero, mul_zero])
      exact (show x (inl i) + y (inl i) = x (inl i) by rw [h0, add_zero])
  have he (i) : aeval (x ∘ inl) (N a i) = aeval (x ∘ inl) Z * v i := by
    unfold v
    rw [Pi.add_apply, mul_add, hy, E, map_sub, map_mul, aeval_X,
      aeval_rename, aeval_rename, add_sub_cancel]
  rw [waeval_rename, hxy, waeval_rename, others Z N a]
  simp only [map_mul, map_pow, waeval_basePoly, q, aeval_rename, mul_pow]
  rw [← pow_mul, mul_assoc, hf T _ _ hu he, ← mul_assoc]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma witness
    (hZ : Deg 1 C Z)
    (hJ : Deg 1 C (allJ Z N))
    (hE : ∀ i, Deg 1 C (E Z N i))
    {ρ : ℝ} (hsmall : (⌊ρ * D⌋₊ : ℝ) * ((((m+1 : ℕ))) * C) ≤ δ * D)
    (hZ0 : basePoly p (((m+1 : ℕ))) Z ≠ 0)
    (hJ0 : basePoly p (((m+1 : ℕ))) (allJ Z N) ≠ 0)
    (hpoly : HasChartPoly Z N δ m D p) :
    ∃ Ψ : WP I (((m+1 : ℕ))) (ZMod p), Ψ ≠ 0 ∧
      Deg (wt p) ((δ + C + (Fintype.card I + 1)) * D) Ψ ∧
      JetObstruction.Reps (pts Z N p) (q Z N) (cost (δ + δ)) D ρ
        (rename (Prod.map inl id) Ψ) := by
  let _wr := @W.ringData.{0}
  obtain ⟨F, hF0, hF, reps⟩ := hpoly
  let b := ρ * D
  let Ψ := basePoly p (((m+1 : ℕ))) Z ^ ((((m+1 : ℕ))) * ⌊b⌋₊) * (basePoly p (((m+1 : ℕ))) (allJ Z N) ^ D * F)
  refine ⟨Ψ, mul_ne_zero (pow_ne_zero _ hZ0) (mul_ne_zero (pow_ne_zero _ hJ0) hF0), ?_, ?_⟩
  · refine (((deg_basePoly hZ).pow _).mul (((deg_basePoly hJ).pow _).mul hF)).mono ?_
    rw [Nat.cast_mul]
    linear_combination hsmall
  intro a
  obtain ⟨f, hf, heq⟩ := uncorrected (reps a)
  obtain ⟨R, hR, hj⟩ := retract (hZ.rename (j := inl) fun _ => le_rfl) hE heq b
  refine ⟨R, fun i => ?_, fun ξ hξ => ?_⟩
  · have h1 : (Pi.single i 1 : (I ⊕ (A × I)) → ℝ) ≤ 1 := by
      intro j; simp only [Pi.one_apply, Pi.single_apply]; split <;> simp
    refine (hR _ (Pi.single_nonneg.mpr zero_le_one) h1 _ (hf i)).mono ?_
    unfold cost
    linear_combination hsmall
  · unfold Ψ
    rw [map_mul, map_pow, rename_basePoly]
    apply hj
    · rw [zEval, map_intCast, eval_rename]
      exact isUnit_iff_ne_zero.mpr hξ.1
    · intro i
      rw [zEval, hξ.2 i, Int.cast_zero]
end reps
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma eventually_deg {τ : Type} (g : MvPolynomial τ ℤ) :
    ∀ᶠ C in atTop, Deg 1 C g :=
  (eventually_ge_atTop _).mono fun _ h => (Deg.total g).mono h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma supply [Nonempty I] (hrat : RationalCertificate)
    (hZ : Z ≠ 0) (hJ : ∀ a, ((fun a => clearedJacobian Z (N a))) a ≠ 0)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ (m : ℕ) (ρ B : ℝ), 10^6 ≤ m+1 ∧ 0 < ρ ∧ 0 < B ∧
      ∃ᶠ T : ℕ in atTop, ∃ᶠ p : ℕ in atTop, ∃ _ : Fact p.Prime,
        let D := T * p ^ m
        ∃ Ψ : WP I (m+1) (ZMod p), Ψ ≠ 0 ∧ Deg (wt p) (B * D) Ψ ∧
          JetObstruction.Reps (pts Z N p) (q Z N) (cost (δ + δ)) D ρ (rename (Prod.map inl id) Ψ) := by
  obtain ⟨m, hm, t, ht, hw⟩ := hrat I A Z N hZ hJ δ hδ (10^6)
  obtain ⟨C, hcZ, hcJ, hcE, hC⟩ := ((eventually_deg Z).and
    ((eventually_deg (allJ Z N)).and ((eventually_all.mpr fun i =>
      eventually_deg (E Z N i)).and (eventually_gt_atTop 0)))).exists
  let s := m + 1
  have hs : 0 < s := Nat.succ_pos _
  let ρ := δ / (s * C)
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hsmall (D : ℕ) : (⌊ρ * D⌋₊ : ℝ) * (s * C) ≤ δ * D := by
    have h : 0 < (s : ℝ) * C := by positivity
    exact (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) h.le).trans_eq (by
      rw [mul_right_comm, div_mul_cancel₀ δ h.ne'])
  refine ⟨m, ρ, δ + C + (Fintype.card I + 1), hm.trans (Nat.le_succ _), hρ, by positivity,
    frequently_atTop.mpr fun t' => ?_⟩
  refine ⟨t * (t'+1), (Nat.le_succ t').trans (Nat.le_mul_of_pos_left _ ht), ?_⟩
  have hj : allJ Z N ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a _ => hJ a
  have hf : ∃ᶠ p : ℕ in atTop, p.Prime := frequently_atTop.mpr Nat.exists_infinite_primes
  apply (hf.and_eventually ((hw (t * (t'+1)) (dvd_mul_right ..) (by positivity)).and
    ((eventually_basePoly_ne (m+1) hZ).and (eventually_basePoly_ne (m+1) hj)))).mono
  rintro p ⟨hp, hpw, hpz, hpj⟩
  have h : Fact p.Prime := ⟨hp⟩
  exact ⟨h, witness hcZ hcJ hcE (hsmall _) hpz hpj (hpw h)⟩
open JetObstruction Gauge Real
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma account
    (ξ : (I ⊕ (A × I)) → ℤ)
    (hz : eval (ξ ∘ inl) Z ≠ 0)
    (hj : ∀ a, eval (ξ ∘ inl) (((fun a => clearedJacobian Z (N a))) a) ≠ 0)
    (c : Place ℚ → A) (δ : ℝ) :
    letI := @Gauge.placeSystem.{0}
    (∀ a, eval ξ (q Z N a) ≠ 0) ∧
    mean (fun v =>
      log ((v : Place ℚ).abv (eval (ξ ∘ inl) (((fun a => clearedJacobian Z (N a))) (c v)))) -
      arch v (∑ i, log |(ξ (inr (c v, i)) : ℝ)|)) =
    δ * (∑ i, log (ξ i)) - mean (fun v => charge (q Z N) (cost δ) ξ (c v) v) := by
  let _ps := @Gauge.placeSystem.{0}
  let _pl := @Gauge.placeLaws.{0}
  let r := eval (ξ ∘ inl) (allJ Z N * Z ^ ((2 * Fintype.card I)))
  have hr : r ≠ 0 := by
    unfold r; rw [map_mul, map_pow, allJ, map_prod]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun a _ => hj a) (pow_ne_zero _ hz)
  have hq (a) : eval ξ (q Z N a) * eval (ξ ∘ inl) (((fun a => clearedJacobian Z (N a))) a) = r := by
    unfold q r
    rw [others Z N a, eval_rename, ← map_mul, mul_right_comm]
  have hq0 (a) : eval ξ (q Z N a) ≠ 0 := left_ne_zero_of_mul ((hq a).trans_ne hr)
  refine ⟨hq0, ?_⟩
  have hl (a) : Light (charge (q Z N) (cost δ) ξ a) :=
    (light_log _).add (light_arch _)
  have hc : Light (fun v => charge (q Z N) (cost δ) ξ (c v) v) :=
    light_iff_eventually.mpr
      ((eventually_all.mpr fun a => (hl a).eventually).mono fun v hv => hv (c v))
  have he := (((hasMean_log (r : ℚ)).add (hasMean_arch (δ * ∑ i, log (ξ i)))).sub hc.hasMean).eq
  rw [zero_add] at he
  refine Eq.trans (congrArg _ ?_) he
  funext v
  have hcost (a) : (∑ i, cost δ a i * log (ξ i)) =
      (∑ i, log (ξ (inr (a, i)))) + δ * ∑ i, log (ξ i) := by
    simp only [cost, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, add_left_inj]
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp
  simp only [log_abs, abv_place, charge]
  rw [hcost, arch_add, ← hq (c v), Int.cast_mul, map_mul,
    log_mul (v.abv.ne_zero (Int.cast_ne_zero.mpr (hq0 _)))
      (v.abv.ne_zero (Int.cast_ne_zero.mpr (hj _)))]
  abel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bound (hrat : RationalCertificate) (hobs : JetObstruction.ArithmeticObstruction) :
    IntegerJacobianBound := by
  let _ps := @Gauge.placeSystem.{0}
  intro I A _ _ _ _ _ _ Z N hZ _ hJ ε hε
  let n : ℝ := Fintype.card (I ⊕ (A × I))
  have hn : 0 < 2 * n + 1 := by unfold n; positivity
  let δ := ε / (2 * n + 1)
  have hδ : 0 < δ := div_pos hε hn
  have he : δ * (2 * n + 1) = ε := div_mul_cancel₀ ε hn.ne'
  obtain ⟨m, ρ, B, hm, hρ, hB, hw⟩ := supply Z N hrat hZ hJ δ hδ
  have hc (a : A) (i : I ⊕ (A × I)) : 0 ≤ cost (δ + δ) a i := by
    apply add_nonneg _ (by positivity)
    cases i
    · exact le_rfl
    · rw [Sum.elim_inr]; split <;> simp
  obtain ⟨g, hg, H₀, hbound⟩ := hobs inl Sum.inl_injective (pts Z N) (q Z N)
    (cost (δ + δ)) hc m ρ B hm hρ hB hw δ hδ
  refine ⟨g, H₀, hg, ?_⟩
  intro x y hxg hx0 hy0 hz hj hxy H hH hx hy c
  let ξ := Sum.elim x (Function.uncurry y)
  have hpts : ∀ᶠ p : ℕ in atTop, p.Prime → ξ ∈ pts Z N p := by
    filter_upwards [red_ne hz] with p hp _
    refine ⟨hp, ?_⟩
    rintro (i | ⟨a, i⟩)
    · rw [E, map_zero]
    · rw [E, map_sub, map_mul, eval_rename, eval_rename, eval_X, sub_eq_zero]
      exact hxy a i
  have hξ (i) : |(ξ i : ℝ)| ≤ exp H := by
    rcases i with i | ⟨a, i⟩
    · exact hx i
    · exact hy a i
  obtain ⟨hq, heq⟩ := account Z N ξ hz hj c (δ + δ)
  have h := hbound H hH ξ hpts hξ hxg hq c
  have hlog (i) : log (ξ i) ≤ H := by
    have h0 : ξ i ≠ 0 := by
      rcases i with i | ⟨a, i⟩
      · exact hx0 i
      · exact hy0 a i
    rw [← log_abs, log_le_iff_le_exp (by positivity)]
    exact hξ i
  have hsum : (∑ i, log (ξ i)) ≤ n * H := by
    simpa [n] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hlog i)
  apply heq.trans_le
  linear_combination (δ + δ) * hsum + h + H * he
end OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient
end
end Source498
end Port322
namespace Port322
section Source494
section
noncomputable section
namespace OAI.NumberTheory.ABC.Rational.SignedDigits
open MvPolynomial Port322.MvPolynomial Real OAI.NumberTheory.ABC.Rational.Probes
variable {ι : Type*} (len : ι → ℕ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Vars := Option ((i : ι) × Option (Fin (len i)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def readDigit (i : ι) : MvPolynomial (Vars len) ℤ :=
  X (some ⟨i, none⟩) * Digits.poly none (fun j => some ⟨i, some j⟩)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma degree_readDigit (i : ι) : (readDigit len i).totalDegree ≤ 1 + len i :=
  (totalDegree_mul ..).trans (add_le_add (totalDegree_X _).le (Digits.degree ..))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma realize (h : ℝ) (m : ι → ℤ) (hm : ∀ i, |(m i : ℝ)| < exp (len i * h)) :
    ∃ z : Vars len → ℤ, (∀ v, |(z v : ℝ)| ≤ exp h + 1) ∧
      ∀ i, eval z (readDigit len i) = m i := by
  have hnat (i) : ((m i).natAbs : ℝ) < exp (len i * h) := by simpa using hm i
  choose c hc using fun i => Digits.write (σ := Vars len) none (fun j => some ⟨i, some j⟩) (hnat i)
  let z : Vars len → ℤ
    | none => Digits.base h
    | some ⟨i, none⟩ => (m i).sign
    | some ⟨i, some j⟩ => (c i j).val
  refine ⟨z, ?_, fun i => ?_⟩
  · rintro (_ | ⟨i, _ | j⟩)
    · simpa [z] using Digits.base_le h
    · refine le_trans (b := 1) ?_ (le_add_of_nonneg_left (exp_pos h).le)
      rcases Int.sign_trichotomy (m i) with hl | hl | hl <;> simp [z, hl]
    · simpa [z] using (Nat.cast_le.mpr (c i j).isLt.le).trans (Digits.base_le h)
  · rw [readDigit, map_mul, eval_X, hc i z rfl (fun _ => rfl)]
    exact Int.sign_mul_natAbs _
end OAI.NumberTheory.ABC.Rational.SignedDigits
end
end
end Source494
section Source496
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.Transcendence.Arith Real Filter MvPolynomial Port322.MvPolynomial
open OAI.NumberTheory.ABC.Rational.SignedDigits
variable {σ α τ : Type}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private abbrev Axis (l : σ → ℕ) := Vars l ⊕ σ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def decode (l : σ → ℕ) (i : σ) : MvPolynomial (Axis l) ℤ :=
  rename Sum.inl (readDigit l i) + X (.inr i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def value {l : σ → ℕ} (z : Axis l → ℤ) (i : σ) : ℤ :=
  eval z (decode l i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem decode_degree (l : σ → ℕ) (i : σ) :
    (decode l i).totalDegree ≤ 1 + l i :=
  (totalDegree_add ..).trans (max_le
    ((totalDegree_rename_le ..).trans (degree_readDigit l i))
    ((totalDegree_X _).le.trans (Nat.le_add_right ..)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem digits {k : ℕ} (hk : 3 ≤ k) {r : ℝ} (hr : 5 * k ≤ r)
    {x : σ → ℤ} (hx : ∀ i, |(x i : ℝ)| ≤ exp (k * r)) :
    ∃ l : σ → ℕ, (∀ i, 1 + l i ≤ 2*k) ∧
      (∀ i, r * (1 + l i) ≤ log (x i) + 3*r) ∧
      ∃ z : Axis l → ℤ, value z = x ∧ ∀ j, |(z j : ℝ)| + 1 ≤ exp r := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hr' : 0 < r := by linarith only [hk', hr]
  have bounds (i) : 0 ≤ log (x i) ∧ log (x i) ≤ k*r := by
    by_cases h : x i = 0
    · simp only [h, Int.cast_zero, log_zero]; constructor <;> positivity
    rw [← Real.log_abs]
    have h1 : (1 : ℝ) ≤ |(x i : ℝ)| := by exact_mod_cast Int.one_le_abs h
    exact ⟨log_nonneg h1, (Real.log_le_iff_le_exp (by positivity)).mpr (hx i)⟩
  let l (i : σ) := ⌊log (x i) / r⌋₊ + 2
  have hl (i) : 1 + l i ≤ 2*k := by
    have h := Nat.floor_le_of_le ((div_le_iff₀ hr').mpr (bounds i).2)
    unfold l
    omega
  refine ⟨l, hl, fun i => ?_, ?_⟩
  · unfold l
    push_cast
    linear_combination (le_div_iff₀ hr').mp (Nat.floor_le (div_nonneg (bounds i).1 hr'.le))
  have hm (i) : |(x i : ℝ)| < exp (l i * (r-2)) := by
    refine (le_exp_log _).trans_lt (exp_lt_exp.mpr ?_)
    rw [Real.log_abs]
    have h1 : (1 : ℝ) + l i ≤ 2*k := by exact_mod_cast hl i
    unfold l at h1 ⊢
    push_cast at h1 ⊢
    linear_combination
      (div_lt_iff₀ hr').mp (Nat.lt_floor_add_one (log (x i)/r)) + 2*h1 + hr + hk'
  obtain ⟨z, hz, he⟩ := realize l (r-2) x hm
  refine ⟨Sum.elim z 0, funext fun i => ?_, ?_⟩
  · rw [value, decode, map_add, eval_rename, eval_X, Sum.elim_inr, Pi.zero_apply, add_zero]
    exact he i
  rintro (j | j)
  · rw [Sum.elim_inl]
    refine (add_le_add (hz j) le_rfl).trans ?_
    conv_rhs => rw [← sub_add_cancel r 2, Real.exp_add]
    linear_combination
      Real.exp (r-2) * Real.add_one_le_exp 2 +
      2 * Real.one_le_exp (show 0 ≤ r - 2 by linarith only [hk', hr])
  · simp only [Sum.elim_inr, Pi.zero_apply, Int.cast_zero, abs_zero, zero_add]
    exact Real.one_le_exp hr'.le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem eval_plan {l : σ → ℕ} (z : Axis l → ℤ) (q : MvPolynomial σ ℤ) :
    eval z (bind₁ (decode l) q) = eval (value z) q :=
  aeval_bind₁ z (decode l) q
section
variable {p s : ℕ} [Fact p.Prime]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def F (p s : ℕ) [Fact p.Prime] (l : σ → ℕ) (i : σ) :
    letI := @W.ringData.{0}
    MvPolynomial (Axis l) (W p s (ZMod p)) :=
  letI := @W.ringData.{0}
  MvPolynomial.map (Int.castRingHom _) (decode l i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def subst (p s : ℕ) [Fact p.Prime] (l : σ → ℕ) :
    WP σ s (ZMod p) →ₐ[ZMod p] WP (Axis l) s (ZMod p) :=
  waeval fun i => expandW (F p s l i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem eval_F {l : σ → ℕ} (z : Axis l → ℤ) (i : σ) :
    letI := @W.ringData.{0}
    eval (fun j => (z j : W p s (ZMod p))) (F p s l i) = value z i := by
  let _wr := @W.ringData.{0}
  simpa only [F, value, Function.comp_def, Int.coe_castRingHom] using
    (map_eval (Int.castRingHom (W p s (ZMod p))) z (decode l i)).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem map_subst_var {A : Type} [CommRing A] [Algebra (ZMod p) A]
    {l : σ → ℕ} (Y : Axis l → W p s A) (i : σ) :
    letI := @W.ringData.{0}
    W.map (waeval Y) (expandW (F p s l i)) = aeval Y (decode l i) := by
  let _wr := @W.ringData.{0}
  rw [map_waeval_expandW, F, eval₂Hom_map_hom, aeval_eq_eval₂Hom]
  rw [show RingHom.comp _ _ = algebraMap ℤ (W p s A) from Subsingleton.elim ..]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem subst_base [NeZero s] (l : σ → ℕ) (q : MvPolynomial σ ℤ) :
    subst p s l (aeval (fun i => X (i, 0)) q) =
      aeval (fun j => X (j, 0)) (bind₁ (decode l) q) := by
  let _wr := @W.ringData.{0}
  rw [aeval_bind₁]
  induction q using MvPolynomial.induction_on with
  | C z => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add]
  | mul_X f i hf =>
    rw [map_mul, map_mul, hf, map_mul]
    congr 1
    rw [aeval_X, aeval_X, subst, waeval_X, ← W.base_apply, base_expandW,
      F, MvPolynomial.map_map, rename_eq_aeval,
      show RingHom.comp _ _ = algebraMap ℤ (ZMod p) from Subsingleton.elim ..,
      aeval_map_algebraMap]
    rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem eval_increment {R : Type} [CommRing R] {l : σ → ℕ}
    (z : Axis l → ℤ) (Y : Axis l → R) (hY : ∀ j, Y (.inl j) = 0) (i : σ) :
    aeval (fun j => (z j : R) + Y j) (decode l i) = value z i + Y (.inr i) := by
  have h : aeval (fun j => (z j : R)) (decode l i) = value z i := by
    rw [value]
    exact (comp_aeval_apply _ (Algebra.ofId ℤ R) _).symm
  rw [← h]
  unfold decode
  simp only [map_add, aeval_rename, aeval_X, Function.comp_def, hY, add_zero, add_assoc]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem low_of_subst {l : σ → ℕ} (z : Axis l → ℤ)
    {pr : τ → σ} (hinj : Function.Injective pr)
    {Ψ : WP τ s (ZMod p)} {b : ℝ}
    (h : letI := @W.ringData.{0}; Low (wt p) b (shift (fun j => (z j : W p s (ZMod p)))
      (subst p s l (rename (Prod.map pr id) Ψ)))) :
    letI := @W.ringData.{0}
    Low (wt p) b (shift (fun i => (value z (pr i) : W p s (ZMod p))) Ψ) := by
  let _wr := @W.ringData.{0}
  let Y : Axis l → W p s (WP τ s (ZMod p)) :=
    Sum.elim 0 (Function.extend pr wx 0)
  have hY (j) : WLow (wt p) 1 (Y j) := by
    cases j with
    | inl => exact WLow.zero
    | inr i =>
      rw [show Y (.inr i) = Function.extend pr wx 0 i from rfl]
      by_cases he : ∃ a, pr a = i
      · obtain ⟨a, rfl⟩ := he
        rw [hinj.extend_apply]
        exact WLow.wx
      rw [Function.extend_apply' _ _ _ he]
      exact WLow.zero
  have hh := h.waeval_wt hY
  rw [waeval_shift, subst, algHom_waeval] at hh
  simp only [map_subst_var, map_intCast, eval_increment z Y (fun _ => rfl)] at hh
  rw [waeval, aeval_rename] at hh
  simpa only [shift, waeval, Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq,
    Y, Sum.elim_inr, hinj.extend_apply, map_intCast] using hh
variable [Fintype σ] [DecidableEq σ]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem combine {R : WP σ s (ZMod p)} {c : σ → ℝ} {D : ℕ}
    (h : ∀ i, Deg (scaledWt p (Pi.single i (1 : ℝ))) (c i * D) R)
    (w : σ → ℝ) (hw : ∀ i, 0 ≤ w i) :
    Deg (scaledWt p w) ((∑ i, w i * c i) * D) R := by
  intro m hm
  rw [Finset.sum_mul]
  have hh (i : σ) : Finsupp.weight (w i • scaledWt p (Pi.single i (1 : ℝ))) m ≤
      w i * c i * D := by
    rw [mul_assoc]
    exact (h i).scaled (hw i) m hm
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum (fun i _ => hh i))
  simp only [Finsupp.weight_apply, Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [scaledWt, Pi.single_apply, ite_mul, mul_ite]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem subst_bounds {m : ℕ} {R : WP σ (m+1) (ZMod p)} {c : σ → ℝ} {D : ℕ}
    {L : ℝ} (l : σ → ℕ)
    (h : ∀ i, Deg (scaledWt p (Pi.single i (1 : ℝ))) (c i * D) R)
    (hc : (∑ i, c i) ≤ L) :
    Deg (wt p) ((∑ i, (1 + (l i : ℝ)) * c i) * D) (subst p (m+1) l R) ∧
    Deg (energy p) ((m * L) * D) (subst p (m+1) l R) := by
  let _wr := @W.ringData.{0}
  constructor
  · refine (combine h (fun i => 1 + (l i : ℝ)) (by intro; positivity)).waeval_scaled ?_
    intro i
    unfold F
    exact (((Deg.total _).mono (by exact_mod_cast decode_degree l i)).map _).expandW
  · have hd : Deg (wt p) (L * D) R := by
      have hw : scaledWt p (fun _ : σ => 1) = wt (s := m+1) p := by funext; simp [scaledWt]
      refine Deg.mono ?_ (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg D))
      simpa only [hw, one_mul] using combine h (fun _ => 1) (fun _ => zero_le_one)
    have he := hd.to_energy
    rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, ← mul_assoc] at he
    exact he.waeval_energy (fun _ => WEnergy.expandW _)
end
variable [Fintype σ]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private structure Scheme (σ α : Type) [Fintype σ] where
  q : α → MvPolynomial σ ℤ
  c : α → σ → ℝ
  L : ℝ
  hL : 1 ≤ L
  c_nn : ∀ a i, 0 ≤ c a i
  c_le : ∀ a, ∑ i, c a i ≤ L
  q_le : ∀ a, (q a).totalDegree ≤ L
namespace Scheme
variable {u : ℝ} (s : Scheme σ α)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def plan (l : σ → ℕ) : Plan (Axis l) α where
  q a := bind₁ (decode l) (s.q a)
  K a := ∑ i, (1 + (l i : ℝ)) * s.c a i
  K_nn a := Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (s.c_nn a i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem cover [DecidableEq σ] [Fintype τ] {m : ℕ} {δ B : ℝ}
    {pr : τ → σ} {pts : ℕ → Set (σ → ℤ)} (hinj : Function.Injective pr)
    (hu : 0 < u) (hd : 2 * u ≤ δ) (hB : 0 < B)
    (h : ∃ᶠ T : ℕ in atTop, ∃ᶠ p : ℕ in atTop, ∃ _ : Fact p.Prime,
      let D := T * p ^ m
      ∃ Ψ : WP τ (m+1) (ZMod p), Ψ ≠ 0 ∧ Deg (wt p) (B * D) Ψ ∧
        Reps (pts p) s.q s.c D δ (rename (Prod.map pr id) Ψ)) :
    ∃ g : MvPolynomial τ ℤ, g ≠ 0 ∧
      ∀ l, (s.plan l).Covered (m+1) (m*s.L) u (value ⁻¹' {x |
        (∀ᶠ p in atTop, p.Prime → x ∈ pts p) ∧ eval (x ∘ pr) g ≠ 0}) := by
  classical
  let _wr := @W.ringData.{0}
  obtain ⟨g, hg, select⟩ := select hu hB (m := m) (fun T p _ Ψ =>
    Reps (pts p) s.q s.c (T*p^m) δ (rename (Prod.map pr id) Ψ)) h
  refine ⟨g, hg, fun l sel hs => ?_⟩
  have hf := select (sel.image (fun z => value z ∘ pr)) (by
    intro _ hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    exact (hs hz).2)
  have ev : ∀ᶠ p in atTop, ∀ z ∈ sel, p.Prime → value z ∈ pts p :=
    (eventually_all_finset sel).mpr fun _ hz => (hs hz).1
  refine hf.mono fun T hT => (hT.and_eventually ev).mono ?_
  rintro p ⟨⟨hp, Ψ, reps, hlow⟩, hpts⟩
  rw [Nat.add_sub_cancel]
  refine ⟨hp, subst p (m+1) l (rename (Prod.map pr id) Ψ), fun z hz => ?_, fun a => ?_⟩
  · exact mt (low_of_subst z hinj)
      (hlow (value z ∘ pr) (Finset.mem_image_of_mem _ hz))
  · obtain ⟨R, hR, hjet⟩ := reps a
    obtain ⟨hw, he⟩ := subst_bounds l hR (s.c_le a)
    refine ⟨subst p (m+1) l R, hw, he, fun z hz => ?_⟩
    rw [show (s.plan l).q a = bind₁ _ (s.q a) from rfl, ← subst_base, ← map_pow, ← map_mul]
    apply Jet.expandW
    simp only [eval_F]
    exact (hjet (value z) (hpts z hz hp.out)).mono
      (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _))
variable {l : σ → ℕ} {k : ℕ} {r ε : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem budget_le (hl : ∀ i, 1 + l i ≤ 2*k) (a : α) :
    (s.plan l).K a ≤ 2 * k * s.L := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (s.c_le a) (by positivity : 0 ≤ 2 * (k : ℝ)))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
    (by exact_mod_cast hl i) (s.c_nn a i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem deg_le (hl : ∀ i, 1 + l i ≤ 2*k) (a : α) :
    ((s.plan l).q a).totalDegree ≤ 2 * k * s.L := by
  rw [mul_comm _ s.L]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (s.q_le a) (by positivity : 0 ≤ 2 * (k : ℝ)))
  exact_mod_cast totalDegree_bind₁_le (fun i => (decode_degree l i).trans (hl i)) (s.q a)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem price_le [Finite α] {z : Axis l → ℤ} (hr : 0 ≤ r)
    (hl : ∀ i, r * (1 + l i) ≤ log (value z i) + 3*r)
    (a : Place ℚ → α) :
    letI := @Gauge.placeSystem.{0}
    (Gauge.mean fun v => (s.plan l).price z r (a v) v) ≤
      (Gauge.mean fun v => charge s.q s.c (value z) (a v) v) + 3*r*s.L := by
  let _ps := @Gauge.placeSystem.{0}
  let _pl := @Gauge.placeLaws.{0}
  have hc := light_select (f := charge s.q s.c (value z))
    (fun _ => ((Gauge.hasMean_log _).add (Gauge.hasMean_arch _)).light) a
  refine ((s.plan l).light_price z r a).hasMean.le
    (hc.hasMean.add (Gauge.hasMean_arch _)) (fun v => ?_)
  simp only [Plan.price, plan, charge, eval_plan, add_assoc, ← Gauge.arch_add]
  refine add_le_add le_rfl (Gauge.arch_mono _ ?_)
  refine le_trans ?_ (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (s.c_le (a v)) (by positivity : 0 ≤ 3*r)))
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have := s.c_nn (a v) i
  linear_combination (s.c (a v) i) * hl i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem charge_ge [Finite α] (hk : 3 ≤ k) (hr : 0 ≤ r)
    (hl : ∀ i, 1 + l i ≤ 2*k)
    (z : Axis l → ℤ)
    (hcost : ∀ i, r * (1 + l i) ≤ log (value z i) + 3*r)
    (hz : ∀ j, |(z j : ℝ)| + 1 ≤ exp r)
    (hne : ∀ a, eval (value z) (s.q a) ≠ 0)
    (norm : letI := mvSemi (σ := Axis l) (R := ℤ); ∀ a, ‖(s.plan l).q a‖ ≤ exp r)
    (a : Place ℚ → α) :
    letI := @Gauge.placeSystem.{0}
    let h := 4 * k * s.L * r
    1 ≤ u*h → ¬ (s.plan l).Point u k h z r →
      -(50*u)*h - 3*r*s.L ≤ Gauge.mean fun v => charge s.q s.c (value z) (a v) v := by
  let _ps := @Gauge.placeSystem.{0}
  let _np := mvSemi (σ := Axis l) (R := ℤ)
  intro h floor np
  by_contra! hx
  apply np
  have hk' : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr (by omega)
  have h1 : r ≤ k * s.L * r := le_mul_of_one_le_left hr (one_le_mul_of_one_le_of_one_le hk' s.hL)
  have hw : r ≤ h := by
    unfold h
    linear_combination 4*h1 + 3*hr
  have gap : 2*k*s.L*r + r ≤ h := by
    unfold h
    linear_combination 2*h1 + hr
  have hw' := (le_add_of_nonneg_right hr).trans gap
  refine ⟨floor, ?_, hr, hw, hz, ?_, ?_, ?_, ?_, a, ?_⟩
  · intro i
    refine ((le_add_of_nonneg_right zero_le_one).trans (hz i)).trans (exp_le_exp.mpr ?_)
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < k)]
    unfold h
    linear_combination 8 * r * (k : ℝ) * s.hL + 7 * (k : ℝ) * hr
  · intro b
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (s.deg_le hl b) hr).trans hw'
  · intro b
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (s.budget_le hl b) hr).trans hw'
  · simpa only [plan, eval_plan] using hne
  · intro b
    refine (norm_translate_le hr hz _).trans ?_
    refine (mul_le_mul_of_nonneg_right (norm b) (exp_pos _).le).trans ?_
    rw [← exp_add, add_comm]
    exact exp_le_exp.mpr ((add_le_add (mul_le_mul_of_nonneg_right (s.deg_le hl b) hr)
      le_rfl).trans gap)
  · exact (s.price_le hr hcost a).trans (le_sub_iff_add_le.mp hx.le)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem finish [Fintype α] [Nontrivial α] (ob : Obstruction)
    {t : ℕ} [NeZero t] (ht : 10^6 ≤ t) {E : ℝ} (hE : 0 ≤ E)
    (hu : 0 < u) (hu' : u ≤ 1/100) (he : 0 < ε) (hes : 200*u*s.L ≤ ε/2)
    (points : Set (σ → ℤ))
    (covered : ∀ l, (s.plan l).Covered t E u (value ⁻¹' points)) :
    letI := @Gauge.placeSystem.{0}
    ∀ᶠ H in atTop, ∀ x ∈ points,
      (∀ i, |(x i : ℝ)| ≤ exp H) → (∀ a, eval x (s.q a) ≠ 0) →
      ∀ a : Place ℚ → α, -ε * H ≤ Gauge.mean fun v => charge s.q s.c x (a v) v := by
  let _ps := @Gauge.placeSystem.{0}
  let _np := @mvSemi.{0,0}
  obtain ⟨k, hk, hek, no⟩ := ((eventually_ge_atTop 3).and (tendsto_natCast_atTop_atTop.eventually
    ((eventually_ge_atTop (3*s.L/(ε/2))).and
      (ob (α := α) t E u ht hE hu hu')))).exists
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hL := s.hL
  let h (r : ℝ) := 4*k*s.L*r
  have th : Tendsto h atTop atTop :=
    Tendsto.const_mul_atTop (by positivity) tendsto_id
  have hf : {l : σ → ℕ | ∀ i, l i ≤ 2*k}.Finite :=
    Set.Finite.pi' (t := fun _ => Set.Iic (2*k)) (fun _ => Set.finite_Iic _)
  have hno : ∀ᶠ r in atTop, ∀ l ∈ {l : σ → ℕ | ∀ i, l i ≤ 2*k},
      (∀ a, ‖(s.plan l).q a‖ ≤ exp r) ∧
      ∀ z ∈ value ⁻¹' points, ∀ b, ¬ (s.plan l).Point u k (h r) z b :=
    (eventually_all_finite hf).mpr fun l _ =>
      (eventually_all.mpr (fun _ => tendsto_exp_atTop.eventually (eventually_ge_atTop _))).and
        (th.eventually (no (s.plan l) _ (covered l)))
  filter_upwards [(tendsto_id.atTop_div_const hk').eventually (hno.and
    ((eventually_ge_atTop (5 * (k : ℝ))).and
      ((th.const_mul_atTop hu).eventually (eventually_ge_atTop 1))))] with H good
  let r := H/k
  obtain ⟨hn, hr, floor⟩ := good
  have eq : H = k*r := (mul_div_cancel₀ H hk'.ne').symm
  rw [eq]
  intro x hx hb hne a
  obtain ⟨l, hl, hcost, z, rfl, hz⟩ := digits hk hr hb
  obtain ⟨norm, np⟩ := hn l (fun i => (Nat.le_add_left ..).trans (hl i))
  have hr' : 0 ≤ r := le_trans (by positivity) hr
  refine le_trans ?_ (s.charge_ge hk hr' hl z hcost hz hne norm a floor (np z hx _))
  rw [div_le_iff₀ (by positivity : 0 < ε/2)] at hek
  linear_combination (k : ℝ) * r * hes + r * hek
end Scheme
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem arithmeticObstruction (obs : OAI.NumberTheory.ABC.FiniteObstruction) : ArithmeticObstruction := by
  let _ps := @Gauge.placeSystem.{0}
  intro σ α τ _ _ _ _ _ pr hinj pts q c hcnn m δ B hm hd hB h ε he
  obtain ⟨L, hL, hc, hq⟩ : ∃ L : ℝ, 1 ≤ L ∧ (∀ a, ∑ i, c a i ≤ L) ∧
      ∀ a, ((q a).totalDegree : ℝ) ≤ L :=
    ((eventually_ge_atTop 1).and
      ((eventually_all.mpr (fun _ => eventually_ge_atTop _)).and
        (eventually_all.mpr (fun _ => eventually_ge_atTop _)))).exists
  let s : Scheme σ α := ⟨q, c, L, hL, hcnn, hc, hq⟩
  obtain ⟨u, hu, hu', hud, hue⟩ :
      ∃ u : ℝ, 0 < u ∧ u ≤ 1/100 ∧ 2*u ≤ δ ∧ 200*u*L ≤ ε/2 := by
    let u := min (1/100) (min (δ/2) (ε/2/(200*L)))
    refine ⟨u, by unfold u; positivity, min_le_left .., ?_, ?_⟩
    · exact (le_div_iff₀' (by norm_num : (0 : ℝ) < 2)).mp
        ((min_le_right ..).trans (min_le_left ..))
    · rw [mul_comm 200, mul_assoc, ← le_div_iff₀ (by positivity : 0 < 200*L)]
      exact (min_le_right ..).trans (min_le_right ..)
  obtain ⟨g, hg, covered⟩ := s.cover (m := m) (pts := pts) hinj hu hud hB h
  refine ⟨g, hg, eventually_atTop.mp ?_⟩
  filter_upwards [s.finish (obstruction obs) hm (E := m*L) (by positivity)
    hu hu' he hue _ covered] with H hh
  exact fun x hp hb hx => hh x ⟨hp, hx⟩ hb
end OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction
end
end Source496
end Port322
namespace Port322
section Source499
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem integerJacobianBound : IntegerJacobianBound :=
  have twist : RationalCertificate :=
    rationalCertificate implicitWittTransition Count.long_jets
  Ambient.bound twist (JetObstruction.arithmeticObstruction OAI.NumberTheory.ABC.finite_obstruction)
end OAI.NumberTheory.Vojta.Geometry.Jacobian
end Source499
end Port322
namespace Port322.OAI.NumberTheory.Vojta.Geometry
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem arithmeticInput : ArithmeticLimitTheorem :=
  arithLimitTheorem (Boundary.rational Jacobian.integerJacobianBound)
end Port322.OAI.NumberTheory.Vojta.Geometry
namespace Ac322
open Filter
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Ultra (u : Ultrafilter ℕ) := Germ (u : Filter ℕ) ℚ
variable (u : Ultrafilter ℕ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def q : (ℕ → ℚ) →+* Ultra u := Germ.coeRingHom _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem qeq (a b : ℕ → ℚ) : q u a = q u b ↔ ∀ᶠ i in u, a i = b i := Germ.coe_eq
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem qs : Function.Surjective (q u) := by
  intro x
  refine Germ.inductionOn x ?_
  intro a
  exact ⟨a,rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Quad := Fin 4 → ℕ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Sets4 := ℕ → Finset Quad
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Track := ℕ → Quad
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def natSeq (f : ℕ → ℕ) : Ultra u := q u (fun i => (f i : ℚ))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def N : Ultra u := natSeq u id
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def small (a : Ultra u) : Prop :=
  ∃ f : ℕ → ℕ, (∀ᶠ i in u, f i ≤ i) ∧ natSeq u f = a
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Valid (S : Sets4) : Prop :=
  ∀ᶠ i in u, ∀ x ∈ S i, (∀ j, x j ≤ i) ∧ (∑ j, (x j) ^ 4) = i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Rich (S : Sets4) : Prop := ∃ k : ℕ, ∀ᶠ i in u, i < (S i).card ^ k
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def follows (S : Sets4) (t : Track) : Prop := ∀ᶠ i in u, t i ∈ S i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def pt (t : Track) (j : Fin 4) : Ultra u := natSeq u fun i => t i j
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def base (A : Finset (Ultra u)) : IntermediateField ℚ (Ultra u) :=
  IntermediateField.adjoin ℚ (A : Set (Ultra u))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Good (A : Finset (Ultra u)) : Prop := N u ∈ A ∧ ∀ a ∈ A, small u a
end
end Ac322
namespace Ac322
open Filter MvPolynomial
noncomputable section
variable (u : Ultrafilter ℕ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def valAt (A : Finset (Ultra u)) (t : Track) : A ⊕ Fin 4 → Ultra u :=
  Sum.elim (fun a => (a : Ultra u)) (pt u t)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def near (m : ℕ → ℕ) (x y : Ultra u) : Prop :=
  ∃ f g : ℕ → ℚ, q u f = x ∧ q u g = y ∧
    ∀ᶠ i in u, (m i : ℚ) * |f i - g i| ≤ |f i|
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Close (A : Finset (Ultra u)) (m : ℕ → ℕ) (T : Sets4) : Prop :=
  ∀ t s : Track, follows u T t → follows u T s →
    ∀ p : MvPolynomial (A ⊕ Fin 4) ℤ,
      near u m (aeval (valAt u A t) p) (aeval (valAt u A s) p)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Cluster : Prop :=
  ∀ A : Finset (Ultra u), Good u A →
  ∀ S : Sets4, Valid u S → Rich u S →
    ∃ (T : Sets4) (m : ℕ → ℕ) (d : ℕ), (∀ᶠ i in u, T i ⊆ S i) ∧
      Rich u T ∧ (∀ᶠ i in u, i ≤ (m i)^d) ∧ Close u A m T
end
end Ac322
namespace Ac322
open Filter
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem simultaneous {α ι : Type} [Nonempty α] [Countable ι] (u : Ultrafilter ℕ)
    (hu : (u : Filter ℕ) ≤ atTop) (P : ℕ → α → Prop) (T : ι → ℕ → α → Prop)
    (h : ∀ F : Finset ι, ∀ᶠ n in u, ∃ x, P n x ∧ ∀ i ∈ F, T i n x) :
    ∃ f : ℕ → α, (∀ᶠ n in u, P n (f n)) ∧ ∀ i, ∀ᶠ n in u, T i n (f n) := by
  classical
  obtain ⟨e, he⟩ := Countable.exists_injective_nat ι
  let F := fun k : ℕ => ((Set.finite_Iic k).preimage he.injOn).toFinset
  let R := fun n k => ∃ x, P n x ∧ ∀ i ∈ F k, T i n x
  let r := fun n => Nat.findGreatest (R n) n
  have hevent (k : ℕ) : ∀ᶠ n in u, k ≤ r n ∧ R n (r n) := by
    filter_upwards [h (F k), (eventually_ge_atTop k).filter_mono hu] with n hn hk
    have ho : R n k := hn
    exact ⟨Nat.le_findGreatest hk ho, Nat.findGreatest_spec hk ho⟩
  have hs (n : ℕ) : ∃ x, R n (r n) → P n x ∧ ∀ i ∈ F (r n), T i n x := by
    by_cases hr : R n (r n)
    · exact ⟨hr.choose, fun _ => hr.choose_spec⟩
    · exact ⟨Classical.ofNonempty, fun h' => (hr h').elim⟩
  choose f hf using hs
  refine ⟨f, (hevent 0).mono fun n hn => (hf n hn.2).1, fun i => ?_⟩
  filter_upwards [hevent (e i)] with n hne
  exact (hf n hne.2).2 i (by simpa [F] using hne.1)
end Ac322
namespace Ac322
open Filter
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rank_countable_base (u : Ultrafilter ℕ) (A : Finset (Ultra u)) :
    Countable (base u A) := by
  apply Cardinal.mk_le_aleph0_iff.mp
  refine (IntermediateField.cardinalMk_adjoin_le ℚ (A : Set (Ultra u))).trans ?_
  exact sup_le (sup_le Cardinal.mk_le_aleph0 A.finite_toSet.countable.le_aleph0) le_rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rank_countable_alg (K L : Type) [Field K] [Field L] [Algebra K L] [Countable K] :
    Set.Countable {x : L | IsAlgebraic K x} :=
  Algebraic.countable K L
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rank_finite_avoid {ι : Type} (u : Ultrafilter ℕ)
    (hu : (u : Filter ℕ) ≤ atTop) (S : Sets4) (hr : Rich u S)
    (b : ι → Track) (F : Finset ι) :
    ∀ᶠ n in u, ∃ x ∈ S n, ∀ i ∈ F, x ≠ b i n := by
  classical
  obtain ⟨k, hk⟩ := hr
  have hlarge : ∀ᶠ n in u, F.card ^ k ≤ n := (eventually_ge_atTop _).filter_mono hu
  filter_upwards [hk, hlarge] with n hn hbound
  have hcard : F.card < (S n).card := by
    by_contra! h
    exact (not_le.mpr hn) ((Nat.pow_le_pow_left h k).trans hbound)
  have hlt : (F.image (fun i => b i n)).card < (S n).card :=
    lt_of_le_of_lt Finset.card_image_le hcard
  obtain ⟨x, hx, havoid⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  exact ⟨x, hx, fun i hi he => havoid (Finset.mem_image.mpr ⟨i, hi, he.symm⟩)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_transcendental_track
    (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop) (S : Sets4)
    (hv : Valid u S) (hr : Rich u S) (A : Finset (Ultra u)) (_hA : Good u A) :
    ∃ t : Track, follows u S t ∧ ∃ j : Fin 4, Transcendental (base u A) (pt u t j) := by
  classical
  let _ := rank_countable_base u A
  let B := {x : Ultra u | IsAlgebraic (base u A) x ∧ small u x}
  have hB : B.Countable :=
    (rank_countable_alg (base u A) (Ultra u)).mono fun _ hx => hx.1
  let _ : Countable B := hB.to_subtype
  choose f hf using fun x : B => x.property.2
  let b : (Fin 4 → B) → Track := fun v n j => f (v j) n
  obtain ⟨t, ht, havoid⟩ := simultaneous u hu (fun n x => x ∈ S n)
    (fun v n x => x ≠ b v n) (rank_finite_avoid u hu S hr b)
  refine ⟨t, ht, ?_⟩
  by_contra h
  have ha : ∀ j, IsAlgebraic (base u A) (pt u t j) := by
    intro j
    exact Classical.byContradiction fun hj => h ⟨j, hj⟩
  have hs : ∀ j, small u (pt u t j) := by
    intro j
    refine ⟨fun n => t n j, ?_, rfl⟩
    filter_upwards [hv, ht] with n hn htn
    exact (hn _ htn).1 j
  let v : Fin 4 → B := fun j => ⟨pt u t j, ha j, hs j⟩
  have heq : ∀ᶠ n in u, ∀ j, b v n j = t n j := by
    apply eventually_all.mpr
    intro j
    have he : q u (fun n => (f (v j) n : ℚ)) = q u (fun n => (t n j : ℚ)) := (hf (v j)).2
    filter_upwards [(qeq u _ _).mp he] with n hn
    exact Nat.cast_injective (R := ℚ) hn
  obtain ⟨n, hn, hne⟩ := (heq.and (havoid v)).exists
  exact hne (funext hn).symm
end Ac322
namespace Ac322
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev X4 := Fin 4 → ℕ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev RP := MvPolynomial (Fin 4) ℝ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def pe (p : RP) (x : X4) : ℝ := MvPolynomial.eval (fun i => (x i : ℝ)) p
namespace QSepAux
open MvPolynomial
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rankBound (D : ℕ) :
    Module.finrank ℝ (restrictDegree (Fin 4) ℝ D) ≤ (D + 1)^4 := by
  let B : Set (Fin 4 →₀ ℕ) := {s | ∀ i, s i ≤ D}
  let e : B → Fin 4 → Fin (D+1) := fun s i => ⟨s.val i, Nat.lt_succ_of_le (s.property i)⟩
  have he : Function.Injective e := by
    intro s t h
    exact Subtype.ext (Finsupp.ext fun i => congrArg Fin.val (congrFun h i))
  calc
    _ = Nat.card B := Module.finrank_eq_nat_card_basis (basisRestrictSupport ℝ B)
    _ ≤ Nat.card (Fin 4 → Fin (D+1)) := Nat.card_le_card_of_injective e he
    _ = _ := by simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem diagBound (S : Finset X4) (D : ℕ) (Q : S → RP)
    (hd : ∀ x, (Q x).totalDegree ≤ D)
    (hdiag : ∀ x, pe (Q x) x = 1)
    (hoff : ∀ x y : S, x ≠ y → |pe (Q x) y| ≤ 1 / (S.card : ℝ)) :
    S.card ≤ (D+1)^4 := by
  classical
  let A : Matrix S S ℝ := Matrix.of fun x y => pe (Q x) y
  have hn : A.det ≠ 0 := by
    apply det_ne_zero_of_sum_row_lt_diag
    intro x
    have hc : (Finset.univ.erase x).card < S.card := by
      simpa using Finset.card_erase_lt_of_mem (Finset.mem_univ x)
    have hp : (0 : ℝ) < S.card := by exact_mod_cast (Nat.zero_le _).trans_lt hc
    calc
      _ ≤ ∑ _y ∈ Finset.univ.erase x, 1 / (S.card : ℝ) := by
        apply Finset.sum_le_sum
        intro y hy
        rw [Real.norm_eq_abs]
        exact hoff x y (Ne.symm (Finset.mem_erase.mp hy).1)
      _ < 1 := by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one, div_lt_one hp]
        exact_mod_cast hc
      _ = _ := by change 1 = ‖pe (Q x) x‖; rw [hdiag, norm_one]
  let V := restrictDegree (Fin 4) ℝ D
  let q : S → V := fun x => ⟨Q x, restrictTotalDegree_le_restrictDegree _ _ _
    ((mem_restrictTotalDegree _ _ _).mpr (hd x))⟩
  let ev : V →ₗ[ℝ] (S → ℝ) := LinearMap.pi fun y =>
    (aeval (R := ℝ) (fun i => (y.val i : ℝ))).toLinearMap.comp V.subtype
  have hi : LinearIndependent ℝ q :=
    LinearIndependent.of_comp ev (Matrix.linearIndependent_rows_of_det_ne_zero hn)
  simpa only [Fintype.card_coe] using hi.fintype_card_le_finrank.trans (rankBound D)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem decay (m : ℕ) (t : ℝ) (hm : 0 < (m : ℝ)) (ht : 0 ≤ t) (hu : t ≤ 1)
    (hl : (m : ℝ) ≤ (m : ℝ)^8 * t) :
    |(1-t)^(m^8 * 40)| ≤ 1 / (m : ℝ)^40 := by
  have hs := sub_nonneg.mpr hu
  have hb : (m : ℝ) ≤ (1+t)^(m^8) := by
    refine le_trans ?_ (one_add_mul_le_pow (by linarith : -2 ≤ t) (m^8))
    push_cast
    linarith
  rw [abs_of_nonneg (pow_nonneg hs _), pow_mul, le_div_iff₀ (by positivity), ← mul_pow]
  apply pow_le_one₀ (by positivity)
  calc
    _ ≤ (1-t)^(m^8) * (1+t)^(m^8) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = ((1-t)*(1+t))^(m^8) := (mul_pow _ _ _).symm
    _ ≤ 1 := pow_le_one₀ (by positivity) (by nlinarith [sq_nonneg t])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem distBound {ι : Type} [Fintype ι] (m : ℕ) (hm : 4 ≤ (m : ℝ))
    (hc : 4 * (Fintype.card ι : ℝ) ≤ (m : ℝ)) (a : ι → ℝ)
    (hu : ∀ i, |a i| ≤ 2*m) (hl : ∃ i, 1 ≤ 2*m*|a i|) :
    |(1 - (∑ i, a i ^ 2) / (m : ℝ)^4)^(m^8 * 40)| ≤ 1 / (m : ℝ)^40 := by
  have hm' : (0 : ℝ) < m := by linarith
  let s := ∑ i, a i ^ 2
  have hs : 0 ≤ s := Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply decay m _ hm' (by positivity)
  · rw [div_le_one (by positivity)]
    calc
      _ ≤ ∑ _i : ι, (2 * (m : ℝ))^2 := by
        apply Finset.sum_le_sum
        intro i _
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hu i) 2
      _ = 4 * (Fintype.card ι : ℝ) * (m : ℝ)^2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
      _ ≤ (m : ℝ)^2 * (m : ℝ)^2 :=
        mul_le_mul_of_nonneg_right (hc.trans (by nlinarith)) (sq_nonneg _)
      _ = _ := by ring
  · obtain ⟨i, hi⟩ := hl
    have h1 : 1 ≤ 4 * (m : ℝ)^2 * s := by
      calc
        _ ≤ (2 * (m : ℝ) * |a i|)^2 := one_le_pow₀ hi
        _ = 4 * (m : ℝ)^2 * a i ^ 2 := by rw [mul_pow, sq_abs]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (f := fun j => a j ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ i)) (by positivity)
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    calc
      _ ≤ (m : ℝ) * (m : ℝ)^4 * (4 * (m : ℝ)^2 * s) :=
        le_mul_of_one_le_right (by positivity) h1
      _ = 4 * ((m : ℝ)^7 * s) := by ring
      _ ≤ (m : ℝ) * ((m : ℝ)^7 * s) := mul_le_mul_of_nonneg_right hm (by positivity)
      _ = _ := by dsimp [s]; ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def kernel {ι : Type} [Fintype ι] (m : ℕ) (P : ι → RP) (x : X4) : RP :=
  (1 - (∑ i, (C (pe (P i) x) - P i)^2) * C ((m : ℝ)^4)⁻¹) ^ (m^8 * 40)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem kernelEval {ι : Type} [Fintype ι] (m : ℕ) (P : ι → RP) (x y : X4) :
    pe (kernel m P x) y =
      (1 - (∑ i, (pe (P i) x - pe (P i) y)^2) / (m : ℝ)^4)^(m^8 * 40) := by
  simp only [kernel, pe, map_pow, map_sub, map_one, map_mul, map_sum, eval_C, div_eq_mul_inv]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem kernelDegree {ι : Type} [Fintype ι] (m d : ℕ) (P : ι → RP) (x : X4)
    (hd : ∀ i, (P i).totalDegree ≤ d) :
    (kernel m P x).totalDegree ≤ m^8 * (80*d) := by
  unfold kernel
  rw [show m^8 * (80*d) = (m^8 * 40) * (2*d) by ring]
  refine (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ ?_)
  refine (totalDegree_sub _ _).trans (max_le (by simp) ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, Nat.add_zero]
  refine totalDegree_finsetSum_le fun i _ =>
    (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ ?_)
  exact (totalDegree_sub _ _).trans (max_le (by simp) (hd i))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem scaleBound (m d : ℕ) (hm : 80 * d + 1 < m) :
    (m^8 * (80*d) + 1)^4 < m^40 := by
  have h : 1 ≤ m := by omega
  rw [show m^40 = (m^10)^4 by rw [← pow_mul]]
  apply Nat.pow_lt_pow_left _ (by decide)
  calc
    _ ≤ m^8 * (80*d) + m^8 := Nat.add_le_add_left (one_le_pow₀ h) _
    _ = m^8 * (80*d+1) := by ring
    _ < m^8 * m := Nat.mul_lt_mul_of_pos_left hm (by positivity)
    _ = m^9 := by ring
    _ ≤ m^10 := pow_le_pow_right₀ h (by decide)
end QSepAux
open QSepAux in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem separated (ι : Type) [Fintype ι] (d : ℕ) :
    ∀ᶠ m : ℕ in Filter.atTop, ∀ S : Finset X4, ∀ P : ι → RP,
    (∀ i, (P i).totalDegree ≤ d) →
    (∀ x ∈ S, ∀ i, |pe (P i) x| ≤ (m : ℝ)) →
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ i, 1 ≤ (2 : ℝ)*m*|pe (P i) x - pe (P i) y|) →
    S.card < m^40 := by
  filter_upwards [Filter.eventually_ge_atTop 4,
    Filter.eventually_ge_atTop (4 * Fintype.card ι),
    Filter.eventually_gt_atTop (80 * d + 1)] with m hm hc hd
  intro S P hp hu hl
  by_contra! h
  obtain ⟨T, hT, ht⟩ := Finset.exists_subset_card_eq h
  apply (scaleBound m d hd).not_ge
  calc
    _ = T.card := ht.symm
    _ ≤ _ := by
      apply diagBound T _ (fun x => kernel m P x)
      · exact fun x => kernelDegree m d P x hp
      · intro x
        simp [kernelEval]
      · intro x y hxy
        have hx := hT x.property
        have hy := hT y.property
        rw [kernelEval, ht, Nat.cast_pow]
        apply distBound m (by exact_mod_cast hm) (by exact_mod_cast hc)
          (fun i => pe (P i) x - pe (P i) y)
        · intro i
          exact (abs_sub _ _).trans ((add_le_add (hu _ hx i) (hu _ hy i)).trans_eq
            (two_mul (m : ℝ)).symm)
        · exact hl _ hx _ hy (fun he => hxy (Subtype.ext he))
end Ac322
namespace Ac322
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pack_fiber {α β : Type} [Nonempty β] {S : Finset α} {B : Finset β}
    {n : ℕ} {r : α → β → Prop}
    (hc : B.card * n < S.card) (h : ∀ x ∈ S, ∃ b ∈ B, r x b) :
    ∃ b ∈ B, ∃ U : Finset α, U ⊆ S ∧ n < U.card ∧ ∀ x ∈ U, r x b := by
  classical
  choose! f hf hr using h
  obtain ⟨b, hb, hu⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hf hc
  refine ⟨b, hb, S.filter (fun x => f x = b), Finset.filter_subset _ _, hu, ?_⟩
  intro x hx
  obtain ⟨hxs, hxb⟩ := Finset.mem_filter.mp hx
  rw [← hxb]
  exact hr x hxs
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pack_bin {m y : ℝ} (hm : 1 ≤ m) (hy : 1 ≤ y) (L : ℕ)
    (hu : y ≤ m ^ L) :
    ∃ a : Fin (L + 1), m ^ a.val ≤ y ∧ y ≤ m ^ a.val * m := by
  induction L with
  | zero =>
    simp only [pow_zero] at hu
    refine ⟨⟨0, Nat.zero_lt_succ _⟩, ?_, ?_⟩
    · simpa only [pow_zero] using hy
    · simpa only [pow_zero, one_mul] using hu.trans hm
  | succ L ih =>
    by_cases h : y ≤ m ^ L
    · obtain ⟨a, ha⟩ := ih h
      exact ⟨a.castSucc, ha⟩
    · rw [pow_succ] at hu
      exact ⟨⟨L, by omega⟩, (le_of_not_ge h), hu⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pack_centers {α : Type} (U : Finset α) (r : α → α → Prop)
    (hsymm : ∀ x y, r x y → r y x) (hirr : ∀ x, ¬ r x x) :
    ∃ A : Finset α, A ⊆ U ∧ (∀ x ∈ A, ∀ y ∈ A, x ≠ y → r x y) ∧
      ∀ x ∈ U, ∃ z ∈ A, ¬ r x z := by
  classical
  let good : Finset α → Prop := fun A => ∀ x ∈ A, ∀ y ∈ A, x ≠ y → r x y
  let V := U.powerset.filter good
  obtain ⟨A, hA, hmax⟩ := V.exists_max_image Finset.card ⟨∅, by simp [V, good]⟩
  obtain ⟨hsub, hsep⟩ := Finset.mem_filter.mp hA
  have hAU := Finset.mem_powerset.mp hsub
  refine ⟨A, hAU, hsep, ?_⟩
  intro x hx
  by_contra! h
  have hxa : x ∉ A := fun ha => hirr x (h x ha)
  have hi : insert x A ∈ V := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hx hAU), ?_⟩
    intro y hy z hz hyz
    rcases Finset.mem_insert.mp hy with rfl | hya
    · rcases Finset.mem_insert.mp hz with rfl | hza
      · exact (hyz rfl).elim
      · exact h _ hza
    · rcases Finset.mem_insert.mp hz with rfl | hza
      · exact hsymm _ _ (h _ hya)
      · exact hsep _ hya _ hza hyz
  have hle := hmax _ hi
  rw [Finset.card_insert_of_notMem hxa] at hle
  exact Nat.not_succ_le_self _ hle
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pack_triangle {m x y z : ℝ} (hm : 0 ≤ m)
    (hx : 2 * m * |x - z| < 1) (hy : 2 * m * |y - z| < 1) :
    m * |x - y| ≤ 1 := by
  rw [abs_sub_comm y z] at hy
  have h := mul_le_mul_of_nonneg_left (abs_sub_le x z y) hm
  linarith only [hx, hy, h]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pack_unscale {m s x y : ℝ} (hs : 0 < s) (hx : s ≤ |x|)
    (h : m * |x / s - y / s| ≤ 1) : m * |x - y| ≤ |x| := by
  rw [← sub_div, abs_div, abs_of_pos hs, ← mul_div_assoc] at h
  have h' := (div_le_iff₀ hs).mp h
  rw [one_mul] at h'
  exact h'.trans hx
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pack_of_separated
    (hsep : ∀ (ι : Type) [Fintype ι] (d : ℕ),
      ∀ᶠ m : ℕ in Filter.atTop, ∀ S : Finset X4, ∀ P : ι → RP,
      (∀ i, (P i).totalDegree ≤ d) →
      (∀ x ∈ S, ∀ i, |pe (P i) x| ≤ (m : ℝ)) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ i, 1 ≤ (2 : ℝ)*m*|pe (P i) x - pe (P i) y|) →
      S.card < m^40)
    (ι : Type) [Fintype ι] (d L : ℕ) :
    ∀ᶠ m : ℕ in Filter.atTop, ∀ S : Finset X4, ∀ P : ι → RP,
    (∀ i, (P i).totalDegree ≤ d) →
    (∀ x ∈ S, ∀ i, 1 ≤ |pe (P i) x| ∧ |pe (P i) x| ≤ (m : ℝ)^L) →
    m^70 ≤ S.card →
    ∃ T : Finset X4, T ⊆ S ∧ m ≤ T.card ∧
      ∀ x ∈ T, ∀ y ∈ T, ∀ i, (m : ℝ) * |pe (P i) x - pe (P i) y| ≤ |pe (P i) x| := by
  classical
  let B : Finset (ι → Fin (L + 1)) := Finset.univ
  filter_upwards [hsep ι d, Filter.eventually_ge_atTop B.card,
    Filter.eventually_ge_atTop 2] with m hbound hB hm
  intro S P hd hv hc
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hmp : (0 : ℝ) < m := zero_lt_one.trans_le hm1
  have hsize : B.card * (m ^ 40 * m) < S.card := by
    calc
      B.card * (m ^ 40 * m) ≤ m * (m ^ 40 * m) := Nat.mul_le_mul_right _ hB
      _ = m ^ 42 := by rw [← pow_succ, mul_comm, ← pow_succ]
      _ < m ^ 70 := pow_lt_pow_right₀ (by omega) (by decide)
      _ ≤ S.card := hc
  have hbins : ∀ x ∈ S, ∃ a ∈ B, ∀ i, (m : ℝ) ^ (a i).val ≤ |pe (P i) x| ∧
      |pe (P i) x| ≤ (m : ℝ) ^ (a i).val * m := by
    intro x hx
    have h := fun i => pack_bin hm1 (hv x hx i).1 L (hv x hx i).2
    exact ⟨fun i => (h i).choose, Finset.mem_univ _, fun i => (h i).choose_spec⟩
  obtain ⟨a, _, U, hUS, hU, hbin⟩ := pack_fiber hsize hbins
  let s : ι → ℝ := fun i => (m : ℝ) ^ (a i).val
  have hs (i : ι) : 0 < s i := pow_pos hmp _
  let Q : ι → RP := fun i => P i * MvPolynomial.C (s i)⁻¹
  have hQ (i : ι) (x : X4) : pe (Q i) x = pe (P i) x / s i := by
    simp only [Q, pe, map_mul, MvPolynomial.eval_C, div_eq_mul_inv]
  have hdeg (i : ι) : (Q i).totalDegree ≤ d := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, Nat.add_zero]
    exact hd i
  have hval (x : X4) (hx : x ∈ U) (i : ι) : |pe (Q i) x| ≤ (m : ℝ) := by
    rw [hQ, abs_div, abs_of_pos (hs i), div_le_iff₀ (hs i), mul_comm]
    exact (hbin x hx i).2
  let r : X4 → X4 → Prop := fun x y =>
    ∃ i, 1 ≤ (2 : ℝ) * m * |pe (Q i) x - pe (Q i) y|
  have hsymm : ∀ x y, r x y → r y x := by
    rintro x y ⟨i, hi⟩
    exact ⟨i, by rw [abs_sub_comm]; exact hi⟩
  have hirr : ∀ x, ¬ r x x := by simp [r]
  obtain ⟨A, hAU, hpair, hcover⟩ := pack_centers U r hsymm hirr
  have hA := hbound A Q hdeg (fun x hx => hval x (hAU hx)) hpair
  have hvol : A.card * m < U.card := (Nat.mul_le_mul_right _ hA.le).trans_lt hU
  obtain ⟨z, _, T, hTU, hT, hz⟩ := pack_fiber hvol hcover
  refine ⟨T, hTU.trans hUS, hT.le, ?_⟩
  intro x hx y hy i
  have hnear (w : X4) (hw : w ∈ T) :
      (2 : ℝ) * m * |pe (Q i) w - pe (Q i) z| < 1 :=
    lt_of_not_ge fun h => hz w hw ⟨i, h⟩
  have hxy := pack_triangle hmp.le (hnear x hx) (hnear y hy)
  rw [hQ, hQ] at hxy
  exact pack_unscale (hs i) (hbin x (hTU hx) i).1 hxy
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pack (ι : Type) [Fintype ι] (d L : ℕ) :
    ∀ᶠ m : ℕ in Filter.atTop, ∀ S : Finset X4, ∀ P : ι → RP,
    (∀ i, (P i).totalDegree ≤ d) →
    (∀ x ∈ S, ∀ i, 1 ≤ |pe (P i) x| ∧ |pe (P i) x| ≤ (m : ℝ)^L) →
    m^70 ≤ S.card →
    ∃ T : Finset X4, T ⊆ S ∧ m ≤ T.card ∧
      ∀ x ∈ T, ∀ y ∈ T, ∀ i, (m : ℝ) * |pe (P i) x - pe (P i) y| ≤ |pe (P i) x| :=
  pack_of_separated @separated ι d L
end Ac322
namespace Ac322
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pack_scaled (ι : Type) [Fintype ι] (d L : ℕ) :
    ∀ᶠ m : ℕ in Filter.atTop, ∀ S : Finset X4, ∀ P : ι → RP,
    (∀ i, (P i).totalDegree ≤ d) →
    (∀ x ∈ S, ∀ i, pe (P i) x = 0 ∨ (1 ≤ |pe (P i) x| ∧ |pe (P i) x| ≤ (m : ℝ)^L)) →
    m^80 ≤ S.card →
    ∃ T : Finset X4, T ⊆ S ∧ m ≤ T.card ∧
      ∀ x ∈ T, ∀ y ∈ T, ∀ i, (m : ℝ) * |pe (P i) x - pe (P i) y| ≤ |pe (P i) x| := by
  classical
  let B : Finset (Finset ι) := Finset.univ.powerset
  filter_upwards [pack ι d L, Filter.eventually_ge_atTop B.card,
    Filter.eventually_ge_atTop 2] with m hpack hB hm
  intro S P hd hv hc
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hsize : B.card * m ^ 70 < S.card := by
    calc
      B.card * m ^ 70 ≤ m * m ^ 70 := Nat.mul_le_mul_right _ hB
      _ = m ^ 71 := by rw [mul_comm, ← pow_succ]
      _ < m ^ 80 := pow_lt_pow_right₀ (by omega) (by decide)
      _ ≤ S.card := hc
  have hpat : ∀ x ∈ S, ∃ a ∈ B, ∀ i, i ∈ a ↔ pe (P i) x = 0 := by
    intro x _
    refine ⟨Finset.univ.filter (fun i => pe (P i) x = 0),
      Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
    intro i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  obtain ⟨a, _, U, hUS, hU, hz⟩ := pack_fiber hsize hpat
  let Q : ι → RP := fun i => if i ∈ a then MvPolynomial.C (1 : ℝ) else P i
  have hdeg (i : ι) : (Q i).totalDegree ≤ d := by
    by_cases hi : i ∈ a
    · simp only [Q, if_pos hi, MvPolynomial.totalDegree_C, Nat.zero_le]
    · simpa only [Q, if_neg hi] using hd i
  have hval (x : X4) (hx : x ∈ U) (i : ι) :
      1 ≤ |pe (Q i) x| ∧ |pe (Q i) x| ≤ (m : ℝ)^L := by
    by_cases hi : i ∈ a
    · simp only [Q, if_pos hi, pe, MvPolynomial.eval_C, abs_one]
      exact ⟨le_rfl, one_le_pow₀ hm1⟩
    · have hne : pe (P i) x ≠ 0 := fun h => hi ((hz x hx i).mpr h)
      simpa only [Q, if_neg hi] using (hv x (hUS hx) i).resolve_left hne
  obtain ⟨T, hTU, hT, hnear⟩ := hpack U Q hdeg hval hU.le
  refine ⟨T, hTU.trans hUS, hT, ?_⟩
  intro x hx y hy i
  by_cases hi : i ∈ a
  · simp [(hz x (hTU hx) i).mp hi, (hz y (hTU hy) i).mp hi]
  · simpa only [Q, if_neg hi] using hnear x hx y hy i
end Ac322
namespace Ac322
open Filter
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem richScale (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop)
    (S : Sets4) (hs : Rich u S) :
    ∃ (m : ℕ → ℕ) (d : ℕ), Tendsto m u atTop ∧
      (∀ᶠ i in u, i ≤ (m i)^d) ∧ ∀ᶠ i in u, (m i)^80 ≤ (S i).card := by
  obtain ⟨k, hk⟩ := hs
  let m := fun i => Nat.nthRoot 80 (S i).card
  have hn : (80 : ℕ) ≠ 0 := by decide
  have ht : Tendsto m u atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [hk, (eventually_ge_atTop ((b^80)^k)).filter_mono hu] with i hi hb
    apply (Nat.le_nthRoot_iff hn).2
    exact (lt_of_not_ge fun h => (hb.trans_lt hi).not_ge (Nat.pow_le_pow_left h k)).le
  refine ⟨m, 2 * 80 * k, ht, ?_, Eventually.of_forall fun _ =>
    Nat.pow_nthRoot_le_iff.mpr (.inl hn)⟩
  filter_upwards [hk, ht.eventually (eventually_ge_atTop 2)] with i hi hm
  have h : m i + 1 ≤ (m i)^2 := by nlinarith
  calc
    i ≤ (S i).card^k := hi.le
    _ ≤ ((m i + 1)^80)^k := Nat.pow_le_pow_left (Nat.lt_pow_nthRoot_add_one hn _).le k
    _ ≤ (((m i)^2)^80)^k := Nat.pow_le_pow_left (Nat.pow_le_pow_left h 80) k
    _ = (m i)^(2 * 80 * k) := by rw [pow_mul, pow_mul]
end Ac322

