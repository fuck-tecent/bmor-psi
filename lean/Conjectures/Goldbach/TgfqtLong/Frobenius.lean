import Conjectures.Goldbach.TgfqtLong.Fourier
import Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound.NuclearTrace
import Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound.TeichmullerLift
import Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound.DworkSpace
import Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound.EntireFactor

/-!
# Weighted Frobenius and the trace formula

Take products of the splitting series on the torus, expand the trace on monomials,
and pass to affine coordinates by inclusion and exclusion. The coefficient weights
provide the summability needed for the trace computations.
-/

noncomputable section
open Finset
open scoped Classical
namespace TgfqtLongProof.Crystalline

variable {p : ℕ} [Fact p.Prime]

open Cardinal in

theorem dense_card {X Y : Type} [TopologicalSpace Y] [FrechetUrysohnSpace Y] [T2Space Y]
    {g : X → Y} (hg : DenseRange g) (hx : #X ≤ 𝔠) : #Y ≤ 𝔠 := by
  have aux (y : Y) : ∃ u : ℕ → X, Filter.Tendsto (fun i => g (u i)) Filter.atTop (nhds y) := by
    obtain ⟨s,hs,hl⟩ := mem_closure_iff_seq_limit.mp (hg y)
    choose u hu using hs
    refine ⟨u,?_⟩
    simpa only [hu] using hl
  choose f hf using aux
  have hinj : Function.Injective f := fun y z he =>
    tendsto_nhds_unique (hf y) (by rw [he]; exact hf z)
  apply (mk_le_of_injective hinj).trans
  rw [mk_arrow,lift_id,lift_id,mk_nat]
  exact (power_le_power_right hx).trans_eq continuum_power_aleph0

open Cardinal in
theorem complex_size : #(ℂ_[p]) = 𝔠 := by
  have h₁ : #(ℚ_[p]) ≤ 𝔠 :=
    dense_card (Padic.denseRange_ratCast p) (mk_le_aleph0.trans aleph0_lt_continuum.le)
  have h₂ : #(PadicAlgCl p) ≤ 𝔠 :=
    (Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[p] (PadicAlgCl p)).trans
      (max_le h₁ aleph0_lt_continuum.le)
  exact le_antisymm (dense_card UniformSpace.Completion.denseRange_coe h₂)
    (continuum_le_cardinal_of_nontriviallyNormedField _)

open Cardinal in
theorem equiv_exists (p : ℕ) [Fact p.Prime] : Nonempty (ℂ_[p] ≃+* ℂ) := by
  apply IsAlgClosed.ringEquiv_of_equiv_of_charZero
  · rw [complex_size]
    exact aleph0_lt_continuum
  · apply Cardinal.eq.mp
    rw [complex_size,mk_complex]

def emb (p : ℕ) [Fact p.Prime] : ℂ_[p] ≃+* ℂ := Classical.choice (equiv_exists p)

end TgfqtLongProof.Crystalline
end

noncomputable section
open Finset
open scoped Classical
namespace TgfqtLongProof.Crystalline

variable {p : ℕ} [Fact p.Prime]

/- The following two auxiliary finite-dimensional linear algebra proofs are adapted
   from Google DeepMind formal-papers, Apache-2.0, through yanshaokai's version in
   the Goldbach proof library (63445203fd0c05cb0e0198d20674c852ec5d0b94).
   https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/PaperLib/NumberTheory/LanglandsTrace/DeligneBound/FiniteFieldModel.lean
   https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/LICENSE
-/
private lemma exists_end_eigenvalues_trace_pow {K : Type*} [Field K] [IsAlgClosed K] :
    ∀ (n : ℕ) (V : Type*) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (_hdim : Module.finrank K V = n) (f : Module.End K V),
      ∃ β : Fin n → K, ∀ m : ℕ, 1 ≤ m →
        LinearMap.trace K V (f ^ m) = ∑ r : Fin n, (β r) ^ m := by
  intro n
  induction n with
  | zero =>
    intro V _ _ _ hdim f
    refine ⟨Fin.elim0, fun m _ => ?_⟩
    have hsub : Subsingleton V := Module.finrank_zero_iff.mp hdim
    have h0 : f ^ m = 0 := LinearMap.ext fun v => Subsingleton.elim _ _
    simp [h0]
  | succ k ih =>
    intro V _ _ _ hdim f
    have : Nontrivial V := Module.finrank_pos_iff.mp (by rw [hdim]; exact Nat.succ_pos k)
    obtain ⟨μ₀, hμ₀⟩ := Module.End.exists_eigenvalue f
    obtain ⟨v, hv_mem, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hμ₀
    have hfv : f v = μ₀ • v := Module.End.mem_eigenspace_iff.mp hv_mem
    let L : Submodule K V := K ∙ v
    obtain ⟨W, hLW⟩ := Submodule.exists_isCompl L
    let e : (L × W) ≃ₗ[K] V := Submodule.prodEquivOfIsCompl L W hLW
    let T : Module.End K (L × W) := e.symm.conj f
    let inl : L →ₗ[K] L × W := LinearMap.inl K L W
    let inr : W →ₗ[K] L × W := LinearMap.inr K L W
    let fst : L × W →ₗ[K] L := LinearMap.fst K L W
    let snd : L × W →ₗ[K] W := LinearMap.snd K L W
    have hT_inl : ∀ x : L, T (inl x) = inl (μ₀ • x) := by
      intro x
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp x.2
      have hfx : f x.1 = μ₀ • x.1 := by rw [← ha, map_smul, hfv, smul_comm]
      have h1 : f (e (inl x)) = e (inl (μ₀ • x)) := by
        have he_inl : ∀ y : L, e (inl y) = y.1 := fun y => by
          change (L.subtype.coprod W.subtype) (y, 0) = y.1
          simp
        rw [he_inl, he_inl, hfx, SetLike.val_smul]
      simpa [T, LinearEquiv.conj_apply] using congr_arg e.symm h1
    have hbot : ∀ x : L, snd (T (inl x)) = 0 := fun x => by
      rw [hT_inl]; simp [snd, inl]
    let T₁ : Module.End K L := fst.comp (T.comp inl)
    let T₂ : Module.End K W := snd.comp (T.comp inr)
    have hT₁_eq : T₁ = μ₀ • (1 : Module.End K L) := by
      ext x
      change (fst (T (inl x)) : V) = (μ₀ • x : L).1
      rw [hT_inl]; simp [fst, inl]
    have hdecomp : ∀ g : Module.End K (L × W),
        g = inl.comp (fst.comp g) + inr.comp (snd.comp g) := fun g => by
      ext ⟨x, y⟩ <;> simp [inl, inr, fst, snd]
    have hxy_decomp : ∀ z : L × W, z = inl (fst z) + inr (snd z) := fun ⟨x, y⟩ => by
      simp [inl, inr, fst, snd]
    have hpow_blocks : ∀ m : ℕ,
        (∀ x : L, snd ((T ^ m) (inl x)) = 0) ∧
        fst.comp ((T ^ m).comp inl) = T₁ ^ m ∧
        snd.comp ((T ^ m).comp inr) = T₂ ^ m := by
      intro m
      induction m with
      | zero =>
        exact ⟨fun x => by simp [snd, inl],
          by ext x; simp [fst, inl], by ext y; simp [snd, inr]⟩
      | succ s ihs =>
        have hstep : ∀ z : L × W, (T ^ (s + 1)) z = T ((T ^ s) z) := fun z => by
          rw [pow_succ', mul_apply_eq_comp]
        have hT_z : ∀ z : L × W, T z = T (inl (fst z)) + T (inr (snd z)) := fun z => by
          conv_lhs => rw [hxy_decomp z, map_add]
        refine ⟨fun x => ?_, ?_, ?_⟩
        · rw [hstep, hT_z, map_add, ihs.1 x, map_zero, map_zero, map_zero, add_zero, hbot]
        · ext x
          change (fst ((T ^ (s + 1)) (inl x)) : V) = ((T₁ ^ (s + 1)) x : L).1
          rw [hstep, hT_z, map_add, ihs.1 x, map_zero, map_zero, map_zero, add_zero, pow_succ',
            mul_apply_eq_comp, ← ihs.2.1]
          rfl
        · ext y
          change (snd ((T ^ (s + 1)) (inr y)) : V) = ((T₂ ^ (s + 1)) y : W).1
          rw [hstep, hT_z, map_add, hbot, zero_add, pow_succ', mul_apply_eq_comp, ← ihs.2.2]
          rfl
    have hdimL : Module.finrank K L = 1 := finrank_span_singleton hv0
    have hdimW : Module.finrank K W = k := by
      have := Submodule.finrank_add_eq_of_isCompl hLW; omega
    obtain ⟨β', hβ'⟩ := ih W hdimW T₂
    refine ⟨Fin.cons μ₀ β', fun m hm => ?_⟩
    have hconj : ∀ m : ℕ, T ^ m = e.symm.conj (f ^ m) := by
      intro m
      induction m with
      | zero =>
        change (1 : Module.End K (L × W)) = e.symm.conj 1
        ext ⟨x, y⟩ <;> simp [LinearEquiv.conj_apply]
      | succ s ihs =>
        rw [pow_succ', pow_succ', ihs, Module.End.mul_eq_comp, Module.End.mul_eq_comp]
        exact (LinearEquiv.conj_comp e.symm (f ^ s) f).symm
    have htr_conj : LinearMap.trace K V (f ^ m) = LinearMap.trace K (L × W) (T ^ m) := by
      rw [hconj m, LinearMap.trace_conj']
    have htr_split : LinearMap.trace K (L × W) (T ^ m) =
        LinearMap.trace K L (fst.comp ((T ^ m).comp inl)) +
        LinearMap.trace K W (snd.comp ((T ^ m).comp inr)) := by
      conv_lhs => rw [hdecomp (T ^ m)]
      rw [map_add, LinearMap.trace_comp_comm' (fst.comp (T ^ m)) inl,
        LinearMap.trace_comp_comm' (snd.comp (T ^ m)) inr, LinearMap.comp_assoc,
        LinearMap.comp_assoc]
    rw [htr_conj, htr_split, (hpow_blocks m).2.1, (hpow_blocks m).2.2, hβ' m hm, hT₁_eq,
      smul_pow, one_pow, map_smul, Module.End.one_eq_id, LinearMap.trace_id, hdimL, smul_eq_mul,
      Nat.cast_one, mul_one, Fin.sum_univ_succ]
    simp

private lemma exists_matrix_eigenvalues_trace_pow {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ}
    (M₀ : Matrix (Fin n) (Fin n) K) :
    ∃ β : Fin n → K, ∀ m : ℕ, 1 ≤ m → Matrix.trace (M₀ ^ m) = ∑ r : Fin n, (β r) ^ m := by
  obtain ⟨β, hβ⟩ := exists_end_eigenvalues_trace_pow n (Fin n → K)
    (Module.finrank_fin_fun K) (Matrix.toLin' M₀)
  refine ⟨β, fun m hm => by rw [← Matrix.trace_toLin'_eq, Matrix.toLin'_pow]; exact hβ m hm⟩

def Represents (s : ℕ → ℂ) (p m : ℕ) [Fact p.Prime] : Prop :=
  ∃ l ≤ m, ∃ A : Matrix (Fin l) (Fin l) ℂ_[p],
    ∀ n, 0 < n → s n = emb p (Matrix.trace (A^n))

theorem Represents.traces {s : ℕ → ℂ} {m : ℕ} (h : Represents s p m) :
    Sign.Traces s m := by
  obtain ⟨l,hl,A,hA⟩ := h
  obtain ⟨z,hz⟩ := exists_matrix_eigenvalues_trace_pow A
  refine ⟨l,hl,(fun i => emb p (z i)),?_⟩
  intro n hn
  rw [hA n hn,hz n hn,map_sum]
  exact sum_congr rfl fun i _ => map_pow _ _ _

end TgfqtLongProof.Crystalline
end

noncomputable section
open Finset
open scoped Classical
namespace TgfqtLongProof.EvalSum

variable {p : ℕ} [Fact p.Prime]

open Dwork Filter Topology
variable {I J A : Type} {w : I → PosReal} {w' : J → PosReal}

abbrev Maps (p : ℕ) [Fact p.Prime] {I J : Type} (w : I → PosReal) (v : J → PosReal) :=
  WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J v

theorem closed_nuc {f : A → Maps p w w'} {s : Maps p w w'} {l : Filter A} [l.NeBot]
    (hs : Tendsto f l (𝓝 s)) (h : ∀ a, IsNuclear (f a)) :
    IsNuclear s := by
  rw [IsNuclear,Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨a,ha⟩ := (Metric.tendsto_nhds.mp hs ε hε).exists
  rw [dist_comm,dist_eq_norm] at ha
  have ht := (Metric.tendsto_nhds.mp (h a) ε hε)
  filter_upwards [ht] with i hi
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (rowSup_nonneg _ _)] at hi ⊢
  calc
    rowSup s i = rowSup (s-f a + f a) i := by rw [sub_add_cancel]
    _ ≤ _ := rowSup_add_le _ _ _
    _ < ε := max_lt ((rowSup_le_iff (norm_nonneg _)).mpr
      (fun j => weighted_matrixEntry_le_norm (s - f a) i j) |>.trans_lt ha) hi

theorem sum_nuc {f : A → Maps p w w'} (h : ∀ i, IsNuclear (f i)) (s : Finset A) :
    IsNuclear (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact IsNuclear.zero
  | @insert a s ha ih => rw [sum_insert ha]; exact (h a).add ih

theorem tsum_nuc {f : A → Maps p w w'} (h : ∀ i, IsNuclear (f i)) (hf : Summable f) :
    IsNuclear (∑' i, f i) :=
  closed_nuc hf.hasSum (sum_nuc h)

theorem trace_sum {f : A → Maps p w w} (h : ∀ i, IsNuclear (f i)) (s : Finset A) :
    nuclearTrace (∑ i ∈ s, f i) = ∑ i ∈ s, nuclearTrace (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [nuclearTrace_zero]
  | @insert a s ha ih => rw [sum_insert ha,sum_insert ha,nuclearTrace_add (h a) (sum_nuc h s),ih]

theorem trace_hasSum {f : A → Maps p w w} {s : Maps p w w}
    (h : ∀ i, IsNuclear (f i)) (hf : HasSum f s) :
    HasSum (fun i => nuclearTrace (f i)) (nuclearTrace s) := by
  have hs : IsNuclear s := closed_nuc hf (sum_nuc h)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [Metric.tendsto_nhds.mp hf ε he] with u hu
  rw [← trace_sum h,dist_eq_norm,← nuclearTrace_sub (sum_nuc h _) hs]
  rw [dist_eq_norm] at hu
  exact (norm_nuclearTrace_le _).trans_lt hu

theorem on_basis {f g : Maps p w w'} (h : ∀ i,
    f (WeightedC0.single i 1) = g (WeightedC0.single i 1)) : f = g := by
  ext1 x
  have hx (i) : WeightedC0.single (w:=w) i (x i) = x i • WeightedC0.single i 1 := by
    apply WeightedC0.ext
    intro j
    by_cases hj : j=i <;> simp [hj]
  have hf := f.hasSum (WeightedC0.hasSum_single x)
  have hg := g.hasSum (WeightedC0.hasSum_single x)
  simp only [hx,map_smul,h] at hf hg
  exact hf.unique hg

theorem extend_basis (T : I → WeightedC0 p J w') {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ i, ‖T i‖ ≤ C * (w i).1) (i : I) :
    WeightedC0.mkCLM T C hc h (WeightedC0.single i 1) = T i := by
  change ∑' j, (WeightedC0.single (w:=w) i (1:ℂ_[p])) j • T j = _
  rw [tsum_eq_single i]
  · simp
  · intro j hj
    simp [hj]

end TgfqtLongProof.EvalSum
end

noncomputable section
open Finset
open scoped Classical
namespace TgfqtLongProof.EvalSum

variable {p : ℕ} [Fact p.Prime]

open Dwork Filter Topology
variable {I J A : Type} {w : I → PosReal} {w' : J → PosReal}

variable [Fintype I] {Q R : ℕ}

abbrev Index (I : Type) := I → ℕ

def total (u : Index I) := ∑ i, u i

theorem total_add (u v : Index I) : total (u+v) = total u + total v := by
  simp only [total,Pi.add_apply,sum_add_distrib]

theorem total_nsmul (a : ℕ) (u : Index I) : total (a • u) = a * total u := by
  simp only [total,Pi.smul_apply,smul_eq_mul,mul_sum]

theorem part_le (u : Index I) (i : I) : u i ≤ total u :=
  single_le_sum (f:=u) (fun _ _ => Nat.zero_le _) (mem_univ _)

theorem total_tendsto (I : Type) [Fintype I] :
    Tendsto (total (I:=I)) cofinite atTop := by
  let : DecidableEq I := Classical.decEq _
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [(Set.finite_Iic (fun _ : I => b)).compl_mem_cofinite] with u hu
  exact le_of_not_gt fun h => hu (show u ≤ fun _ => b from fun i => (part_le u i).trans h.le)

structure Radius where
  r : ℝ
  hi : 1 < r

theorem Radius.pos (r : Radius) : 0 < r.r := zero_lt_one.trans r.hi

def rad (p : ℕ) (r : Radius) (u : Index I) : PosReal := ⟨r.r^(p*total u),pow_pos r.pos _⟩
abbrev TSeries (p : ℕ) [Fact p.Prime] (I : Type) [Fintype I] (r : Radius) :=
  WeightedC0 p (Index I) (rad p r)
abbrev Op (p : ℕ) [Fact p.Prime] (I : Type) [Fintype I] (r : Radius) :=
  TSeries p I r →L[ℂ_[p]] TSeries p I r

variable (r : Radius) (s m u v : Index I)

def basic (p : ℕ) [Fact p.Prime] (r : Radius) (u : Index I) : TSeries p I r :=
  WeightedC0.single u 1

theorem norm_basic : ‖basic p r u‖ = (rad p r u).1 := by
  simp [basic, WeightedC0.norm_single]

def column (p : ℕ) [Fact p.Prime] (r : Radius) (Q : ℕ) (s m u : Index I) : TSeries p I r :=
  if h : ∃ v, u+m = Q • v + s then basic p r h.choose else 0

omit [Fintype I] in
theorem leq_unique (hq : 0 < Q) {u v : Index I} (he : Q • u = Q • v) : u = v := by
  funext i
  exact Nat.eq_of_mul_eq_mul_left hq (by simpa using congrFun he i)

theorem column_apply (hq : 0 < Q) :
    column p r Q s m u v = if u+m = Q • v + s then 1 else 0 := by
  rw [column]
  split
  next h =>
    have hv := h.choose_spec
    rw [basic,WeightedC0.single_apply]
    have hiff : v = h.choose ↔ u+m = Q • v + s :=
      ⟨fun e => by rw [e];exact hv, fun e => leq_unique hq (add_right_cancel (e.symm.trans hv))⟩
    simp only [hiff]
  next h => rw [ite_eq_right (fun hv => h ⟨v,hv⟩)]; rfl

theorem column_est {L : ℕ} (hq : p ≤ Q) (hc : p * total m ≤ Q * L) :
    ‖column p r Q s m u‖ ≤ r.r^L * (rad p r u).1 := by
  rw [column]
  split
  next he =>
    rw [norm_basic]
    have hh := congrArg total he.choose_spec
    simp only [total_add,total_nsmul] at hh
    change r.r^(p * total _) ≤ r.r^L * r.r^(p * total u)
    rw [← pow_add]
    apply pow_le_pow_right₀ r.hi.le
    have hq0 := (Fact.out : p.Prime).pos.trans_le hq
    apply Nat.le_of_mul_le_mul_left _ hq0
    have h1 : Q * total he.choose ≤ total u + total m := by omega
    calc
      Q * (p * total he.choose) = p * (Q * total he.choose) := mul_left_comm ..
      _ ≤ p * (total u + total m) := Nat.mul_le_mul_left _ h1
      _ ≤ Q * (L + p * total u) := by
        have h2 : p * total u ≤ Q * (p * total u) :=
          Nat.le_mul_of_pos_left _ hq0
        rw [mul_add, mul_add Q]
        omega
  next => rw [norm_zero];exact mul_nonneg (pow_nonneg r.pos.le _) (rad p r u).2.le

end TgfqtLongProof.EvalSum
end

noncomputable section
open Finset
open scoped Classical
namespace TgfqtLongProof.EvalSum

variable {p : ℕ} [Fact p.Prime]

open Dwork Filter Topology
variable {I J A : Type} {w : I → PosReal} {w' : J → PosReal}

variable [Fintype I] {Q R : ℕ}

variable (r : Radius) (s m u v : Index I)

def drop (hq : p ≤ Q) : Op p I r :=
  WeightedC0.mkCLM (column p r Q s m) (r.r ^ total m) (pow_nonneg r.pos.le _)
    (column_est r s m · hq (Nat.mul_le_mul_right _ hq))

theorem drop_basic (hq : p ≤ Q) :
    drop r s m hq (basic p r u) = column p r Q s m u := extend_basis _ _ _ _

theorem drop_eq (hq : p ≤ Q) (he : u + m = Q • v + s) :
    drop r s m hq (basic p r u) = basic p r v := by
  have hq0 := (Fact.out : p.Prime).pos.trans_le hq
  rw [drop_basic, column,dite_eq_left (show ∃ v, u+m = Q • v + s from ⟨_,he⟩)]
  have hp : ∃ v, u+m = Q • v + s := ⟨_,he⟩
  exact congrArg (basic p r) (leq_unique hq0 (add_right_cancel (hp.choose_spec.symm.trans he)))

theorem drop_zero (hq : p ≤ Q) (he : ¬∃ v, u+m = Q • v + s) :
    drop r s m hq (basic p r u) = 0 := by rw [drop_basic,column,dite_eq_right he]

theorem drop_entry (hq : p ≤ Q) :
    matrixEntry (drop r s m hq) v u = if u+m = Q • v + s then 1 else 0 := by
  change drop r s m hq (basic p r u) v = _
  rw [drop_basic,column_apply _ _ _ _ _ ((Fact.out : p.Prime).pos.trans_le hq)]

theorem drop_norm (hq : p ≤ Q) {L : ℕ} (hc : p * total m ≤ Q * L) :
    ‖drop r s m hq‖ ≤ r.r^L := by
  have hn := pow_nonneg r.pos.le L
  have h := fun u => column_est r s m u hq hc
  have he : drop r s m hq = WeightedC0.mkCLM _ _ hn h := by
    apply on_basis
    intro x
    exact (drop_basic r s m x hq).trans (extend_basis _ _ _ _).symm
  rw [he]
  exact WeightedC0.norm_mkCLM_le _ _ _ _

theorem drop_nuclear (hq : p ≤ Q) : IsNuclear (drop r s m hq) := by
  let d := r.r ^ p
  have hd : 1 < d := one_lt_pow₀ r.hi (Fact.out : p.Prime).ne_zero
  have hd0 := zero_lt_one.trans hd
  refine IsNuclear.of_tendsto_row_bound (b:=fun v => d^(total m) / d^(total v))
    (fun _ => by positivity) ?_ ?_
  · intro i j
    rw [drop_entry]
    split
    next he =>
      have hh := congrArg total he
      simp only [total_add,total_nsmul] at hh
      have hq2 := Nat.mul_le_mul_right (total i) ((Fact.out : p.Prime).two_le.trans hq)
      rw [norm_one,one_mul]
      have huw (v : Index I) : (rad p r v).1 = d^(total v) := pow_mul r.r p (total v)
      rw [huw,huw,div_le_div_iff₀ (by positivity) (by positivity),← pow_add,← pow_add]
      exact pow_le_pow_right₀ hd.le (by omega)
    next =>
      rw [norm_zero,zero_mul]
      positivity
  · have ho : Tendsto (fun n : ℕ => d⁻¹ ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hd)
    simpa only [Function.comp_def,inv_pow,← div_eq_mul_inv,mul_zero]
      using (ho.comp (total_tendsto I)).const_mul (d^(total m))

omit [Fintype I] in
theorem cut_digit (hs : ∀ i, s i < Q) {n t : Index I}
    (he : u+(m+Q • n) = (Q*R) • v + (s + Q • t)) :
    ∃ z : Index I, u+m = Q • z + s := by
  refine ⟨fun i => (u i+m i)/Q,?_⟩
  funext i
  have hh := congrFun he i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hh ⊢
  rw [← add_assoc,mul_assoc,add_left_comm,← mul_add] at hh
  have hp := congrArg (fun w => w % Q) hh
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hs i)] at hp
  rw [← hp,Nat.div_add_mod]

omit [Fintype I] in
theorem next_digit (hq : 0 < Q) {n t z : Index I} (h : u+m = Q • z + s)
    (he : u+(m+Q • n) = (Q*R) • v + (s + Q • t)) :
    z+n = R • v + t := by
  rw [← add_assoc,h,mul_smul,add_right_comm,add_left_comm (Q • R • v), add_comm _ s] at he
  apply leq_unique (Q:=Q) hq
  rw [smul_add, smul_add]
  exact add_left_cancel he

theorem drop_mul (hq : p ≤ Q) (hr : p ≤ R) (hqr : p ≤ Q*R)
    (hs : ∀ i, s i < Q) (n t : Index I) :
    (drop r t n hr).comp (drop r s m hq) = drop r (s+Q • t) (m+Q • n) hqr := by
  apply on_basis
  intro x
  rw [ContinuousLinearMap.comp_apply]
  by_cases h : ∃ z, x+m = Q • z + s
  · obtain ⟨z,hz⟩ := h
    rw [show WeightedC0.single (w:=rad p r) x (1:ℂ_[p]) = basic p r x from rfl,
      drop_eq _ _ _ _ _ hq hz]
    by_cases k : ∃ y, z+n = R • y + t
    · obtain ⟨y,hy⟩ := k
      rw [drop_eq _ _ _ _ _ hr hy]
      symm
      apply drop_eq
      rw [← add_assoc,hz,add_right_comm,← smul_add,hy,smul_add,mul_smul]
      ac_rfl
    rw [drop_zero _ _ _ _ hr k]
    symm
    apply drop_zero
    rintro ⟨y,hy⟩
    exact k ⟨y,next_digit s m x y ((Fact.out : p.Prime).pos.trans_le hq) hz hy⟩
  rw [show WeightedC0.single (w:=rad p r) x (1:ℂ_[p]) = basic p r x from rfl,
    drop_zero _ _ _ _ hq h, map_zero]
  symm
  apply drop_zero
  rintro ⟨y,hy⟩
  exact h (cut_digit s m x y hs hy)

def fixed (Q s m : ℕ) := ∃ x : ℕ, m = (Q-1)*x+s

omit [Fintype I] in
theorem diag_iff (hq : 0 < Q) :
    u+m = Q • u+s ↔ m = (Q-1) • u+s := by
  conv_lhs =>
    rhs
    rw [show Q = 1+(Q-1) by omega,add_smul,one_smul,add_assoc]
  exact add_right_inj _

theorem drop_trace (hq : p ≤ Q) :
    nuclearTrace (drop r s m hq) =
      ∏ i, if fixed Q (s i) (m i) then (1:ℂ_[p]) else 0 := by
  have hq2 := (Fact.out : p.Prime).two_le.trans hq
  rw [nuclearTrace,prod_boole]
  simp_rw [drop_entry,diag_iff _ _ _ (by omega : 0 < Q)]
  split
  next h =>
    choose x hx using fun i => h i (mem_univ i)
    have he : m = (Q-1) • x + s := funext fun i => by simpa using hx i
    rw [tsum_eq_single x,ite_eq_left he]
    intro u hu
    exact ite_eq_right (fun he' => hu (leq_unique (by omega : 0 < Q-1)
      (add_right_cancel (he'.symm.trans he))))
  next h =>
    have hzero (u : Index I) : m ≠ (Q-1) • u + s := fun he =>
      h (fun i _ => ⟨u i, by simpa using congrFun he i⟩)
    simp only [hzero, ↓reduceIte,tsum_zero]

end TgfqtLongProof.EvalSum
end

noncomputable section
open Finset
open scoped Classical
namespace TgfqtLongProof.EvalSum

variable {p : ℕ} [Fact p.Prime]

open Dwork Filter Topology
variable {I J A : Type} {w : I → PosReal} {w' : J → PosReal}

variable [Fintype I] {Q R : ℕ}

variable (T S : Finset I)

def digit (Q : ℕ) (T S : Finset I) : Index I :=
  fun i => if i ∈ T then (Q-1)/2 else if i ∈ S then Q-1 else 0

omit [Fintype I] in
theorem digit_lt (hq : 0 < Q) (i : I) : digit Q T S i < Q := by
  unfold digit
  split_ifs <;> omega

omit [Fintype I] in
theorem digit_mul (hQ : Odd Q) (hR : Odd R) :
    digit (Q*R) T S = digit Q T S + Q • digit R T S := by
  funext i
  obtain ⟨u,rfl⟩ := hQ
  obtain ⟨v,rfl⟩ := hR
  simp only [digit,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have hs : (2*u+1)*(2*v+1) = 2*(u+(2*u+1)*v)+1 := by ring
  rw [hs]
  simp only [Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  split_ifs <;> ring

def scan (Q : ℕ) (t : Prop) [Decidable t] (m : ℕ) : ℂ_[p] :=
  let a := if t then (Q-1)/2 else Q-1
  let b := if t then (Q-1)/2 else 0
  (-1 : ℂ_[p]) * (if fixed Q a m then 1 else 0)
    + Q * (if fixed Q b m then 1 else 0)

def factor (Q : ℕ) (S : Finset I) : ℂ_[p] :=
  (-1:ℂ_[p])^S.card * (Q:ℂ_[p])^(Fintype.card I - S.card)

theorem super (r : Radius) (hq : p ≤ Q) (m : Index I) :
    (∑ S : Finset I, factor Q S * nuclearTrace (drop r (digit Q T S) m hq)) =
      ∏ i, scan (p:=p) Q (i ∈ T) (m i) := by
  unfold scan
  rw [Fintype.prod_add]
  refine sum_congr rfl fun S _ => ?_
  rw [drop_trace, factor, ← prod_mul_prod_compl S, prod_mul_distrib, prod_mul_distrib,
      prod_const, prod_const, card_compl]
  rw [mul_mul_mul_comm]
  congr 2
  · refine prod_congr rfl fun i hi => ?_
    simp [digit,hi]
  · refine prod_congr rfl fun i hi => ?_
    simp [digit,mem_compl.mp hi]

theorem scan_torus (Q m : ℕ) :
    scan (p:=p) Q True m =
      if fixed Q ((Q-1)/2) m then (Q:ℂ_[p])-1 else 0 := by
  simp [scan]
  split <;> ring

theorem scan_affine (hq : 1 < Q) (m : ℕ) :
    scan (p:=p) Q False m =
      if m = 0 then (Q:ℂ_[p]) else if Q-1 ∣ m then (Q:ℂ_[p])-1 else 0 := by
  have h0 : fixed Q 0 m ↔ Q-1 ∣ m := by simp [fixed,dvd_def]
  have h1 : fixed Q (Q-1) m ↔ m ≠ 0 ∧ Q-1 ∣ m := by
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨by omega, dvd_add (dvd_mul_right ..) (dvd_refl _)⟩
    · rintro ⟨hne,u,rfl⟩
      cases u with
      | zero => simp at hne
      | succ u => exact ⟨u,Nat.mul_succ ..⟩
  simp only [scan, ite_false,h0,h1]
  by_cases h : m = 0
  · simp [h]
  by_cases hh : Q-1 ∣ m <;> simp [h,hh]
  ring

end TgfqtLongProof.EvalSum
end

noncomputable section
open Finset
open scoped Classical
namespace TgfqtLongProof.EvalSum

variable {p : ℕ} [Fact p.Prime]

open Dwork Filter Topology
variable {I J A : Type} {w : I → PosReal} {w' : J → PosReal}

variable {L : Type} [Field L] [Fintype L] [DecidableEq L]
    (u : L →*₀ ℂ_[p]) (hu : Function.Injective u)

include hu

theorem unit_sum {m : ℕ} (h : ¬(Fintype.card L - 1 ∣ m)) :
    (∑ x : L, u x ^ m) = 0 := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α:=Lˣ)
  rw [Nat.card_eq_fintype_card,Fintype.card_units] at hg
  have hn : u g ^ m ≠ 1 := by
    intro he
    rw [← map_pow,← map_one u] at he
    have hx : g^m=1 := Units.ext (by rw [Units.val_pow_eq_pow_val];exact hu he)
    exact h (hg ▸ orderOf_dvd_of_pow_eq_one hx)
  have hm : u g ^ m * (∑ x : L, u x ^ m) = ∑ x : L, u x ^ m := by
    rw [mul_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft₀ (g:L) g.ne_zero) _ _ (fun x => by
      simp only [Equiv.mulLeft₀_apply,map_mul,mul_pow])
  exact (mul_eq_zero.mp (by rw [sub_mul,hm,one_mul,sub_self] :
    (u g ^ m - 1) * (∑ x : L, u x ^ m) = 0)).resolve_left (sub_ne_zero.mpr hn)

theorem geo_sum (m : ℕ) : (∑ x : L, u x ^ m) =
    if m=0 then (Fintype.card L:ℂ_[p])
      else if Fintype.card L-1 ∣ m then (Fintype.card L:ℂ_[p])-1 else 0 := by
  split
  next h => simp [h]
  next h =>
    split
    next hh =>
      have he {x : L} (hx : x ≠ 0) : u x ^ m = 1 := by
        obtain ⟨a,hma⟩ := hh
        rw [hma,← map_pow,pow_mul,FiniteField.pow_card_sub_one_eq_one x hx,one_pow,map_one]
      rw [← sum_erase_add univ _ (mem_univ (0:L)),map_zero,zero_pow h,add_zero]
      rw [sum_congr rfl (g:=fun _ => (1:ℂ_[p])) (fun x hx => he (mem_erase.mp hx).1)]
      rw [sum_const,card_erase_of_mem (mem_univ _),card_univ,nsmul_eq_mul,
        Nat.cast_sub Fintype.card_pos,Nat.cast_one,mul_one]
    next hh => exact unit_sum u hu hh

theorem lift_chi (ho : Odd (Fintype.card L)) (x : L) :
    u x ^ (Fintype.card L/2) = (quadraticChar L x:ℂ_[p]) := by
  rw [← map_pow,← quadraticChar_eq_pow_of_char_ne_two' (charNotTwo ho)]
  by_cases h : x=0
  · simp [h]
  rw [quadraticChar_eq_pow_of_char_ne_two (charNotTwo ho) h]
  split
  · simp
  · simp only [Int.cast_neg,Int.cast_one]
    have he : u (-1) ^ 2 = 1 := by rw [← map_pow,neg_one_sq,map_one]
    exact (sq_eq_one_iff.mp he).resolve_left (fun heq => by
      have ht : (-1:L) = 1 := hu (heq.trans (map_one u).symm)
      have hh : (2:L) = 0 := one_add_one_eq_two.symm.trans
        ((congrArg (fun b : L => b+1) ht.symm).trans (neg_add_cancel _))
      have h2 := (CharP.cast_eq_zero_iff L (ringChar L) 2).mp hh
      exact charNotTwo ho ((Nat.prime_dvd_prime_iff_eq (CharP.char_is_prime L (ringChar L)) Nat.prime_two).mp h2))

end TgfqtLongProof.EvalSum
end

noncomputable section
open Finset
open scoped Classical
namespace TgfqtLongProof.EvalSum

variable {p : ℕ} [Fact p.Prime]

open Dwork Filter Topology
variable {I J A : Type} {w : I → PosReal} {w' : J → PosReal}

variable {L : Type} [Field L] [Fintype L] [DecidableEq L]
    (u : L →*₀ ℂ_[p]) (hu : Function.Injective u)

theorem half_equiv {Q m : ℕ} (hq : 1 < Q) (ho : Odd Q) :
    Q - 1 ∣ Q/2 + m ↔ fixed Q ((Q-1)/2) m := by
  obtain ⟨u,hu⟩ := ho
  constructor
  · rintro ⟨x,hx⟩
    cases x with
    | zero => rw [mul_zero] at hx;omega
    | succ n =>
      rw [Nat.mul_succ] at hx
      exact ⟨n, by omega⟩
  · rintro ⟨n,h⟩
    exact ⟨n+1,by rw [Nat.mul_succ];omega⟩

def sign (t : Prop) [Decidable t] (x : L) : ℂ_[p] :=
  if t then (quadraticChar L x:ℂ_[p]) else 1

include hu
theorem power_sum (ho : Odd (Fintype.card L)) (t : Prop) [Decidable t] (m : ℕ) :
    (∑ x : L, sign (p:=p) t x * u x^m) = scan (Fintype.card L) t m := by
  have hq := Fintype.one_lt_card (α:=L)
  by_cases ht : t
  · simp only [sign,ht,ite_true,← lift_chi u hu ho,← pow_add]
    rw [geo_sum u hu,ite_eq_right (by omega : Fintype.card L/2+m ≠ 0)]
    simp only [scan_torus,half_equiv hq ho]
  · simp only [sign,ht,ite_false,one_mul]
    rw [geo_sum u hu,scan_affine hq]

theorem mixed_monomial (ho : Odd (Fintype.card L)) {I : Type} [Fintype I] (T : Finset I)
    (m : Index I) :
    (∑ x : I → L, (∏ i, sign (p:=p) (i ∈ T) (x i)) * ∏ i, u (x i) ^ m i) =
      ∏ i, scan (Fintype.card L) (i ∈ T) (m i) := by
  simp_rw [← prod_mul_distrib, ← power_sum u hu ho]
  rw [Fintype.prod_sum (κ:=fun _ => L)]

end TgfqtLongProof.EvalSum
end

section

open Finset
open scoped Classical
noncomputable section
namespace TgfqtLongProof.EvalSum

variable {p : ℕ} [Fact p.Prime]

open Dwork Filter Topology
variable {I J A : Type} {w : I → PosReal} {w' : J → PosReal}

variable [Fintype I] {Q R : ℕ}

variable {r : Radius}

structure Expansion (p : ℕ) [Fact p.Prime] (I : Type) (r : Radius) where
  J : Type
  m : J → Index I
  a : J → ℂ_[p]
  c : J → ℕ
  decay : Summable (fun j => ‖a j‖ * r.r ^ c j)

def mon (u : Index I) (x : I → ℂ_[p]) := ∏ i, (x i)^(u i)
def ClosedPoint (x : I → ℂ_[p]) := ∀ i, ‖x i‖ ≤ 1

theorem mon_bound {x : I → ℂ_[p]} (hx : ClosedPoint x) (u : Index I) : ‖mon u x‖ ≤ 1 := by
  rw [mon,norm_prod]
  exact prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hx _)

namespace Expansion
variable (e f : Expansion p I r)

def fits (Q : ℕ) := ∀ j, p * total (e.m j) ≤ Q * e.c j

def eval (x : I → ℂ_[p]) := ∑' j, e.a j * mon (e.m j) x
def elem (s : Index I) (hq : p ≤ Q) (j : e.J) : Op p I r := e.a j • drop r s (e.m j) hq
def act (s : Index I) (hq : p ≤ Q) : Op p I r := ∑' j, e.elem s hq j

theorem op_sum (s : Index I) (hq : p ≤ Q) (he : e.fits Q) :
    Summable (e.elem s hq) := by
  apply Summable.of_norm_bounded e.decay
  intro j
  rw [elem,norm_smul]
  exact mul_le_mul_of_nonneg_left (drop_norm _ _ _ hq (he j)) (norm_nonneg _)

theorem eval_sum {x : I → ℂ_[p]} (hx : ClosedPoint x) :
    Summable (fun j => e.a j * mon (e.m j) x) := by
  apply Summable.of_norm_bounded e.decay
  intro j
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ((mon_bound hx _).trans (one_le_pow₀ r.hi.le)) (norm_nonneg _)

theorem elem_nuc (s : Index I) (hq : p ≤ Q) (j : e.J) : IsNuclear (e.elem s hq j) :=
  (drop_nuclear r s _ hq).smul _

theorem act_nuc (s : Index I) (hq : p ≤ Q) (he : e.fits Q) : IsNuclear (e.act s hq) :=
  tsum_nuc (e.elem_nuc s hq) (e.op_sum s hq he)

def joint (B : ℕ) : Expansion p I r where
  J := e.J × f.J
  m x := e.m x.1 + B • f.m x.2
  a x := e.a x.1 * f.a x.2
  c x := e.c x.1 + f.c x.2
  decay := by
    apply (e.decay.mul_of_nonneg f.decay
      (fun _ => mul_nonneg (norm_nonneg _) (pow_nonneg r.pos.le _))
      (fun _ => mul_nonneg (norm_nonneg _) (pow_nonneg r.pos.le _))).congr
    intro x
    rw [pow_add,norm_mul]
    ring

theorem joint_fits (he : e.fits Q) (hf : f.fits Q) : (e.joint f 1).fits Q := by
  intro j
  simp only [joint, one_smul,total_add,mul_add]
  exact Nat.add_le_add (he _) (hf _)

theorem join_steps (he : e.fits Q) (hf : f.fits R) (hr : 0 < R) :
    (e.joint f Q).fits (Q*R) := by
  intro j
  simp only [joint,total_add,total_nsmul,mul_add,mul_assoc]
  apply Nat.add_le_add
  · exact (he j.1).trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hr))
  · rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ (hf _)

theorem smul_aux {U V : Type} {f : U → ℂ_[p]} {g : V → ℂ_[p]} (hf : Summable f) (hg : Summable g) :
    (∑' i, f i) * ∑' j, g j = ∑' x : U × V, f x.1 * g x.2 :=
  by
    obtain ⟨m,hm⟩ := hf.tendsto_cofinite_zero.norm.bddAbove_range_of_cofinite
    obtain ⟨n,hn⟩ := hg.tendsto_cofinite_zero.norm.bddAbove_range_of_cofinite
    exact hf.tsum_mul_tsum hg (summable_prod_mul hf hg (M:=max 0 (max m n)) (le_max_left ..)
      (fun x => (hm ⟨x,rfl⟩).trans (le_max_of_le_right (le_max_left ..)))
      (fun y => (hn ⟨y,rfl⟩).trans (le_max_of_le_right (le_max_right ..))))

theorem joint_eval (B : ℕ) {x : I → ℂ_[p]} (hx : ClosedPoint x) :
    (e.joint f B).eval x = e.eval x * f.eval (fun i => x i ^ B) := by
  have hxB : ClosedPoint (fun i => x i ^ B) := by
    intro i
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hx i)
  refine Eq.trans ?_ (smul_aux (e.eval_sum hx) (f.eval_sum hxB)).symm
  unfold eval
  refine tsum_congr fun j => ?_
  simp only [joint,mon,Pi.add_apply,Pi.smul_apply,smul_eq_mul,pow_add,pow_mul,prod_mul_distrib]
  ring

end Expansion
end TgfqtLongProof.EvalSum

end

end

section

open Finset
open scoped Classical
noncomputable section
namespace TgfqtLongProof.EvalSum

variable {p : ℕ} [Fact p.Prime]

open Dwork Filter Topology
variable {I J A : Type} {w : I → PosReal} {w' : J → PosReal}

variable [Fintype I] {Q R : ℕ}

variable {r : Radius}

def Room (p : ℕ) [Fact p.Prime] (r : Radius) (D : ℕ) :=
  ‖dworkGamma p‖ * r.r ^ D < 1

theorem room_exists (p : ℕ) [Fact p.Prime] (D : ℕ) : ∃ r, Room p r D := by
  have h : ContinuousAt (fun x : ℝ => ‖dworkGamma p‖ * x ^ D) 1 := by fun_prop
  have he : ∀ᶠ x : ℝ in 𝓝[>] 1, ‖dworkGamma p‖ * x ^ D < 1 :=
    (h.eventually_lt continuousAt_const
      (by simpa using (norm_dworkGamma_lt_one (p:=p)))).filter_mono nhdsWithin_le_nhds
  obtain ⟨x,hx,hr⟩ := (he.and (show ∀ᶠ x : ℝ in 𝓝[>] 1, 1 < x from self_mem_nhdsWithin)).exists
  exact ⟨⟨x,hr⟩,hx⟩

namespace Expansion

def one (p : ℕ) [Fact p.Prime] (I : Type) (r : Radius) : Expansion p I r where
  J := Unit
  a _ := 1
  c _ := 0
  m _ := 0
  decay := (hasSum_fintype _).summable

theorem one_fits : (one p I r).fits Q := by
  intro i
  simp [one,total]

theorem one_eval (x : I → ℂ_[p]) : (one p I r).eval x = 1 := by
  simp [one,eval,mon,tsum_fintype]

variable {D : ℕ}

def theta (h : Room p r D) (c : ℂ_[p]) (hc : ‖c‖ ≤ 1) (m : Index I) : Expansion p I r where
  J := ℕ
  a j := (artinHasseCoeff p j:ℂ_[p]) * (dworkGamma p * c)^j
  c j := D*j
  m j := j • m
  decay := by
    apply Summable.of_nonneg_of_le
      (fun _ => mul_nonneg (norm_nonneg _) (pow_nonneg r.pos.le _)) _
      (summable_geometric_of_lt_one (mul_nonneg (norm_nonneg _) (pow_nonneg r.pos.le _)) h)
    intro j
    rw [norm_mul,norm_pow,norm_mul,mul_pow _ (r.r ^ D), pow_mul]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg (pow_nonneg r.pos.le _) _)
    exact (mul_le_of_le_one_left (by positivity) (norm_artinHasseCoeff_le_one _)).trans
      (pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right (norm_nonneg _) hc) _)

theorem theta_fits (h : Room p r D) (c : ℂ_[p]) (hc : ‖c‖ ≤ 1) (m : Index I)
    (hm : p * total m ≤ Q * D) : (theta h c hc m).fits Q := by
  intro j
  change ℕ at j
  change p*total (j • m) ≤ Q * (D*j)
  rw [total_nsmul]
  rw [mul_left_comm,← mul_assoc Q,mul_comm _ j]
  exact Nat.mul_le_mul_left _ hm

theorem theta_eval (h : Room p r D) (c : ℂ_[p]) (hc : ‖c‖ ≤ 1) (m : Index I)
    (x : I → ℂ_[p]) : (theta h c hc m).eval x = dworkTheta p (c * mon m x) := by
  rw [eval,dworkTheta_def]
  refine tsum_congr fun j => ?_
  change ℕ at j
  have hy : mon (j • m) x = (mon m x)^j := by
    rw [mon,mon,← prod_pow]
    refine prod_congr rfl fun i _ => ?_
    change x i ^ ((j:ℕ) • m i) = _
    rw [smul_eq_mul,mul_comm, pow_mul]
  change ((artinHasseCoeff p j:ℂ_[p]) * (dworkGamma p * c) ^ j) * mon (j • m) x = _
  rw [hy,← mul_assoc (dworkGamma p),mul_pow _ (mon m x),mul_assoc]

end Expansion
end TgfqtLongProof.EvalSum

end

end

noncomputable section
open Finset
open scoped Classical
namespace TgfqtLongProof.EvalSum

variable {p : ℕ} [Fact p.Prime]

open Dwork Filter Topology
variable {I J A : Type} {w : I → PosReal} {w' : J → PosReal}

variable [Fintype I] {Q R : ℕ}

variable {r : Radius}

namespace Expansion

theorem product_exists (s : Finset J) (g : J → (I → ℂ_[p]) → ℂ_[p])
    (h : ∀ i ∈ s, ∃ e : Expansion p I r, e.fits Q ∧ ∀ x, ClosedPoint x → e.eval x = g i x) :
    ∃ e : Expansion p I r, e.fits Q ∧ ∀ x, ClosedPoint x → e.eval x = ∏ i ∈ s, g i x := by
  induction s using Finset.induction_on with
  | empty => exact ⟨one ..,one_fits,fun x _ => by rw [prod_empty,one_eval]⟩
  | @insert i s hi ih =>
    obtain ⟨e,he,he'⟩ := h i (mem_insert_self ..)
    obtain ⟨f,hf,hf'⟩ := ih (fun j hj => h j (mem_insert_of_mem hj))
    refine ⟨e.joint f 1, e.joint_fits f he hf,fun x hx => ?_⟩
    rw [joint_eval e f _ hx, prod_insert hi,he' x hx]
    simp only [pow_one,hf' x hx]

theorem mon_dilate (x : I → ℂ_[p]) (m : Index I) (q : ℕ) :
    mon (q • m) x = (mon m x) ^ q := by
  rw [mon,mon,← prod_pow]
  refine prod_congr rfl fun i _ => ?_
  change x i ^ (q • m i) = _
  rw [smul_eq_mul,mul_comm,pow_mul]

theorem mon_pow (x : I → ℂ_[p]) (m : Index I) (q : ℕ) :
    mon m (fun i => x i^q) = (mon m x)^q := by
  rw [← mon_dilate]
  simp only [mon,Pi.smul_apply,smul_eq_mul,pow_mul]

variable {D d : ℕ}

def split (p d : ℕ) [Fact p.Prime] (c : ℂ_[p]) := ∏ j ∈ range d, dworkTheta p (c ^ p^j)

theorem split_exists (h : Room p r D) (c : ℂ_[p]) (hc : ‖c‖ ≤ 1) (m : Index I)
    (hm : total m ≤ D) (d : ℕ) :
    ∃ e : Expansion p I r, e.fits (p^d) ∧ ∀ x, ClosedPoint x →
      e.eval x = split p d (c * mon m x) := by
  refine product_exists (range d) (fun j x => dworkTheta p ((c * mon m x) ^ p^j)) ?_
  intro j hj
  have hj' : j+1 ≤ d := mem_range.mp hj
  have hb : ‖c^p^j‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hc
  refine ⟨theta h _ hb (p^j • m), theta_fits h _ hb _ ?_,?_⟩
  · rw [total_nsmul,← mul_assoc,← pow_succ']
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (Fact.out : p.Prime).pos hj') hm
  · intro x hx
    rw [theta_eval,mon_dilate,mul_pow]

variable [Fintype J]

def realizes (e : Expansion p I r) (d : ℕ) (a : J → ℂ_[p]) (W : J → Index I) : Prop :=
  e.fits (p^d) ∧ ∀ x, ClosedPoint x → e.eval x = ∏ j, split p d (a j * mon (W j) x)

theorem realizes_exists (h : Room p r D) (d : ℕ) (a : J → ℂ_[p]) (W : J → Index I)
    (ha : ∀ j, ‖a j‖ ≤ 1) (hw : ∀ j, total (W j) ≤ D) :
    ∃ e : Expansion p I r, e.realizes d a W :=
  product_exists univ (fun j x => split p d (a j * mon (W j) x)) fun j _ =>
    split_exists h _ (ha j) _ (hw j) _

theorem split_plus (d n : ℕ) (c : ℂ_[p]) :
    split p (n+d) c = split p n c * split p d (c^(p^n)) := by
  rw [split,split,split,prod_range_add]
  simp only [pow_add,pow_mul]

variable {a : J → ℂ_[p]} {W : J → Index I}

theorem realizes.next {e f : Expansion p I r} {n : ℕ} (he : e.realizes (d*n) a W)
    (hf : f.realizes d a W) (ha : ∀ j, a j^(p^(d*n)) = a j) :
    (e.joint f (p^(d*n))).realizes (d*(n+1)) a W := by
  rw [Nat.mul_succ]
  constructor
  · rw [pow_add]
    exact join_steps e f he.1 hf.1 (pow_pos (Fact.out : p.Prime).pos _)
  intro x hx
  have hx' : ClosedPoint (fun i => x i ^ p^(d*n)) := fun i => by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hx _)
  rw [joint_eval e f _ hx,he.2 x hx,hf.2 _ hx',← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [split_plus,mul_pow,ha,mon_pow]

end Expansion
end TgfqtLongProof.EvalSum
end

noncomputable section
open Finset
open scoped Classical
namespace TgfqtLongProof.EvalSum

variable {p : ℕ} [Fact p.Prime]

open Dwork Filter Topology
variable {I J A : Type} {w : I → PosReal} {w' : J → PosReal}

variable [Fintype I] {Q R : ℕ}

variable {r : Radius}

namespace Expansion
variable (e f : Expansion p I r)

theorem combine_elem (T S : Finset I) (hQ : Odd Q) (hR : Odd R)
    (hq : p ≤ Q) (hr : p ≤ R) (hqr : p ≤ Q*R) (i : e.J) (j : f.J) :
    (e.joint f Q).elem (digit (Q*R) T S) hqr (i,j) =
      f.elem (digit R T S) hr j * e.elem (digit Q T S) hq i := by
  simp only [elem,joint]
  rw [ContinuousLinearMap.mul_def,ContinuousLinearMap.smul_comp,ContinuousLinearMap.comp_smul,
    drop_mul _ _ _ hq hr hqr (digit_lt _ _ ((Fact.out : p.Prime).pos.trans_le hq)),
    digit_mul _ _ hQ hR,smul_smul, mul_comm (f.a j)]

theorem combine_act (T S : Finset I) (hQ : Odd Q) (hR : Odd R)
    (hq : p ≤ Q) (hr : p ≤ R) (hqr : p ≤ Q*R) (he : e.fits Q) (hf : f.fits R) :
    (e.joint f Q).act (digit (Q*R) T S) hqr =
      f.act (digit R T S) hr * e.act (digit Q T S) hq := by
  let H (z : e.J × f.J) := (e.joint f Q).elem (digit (Q*R) T S) hqr z
  have hh : Summable H := (e.joint f Q).op_sum _ hqr (e.join_steps f he hf
    ((Fact.out : p.Prime).pos.trans_le hr))
  rw [act,act,act]
  refine hh.tsum_prod.trans ?_
  unfold H
  simp_rw [combine_elem e f T S hQ hR hq hr hqr, (f.op_sum _ hr hf).tsum_mul_right]
  exact (e.op_sum _ hq he).tsum_mul_left _

variable (T : Finset I) {L : Type} [Field L] [Fintype L] [DecidableEq L] (u : L →*₀ ℂ_[p])
    (hu : Function.Injective u)

def trace (hq : p ≤ Q) : ℂ_[p] :=
  ∑ S : Finset I, factor Q S * nuclearTrace (e.act (digit Q T S) hq)

def weightedEval : ℂ_[p] :=
  ∑ x : I → L, (∏ i, sign (p:=p) (i ∈ T) (x i)) * e.eval (fun i => u (x i))

theorem trace_decomp (hq : p ≤ Q) (he : e.fits Q) :
    e.trace T hq = ∑' j, e.a j * ∏ i, scan (p:=p) Q (i ∈ T) (e.m j i) := by
  have hh : ∀ S ∈ (univ:Finset (Finset I)),
      HasSum (fun j => factor Q S * nuclearTrace (e.elem (digit Q T S) hq j))
        (factor Q S * nuclearTrace (e.act (digit Q T S) hq)) :=
    fun S _ => (trace_hasSum (e.elem_nuc _ _) (e.op_sum _ _ he).hasSum).mul_left _
  rw [trace,← (hasSum_sum hh).tsum_eq]
  refine tsum_congr fun j => ?_
  rw [← super T r hq, mul_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [elem,nuclearTrace_smul,mul_left_comm]

include hu in
theorem eval_decomp (ho : Odd (Fintype.card L)) (hx : ∀ x, ‖u x‖ ≤ 1) :
    e.weightedEval T u = ∑' j,
      e.a j * ∏ i, scan (p:=p) (Fintype.card L) (i ∈ T) (e.m j i) := by
  have hh : ∀ x ∈ (univ:Finset (I → L)),
      HasSum (fun j => (∏ i, sign (p:=p) (i ∈ T) (x i)) *
        (e.a j * mon (e.m j) (fun i => u (x i))))
        ((∏ i, sign (p:=p) (i ∈ T) (x i)) * e.eval (fun i => u (x i))) :=
    fun x _ => (e.eval_sum (x:=fun i => u (x i)) (fun i => hx _)).hasSum.mul_left _
  rw [weightedEval,← (hasSum_sum hh).tsum_eq]
  refine tsum_congr fun j => ?_
  rw [← mixed_monomial u hu ho T (e.m j),mul_sum]
  exact sum_congr rfl fun x _ => mul_left_comm ..

include hu in
theorem evaluation (ho : Odd (Fintype.card L)) (hx : ∀ x, ‖u x‖ ≤ 1)
    (hc : Fintype.card L = Q) (hq : p ≤ Q) (he : e.fits Q) :
    e.weightedEval T u = e.trace T hq := by
  rw [e.eval_decomp T u hu ho hx,e.trace_decomp T hq he,hc]

end Expansion
end TgfqtLongProof.EvalSum
end

noncomputable section
open Finset
open scoped Classical
namespace TgfqtLongProof.EvalSum

variable {p : ℕ} [Fact p.Prime]

open Dwork Filter Topology
variable {I J A : Type} {w : I → PosReal} {w' : J → PosReal}

variable [Fintype I] {Q R : ℕ}

variable {r : Radius}

variable {d n : ℕ} [Fintype J]

theorem p_le (p : ℕ) [Fact p.Prime] {d : ℕ} (hd : 0 < d) : p ≤ p^d :=
  Nat.le_self_pow hd.ne' _

namespace Expansion

variable {e : Expansion p I r} {a : J → ℂ_[p]} {W : J → Index I}

def operator (e : Expansion p I r) (hd : 0 < d) (T S : Finset I) : Op p I r :=
  e.act (digit (p^d) T S) (p_le p hd)

theorem realizes.iterate (he : e.realizes d a W) (hp : Odd p)
    (ha : ∀ j n, 0 < n → a j^(p^(d*n)) = a j) (hd : 0 < d) (hn : 0 < n) :
    ∃ f : Expansion p I r, f.realizes (d*n) a W ∧
      ∀ T S, f.operator (Nat.mul_pos hd hn) T S = (e.operator hd T S)^n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with h|h
    · subst n
      exact ⟨e,by simpa,fun T S => by simp [operator]⟩
    obtain ⟨f,hf,hf'⟩ := ih h
    refine ⟨_,hf.next he (fun j => ha j n h),?_⟩
    intro T S
    rw [pow_succ',← hf' T S]
    let hqr := (p_le p (Nat.mul_pos hd h)).trans
      (Nat.le_mul_of_pos_right _ (pow_pos (Fact.out : p.Prime).pos d))
    have H := f.combine_act e T S (hp.pow (n:=d*n)) (hp.pow (n:=d))
      (p_le p (Nat.mul_pos hd h)) (p_le p hd) hqr hf.1 he.1
    refine Eq.trans ?_ H
    unfold operator
    congr 1 <;> rw [Nat.mul_succ,pow_add]

end Expansion

abbrev FF (p d n : ℕ) [Fact p.Prime] := ↥(FqSubfield p d n)

def lift (p d n : ℕ) [Fact p.Prime] : FF p d n →*₀ ℂ_[p] where
  toFun x := teichLift p x.1
  map_zero' := teichLift_zero
  map_one' := teichLift_one
  map_mul' x y := teichLift_mul x.1 y.1

theorem lift_inj : Function.Injective (lift p d n) :=
  fun _ _ he => Subtype.ext (teichLift_injective he)

theorem lift_bound (x : FF p d n) : ‖lift p d n x‖ ≤ 1 := norm_teichLift_le_one _

theorem fixed_base (hd : 0 < d) (hn : 0 < n) (x : FF p d 1) :
    (lift p d 1 x)^(p^(d*n)) = lift p d 1 x :=
  teichLift_pow_eq_self (Nat.mul_pos hd hn)
    ((mem_fqSubfield_of_pos hd hn).mp (fqSubfieldIncl p d n x).property)

def add (p d n : ℕ) [Fact p.Prime] : AddChar (FF p d n) ℂ_[p] :=
  canonicalAddChar p d n (dworkTheta p 1) dworkTheta_one_pow_p

theorem add_sum (φ : AddChar (FF p d n) ℂ_[p]) (a : J → FF p d n) :
    φ (∑ j, a j) = ∏ j, φ (a j) := by
  suffices ∀ s : Finset J, φ (∑ j ∈ s, a j) = ∏ j ∈ s, φ (a j) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih => rw [sum_insert hj,prod_insert hj,AddChar.map_add_eq_mul,ih]

def poly (a : J → FF p d 1) (W : J → Index I) (x : I → FF p d n) : FF p d n :=
  ∑ j, fqSubfieldIncl p d n (a j) * ∏ i, (x i)^(W j i)

def twisted (a : J → FF p d 1) (W : J → Index I) (T : Finset I) (n : ℕ) : ℂ_[p] :=
  ∑ x : I → FF p d n, (∏ i, sign (p:=p) (i ∈ T) (x i)) * add p d n (poly a W x)

theorem split_eval (a : J → FF p d 1) (W : J → Index I) (T : Finset I)
    (hd : 0 < d) (hn : 0 < n) {f : Expansion p I r}
    (h : f.realizes (d*n) (fun j => lift p d 1 (a j)) W) :
    f.weightedEval T (lift p d n) = twisted a W T n := by
  refine sum_congr rfl fun x _ => ?_
  rw [h.2 _ (fun i => lift_bound _),poly,add_sum]
  congr 1
  refine prod_congr rfl fun j _ => ?_
  let y := fqSubfieldIncl p d n (a j) * ∏ i, x i ^ W j i
  have he : lift p d n y = lift p d 1 (a j) * mon (W j) (fun i => lift p d n (x i)) := by
    unfold y
    rw [map_mul,map_prod]
    simp only [map_pow]
    rfl
  rw [← he]
  exact prod_dworkTheta_teichLift_eq_canonicalAddChar hd hn y

end TgfqtLongProof.EvalSum
end

noncomputable section
open Finset
open scoped Classical
namespace TgfqtLongProof.EvalSum

variable {p : ℕ} [Fact p.Prime]

open Dwork Filter Topology
variable {I J A : Type} {w : I → PosReal} {w' : J → PosReal}

variable [Fintype I] {Q R : ℕ}

variable {r : Radius}

variable {d n : ℕ} [Fintype J]

variable (a : J → FF p d 1) (W : J → Index I) (T : Finset I)
    {e : Expansion p I r}

def frobTrace (e : Expansion p I r) (hd : 0 < d) (T : Finset I) (n : ℕ) : ℂ_[p] :=
  ∑ S : Finset I, factor (p^(d*n)) S * nuclearTrace (e.operator hd T S ^ n)

theorem trace_formula (ho : Odd p) (hd : 0 < d)
    (he : e.realizes d (fun j => lift p d 1 (a j)) W) (hn : 0 < n) :
    twisted a W T n = frobTrace e hd T n := by
  obtain ⟨f,hf,hact⟩ := he.iterate ho (fun j t ht => fixed_base hd ht _) hd hn
  have hq := card_fqSubfield p d n hd hn
  have hOdd : Odd (Fintype.card (FF p d n)) := by rw [hq];exact ho.pow
  rw [← split_eval a W T hd hn hf,
    f.evaluation T (lift p d n) lift_inj hOdd lift_bound hq (p_le p (Nat.mul_pos hd hn)) hf.1]
  refine sum_congr rfl fun S _ => ?_
  rw [← hact T S]
  rfl

theorem get_expansion (a : J → FF p d 1) (W : J → Index I) :
    ∃ (r : Radius) (e : Expansion p I r), e.realizes d (fun j => lift p d 1 (a j)) W := by
  obtain ⟨r,hr⟩ := room_exists p (∑ j, total (W j))
  exact ⟨r,Expansion.realizes_exists hr _ _ _ (fun _ => lift_bound _)
    (fun j => single_le_sum (f:=fun j => total (W j)) (fun _ _ => Nat.zero_le _) (mem_univ j))⟩

end TgfqtLongProof.EvalSum
end

noncomputable section
open Finset
open scoped Classical
namespace TgfqtLongProof.EvalSum

variable {p : ℕ} [Fact p.Prime]

open Dwork Filter Topology
variable {I J A : Type} {w : I → PosReal} {w' : J → PosReal}

namespace Reduction

abbrev bands (b : ℕ) (_ : Fin b) := PosReal.one
variable {b n : ℕ}

def toMat (u : Maps p (bands b) (bands b)) : Matrix (Fin b) (Fin b) ℂ_[p] :=
  fun i j => matrixEntry u i j

theorem finite_trace (u : Maps p (bands b) (bands b)) :
    nuclearTrace u = Matrix.trace (toMat u) := by
  rw [nuclearTrace_def,tsum_fintype]
  rfl

theorem toMat_mul (u v : Maps p (bands b) (bands b)) :
    toMat (u*v) = toMat u * toMat v := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [toMat,ContinuousLinearMap.mul_def, matrixEntry_comp,tsum_fintype]

end Reduction
end TgfqtLongProof.EvalSum
end

noncomputable section
open Finset
open scoped Classical
namespace TgfqtLongProof.EvalSum

variable {p : ℕ} [Fact p.Prime]

open Dwork Filter Topology
variable {I J A : Type} {w : I → PosReal} {w' : J → PosReal}

variable [Fintype I] {Q R : ℕ}

variable {r : Radius}

variable {d n : ℕ} [Fintype J]

open Crystalline
namespace Reduction

variable (hd : 0 < d) (T : Finset I) (e : Expansion p I r)

def L (S : Finset I) : Op p I r :=
  ((p:ℂ_[p]) ^ (d * (Fintype.card I - S.card))) • e.operator hd T S

theorem frob_sum (n : ℕ) :
    frobTrace e hd T n = ∑ S : Finset I,
      (-1:ℂ_[p])^S.card * nuclearTrace ((L hd T e S)^n) := by
  refine sum_congr rfl fun S _ => ?_
  rw [L, smul_pow,nuclearTrace_smul,factor,Nat.cast_pow,← pow_mul,← pow_mul]
  ring_nf

end Reduction
end TgfqtLongProof.EvalSum
end

noncomputable section
open Finset
open scoped Classical
namespace TgfqtLongProof.EvalSum

variable {p : ℕ} [Fact p.Prime]

open Dwork Filter Topology
variable {I J A : Type} {w : I → PosReal} {w' : J → PosReal}

variable [Fintype I] {Q R : ℕ}

namespace Action

variable (p) (r : Radius) (i : I) (m u : Index I)

theorem raise_bound (u : Index I) :
    ‖basic p r (u+m)‖ ≤ (rad p r m).1 * (rad p r u).1 := by
  rw [norm_basic]
  simp only [rad,total_add,mul_add,pow_add]
  exact le_of_eq (mul_comm _ _)

def mov : Op p I r := WeightedC0.mkCLM (fun u => basic p r (u+m)) _
  (rad p r m).2.le (raise_bound p r m)

theorem mov_basic : mov p r m (basic p r u) = basic p r (u+m) := extend_basis _ _ _ _

theorem mov_norm : ‖mov p r m‖ ≤ r.r^(p * total m) :=
  WeightedC0.norm_mkCLM_le _ _ _ _

theorem euler_bound (u : Index I) :
    ‖(u i : ℂ_[p]) • basic p r u‖ ≤ 1 * (rad p r u).1 := by
  rw [norm_smul,norm_basic]
  exact mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_natCast_le_one ..) (rad p r u).2.le

def E : Op p I r := WeightedC0.mkCLM (fun u => (u i : ℂ_[p]) • basic p r u) _
  zero_le_one (euler_bound p r i)

theorem E_basic : E p r i (basic p r u) = (u i : ℂ_[p]) • basic p r u := extend_basis _ _ _ _

theorem mov_add : mov p r (u+m) = mov p r u * mov p r m := by
  apply on_basis
  intro x
  change mov p r (u+m) (basic p r x) = mov p r u (mov p r m (basic p r x))
  rw [mov_basic,mov_basic,mov_basic,add_assoc,add_comm u]

theorem mov_comm : Commute (mov p r m) (mov p r u) := by
  change _ * _ = _ * _
  rw [← mov_add,← mov_add,add_comm]

theorem E_mov :
    E p r i * mov p r m = mov p r m * E p r i + (m i : ℂ_[p]) • mov p r m := by
  apply on_basis
  intro u
  change (E p r i * mov p r m) (basic p r u) = (_ : Op p I r) (basic p r u)
  simp only [mul_apply_eq_comp,add_apply,smul_apply,mov_basic,E_basic,map_smul,Pi.add_apply,Nat.cast_add,add_smul]

variable {p}
variable (s : Index I) (hq : p ≤ Q)
include hq
theorem drop_mov :
    drop r s m hq * mov p r u = drop r s (m+u) hq := by
  apply on_basis
  intro x
  change drop r s m hq (mov p r u (basic p r x)) = drop r s (m+u) hq (basic p r x)
  rw [mov_basic,drop_basic,drop_basic]
  unfold column
  simp only [add_assoc x u m, add_comm u m]

omit [Fintype I] hq in
theorem advance (hs : ∀ j, s j < Q) {z x : Index I}
    (h : x + (m + Q • u) = Q • z + s) : ∃ y, x + m = Q • y + s := by
  have hz : u ≤ z := by
    intro i
    have h1 := congrFun h i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at h1
    by_contra! h'
    have h2 := Nat.mul_le_mul_left Q (show z i+1 ≤ u i from h')
    rw [Nat.mul_succ] at h2
    have := hs i
    omega
  refine ⟨z-u,?_⟩
  apply add_right_cancel (b:= Q • u)
  rw [add_assoc x m,h,add_right_comm _ s,← smul_add,tsub_add_cancel_of_le hz]

theorem mov_drop (hs : ∀ j, s j < Q) :
    mov p r u * drop r s m hq = drop r s (m+Q • u) hq := by
  apply on_basis
  intro x
  change mov p r u (drop r s m hq (basic p r x)) = drop r s (m+Q • u) hq (basic p r x)
  by_cases hh : ∃ y, x+m = Q • y + s
  · obtain ⟨y,hy⟩ := hh
    rw [drop_eq _ _ _ _ _ hq hy,mov_basic]
    symm
    apply drop_eq
    rw [← add_assoc,hy,smul_add,add_right_comm]
  rw [drop_zero _ _ _ _ hq hh,map_zero]
  exact (drop_zero _ _ _ _ _ (fun ⟨z,hz⟩ => hh (advance _ _ _ hs hz))).symm

theorem E_drop :
    (Q:ℂ_[p]) • (E p r i * drop r s m hq) + (s i:ℂ_[p]) • drop r s m hq =
      drop r s m hq * E p r i + (m i:ℂ_[p]) • drop r s m hq := by
  apply on_basis
  intro u
  change (_ : Op p I r) (basic p r u) = (_ : Op p I r) (basic p r u)
  simp only [mul_apply_eq_comp,add_apply,smul_apply,E_basic,map_smul]
  by_cases hh : ∃ v, u+m = Q • v + s
  · obtain ⟨v,hv⟩ := hh
    have he := congrFun hv i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at he
    rw [drop_eq _ _ _ _ _ hq hv,E_basic,smul_smul,← add_smul,← add_smul,
      ← Nat.cast_mul,← Nat.cast_add,← Nat.cast_add,he]
  simp only [drop_zero _ _ _ _ _ hh,map_zero,smul_zero]

end Action
end TgfqtLongProof.EvalSum
end

noncomputable section
open Finset
open scoped Classical
namespace TgfqtLongProof.EvalSum

variable {p : ℕ} [Fact p.Prime]

open Dwork Filter Topology
variable {I J A : Type} {w : I → PosReal} {w' : J → PosReal}

variable [Fintype I] {Q R : ℕ}

namespace Action
variable (t : ℂ_[p])

def acoef (k : ℕ) : ℂ_[p] := (artinHasseCoeff p k:ℂ_[p]) * t^k

def hits (l k : ℕ) : ℂ_[p] :=
  if p^l ≤ k then t^(p^l) * acoef t (k-p^l) else 0

theorem norm_acoef (k : ℕ) : ‖acoef t k‖ ≤ ‖t‖^k := by
  rw [acoef,norm_mul,norm_pow]
  exact mul_le_of_le_one_left (by positivity) (norm_artinHasseCoeff_le_one k)

theorem hits_sum (k : ℕ) :
    (k:ℂ_[p]) * acoef t k = ∑ l ∈ range (k+1), hits t l k := by
  cases k with
  | zero =>
    have := (Fact.out : p.Prime).pos
    simp [hits]
  | succ k =>
    rw [acoef,artinHasseCoeff_succ (Fact.out : p.Prime).one_lt]
    push_cast
    rw [← mul_assoc,mul_div_cancel₀ _ (by exact_mod_cast (Nat.succ_ne_zero k)), sum_mul]
    refine sum_congr rfl fun l _ => ?_
    unfold hits acoef
    split
    next h =>
      rw [mul_left_comm,← pow_add,Nat.add_sub_of_le h]
    next => simp

variable {V : Type} [NormedAddCommGroup V] [CompleteSpace V] [NormedSpace ℂ_[p] V]
    (f : ℕ → V)

theorem hits_total (hs : Summable fun x : ℕ × ℕ =>
    (t^(p^x.1) * acoef t x.2) • f (x.2+p^x.1)) :
    ∑' k : ℕ, ((k:ℂ_[p]) * acoef t k) • f k =
      ∑' l, ∑' k, (t^(p^l) * acoef t k) • f (k+p^l) := by
  let g (x : ℕ × ℕ) := (x.1,x.2+p^x.1)
  have hg : Function.Injective g := by
    rintro ⟨a,b⟩ ⟨u,v⟩ h
    rcases Prod.mk.inj h with ⟨rfl,h⟩
    exact Prod.ext rfl (Nat.add_right_cancel h)
  let F := fun x : ℕ × ℕ => hits t x.1 x.2 • f x.2
  have hz (x) (hx : x ∉ Set.range g) : F x = 0 := by
    have h : ¬p^x.1 ≤ x.2 := fun hu =>
      hx ⟨(x.1,x.2-p^x.1),Prod.ext rfl (Nat.sub_add_cancel hu)⟩
    simp [F,hits,h]
  have he : F ∘ g = fun x : ℕ × ℕ => (t^(p^x.1) * acoef t x.2) • f (x.2+p^x.1) := by
    funext x
    simp [F,g,hits]
  have hh := (hg.summable_iff hz).mp (he.symm ▸ hs)
  rw [← hs.tsum_prod,← he,show ∑' i, (F ∘ g) i = ∑' i, F i from
    hg.tsum_eq (fun x hx => by by_contra hn;exact hx (hz x hn)),hh.tsum_prod]
  refine Eq.trans ?_ (Summable.tsum_comm (f:=fun l k => hits t l k • f k) hh)
  refine tsum_congr fun k => ?_
  rw [hits_sum,sum_smul]
  symm
  apply tsum_eq_sum
  intro l hl
  have hl' := Nat.lt_pow_self (n:=l) (Fact.out : p.Prime).one_lt
  simp only [mem_range] at hl
  simp [hits,show ¬p^l ≤ k by omega]

variable {t f}
variable {x C : ℝ} (hx : 0 ≤ x) (ht : ‖t‖ * x < 1)
    (hf : ∀ k, ‖f k‖ ≤ C * x^k)

include hx ht hf in
theorem ah_sum :
    Summable (fun k => acoef t k • f k) := by
  have he := summable_geometric_of_lt_one (mul_nonneg (norm_nonneg t) hx) ht
  refine Summable.of_norm_bounded (he.mul_left C) fun k => ?_
  rw [norm_smul,mul_pow,mul_left_comm C]
  exact mul_le_mul (norm_acoef t _) (hf k) (norm_nonneg _) (by positivity)

include hx ht hf in
theorem ah_two :
    Summable fun z : ℕ × ℕ =>
      (t^(p^z.1) * acoef t z.2) • f (z.2+p^z.1) := by
  let y := ‖t‖ * x
  have hy : 0 ≤ y := mul_nonneg (norm_nonneg _) hx
  have he := summable_geometric_of_lt_one hy ht
  have hd : Summable (fun l : ℕ => y^(p^l)) :=
    he.comp_injective (pow_right_strictMono₀ (Fact.out : p.Prime).one_lt).injective
  refine Summable.of_norm_bounded ((hd.mul_of_nonneg he
    (fun _ => pow_nonneg hy _) (fun _ => pow_nonneg hy _)).mul_left C) fun z => ?_
  rw [norm_smul,norm_mul,norm_pow]
  apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_left (norm_acoef t z.2)
    (pow_nonneg (norm_nonneg t) (p^z.1))) (hf _) (norm_nonneg _) (by positivity))
  rw [pow_add]
  unfold y
  rw [mul_pow,mul_pow]
  exact le_of_eq (by ring)

include hx ht hf in
theorem ah_moment :
    ∑' k : ℕ, ((k:ℂ_[p]) * acoef t k) • f k =
      ∑' l : ℕ, t^(p^l) • ∑' k, acoef t k • f (k+p^l) := by
  rw [hits_total t f (ah_two hx ht hf)]
  refine tsum_congr fun l => ?_
  have hq : ∀ k, ‖f (k+p^l)‖ ≤ C*x^(p^l)*x^k := by
    intro k
    refine (hf _).trans_eq ?_
    rw [pow_add]
    ring
  rw [← (ah_sum (f:=fun k => f (k+p^l)) hx ht hq).tsum_const_smul]
  simp only [smul_smul]

end Action
end TgfqtLongProof.EvalSum
end

noncomputable section
open Finset
open scoped Classical
namespace TgfqtLongProof.EvalSum

variable {p : ℕ} [Fact p.Prime]

open Dwork Filter Topology
variable {I J A : Type} {w : I → PosReal} {w' : J → PosReal}

variable [Fintype I] {Q R : ℕ}

variable {r : Radius}

namespace Expansion
variable (e f : Expansion p I r)

open TgfqtLongProof.EvalSum.Action
variable (s : Index I) (hq : p ≤ Q)

theorem move_act (he : e.fits Q) (hs : ∀ j, s j < Q) (m : Index I) :
    mov p r m * e.act s hq = e.act s hq * mov p r (Q • m) := by
  rw [act,← (e.op_sum s hq he).tsum_mul_left,← (e.op_sum s hq he).tsum_mul_right]
  refine tsum_congr fun j => ?_
  rw [elem,smul_mul_assoc,mul_smul_comm,mov_drop _ _ _ _ hq hs,drop_mov]

def cost := ∑' j, ‖e.a j‖ * r.r^e.c j

theorem act_bound (he : e.fits Q) (m : Index I) {D : ℕ} (hm : p * total m ≤ Q * D) :
    ‖e.act s hq * mov p r m‖ ≤ e.cost * r.r^D := by
  rw [act,← (e.op_sum s hq he).tsum_mul_right,cost,← e.decay.tsum_mul_right]
  apply tsum_of_norm_bounded (e.decay.mul_right _).hasSum
  intro j
  rw [elem,smul_mul_assoc,drop_mov,norm_smul,mul_assoc,← pow_add]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply drop_norm
  rw [total_add,mul_add,mul_add]
  exact Nat.add_le_add (he _) hm

theorem bound_powers (he : e.fits p) (m : Index I) (k : ℕ) :
    ‖e.act s (le_refl p) * mov p r (k • m)‖ ≤ e.cost * (r.r^(total m))^k := by
  rw [← pow_mul]
  apply act_bound e s _ he
  rw [total_nsmul,mul_comm k]

theorem attach (he : e.fits Q) (hf : f.fits Q) :
    (f.joint e 1).act s hq =
      ∑' j, f.a j • (e.act s hq * mov p r (f.m j)) := by
  let H (x : f.J × e.J) := (f.joint e 1).elem s hq x
  have hh : Summable H := (f.joint e 1).op_sum s hq (f.joint_fits e hf he)
  refine hh.tsum_prod.trans ?_
  refine tsum_congr fun j => ?_
  rw [act,← (e.op_sum s hq he).tsum_mul_right,
    ← ((e.op_sum s hq he).mul_right _).tsum_const_smul]
  refine tsum_congr fun k => ?_
  simp only [H,elem,joint,one_smul,smul_mul_assoc,drop_mov,smul_smul,add_comm (f.m j)]

theorem one_act :
    (one p I r).act s hq = drop r s 0 hq := by
  simp [act,elem,one,tsum_fintype]

end Expansion
end TgfqtLongProof.EvalSum
end

noncomputable section
open Finset
open scoped Classical
namespace TgfqtLongProof.EvalSum

variable {p : ℕ} [Fact p.Prime]

open Dwork Filter Topology
variable {I J A : Type} {w : I → PosReal} {w' : J → PosReal}

variable [Fintype I] {Q R : ℕ}

namespace Action

variable {r : Radius} {D : ℕ}

def maxDist (p : ℕ) : ℝ := (p:ℝ)^(((p:ℝ)-1)/(p:ℝ))

theorem high (p : ℕ) [Fact p.Prime] : 1 < maxDist p := by
  have hp : (1:ℝ) < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  exact Real.one_lt_rpow hp (div_pos (by linarith) (by linarith))

theorem raise_no (p : ℕ) [Fact p.Prime] (k : ℕ) :
    k + 2 ≤ (2:ℝ) * (p:ℝ)^k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hp : (2:ℝ) ≤ (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
    push_cast
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left hp (pow_nonneg (Nat.cast_nonneg (α:=ℝ) p) k)]

theorem tail_rate (k : ℕ) :
    ‖dworkACoeff p (k+1)‖ * (maxDist p)^(p^(k+1)) ≤ ‖dworkGamma p‖ := by
  have hp : (1:ℝ) < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have h0 : 0 < (p:ℝ) := by linarith
  have hm : 0 < (p:ℝ)-1 := by linarith
  apply le_trans (mul_le_mul_of_nonneg_right (norm_dworkACoeff_le _) (by
    exact pow_nonneg (zero_lt_one.trans (high p)).le _))
  rw [norm_dworkGamma,maxDist,← Real.rpow_mul_natCast h0.le,← Real.rpow_add h0]
  apply Real.rpow_le_rpow_of_exponent_le hp.le
  push_cast
  have h1 : (1:ℝ) ≤ (p:ℝ)^k := one_le_pow₀ hp.le
  have hf : ((k:ℝ)+1+1) - (p:ℝ)^(k+1+1) / ((p:ℝ)-1) +
      (((p:ℝ)-1)/p) * (p:ℝ)^(k+1) =
      ((k:ℝ)+2) - 2*(p:ℝ)^k - (p:ℝ)^k/((p:ℝ)-1) := by
    rw [pow_succ,pow_succ]
    field_simp
    ring
  rw [hf]
  rw [neg_div]
  linarith [raise_no p k,div_le_div_of_nonneg_right h1 hm.le]

theorem eta_bound (k : ℕ) : ‖dworkEtaCoeff p k‖ ≤ ‖dworkACoeff p k‖ := by
  rw [dworkEtaCoeff,norm_mul,norm_pow]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
    (IsUltrametricDist.norm_natCast_le_one ..))

theorem big_rate (p : ℕ) [Fact p.Prime] :
    ‖dworkGamma p‖^p * maxDist p < 1 := by
  have hp : (1:ℝ) < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have h0 : 0 < (p:ℝ) := by linarith
  rw [norm_dworkGamma,maxDist,← Real.rpow_mul_natCast h0.le,← Real.rpow_add h0]
  apply Real.rpow_lt_one_of_one_lt_of_neg hp
  have h1 : 0 < (p:ℝ)-1 := by linarith
  field_simp
  linarith

def good (p : ℕ) (r : Radius) (D : ℕ) : Prop := r.r^(p*D) < maxDist p

theorem good.room (h : good p r D) : Room p r D := by
  by_contra hn
  have hx : 1 ≤ ‖dworkGamma p‖ * r.r ^ D := le_of_not_gt hn
  have hy := one_le_pow₀ (n:=p) hx
  rw [mul_pow,← pow_mul,mul_comm D p] at hy
  exact (big_rate p).not_ge (hy.trans (mul_le_mul_of_nonneg_left
    (le_of_lt h) (pow_nonneg (norm_nonneg _) _)))

theorem good.room_mul (h : good p r D) {a : ℂ_[p]} (ha : ‖a‖ ≤ 1) :
    ‖dworkGamma p * a‖ * r.r ^ D < 1 := by
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _) ha)
    (pow_nonneg r.pos.le _)).trans_lt h.room

variable {x : ℝ} (hx : 0 < x) (hh : x < maxDist p)
include hx hh

theorem tail_geom (k : ℕ) :
    ‖dworkACoeff p (k+1)‖ * x ^ (p^(k+1)) ≤
    ‖dworkGamma p‖ * (x/maxDist p)^(k+1) := by
  have h0 := zero_lt_one.trans (high p)
  calc
    _ = (‖dworkACoeff p (k+1)‖ * maxDist p ^ (p^(k+1))) *
        (x/maxDist p)^(p^(k+1)) := by
          rw [mul_assoc,← mul_pow, mul_div_cancel₀ _ h0.ne']
    _ ≤ _ := mul_le_mul (tail_rate k)
      (pow_le_pow_of_le_one (by positivity) (div_lt_one h0 |>.mpr hh).le
        (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le)
      (by positivity) (norm_nonneg _)

theorem tail_sum :
    Summable fun k : ℕ => ‖dworkACoeff p k‖ * x ^ (p^k) := by
  have h0 := zero_lt_one.trans (high p)
  have hg := summable_geometric_of_lt_one (by positivity : 0 ≤ x/maxDist p)
    ((div_lt_one h0).mpr hh)
  rw [← summable_nat_add_iff 1]
  exact Summable.of_nonneg_of_le (fun _ => by positivity) (tail_geom hx hh)
    ((summable_nat_add_iff 1 |>.mpr hg).mul_left _)

end Action
end TgfqtLongProof.EvalSum
end

noncomputable section
open Finset
open scoped Classical
namespace TgfqtLongProof.EvalSum

variable {p : ℕ} [Fact p.Prime]

open Dwork Filter Topology
variable {I J A : Type} {w : I → PosReal} {w' : J → PosReal}

variable [Fintype I] {Q R : ℕ}

namespace Action

variable {r : Radius} {D : ℕ}

variable (r) (a : ℂ_[p]) (m : Index I)

def tailOp (c : ℕ → ℂ_[p]) (k : ℕ) : Op p I r :=
  (c k * a^(p^k)) • mov p r ((p^k) • m)
def eta : Op p I r :=
  ∑' k, tailOp r a m (dworkEtaCoeff p) k

variable {r a m}

theorem tail_norm {c : ℕ → ℂ_[p]} (k : ℕ) (ha : ‖a‖ ≤ 1) :
    ‖tailOp r a m c k‖ ≤ ‖c k‖ * (r.r^(p * total m))^(p^k) := by
  rw [tailOp,norm_smul,norm_mul,norm_pow]
  refine mul_le_mul (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ha))
    (le_trans (mov_norm ..) ?_) (norm_nonneg _) (norm_nonneg _)
  rw [total_nsmul,← pow_mul,mul_assoc,mul_comm (p^k)]

theorem eta_sum (ha : ‖a‖ ≤ 1) (h : good p r (total m)) :
    Summable (tailOp r a m (dworkEtaCoeff p)) := by
  refine Summable.of_norm_bounded (tail_sum (pow_pos r.pos _) h) fun k => ?_
  exact le_trans (tail_norm k ha) (mul_le_mul_of_nonneg_right (eta_bound k)
    (pow_nonneg (pow_nonneg r.pos.le _) _))

theorem eta_comm (ha : ‖a‖ ≤ 1) (h : good p r (total m)) (u : Index I) :
    Commute (eta r a m) (mov p r u) := by
  have hs := eta_sum ha h
  change _ * _ = _ * _
  rw [eta,← hs.tsum_mul_left,← hs.tsum_mul_right]
  refine tsum_congr fun k => ?_
  rw [tailOp,smul_mul_assoc,mul_smul_comm,(mov_comm ..).eq]

variable {F : Op p I r}

def Shrinks (p : ℕ) [Fact p.Prime] {I : Type} [Fintype I] {r : Radius} (F : Op p I r) :=
  ∀ m, mov p r m * F = F * mov p r (p • m)

theorem eta_first :
    F * tailOp r a m (dworkEtaCoeff p) 0 =
      (dworkGamma p * a) ^ (p^0) • (F * mov p r (p^0 • m)) := by
  simp only [tailOp,dworkEtaCoeff_zero,pow_zero,pow_one,mul_smul_comm]

theorem eta_next (hF : Shrinks p F) (k : ℕ) :
    F * tailOp r a m (dworkEtaCoeff p) (k+1) -
      (p:ℂ_[p]) • (tailOp r (a^p) m (dworkEtaCoeff p) k * F) =
      (dworkGamma p * a) ^ (p^(k+1)) • (F * mov p r (p^(k+1) • m)) := by
  simp only [tailOp,smul_mul_assoc,mul_smul_comm,smul_smul,← pow_succ',← pow_mul]
  rw [hF (p^k • m),← mul_smul,← pow_succ',← sub_smul,← mul_assoc,← sub_mul,dworkEtaCoeff_sub,mul_pow]

theorem eta_jump (hF : Shrinks p F) (ha : ‖a‖ ≤ 1) (h : good p r (total m)) :
    F * eta r a m - (p:ℂ_[p]) • (eta r (a^p) m * F) =
      ∑' l, (dworkGamma p * a)^(p^l) • (F * mov p r (p^l • m)) := by
  have hs := (eta_sum ha h).mul_left F
  have ha' : ‖a^p‖ ≤ 1 := by rw [norm_pow];exact pow_le_one₀ (norm_nonneg _) ha
  have hs' := (eta_sum ha' h).mul_right F
  let g := fun k => (dworkGamma p * a)^(p^k) • (F * mov p r (p^k • m))
  have hg : Summable (fun k => g (k+1)) :=
    (((summable_nat_add_iff 1).mpr hs).sub (hs'.const_smul (p:ℂ_[p]))).congr
      (fun k => eta_next hF k)
  rw [eta,eta,← (eta_sum ha h).tsum_mul_left,← (eta_sum ha' h).tsum_mul_right,
    ← hs'.tsum_const_smul,hs.tsum_eq_zero_add,add_sub_assoc,← Summable.tsum_sub
      ((summable_nat_add_iff 1).mpr hs) (hs'.const_smul _)]
  change _ = ∑' k, g k
  rw [((summable_nat_add_iff 1).mp hg).tsum_eq_zero_add]
  exact congrArg₂ _ eta_first (tsum_congr fun k => eta_next hF k)

end Action
end TgfqtLongProof.EvalSum
end

noncomputable section
open Finset
open scoped Classical
namespace TgfqtLongProof.EvalSum

variable {p : ℕ} [Fact p.Prime]

open Dwork Filter Topology
variable {I J A : Type} {w : I → PosReal} {w' : J → PosReal}

variable [Fintype I] {Q R : ℕ}

namespace Action

variable {r : Radius} {D : ℕ}

variable {a t : ℂ_[p]} {m : Index I} {F G L : Op p I r} {x : ℝ}

def addStep (F : Op p I r) (t : ℂ_[p]) (m : Index I) (k : ℕ) : Op p I r :=
  acoef t k • (F * mov p r (k • m))

def enlarged (F : Op p I r) (t : ℂ_[p]) (m : Index I) : Op p I r :=
  ∑' k, addStep F t m k

def raising (G : Op p I r) (i : I) :=
  ∀ m, G * mov p r m = mov p r m * G + (m i:ℂ_[p]) • mov p r m

variable {i : I} {C : ℝ}
theorem step_term (he : raising G i) (hf : (p:ℂ_[p]) • (L * F) = F * G) (k : ℕ) :
    (p:ℂ_[p]) • (L * addStep F t m k) - addStep F t m k * G =
      (m i:ℂ_[p]) • (((k:ℂ_[p]) * acoef t k) • (F * mov p r (k • m))) := by
  rw [addStep,mul_smul_comm,smul_mul_assoc,← mul_assoc,smul_comm,
    ← smul_mul_assoc,hf,mul_assoc F G,he,mul_add,mul_smul_comm,
    ← mul_assoc F _ G,smul_add,add_sub_cancel_left,smul_smul,smul_smul]
  simp only [Pi.smul_apply,smul_eq_mul,Nat.cast_mul]
  congr 1
  ring

theorem step_shift (F : Op p I r) (t : ℂ_[p]) (m : Index I)
    (hs : Summable (addStep F t m)) (l : ℕ) :
    enlarged F t m * mov p r (p^l • m) =
      ∑' k, acoef t k • (F * mov p r ((k+p^l) • m)) := by
  rw [enlarged,← hs.tsum_mul_right]
  refine tsum_congr fun k => ?_
  rw [addStep,smul_mul_assoc,mul_assoc,add_smul,mov_add]

theorem step_comm (he : raising G i) (hf : (p:ℂ_[p]) • (L * F) = F * G)
    (hf' : ∀ k : ℕ, ‖F * mov p r (k • m)‖ ≤ C * (r.r^(total m))^k)
    (ha : ‖a‖ ≤ 1) (h : good p r (total m))
    (hh : Shrinks p (enlarged F (dworkGamma p * a) m)) :
    (p:ℂ_[p]) • ((L + (m i:ℂ_[p]) • eta r (a^p) m) *
      enlarged F (dworkGamma p * a) m) =
      enlarged F (dworkGamma p * a) m * (G + (m i:ℂ_[p]) • eta r a m) := by
  let z := dworkGamma p * a
  let K (k : ℕ) := F * mov p r (k • m)
  have hx := pow_pos r.pos (total m)
  have ht := h.room_mul ha
  have hs : Summable (addStep F z m) := ah_sum (f:=K) hx.le ht hf'
  have hu : Summable (fun k : ℕ => ((k:ℂ_[p]) * acoef z k) • K k) := by
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one
      (mul_nonneg (norm_nonneg _) hx.le) ht).mul_left C) fun k => ?_
    rw [norm_smul,norm_mul,mul_pow,mul_left_comm C]
    exact mul_le_mul (le_trans (mul_le_of_le_one_left (norm_nonneg _)
      (IsUltrametricDist.norm_natCast_le_one ..)) (norm_acoef z _))
        (hf' k) (norm_nonneg _) (by positivity)
  have hw : (p:ℂ_[p]) • (L * enlarged F z m) - enlarged F z m * G =
      (m i:ℂ_[p]) • (enlarged F z m * eta r a m -
        (p:ℂ_[p]) • (eta r (a^p) m * enlarged F z m)) := by
    rw [eta_jump hh ha h]
    have heq : (∑' l : ℕ, z^(p^l) • (enlarged F z m * mov p r (p^l • m))) =
        ∑' k : ℕ, ((k:ℂ_[p]) * acoef z k) • K k := by
      rw [ah_moment (f:=K) hx.le ht hf']
      exact tsum_congr fun l => congrArg (fun v : Op p I r => z^(p^l) • v) (step_shift _ _ _ hs l)
    rw [heq,← hu.tsum_const_smul]
    rw [enlarged,← hs.tsum_mul_left,← hs.tsum_mul_right,
      ← (hs.mul_left L).tsum_const_smul,
      ← Summable.tsum_sub ((hs.mul_left L).const_smul _) (hs.mul_right G)]
    exact tsum_congr fun k => step_term he hf k
  rw [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,smul_add,smul_comm (p:ℂ_[p]) (m i:ℂ_[p])]
  rw [smul_sub] at hw
  exact (sub_eq_sub_iff_add_eq_add.mp hw).trans (add_comm _ _)

end Action
end TgfqtLongProof.EvalSum
end

noncomputable section
open Finset
open scoped Classical
namespace TgfqtLongProof.EvalSum

variable {p : ℕ} [Fact p.Prime]

open Dwork Filter Topology
variable {I J A : Type} {w : I → PosReal} {w' : J → PosReal}

variable [Fintype I] {Q R : ℕ}

namespace Action

variable {r : Radius} {D : ℕ}

variable (p) (r) (T : Finset I) (i : I)

def half (T : Finset I) (i : I) : ℂ_[p] :=
  if i ∈ T then 1/2 else 0

def shiftE : Op p I r := E p r i + half p T i • (1 : Op p I r)

variable {p r} {a : J → ℂ_[p]} {W : J → Index I}

def connection (r : Radius) (T : Finset I) (s : Finset J) (a : J → ℂ_[p])
    (W : J → Index I) (i : I) : Op p I r :=
  shiftE p r T i + ∑ j ∈ s, (W j i:ℂ_[p]) • eta r (a j) (W j)

theorem base_raise (p : ℕ) [Fact p.Prime] (r : Radius) (T : Finset I) (i : I) :
    raising (shiftE p r T i) i := by
  intro m
  rw [shiftE,add_mul,mul_add,E_mov,smul_mul_assoc,mul_smul_comm,one_mul,mul_one]
  abel

theorem conn_raise (s : Finset J)
    (ha : ∀ j ∈ s, ‖a j‖ ≤ 1) (hw : ∀ j ∈ s, good p r (total (W j))) :
    raising (connection r T s a W i) i := by
  intro m
  rw [connection,add_mul,mul_add,base_raise _ _ _ _ m,sum_mul,mul_sum,add_right_comm]
  congr 2
  exact sum_congr rfl fun j hj => by
    rw [smul_mul_assoc,mul_smul_comm,(eta_comm (ha j hj) (hw j hj) m).eq]

theorem base_comm (ho : Odd p) (r : Radius) :
    (p:ℂ_[p]) • (shiftE p r T i * drop r (digit p T ∅) 0 (le_refl p)) =
      drop r (digit p T ∅) 0 (le_refl p) * shiftE p r T i := by
  have hδ : (p:ℂ_[p]) * half p T i =
      ((digit p T ∅ i:ℕ):ℂ_[p]) + half p T i := by
    unfold half digit
    by_cases hi : i ∈ T
    · simp only [hi,ite_true]
      have h2 : 2 * ((p-1)/2) + 1 = p := by obtain ⟨k,hk⟩ := ho; omega
      have h2' : 2 * (((p-1)/2:ℕ):ℂ_[p]) + 1 = p := by exact_mod_cast h2
      linear_combination -h2'/2
    · simp [hi]
  rw [shiftE,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,mul_one,one_mul,
    smul_add,smul_smul,hδ,add_smul,← add_assoc,E_drop]
  simp

end Action
end TgfqtLongProof.EvalSum
end

noncomputable section
open Finset
open scoped Classical
namespace TgfqtLongProof.EvalSum

variable {p : ℕ} [Fact p.Prime]

open Dwork Filter Topology
variable {I J A : Type} {w : I → PosReal} {w' : J → PosReal}

variable [Fintype I] {Q R : ℕ}

namespace Action

variable {r : Radius} {D : ℕ}

variable {a : J → ℂ_[p]} {W : J → Index I} {s : Finset J}

def supported (p : ℕ) [Fact p.Prime] (r : Radius) (W : J → Index I)
    (s : Finset J) (a : J → ℂ_[p]) : Prop :=
  (∀ j ∈ s, ‖a j‖ ≤ 1) ∧ ∀ j ∈ s, good p r (total (W j))

def lifted (d : ℕ) (a : J → ℂ_[p]) := fun j => a j ^ p^d

def manual (e : Expansion p I r) (T : Finset I) : Op p I r :=
  e.act (digit p T ∅) (le_refl p)

theorem add_manual (e : Expansion p I r) (he : e.fits p) (T : Finset I)
    {x : ℂ_[p]} {m : Index I} (hx : ‖x‖ ≤ 1) (hm : good p r (total m)) :
    manual ((Expansion.theta hm.room x hx m).joint e 1) T =
      enlarged (manual e T) (dworkGamma p * x) m := by
  rw [manual,e.attach _ _ _ he (Expansion.theta_fits _ _ _ _ le_rfl)]
  refine tsum_congr fun k => ?_
  change ℕ at k
  rfl

theorem manual_shrinks (e : Expansion p I r) (he : e.fits p) (T : Finset I) :
    Shrinks p (manual e T) :=
  e.move_act _ _ he (digit_lt T ∅ (Fact.out : p.Prime).pos)

theorem digit_frob (ho : Odd p) (h : supported p r W s a) :
    ∃ e : Expansion p I r, e.fits p ∧
      (∀ x, ClosedPoint x → e.eval x = ∏ j ∈ s, dworkTheta p (a j * mon (W j) x)) ∧
      ∀ (T : Finset I) i, (p:ℂ_[p]) •
        (connection r T s (lifted 1 a) W i * manual e T) =
        manual e T * connection r T s a W i := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Expansion.one ..,Expansion.one_fits,fun x _ => by rw [Expansion.one_eval,prod_empty],?_⟩
    intro T i
    simpa only [connection,sum_empty,add_zero,manual,Expansion.one_act] using
      base_comm T i ho r
  | @insert j s hj ih =>
    have h0 : supported p r W s a := ⟨fun i hi => h.1 i (mem_insert_of_mem hi),
      fun i hi => h.2 i (mem_insert_of_mem hi)⟩
    obtain ⟨e,he,hev,hc⟩ := ih h0
    have hx := h.1 j (mem_insert_self ..)
    have hm := h.2 j (mem_insert_self ..)
    let f := Expansion.theta hm.room (a j) hx (W j)
    have hf : f.fits p := Expansion.theta_fits _ _ _ _ le_rfl
    have hq := f.joint_fits e hf he
    refine ⟨f.joint e 1,hq,?_,?_⟩
    · intro x hcl
      rw [Expansion.joint_eval _ _ _ hcl,prod_insert hj]
      simp only [f,Expansion.theta_eval,pow_one,hev x hcl]
    intro T i
    have hsh : Shrinks p (enlarged (manual e T) (dworkGamma p * a j) (W j)) := by
      rw [← add_manual e he T hx hm]
      exact manual_shrinks _ hq _
    have hstep := step_comm (conn_raise T i s h0.1 h0.2) (hc T i)
      (e.bound_powers (digit p T ∅) he (W j)) hx hm hsh
    rw [add_manual e he T hx hm]
    simp only [connection,sum_insert hj,add_left_comm,add_comm,lifted,pow_one] at hstep ⊢
    exact hstep

end Action
end TgfqtLongProof.EvalSum
end

noncomputable section
open Finset
open scoped Classical
namespace TgfqtLongProof.EvalSum

variable {p : ℕ} [Fact p.Prime]

open Dwork Filter Topology
variable {I J A : Type} {w : I → PosReal} {w' : J → PosReal}

variable [Fintype I] {Q R : ℕ}

namespace Action

variable {r : Radius} {D : ℕ}

variable [Fintype J] {a : J → ℂ_[p]} {W : J → Index I} {d : ℕ}

def twistedE (r : Radius) (T : Finset I) (a : J → ℂ_[p]) (W : J → Index I) (i : I) :
    Op p I r := connection r T univ a W i

theorem up (ho : Odd p) (h : supported p r W univ a) (hd : 0 < d) :
    ∃ e : Expansion p I r, e.realizes d a W ∧ ∀ (T : Finset I) i,
      ((p:ℂ_[p])^d) • (twistedE r T (lifted d a) W i * e.operator hd T ∅) =
        e.operator hd T ∅ * twistedE r T a W i := by
  induction d with
  | zero => omega
  | succ d ih =>
    have h' : supported p r W univ (lifted d a) := by
      refine ⟨fun j hj => ?_, h.2⟩
      rw [lifted,norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (h.1 j hj)
    obtain ⟨f,hf,hfe,hfc⟩ := digit_frob ho h'
    rcases Nat.eq_zero_or_pos d with rfl|hd'
    · simp only [show lifted 0 a = a by funext j; simp [lifted]] at hfe hfc
      refine ⟨f,⟨by simpa,fun x hx => ?_⟩,?_⟩
      · rw [hfe x hx]
        simp [Expansion.split]
      · intro T i
        simp only [twistedE,Expansion.operator,Nat.zero_add,pow_one]
        exact hfc T i
    obtain ⟨e,he,hc⟩ := ih hd'
    have hg := e.join_steps f he.1 hf (Fact.out : p.Prime).pos
    refine ⟨e.joint f (p^d),⟨by simpa [pow_succ],?_⟩,?_⟩
    · intro x hx
      have hx' : ClosedPoint (fun i => x i^(p^d)) := fun i => by
        rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hx i)
      rw [Expansion.joint_eval _ _ _ hx, he.2 _ hx, hfe _ hx',← prod_mul_distrib]
      refine prod_congr rfl fun j _ => ?_
      rw [Expansion.split,Expansion.split,prod_range_succ,Expansion.mon_pow,lifted,mul_pow]
    intro T i
    have hh : p ≤ p^d*p := by
      rw [← pow_succ]; exact p_le _ hd
    have hg' : (e.joint f (p^d)).operator hd T ∅ =
        manual f T * e.operator hd' T ∅ := by
      refine Eq.trans ?_ (e.combine_act f T ∅ ho.pow ho (p_le _ hd') le_rfl hh he.1 hf)
      unfold Expansion.operator
      congr 1
    have hle : lifted (d+1) a = lifted 1 (lifted d a) := by
      funext j
      simp only [lifted,pow_succ p d,pow_one,pow_mul]
    rw [hg',hle,pow_succ,mul_smul,← mul_assoc,← smul_mul_assoc]
    have hfc' : (p:ℂ_[p]) •
        (twistedE r T (lifted 1 (lifted d a)) W i * manual f T) =
        manual f T * twistedE r T (lifted d a) W i := hfc T i
    rw [hfc',mul_assoc,← mul_smul_comm,hc,mul_assoc]

theorem returned (ho : Odd p) (hd : 0 < d) (c : J → FF p d 1)
    (h : ∀ j, good p r (total (W j))) :
    let a := fun j => lift p d 1 (c j)
    ∃ e : Expansion p I r, e.realizes d a W ∧ ∀ (T : Finset I) i,
      ((p:ℂ_[p])^d) • (twistedE r T a W i * e.operator hd T ∅) =
        e.operator hd T ∅ * twistedE r T a W i := by
  intro a
  have hs : supported p r W univ a := ⟨fun _ _ => lift_bound _,fun j _ => h j⟩
  have hr : lifted d a = a := by
    funext j
    simpa [lifted,a] using fixed_base hd (show 0 < 1 by decide) (c j)
  simpa only [hr] using up ho hs hd

end Action
end TgfqtLongProof.EvalSum
end
