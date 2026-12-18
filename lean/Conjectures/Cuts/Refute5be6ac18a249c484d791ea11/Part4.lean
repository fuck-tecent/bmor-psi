import Conjectures.Cuts.Refute5be6ac18a249c484d791ea11.Part3


/- ### Applying the rank bound at two scales

Work along a filter of putative counterexamples as H tends to infinity.
First quotient real sequences by sums of terms of size H^O(1)/N and rational
terms of denominator H^O(1). Multiplication by ⌊α H⌋ and ⌊β H⌋ gives the
two operators. The leading homogeneous part of a nonzero polynomial in these
multipliers cannot vanish in the limit after normalization by its degree.

After lifting, separate the small errors from the rational terms. Rescale
the small errors by N and use the operators ⌊α H⌋/H and ⌊β H⌋/H modulo
sequences tending to zero. The remaining rational terms are controlled by
the equation for a₀ = 1 because the factorial c clears their denominators.
-/

namespace GreenNeg.Algebra

open Module Filter Topology
namespace Axis

variable {P : Axis} {u v : Streams}

/-- Streams that are within a polynomial factor of the spatial resolution. -/
def tiny (P : Axis) : Submodule ℚ Streams :=
  { carrier := {u | P.Grows (nSeq * u)}, add_mem' := by
      intro x y hx hy
      change P.Grows (nSeq * (x + y))
      rw [mul_add]
      exact Grows.add hx hy
    zero_mem' := by
      change P.Grows (nSeq * 0)
      rw [mul_zero]
      exact Grows.const P 0
    smul_mem' := by
      intro r x hx
      change P.Grows (nSeq * (r • x))
      rw [mul_smul_comm]
      exact Grows.smul hx r }

/-- The previous subspace enlarged by the multiplier c. -/
def wide (P : Axis) : Submodule ℚ Streams :=
  { carrier := {u | P.Grows (cSeq^2 * u)}, add_mem' := by
      intro x y hx hy
      change P.Grows (cSeq^2 * (x + y))
      rw [mul_add]
      exact Grows.add hx hy
    zero_mem' := by
      change P.Grows (cSeq^2 * 0)
      rw [mul_zero]
      exact Grows.const P 0
    smul_mem' := by
      intro r x hx
      change P.Grows (cSeq^2 * (r • x))
      rw [mul_smul_comm]
      exact Grows.smul hx r }

/-- Sequences with polynomially bounded denominators. -/
def tors (P : Axis) : Submodule ℚ Streams :=
  { carrier := {u | P.Den u}, add_mem' := fun hx hy ↦ Den.add hx hy
    zero_mem' := by
      have h := Den.rat P 0
      simp only [Rat.cast_zero] at h
      exact h
    smul_mem' := fun r _ hx ↦ Den.smul hx r }

noncomputable def small (P : Axis) : Submodule ℚ Streams := P.tiny ⊔ P.tors

lemma tiny_le_wide (P : Axis) : P.tiny ≤ P.wide := by
  intro u hu
  change P.Grows (nSeq * u) at hu
  change P.Grows (cSeq^2 * u)
  apply hu.mono
  refine Eventually.of_forall fun H ↦ ?_
  simp only [nSeq_cube,Pi.mul_apply,Pi.pow_apply, abs_mul, abs_pow, abs_of_pos (cSeq_pos H)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (cSeq_one H) (by decide)) (abs_nonneg _)

lemma tiny_mul_c (hu : u ∈ P.tiny) : cSeq * u ∈ P.wide := by
  change P.Grows (cSeq^2 * (cSeq * u))
  rw [← mul_assoc,← pow_succ, ← nSeq_cube]
  exact hu

lemma tiny_mul (hu : u ∈ P.tiny) (hv : P.Grows v) : v * u ∈ P.tiny := by
  change P.Grows (nSeq * (v*u))
  rw [mul_left_comm]
  exact hv.mul hu

lemma tors_mul (hu : u ∈ P.tors) (hv : P.Den v) : v * u ∈ P.tors := hv.mul hu

lemma tiny_of_eventually_zero (h : u =ᶠ[P.l] 0) : u ∈ P.tiny := by
  change P.Grows (nSeq * u)
  apply (Grows.const P 0).congr
  filter_upwards [h] with H he
  rw [Pi.mul_apply, he, Pi.zero_apply, mul_zero]

lemma small_mul (hu : u ∈ P.small) (hv : P.Grows v) (hd : P.Den v) :
    v * u ∈ P.small := by
  obtain ⟨a,ha,j,hj,rfl⟩ := Submodule.mem_sup.mp hu
  rw [mul_add]
  exact Submodule.mem_sup.mpr ⟨_,tiny_mul ha hv,_,tors_mul hj hd,rfl⟩

lemma small_cancel (hv : P.Grows v) (hd : P.Den v)
    (hne : ∀ᶠ H in P.l, v H ≠ 0) (hu : v * u ∈ P.small) : u ∈ P.small := by
  have ht : u - v⁻¹ * (v * u) ∈ P.tiny := by
    apply tiny_of_eventually_zero
    filter_upwards [hne] with H hH
    simp only [Pi.sub_apply,Pi.mul_apply,Pi.inv_apply,
      inv_mul_cancel_left₀ hH,sub_self,Pi.zero_apply]
  have h1 : u - v⁻¹ * (v * u) ∈ P.small := Submodule.mem_sup_left ht
  simpa only [sub_add_cancel] using P.small.add_mem h1 (small_mul hu hd.inv_grows (hd.inv hv))

lemma wide_tors_zero (hu : u ∈ P.wide) (hj : u ∈ P.tors) : u =ᶠ[P.l] 0 := by
  change P.Grows (cSeq^2 * u) at hu
  have hz := (show P.Den u from hj).c_mul
  obtain ⟨k,hk⟩ := hu
  filter_upwards [hk,hz,P.c_large k] with H hH hz' hc
  obtain ⟨m,hm⟩ := hz'
  rw [Pi.mul_apply,Pi.pow_apply,pow_two,mul_assoc] at hH
  rw [Pi.mul_apply] at hm
  rw [hm,abs_mul,abs_of_pos (cSeq_pos H)] at hH
  have eq : m = 0 := by
    by_contra hne
    have h1 : (1:ℝ) ≤ |(m:ℝ)| := by exact_mod_cast Int.one_le_abs hne
    exact (not_le.mpr hc) ((le_mul_of_one_le_right (cSeq_pos H).le h1).trans hH)
  rw [eq,Int.cast_zero] at hm
  exact (mul_eq_zero.mp hm).resolve_left (cSeq_pos H).ne'

/-- A linear map removing polynomial-denominator streams and preserving those
    on the enlarged archimedean scale up to eventual equality. -/
lemma projection (P : Axis) :
    ∃ f : Module.End ℚ Streams, (∀ x ∈ P.tors, f x = 0) ∧
      (∀ x ∈ P.wide, f x =ᶠ[P.l] x) := by
  let p := P.tors.mkQ.comp P.wide.subtype
  obtain ⟨g,hg⟩ := linearLifting p
  let f := P.wide.subtype.comp (g.comp P.tors.mkQ)
  refine ⟨f,?_,?_⟩
  · intro x hx
    have he : P.tors.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hx
    simp only [f,LinearMap.comp_apply,he,map_zero]
  · intro x hx
    have hj : f x - x ∈ P.tors :=
      (Submodule.Quotient.eq P.tors).mp (hg ⟨x,hx⟩)
    have hw : f x - x ∈ P.wide := P.wide.sub_mem (g (P.tors.mkQ x)).property hx
    filter_upwards [wide_tors_zero hw hj] with H hH
    exact sub_eq_zero.mp hH

/-- Streams tending to 0. -/
def nullSpace (P : Axis) : Submodule ℚ Streams :=
  { carrier := {u | Tendsto u P.l (𝓝 0)}, add_mem' := fun {u v} hu hv ↦ by
      change Tendsto u P.l (𝓝 0) at hu
      change Tendsto v P.l (𝓝 0) at hv
      have ht := hu.add hv
      rw [add_zero] at ht
      exact ht
    zero_mem' := tendsto_const_nhds
    smul_mem' := fun r u hu ↦ by
      change Tendsto u P.l (𝓝 0) at hu
      have ht := hu.const_smul r
      rw [smul_zero] at ht
      exact ht }

lemma nullSpace_mul {x : ℝ} (hu : u ∈ P.nullSpace) (hv : Tendsto v P.l (𝓝 x)) :
    v * u ∈ P.nullSpace := by
  change Tendsto u P.l (𝓝 0) at hu
  have ht := hv.mul hu
  rw [mul_zero] at ht
  exact ht

lemma nullSpace_cancel {x : ℝ} (hv : Tendsto v P.l (𝓝 x)) (hx : x ≠ 0)
    (hu : v * u ∈ P.nullSpace) : u ∈ P.nullSpace := by
  have hv' := hv.inv₀ hx
  have h : Tendsto (v⁻¹ * (v * u)) P.l (𝓝 0) := nullSpace_mul hu hv'
  apply h.congr'
  filter_upwards [hv.eventually_ne hx] with H he
  simp only [Pi.mul_apply,Pi.inv_apply, inv_mul_cancel_left₀ he]

end Axis
end GreenNeg.Algebra

namespace GreenNeg.Algebra

open Module Filter Topology

noncomputable def onQuot (B : Submodule ℚ Streams) (u : Streams)
    (hu : ∀ x ∈ B, u * x ∈ B) : Module.End ℚ (Streams ⧸ B) :=
  B.mapQ B (LinearMap.mulLeft ℚ u) (fun x hx ↦ hu x hx)

lemma onQuot_mk (B : Submodule ℚ Streams) (u : Streams)
    (hu : ∀ x ∈ B, u * x ∈ B) (x : Streams) :
    onQuot B u hu (B.mkQ x) = B.mkQ (u*x) := rfl

lemma onQuot_pow (B : Submodule ℚ Streams) (u : Streams)
    (hu : ∀ x ∈ B, u * x ∈ B) (x : Streams) (k : ℕ) :
    (onQuot B u hu ^ k) (B.mkQ x) = B.mkQ (u^k*x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih, onQuot_mk, pow_succ', mul_assoc]

/-- Multiplication by y and z gives independent orbits in the quotient if every
nontrivial rational polynomial in y and z can be cancelled modulo B. -/
lemma onQuot_free (B : Submodule ℚ Streams) (y z : Streams)
    (hy : ∀ x ∈ B, y*x ∈ B) (hz : ∀ x ∈ B, z*x ∈ B)
    (h : ∀ m n (q : Rect m n → ℚ), (∃ p, q p ≠ 0) → ∀ x, bivar q y z * x ∈ B → x ∈ B) :
    FreePair (onQuot B y hy) (onQuot B z hz) := by
  intro v hv m n
  obtain ⟨x,rfl⟩ := B.mkQ_surjective v
  refine Fintype.linearIndependent_iff.mpr ?_
  intro q hq p
  by_contra hp
  apply hv
  apply (Submodule.Quotient.mk_eq_zero B).mpr
  apply h m n q ⟨p,hp⟩
  apply (Submodule.Quotient.mk_eq_zero B).mp
  change B.mkQ (bivar q y z * x) = 0
  rw [bivar, Finset.sum_mul, map_sum]
  refine (Finset.sum_congr rfl ?_).trans hq
  intro r _
  rw [smul_mul_assoc, map_smul]
  simp only [onQuot_pow,mul_assoc]

namespace Axis

structure Controlled (P : Axis) (u : Streams) : Prop where
  g : P.Grows u
  d : P.Den u

variable {P : Axis} {u v : Streams}

lemma Controlled.add (hu : P.Controlled u) (hv : P.Controlled v) :
    P.Controlled (u+v) := ⟨hu.g.add hv.g,hu.d.add hv.d⟩

lemma Controlled.mul (hu : P.Controlled u) (hv : P.Controlled v) :
    P.Controlled (u*v) := ⟨hu.g.mul hv.g,hu.d.mul hv.d⟩

lemma Controlled.smul (hu : P.Controlled u) (r : ℚ) :
    P.Controlled (r • u) := ⟨hu.g.smul r,hu.d.smul r⟩

lemma Controlled.const (P : Axis) (r : ℚ) :
    P.Controlled (fun _ ↦ (r:ℝ)) := ⟨Grows.const P _, Den.rat P r⟩

lemma Controlled.ofNat (P : Axis) (n : ℕ) : P.Controlled (n:Streams) := by
  have h := Controlled.const P (n:ℚ)
  simp only [Rat.cast_natCast] at h
  rw [show (n:Streams) = (fun _ : ℕ ↦ (n:ℝ)) by funext H; simp]
  exact h

lemma Controlled.pow (hu : P.Controlled u) (k : ℕ) : P.Controlled (u^k) := by
  induction k with
  | zero => simpa using Controlled.ofNat P 1
  | succ k ih => rw [pow_succ]; exact ih.mul hu

lemma Controlled.sum {ι : Type} (s : Finset ι) (f : ι → Streams)
    (hf : ∀ i, P.Controlled (f i)) : P.Controlled (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Controlled.ofNat P 0
  | insert i s hs ih =>
    rw [Finset.sum_insert hs]
    exact (hf i).add ih

lemma controlled_H (P : Axis) : P.Controlled hSeq := by
  refine ⟨⟨1, Eventually.of_forall fun H ↦ ?_⟩, Den.of_constMod ?_⟩
  · simp [hSeq]
  · exact Eventually.of_forall fun H ↦ ⟨H, by simp [hSeq]⟩

lemma controlled_mul (P : Axis) {α : ℝ} (hα : 1 < α) (hα' : α < 2) :
    P.Controlled (hMul α) := by
  refine ⟨⟨2,?_⟩,Den.of_constMod ?_⟩
  · filter_upwards [P.ge_real 2] with H hH
    have hpos : 0 ≤ α := by linarith
    change |(⌊α*H⌋₊:ℝ)| ≤ _
    rw [abs_of_nonneg (Nat.cast_nonneg _),sq]
    exact (Nat.floor_le (mul_nonneg hpos (Nat.cast_nonneg H))).trans
      (mul_le_mul_of_nonneg_right (hα'.le.trans hH) (Nat.cast_nonneg _))
  · exact Eventually.of_forall fun H ↦ ⟨⌊α*H⌋₊, by simp [hMul]⟩

lemma Controlled.stable (hu : P.Controlled u) : ∀ x ∈ P.small, u*x ∈ P.small :=
  fun _ hx ↦ small_mul hx hu.g hu.d

variable {α β : ℝ}

lemma far_free (P : Axis) (hp : GoodPair α β) :
    FreePair
      (onQuot P.small (hMul α) (P.controlled_mul hp.1 hp.2.1).stable)
      (onQuot P.small (hMul β) (P.controlled_mul hp.2.2.1 hp.2.2.2.1).stable) := by
  apply onQuot_free
  intro m n q hq x hx
  have hg : P.Controlled (bivar q (hMul α) (hMul β)) :=
    Controlled.sum _ _ fun p ↦ (((P.controlled_mul hp.1 hp.2.1).pow _).mul
      ((P.controlled_mul hp.2.2.1 hp.2.2.2.1).pow _)).smul (q p)
  exact small_cancel hg.g hg.d ((hp.far_ne q hq).filter_mono P.large) hx

lemma stable_ratio (P : Axis) {α : ℝ} (hα : 1 < α) :
    ∀ x ∈ P.nullSpace, hMul α / hSeq * x ∈ P.nullSpace :=
  fun _ hx ↦ P.nullSpace_mul hx ((ratio_lim hα).mono_left P.large)

lemma stable_inv (P : Axis) :
    ∀ x ∈ P.nullSpace, hSeq⁻¹ * x ∈ P.nullSpace := by
  have ht : Tendsto hSeq⁻¹ P.l (𝓝 0) := by
    have h := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left P.large
    simp only [one_div] at h
    exact h
  exact fun _ hx ↦ P.nullSpace_mul hx ht

lemma arch_free (P : Axis) (hp : GoodPair α β) :
    FreePair
      (onQuot P.nullSpace (hMul α / hSeq) (P.stable_ratio hp.1))
      (onQuot P.nullSpace (hMul β / hSeq) (P.stable_ratio hp.2.2.1)) := by
  apply onQuot_free
  intro m n q hq x hx
  obtain ⟨z,hz,ht⟩ := hp.arch_ne q hq
  exact nullSpace_cancel (ht.mono_left P.large) hz hx

end Axis
end GreenNeg.Algebra

namespace GreenNeg.Algebra

open Module Filter Topology
variable {n b D : ℕ}

lemma lift_packed_mod {V : Type*} [AddCommGroup V] [Module ℚ V] (B : Submodule ℚ V)
    (s : Fin n → V) (hs : Packed b D (fun i ↦ B.mkQ (s i))) :
    ∃ f : Fin n → V, Packed b D f ∧ ∀ i, s i - f i ∈ B := by
  obtain ⟨θ,R,hR,hθ⟩ := hs
  choose g hg using fun j ↦ B.mkQ_surjective (θ j)
  refine ⟨mix R g, ⟨g,R,hR,fun _ ↦ rfl⟩, fun i ↦ ?_⟩
  apply (Submodule.Quotient.eq B).mp
  change B.mkQ (s i) = B.mkQ (mix R g i)
  simpa only [mix, map_sum, map_zsmul, hg] using hθ i

noncomputable def factors (α β : ℝ) : Fin 3 → Streams :=
  ![hSeq, hMul α, hMul β]

namespace Axis

variable {P : Axis} {u : Streams}

def Err (P : Axis) (D : ℕ) (u : Streams) : Prop :=
  ∀ᶠ H in P.l, |(nSeq*u) H| ≤ (D:ℝ)

lemma Err.tiny (h : P.Err D u) : u ∈ P.tiny := Grows.of_const_bound h

variable {α β : ℝ}

lemma control_factor (P : Axis) (hp : GoodPair α β) (j : Fin 3) :
    P.Controlled (factors α β j) := by
  fin_cases j
  · exact P.controlled_H
  · exact P.controlled_mul hp.1 hp.2.1
  · exact P.controlled_mul hp.2.2.1 hp.2.2.2.1

structure Relations (P : Axis) (α β : ℝ) (b D : ℕ) (s : Fin n → Streams) where
  M : Fin 4 → Fin n → Fin n → ℤ
  hM : ∀ j i, ∑ k, (M j i k).natAbs ≤ D
  F : Fin 4 → Fin n → Streams
  hF : ∀ j, Packed b D (F j)
  first : ∀ i, ∃ e, P.Err D e ∧
    P.ConstMod (s i - cSeq * (mix (M 0) s i + F 0 i + e))
  other : ∀ (j : Fin 3) i, ∃ e, P.Err D e ∧
    factors α β j * s i - mix (M j.succ) s i - F j.succ i - e ∈ P.tors

variable {s : Fin n → Streams}

private lemma Relations.far_pack (r : P.Relations α β b D s) (hp : GoodPair α β)
    (j : Fin 3) :
    Packed b (D+1) (fun i ↦
      (onQuot P.small (factors α β j) (P.control_factor hp j).stable)
        (P.small.mkQ (s i)) -
      mix (r.M j.succ) (fun k ↦ P.small.mkQ (s k)) i) := by
  let p := P.small.mkQ
  apply ((r.hF j.succ).map p.toAddMonoidHom).mono_height (Nat.le_succ D) |>.congr
  intro i
  obtain ⟨e,he,hj⟩ := r.other j i
  have h : factors α β j * s i - mix (r.M j.succ) s i - r.F j.succ i ∈ P.small := by
    have h1 : _ ∈ P.small := Submodule.mem_sup_right (S := P.tiny) hj
    have h2 : e ∈ P.small := Submodule.mem_sup_left he.tiny
    simpa only [sub_add_cancel] using P.small.add_mem h1 h2
  have heq : p (factors α β j * s i - mix (r.M j.succ) s i) = p (r.F j.succ i) :=
    (Submodule.Quotient.eq _).mpr h
  simp only [mix,map_sub,map_sum,map_zsmul] at heq
  exact heq.symm

private def delta (i k : Fin n) : ℤ := if i=k then 1 else 0

private lemma mix_delta {V : Type*} [AddCommGroup V] (v : Fin n → V) (i : Fin n) :
    mix delta v i = v i := by
  simp [mix, delta, ite_smul]

private lemma delta_count (i : Fin n) : ∑ k, (delta i k).natAbs ≤ D+1 := by
  simp [delta, apply_ite Int.natAbs]

/-- Use the two floor multipliers modulo small sequences. The packed part f
leaves a remainder u of size H^O(1)/N and a rational part v of denominator H^O(1). -/
lemma Relations.far (r : P.Relations α β b D s) (hp : GoodPair α β) :
    ∃ f u v : Fin n → Streams, Packed (numGen b) ((D+1)^numSteps b) f ∧
      (∀ i, u i ∈ P.tiny) ∧ (∀ i, v i ∈ P.tors) ∧
      ∀ i, s i = f i + u i + v i := by
  let y := onQuot P.small (hMul α) (P.controlled_mul hp.1 hp.2.1).stable
  let z := onQuot P.small (hMul β) (P.controlled_mul hp.2.2.1 hp.2.2.2.1).stable
  let L : Fin 3 → Module.End ℚ (Streams ⧸ P.small) := ![1,y,z]
  let M : Fin 3 → Fin n → Fin n → ℤ := ![delta,r.M 2,r.M 3]
  let t := fun i ↦ P.small.mkQ (s i)
  have hM : ∀ j i, ∑ k, (M j i k).natAbs ≤ D+1 := by
    intro j i
    fin_cases j
    · exact delta_count i
    · exact (r.hM 2 i).trans (Nat.le_succ _)
    · exact (r.hM 3 i).trans (Nat.le_succ _)
  have hf : FreePair (L 1) (L 2) := P.far_free hp
  have hx : ∀ j, Packed b (D+1) (fun i ↦ L j (t i) - mix (M j) t i) := by
    intro j
    fin_cases j
    · change Packed b (D+1) (fun i ↦ t i - mix delta t i)
      simp only [mix_delta,sub_self]
      exact Packed.zero _ _
    · exact r.far_pack hp 1
    · exact r.far_pack hp 2
  have h := packed_of_equations t (L := L) rfl hf 1 M hM (Nat.succ_pos D) hx
  obtain ⟨f,hf',hg⟩ := lift_packed_mod P.small s h
  choose u hu v hv he using fun i ↦ Submodule.mem_sup.mp (hg i)
  refine ⟨f,u,v,hf',hu,hv,fun i ↦ ?_⟩
  rw [add_assoc,he,add_sub_cancel]

end Axis
end GreenNeg.Algebra

namespace GreenNeg.Algebra

open Module Filter Topology
variable {n b D : ℕ}

lemma mix_mem_sub (M : Fin n → Fin n → ℤ) {s : Fin n → Streams}
    {B : Submodule ℚ Streams} (hs : ∀ i, s i ∈ B) (i : Fin n) : mix M s i ∈ B :=
  B.sum_mem fun k _ ↦ B.toAddSubgroup.zsmul_mem (hs k) _

lemma Packed.mul_stream {s : Fin n → Streams} (hs : Packed b D s) (w : Streams) :
    Packed b D (fun i ↦ w * s i) :=
  hs.map (AddMonoidHom.mulLeft w)

lemma mix_mul_stream (M : Fin n → Fin n → ℤ) (s : Fin n → Streams) (w : Streams) (i : Fin n) :
    mix M (fun k ↦ w * s k) i = w * mix M s i :=
  (mix_map M s (AddMonoidHom.mulLeft w) i).symm

def width (b : ℕ) : ℕ := (b+numGen b)+numGen b
def level (b : ℕ) : ℕ := numSteps b + 1

lemma height_orig (D b : ℕ) : D ≤ (D+1)^level b :=
  (Nat.le_succ D).trans (Nat.le_self_pow (Nat.succ_ne_zero _) _)

lemma height_far (D b : ℕ) : (D+1)^numSteps b ≤ (D+1)^level b :=
  Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ _)

lemma height_mix (D b : ℕ) : D*((D+1)^numSteps b) ≤ (D+1)^level b := by
  rw [level, pow_succ']
  exact Nat.mul_le_mul_right _ (Nat.le_succ D)

namespace Axis

variable {P : Axis} {α β : ℝ} {u : Streams}

lemma Err.null (h : P.Err D u) : hSeq⁻¹ * (nSeq * u) ∈ P.nullSpace := by
  change Tendsto (hSeq⁻¹ * (nSeq * u)) P.l (𝓝 0)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have ht : Tendsto (fun H : ℕ ↦ (D:ℝ)/H) P.l (𝓝 0) :=
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).mono_left P.large
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ht
  filter_upwards [h] with H hH
  rw [Real.norm_eq_abs, Pi.mul_apply,Pi.inv_apply,abs_mul,abs_inv,div_eq_inv_mul]
  change |(H:ℝ)|⁻¹ * _ ≤ _
  rw [abs_of_nonneg (Nat.cast_nonneg H)]
  exact mul_le_mul_of_nonneg_left hH (by positivity)

lemma null_eq {x y : Streams} (h : x =ᶠ[P.l] y) :
    P.nullSpace.mkQ x = P.nullSpace.mkQ y := by
  apply (Submodule.Quotient.eq _).mpr
  change Tendsto (x-y) P.l (𝓝 0)
  apply tendsto_const_nhds.congr'
  filter_upwards [h] with H hH
  rw [Pi.sub_apply,hH,sub_self]

/-- A linear map separating the archimedean part from rational denominators. -/
structure Split (P : Axis) where
  p : Module.End ℚ Streams
  kills : ∀ x ∈ P.tors, p x = 0
  fixes : ∀ x ∈ P.wide, p x =ᶠ[P.l] x

lemma Split.reduce (f : P.Split) {x e r : Streams} (hx : x ∈ P.tiny)
    (he : P.Err D e) (hj : x - e - r ∈ P.tors) :
    P.nullSpace.mkQ (hSeq⁻¹ * (nSeq * x)) =
      P.nullSpace.mkQ (hSeq⁻¹ * (nSeq * f.p r)) := by
  have hr : f.p (x-e) = f.p r := by
    rw [← sub_eq_zero,← map_sub]
    exact f.kills _ hj
  have ht := f.fixes _ (P.tiny_le_wide (P.tiny.sub_mem hx he.tiny))
  rw [hr] at ht
  have heq : hSeq⁻¹ * (nSeq * f.p r) =ᶠ[P.l] hSeq⁻¹ * (nSeq * (x-e)) :=
    EventuallyEq.rfl.mul (EventuallyEq.rfl.mul ht)
  rw [null_eq heq,mul_sub,mul_sub,map_sub]
  have hzero : P.nullSpace.mkQ (hSeq⁻¹ * (nSeq * e)) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr he.null
  rw [hzero,sub_zero]

noncomputable def archOps (P : Axis) (hp : GoodPair α β) :
    Fin 3 → Module.End ℚ (Streams ⧸ P.nullSpace) :=
  ![1, onQuot P.nullSpace (hMul α / hSeq) (P.stable_ratio hp.1),
       onQuot P.nullSpace (hMul β / hSeq) (P.stable_ratio hp.2.2.1)]

noncomputable def archT (P : Axis) : Module.End ℚ (Streams ⧸ P.nullSpace) :=
  onQuot P.nullSpace hSeq⁻¹ P.stable_inv

lemma archOps_apply (P : Axis) (hp : GoodPair α β) (j : Fin 3) (u : Streams) :
    P.archOps hp j (P.nullSpace.mkQ (nSeq * u)) =
      P.nullSpace.mkQ (hSeq⁻¹ * (nSeq * (factors α β j * u))) := by
  have haux (v : Streams) :
      v / hSeq * (nSeq * u) = hSeq⁻¹ * (nSeq * (v * u)) := by
    funext H
    simp only [Pi.mul_apply,Pi.inv_apply,div_eq_inv_mul]
    ring
  fin_cases j
  · change P.nullSpace.mkQ (nSeq*u) = P.nullSpace.mkQ (hSeq⁻¹ * (nSeq * (hSeq*u)))
    apply null_eq
    filter_upwards [P.ge 1] with H hH
    have hz : hSeq H ≠ 0 := by
      change (H:ℝ) ≠ 0
      exact_mod_cast (show H ≠ 0 by omega)
    simp only [Pi.mul_apply,Pi.inv_apply]
    rw [mul_left_comm (nSeq H), inv_mul_cancel_left₀ hz]
  · exact congrArg P.nullSpace.mkQ (haux (hMul α))
  · exact congrArg P.nullSpace.mkQ (haux (hMul β))

lemma archT_apply (P : Axis) (M : Fin n → Fin n → ℤ) (u : Fin n → Streams) (i : Fin n) :
    P.archT (mix M (fun k ↦ P.nullSpace.mkQ (nSeq * u k)) i) =
      P.nullSpace.mkQ (hSeq⁻¹ * (nSeq * mix M u i)) := by
  rw [← mix_mul_stream M u nSeq i, ← onQuot_mk P.nullSpace hSeq⁻¹ P.stable_inv]
  simp only [mix,map_sum,map_zsmul,archT]

end Axis
end GreenNeg.Algebra

namespace GreenNeg.Algebra.Axis

open Module Filter Topology
variable {P : Axis} {α β : ℝ} {n b D : ℕ}
variable {s f u v : Fin n → Streams}

/-- Decomposition obtained after compressing in the far quotient. -/
structure Parts (P : Axis) (b D : ℕ) (s f u v : Fin n → Streams) : Prop where
  hF : Packed (numGen b) ((D+1)^numSteps b) f
  hU : ∀ i, u i ∈ P.tiny
  hV : ∀ i, v i ∈ P.tors
  eq : ∀ i, s i = f i + u i + v i

lemma Parts.mix_eq (w : P.Parts b D s f u v) (M : Fin n → Fin n → ℤ) (i : Fin n) :
    mix M s i = mix M f i + mix M u i + mix M v i := by
  have hs : s = fun k ↦ (f k + u k) + v k := funext w.eq
  rw [hs, mix_add _ (fun k ↦ f k + u k) v, mix_add _ f u]

variable (r : P.Relations α β b D s) (w : P.Parts b D s f u v)

noncomputable def Relations.aux (r : P.Relations α β b D s) (f : Fin n → Streams) (j : Fin 3)
    (i : Fin n) : Streams :=
  r.F j.succ i + mix (r.M j.succ) f i - factors α β j * f i

include r w in
lemma Relations.aux_packed (j : Fin 3) :
    Packed (width b) ((D+1)^level b) (r.aux f j) := by
  have h₁ := (r.hF j.succ).mono_height (height_orig D b)
  have h₂ := (w.hF.mix _ (r.hM j.succ)).mono_height (height_mix D b)
  have h₃ := (w.hF.mul_stream (factors α β j)).mono_height (height_far D b)
  exact (h₁.add h₂).sub h₃

include r w in
lemma Relations.arch_aux (hp : GoodPair α β) (j : Fin 3) (i : Fin n) :
    ∃ e, P.Err D e ∧ factors α β j * u i - mix (r.M j.succ) u i - e -
       r.aux f j i ∈ P.tors := by
  obtain ⟨e,he,hj⟩ := r.other j i
  have hv : factors α β j * v i - mix (r.M j.succ) v i ∈ P.tors :=
    P.tors.sub_mem (tors_mul (w.hV i) (P.control_factor hp j).d) (mix_mem_sub _ w.hV i)
  refine ⟨e,he,?_⟩
  have hsm := w.mix_eq (r.M j.succ) i
  have hh := P.tors.sub_mem hj hv
  rw [hsm, w.eq i] at hh
  convert hh using 1
  unfold Relations.aux
  ring

include r w in
lemma Relations.arch_pack (hp : GoodPair α β) (p : P.Split) (j : Fin 3) :
    Packed (width b) ((D+1)^level b) (fun i ↦
      P.archOps hp j (P.nullSpace.mkQ (nSeq*u i)) -
      P.archT (mix (r.M j.succ) (fun k ↦ P.nullSpace.mkQ (nSeq*u k)) i)) := by
  have hr := (r.aux_packed w j).map p.p.toAddMonoidHom
  have hu := (((hr.mul_stream nSeq).mul_stream hSeq⁻¹).map P.nullSpace.mkQ.toAddMonoidHom)
  apply hu.congr
  intro i
  obtain ⟨e,he,hj⟩ := r.arch_aux w hp j i
  have hx : factors α β j * u i - mix (r.M j.succ) u i ∈ P.tiny :=
    P.tiny.sub_mem (tiny_mul (w.hU i) (P.control_factor hp j).g) (mix_mem_sub _ w.hU i)
  have ha := p.reduce hx he hj
  simp only [mul_sub,map_sub] at ha
  rw [P.archOps_apply, P.archT_apply]
  exact ha.symm

include r w in
/-- Project away rational denominators, then rescale by N/H. The three equations
for N u now have multipliers 1, ⌊αH⌋/H, ⌊βH⌋/H and errors tending to zero. -/
lemma Relations.arch (hp : GoodPair α β) (p : P.Split) :
    ∃ u' : Fin n → Streams,
      Packed (numGen (width b)) (((D+1)^level b)^numSteps (width b)) u' ∧
      ∀ i, nSeq * (u i - u' i) ∈ P.nullSpace := by
  let M := fun j : Fin 3 ↦ r.M j.succ
  let x := fun i ↦ nSeq * u i
  have hM : ∀ j i, ∑ k, (M j i k).natAbs ≤ (D+1)^level b :=
    fun j i ↦ (r.hM j.succ i).trans (height_orig D b)
  have hf : FreePair (P.archOps hp 1) (P.archOps hp 2) := P.arch_free hp
  have ht := packed_of_equations (fun i ↦ P.nullSpace.mkQ (x i))
    (L := P.archOps hp) rfl hf P.archT M hM
      (Nat.one_le_pow _ _ (Nat.succ_pos _)) (r.arch_pack w hp p)
  obtain ⟨g,hg,hg'⟩ := lift_packed_mod P.nullSpace x ht
  refine ⟨_, hg.mul_stream nSeq⁻¹, fun i ↦ ?_⟩
  have he : nSeq * (nSeq⁻¹ * g i) = g i := by
    funext H
    simp only [Pi.mul_apply,Pi.inv_apply, mul_inv_cancel_left₀ (nSeq_pos H).ne']
  rw [mul_sub,he]
  exact hg' i

end GreenNeg.Algebra.Axis

namespace GreenNeg.Algebra

open Module Filter Topology

def exponent (b : ℕ) := level b * (numSteps (width b) + 1)
def bound (b : ℕ) := (numGen b + numGen (width b) + width b) + exponent b

theorem bound_pos (b : ℕ) : 1 ≤ bound b := by
  have hp : 0 < exponent b := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  unfold bound
  omega

lemma bound_far (D b : ℕ) : (D+1)^level b ≤ (D+1)^bound b := by
  apply Nat.pow_le_pow_right (Nat.succ_pos _)
  refine le_trans ?_ (Nat.le_add_left _ _)
  exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

lemma bound_arch (D b : ℕ) : ((D+1)^level b)^numSteps (width b) ≤ (D+1)^bound b := by
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (Nat.succ_pos _)
  exact le_trans (Nat.mul_le_mul_left (level b) (Nat.le_succ _)) (Nat.le_add_left _ _)

namespace Axis

variable {P : Axis} {x y z : Streams} {α β : ℝ} {n b D : ℕ}

lemma ConstMod.add (hx : P.ConstMod x) (hy : P.ConstMod y) : P.ConstMod (x+y) := by
  filter_upwards [hx,hy] with H hx' hy'
  obtain ⟨m,hm⟩ := hx'
  obtain ⟨k,hk⟩ := hy'
  exact ⟨m+k,by rw [Pi.add_apply,hm,hk, Int.cast_add]⟩

lemma Split.remaining (p : P.Split) {v : Streams}
    (hv : v ∈ P.tors) (hy : y ∈ P.wide) (hz : P.ConstMod z)
    (h : v = x + y + z) : P.ConstMod (v - (x - p.p x)) := by
  have hzero := p.kills v hv
  have hzt : z ∈ P.tors := Den.of_constMod hz
  rw [h, map_add,map_add, p.kills z hzt, add_zero] at hzero
  filter_upwards [hz,p.fixes _ hy] with H hH hY
  obtain ⟨m,hm⟩ := hH
  refine ⟨m, ?_⟩
  have hh : p.p x H + y H = 0 := by
    rw [← hY]
    exact congrFun hzero H
  rw [h]
  simp only [Pi.sub_apply, Pi.add_apply]
  linarith

variable {s f u v : Fin n → Streams}
variable (r : P.Relations α β b D s) (w : P.Parts b D s f u v)

include r w in
/-- In the first equation the factor c clears the denominators of v. The terms
from u and the error lie in the enlarged tiny subspace, so subtracting the
projection leaves v modulo integers as a packed combination. -/
lemma Relations.torsion (p : P.Split) :
    ∃ v' : Fin n → Streams, Packed (width b) ((D+1)^level b) v' ∧
      ∀ i, P.ConstMod (v i - v' i) := by
  let g := fun i ↦ cSeq * (r.F 0 i + mix (r.M 0) f i) - f i
  have hg : Packed (width b) ((D+1)^level b) g := by
    have h₁ := (r.hF 0).mono_height (height_orig D b)
    have h₂ := (w.hF.mix _ (r.hM 0)).mono_height (height_mix D b)
    exact ((h₁.add h₂).mul_stream cSeq).sub (w.hF.mono_height (height_far D b))
  let q := (LinearMap.id : Module.End ℚ Streams) - p.p
  refine ⟨_, hg.map q.toAddMonoidHom, fun i ↦ ?_⟩
  obtain ⟨e,he,hz⟩ := r.first i
  have hv : P.ConstMod (cSeq * mix (r.M 0) v i) :=
    Den.c_mul (mix_mem_sub _ w.hV i)
  have hu : cSeq * (mix (r.M 0) u i + e) - u i ∈ P.wide :=
    P.wide.sub_mem (tiny_mul_c (P.tiny.add_mem (mix_mem_sub _ w.hU i) he.tiny))
      (P.tiny_le_wide (w.hU i))
  apply p.remaining (x := g i) (w.hV i) hu (hv.add hz)
  dsimp [g]
  rw [w.mix_eq (r.M 0) i, w.eq i]
  ring

include r in
theorem Relations.compress (hp : GoodPair α β) :
    ∃ h : Fin n → Streams, Packed (bound b) ((D+1)^bound b) h ∧
      ∀ i, ∃ z : Streams, P.ConstMod z ∧ nSeq * (s i - h i - z) ∈ P.nullSpace := by
  obtain ⟨f,u,v,hF,hU,hV,he⟩ := r.far hp
  let w : P.Parts b D s f u v := ⟨hF,hU,hV,he⟩
  obtain ⟨p,hp₁,hp₂⟩ := P.projection
  let p' : P.Split := ⟨p,hp₁,hp₂⟩
  obtain ⟨u',hu,hu'⟩ := r.arch w hp p'
  obtain ⟨v',hv,hv'⟩ := r.torsion w p'
  have h₁ := hF.mono_height ((height_far D b).trans (bound_far D b))
  have h₂ := hu.mono_height (bound_arch D b)
  have h₃ := hv.mono_height (bound_far D b)
  refine ⟨_, ((h₁.add h₂).add h₃).mono_size (Nat.le_add_right _ _), fun i ↦ ?_⟩
  refine ⟨_, hv' i, ?_⟩
  rw [he]
  convert hu' i using 1
  ring

end Axis
end GreenNeg.Algebra

namespace GreenNeg.Algebra

open Module Filter Topology

noncomputable def wrap (H : ℕ) : Streams →+ UnitAddCircle where
  toFun x := (x H : UnitAddCircle)
  map_zero' := AddCircle.coe_zero _
  map_add' x y := AddCircle.coe_add _ (x H) (y H)

lemma wrap_norm (H : ℕ) (x : Streams) :
    ‖wrap H x‖ = |x H - round (x H)| := UnitAddCircle.norm_eq

lemma wrap_zero (H : ℕ) (x : Streams) : wrap H x = 0 ↔ ∃ m : ℤ, x H = m := by
  change ((x H : ℝ) : UnitAddCircle) = 0 ↔ _
  rw [AddCircle.coe_eq_zero_iff]
  simp only [zsmul_eq_mul, mul_one, eq_comm (a := x H)]

lemma wrap_mul (H m : ℕ) (x y : Streams) (hm : x H = (m:ℝ)) :
    wrap H (x*y) = m • wrap H y := by
  change (((x H * y H : ℝ)) : UnitAddCircle) = m • (y H : UnitAddCircle)
  rw [← AddCircle.coe_nsmul,nsmul_eq_mul,hm]

variable {n b D : ℕ} {α β : ℝ}

noncomputable def wrapped (x : Fin n → Streams) (H : ℕ) : Fin n → UnitAddCircle :=
  fun i ↦ wrap H (x i)

lemma wrapped_surj (s : ℕ → Fin n → UnitAddCircle) :
    ∃ x : Fin n → Streams, ∀ H, wrapped x H = s H := by
  have surj : ∀ y : UnitAddCircle, ∃ r : ℝ, (r:UnitAddCircle) = y := by
    rintro ⟨r⟩
    exact ⟨r,rfl⟩
  choose u hu using surj
  exact ⟨fun i H ↦ u (s H i), fun H ↦ funext fun i ↦ hu _⟩

lemma wrapped_mix (M : Fin n → Fin b → ℤ) (x : Fin b → Streams) (i : Fin n) (H : ℕ) :
    wrap H (mix M x i) = mix M (wrapped x H) i :=
  mix_map M x (wrap H) i

lemma wrap_factor (j : Fin 3) (H : ℕ) (s t : Streams)
    (he : c H • wrap H t = wrap H s) :
    wrap H (factors α β j * s) = a α β H j.succ • wrap H t := by
  fin_cases j
  · change wrap H (hSeq*s) = (c H * H) • wrap H t
    rw [wrap_mul H H hSeq s rfl, ← he, smul_smul, Nat.mul_comm]
  · change wrap H (hMul α*s) = (c H * ⌊α*H⌋₊) • wrap H t
    rw [wrap_mul H ⌊α * H⌋₊ (hMul α) s rfl, ← he, smul_smul, Nat.mul_comm]
  · change wrap H (hMul β*s) = (c H * ⌊β*H⌋₊) • wrap H t
    rw [wrap_mul H ⌊β * H⌋₊ (hMul β) s rfl, ← he, smul_smul, Nat.mul_comm]

def Fits (α β : ℝ) (D : ℕ) (M : Fin 4 → Fin n → Fin n → ℤ)
    (R : Fin 4 → Fin n → Fin b → ℤ) (H : ℕ)
    (s t : Fin n → UnitAddCircle) (l : Fin b → UnitAddCircle) : Prop :=
  (∀ i, c H • t i = s i) ∧
  ∀ j i, ‖a α β H j • t i - (mix (M j) s i + mix (R j) l i)‖ ≤ (D : ℝ) / N H

def GoodBox (b D H : ℕ) (s : Fin n → UnitAddCircle) (ε : ℝ) : Prop :=
  ∃ θ : Fin (bound b) → UnitAddCircle, ∀ i, ∃ w : Fin (bound b) → ℤ,
    (∀ j, (w j).natAbs ≤ (D+1)^bound b) ∧
    ‖s i - ∑ j, w j • θ j‖ ≤ ε / N H

namespace Axis

variable {P : Axis}

lemma small_error (u : Streams) (hu : ∀ᶠ H in P.l, ‖wrap H u‖ ≤ (D:ℝ)/N H) :
    ∃ e, P.Err D e ∧ P.ConstMod (u - e) := by
  let e : Streams := fun H ↦ u H - round (u H)
  refine ⟨e, ?_, ?_⟩
  · filter_upwards [hu] with H hH
    rw [wrap_norm] at hH
    change |u H - round (u H)| ≤ (D:ℝ)/nSeq H at hH
    rw [Pi.mul_apply,abs_mul,abs_of_pos (nSeq_pos H),mul_comm]
    exact (le_div_iff₀ (nSeq_pos H)).mp hH
  · exact Eventually.of_forall fun H ↦ ⟨round (u H),by simp [e]⟩

lemma relations_of_fits (M : Fin 4 → Fin n → Fin n → ℤ)
    (R : Fin 4 → Fin n → Fin b → ℤ) (s t : Fin n → Streams) (l : Fin b → Streams)
    (hM : ∀ j i, ∑ k, (M j i k).natAbs ≤ D)
    (hR : ∀ j i, ∑ k, (R j i k).natAbs ≤ D)
    (h : ∀ᶠ H in P.l, Fits α β D M R H (wrapped s H) (wrapped t H) (wrapped l H)) :
    Nonempty (P.Relations α β b D s) := by
  refine ⟨⟨M, hM, fun j ↦ mix (R j) l, fun j ↦ packed_mix _ _ (hR j), ?_, ?_⟩⟩
  · intro i
    have hh : ∀ᶠ H in P.l,
        ‖wrap H (t i - (mix (M 0) s i + mix (R 0) l i))‖ ≤ (D:ℝ)/N H := by
      filter_upwards [h] with H hH
      rw [map_sub,map_add,wrapped_mix,wrapped_mix]
      have h0 := hH.2 0 i
      rw [show a α β H 0 = 1 from rfl,one_smul] at h0
      exact h0
    obtain ⟨e,he,hz⟩ := small_error _ hh
    refine ⟨e,he,?_⟩
    filter_upwards [h,hz] with H hH hz'
    have hw := (wrap_zero H _).mpr hz'
    rw [map_sub,map_sub,sub_eq_zero,sub_eq_iff_eq_add',← map_add] at hw
    apply (wrap_zero H _).mp
    rw [map_sub,sub_eq_zero,wrap_mul H (c H) cSeq _ rfl,← hw]
    exact (hH.1 i).symm
  · intro j i
    have hh : ∀ᶠ H in P.l,
        ‖wrap H (factors α β j * s i - mix (M j.succ) s i - mix (R j.succ) l i)‖ ≤
          (D:ℝ)/N H := by
      filter_upwards [h] with H hH
      rw [map_sub,map_sub,wrap_factor j H _ (t i) (hH.1 i),wrapped_mix,wrapped_mix,sub_sub]
      exact hH.2 _ _
    obtain ⟨e,he,hz⟩ := small_error _ hh
    exact ⟨e,he,Den.of_constMod hz⟩

lemma negligible_mod {x z : Streams} (hz : P.ConstMod z) (hx : nSeq * (x-z) ∈ P.nullSpace)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ H in P.l, ‖wrap H x‖ ≤ ε / N H := by
  change Tendsto (nSeq * (x-z)) P.l (𝓝 0) at hx
  filter_upwards [hz,Metric.tendsto_nhds.mp hx ε hε] with H hz' h
  obtain ⟨m,hm⟩ := hz'
  rw [Real.dist_eq,sub_zero,Pi.mul_apply,Pi.sub_apply,hm,
    abs_mul,abs_of_pos (nSeq_pos H),mul_comm] at h
  rw [wrap_norm]
  exact (round_le _ _).trans ((le_div_iff₀ (nSeq_pos H)).mpr h.le)

lemma to_box {s : Fin n → Streams} (r : P.Relations α β b D s)
    (hp : GoodPair α β) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ H in P.l, GoodBox b D H (wrapped s H) ε := by
  obtain ⟨f, ⟨θ,R,hR,hf⟩,ht⟩ := r.compress hp
  have hall : ∀ᶠ H in P.l, ∀ i, ‖wrap H (s i - f i)‖ ≤ ε / N H := by
    rw [Filter.eventually_all]
    intro i
    obtain ⟨z,hz,hz'⟩ := ht i
    exact negligible_mod hz hz' hε
  filter_upwards [hall] with H hH
  refine ⟨wrapped θ H, fun i ↦ ⟨R i, hR i, ?_⟩⟩
  have hi := hH i
  rw [map_sub,hf,map_sum] at hi
  simp only [map_zsmul] at hi
  exact hi

end Axis
end GreenNeg.Algebra

namespace GreenNeg.Algebra

open Module Filter Topology

/-- A failure for arbitrarily large H supplies real sequences of counterexamples
along the filter of bad indices. The sequence decomposition gives the required
box eventually along that same filter. -/
theorem GoodPair.compression {α β : ℝ} (hp : GoodPair α β) : Compression α β := by
  intro b
  refine ⟨bound b, bound_pos b, ?_⟩
  intro D n M R hM hR ε hε
  let bad (H : ℕ) := ∃ (s t : Fin n → UnitAddCircle) (l : Fin b → UnitAddCircle),
    Fits α β D M R H s t l ∧ ¬ GoodBox b D H s ε
  by_contra hfail
  have hbad : ∃ᶠ H in atTop, bad H := by
    apply (Filter.not_eventually.mp hfail).mono
    intro H hH
    by_contra h
    exact hH (fun s t l h₁ h₂ ↦
      Classical.byContradiction fun hn ↦ h ⟨s,t,l,⟨h₁,h₂⟩,hn⟩)
  let P : Axis := ⟨atTop ⊓ 𝓟 {H | bad H}, inf_le_left⟩
  have hP : P.l.NeBot := Filter.frequently_iff_neBot.mp hbad
  have hev : ∀ᶠ H in P.l, bad H :=
    Filter.eventually_inf_principal.mpr (Eventually.of_forall fun _ h ↦ h)
  have hchoose : ∀ H : ℕ, ∃ (s t : Fin n → UnitAddCircle) (l : Fin b → UnitAddCircle),
      bad H → Fits α β D M R H s t l ∧ ¬ GoodBox b D H s ε := by
    intro H
    by_cases hH : bad H
    · obtain ⟨s,t,l,h⟩ := hH
      exact ⟨s,t,l,fun _ ↦ h⟩
    exact ⟨0,0,0,fun h ↦ (hH h).elim⟩
  choose s t l hs using hchoose
  obtain ⟨s',hs'⟩ := wrapped_surj s
  obtain ⟨t',ht'⟩ := wrapped_surj t
  obtain ⟨l',hl'⟩ := wrapped_surj l
  have hfit : ∀ᶠ H in P.l, Fits α β D M R H (wrapped s' H) (wrapped t' H) (wrapped l' H) := by
    filter_upwards [hev] with H hH
    rw [hs',ht',hl']
    exact (hs H hH).1
  obtain ⟨r⟩ := Axis.relations_of_fits M R s' t' l' hM hR hfit
  obtain ⟨H,hH,hbox⟩ := (hev.and (Axis.to_box r hp hε)).exists
  rw [hs'] at hbox
  exact (hs H hH).2 hbox

end GreenNeg.Algebra

/- ## 8. Applying compression on the circle

There are only finitely many integer matrices at fixed dimensions and
coefficient bounds. We can therefore choose H uniformly over these matrices.
The difference between the shifts at t and (1 − c)t recovers c t, so the
resulting approximation holds on the entire support of p.
-/

noncomputable section
open Finset Filter
open scoped Classical BigOperators
namespace GreenNeg

variable {m q N n b D K : ℕ} [NeZero m]

def Approx (θ : Fin K → UnitAddCircle) (B : ℕ) (ε : ℝ) (x : UnitAddCircle) : Prop :=
  ∃ w : Fin K → ℤ, (∀ j, (w j).natAbs ≤ B) ∧ ‖x - ∑ j, w j • θ j‖ ≤ ε

def CompressAt (K D n b H : ℕ) (α β : ℝ) : Prop :=
  ∀ (M : Fin 4 → Fin n → Fin n → ℤ) (R : Fin 4 → Fin n → Fin b → ℤ),
    (∀ j i, ∑ k, (M j i k).natAbs ≤ D) →
    (∀ j i, ∑ k, (R j i k).natAbs ≤ D) →
    ∀ (s t : Fin n → UnitAddCircle) (l : Fin b → UnitAddCircle),
    (∀ i, Algebra.c H • t i = s i) →
    (∀ j i, ‖Algebra.a α β H j • t i -
        ((∑ k, M j i k • s k) + (∑ k, R j i k • l k))‖ ≤ (D : ℝ) / Algebra.N H) →
    ∃ θ : Fin K → UnitAddCircle, ∀ i, Approx θ ((D+1)^K) (1 / Algebra.N H) (s i)

lemma finite_rows (n k D : ℕ) :
    {M : Fin 4 → Fin n → Fin k → ℤ | ∀ j i, ∑ t, (M j i t).natAbs ≤ D}.Finite := by
  have h : {M : Fin 4 → Fin n → Fin k → ℤ |
      ∀ j i t, M j i t ∈ Set.Icc (-(D:ℤ)) (D:ℤ)}.Finite :=
    Set.Finite.pi' fun _ => Set.Finite.pi' fun _ =>
      Set.Finite.pi' fun _ => Set.finite_Icc _ _
  apply h.subset
  intro M hM j i t
  have ha := (single_le_sum (f:=fun t => (M j i t).natAbs)
    (fun _ _ => Nat.zero_le _) (mem_univ t)).trans (hM j i)
  rw [Set.mem_Icc]
  omega

lemma compress_uniform {α β : ℝ} (h : Algebra.Compression α β) (b : ℕ) :
    ∃ K, 1 ≤ K ∧ ∀ D n, ∀ᶠ H in atTop, CompressAt K D n b H α β := by
  obtain ⟨K,hK,h⟩ := h b
  refine ⟨K,hK,fun D n => ?_⟩
  have aux : ∀ᶠ H in atTop, ∀ M ∈ {M : Fin 4 → Fin n → Fin n → ℤ |
      ∀ j i, ∑ t, (M j i t).natAbs ≤ D}, ∀ R ∈ {R : Fin 4 → Fin n → Fin b → ℤ |
      ∀ j i, ∑ t, (R j i t).natAbs ≤ D},
      ∀ (s t : Fin n → UnitAddCircle) (l : Fin b → UnitAddCircle),
        (∀ i, Algebra.c H • t i = s i) →
        (∀ j i, ‖Algebra.a α β H j • t i -
          ((∑ k, M j i k • s k) + (∑ k, R j i k • l k))‖ ≤ (D : ℝ) / Algebra.N H) →
        ∃ θ : Fin K → UnitAddCircle, ∀ i, Approx θ ((D+1)^K) (1 / Algebra.N H) (s i) := by
    exact (eventually_all_finite (finite_rows n n D)).mpr fun M hM =>
      (eventually_all_finite (finite_rows n b D)).mpr fun R hR =>
        h D n M R hM hR 1 one_pos
  exact aux.mono fun _ hx M R hM hR => hx M hM R hR

lemma near_circle {x : ZMod m} (hm : m = q*N) (hx : Near (q*D) x) :
    ‖ZMod.toAddCircle x‖ ≤ (D:ℝ)/N := by
  obtain ⟨z,hz,rfl⟩ := hx
  have hp : 0 < q*N := hm ▸ NeZero.pos m
  have hq : (0:ℝ) < q := by exact_mod_cast (Nat.pos_of_mul_pos_right hp)
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  rw [ZMod.toAddCircle_intCast, UnitAddCircle.norm_eq]
  calc
    _ ≤ |(z:ℝ) / m| := by simpa using round_le ((z:ℝ) / m) 0
    _ = (z.natAbs:ℝ) / (m:ℝ) := by rw [abs_div, abs_of_pos hm', Nat.cast_natAbs, Int.cast_abs]
    _ ≤ (↑(q*D):ℝ) / (m:ℝ) := by gcongr
    _ = (D:ℝ)/N := by
      rw [hm, Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ hq.ne']

lemma block_circle {z : Fin n → ZMod m} {x l : ZMod m} (hm : m = q*N)
    (h : Block q D z (x-l)) :
    ∃ v : Fin n → ℤ, (∑ i, (v i).natAbs) ≤ D ∧
      ‖ZMod.toAddCircle x - ((∑ i, v i • ZMod.toAddCircle (z i)) +
         ZMod.toAddCircle l)‖ ≤ (D:ℝ)/N := by
  obtain ⟨v,hv,hn⟩ := h
  refine ⟨v,hv,?_⟩
  have hx := near_circle hm hn
  rw [map_sub,map_sub,map_sum] at hx
  simp only [map_zsmul] at hx
  rwa [add_comm, ← sub_sub]

def modularRow (α β : ℝ) (H : ℕ) (m : ℕ) (j : Fin 4) : ZMod m :=
  (Algebra.a α β H j : ZMod m)

lemma char_nsmul (a : ℕ) (t : ZMod m) :
    a • ZMod.toAddCircle t = ZMod.toAddCircle ((a:ZMod m)*t) := by
  rw [← map_nsmul, nsmul_eq_mul]

lemma compressed_base {α β : ℝ} {H : ℕ} (hm : m = q * Algebra.N H)
    (hD : 1 ≤ D) (hC : CompressAt K D n b H α β)
    {p : ZMod m → ℝ} {z : Fin n → ZMod m} {l : Fin b → ZMod m}
    (h : Traces q D (modularRow α β H m) (Algebra.c H : ZMod m) p z l) :
    ∃ θ : Fin K → UnitAddCircle, ∀ i,
      Approx θ ((D+1)^K) (1 / Algebra.N H) (ZMod.toAddCircle (z i)) := by
  choose t ht ht' _ using (fun i => h.2 (z i) (h.1 i))
  choose idx hidx using (fun j i => ht' i j)
  choose M hM hM' using (fun j i => block_circle hm (hidx j i))
  let R := fun (j : Fin 4) (i : Fin n) (k : Fin b) =>
    if idx j i = k then (1:ℤ) else 0
  have hR (j : Fin 4) (i : Fin n) : ∑ k, (R j i k).natAbs ≤ D := by
    simpa [R,apply_ite] using hD
  apply hC M R hM hR (fun i => ZMod.toAddCircle (z i))
    (fun i => ZMod.toAddCircle (t i)) (fun k => ZMod.toAddCircle (l k))
  · intro i; rw [char_nsmul, ht]
  · intro j i
    have he : ∑ k, R j i k • ZMod.toAddCircle (l k) = ZMod.toAddCircle (l (idx j i)) := by
      simp [R,ite_smul]
    rw [he, char_nsmul]
    exact hM' _ _

lemma Approx.sub {θ : Fin K → UnitAddCircle} {x y : UnitAddCircle} {ε : ℝ}
    (hx : Approx θ D ε x) (hy : Approx θ D ε y) :
    Approx θ (D+D) (ε+ε) (x-y) := by
  obtain ⟨u,hu,hux⟩ := hx
  obtain ⟨v,hv,hvy⟩ := hy
  refine ⟨fun i => u i - v i,fun i =>
    (Int.natAbs_sub_le _ _).trans (Nat.add_le_add (hu i) (hv i)),?_⟩
  simp only [sub_smul,sum_sub_distrib]
  rw [sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans (add_le_add hux hvy)

lemma Approx.mono {θ : Fin K → UnitAddCircle} {x : UnitAddCircle} {ε ε' : ℝ} {B : ℕ}
    (hx : Approx θ D ε x) (h : D ≤ B) (he : ε ≤ ε') : Approx θ B ε' x := by
  obtain ⟨u,hu,hx⟩ := hx
  exact ⟨u,fun i => (hu i).trans h,hx.trans he⟩

lemma Approx.lin {θ : Fin K → UnitAddCircle} {x : Fin n → UnitAddCircle}
    {ε : ℝ} {B : ℕ} (he : 0 ≤ ε)
    (hx : ∀ i, Approx θ B ε (x i)) (v : Fin n → ℤ) (hv : (∑ i, (v i).natAbs) ≤ D) :
    Approx θ (D*B) ((D:ℝ)*ε) (∑ i, v i • x i) := by
  choose w hw hw' using hx
  refine ⟨fun j => ∑ i, v i * w i j, ?_, ?_⟩
  · intro j
    refine (Int.natAbs_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ i, (v i).natAbs * B := sum_le_sum fun i _ => by
        rw [Int.natAbs_mul]; exact Nat.mul_le_mul_left _ (hw _ _)
      _ ≤ _ := by rw [← sum_mul]; exact Nat.mul_le_mul_right _ hv
  · simp only [sum_smul,mul_smul]
    rw [sum_comm (f:=fun j i => v i • w i j • θ j)]
    simp_rw [sum_zsmul, ← sum_sub_distrib, ← smul_sub]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ i, ((v i).natAbs:ℝ) * ε := sum_le_sum fun i _ => by
        apply (norm_zsmul_le _ _).trans
        rw [Int.norm_eq_abs, Nat.cast_natAbs, Int.cast_abs]
        exact mul_le_mul_of_nonneg_left (hw' _) (abs_nonneg _)
      _ ≤ _ := by
        rw [← sum_mul,← Nat.cast_sum]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hv) he

lemma Approx.offset {θ : Fin K → UnitAddCircle} {x y : UnitAddCircle}
    {ε ε' : ℝ} {B : ℕ} (h : Approx θ B ε y)
    (l : Fin b → UnitAddCircle) (j : Fin b)
    (hx : ‖x - (y + l j)‖ ≤ ε') :
    Approx (Fin.append θ l) (B+1) (ε'+ε) x := by
  obtain ⟨v,hv,hv'⟩ := h
  let z := fun i : Fin b => if j = i then (1:ℤ) else 0
  refine ⟨Fin.append v z, ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · rw [Fin.append_left]; exact Nat.le_succ_of_le (hv _)
    · rw [Fin.append_right]
      unfold z
      split <;> simp
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left,Fin.append_right]
    have hz : ∑ i, z i • l i = l j := by simp [z,ite_smul]
    rw [hz, show x - ((∑ i, v i • θ i) + l j) =
        (x - (y + l j)) + (y - ∑ i, v i • θ i) by abel]
    exact (norm_add_le _ _).trans (add_le_add hx hv')

lemma approximate_trace {α β : ℝ} {H : ℕ} (hm : m = q * Algebra.N H)
    (hD : 1 ≤ D) (hC : CompressAt K D n b H α β)
    {p : ZMod m → ℝ} {z : Fin n → ZMod m} {l : Fin b → ZMod m}
    (h : Traces q D (modularRow α β H m) (Algebra.c H : ZMod m) p z l) :
    ∃ θ : Fin (K+b) → UnitAddCircle, ∀ s, 0 < p s →
      Approx θ (4*(D+1)^(K+1)) ((4*D:ℝ) / Algebra.N H) (ZMod.toAddCircle s) := by
  obtain ⟨θ,hθ⟩ := compressed_base hm hD hC h
  let l' := fun i => ZMod.toAddCircle (l i)
  refine ⟨Fin.append θ l', fun s hs => ?_⟩
  obtain ⟨t,ht,ht',ht''⟩ := h.2 s hs
  let B := (D+1)^K
  let ε := (D:ℝ) / Algebra.N H
  have ha (x : ZMod m) (hx : ∃ i, Block q D z (x - l i)) :
      Approx (Fin.append θ l') (D * B + 1) (ε + (D:ℝ) * (1 / Algebra.N H))
        (ZMod.toAddCircle x) := by
    obtain ⟨j,hj⟩ := hx
    obtain ⟨v,hv,hv'⟩ := block_circle hm hj
    exact (Approx.lin (by positivity) hθ v hv).offset l' j hv'
  have he := (ha _ (ht' 0)).sub (ha _ ht'')
  rw [← map_sub, sub_mul, sub_sub_cancel, ht] at he
  refine he.mono ?_ ?_
  · have hb : 1 ≤ (D+1)^K := one_le_pow₀ (by omega)
    unfold B
    rw [pow_succ]
    nlinarith
  · unfold ε
    exact le_of_eq (by ring)

lemma approximate_power {α β : ℝ} {H L : ℕ} (hm : m = q * Algebra.N H)
    (hL : 2 ≤ L) (hC : CompressAt K (2*L^29) n b H α β)
    {p : ZMod m → ℝ} {z : Fin n → ZMod m} {l : Fin b → ZMod m}
    (h : Traces q (2*L^29) (modularRow α β H m) (Algebra.c H : ZMod m) p z l) :
    ∃ θ : Fin (K+b) → UnitAddCircle, ∀ s, 0 < p s →
      Approx θ (L^(2+31*(K+1))) ((L:ℝ)^(2+31*(K+1)) / Algebra.N H)
        (ZMod.toAddCircle s) := by
  have h1 : 1 ≤ L^29 := one_le_pow₀ (by omega)
  have hD : 2*L^29+1 ≤ L^31 := by
    rw [show 31 = 2+29 by rfl, pow_add]
    nlinarith [Nat.mul_le_mul_right (L^29) (show 4 ≤ L^2 by nlinarith)]
  have hB : 4*(2*L^29+1)^(K+1) ≤ L^(2+31*(K+1)) := by
    rw [pow_add L 2, pow_mul L]
    exact Nat.mul_le_mul (by nlinarith) (Nat.pow_le_pow_left hD _)
  obtain ⟨θ,hθ⟩ := approximate_trace hm (by omega) hC h
  refine ⟨θ,fun s hs => (hθ s hs).mono hB ?_⟩
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hx : 4*(2*L^29) ≤ L^(2+31*(K+1)) :=
    le_trans (Nat.mul_le_mul_left 4 ((Nat.le_succ _).trans
      (Nat.le_self_pow (by omega : K+1 ≠ 0) (2*L^29+1)))) hB
  exact_mod_cast hx

end GreenNeg
end

/- ## 9. Concentration contradicts detection

Put g = 1 − Wave p. The p-average of the energies is twice the average of
g with weights w², where w = ψ (1 − g/(L²+1))^(L³). Pigeonholing the
generators gives many integers where all the supported phases are small.
On these integers g is small. Their proportion costs only a power of L,
while the weight decreases exponentially in L where g exceeds any larger
fixed threshold. Thus the average energy falls below the detection bound.
-/

noncomputable section
open Filter Finset
open scoped BigOperators
namespace GreenNeg

/-- A family with large energy on the support of p cannot have a fixed
number of generators with polynomially bounded coefficients and errors. -/
def GibbsSpec : Prop :=
  ∀ (K A : ℕ) (δ : ℝ), 0 < δ →
  ∀ᶠ L : ℕ in atTop, ∀ (q N m : ℕ) [NeZero m], 1 ≤ N → m = q * N → 16 ≤ q →
    ∀ (ψ p : ZMod m → ℝ),
      (∀ x, 0 ≤ ψ x) → (∀ x, ψ x ≤ 1) →
      (∀ x, Near (N/4) x → ψ x = 1) → (∀ x, ¬ Near N x → ψ x = 0) →
      (∀ s, 0 ≤ p s) → (∑ s, p s) = 1 →
      (∀ s, 0 < p s → δ < Energy (Weight L ψ p) s) →
      ∀ θ : Fin K → UnitAddCircle,
      (∀ s, 0 < p s → ∃ w : Fin K → ℤ, (∀ j, (w j).natAbs ≤ L^A) ∧
        ‖ZMod.toAddCircle s - ∑ j, w j • θ j‖ ≤ (L:ℝ)^A / (N:ℝ)) → False

end GreenNeg
end

noncomputable section
open Finset Filter
open scoped BigOperators Classical
namespace GreenNeg.Gibbs

/- A pigeonhole argument gives many small integers at which all the
generators have small phase. Compression then controls every frequency in
the support of p, including the accumulated approximation errors. -/

/-- Divide the additive circle into B cells of diameter at most 1/B. -/
lemma circle_cells {B : ℕ} (hB : 4 ≤ B) :
    ∃ f : UnitAddCircle → Fin B,
      ∀ x y, f x = f y → ‖x-y‖ ≤ 1 / (B:ℝ) := by
  have hb : (4:ℝ) ≤ B := by exact_mod_cast hB
  have hb' : (0:ℝ) < B := by linarith
  let v (x : UnitAddCircle) : ℝ := (AddCircle.equivIco (1:ℝ) 0 x).val
  have hv (x : UnitAddCircle) : 0 ≤ v x ∧ v x < 1 := by
    simpa only [Set.mem_Ico,zero_add,v] using (AddCircle.equivIco (1:ℝ) 0 x).property
  have hvB (x) : 0 ≤ (B:ℝ) * v x := mul_nonneg hb'.le (hv x).1
  have hf (x) : ⌊(B:ℝ) * v x⌋₊ < B := by
    rw [Nat.floor_lt (hvB _)]
    exact mul_lt_of_lt_one_right hb' (hv x).2
  refine ⟨fun x => ⟨_,hf x⟩, ?_⟩
  intro x y he
  have hfl : ⌊(B:ℝ) * v x⌋₊ = ⌊(B:ℝ) * v y⌋₊ := congrArg Fin.val he
  have hx := Nat.floor_le (hvB x)
  have hy := Nat.floor_le (hvB y)
  have hxx := Nat.lt_floor_add_one ((B:ℝ) * v x)
  have hyy := Nat.lt_floor_add_one ((B:ℝ) * v y)
  rw [hfl] at hx hxx
  have hd : |v x - v y| ≤ 1 / (B:ℝ) := by
    rw [abs_le]
    constructor
    · rw [neg_le, le_div_iff₀ hb']
      linarith
    · rw [le_div_iff₀ hb']
      linarith
  have hd' : |v x - v y| ≤ |(1:ℝ)| / 2 := by
    refine hd.trans ?_
    rw [abs_one, div_le_div_iff₀ hb' (by norm_num)]
    linarith
  have heq : ((v x - v y : ℝ) : UnitAddCircle) = x-y := by
    rw [AddCircle.coe_sub, AddCircle.coe_equivIco, AddCircle.coe_equivIco]
  rw [← heq, (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr hd']
  exact hd

lemma large_bohr (N : ℕ) {K B : ℕ} (hB : 4 ≤ B) (θ : Fin K → UnitAddCircle) :
    ∃ T : Finset ℕ, N ≤ B^(K+1)*T.card ∧
      ∀ x ∈ T, x ≤ N/B ∧ ∀ j, ‖x • θ j‖ ≤ 1/(B:ℝ) := by
  obtain ⟨f,hf⟩ := circle_cells hB
  let g (x : ℕ) (j : Fin K) := f (x • θ j)
  have hB0 : 0 < B := by omega
  have hh : (univ : Finset (Fin K → Fin B)).card * (N/B/B^K) < (range (N/B+1)).card := by
    rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, card_range]
    exact Nat.lt_succ_of_le (Nat.mul_div_le _ _)
  obtain ⟨y,_,hy⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := g) (fun _ _ => mem_univ _) hh
  let S := (range (N/B+1)).filter (fun x => g x = y)
  have huv : N/B/B^K < S.card := hy
  have hs : S.Nonempty := Finset.card_pos.mp (Nat.zero_lt_of_lt huv)
  let x₀ := S.min' hs
  have hmin : ∀ x ∈ S, x₀ ≤ x := fun _ hx => Finset.min'_le _ _ hx
  have h0 : x₀ ∈ S := Finset.min'_mem _ _
  have h0' : g x₀ = y := (Finset.mem_filter.mp h0).2
  have hinj : Set.InjOn (fun x => x-x₀) (S : Set ℕ) := by
    intro x hx y hy hxy
    have h1 := hmin x hx
    have h2 := hmin y hy
    dsimp only at hxy
    omega
  refine ⟨S.image fun x => x-x₀, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hinj]
    rw [Nat.div_lt_iff_lt_mul (pow_pos hB0 K), Nat.div_lt_iff_lt_mul hB0] at huv
    exact (le_of_lt huv).trans_eq (by ring)
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨hxr,hxe⟩ := mem_filter.mp hx
    rw [mem_range] at hxr
    refine ⟨by omega, ?_⟩
    intro j
    rw [show (x-x₀) • θ j = x • θ j - x₀ • θ j by
      rw [eq_sub_iff_add_eq, ← add_smul, Nat.sub_add_cancel (hmin _ hx)]]
    exact hf _ _ (congrFun (hxe.trans h0'.symm) j)

lemma norm_zsmul_natAbs (w : ℤ) (x : UnitAddCircle) :
    ‖w • x‖ ≤ (w.natAbs : ℝ)*‖x‖ := by
  rw [Nat.cast_natAbs, Int.cast_abs, ← Int.norm_eq_abs]
  exact norm_zsmul_le _ _

lemma norm_compressed {K A N L x : ℕ} (hL : 0 < L) (hN : 0 < N)
    (θ : Fin K → UnitAddCircle) (w : Fin K → ℤ) (z : UnitAddCircle)
    (hx : x ≤ N / L^(A+1)) (hT : ∀ j, ‖x • θ j‖ ≤ 1 / (L^(A+1):ℕ))
    (hw : ∀ i, (w i).natAbs ≤ L^A)
    (hz : ‖z - ∑ i, w i • θ i‖ ≤ (L:ℝ)^A / N) :
    ‖x • z‖ ≤ ((K:ℝ)+1)/L := by
  have hL' : 0 < (L:ℝ) := Nat.cast_pos.mpr hL
  have hN' : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have h1 : ‖x • (z - ∑ i, w i • θ i)‖ ≤ 1/(L:ℝ) := by
    refine norm_nsmul_le.trans ((mul_le_mul_of_nonneg_left hz (by positivity)).trans ?_)
    have hx' : (x:ℝ) * L^(A+1) ≤ N := by
      exact_mod_cast (Nat.le_div_iff_mul_le (by positivity)).mp hx
    rw [← mul_div_assoc,div_le_div_iff₀ hN' hL', mul_assoc,← pow_succ,one_mul]
    exact hx'
  have h2 : ‖x • ∑ i, w i • θ i‖ ≤ (K:ℝ)/L := by
    rw [Finset.smul_sum]
    calc
      _ ≤ ∑ _ : Fin K, 1/(L:ℝ) := by
        apply norm_sum_le_of_le
        intro j _
        rw [smul_comm x (w j)]
        refine (norm_zsmul_natAbs _ _).trans ?_
        calc
          _ ≤ (L:ℝ)^A * (1/(L^(A+1):ℕ)) := mul_le_mul
              (by exact_mod_cast hw j) (hT j) (norm_nonneg _) (by positivity)
          _ = _ := by push_cast; rw [pow_succ]; field_simp
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
  rw [smul_sub] at h1
  rw [add_div]
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add h1 h2).trans_eq (add_comm _ _))

lemma circle_re {ρ : ℝ} (hρ : 0 < ρ) : ∃ ε : ℝ, 0 < ε ∧
    ∀ (m : ℕ) [NeZero m] (s : ZMod m), ‖ZMod.toAddCircle s‖ < ε →
         1 - (ZMod.stdAddChar s).re ≤ ρ := by
  let r := fun z : UnitAddCircle => ((AddCircle.toCircle z : Circle) : ℂ).re
  have h : Continuous r := Complex.continuous_re.comp
    (continuous_subtype_val.comp AddCircle.continuous_toCircle)
  obtain ⟨ε,he,hv⟩ := Metric.continuousAt_iff.mp (h.continuousAt (x := 0)) ρ hρ
  refine ⟨ε,he,?_⟩
  intro m hNZ s hs
  have hb := hv (x := ZMod.toAddCircle s) (by rwa [dist_zero_right])
  have hr : r 0 = 1 := by simp [r,AddCircle.toCircle_zero]
  have hx : r (ZMod.toAddCircle s) = (ZMod.stdAddChar s).re := rfl
  rw [Real.dist_eq,hr,hx] at hb
  linarith [(abs_lt.mp hb).1]

lemma compressed_wave {K A N L m x : ℕ} [NeZero m] (hL : 0 < L) (hN : 0 < N)
    (θ : Fin K → UnitAddCircle) (p : ZMod m → ℝ)
    (hp : ∀ s, 0 ≤ p s) (hP : (∑ s, p s) = 1)
    (hx : x ≤ N / L^(A+1)) (hT : ∀ j, ‖x • θ j‖ ≤ 1 / (L^(A+1):ℕ))
    (hs : ∀ s, 0 < p s → ∃ w : Fin K → ℤ, (∀ j, (w j).natAbs ≤ L^A) ∧
        ‖ZMod.toAddCircle s - ∑ j, w j • θ j‖ ≤ (L:ℝ)^A / (N:ℝ))
    {ρ ε : ℝ} (hε : ((K:ℝ)+1)/L < ε)
    (hr : ∀ s : ZMod m, ‖ZMod.toAddCircle s‖ < ε → 1 - (ZMod.stdAddChar s).re ≤ ρ) :
    1 - Wave p (x : ZMod m) ≤ ρ := by
  rw [Wave, ← hP, ← Finset.sum_sub_distrib]
  refine le_trans ?_ (le_of_eq (show (∑ s, p s * ρ) = ρ by rw [← sum_mul,hP,one_mul]))
  apply sum_le_sum
  intro s _
  rcases (hp s).eq_or_lt with h|h
  · simp [← h]
  obtain ⟨w,hw,hz⟩ := hs s h
  have hbar := (norm_compressed hL hN θ w _ hx hT hw hz).trans_lt hε
  rw [← map_nsmul, nsmul_eq_mul'] at hbar
  simpa only [mul_sub, mul_one] using mul_le_mul_of_nonneg_left (hr _ hbar) h.le

end GreenNeg.Gibbs
end

noncomputable section
open Finset Filter
open scoped BigOperators Classical
namespace GreenNeg.Gibbs

/- Write g = 1 - Wave p. On the interval where the cutoff equals one, the
squared weight is at least level L ρ when g ≤ ρ. Wherever g ≥ 2ρ, it is at
most (level L ρ)^2. The extra factor decays faster than any fixed power. -/

def level (L : ℕ) (ρ : ℝ) : ℝ := (1 - ρ / ((L:ℝ)^2 + 1))^(L^3*2)

lemma level_base {L : ℕ} {ρ : ℝ} (hL : 2 ≤ L) (hρ : ρ ≤ 1) :
    0 < 1 - ρ / ((L:ℝ)^2 + 1) := by
  have hL' : (2:ℝ) ≤ L := by exact_mod_cast hL
  rw [sub_pos, div_lt_iff₀ (by positivity)]
  nlinarith

lemma level_pos {L : ℕ} {ρ : ℝ} (hL : 2 ≤ L) (hρ : ρ ≤ 1) :
    0 < level L ρ := pow_pos (level_base hL hρ) _

lemma level_upper {L : ℕ} {ρ : ℝ} (hL : 2 ≤ L) (hρ : 0 < ρ) (hρ' : ρ ≤ 1) :
    level L ρ ≤ Real.exp (-ρ * L) := by
  have hL' : (2:ℝ) ≤ L := by exact_mod_cast hL
  let v := ρ / ((L:ℝ)^2 + 1)
  have ht : 1 - v ≤ Real.exp (-v) := by linarith [Real.add_one_le_exp (-v)]
  refine (pow_le_pow_left₀ (level_base hL hρ').le ht (L^3*2)).trans ?_
  rw [← Real.exp_nat_mul, Real.exp_le_exp]
  have hx : (ρ:ℝ) * L ≤ ((L:ℝ)^3*2) * v := by
    rw [show v = ρ / ((L:ℝ)^2+1) by rfl, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    have hs : (1:ℝ) ≤ (L:ℝ)^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hs (show 0 ≤ ρ * L by positivity)]
  push_cast
  linarith

lemma level_poly_small (A : ℕ) {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1) :
    ∀ᶠ L : ℕ in atTop, 12 * ((L:ℝ)^A * level L ρ) < ρ := by
  have ht : Tendsto (fun L : ℕ => (L:ℝ)^A * Real.exp (-ρ * L)) atTop (nhds 0) := by
    simpa only [Function.comp_def,Real.rpow_natCast] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero A ρ hρ).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (2:ℕ), ht.eventually (gt_mem_nhds
      (show 0 < ρ / 12 by positivity))] with L hL h
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (level_upper hL hρ hρ') (by positivity))
      (show (0:ℝ) ≤ 12 by norm_num)).trans_lt (by linarith)

variable {m : ℕ} [NeZero m]

lemma avg_energy (p w : ZMod m → ℝ) (hP : (∑ s, p s) = 1) :
    (∑ s, p s * Energy w s) =
     (2 * ∑ x, w x^2 * (1 - Wave p x)) / SqTotal w := by
  have he (v : ZMod m) : ‖1 - ZMod.stdAddChar v‖^2 = 2 * (1 - (ZMod.stdAddChar v).re) := by
    rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_one, one_mul, Complex.conj_re,
        Complex.normSq_eq_norm_sq, char_norm]
    ring
  simp only [Energy, ← mul_div_assoc, ← sum_div, mul_sum, he]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  calc
    _ = ∑ s, 2 * (w x ^ 2 * (p s - p s*(ZMod.stdAddChar (s*x)).re)) :=
      Finset.sum_congr rfl fun s _ => by ring
    _ = _ := by rw [← mul_sum,← mul_sum,sum_sub_distrib,hP,Wave]

lemma avg_lower {δ : ℝ} (p w : ZMod m → ℝ) (hp : ∀ s, 0 ≤ p s) (hP : (∑ s, p s) = 1)
    (hall : ∀ s, 0 < p s → δ < Energy w s) :
    δ ≤ ∑ s, p s * Energy w s := by
  calc
    _ = ∑ s, p s * δ := by rw [←sum_mul,hP,one_mul]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro s _
      rcases (hp s).eq_or_lt with h|h
      · simp [← h]
      · exact mul_le_mul_of_nonneg_left (hall s h).le h.le

lemma card_near (N : ℕ) :
    (univ.filter fun x : ZMod m => Near N x).card ≤ 2*N+1 := by
  let I := Finset.Icc (-(N:ℤ)) (N:ℤ)
  have ht : (univ.filter fun x : ZMod m => Near N x) ⊆ I.image (fun z : ℤ => (z:ZMod m)) := by
    intro x hx
    obtain ⟨z,hz,he⟩ := (mem_filter.mp hx).2
    exact mem_image.mpr ⟨z, mem_Icc.mpr (by omega), he.symm⟩
  refine (card_le_card ht).trans (card_image_le.trans ?_)
  rw [show I = Finset.Icc (-(N:ℤ)) (N:ℤ) by rfl, Int.card_Icc]
  omega

lemma weight_good {ρ : ℝ} (hρ' : ρ ≤ 1) {L : ℕ} (hL : 2 ≤ L)
    (ψ p : ZMod m → ℝ) (x : ZMod m) (he : ψ x = 1) (hgood : 1 - Wave p x ≤ ρ) :
    level L ρ ≤ (Weight L ψ p x)^2 := by
  rw [Weight,he,one_mul,←pow_mul]
  exact pow_le_pow_left₀ (level_base hL hρ').le
    (sub_le_sub_left (div_le_div_of_nonneg_right hgood (by positivity)) _) _

lemma weight_bad {ρ : ℝ} {L : ℕ} (hL : 2 ≤ L)
    (ψ p : ZMod m → ℝ) (h0 : ∀ x, 0 ≤ ψ x) (h1 : ∀ x, ψ x ≤ 1)
    (hp : ∀ s, 0 ≤ p s) (hP : (∑ s, p s) = 1)
    (x : ZMod m) (hbad : 2*ρ ≤ 1 - Wave p x) :
    (Weight L ψ p x)^2 ≤ (level L ρ)^2 := by
  have hf : 0 ≤ 1 - (1 - Wave p x) / ((L:ℝ)^2 + 1) :=
    le_trans (by norm_num) (Mass.factor_bounds hL (Mass.wave_abs p hp hP x)).1
  have ht : 1 - (1 - Wave p x) / ((L:ℝ)^2 + 1) ≤ (1 - ρ / ((L:ℝ)^2 + 1)) ^ 2 := by
    have h := div_le_div_of_nonneg_right hbad (show 0 ≤ (L:ℝ)^2+1 by positivity)
    rw [mul_div_assoc] at h
    nlinarith [sq_nonneg (ρ / ((L:ℝ)^2 + 1))]
  rw [Weight, mul_pow,←pow_mul]
  refine (mul_le_of_le_one_left (pow_nonneg hf _) (pow_le_one₀ (h0 x) (h1 x))).trans ?_
  unfold level
  rw [← pow_mul, mul_comm (L^3*2) 2, pow_mul _ 2]
  exact pow_le_pow_left₀ hf ht (L^3*2)

lemma weighted_wave_bound {N L : ℕ} (hN : 1 ≤ N) (hL : 2 ≤ L) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (ψ p : ZMod m → ℝ) (h0 : ∀ x, 0 ≤ ψ x) (h1 : ∀ x, ψ x ≤ 1)
    (hvan : ∀ x, ¬ Near N x → ψ x = 0)
    (hp : ∀ s, 0 ≤ p s) (hP : (∑ s, p s) = 1) :
    (2 * ∑ x, Weight L ψ p x^2 * (1 - Wave p x)) ≤
       4*ρ*SqTotal (Weight L ψ p) + 12*N*(level L ρ)^2 := by
  let w := Weight L ψ p
  let u := level L ρ
  have pointwise (x : ZMod m) :
      2 * (w x ^ 2 * (1 - Wave p x)) ≤ 4*ρ*w x^2 + (if Near N x then 4*u^2 else 0) := by
    by_cases hx : Near N x
    · rw [ite_eq_left hx]
      by_cases hv : 2*ρ ≤ 1 - Wave p x
      · have ha : 1 - Wave p x ≤ 2 := by linarith [(abs_le.mp (Mass.wave_abs p hp hP x)).1]
        have hb : w x^2 ≤ u^2 := weight_bad hL ψ p h0 h1 hp hP x hv
        have hw : 0 ≤ ρ := hρ0
        nlinarith [mul_le_mul_of_nonneg_left ha (sq_nonneg (w x)), mul_nonneg hw (sq_nonneg (w x))]
      · nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge hv) (sq_nonneg (w x))]
    · have hw : w x = 0 := by simp [w,Weight,hvan x hx]
      simp [hw,hx]
  have hsum := Finset.sum_le_sum (s := univ) fun x _ => pointwise x
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at hsum
  refine hsum.trans (add_le_add le_rfl ?_)
  have hcard : ((univ.filter (fun x : ZMod m => Near N x)).card : ℝ) ≤ 3 * (N:ℝ) := by
    exact_mod_cast (card_near (m := m) N).trans (show 2*N+1 ≤ 3*N by omega)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

lemma many_weights {K A N L : ℕ} (hL : 4 ≤ L) (hN : 1 ≤ N) (hm : N ≤ m)
    (ψ p : ZMod m → ℝ) (hψ : ∀ x, Near (N/4) x → ψ x = 1)
    (hp : ∀ s, 0 ≤ p s) (hP : (∑ s, p s) = 1)
    (θ : Fin K → UnitAddCircle)
    (hs : ∀ s, 0 < p s → ∃ w : Fin K → ℤ, (∀ j, (w j).natAbs ≤ L^A) ∧
        ‖ZMod.toAddCircle s - ∑ j, w j • θ j‖ ≤ (L:ℝ)^A / (N:ℝ))
    {ρ ε : ℝ} (hρ : ρ ≤ 1) (hε : ((K:ℝ)+1)/L < ε)
    (hr : ∀ s : ZMod m, ‖ZMod.toAddCircle s‖ < ε → 1 - (ZMod.stdAddChar s).re ≤ ρ) :
    (N:ℝ) * level L ρ ≤ (L:ℝ)^((A+1)*(K+1)) * SqTotal (Weight L ψ p) := by
  have hL' : 2 ≤ L := by omega
  have hB : 4 ≤ L^(A+1) := hL.trans ((pow_one L).symm.le.trans
    (Nat.pow_le_pow_right (by omega) (by omega)))
  obtain ⟨T,ht,hT⟩ := large_bohr N hB θ
  have hb (x : ℕ) (hx : x ∈ T) : x ≤ N/4 :=
    (hT x hx).1.trans (Nat.div_le_div_left hB (by decide))
  have hval (x : ℕ) (hx : x ∈ T) : (x : ZMod m).val = x :=
    ZMod.val_natCast_of_lt (by have := hb x hx; omega)
  have hi : Set.InjOn (fun x : ℕ => (x:ZMod m)) T := by
    intro x hx y hy e
    exact (hval x hx).symm.trans ((congrArg ZMod.val e).trans (hval y hy))
  have hg (x : ℕ) (hx : x ∈ T) :
      level L ρ ≤ Weight L ψ p (x:ZMod m)^2 := by
    have hnear : Near (N/4) (x:ZMod m) :=
      ⟨(x:ℤ), by simpa using hb x hx, (Int.cast_natCast x).symm⟩
    exact weight_good hρ hL' ψ p _ (hψ _ hnear)
      (compressed_wave (by omega) hN θ p hp hP (hT x hx).1 (hT x hx).2 hs hε hr)
  have hm' : (T.card:ℝ) * level L ρ ≤ SqTotal (Weight L ψ p) := by
    calc
      _ = ∑ _ ∈ T, level L ρ := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ x ∈ T, Weight L ψ p (x:ZMod m)^2 := Finset.sum_le_sum hg
      _ = ∑ x ∈ T.image (fun y : ℕ => (y:ZMod m)), Weight L ψ p x^2 :=
        (sum_image (f:=fun x => Weight L ψ p x^2) hi).symm
      _ ≤ _ := sum_le_univ_sum_of_nonneg fun x => sq_nonneg _
  have hn' : (N:ℝ) ≤ (L:ℝ)^((A+1)*(K+1)) * T.card := by
    rw [pow_mul]
    exact_mod_cast ht
  exact (mul_le_mul_of_nonneg_right hn' (level_pos hL' hρ).le).trans
    ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left hm' (by positivity)))

end GreenNeg.Gibbs
end

noncomputable section
open Finset Filter
open scoped BigOperators Classical
namespace GreenNeg

/- The p-average of the energies equals twice the weighted average of g.
The low-phase set forces this below δ for large L if the compression bound
holds. This contradicts detection on the support of p. -/

open Gibbs

theorem gibbs : GibbsSpec := by
  intro K A δ hδ
  let ρ := min 1 (δ/8)
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hρ' : ρ ≤ 1 := min_le_left _ _
  have hd : 5 * ρ < δ := by linarith [show ρ ≤ δ/8 from min_le_right _ _]
  obtain ⟨ε,hε,hr⟩ := circle_re hρ
  have ht : Tendsto (fun L : ℕ => ((K:ℝ)+1)/L) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (4:ℕ), ht.eventually (gt_mem_nhds hε),
    level_poly_small ((A+1)*(K+1)) hρ hρ'] with L hL he hpL
  intro q N m hNZ hN hm hq ψ p h0 h1 hψ hv hp hP hall θ hs
  have hL' : 2 ≤ L := by omega
  have hnm : N ≤ m := hm ▸ Nat.le_mul_of_pos_left N (by omega : 0 < q)
  let w := Weight L ψ p
  let C := (L:ℝ)^((A+1)*(K+1))
  let U := level L ρ
  have hU : 0 < U := level_pos hL' hρ'
  have hw : 0 < SqTotal w :=
    lt_of_lt_of_le (by have hNp : 0 < (N:ℝ) := Nat.cast_pos.mpr hN; positivity)
    (Mass.weight_lower hL' hnm ψ p hψ hp hP)
  have hW : (N:ℝ) * U ≤ C * SqTotal w :=
    many_weights hL hN hnm ψ p hψ hp hP θ hs hρ' he (hr m)
  have hB : 12 * (N:ℝ) * U^2 ≤ ρ * SqTotal w := by
    calc
      _ = 12 * U * (N * U) := by ring
      _ ≤ 12 * U * (C * SqTotal w) := mul_le_mul_of_nonneg_left hW (by positivity)
      _ = 12 * (C*U) * SqTotal w := by ring
      _ ≤ ρ * SqTotal w := mul_le_mul_of_nonneg_right (le_of_lt hpL) hw.le
  have hav := avg_lower p w hp hP hall
  rw [avg_energy p w hP, le_div_iff₀ hw] at hav
  have hq' : δ * SqTotal w ≤ 4*ρ*SqTotal w + 12 * (N:ℝ) * U^2 :=
    hav.trans (weighted_wave_bound hN hL' hρ.le ψ p h0 h1 hv hp hP)
  linarith only [hq',hB,mul_lt_mul_of_pos_right hd hw]

end GreenNeg
end

/- ## 10. Assembling the bounds

First fix the number of colours. The energy threshold controls the number of
offsets, which controls the compression exponent. We can now choose L and
then let H tend to infinity. These choices precede the colouring.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Classical
namespace GreenNeg

lemma N_large : Tendsto Algebra.N atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop (b+1)] with H h
  have hH : 0 < H := by omega
  refine le_trans (by omega : b ≤ H) ?_
  unfold Algebra.N Algebra.c
  exact (Nat.le_self_pow hH.ne' H).trans
    ((Nat.self_le_factorial _).trans (Nat.le_self_pow (by decide : 3 ≠ 0) _))

lemma N_grid_large (L : ℕ) :
    ∀ᶠ H : ℕ in atTop, 4*(Algebra.c H * H + 1)*L^40 < Algebra.N H := by
  filter_upwards [eventually_ge_atTop (8*L^40+2)] with H h
  have hc : H ≤ Algebra.c H :=
    (Nat.le_self_pow (by omega : H ≠ 0) H).trans (Nat.self_le_factorial _)
  set C := Algebra.c H
  have hC : 0 < C := by omega
  change 4*(C*H + 1)*L^40 < C^3
  calc
    _ ≤ 4*(C*C + C*C)*L^40 := by gcongr; nlinarith
    _ = C^2 * (8*L^40) := by ring
    _ < C^2 * C := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    _ = _ := by ring

end GreenNeg
end

noncomputable section
open Finset Filter
open scoped BigOperators Classical
namespace GreenNeg

/-- For fixed r, all sufficiently large H give a row without vanishing nonempty
subsums for which every r-colouring admits a positive monochromatic solution. -/
theorem force_family {α β : ℝ} (hp : Algebra.GoodPair α β)
    (r : ℕ) (hr : 1 ≤ r) :
    ∀ᶠ H : ℕ in atTop,
      (∀ I : Finset ((Fin 4 × Fin 4) × Bool), I.Nonempty →
        ∑ i ∈ I, Algebra.Row α β H i ≠ 0) ∧
      ∀ col : ℕ → Fin r, ∃ x : ((Fin 4 × Fin 4) × Bool) → ℕ,
        (∀ i, 0 < x i) ∧ (∀ i j, col (x i) = col (x j)) ∧
        ∑ i, Algebra.Row α β H i * (x i : ℤ) = 0 := by
  obtain ⟨δ,hδ,hsel⟩ := select_probability massSpec pairedDetection (r+r) (by omega)
  let b := ⌈((r+r:ℕ):ℝ)/δ⌉₊
  obtain ⟨K,_,hc⟩ := compress_uniform hp.compression b
  have hcon := gibbs (K+b) (2+31*(K+1)) δ hδ
  obtain ⟨L,⟨η,hη,hs⟩,hg,hL⟩ := (hsel.and (hcon.and (eventually_ge_atTop 2))).exists
  have hscale := hc (2*L^29) ⌈1/η⌉₊
  filter_upwards [hp.clean, N_large.eventually hs, hscale, N_grid_large L,
    eventually_ge_atTop 2] with H hclean hselection hcomp hN hH
  refine ⟨hclean, fun col => ?_⟩
  by_contra hav
  let q := 128*Algebra.c H*H
  let m := q*Algebra.N H
  have hA : 0 < Algebra.c H * H := Nat.mul_pos (Nat.factorial_pos _) (by omega)
  have hq : q = 128*(Algebra.c H*H) := Nat.mul_assoc _ _ _
  have hq' : 16 ≤ q := by rw [hq]; omega
  have hN' : 0 < Algebra.N H := Nat.pow_pos (Nat.factorial_pos _)
  let : NeZero m := ⟨(Nat.mul_pos (by omega : 0 < q) hN').ne'⟩
  have hgrid : GridOK q L (modularRow α β H m 1) := by
    change GridOK q L (↑(Algebra.c H * H) : ZMod m)
    exact grid_lemma hA hq rfl hN
  obtain ⟨E,hE,hav'⟩ := sign_lift (m:=m) hp hH rfl col hav
  have hzero : modularRow α β H m 0 = 1 := by simp [modularRow, Algebra.a]
  obtain ⟨ψ,p,⟨hψ0,hψ1,hψ2,hψ3⟩,hp0,hp1,hw,h⟩ :=
    hselection m q rfl hq' _ _ hzero hgrid E hE hav'
  obtain ⟨henergy,z,l,ht⟩ :=
    select_traces hL (by omega : 0 < q) hδ hη _ _ ψ p E hp0 hp1 hw h
  obtain ⟨θ,hθ⟩ := approximate_power (m := m) (q := q) rfl hL hcomp ht
  exact hg q (Algebra.N H) m hN' rfl hq' ψ p hψ0 hψ1 hψ2 hψ3 hp0 hp1 henergy θ hθ

end GreenNeg
end

/- ## 11. The minimum number of colours

We prove that the set defining `Green21.minColours` is nonempty for the
constructed equations. Consequently its natural-number infimum is attained.
Reindexing by `Fin 32` preserves both subsums and monochromatic solutions.
-/

namespace GreenNeg

open Finset

/-- For a nonempty coefficient list without a vanishing subsum, the set in
    the definition of minColours is nonempty. Colour by the first nonzero
    digit in base p, using p larger than the absolute value of every subsum. -/
lemma finite_colour_exists {k : ℕ} [Nonempty (Fin k)] {a : Fin k → ℤ}
    (ha : ¬ Green21.RadoCondition a) :
    ∃ r : ℕ, ∃ col : ℕ → Fin r, ∀ x : Fin k → ℕ, (∀ i, 0 < x i) →
      (∀ i j, col (x i) = col (x j)) → ∑ i, a i * x i ≠ 0 := by
  classical
  let mag (I : Finset (Fin k)) := (∑ i ∈ I, a i).natAbs
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (univ.sup mag + 1)
  let : Fact p.Prime := ⟨hprime⟩
  let unit (n : ℕ) := n / p ^ n.factorization p
  let col (n : ℕ) : Fin p := (ZMod.finEquiv p).symm (unit n : ZMod p)
  refine ⟨p, col, ?_⟩
  intro x hx hc hz
  let v (i : Fin k) := (x i).factorization p
  obtain ⟨i₀,_,hi⟩ := Finset.exists_min_image univ v univ_nonempty
  let J := univ.filter (fun i => v i = v i₀)
  have hJ : J.Nonempty := ⟨i₀, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  let y (i) := p^(v i - v i₀) * unit (x i)
  have hx' (i) : p ^ v i₀ * y i = x i := by
    unfold y
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (hi i (mem_univ _))]
    exact Nat.ordProj_mul_ordCompl_eq_self _ _
  have hy : ∑ i, a i * (y i:ℤ) = 0 := by
    apply (mul_eq_zero.mp (show ((p^v i₀:ℕ):ℤ) * (∑ i, a i * (y i:ℤ)) = 0 from ?_)).resolve_left
    · have hpp := hprime.pos
      positivity
    · rw [mul_sum, ← hz]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_left_comm, ← Nat.cast_mul, hx']
  let u := (unit (x i₀) : ZMod p)
  have hu : u ≠ 0 := by
    unfold u unit
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_ordCompl hprime (hx i₀).ne'
  have hy' (i) : (y i : ZMod p) = if v i = v i₀ then u else 0 := by
    by_cases he : v i = v i₀
    · rw [ite_eq_left he]
      unfold y
      rw [he, Nat.sub_self, pow_zero, one_mul]
      exact (ZMod.finEquiv p).symm.injective (hc i i₀)
    · rw [ite_eq_right he]
      have hv := hi i (mem_univ _)
      have hn : v i - v i₀ ≠ 0 := by omega
      unfold y
      rw [Nat.cast_mul, Nat.cast_pow, ZMod.natCast_self, zero_pow hn, zero_mul]
  have hmod : ((∑ i ∈ J, a i : ℤ) : ZMod p) = 0 := by
    have hmod' := congrArg (fun z : ℤ => (z:ZMod p)) hy
    apply (mul_eq_zero.mp (show ((∑ i ∈ J, a i : ℤ) : ZMod p) * u = 0 from ?_)).resolve_right hu
    rw [Int.cast_sum, sum_mul, sum_filter]
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, hy', mul_ite, mul_zero,
      Int.cast_zero] using hmod'
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hmod
  have hlt : mag J < p := lt_of_le_of_lt (Finset.le_sup (f:=mag) (mem_univ J)) hp
  have hzero := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
    (by rw [Int.natAbs_natCast]; exact hlt)
  exact ha ⟨J, hJ, hzero⟩

end GreenNeg

namespace Green21

/-- At the fixed arity 32, the minimum number of avoiding colours is unbounded. -/
theorem unbounded_32 (r : ℕ) :
    ∃ a : Fin 32 → ℤ, ¬ RadoCondition a ∧ r < minColours a := by
  classical
  obtain ⟨α, β, hp⟩ := GreenNeg.Algebra.exists_goodPair
  obtain ⟨H, ha, hcol⟩ := (GreenNeg.force_family hp (r+1) (Nat.succ_pos _)).exists
  let ι := (Fin 4 × Fin 4) × Bool
  let e : Fin 32 ≃ ι := (Fintype.equivFinOfCardEq (show Fintype.card ι = 32 by
    simp [ι])).symm
  let a : ι → ℤ := GreenNeg.Algebra.Row α β H
  let b : Fin 32 → ℤ := a ∘ e
  have hb : ¬ RadoCondition b := by
    rintro ⟨I,hI,hs⟩
    apply ha (I.image e) (hI.image e)
    rw [Finset.sum_image e.injective.injOn]
    exact hs
  refine ⟨b,hb,lt_of_not_ge fun he => ?_⟩
  have hm : ∃ col : ℕ → Fin (minColours b), ∀ x : Fin 32 → ℕ, (∀ i, 0 < x i) →
      (∀ i j, col (x i) = col (x j)) → ∑ i, b i * x i ≠ 0 := by
    let S : Set ℕ := {r | ∃ col : ℕ → Fin r, ∀ x : Fin 32 → ℕ, (∀ i, 0 < x i) →
      (∀ i j, col (x i) = col (x j)) → ∑ i, b i * x i ≠ 0}
    have hS : S.Nonempty := GreenNeg.finite_colour_exists hb
    exact Nat.sInf_mem (s := S) hS
  obtain ⟨col,havoid⟩ := hm
  have hle : minColours b ≤ r + 1 := he.trans (Nat.le_succ _)
  obtain ⟨x,hx,hmono,hs⟩ := hcol (fun n => Fin.castLE hle (col n))
  apply havoid (fun i => x (e i)) (fun i => hx _)
  · intro i j
    exact Fin.castLE_injective hle (hmono (e i) (e j))
  · exact (e.sum_comp (fun j => a j * (x j:ℤ))).trans hs

/-- Negation of the proposition in Formal Conjectures, Green's Problem 21. -/
theorem not_green_21 :
    ¬ (∃ B : ℕ → ℕ, ∀ (k : ℕ) (a : Fin k → ℤ),
      ¬ RadoCondition a → minColours a ≤ B k) := by
  rintro ⟨B, hB⟩
  obtain ⟨a, ha, h⟩ := unbounded_32 (B 32)
  exact h.not_ge (hB 32 a ha)

end Green21
