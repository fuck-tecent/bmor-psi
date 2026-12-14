import Conjectures.Erdos.Ms19VojtaProductCount.GrowthComparison
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Tactic.Positivity

/-
Adapted from OpenAI, openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Modified for the published arithmetic libraries and explicit proof terms.
-/

-- Scaled Valuations

section

section

namespace OAI.NumberTheory.EffectiveVojta.Transfer

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

structure ReadAt (s x : R) (r : ℝ) : Prop where
  scale_pos : 0 < s
  modest : Modest s x
  eq : st (x / s) = r

namespace ReadAt

variable {s x y : R} {r t : ℝ}

lemma mono (hx : ReadAt s x r) (hy : ReadAt s y t) (h : x ≤ y) : r ≤ t := by
  rw [← hx.eq, ← hy.eq]
  exact hx.modest.limited_div.st_le hy.modest.limited_div
    (div_le_div_of_nonneg_right h hx.scale_pos.le)

lemma lt (hx : ReadAt s x r) (hy : ReadAt s y t) (h : r < t) : x < y :=
  lt_of_not_ge fun he => h.not_ge (hy.mono hx he)

lemma zero (hs : 0 < s) : ReadAt s 0 0 := ⟨hs, .zero, by simp⟩

lemma add (hx : ReadAt s x r) (hy : ReadAt s y t) : ReadAt s (x + y) (r + t) := by
  refine ⟨hx.scale_pos, hx.modest.add hy.modest, ?_⟩
  rw [add_div, hx.modest.limited_div.st_add hy.modest.limited_div, hx.eq, hy.eq]

lemma neg (hx : ReadAt s x r) : ReadAt s (-x) (-r) :=
  ⟨hx.scale_pos, hx.modest.neg, by rw [neg_div, st_neg, hx.eq]⟩

lemma sub (hx : ReadAt s x r) (hy : ReadAt s y t) : ReadAt s (x - y) (r - t) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact hx.add hy.neg

lemma abs (hx : ReadAt s x r) : ReadAt s |x| |r| := by
  refine ⟨hx.scale_pos, hx.modest.abs, ?_⟩
  rw [← hx.eq, ← st_abs, abs_div, abs_of_pos hx.scale_pos]

variable {ι : Type*} {t : Finset ι} {f : ι → R} {g : ι → ℝ}

lemma sup' (ht : t.Nonempty) (h : ∀ i ∈ t, ReadAt s (f i) (g i)) :
    ReadAt s (t.sup' ht f) (t.sup' ht g) := by
  obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup' ht f
  have he' : t.sup' ht g = g i := by
    refine le_antisymm (Finset.sup'_le _ _ ?_) (Finset.le_sup' _ hi)
    exact fun j hj => (h j hj).mono (h i hi) (he ▸ Finset.le_sup' _ hj)
  rw [he, he']
  exact h i hi

lemma sum (hs : 0 < s) (h : ∀ i ∈ t, ReadAt s (f i) (g i)) :
    ReadAt s (∑ i ∈ t, f i) (∑ i ∈ t, g i) := by
  refine ⟨hs, Modest.sum (fun i hi => (h i hi).modest), ?_⟩
  rw [Finset.sum_div, Limited.st_sum (fun i hi => (h i hi).modest.limited_div)]
  exact Finset.sum_congr rfl (fun i hi => (h i hi).eq)

end ReadAt

end OAI.NumberTheory.EffectiveVojta.Transfer

end
end

-- Density Bound

section

section

namespace OAI.NumberTheory.EffectiveVojta.Transfer

variable {A : Type*} [AddCommGroup A] [Lattice A]

def Controlled (d x : A) : Prop := ∃ n : ℕ, |x| ≤ n • d

namespace Controlled

variable {d x y z : A}

lemma of_abs_le (hx : Controlled d x) (hy : |y| ≤ |x|) : Controlled d y :=
  hx.imp fun _ => le_trans hy

variable [IsOrderedAddMonoid A]

lemma zero : Controlled d 0 := ⟨0, by simp⟩

lemma self (hd : 0 ≤ d) : Controlled d d := ⟨1, by simp [abs_of_nonneg hd]⟩

lemma abs (hx : Controlled d x) : Controlled d |x| := hx.of_abs_le (abs_abs _).le

omit [IsOrderedAddMonoid A] in
lemma neg (hx : Controlled d x) : Controlled d (-x) := hx.of_abs_le (abs_neg _).le

lemma of_le (hx : Controlled d x) (hy : 0 ≤ y) (h : y ≤ x) : Controlled d y :=
  hx.of_abs_le (by rw [abs_of_nonneg hy]; exact h.trans (le_abs_self _))

lemma mono {d' : A} (hx : Controlled d x) (h : d ≤ d') : Controlled d' x :=
  hx.imp fun _ hn => hn.trans (nsmul_le_nsmul_right h _)

lemma add (hx : Controlled d x) (hy : Controlled d y) : Controlled d (x + y) := by
  obtain ⟨n, hn⟩ := hx
  obtain ⟨m, hm⟩ := hy
  exact ⟨n + m, by rw [add_nsmul]; exact (abs_add_le x y).trans (add_le_add hn hm)⟩

lemma sub (hx : Controlled d x) (hy : Controlled d y) : Controlled d (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

lemma of_le_of_le (hx : Controlled d x) (hz : Controlled d z) (a : x ≤ y) (b : y ≤ z) :
    Controlled d y := by
  apply (hx.abs.add hz.abs).of_abs_le
  refine le_trans ?_ (le_abs_self _)
  refine sup_le (b.trans ?_) ((neg_le_neg a).trans ?_)
  · exact (le_abs_self z).trans (le_add_of_nonneg_left (abs_nonneg _))
  · exact (neg_le_abs x).trans (le_add_of_nonneg_right (abs_nonneg _))

lemma sup (hx : Controlled d x) (hy : Controlled d y) : Controlled d (x ⊔ y) := by
  refine hx.of_le_of_le (hx.abs.add hy.abs) le_sup_left (sup_le ?_ ?_)
  · exact (le_abs_self x).trans (le_add_of_nonneg_right (abs_nonneg _))
  · exact (le_abs_self y).trans (le_add_of_nonneg_left (abs_nonneg _))

lemma nsmul (hx : Controlled d x) (n : ℕ) : Controlled d (n • x) := by
  induction n with
  | zero => rw [zero_smul]; exact zero
  | succ n ih => rw [succ_nsmul]; exact ih.add hx

variable {ι : Type*} {s : Finset ι} {u : ι → A}

lemma sum (hu : ∀ i ∈ s, Controlled d (u i)) : Controlled d (∑ i ∈ s, u i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero hu

lemma sup' (hs : s.Nonempty) (hu : ∀ i ∈ s, Controlled d (u i)) :
    Controlled d (s.sup' hs u) :=
  Finset.sup'_induction hs u (fun _ h _ => h.sup) hu

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {F : Type*} [FunLike F A R] [AddMonoidHomClass F A R]

omit [IsOrderedAddMonoid A] in
lemma modest (hx : Controlled d x) (f : F) (hf : Monotone f) : Modest (f d) (f x) := by
  obtain ⟨n, hn⟩ := hx
  rw [abs_le'] at hn
  refine ⟨n, ?_⟩
  rw [abs_le', ← nsmul_eq_mul, ← map_nsmul, ← map_neg]
  exact ⟨hf hn.1, hf hn.2⟩

end Controlled

end OAI.NumberTheory.EffectiveVojta.Transfer

end
end

-- Dominating Density

section

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Loeb

structure Costs (R A P : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [AddCommGroup A] [Lattice A] [IsOrderedAddMonoid A] [Module R A] where
  mean : A →ₗ[R] R
  mean_mono : Monotone mean
  eval : P → A →ₗ[R] R
  le : ∀ {x y}, x ≤ y ↔ ∀ v, eval v x ≤ eval v y
  clip : ∀ x b, ∃ y, ∀ v, eval v y = if 0 < eval v b then eval v x else 0
  satCost : ∀ (a : ℕ → A) (r : R),
    (∀ n : ℕ, ∃ d, ∀ i < n, a i ≤ d ∧ mean d ≤ r) →
    ∃ d, ∀ i, a i ≤ d ∧ mean d ≤ r
  satPlace : ∀ (b : ℕ → A), (∀ n : ℕ, ∃ v, ∀ i < n, 0 < eval v (b i)) →
    ∃ v, ∀ i, 0 < eval v (b i)

variable {R A P : Type*}
  [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup A] [Lattice A] [IsOrderedAddMonoid A] [Module R A]
variable (L : Costs R A P)

structure Density where
  d : A
  nonneg : 0 ≤ d
  finite : Limited (L.mean d)

namespace Costs

lemma eval_mono (v : P) : Monotone (L.eval v) :=
  fun _ _ h => L.le.mp h v

lemma eval_nonneg {x : A} (hx : 0 ≤ x) (v : P) : 0 ≤ L.eval v x := by
  simpa only [map_zero] using L.eval_mono v hx

lemma mean_nonneg {x : A} (hx : 0 ≤ x) : 0 ≤ L.mean x := by
  simpa only [map_zero] using L.mean_mono hx

lemma abs_le_iff {x y : A} :
    |x| ≤ y ↔ ∀ v, |L.eval v x| ≤ L.eval v y := by
  rw [abs_le', L.le, L.le, ← forall_and]
  simp only [map_neg, abs_le']

theorem exists_density {ι : Type*} [Countable ι] [Nonempty ι] (x : ι → A)
    (hx : ∀ i, Limited (L.mean |x i|)) {δ : R} (hδ : 0 < δ) (ht : Tiny δ) :
    ∃ D : Density L, ∀ i, Controlled D.d (x i) ∧
      (Tiny (L.mean |x i|) → ∀ v, 0 < L.eval v D.d → Tiny (L.eval v (x i) / L.eval v D.d)) := by
  obtain ⟨f, hf⟩ := exists_surjective_nat ι
  let m (i : ℕ) := (L.mean |x (f i)| + δ) * 2 ^ i
  have hm (i : ℕ) : 0 < m i :=
    mul_pos (add_pos_of_nonneg_of_pos (L.mean_nonneg (abs_nonneg _)) hδ) (by positivity)
  let a (i : ℕ) := (m i)⁻¹ • |x (f i)|
  have ha (i) : 0 ≤ a i := by
    refine L.le.mpr fun v => ?_
    rw [map_zero, map_smul, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr (hm i).le) (L.eval_nonneg (abs_nonneg _) _)
  have hb (i) : L.mean (a i) ≤ 2⁻¹ ^ i := by
    rw [map_smul, smul_eq_mul, inv_mul_le_iff₀ (hm i)]
    dsimp only [m]
    rw [mul_assoc, inv_pow, mul_inv_cancel₀ (by positivity), mul_one]
    exact le_add_of_nonneg_right hδ.le
  obtain ⟨d, hd⟩ := L.satCost a 2 fun n => by
    refine ⟨∑ i ∈ Finset.range n, a i, fun i hi => ⟨?_, ?_⟩⟩
    · exact Finset.single_le_sum (fun j _ => ha j) (Finset.mem_range.mpr hi)
    · rw [map_sum]
      refine (Finset.sum_le_sum (fun j _ => hb j)).trans ?_
      rw [Finset.range_eq_Ico]
      exact (geom_sum_Ico_le_of_lt_one (by positivity) (by norm_num)).trans (by norm_num)
  have hd₀ : 0 ≤ d := (ha 0).trans (hd 0).1
  refine ⟨⟨d, hd₀, (Limited.ofNat 2).of_le (L.mean_nonneg hd₀) (hd 0).2⟩, ?_⟩
  intro j
  obtain ⟨i, rfl⟩ := hf j
  dsimp only
  have he (v : P) : |L.eval v (x (f i))| ≤ m i * L.eval v d := by
    refine (L.abs_le_iff.mp le_rfl v).trans ?_
    have hv := L.eval_mono v (hd i).1
    rwa [map_smul, smul_eq_mul, inv_mul_le_iff₀ (hm i)] at hv
  have h2 : Limited ((2 : R) ^ i) := (Limited.ofNat 2).pow i
  constructor
  · have : Limited (m i) := ((hx _).add ht.limited).mul h2
    obtain ⟨n, hn⟩ := this
    refine ⟨n, L.abs_le_iff.mpr fun v => (he v).trans ?_⟩
    rw [map_nsmul, nsmul_eq_mul]
    gcongr
    · exact L.eval_nonneg hd₀ _
    · exact (le_abs_self _).trans hn
  · intro hl v hv
    have : Tiny (m i) := (hl.add ht).mul_limited h2
    apply this.of_abs_le
    rw [abs_div, abs_of_pos hv, abs_of_pos (hm i), div_le_iff₀ hv]
    exact he v

end Costs

end OAI.NumberTheory.EffectiveVojta.Transfer.Loeb

end
end
end
