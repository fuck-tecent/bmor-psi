import Mathlib
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.BlockLattice
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.BlockSieve

open Finset

namespace BilateralAnchor

private noncomputable def blockCRTScalar (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime) :
    ZMod (∏ p ∈ B, p) ≃+* (∀ p : B, ZMod p.val) := by
  have he : ∏ p : B, p.val = ∏ p ∈ B, p := prod_attach B id
  rw [← he]
  apply ZMod.prodEquivPi (fun p : B => p.val)
  intro p q hpq
  exact (Nat.coprime_primes (hB p.val p.property) (hB q.val q.property)).mpr
    (fun h => hpq (Subtype.ext h))

/-- Decompose the modulus in every coordinate, then collect the coordinates
for each prime into a local vector. -/
noncomputable def blockCRT (ι : Type*) (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime) :
    (ι → ZMod (∏ p ∈ B, p)) ≃ (∀ p : B, ι → ZMod p.val) :=
  (Equiv.piCongrRight (fun _ : ι => (blockCRTScalar B hB).toEquiv)).trans
    (Equiv.piComm (fun (_ : ι) (p : B) => ZMod p.val))

variable {ι : Type*} (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime)

@[simp] theorem blockCRT_intCast (n : ι → ℤ) (p : B) (i : ι) :
    blockCRT ι B hB (fun j => (n j : ZMod (∏ q ∈ B, q))) p i = (n i : ZMod p.val) := by
  change blockCRTScalar B hB (n i : ZMod (∏ q ∈ B, q)) p = _
  rw [map_intCast]
  rfl

/-- Simultaneous solutions of all local conditions, constructed by inverse CRT. -/
noncomputable def blockCRTSet (A : ∀ p : B, Finset (ι → ZMod p.val)) :
    Finset (ι → ZMod (∏ p ∈ B, p)) :=
  (Fintype.piFinset A).map (blockCRT ι B hB).symm.toEmbedding

theorem blockCRTSet_card (A : ∀ p : B, Finset (ι → ZMod p.val)) :
    (blockCRTSet B hB A).card = ∏ p : B, (A p).card := by
  rw [blockCRTSet, card_map, Fintype.card_piFinset]

theorem mem_blockCRTSet (A : ∀ p : B, Finset (ι → ZMod p.val))
    (x : ι → ZMod (∏ p ∈ B, p)) :
    x ∈ blockCRTSet B hB A ↔ ∀ p : B, blockCRT ι B hB x p ∈ A p := by
  rw [blockCRTSet, mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa only [Equiv.toEmbedding_apply, Equiv.apply_symm_apply] using
      Fintype.mem_piFinset.mp hy
  · intro h
    exact ⟨_, Fintype.mem_piFinset.mpr h, (blockCRT ι B hB).symm_apply_apply x⟩

theorem mem_blockCRTSet_intCast (A : ∀ p : B, Finset (ι → ZMod p.val)) (n : ι → ℤ) :
    (fun i => (n i : ZMod (∏ p ∈ B, p))) ∈ blockCRTSet B hB A ↔
      ∀ p : B, (fun i => (n i : ZMod p.val)) ∈ A p := by
  rw [mem_blockCRTSet]
  refine forall_congr' fun p => ?_
  rw [show blockCRT ι B hB (fun i => (n i : ZMod (∏ q ∈ B, q))) p =
    (fun i => (n i : ZMod p.val)) from funext (blockCRT_intCast B hB n p)]

theorem blockCRT_card [Fintype ι] [DecidableEq ι] [NeZero (∏ p ∈ B, p)]
    (A : ∀ p : B, Finset (ι → ZMod p.val)) :
    (univ.filter fun x : ι → ZMod (∏ p ∈ B, p) =>
      ∀ p : B, blockCRT ι B hB x p ∈ A p).card = ∏ p : B, (A p).card := by
  rw [← blockCRTSet_card B hB A]
  congr 1
  ext x
  rw [mem_filter, mem_blockCRTSet, and_iff_right (mem_univ x)]

end BilateralAnchor

open Finset

namespace BilateralAnchor

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- Count lattice points satisfying simultaneous local tests. CRT factors
the main term, while the error only depends on the faces and the modulus. -/
theorem block_crt_count (b l u : κ → ℤ) (c : κ → ι → ℤ) (L : ℕ)
    (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime)
    (hne : ∀ j, ∃ i, c j i ≠ 0) (hc : ∀ j, ∑ i, |c j i| ≤ (L : ℤ))
    (K : Finset (ι → ℤ)) (I : Finset ℤ)
    (hk : ∀ n, n ∈ K ↔ ∀ j, b j + ∑ i, c j i * n i ∈ Icc (l j) (u j))
    (hK : ∀ n ∈ K, ∀ i, n i ∈ I)
    (A : ∀ p : B, Finset (ι → ZMod p.val)) :
    |(∑ n ∈ K, if ∀ p : B, (fun i => (n i : ZMod p.val)) ∈ A p then (1 : ℝ) else 0) -
      K.card * (∏ p : B, (A p).card / (p.val : ℝ)^(Fintype.card ι))| ≤
      ((Fintype.card κ * (2 * (L * ∏ p ∈ B, p) * I.card^(Fintype.card ι-1)) : ℕ) : ℝ) := by
  let Q := ∏ p ∈ B, p
  let : NeZero Q := ⟨prod_ne_zero_iff.mpr fun p hp => (hB p hp).ne_zero⟩
  let f : (ι → ZMod Q) → ℝ := fun x => if x ∈ blockCRTSet B hB A then 1 else 0
  have hf (x) : 0 ≤ f x ∧ f x ≤ 1 := by unfold f; split <;> simp
  have hn (n : ι → ℤ) : f (fun i => (n i : ZMod Q)) =
      if ∀ p : B, (fun i => (n i : ZMod p.val)) ∈ A p then (1 : ℝ) else 0 := by
    unfold f
    exact if_congr (mem_blockCRTSet_intCast B hB A n) rfl rfl
  have hs : ∑ x, f x = ((blockCRTSet B hB A).card : ℝ) := by
    simp [f]
  have hmain : (∑ x, f x) / (Fintype.card (ι → ZMod Q) : ℝ) =
      ∏ p : B, (A p).card / (p.val : ℝ)^(Fintype.card ι) := by
    have he : ∏ p : B, p.val = Q := prod_attach B id
    have heR : ∏ p : B, (p.val : ℝ) = Q := by rw [← Nat.cast_prod, he]
    rw [hs, blockCRTSet_card, Fintype.card_fun, ZMod.card, Nat.cast_pow,
      Nat.cast_prod, prod_div_distrib, prod_pow, heR]
  have h := block_discrepancy b l u c L Q hne hc K I hk hK f hf
  simpa only [hn, hmain] using h

end BilateralAnchor

open Finset
open scoped Classical

namespace BilateralAnchor

private theorem block_fiber {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [Fintype G] [Fintype H] [DecidableEq H] (f : G →+ H)
    (hf : Function.Surjective f) (a : H) :
    (univ.filter fun x => f x = a).card * Fintype.card H = Fintype.card G := by
  have h := sum_card_fiberwise_eq_card_filter univ univ f
  rw [sum_const_nat (m := (univ.filter fun x => f x = a).card)
    (fun b _ => AddMonoidHom.card_fiber_eq_of_mem_range f (hf b) (hf a))] at h
  rw [Nat.mul_comm]
  simpa using h

variable {ι F : Type*} [Fintype ι] [Field F]

private def blockLin (c : ι → F) : (ι → F) →+ F where
  toFun n := ∑ k, c k * n k
  map_zero' := by simp
  map_add' x y := by simp [mul_add, sum_add_distrib]

private theorem blockLin_single (c : ι → F) (i : ι) (x : F) :
    blockLin c (fun k => if k = i then x else 0) = c i * x := by
  change (∑ k, c k * (if k = i then x else 0)) = c i * x
  simp [mul_ite]

variable [Fintype F]

/-- A nonconstant affine form vanishes on one field-sized fraction
of the ambient finite vector space. -/
theorem block_single (c : ι → F) (b : F) (i : ι) (h : c i ≠ 0) :
    (univ.filter fun n : ι → F => b + ∑ k, c k * n k = 0).card *
        Fintype.card F = Fintype.card (ι → F) := by
  have hs : Function.Surjective (blockLin c) := by
    intro y
    refine ⟨fun k => if k = i then y / c i else 0, ?_⟩
    rw [blockLin_single]
    field_simp
  have heq : (univ.filter fun n : ι → F => b + ∑ k, c k * n k = 0) =
      (univ.filter fun n => blockLin c n = -b) := by
    refine filter_congr fun n _ => ?_
    change b + blockLin c n = 0 ↔ blockLin c n = -b
    rw [eq_neg_iff_add_eq_zero, add_comm]
  rw [heq]
  exact block_fiber _ hs (-b)

/-- A nonzero minor supplies an explicit right inverse for a pair of
linear forms. Thus every pair of affine offsets has the same fiber size. -/
theorem block_pair (c d : ι → F) (b e : F) (i j : ι)
    (h : c i * d j - c j * d i ≠ 0) :
    (univ.filter fun n : ι → F =>
      (b + ∑ k, c k * n k = 0) ∧ (e + ∑ k, d k * n k = 0)).card *
        Fintype.card F ^ 2 = Fintype.card (ι → F) := by
  let f := (blockLin c).prod (blockLin d)
  have hs : Function.Surjective f := by
    rintro ⟨x, y⟩
    let u := (x * d j - c j * y) / (c i * d j - c j * d i)
    let v := (c i * y - x * d i) / (c i * d j - c j * d i)
    refine ⟨(fun k => if k = i then u else 0) + (fun k => if k = j then v else 0), ?_⟩
    apply Prod.ext
    · change blockLin c _ = x
      rw [map_add, blockLin_single, blockLin_single]
      unfold u v
      rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff h]
      ring
    · change blockLin d _ = y
      rw [map_add, blockLin_single, blockLin_single]
      unfold u v
      rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff h]
      ring
  have heq : (univ.filter fun n : ι → F =>
        (b + ∑ k, c k * n k = 0) ∧ (e + ∑ k, d k * n k = 0)) =
      (univ.filter fun n => f n = (-b, -e)) := by
    refine filter_congr fun n _ => ?_
    change b + blockLin c n = 0 ∧ e + blockLin d n = 0 ↔
      (blockLin c n, blockLin d n) = (-b, -e)
    rw [Prod.mk.injEq, eq_neg_iff_add_eq_zero, eq_neg_iff_add_eq_zero, add_comm b, add_comm e]
  rw [heq, sq, ← Fintype.card_prod]
  exact block_fiber _ hs (-b, -e)

end BilateralAnchor

open Finset MeasureTheory
open scoped Classical ENNReal

namespace BilateralAnchor

/-- Normalized counting measure on the finite block. -/
noncomputable def blockProb (Ω : Type*) [Fintype Ω] [MeasurableSpace Ω] : Measure Ω :=
  (Fintype.card Ω : ℝ≥0∞)⁻¹ • Measure.count

variable {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

instance blockProb_isProbabilityMeasure [Nonempty Ω] : IsProbabilityMeasure (blockProb Ω) where
  measure_univ := by
    have h : Measure.count (Set.univ : Set Ω) = (Fintype.card Ω : ℝ≥0∞) := by
      simpa only [coe_univ, card_univ] using Measure.count_apply_finset (univ : Finset Ω)
    rw [blockProb, smul_apply, smul_eq_mul, h]
    exact ENNReal.inv_mul_cancel (by positivity) (by finiteness)

theorem blockProb_real (A : Set Ω) :
    (blockProb Ω).real A =
      ((univ.filter fun t => t ∈ A).card : ℝ) / Fintype.card Ω := by
  have h : Measure.count A = ((univ.filter fun t => t ∈ A).card : ℝ≥0∞) := by
    simpa using Measure.count_apply_finset (univ.filter fun t => t ∈ A)
  rw [measureReal_def, blockProb, smul_apply, smul_eq_mul, h, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast, div_eq_mul_inv, mul_comm]

theorem blockProb_integral (f : Ω → ℝ) :
    (∫ w, f w ∂blockProb Ω) = (∑ w, f w) / Fintype.card Ω := by
  rw [blockProb, integral_smul_measure, integral_count, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, smul_eq_mul, div_eq_mul_inv, mul_comm]

end BilateralAnchor

namespace BilateralAnchor

/-- Columns are a₀,a₁,b₀,b₁,c₀,c₁. Rows are grouped by the forms
−12b−6c, 12a+6c, 6a−6b, a+b+c, with lexicographic binary indices. -/
def boxCoeffs : Fin 20 → Fin 6 → ℤ :=
  ![![ 0,  0, -12,   0, -6,  0],
    ![ 0,  0, -12,   0,  0, -6],
    ![ 0,  0,   0, -12, -6,  0],
    ![ 0,  0,   0, -12,  0, -6],
    ![12,  0,   0,   0,  6,  0],
    ![12,  0,   0,   0,  0,  6],
    ![ 0, 12,   0,   0,  6,  0],
    ![ 0, 12,   0,   0,  0,  6],
    ![ 6,  0,  -6,   0,  0,  0],
    ![ 6,  0,   0,  -6,  0,  0],
    ![ 0,  6,  -6,   0,  0,  0],
    ![ 0,  6,   0,  -6,  0,  0],
    ![ 1,  0,   1,   0,  1,  0],
    ![ 1,  0,   1,   0,  0,  1],
    ![ 1,  0,   0,   1,  1,  0],
    ![ 1,  0,   0,   1,  0,  1],
    ![ 0,  1,   1,   0,  1,  0],
    ![ 0,  1,   1,   0,  0,  1],
    ![ 0,  1,   0,   1,  1,  0],
    ![ 0,  1,   0,   1,  0,  1]]

def boxMinor (i j : Fin 20) (s t : Fin 6) : ℤ :=
  boxCoeffs i s * boxCoeffs j t - boxCoeffs i t * boxCoeffs j s

set_option maxHeartbeats 10000000 in
theorem box_minor (i j : Fin 20) (hij : i ≠ j) :
    ∃ s t, |boxMinor i j s t| ∈ ({1,6,12,36,72,144} : Finset ℤ) := by
  revert i j
  decide +kernel

private theorem box_minor_dvd {z : ℤ}
    (hz : |z| ∈ ({1,6,12,36,72,144} : Finset ℤ)) : z ∣ 144 := by
  have h : |z| ∣ 144 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with h|h|h|h|h|h <;> rw [h] <;> decide
  rcases abs_choice z with h'|h' <;> simpa only [h', neg_dvd] using h

theorem box_minor_mod (p : ℕ) [Fact p.Prime] (hp : 3 < p) (i j : Fin 20) (hij : i ≠ j) :
    ∃ s t, (boxMinor i j s t : ZMod p) ≠ 0 := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    rw [← Nat.cast_ofNat, Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h3 : (3 : ZMod p) ≠ 0 := by
    rw [← Nat.cast_ofNat, Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) hp
  have h144 : (144 : ZMod p) ≠ 0 := by
    convert mul_ne_zero (pow_ne_zero 4 h2) (pow_ne_zero 2 h3) using 1
    norm_num
  obtain ⟨s,t,hst⟩ := box_minor i j hij
  obtain ⟨k,hk⟩ := box_minor_dvd hst
  refine ⟨s,t,fun h => h144 ?_⟩
  have he := congrArg (fun n : ℤ => (n : ZMod p)) hk
  simpa only [Int.cast_ofNat, Int.cast_mul, h, zero_mul] using he

end BilateralAnchor

open MeasureTheory Finset
open scoped Classical
namespace BilateralAnchor

private theorem agree_filters {X : Type*} {h k : Fintype X} {f g : X → Prop}
    {hf : DecidablePred f} {hg : DecidablePred g} (hfg : ∀ x, f x ↔ g x) :
    @Finset.filter X f hf (@Finset.univ X h) = @Finset.filter X g hg (@Finset.univ X k) := by
  have he : h = k := Subsingleton.elim _ _
  subst k
  have he' : f = g := funext fun x => propext (hfg x)
  subst g
  rw [Subsingleton.elim hf hg]

variable {p : ℕ} [Fact p.Prime]

def cubeHit (i : Fin 20) (b : ZMod p) : Set (Fin 6 → ZMod p) :=
  {n | b + ∑ k, (boxCoeffs i k : ZMod p) * n k = 0}

theorem cubeHit_minor (hp : 3 < p) (i j : Fin 20) (hij : i ≠ j) :
    ∃ s t, (boxCoeffs i s : ZMod p) * (boxCoeffs j t : ZMod p) -
      (boxCoeffs i t : ZMod p) * (boxCoeffs j s : ZMod p) ≠ 0 := by
  obtain ⟨s,t,h⟩ := box_minor_mod p hp i j hij
  exact ⟨s,t,by simpa only [boxMinor,Int.cast_sub,Int.cast_mul] using h⟩

theorem cubeHit_coeff (hp : 3 < p) (i : Fin 20) :
    ∃ s, (boxCoeffs i s : ZMod p) ≠ 0 := by
  have h : ∃ j : Fin 20, i ≠ j := by
    by_cases hi : i = 0
    · exact ⟨1,by omega⟩
    · exact ⟨0,hi⟩
  obtain ⟨j,hj⟩ := h
  obtain ⟨s,t,hst⟩ := cubeHit_minor hp i j hj
  by_contra! hn
  simp only [hn s,hn t,zero_mul,sub_self,ne_eq,not_true_eq_false] at hst

variable [MeasurableSpace (Fin 6 → ZMod p)] [MeasurableSingletonClass (Fin 6 → ZMod p)]

theorem cubeHit_mass (hp : 3 < p) (i : Fin 20) (b : ZMod p) :
    (blockProb (Fin 6 → ZMod p)).real (cubeHit i b) = 1/(p:ℝ) := by
  obtain ⟨s,hs⟩ := cubeHit_coeff hp i
  have he := block_single (fun k => (boxCoeffs i k : ZMod p)) b s hs
  rw [ZMod.card] at he
  rw [blockProb_real,div_eq_div_iff (by positivity) (by positivity),one_mul]
  norm_cast
  convert! he using 1 <;> congr 2
  · exact agree_filters fun _ => Iff.rfl
  · exact Subsingleton.elim _ _

theorem cubeHit_pair (hp : 3 < p) (i j : Fin 20) (hij : i ≠ j) (b d : ZMod p) :
    (blockProb (Fin 6 → ZMod p)).real (cubeHit i b ∩ cubeHit j d) = 1/(p:ℝ)^2 := by
  obtain ⟨s,t,hst⟩ := cubeHit_minor hp i j hij
  have he := block_pair (fun k => (boxCoeffs i k : ZMod p))
    (fun k => (boxCoeffs j k : ZMod p)) b d s t hst
  rw [ZMod.card] at he
  rw [blockProb_real,div_eq_div_iff (by positivity) (by positivity),one_mul]
  norm_cast
  convert! he using 1 <;> congr 2
  · exact agree_filters fun _ => Iff.rfl
  · exact Subsingleton.elim _ _

theorem cubeHit_euler (hp : 50 < p) {ι : Type*} [Fintype ι] (e : ι ↪ Fin 20)
    (b : ι → ZMod p) :
    |(blockProb (Fin 6 → ZMod p)).real (⋃ i, cubeHit (e i) (b i))ᶜ *
      ((p:ℝ)/(p-1))^Fintype.card ι - 1| ≤ 1000 / (p:ℝ)^2 := by
  have hc : Fintype.card ι ≤ 20 := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective e e.injective
  exact block_euler _ (fun i => cubeHit (e i) (b i))
    (fun _ => (Set.toFinite _).measurableSet) hc p hp
    (fun i => cubeHit_mass (by omega) (e i) (b i))
    (fun i j hij => (cubeHit_pair (by omega) (e i) (e j) (e.injective.ne hij) (b i) (b j)).le)

end BilateralAnchor

open Finset

namespace BilateralAnchor

theorem block_cancel_sum (P : ℕ) (hP : 50 < P) (S : Finset ℕ) (hS : ∀ p ∈ S, P < p) :
    (∑ p ∈ S, (1000 : ℝ) / (p : ℝ)^2) ≤ 1000 / (P : ℝ) := by
  let N := P + 1 + S.sup id
  have hN : P + 1 ≤ N := Nat.le_add_right _ _
  have hs : S ⊆ Ico (P+1) N := by
    intro p hp
    have hi : p ≤ S.sup id := le_sup (f := id) hp
    have hl := hS p hp
    unfold N
    rw [mem_Ico]
    omega
  let f (p : ℕ) := (1000 : ℝ) / ((p : ℝ) - 1)
  have hf : 0 ≤ f N := by
    have hn : 1 ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    exact div_nonneg (by norm_num) (sub_nonneg.mpr hn)
  calc
    _ ≤ ∑ p ∈ Ico (P+1) N, (1000 : ℝ) / (p : ℝ)^2 :=
      sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)
    _ ≤ ∑ p ∈ Ico (P+1) N, (f p - f (p+1)) := by
      refine sum_le_sum fun p hp => ?_
      have h₀ := (mem_Ico.mp hp).1
      have hp' : 1 < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
      have h : 0 < (p : ℝ) - 1 := by linarith
      have h' : 0 < (p : ℝ) := by linarith
      simp only [f, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      field_simp
      nlinarith
    _ = f (P+1) - f N := by
      rw [sum_Ico_eq_sub _ hN, sum_range_sub', sum_range_sub']
      ring
    _ ≤ f (P+1) := sub_le_self _ hf
    _ = _ := by simp [f]

/-- Telescope a product using a common exponential upper bound for
all of its subproducts. -/
theorem block_cancel_prod (P : ℕ) (hP : 50 < P) (S : Finset ℕ) (hS : ∀ p ∈ S, P < p)
    (f : ℕ → ℝ) (hf : ∀ p ∈ S, |f p - 1| ≤ 1000 / (p : ℝ)^2) :
    |(∏ p ∈ S, f p) - 1| ≤ 1000 * Real.exp 20 / (P : ℝ) := by
  let e (p : ℕ) := (1000 : ℝ) / (p : ℝ)^2
  have hs (T : Finset ℕ) (ht : T ⊆ S) : ∑ p ∈ T, e p ≤ 1000 / (P : ℝ) :=
    block_cancel_sum P hP T (fun p hp => hS p (ht hp))
  have h20 : 1000 / (P : ℝ) ≤ 20 := by
    have h : 50 < (P : ℝ) := by exact_mod_cast hP
    rw [div_le_iff₀ (by linarith : 0 < (P : ℝ))]
    linarith
  have hprod (T : Finset ℕ) (ht : T ⊆ S) : |∏ p ∈ T, f p| ≤ Real.exp 20 := by
    refine le_trans ?_ (Real.exp_le_exp.mpr ((hs T ht).trans h20))
    rw [abs_prod, Real.exp_sum]
    refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun p hp => ?_
    calc
      _ = |f p - 1 + 1| := by rw [sub_add_cancel]
      _ ≤ |f p - 1| + |(1 : ℝ)| := abs_add_le _ _
      _ ≤ e p + 1 := add_le_add (hf p (ht hp)) (by norm_num)
      _ ≤ _ := Real.add_one_le_exp _
  have herr (T : Finset ℕ) (ht : T ⊆ S) :
      |(∏ p ∈ T, f p) - 1| ≤ (∑ p ∈ T, e p) * Real.exp 20 := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert p T hp ih =>
      have hT : T ⊆ S := (subset_insert _ _).trans ht
      rw [prod_insert hp, sum_insert hp, add_mul]
      rw [show f p * (∏ q ∈ T, f q) - 1 =
        (f p - 1) * (∏ q ∈ T, f q) + ((∏ q ∈ T, f q) - 1) by ring]
      refine (abs_add_le _ _).trans (add_le_add ?_ (ih hT))
      rw [abs_mul]
      exact mul_le_mul (hf p (ht (mem_insert_self _ _))) (hprod T hT) (abs_nonneg _)
        (by positivity)
  refine (herr S (Subset.refl _)).trans ?_
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (hs S (Subset.refl _)) (Real.exp_pos _).le

/-- The constant term cancels in the alternating sum over all subsets
of the eight vertices. -/
theorem block_cancel (P : ℕ) (hP : 50 < P) (S : Finset ℕ) (hS : ∀ p ∈ S, P < p)
    (β : Finset (Fin 8) → ℕ → ℝ)
    (hb : ∀ V, ∀ p ∈ S, |β V p - 1| ≤ 1000 / (p : ℝ)^2) :
    |∑ V ∈ (univ : Finset (Fin 8)).powerset, (-1 : ℝ)^V.card * ∏ p ∈ S, β V p| ≤
      (256 * 1000 * Real.exp 20) / P := by
  let W := (univ : Finset (Fin 8)).powerset
  have hz : (∑ V ∈ W, (-1 : ℝ)^V.card) = 0 := by
    exact_mod_cast sum_powerset_neg_one_pow_card_of_nonempty
      (univ_nonempty : (univ : Finset (Fin 8)).Nonempty)
  have he : (∑ V ∈ W, (-1 : ℝ)^V.card * ∏ p ∈ S, β V p) =
      ∑ V ∈ W, (-1 : ℝ)^V.card * ((∏ p ∈ S, β V p) - 1) := by
    simp only [mul_sub, mul_one, sum_sub_distrib, hz, sub_zero]
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _V ∈ W, 1000 * Real.exp 20 / (P : ℝ) := by
      refine sum_le_sum fun V _ => ?_
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact block_cancel_prod P hP S hS (β V) (hb V)
    _ = _ := by
      have hc : W.card = 256 := by simp [W]
      rw [sum_const, nsmul_eq_mul, hc]
      push_cast
      ring

end BilateralAnchor

open MeasureTheory Finset
namespace BilateralAnchor

def cubeRows (V : Finset (Fin 8)) : Finset (Fin 20) :=
  univ.filter fun i => i.val < 12 ∨ ∃ j ∈ V, i.val = j.val+12

noncomputable def cubeDensity (b : Fin 20 → ℤ) (V : Finset (Fin 8)) (p : ℕ) : ℝ := by
  classical
  exact if hp : p.Prime then
    let _ : Fact p.Prime := ⟨hp⟩
    let _ : MeasurableSpace (Fin 6 → ZMod p) := ⊤
    (blockProb (Fin 6 → ZMod p)).real
      (⋃ i : ↥(cubeRows V), cubeHit i.val (b i.val : ZMod p))ᶜ *
      ((p:ℝ)/(p-1))^Fintype.card (↥(cubeRows V))
  else 1

theorem cubeDensity_bound (b : Fin 20 → ℤ) (V : Finset (Fin 8)) (p : ℕ)
    (hp : 50 < p) : |cubeDensity b V p - 1| ≤ 1000 / (p:ℝ)^2 := by
  unfold cubeDensity
  split
  next h =>
    let _ : Fact p.Prime := ⟨h⟩
    let _ : MeasurableSpace (Fin 6 → ZMod p) := ⊤
    let _ : MeasurableSingletonClass (Fin 6 → ZMod p) := ⟨fun _ => trivial⟩
    exact cubeHit_euler hp
      (⟨Subtype.val,Subtype.val_injective⟩ : ↥(cubeRows V) ↪ Fin 20)
      (fun i => (b i.val : ZMod p))
  next =>
    rw [sub_self,abs_zero]
    positivity

/-- All choices of the eight variable sieve thresholds have a common
main term to within a summable error. -/
theorem cubeDensity_cancel (b : Fin 20 → ℤ) (P : ℕ) (hP : 50 < P)
    (S : Finset ℕ) (hS : ∀ p ∈ S, P < p) :
    |∑ V ∈ (univ : Finset (Fin 8)).powerset, (-1:ℝ)^V.card *
      ∏ p ∈ S, cubeDensity b V p| ≤ (256 * 1000 * Real.exp 20) / P :=
  block_cancel P hP S hS (cubeDensity b)
    (fun V p hp => cubeDensity_bound b V p (hP.trans (hS p hp)))

end BilateralAnchor
