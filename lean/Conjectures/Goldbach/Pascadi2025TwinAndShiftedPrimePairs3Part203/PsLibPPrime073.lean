import Mathlib
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part008
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part011
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibPLow066
import Conjectures.Goldbach.WorstNumeratorQuadraticMean.Goldbach19.FactorSupport
import Conjectures.Goldbach.WorstNumeratorQuadraticMean.Goldbach19.FactorTuples
import Conjectures.Goldbach.Dyadic2kLitHighModulusSingleSmooth

section PsLibPPrime072Scope

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Prime072
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

-- Fixed-residue adaptation of PrimeSupport, PrimeMesh, PrimeShell, PrimePhysical, PrimeGroup.
section SourcePrimeSupport

namespace Pascal.Prime

open ArithmeticFunction Finset
open WnqmGoldbach19.HeathBrown WnqmGoldbach19.Boxes
open scoped Classical

noncomputable section

theorem slot_card {j : ℕ} (hj : 1 ≤ j) : Fintype.card (Slot j) = 2*j := by
  simp only [Slot, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
  omega

def hbLength {H j : ℕ} (b : Slot j → Fin (depth H)) (s : Finset (Slot j)) : ℕ :=
  ∏ i ∈ s, 2^(b i).val

def hbGroup {H j : ℕ} (T P : ℕ) (b : Slot j → Fin (depth H)) (s : Finset (Slot j)) : Arith :=
  ∏ i ∈ s, band (sift P (hbAtom T j i)) (b i).val

theorem hbGroup_split {H T P j : ℕ} (b : Slot j → Fin (depth H)) (s : Finset (Slot j)) :
    hbBox H T P j b = hbGroup T P b s * hbGroup T P b sᶜ :=
  hbBox_split b s

theorem hbGroup_erase {H T P j : ℕ} (b : Slot j → Fin (depth H))
    {s : Finset (Slot j)} {i : Slot j} (hi : i ∈ s) :
    hbGroup T P b s = hbGroup T P b (s.erase i) * band (sift P (hbAtom T j i)) (b i).val := by
  unfold hbGroup
  exact (prod_erase_mul _ _ hi).symm

theorem hbGroup_support {H T P j n : ℕ} {b : Slot j → Fin (depth H)}
    {s : Finset (Slot j)} (hf : hbGroup T P b s n ≠ 0) :
    hbLength b s ≤ n ∧ n ≤ 2^s.card * hbLength b s := by
  let f := fun i : ↥s => band (sift P (hbAtom T j i)) (b i).val
  have hprod : (∏ i : ↥s, f i) = hbGroup T P b s := by
    simpa [f,hbGroup] using (prod_attach s (fun i => band (sift P (hbAtom T j i)) (b i).val))
  obtain ⟨m,hmn,hm⟩ := prod_nonzero f (hprod ▸ hf)
  have he : (∏ i : ↥s, 2^(b i).val) = hbLength b s := by
    simpa [hbLength] using (prod_attach s (fun i => (2:ℕ)^(b i).val))
  have hl := prod_le_prod (s := (univ : Finset ↥s))
    (fun i _ => (band_mem (hm i)).1)
  have hu := prod_le_prod (s := (univ : Finset ↥s))
    (fun i _ => (band_mem (hm i)).2.1.le)
  rw [hmn,he] at hl
  rw [hmn,prod_mul_distrib,prod_const,card_univ,Fintype.card_coe,he] at hu
  exact ⟨hl,hu⟩

theorem hbBox_witness {H T P j n : ℕ} {b : Slot j → Fin (depth H)}
    (hf : hbBox H T P j b n ≠ 0) :
    ∃ m : Slot j → ℕ, (∏ i, m i) = n ∧
      ∀ i, 2^(b i).val ≤ m i ∧ m i < 2*2^(b i).val ∧ hbAtom T j i (m i) ≠ 0 := by
  obtain ⟨m, hmn, hm⟩ := prod_nonzero (fun i => band (sift P (hbAtom T j i)) (b i).val) hf
  refine ⟨m, hmn, fun i => ?_⟩
  obtain ⟨hlo, hhi, hatom⟩ := band_mem (hm i)
  refine ⟨hlo, hhi, ?_⟩
  intro hz
  exact hatom (by simp [hz])

theorem hbBox_support {H T P j n : ℕ} {b : Slot j → Fin (depth H)}
    (hj : 1 ≤ j) (hf : hbBox H T P j b n ≠ 0) :
    hbLength b univ ≤ n ∧ n < 2^(2*j) * hbLength b univ := by
  obtain ⟨m, hmn, hm⟩ := hbBox_witness hf
  refine ⟨?_, ?_⟩
  · rw [hbLength, ← hmn]
    exact prod_le_prod fun i _ => (hm i).1
  · have hh : n < ∏ i : Slot j, 2 * 2^(b i).val := by
      rw [← hmn]
      refine prod_lt_prod₀ (fun i _ => (Nat.two_pow_pos _).trans_le (hm i).1)
        (fun i _ => (hm i).2.1.le) ?_
      exact ⟨Sum.inl (), mem_univ _, (hm (Sum.inl ())).2.1⟩
    rwa [prod_mul_distrib, prod_const, card_univ, slot_card hj] at hh

theorem hbBox_mobius_cut {H T P j n : ℕ} {b : Slot j → Fin (depth H)}
    (hf : hbBox H T P j b n ≠ 0) (i : Fin j) :
    2^(b (.inr (.inl i))).val ≤ T := by
  obtain ⟨m, _, hm⟩ := hbBox_witness hf
  obtain ⟨hlo, _, hne⟩ := hm (.inr (.inl i))
  change truncatedMoebius T (m (.inr (.inl i))) ≠ 0 at hne
  by_cases he : m (.inr (.inl i)) ≤ T
  · exact hlo.trans he
  · exact (hne (by simp [truncatedMoebius_apply, he])).elim

theorem atom_abs_bounded {H n : ℕ} (hn : 0 < n) (hH : n ≤ H)
    (hL : 1 ≤ Real.log H)
    (T j : ℕ) (i : Slot j) : |hbAtom T j i n| ≤ Real.log H := by
  rcases i with _ | i
  · change |Real.log (n:ℝ)| ≤ Real.log H
    rw [abs_of_nonneg (Real.log_natCast_nonneg n)]
    have hmono := Real.log_le_log (show 0 < (n:ℝ) by exact_mod_cast hn)
      (show (n:ℝ) ≤ H by exact_mod_cast hH)
    linarith
  rcases i with i | i
  · change |truncatedMoebius T n| ≤ _
    rw [truncatedMoebius_apply]
    split
    · have ht : |(moebius n:ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := n)
      linarith
    · simp
      linarith
  · change |(zeta : Arith) n| ≤ _
    simp [zeta_apply_ne hn.ne', hL]

theorem smooth_atom {T j : ℕ} (i : Slot j) (hi : smoothSlot i) :
    hbAtom T j i = ArithmeticFunction.log ∨ hbAtom T j i = (zeta : Arith) := by
  rcases i with i|i
  · exact Or.inl rfl
  rcases i with i|i
  · exact False.elim hi
  · exact Or.inr rfl

theorem tuple_card (ι : Type*) [Fintype ι] (n : ℕ) :
    (factorTuples ι n).card ≤ n.divisors.card^(Fintype.card ι) := by
  unfold factorTuples
  apply (card_filter_le _ _).trans_eq
  rw [Fintype.card_piFinset, prod_const, card_univ]

theorem tuple_factor {ι : Type*} [Fintype ι] {n : ℕ} {m : ι → ℕ}
    (hm : m ∈ factorTuples ι n) (i : ι) : m i ∈ n.divisors :=
  (Fintype.mem_piFinset.mp (mem_filter.mp hm).1) i

theorem hbGroup_envelope {H T P j n : ℕ} (hH : n ≤ H) (hL : 1 ≤ Real.log H)
    (b : Slot j → Fin (depth H)) (s : Finset (Slot j)) :
    |hbGroup T P b s n| ≤ Real.log H^s.card * (n.divisors.card:ℝ)^s.card := by
  let F := factorTuples (↥s) n
  let K := fun i : ↥s => band (sift P (hbAtom T j i)) (b i).val
  have hcard : F.card ≤ n.divisors.card^s.card := by
    simpa only [F, Fintype.card_coe] using tuple_card (↥s) n
  have hat (m : ↥s → ℕ) (hm : m ∈ F) (i : ↥s) :
      |K i (m i)| ≤ Real.log H := by
    have hmi : m i ∈ n.divisors := tuple_factor hm i
    have hzero : (0 : ℝ) ≤ Real.log H := by linarith
    change |if Nat.log 2 (m i) = (b i).val then sift P (hbAtom T j i) (m i) else 0| ≤ _
    rw [sift_apply]
    split_ifs
    · exact atom_abs_bounded (Nat.pos_of_mem_divisors hmi) ((Nat.divisor_le hmi).trans hH) hL _ _ _
    all_goals simpa only [abs_zero] using hzero
  have he : (∏ i : ↥s, K i) = hbGroup T P b s := by
    simpa [K,hbGroup] using (prod_attach s (fun i => band (sift P (hbAtom T j i)) (b i).val))
  rw [← he]
  rw [prod_apply_eq_sum_factorTuples]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _m ∈ F, Real.log H^s.card := by
      apply sum_le_sum
      intro m hm
      rw [abs_prod, ← Fintype.card_coe (s := s), ← card_univ, ← prod_const]
      exact prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => hat m hm i)
    _ = (F.card:ℝ)*Real.log H^s.card := by simp
    _ ≤ _ := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (pow_nonneg (by linarith) _)

theorem hbBox_envelope {H T P j n : ℕ} (hH : n ≤ H) (hL : 1 ≤ Real.log H)
    (hj : 1 ≤ j) (b : Slot j → Fin (depth H)) :
    |hbBox H T P j b n| ≤ Real.log H^(2*j) * (n.divisors.card:ℝ)^(2*j) := by
  simpa [hbGroup,hbBox,slot_card hj] using
    (hbGroup_envelope (T := T) (P := P) hH hL b univ)

theorem hbGroup_l1 {H T P j X : ℕ} (hX : X ≤ H) (hL : 1 ≤ Real.log H)
    (b : Slot j → Fin (depth H)) (s : Finset (Slot j)) :
    (∑ n ∈ Ioc 0 X, |hbGroup T P b s n|) ≤ (hbLength b s : ℝ) * Real.log H ^ s.card := by
  unfold hbGroup
  refine (Goldbach.Dyadic2k.HighModulus.r4_sum_abs_prod X s _).trans ?_
  have hlog : 0 ≤ Real.log H := by linarith
  have hslot (i : Slot j) :
      (∑ n ∈ Ioc 0 X, |band (sift P (hbAtom T j i)) (b i).val n|) ≤
        ((2^(b i).val : ℕ):ℝ)*Real.log H := by
    let A := band (sift P (hbAtom T j i)) (b i).val
    let V := (Ioc 0 X).filter (fun n => A n ≠ 0)
    have hs : V ⊆ Ico (2^(b i).val) (2*2^(b i).val) := fun n hn =>
      let h := band_mem (mem_filter.mp hn).2
      mem_Ico.mpr ⟨h.1,h.2.1⟩
    have hV : V.card ≤ 2^(b i).val := by
      have hh := card_le_card hs
      rw [Nat.card_Ico, two_mul, Nat.add_sub_cancel] at hh
      exact hh
    change (∑ n ∈ Ioc 0 X, |A n|) ≤ _
    rw [← sum_subset (show V ⊆ Ioc 0 X from filter_subset _ _)]
    · calc
        _ ≤ ∑ _n ∈ V, Real.log H := by
          refine sum_le_sum fun n hn => ?_
          obtain ⟨hI,hA⟩ := mem_filter.mp hn
          have hh : n ≤ H := (mem_Ioc.mp hI).2.trans hX
          have ha : |A n| ≤ |hbAtom T j i n| := by
            change |if Nat.log 2 n = (b i).val then sift P (hbAtom T j i) n else 0| ≤ _
            rw [sift_apply]
            split_ifs <;> simp [abs_nonneg]
          exact ha.trans (atom_abs_bounded (mem_Ioc.mp hI).1 hh hL _ _ _)
        _ = (V.card:ℝ)*Real.log H := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hV) hlog
    · intro n hn ht
      have hn' : A n = 0 := by by_contra hh; exact ht (mem_filter.mpr ⟨hn,hh⟩)
      simp [hn']
  refine (prod_le_prod₀ (fun _ _ => sum_nonneg (fun _ _ => abs_nonneg _))
    (fun i _ => hslot i)).trans_eq ?_
  simp only [hbLength, Nat.cast_prod, prod_mul_distrib, prod_const]

end

end Pascal.Prime

end SourcePrimeSupport

section SourcePrimeMesh

namespace Pascal.Prime

open Finset Goldbach.Dyadic2k.HighModulus
open WnqmGoldbach19.Boxes
open scoped Classical

noncomputable section

def meshWidth (H W d : ℕ) : ℝ := (1+r3Rho H W)^d

def meshBoundary (H W d l u : ℕ) : Finset ℕ :=
  (Ioc l u).filter (fun n => (n:ℝ) ≤ meshWidth H W d*l ∨ (u:ℝ) < meshWidth H W d*n)

theorem meshWidth_ge (H W d : ℕ) : 1 ≤ meshWidth H W d :=
  one_le_pow₀ (le_add_of_nonneg_right (r3_rho_nonneg H W))

def meshInterior {ι : Type*} [Fintype ι] (H W l u : ℕ)
    (k : ι → Fin (r3Count H W)) : Prop :=
  (l:ℝ) < ∏ i, r3Base H W (k i).val ∧
  meshWidth H W (Fintype.card ι) * (∏ i, r3Base H W (k i).val) ≤ u

theorem meshInterior_product {ι : Type*} [Fintype ι] {H W l u : ℕ} (hH : 1 < H)
    {k : ι → Fin (r3Count H W)} (hk : meshInterior H W l u k)
    {m : ι → ℕ} (hm : ∀ i, m i ∈ r3Fiber H W (k i).val) :
    (∏ i, m i) ∈ Ioc l u := by
  have hx (i : ι) : r3Base H W (k i).val ≤ m i ∧
      (m i:ℝ) ≤ (1+r3Rho H W) * r3Base H W (k i).val := by
    obtain ⟨hi,he⟩ := mem_filter.mp (hm i)
    simpa only [he] using (r3_grid_point hH W (m i) hi).2.2
  have hlo : (∏ i, r3Base H W (k i).val) ≤ ∏ i, (m i:ℝ) :=
    prod_le_prod₀ (fun i _ => (r3_base_ge _ _ _).trans' zero_le_one) (fun i _ => (hx i).1)
  have hup : (∏ i, (m i:ℝ)) ≤ meshWidth H W (Fintype.card ι) * (∏ i, r3Base H W (k i).val) := by
    have hu := prod_le_prod₀ (fun i _ => Nat.cast_nonneg (α := ℝ) (m i))
      (fun i (_ : i ∈ univ) => (hx i).2)
    simpa [prod_mul_distrib, meshWidth] using hu
  refine mem_Ioc.mpr ⟨?_,?_⟩
  · exact_mod_cast (hk.1.trans_le hlo)
  · exact_mod_cast (hup.trans hk.2)

theorem meshInterior_of_not_boundary {ι : Type*} [Fintype ι]
    {H W l u : ℕ} (hH : 1 < H) {m : ι → ℕ}
    (hm : ∀ i, m i ∈ Ioc 0 H) (hn : (∏ i, m i) ∈ Ioc l u)
    (hB : (∏ i, m i) ∉ meshBoundary H W (Fintype.card ι) l u) :
    let k (i : ι) : Fin (r3Count H W) := ⟨r3Bin H W (m i), r3_bin_lt W (hm i)⟩
    meshInterior H W l u k := by
  intro k
  have h₁ : (meshWidth H W (Fintype.card ι)*l) < ∏ i, (m i:ℝ) := by
    have hbad (h : (∏ i, (m i:ℝ)) ≤ meshWidth H W (Fintype.card ι)*l) : False :=
      hB (mem_filter.mpr ⟨hn,Or.inl (by simpa using h)⟩)
    exact lt_of_not_ge hbad
  have h₂ : meshWidth H W (Fintype.card ι)*(∏ i, (m i:ℝ)) ≤ u := by
    apply le_of_not_gt
    intro hbad
    exact hB (mem_filter.mpr ⟨hn,Or.inr (by simpa using hbad)⟩)
  have hx (i : ι) : r3Base H W (k i).val ≤ m i ∧
      (m i:ℝ) ≤ (1+r3Rho H W) * r3Base H W (k i).val :=
    (r3_grid_point hH W (m i) (hm i)).2.2
  have hlo : (∏ i, r3Base H W (k i).val) ≤ ∏ i, (m i:ℝ) :=
    prod_le_prod₀ (fun i _ => (r3_base_ge _ _ _).trans' zero_le_one) (fun i _ => (hx i).1)
  have hup : (∏ i, (m i:ℝ)) ≤ meshWidth H W (Fintype.card ι) * (∏ i, r3Base H W (k i).val) := by
    have hu := prod_le_prod₀ (fun i _ => Nat.cast_nonneg (α := ℝ) (m i))
      (fun i (_ : i ∈ univ) => (hx i).2)
    simpa [prod_mul_distrib, meshWidth] using hu
  have hw := zero_lt_one.trans_le (meshWidth_ge H W (Fintype.card ι))
  exact ⟨lt_of_mul_lt_mul_left (h₁.trans_le hup) hw.le,
    (mul_le_mul_of_nonneg_left hlo hw.le).trans h₂⟩

private theorem card_real_interval_le (a b : ℝ) (hab : a ≤ b) (ha : 0 ≤ a) :
    ((Finset.Icc ⌈a⌉₊ ⌊b⌋₊).card:ℝ) ≤ b-a+1 := by
  by_cases h : ⌈a⌉₊ ≤ ⌊b⌋₊
  · rw [Nat.card_Icc, Nat.cast_sub (Nat.le_succ_of_le h), Nat.cast_succ]
    linarith [Nat.floor_le (ha.trans hab), Nat.le_ceil a]
  · simp [Icc_eq_empty_of_lt (lt_of_not_ge h)]
    linarith

theorem meshBoundary_card {H W d l u : ℕ} {σ : ℝ} (hσ : 0 ≤ σ)
    (hw : meshWidth H W d ≤ 1+σ) (hu : u ≤ H) (hlu : l ≤ u) :
    ((meshBoundary H W d l u).card:ℝ) ≤ 2*σ*(H:ℝ)+2 := by
  let U := (1+σ)*(l:ℝ)
  let L := (u:ℝ)-σ*H
  let V := Icc l ⌊U⌋₊
  let S := Icc ⌈max 0 L⌉₊ u
  have hV : (V.card:ℝ) ≤ σ*H+1 := by
    have hi : (l:ℝ) ≤ U := by dsimp [U]; nlinarith [mul_nonneg hσ (Nat.cast_nonneg (α := ℝ) l)]
    have ht := card_real_interval_le _ _ hi (Nat.cast_nonneg (α := ℝ) l)
    dsimp [U] at ht
    have hlH : (l:ℝ) ≤ H := by exact_mod_cast hlu.trans hu
    exact (by simpa [V,U] using ht : (V.card:ℝ) ≤ (1+σ)*l-l+1).trans
      (by nlinarith [mul_le_mul_of_nonneg_left hlH hσ])
  have hS : (S.card:ℝ) ≤ σ*H+1 := by
    have ht := card_real_interval_le (max 0 L) (u:ℝ)
      (max_le (Nat.cast_nonneg _) (sub_le_self _ (by positivity))) (le_max_left _ _)
    exact (by simpa [S] using ht : (S.card:ℝ) ≤ u-max 0 L+1).trans
      (by linarith [le_max_right 0 L])
  have hsub : meshBoundary H W d l u ⊆ V ∪ S := by
    intro n hn
    obtain ⟨hn,h₁|h₂⟩ := mem_filter.mp hn
    · exact mem_union.mpr (Or.inl (mem_Icc.mpr ⟨(mem_Ioc.mp hn).1.le, Nat.le_floor
        (h₁.trans (mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg _)))⟩))
    · refine mem_union.mpr (Or.inr (mem_Icc.mpr ⟨Nat.ceil_le.mpr ?_,(mem_Ioc.mp hn).2⟩))
      apply max_le (Nat.cast_nonneg _)
      dsimp [L]
      have hnH : (n:ℝ) ≤ H := by exact_mod_cast (mem_Ioc.mp hn).2.trans hu
      have he := h₂.trans_le (mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg (α := ℝ) n))
      linarith [mul_le_mul_of_nonneg_left hnH hσ]
  have hc : ((meshBoundary H W d l u).card:ℝ) ≤ (V.card:ℝ)+S.card := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  linarith

def hbMeshAtom {H T P j : ℕ} (W : ℕ) (b : Slot j → Fin (depth H))
    (k : Slot j → Fin (r3Count H W)) (i : Slot j) : Arith :=
  ⟨fun n => if n ∈ r3Fiber H W (k i).val then band (sift P (hbAtom T j i)) (b i).val n
    else 0, by simp [r3Fiber]⟩

def hbMeshBox {H T P j : ℕ} (W : ℕ) (b : Slot j → Fin (depth H))
    (k : Slot j → Fin (r3Count H W)) : Arith :=
  ∏ i, hbMeshAtom (T := T) (P := P) W b k i

theorem hbMeshAtom_interval {H T P j W : ℕ} (hH : 1 < H) (b : Slot j → Fin (depth H))
    (k : Slot j → Fin (r3Count H W)) (i : Slot j) :
    hbMeshAtom (T := T) (P := P) W b k i =
      intervalPart (⌈r3Base H W (k i).val⌉₊-1)
        (min (H+1) ⌈r3Base H W ((k i).val+1)⌉₊-1)
        (band (sift P (hbAtom T j i)) (b i).val) := by
  have hpos (z : ℕ) : 0 < ⌈r3Base H W z⌉₊ :=
    Nat.pos_of_ne_zero (fun h => by
      have hn := Nat.le_ceil (r3Base H W z)
      rw [h] at hn
      norm_num at hn
      linarith [r3_base_ge H W z])
  have hmin : 0 < min (H+1) ⌈r3Base H W ((k i).val+1)⌉₊ := lt_min (Nat.succ_pos _) (hpos _)
  ext n
  change (if n ∈ r3Fiber H W (k i).val then _ else 0) =
     (if n ∈ Ioc (⌈r3Base H W (k i).val⌉₊-1)
       (min (H+1) ⌈r3Base H W ((k i).val+1)⌉₊-1) then _ else 0)
  have he : n ∈ r3Fiber H W (k i).val ↔ n ∈ Ioc (⌈r3Base H W (k i).val⌉₊-1)
      (min (H+1) ⌈r3Base H W ((k i).val+1)⌉₊-1) := by
    rw [r3_fiber_interval hH]
    simp only [mem_Ico,mem_Ioc]
    have := hpos (k i).val
    omega
  simp only [he]

theorem hbMeshBox_inside {H T P j W l u n : ℕ} (hH : 1 < H)
    (b : Slot j → Fin (depth H)) {k : Slot j → Fin (r3Count H W)}
    (hk : meshInterior H W l u k) (hf : hbMeshBox (T := T) (P := P) W b k n ≠ 0) :
    n ∈ Ioc l u := by
  obtain ⟨m, hm, hf⟩ := prod_nonzero (hbMeshAtom (T := T) (P := P) W b k) hf
  rw [← hm]
  apply meshInterior_product hH hk
  intro i
  by_contra hn
  exact hf i (by simp [hbMeshAtom,hn])

 
theorem hbMeshBox_cover {H T P j W l u n : ℕ} (hH : 1 < H) (hnH : n ≤ H)
    (hn : n ∈ Ioc l u) (hB : n ∉ meshBoundary H W (Fintype.card (Slot j)) l u)
    (b : Slot j → Fin (depth H)) :
    (∑ k ∈ (univ : Finset (Slot j → Fin (r3Count H W))).filter (meshInterior H W l u),
      hbMeshBox (T := T) (P := P) W b k n) = hbBox H T P j b n := by
  let F := factorTuples (Slot j) n
  let K := (univ : Finset (Slot j → Fin (r3Count H W))).filter (meshInterior H W l u)
  simp only [hbMeshBox, hbBox, prod_apply_eq_sum_factorTuples]
  rw [sum_comm]
  refine sum_congr rfl fun m hm => ?_
  obtain ⟨he,hne⟩ := mem_factorTuples.mp hm
  have hmi (i : Slot j) : m i ∈ Ioc 0 H := by
    have hd : m i ∣ n := by rw [← he]; exact dvd_prod_of_mem m (mem_univ i)
    have hp := Nat.pos_of_ne_zero hne
    exact mem_Ioc.mpr ⟨Nat.pos_of_dvd_of_pos hd hp,(Nat.le_of_dvd hp hd).trans hnH⟩
  let k (i : Slot j) : Fin (r3Count H W) := ⟨r3Bin H W (m i), r3_bin_lt W (hmi i)⟩
  have hk : k ∈ K := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    apply meshInterior_of_not_boundary hH hmi
    · rwa [he]
    · rwa [he]
  rw [sum_eq_single k]
  · apply prod_congr rfl
    intro i _
    have hki : m i ∈ r3Fiber H W (k i).val := mem_filter.mpr ⟨hmi i,rfl⟩
    simp [hbMeshAtom,hki]
  · intro k' _ hne'
    have hm' : ∃ i, k' i ≠ k i := by
      by_contra! h
      exact hne' (funext h)
    obtain ⟨i,hi⟩ := hm'
    apply prod_eq_zero (mem_univ i)
    have hki : m i ∉ r3Fiber H W (k' i).val := fun hh => hi (Fin.ext (mem_filter.mp hh).2.symm)
    simp [hbMeshAtom,hki]
  · exact fun h => (h hk).elim

 
theorem hbMeshBox_envelope {H T P j W n : ℕ} (hnH : n ≤ H) (hL : 1 ≤ Real.log H)
    (hj : 1 ≤ j) (b : Slot j → Fin (depth H)) (S : Finset (Slot j → Fin (r3Count H W))) :
    |∑ k ∈ S, hbMeshBox (T := T) (P := P) W b k n| ≤
      Real.log H^(2*j)*(n.divisors.card:ℝ)^(2*j) := by
  let K := fun k : Slot j → Fin (r3Count H W) => hbMeshBox (T := T) (P := P) W b k
  let F := factorTuples (Slot j) n
  have hcard : F.card ≤ n.divisors.card^(2*j) := by
    simpa only [F, slot_card hj] using (Prime.tuple_card (Slot j) n)
  change |∑ k ∈ S, K k n| ≤ _
  simp only [K,hbMeshBox,prod_apply_eq_sum_factorTuples]
  rw [sum_comm]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _m ∈ F, Real.log H^(2*j) := by
      apply sum_le_sum
      intro m hm
      obtain ⟨he,hne⟩ := mem_factorTuples.mp hm
      have hmi (i : Slot j) : m i ∈ Ioc 0 H := by
        have hd : m i ∣ n := by rw [← he]; exact dvd_prod_of_mem m (mem_univ i)
        have hn := Nat.pos_of_ne_zero hne
        exact mem_Ioc.mpr ⟨Nat.pos_of_dvd_of_pos hd hn,(Nat.le_of_dvd hn hd).trans hnH⟩
      let k (i : Slot j) : Fin (r3Count H W) := ⟨r3Bin H W (m i), r3_bin_lt W (hmi i)⟩
      have hz (k' : Slot j → Fin (r3Count H W)) (hk' : k' ≠ k) :
          ∏ i, hbMeshAtom (T := T) (P := P) W b k' i (m i) = 0 := by
        have hm' : ∃ i, k' i ≠ k i := by by_contra! h; exact hk' (funext h)
        obtain ⟨i,hi⟩ := hm'
        apply prod_eq_zero (mem_univ i)
        have hki : m i ∉ r3Fiber H W (k' i).val := fun hh => hi (Fin.ext (mem_filter.mp hh).2.symm)
        simp [hbMeshAtom,hki]
      by_cases hk : k ∈ S
      · rw [sum_eq_single_of_mem k hk (fun k' _ hk' => hz k' hk')]
        rw [abs_prod, ← slot_card hj, ← card_univ, ← prod_const]
        refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
        have hm' := mem_Ioc.mp (hmi i)
        have hmi' : m i ∈ r3Fiber H W (k i).val := mem_filter.mpr ⟨hmi i,rfl⟩
        change |if m i ∈ r3Fiber H W (k i).val then _ else 0| ≤ _
        rw [ite_eq_left hmi']
        change |if Nat.log 2 (m i) = (b i).val then sift P (hbAtom T j i) (m i) else 0| ≤ _
        rw [sift_apply]
        split_ifs
        · exact atom_abs_bounded hm'.1 hm'.2 hL _ _ _
        all_goals simpa using (zero_le_one.trans hL)
      · rw [sum_eq_zero (s := S) (fun k' hk' => hz k' (fun h => hk (h ▸ hk'))), abs_zero]
        positivity
    _ = (F.card:ℝ)*Real.log H^(2*j) := by simp
    _ ≤ _ := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcard)
        (pow_nonneg (zero_le_one.trans hL) _)

end

end Pascal.Prime

end SourcePrimeMesh

section SourcePrimeShell

namespace Pascal.Prime

open Finset Filter ArithmeticFunction
open Goldbach.Dyadic2k.HighModulus WnqmGoldbach19.Boxes
open scoped Classical

noncomputable section

def centeredOn (a q : ℕ) (V : Finset ℕ) (F : Arith) : ℝ :=
  ∑ n ∈ V, F n * hbKernel a q n

theorem centeredHB {H P a q : ℕ} {V : Finset ℕ} (hV : V ⊆ Icc 1 H) :
    centeredOn a q V (sift P vonMangoldt) =
      ∑ j ∈ Icc 1 3, (-1:ℝ)^(j-1)*(Nat.choose 3 j : ℝ) *
        ∑ b : Slot j → Fin (depth H), centeredOn a q V (hbBox H (Nat.nthRoot 3 H) P j b) := by
  unfold centeredOn
  have he (n : ℕ) (hn : n ∈ V) := hbThree_expand P (mem_Icc.mp (hV hn)).2
  calc
    _ = ∑ n ∈ V, ∑ j ∈ Icc 1 3, (-1:ℝ)^(j-1)*(Nat.choose 3 j : ℝ) *
        ∑ b : Slot j → Fin (depth H), hbBox H (Nat.nthRoot 3 H) P j b n * hbKernel a q n := by
      refine sum_congr rfl fun n hn => ?_
      rw [he n hn,sum_mul]
      refine sum_congr rfl fun j _ => ?_
      rw [mul_assoc,sum_mul]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [← mul_sum, sum_comm]

theorem centeredMesh {H T P j W l u a q : ℕ} (hH : 1 < H) (hu : u ≤ H)
    (b : Slot j → Fin (depth H)) :
    centeredOn a q (Ioc l u \ meshBoundary H W (Fintype.card (Slot j)) l u) (hbBox H T P j b) =
      ∑ k ∈ (univ : Finset (Slot j → Fin (r3Count H W))).filter (meshInterior H W l u),
        centeredOn a q (Ioc l u \ meshBoundary H W (Fintype.card (Slot j)) l u)
          (hbMeshBox (T := T) (P := P) W b k) := by
  unfold centeredOn
  rw [sum_comm]
  refine sum_congr rfl fun n hn => ?_
  rw [← sum_mul]
  obtain ⟨hnV,hnB⟩ := mem_sdiff.mp hn
  rw [hbMeshBox_cover hH ((mem_Ioc.mp hnV).2.trans hu) hnV hnB b]

def meshGroup {H T P j W : ℕ} (b : Slot j → Fin (depth H))
    (k : Slot j → Fin (r3Count H W)) (s : Finset (Slot j)) : Arith :=
  ∏ i ∈ s, hbMeshAtom (T := T) (P := P) W b k i

theorem meshBox_split {H T P j W : ℕ} (b : Slot j → Fin (depth H))
    (k : Slot j → Fin (r3Count H W)) (s : Finset (Slot j)) :
    hbMeshBox (T := T) (P := P) W b k =
      meshGroup (T := T) (P := P) b k s * meshGroup (T := T) (P := P) b k sᶜ :=
  (prod_mul_prod_compl s _).symm

theorem centered_rectangle {a q l u M N : ℕ} {F B : Arith}
    (hM : ∀ m, B m ≠ 0 → m ∈ Ioc M (2*M)) (hN : ∀ n, F n ≠ 0 → n ∈ Ioc N (2*N))
    (hprod : ∀ m n, B m ≠ 0 → F n ≠ 0 → m*n ∈ Ioc l u) :
    centeredOn a q (Ioc l u) (B*F) = rectangle a q M N B F := by
  unfold centeredOn rectangle
  let S := Ioc M (2*M)
  let T := Ioc N (2*N)
  let K := fun m n => B m * F n * hbKernel a q (m*n)
  calc
    _ = ∑ k ∈ Ioc l u, ∑ p ∈ (S ×ˢ T).filter (fun p => p.1*p.2=k), K p.1 p.2 := by
      refine sum_congr rfl fun k hk => ?_
      rw [ArithmeticFunction.mul_apply, sum_mul]
      have hsub : (S ×ˢ T).filter (fun p => p.1*p.2=k) ⊆ k.divisorsAntidiagonal := by
        intro p hp
        exact Nat.mem_divisorsAntidiagonal.mpr ⟨(mem_filter.mp hp).2,
          ((Nat.zero_le l).trans_lt (mem_Ioc.mp hk).1).ne'⟩
      have heq : (∑ p ∈ k.divisorsAntidiagonal, B p.1*F p.2*hbKernel a q k) =
          ∑ p ∈ k.divisorsAntidiagonal, K p.1 p.2 := by
        refine sum_congr rfl fun p hp => ?_
        simp only [K,(Nat.mem_divisorsAntidiagonal.mp hp).1]
      rw [heq]
      apply (sum_subset hsub ?_).symm
      intro p hp hz
      by_contra hne
      have hp' := left_ne_zero_of_mul hne
      exact hz (mem_filter.mpr ⟨mem_product.mpr
        ⟨hM _ (left_ne_zero_of_mul hp'),hN _ (right_ne_zero_of_mul hp')⟩,
        (Nat.mem_divisorsAntidiagonal.mp hp).1⟩)
    _ = ∑ p ∈ S ×ˢ T, K p.1 p.2 := by
      simp_rw [sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun p _ => ?_
      rw [sum_ite_eq]
      split
      · rfl
      · next hnot =>
        by_contra hne
        have hp := left_ne_zero_of_mul (Ne.symm hne)
        exact hnot (hprod _ _ (left_ne_zero_of_mul hp) (right_ne_zero_of_mul hp))
    _ = _ := by rw [sum_product']

end

end Pascal.Prime

end SourcePrimeShell

section SourcePrimePhysical

namespace Pascal.Prime

open Finset Filter ArithmeticFunction
open Goldbach.Dyadic2k.HighModulus WnqmGoldbach19.Boxes
open scoped Classical

noncomputable section

def meshLength {H j W : ℕ} (k : Slot j → Fin (r3Count H W))
    (s : Finset (Slot j)) : ℝ :=
  ∏ i ∈ s, r3Base H W (k i).val

theorem meshGroup_erase {H T P j W : ℕ} (b : Slot j → Fin (depth H))
    (k : Slot j → Fin (r3Count H W)) (s : Finset (Slot j)) {i : Slot j} (hi : i ∈ s) :
    meshGroup (T := T) (P := P) b k s =
      meshGroup (T := T) (P := P) b k (s.erase i) *
        hbMeshAtom (T := T) (P := P) W b k i :=
  (prod_erase_mul _ _ hi).symm

theorem meshLength_pos {H j W : ℕ} (k : Slot j → Fin (r3Count H W))
    (s : Finset (Slot j)) : 0 < meshLength k s :=
  prod_pos (fun i _ => zero_lt_one.trans_le (r3_base_ge H W (k i).val))

theorem meshGroup_factorization {H T P j W n : ℕ} (b : Slot j → Fin (depth H))
    (k : Slot j → Fin (r3Count H W)) (s : Finset (Slot j))
    (hf : meshGroup (T := T) (P := P) b k s n ≠ 0) :
    ∃ m : Slot j → ℕ, (∏ i ∈ s, m i) = n ∧ ∀ i ∈ s,
      m i ∈ r3Fiber H W (k i).val ∧ band (sift P (hbAtom T j i)) (b i).val (m i) ≠ 0 := by
  let f := fun i : ↥s => hbMeshAtom (T := T) (P := P) W b k i
  have hprod : (∏ i : ↥s, f i) = meshGroup (T := T) (P := P) b k s := by
    simpa [f,meshGroup] using (prod_attach s (hbMeshAtom (T := T) (P := P) W b k))
  obtain ⟨m,hmn,hm⟩ := prod_nonzero f (hprod ▸ hf)
  let g (i : Slot j) := if hi : i ∈ s then m ⟨i,hi⟩ else 1
  refine ⟨g,?_ ,?_⟩
  · rw [← prod_attach]
    simpa [g] using hmn
  · intro i hi
    have hn := hm ⟨i,hi⟩
    simp only [g,dite_eq_left hi]
    by_cases hmi : m ⟨i,hi⟩ ∈ r3Fiber H W (k i).val
    · refine ⟨hmi,?_⟩
      simpa [f,hbMeshAtom,hmi] using hn
    · exact (hn (by simp [f,hbMeshAtom,hmi])).elim

theorem meshGroup_support {H T P j W n : ℕ} (hH : 1 < H) (b : Slot j → Fin (depth H))
    (k : Slot j → Fin (r3Count H W)) (s : Finset (Slot j))
    (hf : meshGroup (T := T) (P := P) b k s n ≠ 0) :
    meshLength k s ≤ n ∧ (n:ℝ) ≤ meshWidth H W s.card * meshLength k s ∧
      hbLength b s ≤ n ∧ n ≤ 2^s.card * hbLength b s := by
  let f := fun i : ↥s => hbMeshAtom (T := T) (P := P) W b k i
  have hprod : (∏ i : ↥s, f i) = meshGroup (T := T) (P := P) b k s := by
    simpa [f,meshGroup] using (prod_attach s (hbMeshAtom (T := T) (P := P) W b k))
  obtain ⟨m,hmn,hm⟩ := prod_nonzero f (hprod ▸ hf)
  have hmi (i : ↥s) : m i ∈ r3Fiber H W (k i).val ∧
      band (sift P (hbAtom T j i)) (b i).val (m i) ≠ 0 := by
    by_cases hi : m i ∈ r3Fiber H W (k i).val
    · exact ⟨hi,by simpa [f,hbMeshAtom,hi] using hm i⟩
    · exact (hm i (by simp [f,hbMeshAtom,hi])).elim
  have hbase (i : ↥s) : r3Base H W (k i).val ≤ m i ∧
      (m i:ℝ) ≤ (1+r3Rho H W)*r3Base H W (k i).val := by
    obtain ⟨hi,he⟩ := mem_filter.mp (hmi i).1
    simpa only [he] using (r3_grid_point hH W (m i) hi).2.2
  have hb (i : ↥s) := band_mem (hmi i).2
  have hℓ : (∏ i : ↥s, r3Base H W (k i).val) = meshLength k s := by
    simpa [meshLength] using (prod_attach s (fun i => r3Base H W (k i).val))
  have hd : (∏ i : ↥s, (2:ℕ)^(b i).val) = hbLength b s := by
    simpa [hbLength] using (prod_attach s (fun i => (2:ℕ)^(b i).val))
  have hmr : (∏ i : ↥s, (m i:ℝ)) = (n:ℝ) := by exact_mod_cast hmn
  have hlo := prod_le_prod₀ (s := (univ : Finset ↥s))
    (fun i _ => zero_le_one.trans (r3_base_ge H W (k i).val)) (fun i _ => (hbase i).1)
  have hup := prod_le_prod₀ (s := (univ : Finset ↥s))
    (fun i _ => Nat.cast_nonneg (α := ℝ) (m i)) (fun i _ => (hbase i).2)
  have hdl := prod_le_prod (s := (univ : Finset ↥s)) (fun i _ => (hb i).1)
  have hdu := prod_le_prod (s := (univ : Finset ↥s)) (fun i _ => (hb i).2.1.le)
  rw [hmr,hℓ] at hlo
  rw [hmr,prod_mul_distrib,prod_const,card_univ,Fintype.card_coe,hℓ] at hup
  rw [hmn,hd] at hdl
  rw [hmn,prod_mul_distrib,prod_const,card_univ,Fintype.card_coe,hd] at hdu
  exact ⟨hlo,hup,hdl,hdu⟩

theorem meshGroup_rough {H T j W n : ℕ} (b : Slot j → Fin (depth H))
    (k : Slot j → Fin (r3Count H W)) (s : Finset (Slot j))
    (hf : meshGroup (T := T) (P := primeRoughProduct H) b k s n ≠ 0) :
    n.Coprime (primeRoughProduct H) := by
  let f := fun i : ↥s => hbMeshAtom (T := T) (P := primeRoughProduct H) W b k i
  have hprod : (∏ i : ↥s, f i) = meshGroup (T := T) (P := primeRoughProduct H) b k s := by
    simpa [f,meshGroup] using (prod_attach s (hbMeshAtom (T := T) (P := primeRoughProduct H) W b k))
  obtain ⟨m,hmn,hm⟩ := prod_nonzero f (hprod ▸ hf)
  rw [← hmn]
  refine Nat.Coprime.prod_left fun i _ => ?_
  by_contra h
  exact hm i (by
    change (if m i ∈ r3Fiber H W (k i).val then _ else 0) = 0
    change (if m i ∈ r3Fiber H W (k i).val then
      (if Nat.log 2 (m i) = (b i).val then
        sift (primeRoughProduct H) (hbAtom T j i) (m i) else 0) else 0) = 0
    simp [h])

theorem meshGroup_l1 {H T P j X W : ℕ} (hX : X ≤ H) (hL : 1 ≤ Real.log H)
    (b : Slot j → Fin (depth H)) (k : Slot j → Fin (r3Count H W)) (s : Finset (Slot j)) :
    (∑ n ∈ Ioc 0 X, |meshGroup (T := T) (P := P) b k s n|) ≤
      (hbLength b s : ℝ) * Real.log H ^ s.card := by
  unfold meshGroup
  refine (r4_sum_abs_prod X s _).trans ?_
  have hslot (i : Slot j) :
      (∑ n ∈ Ioc 0 X, |hbMeshAtom (T := T) (P := P) W b k i n|) ≤
        ((2^(b i).val : ℕ):ℝ)*Real.log H := by
    have hs := hbGroup_l1 (T := T) (P := P) hX hL b {i}
    simp only [hbGroup,hbLength,prod_singleton,card_singleton,pow_one] at hs
    apply le_trans _ hs
    refine sum_le_sum fun n _ => ?_
    change |if n ∈ r3Fiber H W (k i).val then _ else 0| ≤ _
    split <;> simp [abs_nonneg]
  refine (prod_le_prod₀ (fun _ _ => sum_nonneg (fun _ _ => abs_nonneg _))
    (fun i _ => hslot i)).trans_eq ?_
  simp only [hbLength, Nat.cast_prod, prod_mul_distrib, prod_const]

theorem meshGroup_mass_at {H T P j n W : ℕ} (hH : n ≤ H) (hL : 1 ≤ Real.log H)
    (b : Slot j → Fin (depth H)) (k : Slot j → Fin (r3Count H W)) (s : Finset (Slot j)) :
    |meshGroup (T := T) (P := P) b k s n| ≤ (Real.log H*(n.divisors.card:ℝ))^s.card := by
  let f := fun i : ↥s => hbMeshAtom (T := T) (P := P) W b k i
  have hprod : (∏ i : ↥s, f i) = meshGroup (T := T) (P := P) b k s := by
    simpa [f,meshGroup] using (prod_attach s (hbMeshAtom (T := T) (P := P) W b k))
  rw [← hprod,prod_apply_eq_sum_factorTuples,mul_pow]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hn (m : ↥s → ℕ) (hm : m ∈ factorTuples (↥s) n) (i : ↥s) :
      |f i (m i)| ≤ Real.log H := by
    have hd := tuple_factor hm i
    change |if m i ∈ r3Fiber H W (k i).val then
      (if Nat.log 2 (m i) = (b i).val then
        sift P (hbAtom T j i) (m i) else 0) else 0| ≤ _
    rw [sift_apply]
    split_ifs
    · exact atom_abs_bounded (Nat.pos_of_mem_divisors hd) ((Nat.divisor_le hd).trans hH) hL _ _ _
    all_goals simpa using zero_le_one.trans hL
  calc
    _ ≤ ∑ _m ∈ factorTuples (↥s) n, Real.log H^s.card := by
      refine sum_le_sum fun m hm => ?_
      rw [abs_prod,← Fintype.card_coe (s := s),← card_univ,← prod_const]
      exact prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => hn m hm i)
    _ = ((factorTuples (↥s) n).card:ℝ) * Real.log H^s.card := by simp
    _ ≤ _ := by
      rw [mul_comm]
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg (zero_le_one.trans hL) _)
      exact_mod_cast (show _ ≤ n.divisors.card^s.card by
        simpa only [Fintype.card_coe] using tuple_card (↥s) n)

end

end Pascal.Prime

end SourcePrimePhysical

section SourcePrimeGroup

namespace Pascal.Prime

open Finset

private theorem groupSmall {ι : Type*} [DecidableEq ι] (u : ι → ℝ)
    (l : ℝ) (hl : 0 < l) (s : Finset ι)
    (hsmall : ∀ i ∈ s, u i < l) (hsum : l ≤ ∑ i ∈ s, u i) :
    ∃ t ⊆ s, l ≤ ∑ i ∈ t, u i ∧ (∑ i ∈ t, u i) < 2*l := by
  induction s using Finset.induction_on with
  | empty => simp at hsum; linarith
  | @insert j s hj ih =>
    by_cases hs : l ≤ ∑ i ∈ s, u i
    · obtain ⟨t, hts, hlo, hhi⟩ := ih
        (fun i hi => hsmall i (mem_insert_of_mem hi)) hs
      exact ⟨t, hts.trans (subset_insert _ _), hlo, hhi⟩
    · refine ⟨insert j s, Subset.rfl, hsum, ?_⟩
      rw [sum_insert hj]
      linarith [hsmall j (mem_insert_self j s)]

 
theorem groupExponents {ι : Type*} [DecidableEq ι] (u : ι → ℝ) (s : Finset ι)
    (l h U : ℝ) (hl : 0 < l) (hgap : 2*l ≤ h)
    (hu : ∀ i ∈ s, 0 ≤ u i) (hlo : l ≤ ∑ i ∈ s, u i)
    (hup : (∑ i ∈ s, u i) ≤ U) (hmax : U < 3*h) :
    (∃ t ⊆ s, l ≤ ∑ i ∈ t, u i ∧ (∑ i ∈ t, u i) ≤ h) ∨
      let t := s.filter (fun i => h < u i)
      t.Nonempty ∧ t.card ≤ 2 ∧ (∑ i ∈ s \ t, u i) < l := by
  classical
  by_cases hex : ∃ t ⊆ s, l ≤ ∑ i ∈ t, u i ∧ (∑ i ∈ t, u i) ≤ h
  · exact Or.inl hex
  right
  let t := s.filter (fun i => h < u i)
  change t.Nonempty ∧ t.card ≤ 2 ∧ (∑ i ∈ s \ t, u i) < l
  have hsmall (i : ι) (hi : i ∈ s \ t) : u i < l := by
    have hi' := mem_sdiff.mp hi
    have hiu : u i ≤ h := le_of_not_gt (fun hh => hi'.2 (mem_filter.mpr ⟨hi'.1, hh⟩))
    by_contra! hil
    exact hex ⟨{i}, singleton_subset_iff.mpr hi'.1, by simp [hil, hiu]⟩
  have hrest : (∑ i ∈ s \ t, u i) < l := by
    by_contra! h
    obtain ⟨v, hvs, hvl, hvh⟩ := groupSmall u l hl (s \ t) hsmall h
    exact hex ⟨v, hvs.trans sdiff_subset, hvl, hvh.le.trans hgap⟩
  have ht0 : t.Nonempty := by
    by_contra! h
    rw [h, sdiff_empty] at hrest
    exact hrest.not_ge hlo
  have hts : t ⊆ s := filter_subset _ _
  have hcard : t.card ≤ 2 := by
    by_contra! ht3
    have hc : (3 : ℝ) ≤ t.card := by exact_mod_cast (show 3 ≤ t.card by omega)
    have hlow : (t.card : ℝ)*h ≤ ∑ i ∈ t, u i := by
      simpa only [sum_const, nsmul_eq_mul] using
        sum_le_sum (s := t) (f := fun _ => h) (fun i hi => (mem_filter.mp hi).2.le)
    have htotal : (∑ i ∈ t, u i) ≤ ∑ i ∈ s, u i :=
      sum_le_sum_of_subset_of_nonneg hts (fun i hi _ => hu i hi)
    have hh : 0 ≤ h := by linarith
    exact hmax.not_ge ((mul_le_mul_of_nonneg_right hc hh).trans (hlow.trans (htotal.trans hup)))
  exact ⟨ht0, hcard, hrest⟩

 
theorem sum_large_gt {ι : Type*} [DecidableEq ι] (u : ι → ℝ)
    {s t : Finset ι} {l L : ℝ} (ht : t ⊆ s)
    (hl : (∑ i ∈ s \ t, u i) < l) (hL : L ≤ ∑ i ∈ s, u i) :
    L-l < ∑ i ∈ t, u i := by
  have he := sum_sdiff ht (f := u)
  linarith

 
theorem divisorExponentBudget {ε δ defect u : ℝ}
    (hε : 0 < ε)
    (hsmall : u < 1/16 + ε - δ - defect) :
    (3/2 : ℝ) * (5/8 - ε) + δ < 1 - defect - u := by
  linarith

end Pascal.Prime

end SourcePrimeGroup

end PsLibPPrime072Scope

section PsLibPPrime073Scope

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Prime073
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

-- Fixed-residue adaptation of PrimeBoxGroup, PrimeRanges, PrimeGroupWeight, PrimeBilinear, PrimeOne.
section SourcePrimeBoxGroup

namespace Pascal.Prime

open Finset
open WnqmGoldbach19.Boxes
open scoped Classical

noncomputable section

 
theorem hbBox_group {H P j n : ℕ} (hH : 1 < H) (hj : 1 ≤ j) (hj' : j ≤ 3)
    (hn : n ∈ Ioc (H/2) H) {b : Slot j → Fin (depth H)}
    (hf : hbBox H (Nat.nthRoot 3 H) P j b n ≠ 0)
    (l h defect : ℝ) (hl : 0 < l) (hh : 1/3 < h)
    (hlh : 2*l ≤ h) (hd : l ≤ 1-defect) (hs : (128:ℝ) ≤ (H:ℝ)^defect) :
    (∃ t : Finset (Slot j),
      (H:ℝ)^l ≤ hbLength b t ∧ (hbLength b t:ℝ) ≤ (H:ℝ)^h ∧
      ∃ i ∈ t, (H:ℝ)^(l/6) ≤ ((2^(b i).val : ℕ):ℝ)) ∨
    ∃ t : Finset (Slot j), t.Nonempty ∧ t.card ≤ 2 ∧
      (∀ i ∈ t, smoothSlot i ∧ (H:ℝ)^h < ((2^(b i).val:ℕ):ℝ)) ∧
      (hbLength b (univ \ t) : ℝ) < (H:ℝ)^l ∧
      (H:ℝ)^(1-defect-l) < (hbLength b t:ℝ) := by
  let v (i : Slot j) := Real.log ((2^(b i).val : ℕ):ℝ) / Real.log H
  have hH' : (1:ℝ) < H := by exact_mod_cast hH
  have hH₀ := zero_lt_one.trans hH'
  have hL := Real.log_pos hH'
  have hpos (t : Finset (Slot j)) : (0:ℝ) < hbLength b t := by
    exact_mod_cast (prod_pos (s := t) (fun i _ => Nat.two_pow_pos (b i).val))
  have hlog (t : Finset (Slot j)) : (∑ i ∈ t, v i) = Real.log (hbLength b t) / Real.log H := by
    simp only [v, ← sum_div, hbLength, Nat.cast_prod]
    rw [Real.log_prod (fun i _ => by exact_mod_cast (Nat.two_pow_pos (b i).val).ne')]
  have hv (i : Slot j) (_ : i ∈ univ) : 0 ≤ v i := by
    exact div_nonneg (Real.log_natCast_nonneg _) hL.le
  have hc : (H:ℝ) ≤ 128 * (hbLength b univ : ℝ) := by
    obtain ⟨hn₁,hn₂⟩ := hbBox_support hj hf
    have hcap : (2:ℕ)^(2*j) ≤ 64 := by
      exact (Nat.pow_le_pow_right (by decide) (by omega : 2*j ≤ 6)).trans (by decide)
    have hn' : H ≤ 2*n := by have := (mem_Ioc.mp hn).1; omega
    exact_mod_cast hn'.trans ((Nat.mul_le_mul_left 2
      (hn₂.le.trans (Nat.mul_le_mul_right _ hcap))).trans_eq (by ring))
  have hlo : 1-defect ≤ ∑ i : Slot j, v i := by
    rw [hlog, le_div_iff₀ hL, ← Real.log_rpow hH₀]
    apply Real.log_le_log (by positivity)
    rw [Real.rpow_sub hH₀, Real.rpow_one, div_le_iff₀ (by positivity)]
    exact hc.trans (by simpa only [mul_comm] using
      mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) (hbLength b univ)))
  have hup : (∑ i : Slot j, v i) ≤ 1 := by
    rw [hlog, div_le_iff₀ hL, one_mul]
    have hnH := (hbBox_support hj hf).1.trans (mem_Ioc.mp hn).2
    exact Real.log_le_log (hpos _) (by exact_mod_cast hnH)
  have sc (t : Finset (Slot j)) (z : ℝ) :
      z ≤ (∑ i ∈ t, v i) ↔ (H:ℝ)^z ≤ hbLength b t := by
    rw [hlog, le_div_iff₀ hL, ← Real.log_rpow hH₀]
    exact Real.log_le_log_iff (by positivity) (hpos _)
  have scl (t : Finset (Slot j)) (z : ℝ) :
      (∑ i ∈ t, v i) ≤ z ↔ (hbLength b t:ℝ) ≤ (H:ℝ)^z := by
    rw [hlog, div_le_iff₀ hL, ← Real.log_rpow hH₀]
    exact Real.log_le_log_iff (hpos _) (by positivity)
  have hatom (i : Slot j) (z : ℝ) :
      z ≤ v i ↔ (H:ℝ)^z ≤ ((2^(b i).val:ℕ):ℝ) := by
    simpa [hbLength] using sc {i} z
  rcases groupExponents v univ l h 1 hl hlh hv (hd.trans hlo) hup (by linarith) with hex | hex
  · obtain ⟨t, _, htl, hth⟩ := hex
    left
    refine ⟨t,(sc t l).mp htl,(scl t h).mp hth,?_⟩
    have ht : t.Nonempty := by
      by_contra! ht
      rw [ht,sum_empty] at htl
      exact hl.not_ge htl
    have hc : (t.card:ℝ) ≤ 6 := by
      have hk := card_le_card (subset_univ t)
      rw [card_univ, slot_card hj] at hk
      exact_mod_cast (show t.card ≤ 6 by omega)
    by_contra! hbad
    have hf' : ∑ i ∈ t, v i < (t.card:ℝ)*(l/6) := by
      simpa only [sum_const,nsmul_eq_mul] using
        sum_lt_sum_of_nonempty ht (fun i hi => lt_of_not_ge (fun hv' =>
          (hbad i hi).not_ge ((hatom i _).mp hv')))
    linarith [mul_le_mul_of_nonneg_right hc (show 0 ≤ l/6 by positivity)]
  · let t : Finset (Slot j) := univ.filter (fun i => h < v i)
    change t.Nonempty ∧ t.card ≤ 2 ∧ (∑ i ∈ univ \ t, v i) < l at hex
    obtain ⟨ht, hc, hshort⟩ := hex
    right
    refine ⟨t,ht,hc,?_,lt_of_not_ge (fun h' => hshort.not_ge ((sc _ _).mpr h')),?_⟩
    · intro i hi
      have hv' := (mem_filter.mp hi).2
      have hi' : h < v i := hv'
      have hpow : (H:ℝ)^h < ((2^(b i).val:ℕ):ℝ) := by
        apply lt_of_not_ge
        intro hcut
        apply hi'.not_ge
        simpa using (scl {i} h).mpr (by simpa [hbLength] using hcut)
      refine ⟨?_,hpow⟩
      rcases i with i | i
      · trivial
      rcases i with i | i
      · exfalso
        have hcap := hbBox_mobius_cut hf i
        have ht3 : Nat.nthRoot 3 H ^ 3 ≤ H := Nat.pow_nthRoot_le_iff.mpr (Or.inl (by decide))
        have hh3 : ((2^(b (.inr (.inl i))).val:ℕ):ℝ)^3 ≤ H := by
          exact_mod_cast (Nat.pow_le_pow_left hcap 3).trans ht3
        have hr := Real.rpow_le_rpow (by positivity) hh3 (show (0:ℝ) ≤ 1/3 by norm_num)
        rw [← Real.rpow_natCast_mul (by positivity)] at hr
        norm_num at hr
        exact hpow.not_ge (by
          push_cast
          exact hr.trans (Real.rpow_le_rpow_of_exponent_le hH'.le hh.le))
      · trivial
    · apply lt_of_not_ge
      intro h'
      have he := sum_large_gt v (subset_univ t) hshort hlo
      exact he.not_ge ((scl _ _).mpr h')

 
theorem classify_dyadic_lengths {H j : ℕ} (hH : 1 < H) (hj : 1 ≤ j) (hj' : j ≤ 3)
    (b : Slot j → Fin (depth H)) (hlo : (H:ℝ)^(999/1000:ℝ) ≤ (hbLength b univ:ℝ))
    (hhi : hbLength b univ ≤ H) (hm : ∀ i : Fin j, 2^(b (.inr (.inl i))).val ≤ Nat.nthRoot 3 H) :
    (∃ s : Finset (Slot j), (H:ℝ)^(6/100:ℝ) ≤ (hbLength b s:ℝ) ∧
      (hbLength b s:ℝ) ≤ (H:ℝ)^(374/1000:ℝ) ∧
      ∃ i ∈ s, (H:ℝ)^(1/100:ℝ) ≤ ((2^(b i).val:ℕ):ℝ)) ∨
    ∃ s : Finset (Slot j), s.Nonempty ∧ s.card ≤ 2 ∧
      (∀ i ∈ s, smoothSlot i) ∧
      (hbLength b sᶜ:ℝ) < (H:ℝ)^(6/100:ℝ) := by
  let u (i : Slot j) := Real.log ((2^(b i).val:ℕ):ℝ)/Real.log H
  have hH' : (1:ℝ)<H := by exact_mod_cast hH
  have hp := zero_lt_one.trans hH'
  have hL := Real.log_pos hH'
  have hpos (s : Finset (Slot j)) : (0:ℝ) < hbLength b s := by
    exact_mod_cast (prod_pos (s := s) (fun i _ => Nat.two_pow_pos (b i).val))
  have hlog (s : Finset (Slot j)) : (∑ i ∈ s, u i) = Real.log (hbLength b s) / Real.log H := by
    simp only [u, ← sum_div, hbLength, Nat.cast_prod]
    rw [Real.log_prod (fun i _ => by exact_mod_cast (Nat.two_pow_pos (b i).val).ne')]
  have le₁ (s : Finset (Slot j)) (D : ℝ) :
      D ≤ (∑ i ∈ s, u i) ↔ (H:ℝ)^D ≤ hbLength b s := by
    rw [hlog,le_div_iff₀ hL,← Real.log_rpow hp]
    exact Real.log_le_log_iff (Real.rpow_pos_of_pos hp _) (hpos _)
  have le₂ (s : Finset (Slot j)) (D : ℝ) :
      (∑ i ∈ s, u i) ≤ D ↔ (hbLength b s:ℝ) ≤ (H:ℝ)^D := by
    rw [hlog,div_le_iff₀ hL,← Real.log_rpow hp]
    exact Real.log_le_log_iff (hpos _) (Real.rpow_pos_of_pos hp _)
  have hu (i : Slot j) (_ : i ∈ univ) : 0 ≤ u i :=
    div_nonneg (Real.log_natCast_nonneg _) hL.le
  have h₁ : 6/100 ≤ ∑ i : Slot j, u i := (by norm_num : (6:ℝ)/100 ≤ 999/1000).trans
    ((le₁ univ _).mpr hlo)
  have h₂ : (∑ i : Slot j, u i) ≤ 1 := (le₂ univ _).mpr (by simpa using (Nat.cast_le.mpr hhi : (hbLength b univ:ℝ) ≤ H))
  have hs₆ (s : Finset (Slot j)) : (s.card:ℝ) ≤ 6 := by
    have hk := card_le_card (subset_univ s)
    rw [card_univ,slot_card hj] at hk
    exact_mod_cast (show s.card ≤ 6 by omega)
  rcases groupExponents u univ (6/100) (374/1000) 1 (by norm_num) (by norm_num) hu h₁ h₂
    (by norm_num) with h | h
  · obtain ⟨s,_,hsl,hsh⟩ := h
    left
    refine ⟨s,(le₁ _ _).mp hsl,(le₂ _ _).mp hsh,?_⟩
    have hs : s.Nonempty := by
      by_contra! hs
      norm_num [hs] at hsl
    by_contra! hbad
    have hb (i : Slot j) (hi : i ∈ s) : u i < 1/100 := by
      apply lt_of_not_ge
      intro hi'
      have hz := (le₁ {i} (1/100)).mp (by simpa using hi')
      exact (hbad i hi).not_ge (by simpa [hbLength] using hz)
    have hsum := sum_lt_sum_of_nonempty hs hb
    simp only [sum_const,nsmul_eq_mul] at hsum
    linarith [hs₆ s]
  · let s := (univ : Finset (Slot j)).filter (fun i => (374:ℝ)/1000 < u i)
    change s.Nonempty ∧ s.card ≤ 2 ∧ (∑ i ∈ univ \ s, u i) < 6/100 at h
    have hcomp : univ \ s = sᶜ := by ext i; simp
    refine Or.inr ⟨s,h.1,h.2.1,?_,?_⟩
    · intro i hi
      have heu : (374:ℝ)/1000 < u i := (mem_filter.mp hi).2
      rcases i with i|i
      · trivial
      rcases i with i|i
      · exfalso
        have ht3 : Nat.nthRoot 3 H ^ 3 ≤ H := Nat.pow_nthRoot_le_iff.mpr (Or.inl (by decide))
        have hh3 : ((2^(b (.inr (.inl i))).val:ℕ):ℝ)^3 ≤ H := by
          exact_mod_cast (Nat.pow_le_pow_left (hm i) 3).trans ht3
        have hr := Real.rpow_le_rpow (by positivity) hh3 (show (0:ℝ) ≤ 1/3 by norm_num)
        rw [← Real.rpow_natCast_mul (by positivity)] at hr
        norm_num at hr
        apply heu.not_ge
        have hpow := hr.trans (Real.rpow_le_rpow_of_exponent_le hH'.le (by norm_num : (1:ℝ)/3 ≤ 374/1000))
        have he : (hbLength b {Sum.inr (Sum.inl i)}:ℝ) ≤ (H:ℝ)^(374/1000:ℝ) := by
          simpa [hbLength] using hpow
        simpa using (le₂ {Sum.inr (Sum.inl i)} (374/1000)).mpr he
      · trivial
    · apply lt_of_not_ge
      intro hx
      exact h.2.2.not_ge (by simpa only [hcomp] using (le₁ sᶜ _).mpr hx)

end

end Pascal.Prime

end SourcePrimeBoxGroup

section SourcePrimeRanges

namespace Pascal.Prime

open Finset Filter ArithmeticFunction
open Goldbach.Dyadic2k.HighModulus WnqmGoldbach19.Boxes
open scoped Classical

noncomputable section

def meshScale (L : ℝ) : ℕ := ⌈L⌉₊-1

theorem meshScale_lt {L : ℝ} (hL : 1 ≤ L) : (meshScale L:ℝ) < L := by
  have hp : 1 ≤ ⌈L⌉₊ := by
    exact_mod_cast hL.trans (Nat.le_ceil L)
  have he := Nat.ceil_lt_add_one (show 0 ≤ L from zero_le_one.trans hL)
  change ((⌈L⌉₊-1:ℕ):ℝ) < L
  rw [Nat.cast_sub hp, Nat.cast_one]
  linarith

theorem meshScale_le_add_one (L : ℝ) : L ≤ (meshScale L:ℝ)+1 := by
  have h := Nat.le_ceil L
  by_cases hp : 1 ≤ ⌈L⌉₊
  · unfold meshScale
    rw [Nat.cast_sub hp,Nat.cast_one]
    linarith
  · have hz : ⌈L⌉₊=0 := by omega
    simp [hz,meshScale] at h ⊢
    linarith

theorem meshScale_support {L σ : ℝ} {n : ℕ} (hL : 4 ≤ L)
    (hσ : σ ≤ 3/2) (hn : L ≤ n) (hn' : (n:ℝ) ≤ σ*L) :
    n ∈ Ioc (meshScale L) (2*meshScale L) := by
  have hb := meshScale_le_add_one L
  refine mem_Ioc.mpr ⟨?_,?_⟩
  · exact_mod_cast (meshScale_lt (by linarith : 1 ≤ L)).trans_le hn
  · have h := hn'.trans (mul_le_mul_of_nonneg_right hσ (by positivity : 0 ≤ L))
    exact_mod_cast (show (n:ℝ) ≤ 2*meshScale L by linarith)

theorem meshGroup_dyadic {H T P j W n : ℕ} (hH : 1 < H) (b : Slot j → Fin (depth H))
    (k : Slot j → Fin (r3Count H W)) (s : Finset (Slot j))
    (hL : 4 ≤ meshLength k s) (hw : meshWidth H W s.card ≤ 3/2)
    (h : meshGroup (T := T) (P := P) b k s n ≠ 0) :
    n ∈ Ioc (meshScale (meshLength k s)) (2*meshScale (meshLength k s)) := by
  have hs := meshGroup_support hH b k s h
  exact meshScale_support hL hw hs.1 hs.2.1

theorem meshWidth_mono (H W : ℕ) {j k : ℕ} (h : j ≤ k) :
    meshWidth H W j ≤ meshWidth H W k :=
  pow_le_pow_right₀ (le_add_of_nonneg_right (r3_rho_nonneg H W)) h

theorem eventually_meshWidth (W : ℕ) (hW : 1 ≤ W) :
    ∀ᶠ H : ℕ in atTop, meshWidth H W 6 ≤ 3/2 := by
  filter_upwards [(Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 16]
    with H hH
  change 16 ≤ Real.log H at hH
  have hρ : r3Rho H W ≤ 1/16 := by
    unfold r3Rho
    apply inv_le_of_inv_le₀ (by norm_num)
    norm_num
    exact hH.trans (by simpa only [pow_one] using
      (pow_le_pow_right₀ (by linarith : 1 ≤ Real.log H) hW))
  unfold meshWidth
  have hp : 0 ≤ 1+r3Rho H W := by linarith [r3_rho_nonneg H W]
  exact (pow_le_pow_left₀ hp (show 1+r3Rho H W ≤ 1+1/16 by linarith) 6).trans
    (show (1+1/16:ℝ)^6 ≤ 3/2 by norm_num)

set_option maxHeartbeats 400000 in

 
theorem eventually_scale_room :
    ∀ᶠ H : ℕ in atTop,
      6 ≤ (H:ℝ)^(6/100:ℝ) ∧
      6 ≤ (H:ℝ)^(625/1000:ℝ) ∧
      8*(H:ℝ)^(59/1000:ℝ) ≤ (H:ℝ)^(6/100:ℝ) ∧
      64*(H:ℝ)^(374/1000:ℝ) ≤ (H:ℝ)^(3/8:ℝ) ∧
      (1:ℝ) ≤ Real.log H := by
  have t := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [(tendsto_rpow_atTop (show (0:ℝ) < 6/100 by norm_num)).comp t |>.eventually_ge_atTop 6,
    (tendsto_rpow_atTop (show (0:ℝ) < 625/1000 by norm_num)).comp t |>.eventually_ge_atTop 6,
    (tendsto_rpow_atTop (show (0:ℝ) < 1/1000 by norm_num)).comp t |>.eventually_ge_atTop 64,
    (Real.tendsto_log_atTop.comp t).eventually_ge_atTop 1, eventually_gt_atTop 1]
    with H h1 h2 h3 h4 hH
  have hp : (0:ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  change 64 ≤ (H:ℝ)^(1/1000:ℝ) at h3
  have he (p q C : ℝ) (hq : p+1/1000=q) (hC : C ≤ 64) :
      C*(H:ℝ)^p ≤ (H:ℝ)^q := by
    rw [← hq,Real.rpow_add hp]
    exact (mul_le_mul_of_nonneg_right (hC.trans h3) (Real.rpow_nonneg hp.le p)).trans_eq (mul_comm ..)
  exact ⟨h1,h2,he (59/1000) (6/100) 8 (by norm_num) (by norm_num),
    he (374/1000) (3/8) 64 (by norm_num) le_rfl,h4⟩

end

end Pascal.Prime

end SourcePrimeRanges

section SourcePrimeGroupWeight

namespace Pascal.Prime

open Finset Filter ArithmeticFunction
open Goldbach.Dyadic2k.HighModulus WnqmGoldbach19.Boxes
open scoped Classical

noncomputable section

theorem eventually_groupRough (K : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ T j W n : ℕ, ∀ b : Slot j → Fin (depth H),
      ∀ k : Slot j → Fin (r3Count H W), ∀ s : Finset (Slot j),
      meshGroup (T := T) (P := primeRoughProduct H) b k s n ≠ 0 →
      Pascal.RoughAt (Real.log H^K) n := by
  have t := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [t.eventually (abl_eventually_logPower_le_roughCutoff K (C := 1) (by norm_num))]
    with H h T j W n b k s hF
  have hco := meshGroup_rough b k s hF
  intro p hp hd
  apply le_of_not_gt
  intro hu
  have hf : p ≤ ablRoughPrimeBound H := Nat.le_floor (hu.le.trans (by simpa using h))
  exact (coprime_factorial_primes n (ablRoughPrimeBound H)).mp hco p hp hd
    (Nat.mem_primesLE.mpr ⟨hf,hp⟩)

theorem meshGroup_size {H T P j n W : ℕ} (hn : 0 < n) (hH : n ≤ H)
    (hL : 1 ≤ Real.log H) (b : Slot j → Fin (depth H))
    (k : Slot j → Fin (r3Count H W)) (s : Finset (Slot j)) (hc : s.card ≤ 6) :
    |meshGroup (T := T) (P := P) b k s n| ≤ (Real.log H*(n.divisors.card:ℝ))^6 := by
  have hτ : (1:ℝ) ≤ n.divisors.card := by
    exact_mod_cast card_pos.mpr ⟨n,Nat.mem_divisors_self n hn.ne'⟩
  refine (meshGroup_mass_at hH hL b k s).trans (pow_le_pow_right₀ ?_ hc)
  exact one_le_mul_of_one_le_of_one_le hL hτ

theorem eventually_groupSW (hGRH : Goldbach.GRH) {η : ℝ} (hη : 0 < η) (u G J : ℕ)
    (hG : 1 ≤ G) :
    ∀ᶠ H : ℕ in atTop, ∀ T j W : ℕ, ∀ b : Slot j → Fin (depth H),
      ∀ k : Slot j → Fin (r3Count H W), ∀ (s : Finset (Slot j)) (i : Slot j) (N : ℕ),
      i ∈ s → s.card ≤ 6 → (H:ℝ)^η ≤ ((2^(b i).val-1:ℕ):ℝ) →
      2*2^(b i).val ≤ H → 64*hbLength b s ≤ H →
      (hbLength b s:ℝ) ≤ 2*N →
      SW H N u G J (meshGroup (T := T) (P := primeRoughProduct H) b k s) := by
  obtain ⟨C,hC,h⟩ := groupedSW_restricted hGRH hη u G (J+7)
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h,hlog.eventually_ge_atTop 1,hlog.eventually_ge_atTop (4*C),eventually_gt_atTop 1]
    with H h hL hC' hH T j W b k s i N hi hs hlo hcap hmain hN
  intro q _ χ hχ hq d A X hd hdH
  let Y := 64*hbLength b s
  let F := meshGroup (T := T) (P := primeRoughProduct H) b k (s.erase i)
  let b₀ := (b i).val
  have hsmall : (s.erase i).card ≤ 6 := (card_le_card (erase_subset _ _)).trans hs
  have hL' : 1 ≤ Real.log H := hL
  have hC₀ : 4*C ≤ Real.log H := hC'
  have hH₀ : 1 ≤ (H:ℝ) := by exact_mod_cast hH.le
  have hH' : (H:ℝ) ≤ (H:ℝ)^G := le_self_pow₀ hH₀ (by omega)
  have horig : hbAxisTop T b₀ i ≤ 2*2^b₀ := by
    rcases i with i|i
    · exact Nat.sub_le _ _
    rcases i with i|i
    · exact (min_le_right _ _).trans (Nat.sub_le _ _)
    · exact Nat.sub_le _ _
  have hF (n : ℕ) (hn : F n ≠ 0) : n ∈ Ioc 0 Y := by
    have hpos : 0 < n := by by_contra! h'; exact hn (by simp [Nat.eq_zero_of_le_zero h'])
    have hu := (meshGroup_support hH b k (s.erase i) hn).2.2.2
    have he : hbLength b (s.erase i) * 2^b₀ = hbLength b s := prod_erase_mul _ _ hi
    have hp : hbLength b (s.erase i) ≤ hbLength b s :=
      (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)).trans_eq he
    refine mem_Ioc.mpr ⟨hpos,hu.trans ?_⟩
    apply Nat.mul_le_mul _ hp
    exact (Nat.pow_le_pow_right (by decide) hsmall).trans (by decide)
  rw [meshGroup_erase b k s hi, hbMeshAtom_interval hH]
  have hupper : (hbAxisTop T b₀ i:ℝ) ≤ (H:ℝ)^G :=
    (by exact_mod_cast horig.trans hcap : (hbAxisTop T b₀ i:ℝ) ≤ H).trans hH'
  have hb := h q χ hχ hq d A X T j b₀
    (⌈r3Base H W (k i).val⌉₊-1) (min (H+1) ⌈r3Base H W ((k i).val+1)⌉₊-1)
    Y i F hF hd hdH hlo hupper
  refine hb.trans ?_
  have hsum := meshGroup_l1 (T := T) (P := primeRoughProduct H) (X := Y) hmain hL' b k (s.erase i)
  have hmul : ((2^(b i).val : ℕ):ℝ) * (hbLength b (s.erase i):ℝ) = hbLength b s :=
    by
      have he : hbLength b (s.erase i)*2^(b i).val = hbLength b s := prod_erase_mul _ _ hi
      exact_mod_cast (Nat.mul_comm ..).trans he
  have hL₀ := zero_lt_one.trans_le hL'
  have hx : 0 ≤ C * (hbAxisTop T b₀ i:ℝ) / Real.log H^(J+7) := by positivity
  calc
    _ ≤ (C * (hbAxisTop T b₀ i:ℝ) / Real.log H^(J+7)) *
          ((hbLength b (s.erase i):ℝ)*Real.log H^6) := by
      apply mul_le_mul_of_nonneg_left _ hx
      exact hsum.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL' hsmall) (by positivity))
    _ ≤ (C * (2*((2^b₀:ℕ):ℝ)) / Real.log H^(J+7)) *
          ((hbLength b (s.erase i):ℝ)*Real.log H^6) := by
      have h' : (hbAxisTop T b₀ i:ℝ) ≤ 2*((2^b₀:ℕ):ℝ) := by exact_mod_cast horig
      gcongr
    _ = (2*C) * (hbLength b s:ℝ) * Real.log H^6 / Real.log H^(J+7) := by
      rw [← hmul]
      dsimp [b₀]
      ring
    _ ≤ (4*C)*N*Real.log H^6/Real.log H^(J+7) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith [mul_le_mul_of_nonneg_left hN
        (show 0 ≤ 2*C*Real.log H^6 by positivity)]
    _ ≤ Real.log H*N*Real.log H^6/Real.log H^(J+7) := by gcongr
    _ = _ := by rw [pow_add]; field_simp

end

end Pascal.Prime

end SourcePrimeGroupWeight

section SourcePrimeBilinear

namespace Pascal.Prime

open Finset Filter ArithmeticFunction Real
open Goldbach.Dyadic2k.HighModulus WnqmGoldbach19.Boxes
open scoped Classical

noncomputable section

theorem mesh_length_split {H W j : ℕ} (k : Slot j → Fin (r3Count H W))
    (s : Finset (Slot j)) : meshLength k s * meshLength k sᶜ = meshLength k univ :=
  prod_mul_prod_compl s _

theorem hb_length_split {H j : ℕ} (b : Slot j → Fin (depth H))
    (s : Finset (Slot j)) : hbLength b s * hbLength b sᶜ = hbLength b univ :=
  prod_mul_prod_compl s _

theorem meshLength_of_nonzero {H T P j W n : ℕ} (hH : 1 < H)
    (b : Slot j → Fin (depth H)) (k : Slot j → Fin (r3Count H W))
    (s : Finset (Slot j)) (hw : meshWidth H W s.card ≤ 3/2)
    (hf : meshGroup (T := T) (P := P) b k s n ≠ 0) :
    (hbLength b s:ℝ) ≤ (3/2)*meshLength k s ∧
      meshLength k s ≤ (2:ℝ)^s.card*hbLength b s := by
  have hs := meshGroup_support hH b k s hf
  have hlo : (hbLength b s:ℝ) ≤ n := by exact_mod_cast hs.2.2.1
  have hup : (n:ℝ) ≤ (2:ℝ)^s.card*hbLength b s := by exact_mod_cast hs.2.2.2
  exact ⟨hlo.trans (hs.2.1.trans (mul_le_mul_of_nonneg_right hw (meshLength_pos k s).le)),hs.1.trans hup⟩

set_option maxHeartbeats 800000 in
theorem eventually_bilinear_cells (hGRH : Goldbach.GRH) (hII : TypeII)
    (a A W : ℕ) (ha : 1 ≤ a) (hW : 1 ≤ W) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1/10000) :
    ∀ᶠ H : ℕ in atTop, ∀ (l u : ℕ), H/2 ≤ l → u ≤ H →
    ∀ (j : ℕ) (_ : 1 ≤ j) (_ : j ≤ 3) (b : Slot j → Fin (depth H))
      (k : Slot j → Fin (r3Count H W)) (s : Finset (Slot j)),
      meshInterior H W l u k →
      (H:ℝ)^(6/100:ℝ) ≤ (hbLength b s:ℝ) →
      (hbLength b s:ℝ) ≤ (H:ℝ)^(374/1000:ℝ) →
      (∃ i ∈ s, (H:ℝ)^(1/100:ℝ) ≤ ((2^(b i).val:ℕ):ℝ)) →
      ∀ Q lam, Q ≤ (H:ℝ)^(5/8-η) → TriplyFactorable Q lam →
        |∑ q ∈ sourceModuli a Q, lam q *
          centeredOn a q (Ioc l u)
            (hbMeshBox (T := Nat.nthRoot 3 H) (P := primeRoughProduct H) W b k)| ≤
          (H:ℝ)/Real.log H^A := by
  obtain ⟨K,U,G,J,hII⟩ := hII a η A 1 ha hη hη'
  have hSW := eventually_groupSW hGRH (η := 1/200) (by norm_num) U (G+1) J (by omega)
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlog := Real.tendsto_log_atTop.comp ht
  filter_upwards [hII,hSW,eventually_groupRough K,eventually_meshWidth W hW,
    eventually_scale_room,hlog.eventually_ge_atTop 12, eventually_gt_atTop 1,
    ht.eventually ((tendsto_rpow_atTop (show (0:ℝ) < 1/200 by norm_num)).eventually_ge_atTop 2),
    ht.eventually ((tendsto_rpow_atTop (show (0:ℝ) < 1/1000 by norm_num)).eventually_ge_atTop 128)]
    with H hII hSW hrough hw hroom h12 hH hηbig hbig
  intro l u hlu hu j hj hj' b k s hk hslo hshi hi Q lam hQ hl
  rcases hi with ⟨i,hi,hib⟩
  set T := Nat.nthRoot 3 H
  set P := primeRoughProduct H
  let F := meshGroup (T := T) (P := P) b k s
  let B := meshGroup (T := T) (P := P) b k sᶜ
  have hbox : hbMeshBox (T := T) (P := P) W b k = B*F := by
    rw [meshBox_split b k s,mul_comm]
  rw [hbox]
  by_cases hz : ∀ n ∈ Ioc l u, (B*F) n = 0
  · have hzero (q : ℕ) : centeredOn a q (Ioc l u) (B*F) = 0 :=
      sum_eq_zero fun n hn => by rw [hz _ hn,zero_mul]
    simp [hzero]
    positivity
  push Not at hz
  obtain ⟨n, hn, hne⟩ := hz
  obtain ⟨m₀,n₀,hmn,hm₀,hn₀⟩ := pair_nonzero hne
  have hcard : Fintype.card (Slot j) ≤ 6 := by rw [slot_card hj]; omega
  have hs₆ (t : Finset (Slot j)) : t.card ≤ 6 := (card_le_univ _).trans hcard
  have hmw (t : Finset (Slot j)) : meshWidth H W t.card ≤ 3/2 :=
    (meshWidth_mono H W (hs₆ t)).trans hw
  have hP := meshLength_of_nonzero hH b k s (hmw s) hn₀
  have hB := meshLength_of_nonzero hH b k sᶜ (hmw _) hm₀
  have hH₀ : (0:ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hH₁ : (1:ℝ) ≤ H := by exact_mod_cast hH.le
  have hNlo : (H:ℝ)^(6/100:ℝ) ≤ (3/2)*meshLength k s := hslo.trans hP.1
  have hMlo : (H:ℝ)^(625/1000:ℝ) ≤ (3/2)*meshLength k sᶜ := by
    have hnH : n ∈ Ioc (H/2) H :=
      mem_Ioc.mpr ⟨hlu.trans_lt (mem_Ioc.mp hn).1,(mem_Ioc.mp hn).2.trans hu⟩
    have htot : n ≤ 2^(2*j) * hbLength b univ := by
      have he := Nat.mul_le_mul (meshGroup_support hH b k sᶜ hm₀).2.2.2
        (meshGroup_support hH b k s hn₀).2.2.2
      rw [hmn] at he
      refine he.trans_eq ?_
      rw [mul_mul_mul_comm,← pow_add,
        show hbLength b sᶜ * hbLength b s = hbLength b univ by rw [mul_comm,hb_length_split]]
      congr 2
      simp [add_comm,slot_card hj]
    have h1 : (H:ℝ) ≤ 128*(hbLength b univ:ℝ) := by
      have hn' : H ≤ 2*n := by have := (mem_Ioc.mp hnH).1; omega
      have h64 : (2:ℕ)^(2*j) ≤ 64 := by
        exact (Nat.pow_le_pow_right (by decide) (by omega : 2*j ≤ 6)).trans (by decide)
      exact_mod_cast hn'.trans ((Nat.mul_le_mul_left 2
        (htot.trans (Nat.mul_le_mul_right _ h64))).trans_eq (by ring))
    have h2 : (H:ℝ)^(999/1000:ℝ) ≤ hbLength b univ := by
      rw [show (999/1000:ℝ)=1-1/1000 by norm_num,Real.rpow_sub hH₀,Real.rpow_one,
        div_le_iff₀ (by positivity)]
      exact h1.trans (by nlinarith [mul_le_mul_of_nonneg_right hbig (Nat.cast_nonneg (α := ℝ) (hbLength b univ))])
    have h3 : (H:ℝ)^(625/1000:ℝ) * (H:ℝ)^(374/1000:ℝ) ≤
        (hbLength b sᶜ:ℝ)*(H:ℝ)^(374/1000:ℝ) := by
      rw [← Real.rpow_add hH₀, show (625/1000+374/1000:ℝ)=999/1000 by norm_num]
      refine h2.trans ?_
      rw [← hb_length_split b s, Nat.cast_mul,mul_comm]
      exact mul_le_mul_of_nonneg_left hshi (by positivity)
    exact (le_of_mul_le_mul_right h3 (by positivity)).trans hB.1
  let N := meshScale (meshLength k s)
  let M := meshScale (meshLength k sᶜ)
  have hN4 : 4 ≤ meshLength k s := by linarith [hroom.1]
  have hM4 : 4 ≤ meshLength k sᶜ := by linarith [hroom.2.1]
  have hNs := meshScale_le_add_one (meshLength k s)
  have hMs := meshScale_le_add_one (meshLength k sᶜ)
  have hnlo : (H:ℝ)^(59/1000:ℝ) ≤ N := by
    dsimp [N]
    have hp : 1 ≤ (H:ℝ)^(59/1000:ℝ) := Real.one_le_rpow hH₁ (by norm_num)
    linarith [hroom.2.2.1]
  have hnup : (N:ℝ) ≤ (H:ℝ)^(3/8:ℝ) := by
    have h64 : (2:ℝ)^s.card ≤ 64 :=
      (pow_le_pow_right₀ (by norm_num) (hs₆ s)).trans (by norm_num)
    exact (meshScale_lt (by linarith)).le.trans (hP.2.trans
      ((mul_le_mul h64 hshi (by positivity) (by norm_num)).trans hroom.2.2.2.1))
  have hM1 : 2 ≤ M := by exact_mod_cast (show (2:ℝ) ≤ M by dsimp [M]; linarith)
  have hN1 : 2 ≤ N := by exact_mod_cast (show (2:ℝ) ≤ N by dsimp [N]; linarith)
  have hplus : (M:ℝ)*N ≤ H := by
    have h := mul_le_mul (meshScale_lt (by linarith : 1 ≤ meshLength k sᶜ)).le
      (meshScale_lt (by linarith : 1 ≤ meshLength k s)).le (Nat.cast_nonneg _)
      (meshLength_pos k _).le
    rw [mul_comm (meshLength k sᶜ),mesh_length_split] at h
    refine h.trans ?_
    exact (le_mul_of_one_le_left (meshLength_pos k univ).le (meshWidth_ge H W _)).trans (hk.2.trans (by exact_mod_cast hu))
  have hminus : (H:ℝ) / Real.log H ≤ (M:ℝ)*N := by
    have hfull := (meshGroup_support hH b k univ
      (show meshGroup (T := T) (P := P) b k univ n ≠ 0 by
        change hbMeshBox (T := T) (P := P) W b k n ≠ 0; simpa [hbox] using hne)).2.1
    have hn' : (H:ℝ) ≤ 2*n := by
      have := (mem_Ioc.mp hn).1
      exact_mod_cast (show H ≤ 2*n by omega)
    have hfull' := hfull.trans (mul_le_mul_of_nonneg_right (hmw univ) (meshLength_pos k univ).le)
    have hhalf : meshLength k sᶜ ≤ 2*M ∧ meshLength k s ≤ 2*N := by
      dsimp [M,N]
      constructor <;> linarith
    have hp := mul_le_mul hhalf.2 hhalf.1 (meshLength_pos k _).le (by positivity : 0 ≤ 2*(N:ℝ))
    rw [mesh_length_split] at hp
    have h : (H:ℝ) ≤ 12*(M:ℝ)*N := by nlinarith
    apply (div_le_iff₀ (by linarith : 0 < Real.log H)).mpr
    change 12 ≤ Real.log H at h12
    have he := mul_le_mul_of_nonneg_left h12 (show 0 ≤ (M:ℝ)*N by positivity)
    exact h.trans (by simpa only [mul_assoc,mul_comm,mul_left_comm] using he)
  have hMN : M*N ≤ H := by exact_mod_cast hplus
  have hMh : 2*M ≤ H := (by simpa only [mul_comm 2 M] using Nat.mul_le_mul_left M hN1 : 2*M ≤ M*N).trans hMN
  have hNh : 2*N ≤ H := (Nat.mul_le_mul_right N hM1).trans hMN
  have hMF : ∀ m, B m ≠ 0 → m ∈ Ioc M (2*M) := fun _ hm =>
    meshGroup_dyadic hH b k sᶜ hM4 (hmw _) hm
  have hNF : ∀ n, F n ≠ 0 → n ∈ Ioc N (2*N) := fun _ hn =>
    meshGroup_dyadic hH b k s hN4 (hmw _) hn
  have hinside (m n : ℕ) (hm : B m ≠ 0) (hn : F n ≠ 0) : m*n ∈ Ioc l u := by
    
    have hm' := meshGroup_support hH b k sᶜ hm
    have hn' := meshGroup_support hH b k s hn
    have hmin : meshLength k univ ≤ (m:ℝ)*n := by
      rw [← mesh_length_split k s,mul_comm]
      exact mul_le_mul hm'.1 hn'.1 (meshLength_pos k _).le (Nat.cast_nonneg _)
    have htop : (m:ℝ)*n ≤ meshWidth H W (Fintype.card (Slot j))*meshLength k univ := by
      have hmesh := (meshWidth_ge H W sᶜ.card).trans' zero_le_one
      have hx := mul_le_mul hm'.2.1 hn'.2.1 (Nat.cast_nonneg _)
        (mul_nonneg hmesh (meshLength_pos k sᶜ).le)
      refine hx.trans_eq ?_
      rw [mul_mul_mul_comm,
        show meshLength k sᶜ * meshLength k s = meshLength k univ by rw [mul_comm,mesh_length_split]]
      congr 1
      unfold meshWidth
      rw [← pow_add]
      congr 1
      simp [add_comm]
    exact mem_Ioc.mpr ⟨by exact_mod_cast hk.1.trans_le hmin,by exact_mod_cast htop.trans hk.2⟩
  simp_rw [centered_rectangle hMF hNF hinside]
  have hxi : (H:ℝ)^(1/200:ℝ) ≤ ((2^(b i).val-1:ℕ):ℝ) := by
    rw [Nat.cast_sub (Nat.one_le_two_pow),Nat.cast_one]
    have he : (H:ℝ)^(1/100:ℝ) = ((H:ℝ)^(1/200:ℝ))^2 := by
      rw [← Real.rpow_mul_natCast (by positivity)]; congr 1; norm_num
    rw [he] at hib
    nlinarith [sq_nonneg ((H:ℝ)^(1/200:ℝ)-2)]
  have hcap : 64*hbLength b s ≤ H := by
    have hpow : (H:ℝ)^(374/1000:ℝ)*(H:ℝ)^(1/1000:ℝ) ≤ (H:ℝ) := by
      rw [← Real.rpow_add hH₀]
      exact Real.rpow_le_self_of_one_le hH₁ (by norm_num)
    change 128 ≤ (H:ℝ)^(1/1000:ℝ) at hbig
    have hc : (64:ℝ) ≤ (H:ℝ)^(1/1000:ℝ) := by linarith
    have he := (mul_le_mul hc hshi (Nat.cast_nonneg _) (Real.rpow_nonneg hH₀.le _)).trans
      ((mul_comm ..).le.trans hpow)
    exact_mod_cast he
  have hic : 2*2^(b i).val ≤ H := by
    have he : hbLength b (s.erase i)*2^(b i).val = hbLength b s := prod_erase_mul _ _ hi
    have hp := Finset.prod_pos (s := s.erase i) (fun z _ => Nat.two_pow_pos (b z).val)
    change 0 < hbLength b (s.erase i) at hp
    have hbi : 2^(b i).val ≤ hbLength b s := (Nat.le_mul_of_pos_left _ hp).trans_eq he
    exact ((Nat.mul_le_mul_left 2 hbi).trans (Nat.mul_le_mul_right _ (by decide))).trans hcap
  have hflo : (hbLength b s:ℝ) ≤ 2*N := by
    dsimp [N]
    linarith
  have hsw' := hSW T j W b k s i N hi (hs₆ _) hxi hic hcap hflo
  have hsw : SW H N U G J F := by
    intro q _ χ hχ hq d X Y hd hdH
    exact hsw' q χ hχ hq d X Y hd
      (hdH.trans (pow_le_pow_right₀ hH₁ (Nat.le_succ _)))
  refine hII M N F B Q lam (by omega) (by omega) hnlo hnup hMN ?_
    (fun m hm => ?_) (fun n hn => ⟨?_,?_⟩) hsw hQ hl
  · simpa using hminus
  · exact meshGroup_size ((Nat.zero_le M).trans_lt (mem_Ioc.mp hm).1)
      ((mem_Ioc.mp hm).2.trans hMh) (by linarith) b k _ (hs₆ _)
  · exact meshGroup_size ((Nat.zero_le N).trans_lt (mem_Ioc.mp hn).1)
      ((mem_Ioc.mp hn).2.trans hNh) (by linarith) b k _ (hs₆ _)
  · exact hrough T j W n b k s

end

end Pascal.Prime

end SourcePrimeBilinear

section SourcePrimeOne

open private Goldbach.Dyadic2k.HighModulus.r3_prefix_sum from Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part008

namespace Pascal.Prime

open Finset
open Goldbach.Dyadic2k.HighModulus (hbKernel r3_abel_bound)
open SingleSmoothHighModulus.Task3.Bonferroni (trunc divisor trunc_eq_signed_layers)
open SingleSmoothHighModulus.Task3.R2Rows
  (product_divisor_test interval_multiples_sum retained_layer_card)
open scoped Pointwise

noncomputable section

theorem weighted_interval_center {a q : ℕ} [NeZero q] (ha : a.Coprime q)
    (u L U : ℕ) (F : ℕ → ℝ) (hm : Monotone F) (hF0 : F 0 = 0) :
    |∑ v ∈ Ico L U, F v * hbKernel a q (u*v)| ≤ 4 * F U := by
  by_cases hU : U = 0
  · simp [hU, hF0]
  let G (v : ℕ) : ℝ := if L ≤ v then F v else 0
  have hG0 : G 0 = 0 := by simp [G, hF0]
  have hG : Monotone G := by
    intro v w hvw
    dsimp [G]
    split_ifs with hv hw
    · exact hm hvw
    · exact (hw (hv.trans hvw)).elim
    · exact hF0 ▸ hm (Nat.zero_le w)
    · exact le_rfl
  have he : (∑ v ∈ Ico L U, F v * hbKernel a q (u*v)) =
      ∑ v ∈ range U, G v * hbKernel a q (u*v) := by
    simp only [G, ite_mul, zero_mul, ← sum_filter]
    congr 1
    ext v
    simp [and_comm]
  rw [he, ← Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hU)]
  have hbound := r3_abel_bound G (fun v => hbKernel a q (u*v)) hG hG0
    (fun N => Goldbach.Dyadic2k.HighModulus.r3_prefix_sum ha N u) (U-1)
  refine hbound.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  simp only [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hU), G]
  split
  · exact hm (Nat.sub_le _ _)
  · exact hF0 ▸ hm (Nat.zero_le U)

theorem product_divisor_interval_center {a q : ℕ} [NeZero q] (ha : a.Coprime q)
    (u L U d : ℕ) (hd : 0 < d) (F : ℕ → ℝ) (hm : Monotone F) (hF0 : F 0 = 0) :
    |∑ v ∈ (Ico L U).filter (fun v => d ∣ u*v), F v * hbKernel a q (u*v)| ≤ 4 * F U := by
  let t := d / d.gcd u
  have ht : 0 < t := Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_left _ _))
    (Nat.gcd_pos_of_pos_left _ hd)
  have he : (Ico L U).filter (fun v => d ∣ u*v) = (Ico L U).filter (fun v => t ∣ v) := by
    ext v
    simp only [mem_filter, product_divisor_test d u v hd, t]
  rw [he, interval_multiples_sum _ _ _ ht]
  let F' (v : ℕ) := F (min U (t*v))
  have hF' : Monotone F' := fun v w hvw =>
    hm (min_le_min_left U (Nat.mul_le_mul_left t hvw))
  have hF'0 : F' 0 = 0 := by simp [F', hF0]
  have he' : (∑ v ∈ Ico (L ⌈/⌉ t) (U ⌈/⌉ t),
      F (t*v) * hbKernel a q (u*(t*v))) =
      ∑ v ∈ Ico (L ⌈/⌉ t) (U ⌈/⌉ t), F' v * hbKernel a q ((u*t)*v) := by
    refine sum_congr rfl fun v hv => ?_
    have huv : t*v < U := by
      by_contra! h
      exact (mem_Ico.mp hv).2.not_ge ((ceilDiv_le_iff_le_mul ht).mpr h)
    change F (t*v) * hbKernel a q (u*(t*v)) =
      F (min U (t*v)) * hbKernel a q ((u*t)*v)
    rw [min_eq_right huv.le, mul_assoc]
  rw [he']
  exact (weighted_interval_center ha (u*t) _ _ F' hF' hF'0).trans
    (mul_le_mul_of_nonneg_left (hm (min_le_left _ _)) (by norm_num))

 
theorem truncated_one_row {a q : ℕ} [NeZero q] (ha : a.Coprime q)
    (P w D u L U : ℕ) (hw : 0 < w) (hP : ∀ p ∈ P.primeFactors, p ≤ w)
    (F : ℕ → ℝ) (hm : Monotone F) (hF0 : F 0 = 0) :
    |∑ v ∈ Ico L U, (trunc P D (u*v) : ℝ) *
      (F v * hbKernel a q (u*v))| ≤ (D+1:ℝ) * (w:ℝ)^D * (4*F U) := by
  let K := fun v => F v * hbKernel a q (u*v)
  have expn (n : ℕ) :
      (trunc P D n : ℝ) =
      ∑ j ∈ range (D+1), ∑ s ∈ P.primeFactors.powersetCard j,
        if divisor s ∣ n then (-1:ℝ)^j else 0 := by
    rw [trunc_eq_signed_layers]
    push_cast
    rfl
  change |∑ v ∈ Ico L U, (trunc P D (u*v) : ℝ)*K v| ≤ _
  simp_rw [expn, sum_mul]
  rw [sum_comm]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _j ∈ range (D+1), (w:ℝ)^D * (4*F U) := by
      apply sum_le_sum
      intro j hj
      have hjt := Nat.le_of_lt_succ (mem_range.mp hj)
      rw [sum_comm]
      apply (abs_sum_le_sum_abs _ _).trans
      calc
        _ ≤ ∑ _s ∈ P.primeFactors.powersetCard j, 4*F U := by
          apply sum_le_sum
          intro s hs
          have hd : 0 < divisor s := Finset.prod_pos fun p hp =>
            (Nat.prime_of_mem_primeFactors ((mem_powersetCard.mp hs).1 hp)).pos
          simp_rw [ite_mul, zero_mul, ← sum_filter, ← mul_sum, abs_mul, abs_pow,
            abs_neg, abs_one, one_pow, one_mul]
          exact product_divisor_interval_center ha u L U _ hd F hm hF0
        _ ≤ _ := by
          simp only [sum_const, nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg (by norm_num) (hF0 ▸ hm (Nat.zero_le U)))
          exact_mod_cast retained_layer_card P w D j hw hP hjt
    _ = _ := by simp; ring

end

end Pascal.Prime

end SourcePrimeOne

end PsLibPPrime073Scope
