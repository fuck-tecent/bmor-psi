import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Prime045
import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.SieveGh011
import Conjectures.Goldbach.WorstNumeratorQuadraticMean.Goldbach19.FactorSupport
import Conjectures.Goldbach.WorstNumeratorQuadraticMean.Goldbach19.FactorTuples
import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.SieveGh008
import Mathlib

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
    simp only [g,dif_pos hi]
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
