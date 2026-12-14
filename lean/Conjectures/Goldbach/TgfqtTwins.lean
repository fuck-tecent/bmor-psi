import Mathlib
import Conjectures.Goldbach.TgfqtShort
import Conjectures.Goldbach.TgfqtLong
import Conjectures.Goldbach.TgfqtMainTerm
import Conjectures.TwinPrimes.FqtShortLongAssembly

open Finset Polynomial FqtBezoutUnitsAndProgressionAvgAux FqtAssembly
open scoped Classical
noncomputable section


set_option maxHeartbeats 2000000 in
theorem Conjectures.Goldbach.TgfqtTwins : (by
  classical
  exact
    ∀ (K : Type) [Field K] [Fintype K],
    let q : ℝ := Fintype.card K
    let M := fun (n : ℕ) (f : Polynomial K) => f.Monic ∧ f.natDegree = n
    let factor := fun (h P : Polynomial K) =>
      let r := q ^ P.natDegree
      if P.Monic ∧ Irreducible P then (if P ∣ h then r / (r - 1) else 1 - 1 / (r - 1) ^ 2) else 1
    let S := fun h => ∏' P : Polynomial K, factor h P
    ∀ (p : ℕ) [CharP K p], p.Prime → Odd p → (600 * Real.exp 1 * p : ℝ) ^ 2 < q →
    ∃ c B : ℝ, 0 < c ∧ 0 < B ∧
    ∀ (n : ℕ) (h : Polynomial K), h ≠ 0 → h.natDegree < n →
    |(n:ℝ)^2 * (Set.ncard {f : Polynomial K | M n f ∧ Irreducible f ∧ Irreducible (f + h)} : ℝ) - S h * q^n| ≤ B * q ^ ((1-c) * n)) := by
  classical
  intro K _ _ q M factor S p _ hp ho hq
  have hq1 : 1 < q := by
    unfold q
    exact_mod_cast (Fintype.one_lt_card (α := K))
  let δ := Real.logb q (Real.sqrt q / (600 * Real.exp 1 * p)) / 2
  have hδ : 0 < δ := by
    have hp' : 0 < p := hp.pos
    have hx : 600 * Real.exp 1 * p < Real.sqrt q :=
      (Real.lt_sqrt (by positivity)).mpr hq
    exact div_pos (Real.logb_pos hq1 ((one_lt_div (by positivity)).mpr hx)) (by norm_num)
  obtain ⟨A,hA,ha⟩ := Conjectures.Goldbach.TgfqtShort K p hp ho hq
  obtain ⟨b,B,hb,hB,hl⟩ := Conjectures.Goldbach.TgfqtLong K p hp ho hq
  obtain ⟨e,D,he,hD,ht⟩ := Conjectures.Goldbach.TgfqtMainTerm K p hp ho hq
  let d := min (min (1/4) (δ/3)) (min b e)
  have hd : 0 < d := by unfold d; positivity
  have hd1 : d ≤ 1/4 := (min_le_left _ _).trans (min_le_left _ _)
  have hd2 : 3*d ≤ δ := by
    have hu : d ≤ δ/3 := (min_le_left _ _).trans (min_le_right _ _)
    linarith only [hu]
  have hdb : d ≤ b := (min_le_right _ _).trans (min_le_left _ _)
  have hde : d ≤ e := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨C,hC,habs⟩ := absorb hq1 hd (show 0 < 4+A+B+D by positivity)
  refine ⟨d/2,C,by positivity,hC,?_⟩
  intro n h hh hlt
  let φ (g : K[X]) : ℝ := Set.ncard {a : K[X] | a.degree < g.degree ∧ IsCoprime a g}
  have hφ (g : K[X]) (hg : g.Monic) : φ g = phi g := by
    have heq : {a : K[X] | a.degree < g.degree ∧ IsCoprime a g} =
        ↑(sel (low g.natDegree) (fun a => IsCoprime a g)) := by
      ext a
      rw [Set.mem_ofPred_eq,mem_coe,mem_sel,mem_low_iff_degree_lt,degree_eq_natDegree hg.ne_zero]
    unfold φ phi
    rw [heq,Set.ncard_coe_finset]
  have hap (g : K[X]) (hg : g.Monic) (hs : Squarefree g)
      (hg1 : 1 ≤ g.natDegree) (hg2 : g.natDegree ≤ cut n) (hc : IsCoprime h g) :
      |ap n g h - q^n / phi g| ≤ A * q ^ ((1-δ)*((n:ℝ)-g.natDegree)) := by
    have ha' := ha n g.natDegree g h hg1 hg2 ⟨hg,rfl⟩ hs hc
    let T := sel (mon n) (fun G => g ∣ G - h)
    have heq : (∑ᶠ f : K[X], if M n f ∧ g ∣ f-h then TgfqtLongProof.mang f else 0) =
        ap n g h := by
      rw [finsum_eq_sum_of_support_subset _ (s := T)]
      · apply sum_congr rfl
        intro f hf
        have hf' := mem_sel.mp hf
        have hfM := mem_mon_iff.mp hf'.1
        rw [ite_eq_left (show M n f ∧ g ∣ f-h from ⟨hfM,hf'.2⟩)]
        exact TgfqtLongProof.eq_mang hfM.1.ne_zero
      · intro f hf
        have hm : M n f ∧ g ∣ f-h := by
          by_contra hn
          exact hf (ite_eq_right hn)
        exact mem_sel.mpr ⟨mem_mon_iff.mpr hm.1,hm.2⟩
    rw [← heq,← hφ g hg,← Nat.cast_sub (hg2.trans (cut_le n))]
    exact ha'
  have hsh := short_error hh hlt (q := q) rfl hq1.le hA hd hd1 hd2 hap
  have hlong : |∑ j ∈ Icc (cut n+1) n, piece n h j| ≤
      B * (n:ℝ)^4 * q^((1-b)*n) := by
    have hl' := hl n h hh hlt
    change |∑ j ∈ Ioc (cut n) n, TgfqtLongProof.term n h j| ≤ _ at hl'
    rw [show Ioc (cut n) n = Icc (cut n + 1) n from (Finset.Icc_succ_left_eq_Ioc _ _).symm] at hl'
    suffices heq : (∑ j ∈ Icc (cut n+1) n, TgfqtLongProof.term n h j) =
        ∑ j ∈ Icc (cut n+1) n, piece n h j by rwa [heq] at hl'
    apply sum_congr rfl
    intro j hj
    rw [TgfqtLongProof.term_units, piece]
    apply congrArg ((j:ℝ) * ·)
    apply sum_congr rfl
    intro g hg
    rw [TgfqtLongProof.eq_mobZ]
    apply congrArg ((mu g:ℝ) * ·)
    apply sum_congr rfl
    intro u hu
    have hm := TgfqtLongProof.mon_add_prod hlt (mem_Icc.mp hj).2
      (mem_sel.mp hg).1 (mem_sel.mp hu).1
    exact TgfqtLongProof.eq_mang (mem_mon_iff.mp hm).1.ne_zero
  have htail : |(∑ j ∈ Icc 1 (cut n), mainTerm h j) + S h| ≤ D * q ^ (-e*n) := by
    have ht' := ht n h hh hlt
    let R (j : ℕ) := (j:ℝ) * ∑ᶠ g : K[X], if M j g ∧ IsCoprime g h then
      TgfqtLongProof.mob g / φ g else 0
    change |(∑ j ∈ range (cut n + 1), R j) + S h| ≤ _ at ht'
    have hR (j : ℕ) : R j = mainTerm h j := by
      unfold R M mainTerm
      rw [TgfqtLongProof.finsum_units]
      apply congrArg ((j:ℝ) * ·)
      apply sum_congr rfl
      intro g hg
      rw [TgfqtLongProof.eq_mobZ,hφ g (mem_mon_iff.mp (mem_sel.mp hg).1).1]
      rfl
    have heq : range (cut n + 1) = insert 0 (Icc 1 (cut n)) := by
      ext i
      simp only [mem_range,mem_insert,mem_Icc]
      omega
    rw [heq,sum_insert (by simp),show R 0 = 0 by simp [R],zero_add,
      sum_congr rfl (fun j _ => hR j)] at ht'
    exact ht'
  have hbound := assembly_bound hh hlt (q := q) rfl hq1 hd1 hdb hde hB hD
    (S := S h) hsh hlong htail
  have heq : {f : K[X] | M n f ∧ Irreducible f ∧ Irreducible (f+h)} =
      ↑(sel (mon n) (fun f => Irreducible f ∧ Irreducible (f+h))) := by
    ext f
    rw [Set.mem_ofPred_eq,mem_coe,mem_sel,mem_mon_iff]
  rw [heq,Set.ncard_coe_finset,mul_comm ((n:ℝ)^2)]
  exact hbound.2.trans (habs n)
