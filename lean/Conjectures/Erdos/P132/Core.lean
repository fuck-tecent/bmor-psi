import Mathlib
-- Adapted from Jiacheng Shi (shijc25), revision 8cf88198, Apache-2.0.
-- Reorganized for 4.36. See P132 for credits and license.

namespace OMA.S_erdos_132

open Filter
open scoped Topology Classical

noncomputable def pairMultiplicity (A : Finset (EuclideanSpace ℝ (Fin 2))) (d : ℝ) : ℕ :=
  ((A.offDiag.filter (fun p => dist p.1 p.2 = d)).card) / 2

noncomputable def rareDistances (A : Finset (EuclideanSpace ℝ (Fin 2))) : Finset ℝ :=
  (A.offDiag.image (fun p => dist p.1 p.2)).filter
    (fun d => 1 ≤ pairMultiplicity A d ∧ pairMultiplicity A d ≤ A.card)

noncomputable def minRareCount (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ A : Finset (EuclideanSpace ℝ (Fin 2)),
    A.card = n ∧ (rareDistances A).card = k}

end OMA.S_erdos_132

namespace Matematyka.Erdos132

open scoped Classical
open Real Finset

abbrev Pt := EuclideanSpace ℝ (Fin 2)

noncomputable def mkPt (x y : ℝ) : Pt := !₂[x, y]

lemma mkPt_zero (x y : ℝ) : (mkPt x y) 0 = x := by simp [mkPt]
lemma mkPt_one (x y : ℝ) : (mkPt x y) 1 = y := by simp [mkPt]

lemma dist_sq_pt (a b : Pt) :
    dist a b ^ 2 = (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

lemma norm_sq_pt (a : Pt) :
    ‖a‖ ^ 2 = a 0 ^ 2 + a 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [sq_abs]

lemma inner_pt (a b : Pt) :
    inner ℝ a b = a 0 * b 0 + a 1 * b 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

lemma dist_sq_mkPt (x₁ y₁ x₂ y₂ : ℝ) :
    dist (mkPt x₁ y₁) (mkPt x₂ y₂) ^ 2 = (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
  rw [dist_sq_pt, mkPt_zero, mkPt_one, mkPt_zero, mkPt_one]

section CoreDefinitions

noncomputable def distSet (X : Finset Pt) : Finset ℝ :=
  X.offDiag.image (fun pq => dist pq.1 pq.2)

def PairHasDist (d : ℝ) (s : Finset Pt) : Prop :=
  ∃ p ∈ s, ∃ q ∈ s, p ≠ q ∧ dist p q = d

noncomputable def distMult (X : Finset Pt) (d : ℝ) : ℕ :=
  ((X.powersetCard 2).filter (PairHasDist d)).card

noncomputable def rareDistances (X : Finset Pt) : Finset ℝ :=
  (distSet X).filter (fun d => distMult X d ≤ X.card)

def Erdos132For (n : ℕ) : Prop :=
  ∀ X : Finset Pt, X.card = n → 2 ≤ (rareDistances X).card

def Erdos132Conjecture : Prop :=
  ∀ n ≥ 5, Erdos132For n

lemma pairHasDist_pair_iff {p q : Pt} (hpq : p ≠ q) (d : ℝ) :
    PairHasDist d {p, q} ↔ dist p q = d := by
  constructor
  · rintro ⟨a, ha, b, hb, hab, hd⟩
    simp only [mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (hab rfl).elim
    · exact hd
    · rw [dist_comm]; exact hd
    · exact (hab rfl).elim
  · intro hd
    exact ⟨p, mem_insert_self _ _, q, mem_insert_of_mem (mem_singleton_self _), hpq, hd⟩

lemma mem_distSet_iff (X : Finset Pt) (d : ℝ) :
    d ∈ distSet X ↔ ∃ p ∈ X, ∃ q ∈ X, p ≠ q ∧ dist p q = d := by
  simp only [distSet, mem_image, mem_offDiag]
  constructor
  · rintro ⟨⟨p, q⟩, ⟨hp, hq, hpq⟩, rfl⟩
    exact ⟨p, hp, q, hq, hpq, rfl⟩
  · rintro ⟨p, hp, q, hq, hpq, rfl⟩
    exact ⟨(p, q), ⟨hp, hq, hpq⟩, rfl⟩

lemma distMult_pos_of_mem_distSet {X : Finset Pt} {d : ℝ} (hd : d ∈ distSet X) :
    1 ≤ distMult X d := by
  obtain ⟨p, hp, q, hq, hpq, rfl⟩ := (mem_distSet_iff X d).mp hd
  refine Finset.card_pos.mpr ⟨{p, q}, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
  · exact Finset.mem_powersetCard.mpr ⟨Finset.insert_subset_iff.mpr ⟨hp, Finset.singleton_subset_iff.mpr hq⟩,
      Finset.card_pair hpq⟩
  · exact (pairHasDist_pair_iff hpq (dist p q)).mpr rfl

lemma pos_of_mem_distSet {X : Finset Pt} {d : ℝ} (hd : d ∈ distSet X) : 0 < d := by
  obtain ⟨p, _, q, _, hpq, rfl⟩ := (mem_distSet_iff X d).mp hd
  exact dist_pos.mpr hpq

lemma sum_distMult_eq_choose (X : Finset Pt) :
    ∑ d ∈ distSet X, distMult X d = Nat.choose X.card 2 := by
  rw [← Finset.card_powersetCard 2 X]
  unfold distMult
  rw [← Finset.card_biUnion]
  · congr 1
    ext s
    simp only [mem_biUnion, mem_filter, mem_powersetCard]
    constructor
    · rintro ⟨d, _, hs, _⟩
      exact hs
    · intro hs
      obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp hs.2
      have hpX : p ∈ X := hs.1 (mem_insert_self _ _)
      have hqX : q ∈ X := hs.1 (mem_insert_of_mem (mem_singleton_self _))
      refine ⟨dist p q, (mem_distSet_iff X _).mpr ⟨p, hpX, q, hqX, hpq, rfl⟩,
        hs, (pairHasDist_pair_iff hpq _).mpr rfl⟩
  · intro d₁ _ d₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro s hs₁ hs₂
    simp only [mem_filter, mem_powersetCard] at hs₁ hs₂
    obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp hs₁.1.2
    have h1 := (pairHasDist_pair_iff hpq d₁).mp hs₁.2
    have h2 := (pairHasDist_pair_iff hpq d₂).mp hs₂.2
    exact hne (h1.symm.trans h2)

lemma sum_erase_distMult (X : Finset Pt) (d : ℝ) :
    ∑ y ∈ X, distMult (X.erase y) d = (X.card - 2) * distMult X d := by
  classical
  let E := (X.powersetCard 2).filter (PairHasDist d)
  have hsub : ∀ y ∈ X, (X.erase y).powersetCard 2 =
      (X.powersetCard 2).filter (fun s => y ∉ s) := by
    intro y _
    ext s
    simp only [mem_powersetCard, mem_filter, Finset.subset_erase]
    tauto
  have hswap : ∀ y ∈ X, distMult (X.erase y) d =
      ∑ s ∈ E, if y ∉ s then 1 else 0 := by
    intro y hy
    unfold distMult
    rw [hsub y hy, Finset.filter_comm]
    simp [E, Finset.card_filter]
  calc
    ∑ y ∈ X, distMult (X.erase y) d
      = ∑ y ∈ X, ∑ s ∈ E, (if y ∉ s then 1 else 0) := Finset.sum_congr rfl hswap
    _ = ∑ s ∈ E, ∑ y ∈ X, (if y ∉ s then 1 else 0) := Finset.sum_comm
    _ = ∑ _s ∈ E, (X.card - 2) := by
        refine Finset.sum_congr rfl ?_
        intro s hs
        have hs' : s ⊆ X ∧ s.card = 2 := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hs).1
        have hfeq : X.filter (fun y => y ∉ s) = X \ s := by ext y; simp
        rw [← Finset.card_filter, hfeq, Finset.card_sdiff, Finset.inter_eq_left.mpr hs'.1, hs'.2]
    _ = (X.card - 2) * distMult X d := by
        simp [E, distMult, Nat.mul_comm]

lemma card_erase_sub_one_ge {X : Finset Pt} {d₀ : ℝ} (hd₀ : d₀ ∈ distSet X) :
    (distSet X \ {d₀}).card = (distSet X).card - 1 := by
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hd₀),
    Finset.card_singleton]

lemma erdos132_of_many_distances {X : Finset Pt}
    (hrare : 1 ≤ (rareDistances X).card)
    (hmany : Nat.choose X.card 2 < 1 + ((distSet X).card - 1) * (X.card + 1)) :
    2 ≤ (rareDistances X).card := by
  by_contra hlt
  have hr1 : (rareDistances X).card = 1 := by omega
  obtain ⟨d₀, hd₀_eq⟩ := Finset.card_eq_one.mp hr1
  have hd₀_mem : d₀ ∈ rareDistances X := hd₀_eq ▸ Finset.mem_singleton_self d₀
  have hd₀_dist : d₀ ∈ distSet X := (Finset.mem_filter.mp hd₀_mem).1
  have h1 : 1 ≤ distMult X d₀ := distMult_pos_of_mem_distSet hd₀_dist
  have hother : ∀ d ∈ distSet X \ {d₀}, X.card + 1 ≤ distMult X d := by
    intro d hd
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hd
    by_contra hle
    have hmem : d ∈ rareDistances X := Finset.mem_filter.mpr ⟨hd.1, by omega⟩
    rw [hd₀_eq, Finset.mem_singleton] at hmem
    exact hd.2 hmem
  have hsum :
      1 + ((distSet X).card - 1) * (X.card + 1) ≤ Nat.choose X.card 2 := by
    rw [← sum_distMult_eq_choose X, ← Finset.add_sum_erase (distSet X) (distMult X) hd₀_dist]
    have hsdiff : (distSet X).erase d₀ = distSet X \ {d₀} := by ext z; simp [and_comm]
    rw [hsdiff]
    have hsum_rest :
        ((distSet X).card - 1) * (X.card + 1) ≤ ∑ d ∈ distSet X \ {d₀}, distMult X d := by
      calc
        ((distSet X).card - 1) * (X.card + 1)
          = (distSet X \ {d₀}).card * (X.card + 1) := by rw [card_erase_sub_one_ge hd₀_dist]
        _ = ∑ _d ∈ distSet X \ {d₀}, (X.card + 1) := by simp
        _ ≤ ∑ d ∈ distSet X \ {d₀}, distMult X d := Finset.sum_le_sum hother
    omega
  omega

end CoreDefinitions
section HopfPannwitz

def det2 (u v : Pt) : ℝ := u 0 * v 1 - u 1 * v 0

lemma cramer2 (u₁ u₂ u₃ : Pt) :
    det2 u₁ u₂ • u₃ + det2 u₂ u₃ • u₁ + det2 u₃ u₁ • u₂ = 0 := by
  ext i
  fin_cases i <;> simp [det2] <;> ring

lemma lagrange2 (u v : Pt) :
    det2 u v ^ 2 + inner ℝ u v ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [norm_sq_pt u, norm_sq_pt v, inner_pt u v]
  simp only [det2]
  ring

set_option maxHeartbeats 800000 in
lemma unit_cone_middle_vector {u₁ u₂ u₃ : Pt}
    (h1 : ‖u₁‖ = 1) (h2 : ‖u₂‖ = 1) (h3 : ‖u₃‖ = 1)
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃)
    (hi12 : (1 / 2 : ℝ) ≤ inner ℝ u₁ u₂)
    (hi13 : (1 / 2 : ℝ) ≤ inner ℝ u₁ u₃)
    (hi23 : (1 / 2 : ℝ) ≤ inner ℝ u₂ u₃) :
    (∃ α β : ℝ, 0 < α ∧ 0 < β ∧ 1 < α + β ∧ u₃ = α • u₁ + β • u₂) ∨
    (∃ α β : ℝ, 0 < α ∧ 0 < β ∧ 1 < α + β ∧ u₁ = α • u₂ + β • u₃) ∨
    (∃ α β : ℝ, 0 < α ∧ 0 < β ∧ 1 < α + β ∧ u₂ = α • u₃ + β • u₁) := by
  have det_ne_zero : ∀ a b : Pt, ‖a‖ = 1 → ‖b‖ = 1 → a ≠ b →
      (1 / 2 : ℝ) ≤ inner ℝ a b → det2 a b ≠ 0 := by
    intro a b ha hb hab hi hdet
    have hlag := lagrange2 a b
    rw [hdet, ha, hb] at hlag
    have hsq1 : inner ℝ a b ^ 2 = 1 := by linarith
    have hpos : 0 < ‖a - b‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hab))
    have hnorm : ‖a - b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * inner ℝ a b := by
      rw [norm_sq_pt (a - b), norm_sq_pt a, norm_sq_pt b, inner_pt a b]
      simp only [PiLp.sub_apply]
      ring
    rw [ha, hb] at hnorm
    have hlt1 : inner ℝ a b < 1 := by linarith
    nlinarith
  have hd12 : det2 u₁ u₂ ≠ 0 := det_ne_zero u₁ u₂ h1 h2 h12 hi12
  have hd23 : det2 u₂ u₃ ≠ 0 := det_ne_zero u₂ u₃ h2 h3 h23 hi23
  have hd31 : det2 u₃ u₁ ≠ 0 :=
    det_ne_zero u₃ u₁ h3 h1 h13.symm (by rw [real_inner_comm]; exact hi13)
  have hcr := cramer2 u₁ u₂ u₃
  have hdot1 : inner ℝ (det2 u₁ u₂ • u₃ + det2 u₂ u₃ • u₁ + det2 u₃ u₁ • u₂) u₁ = 0 := by
    rw [hcr, inner_zero_left]
  simp only [inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial,
    real_inner_self_eq_norm_sq, h1] at hdot1
  have hi31 : (1 / 2 : ℝ) ≤ inner ℝ u₃ u₁ := by rw [real_inner_comm]; exact hi13
  have hi21 : (1 / 2 : ℝ) ≤ inner ℝ u₂ u₁ := by rw [real_inner_comm]; exact hi12
  have not_all_pos : ¬ (0 < det2 u₁ u₂ ∧ 0 < det2 u₂ u₃ ∧ 0 < det2 u₃ u₁) := by
    rintro ⟨p1, p2, p3⟩
    nlinarith
  have not_all_neg : ¬ (det2 u₁ u₂ < 0 ∧ det2 u₂ u₃ < 0 ∧ det2 u₃ u₁ < 0) := by
    rintro ⟨n1, n2, n3⟩
    nlinarith
  have mk_comb : ∀ a b c : Pt, ∀ d_ab d_bc d_ca : ℝ,
      ‖a‖ = 1 → ‖b‖ = 1 → ‖c‖ = 1 → inner ℝ a b < 1 →
      d_ab • c + d_bc • a + d_ca • b = 0 →
      d_ab ≠ 0 → d_bc * d_ab < 0 → d_ca * d_ab < 0 →
      ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ 1 < α + β ∧ c = α • a + β • b := by
    intro a b c dab dbc dca ha hb hc hlt hlin hdab h1' h2'
    have hceq : c = (-dbc / dab) • a + (-dca / dab) • b := by
      ext i
      have hi := congrArg (fun v : Pt => v i) hlin
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at hi ⊢
      field_simp [hdab]
      linarith
    set α := -dbc / dab
    set β := -dca / dab
    have hα : 0 < α := by
      exact div_pos_iff.mpr (Or.elim (lt_or_gt_of_ne hdab)
        (fun hneg => Or.inr ⟨by nlinarith, hneg⟩)
        (fun hpos => Or.inl ⟨by nlinarith, hpos⟩))
    have hβ : 0 < β := by
      exact div_pos_iff.mpr (Or.elim (lt_or_gt_of_ne hdab)
        (fun hneg => Or.inr ⟨by nlinarith, hneg⟩)
        (fun hpos => Or.inl ⟨by nlinarith, hpos⟩))
    refine ⟨α, β, hα, hβ, ?_, hceq⟩
    have hnorm_c : ‖c‖ ^ 2 = α ^ 2 * ‖a‖ ^ 2 + 2 * α * β * inner ℝ a b + β ^ 2 * ‖b‖ ^ 2 := by
      rw [hceq, norm_sq_pt (α • a + β • b), norm_sq_pt a, norm_sq_pt b, inner_pt a b]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hc, ha, hb] at hnorm_c
    have hsum_sq : 1 < (α + β) ^ 2 := by
      have hprod : 0 < α * β * (1 - inner ℝ a b) := mul_pos (mul_pos hα hβ) (sub_pos.mpr hlt)
      nlinarith
    by_contra hle
    push Not at hle
    nlinarith
  have hlt12 : inner ℝ u₁ u₂ < 1 := by
    have hpos : 0 < ‖u₁ - u₂‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h12))
    have hnorm : ‖u₁ - u₂‖ ^ 2 = ‖u₁‖ ^ 2 + ‖u₂‖ ^ 2 - 2 * inner ℝ u₁ u₂ := by
      rw [norm_sq_pt (u₁ - u₂), norm_sq_pt u₁, norm_sq_pt u₂, inner_pt u₁ u₂]
      simp only [PiLp.sub_apply]; ring
    rw [h1, h2] at hnorm; linarith
  have hlt23 : inner ℝ u₂ u₃ < 1 := by
    have hpos : 0 < ‖u₂ - u₃‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h23))
    have hnorm : ‖u₂ - u₃‖ ^ 2 = ‖u₂‖ ^ 2 + ‖u₃‖ ^ 2 - 2 * inner ℝ u₂ u₃ := by
      rw [norm_sq_pt (u₂ - u₃), norm_sq_pt u₂, norm_sq_pt u₃, inner_pt u₂ u₃]
      simp only [PiLp.sub_apply]; ring
    rw [h2, h3] at hnorm; linarith
  have hlt31 : inner ℝ u₃ u₁ < 1 := by
    have hpos : 0 < ‖u₃ - u₁‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h13.symm))
    have hnorm : ‖u₃ - u₁‖ ^ 2 = ‖u₃‖ ^ 2 + ‖u₁‖ ^ 2 - 2 * inner ℝ u₃ u₁ := by
      rw [norm_sq_pt (u₃ - u₁), norm_sq_pt u₃, norm_sq_pt u₁, inner_pt u₃ u₁]
      simp only [PiLp.sub_apply]; ring
    rw [h3, h1] at hnorm; linarith
  have hcr23 : det2 u₂ u₃ • u₁ + det2 u₃ u₁ • u₂ + det2 u₁ u₂ • u₃ = 0 := by
    ext i; have hi := congrArg (fun v : Pt => v i) hcr
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at hi ⊢; linarith
  have hcr31 : det2 u₃ u₁ • u₂ + det2 u₁ u₂ • u₃ + det2 u₂ u₃ • u₁ = 0 := by
    ext i; have hi := congrArg (fun v : Pt => v i) hcr
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at hi ⊢; linarith
  rcases lt_or_gt_of_ne hd12 with hn12 | hp12 <;>
  rcases lt_or_gt_of_ne hd23 with hn23 | hp23 <;>
  rcases lt_or_gt_of_ne hd31 with hn31 | hp31
  · exact (not_all_neg ⟨hn12, hn23, hn31⟩).elim
  · exact Or.inr (Or.inr (mk_comb u₃ u₁ u₂ (det2 u₃ u₁) (det2 u₁ u₂) (det2 u₂ u₃)
      h3 h1 h2 hlt31 hcr31 hd31 (by nlinarith) (by nlinarith)))
  · exact Or.inr (Or.inl (mk_comb u₂ u₃ u₁ (det2 u₂ u₃) (det2 u₃ u₁) (det2 u₁ u₂)
      h2 h3 h1 hlt23 hcr23 hd23 (by nlinarith) (by nlinarith)))
  · exact Or.inl (mk_comb u₁ u₂ u₃ (det2 u₁ u₂) (det2 u₂ u₃) (det2 u₃ u₁)
      h1 h2 h3 hlt12 hcr hd12 (by nlinarith) (by nlinarith))
  · exact Or.inl (mk_comb u₁ u₂ u₃ (det2 u₁ u₂) (det2 u₂ u₃) (det2 u₃ u₁)
      h1 h2 h3 hlt12 hcr hd12 (by nlinarith) (by nlinarith))
  · exact Or.inr (Or.inl (mk_comb u₂ u₃ u₁ (det2 u₂ u₃) (det2 u₃ u₁) (det2 u₁ u₂)
      h2 h3 h1 hlt23 hcr23 hd23 (by nlinarith) (by nlinarith)))
  · exact Or.inr (Or.inr (mk_comb u₃ u₁ u₂ (det2 u₃ u₁) (det2 u₁ u₂) (det2 u₂ u₃)
      h3 h1 h2 hlt31 hcr31 hd31 (by nlinarith) (by nlinarith)))
  · exact (not_all_pos ⟨hp12, hp23, hp31⟩).elim

lemma unit_cone_unique_neighbor_of_distances {u_a u_b u_m w : Pt} {α β : ℝ}
    (ha : ‖u_a‖ = 1) (hb : ‖u_b‖ = 1) (hm : ‖u_m‖ = 1)
    (hα : 0 < α) (hβ : 0 < β) (hsum : 1 < α + β)
    (hcomb : u_m = α • u_a + β • u_b)
    (hwa : ‖w - u_a‖ ≤ 1) (hwb : ‖w - u_b‖ ≤ 1) (hwm : ‖w - u_m‖ = 1) :
    w = 0 := by
  have expand : ∀ x y : Pt, ‖x - y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * inner ℝ x y := by
    intro x y
    rw [norm_sq_pt (x - y), norm_sq_pt x, norm_sq_pt y, inner_pt x y]
    simp only [PiLp.sub_apply]; ring
  have h1 := expand w u_a
  have h2 := expand w u_b
  have h3 := expand w u_m
  have hwa_sq : ‖w - u_a‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (w - u_a)]
  have hwb_sq : ‖w - u_b‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (w - u_b)]
  have hwm_sq : ‖w - u_m‖ ^ 2 = 1 := by rw [hwm]; ring
  rw [ha] at h1; rw [hb] at h2; rw [hm] at h3
  have ha_ge : ‖w‖ ^ 2 ≤ 2 * inner ℝ w u_a := by linarith
  have hb_ge : ‖w‖ ^ 2 ≤ 2 * inner ℝ w u_b := by linarith
  have hm_eq : 2 * inner ℝ w u_m = ‖w‖ ^ 2 := by linarith
  have hlin : inner ℝ w u_m = α * inner ℝ w u_a + β * inner ℝ w u_b := by
    rw [hcomb, inner_add_right, inner_smul_right, inner_smul_right]
  have hineq : (α + β) * ‖w‖ ^ 2 ≤ ‖w‖ ^ 2 := by nlinarith
  have hw0 : ‖w‖ ^ 2 = 0 := by
    have hmul : (α + β - 1) * ‖w‖ ^ 2 ≤ 0 := by linarith
    nlinarith [sq_nonneg ‖w‖]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hw0)

lemma unit_cone_unique_neighbor {u_a u_b u_m w : Pt} {α β : ℝ}
    (ha : ‖u_a‖ = 1) (hb : ‖u_b‖ = 1) (hm : ‖u_m‖ = 1)
    (hα : 0 < α) (hβ : 0 < β) (hsum : 1 < α + β)
    (hcomb : u_m = α • u_a + β • u_b)
    (_hw : ‖w‖ ≤ 1) (hwa : ‖w - u_a‖ ≤ 1) (hwb : ‖w - u_b‖ ≤ 1) (hwm : ‖w - u_m‖ = 1) :
    w = 0 :=
  unit_cone_unique_neighbor_of_distances ha hb hm hα hβ hsum hcomb hwa hwb hwm

lemma two_mul_edgeCount_eq_sum_deg (Y : Finset Pt) (D : ℝ) (hD : 0 < D) :
    2 * ((Y.powersetCard 2).filter (PairHasDist D)).card =
      ∑ p ∈ Y, (Y.filter (fun q => dist p q = D)).card := by
  induction Y using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    have hsplit : ((insert a s).powersetCard 2).filter (PairHasDist D) =
        (s.powersetCard 2).filter (PairHasDist D) ∪
        ((s.filter (fun b => dist a b = D)).image (fun b => ({a, b} : Finset Pt))) := by
      ext e
      simp only [mem_filter, mem_powersetCard, mem_union, mem_image]
      constructor
      · rintro ⟨⟨he_sub, he_card⟩, hpd⟩
        obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp he_card
        have hd : dist p q = D := (pairHasDist_pair_iff hpq D).mp hpd
        by_cases hpa : p = a
        · subst hpa
          have hq_s : q ∈ s := (Finset.mem_insert.mp (he_sub (mem_insert_of_mem (mem_singleton_self _)))).resolve_left hpq.symm
          exact Or.inr ⟨q, ⟨hq_s, hd⟩, rfl⟩
        · by_cases hqa : q = a
          · subst hqa
            have hp_s : p ∈ s := (Finset.mem_insert.mp (he_sub (mem_insert_self _ _))).resolve_left hpa
            exact Or.inr ⟨p, ⟨hp_s, by rw [dist_comm]; exact hd⟩, Finset.pair_comm _ _⟩
          · refine Or.inl ⟨⟨?_, he_card⟩, hpd⟩
            intro z hz
            simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact (Finset.mem_insert.mp (he_sub (mem_insert_self _ _))).resolve_left hpa
            · exact (Finset.mem_insert.mp (he_sub (mem_insert_of_mem (mem_singleton_self _)))).resolve_left hqa
      · rintro (⟨⟨hs_sub, hs_card⟩, hpd⟩ | ⟨b, ⟨hb_s, hdb⟩, rfl⟩)
        · exact ⟨⟨hs_sub.trans (Finset.subset_insert a s), hs_card⟩, hpd⟩
        · have hab : a ≠ b := fun h => has (h ▸ hb_s)
          refine ⟨⟨Finset.insert_subset_iff.mpr ⟨mem_insert_self _ _,
            Finset.singleton_subset_iff.mpr (mem_insert_of_mem hb_s)⟩, Finset.card_pair hab⟩, ?_⟩
          exact (pairHasDist_pair_iff hab D).mpr hdb
    have hdisj : Disjoint ((s.powersetCard 2).filter (PairHasDist D))
        ((s.filter (fun b => dist a b = D)).image (fun b => ({a, b} : Finset Pt))) := by
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      simp only [mem_filter, mem_powersetCard, mem_image] at he₁ he₂
      obtain ⟨b, _, rfl⟩ := he₂
      exact has (he₁.1.1 (mem_insert_self _ _))
    have hinj : Set.InjOn (fun b => ({a, b} : Finset Pt)) (s.filter (fun b => dist a b = D)) := by
      intro b₁ hb₁ b₂ _ heq
      dsimp only at heq
      have h1 : a ≠ b₁ := fun h => has (h ▸ (Finset.mem_filter.mp hb₁).1)
      have h2 : b₁ ∈ ({a, b₂} : Finset Pt) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
      simp only [mem_insert, mem_singleton] at h2
      exact h2.resolve_left h1.symm
    rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj]
    rw [Finset.sum_insert has]
    have ha_self : ¬ dist a a = D := by rw [dist_self]; exact ne_of_lt hD
    have hfil_a : (insert a s).filter (fun q => dist a q = D) = s.filter (fun q => dist a q = D) := by
      ext q; simp only [mem_filter, mem_insert]; constructor <;> intro h
      · exact ⟨h.1.resolve_left (fun hqa => ha_self (hqa ▸ h.2)), h.2⟩
      · exact ⟨Or.inr h.1, h.2⟩
    have hsum_s :
        ∑ p ∈ s, ((insert a s).filter (fun q => dist p q = D)).card =
          ∑ p ∈ s, (s.filter (fun q => dist p q = D)).card +
            (s.filter (fun q => dist a q = D)).card := by
      have hterm : ∀ p ∈ s,
          ((insert a s).filter (fun q => dist p q = D)).card =
            (s.filter (fun q => dist p q = D)).card + (if dist a p = D then 1 else 0) := by
        intro p _
        have hpa : a ∉ s.filter (fun q => dist p q = D) := fun h => has (Finset.mem_filter.mp h).1
        rw [Finset.filter_insert]
        by_cases hap : dist p a = D
        · have hap' : dist a p = D := by rw [dist_comm]; exact hap
          simp [hap, hap', Finset.card_insert_of_notMem hpa]
        · have hap' : ¬ dist a p = D := fun h => hap (by rw [dist_comm]; exact h)
          simp [hap, hap']
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      congr 1
      rw [← Finset.card_filter]
    rw [hfil_a, hsum_s, Nat.mul_add, ih]
    omega

lemma hopf_pannwitz_aux :
    ∀ n : ℕ, ∀ Y : Finset Pt, Y.card = n → ∀ D : ℝ, 0 < D →
      (∀ x ∈ Y, ∀ y ∈ Y, dist x y ≤ D) →
      ((Y.powersetCard 2).filter (PairHasDist D)).card ≤ Y.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Y hcard D hD hdiam
    by_cases hdeg : ∀ p ∈ Y, (Y.filter (fun q => dist p q = D)).card ≤ 2
    · have h2e := two_mul_edgeCount_eq_sum_deg Y D hD
      have hsum : ∑ p ∈ Y, (Y.filter (fun q => dist p q = D)).card ≤ 2 * Y.card := by
        calc
          ∑ p ∈ Y, (Y.filter (fun q => dist p q = D)).card
            ≤ ∑ _p ∈ Y, 2 := Finset.sum_le_sum (fun p hp => hdeg p hp)
          _ = 2 * Y.card := by simp [Nat.mul_comm]
      omega
    · push Not at hdeg
      obtain ⟨p₀, hp₀, hge3⟩ := hdeg
      let N₀ := Y.filter (fun q => dist p₀ q = D)
      have hN₀ : 3 ≤ N₀.card := hge3
      obtain ⟨q₁, hq₁, s₁, hs₁, hq₁_notin⟩ :
          ∃ q₁ ∈ N₀, ∃ s₁, N₀ = insert q₁ s₁ ∧ q₁ ∉ s₁ := by
        obtain ⟨q₁, hq₁⟩ := Finset.card_pos.mp (by omega : 0 < N₀.card)
        exact ⟨q₁, hq₁, N₀.erase q₁, (Finset.insert_erase hq₁).symm, Finset.notMem_erase q₁ N₀⟩
      have hs₁_card : 2 ≤ s₁.card := by
        have := congrArg Finset.card hs₁; rw [Finset.card_insert_of_notMem hq₁_notin] at this; omega
      obtain ⟨q₂, hq₂s₁⟩ := Finset.card_pos.mp (by omega : 0 < s₁.card)
      let s₂ := s₁.erase q₂
      have hq₂_notin : q₂ ∉ s₂ := Finset.notMem_erase q₂ s₁
      have hs₁_eq : s₁ = insert q₂ s₂ := (Finset.insert_erase hq₂s₁).symm
      have hs₂_card : 1 ≤ s₂.card := by
        have := congrArg Finset.card hs₁_eq; rw [Finset.card_insert_of_notMem hq₂_notin] at this; omega
      obtain ⟨q₃, hq₃s₂⟩ := Finset.card_pos.mp hs₂_card
      have hq₂ : q₂ ∈ N₀ := hs₁ ▸ mem_insert_of_mem hq₂s₁
      have hq₃ : q₃ ∈ N₀ := hs₁ ▸ mem_insert_of_mem (hs₁_eq ▸ mem_insert_of_mem hq₃s₂)
      have h12 : q₁ ≠ q₂ := fun h => hq₁_notin (h ▸ hq₂s₁)
      have h13 : q₁ ≠ q₃ := fun h => hq₁_notin (h ▸ (hs₁_eq ▸ mem_insert_of_mem hq₃s₂))
      have h23 : q₂ ≠ q₃ := fun h => hq₂_notin (h ▸ hq₃s₂)
      have hq₁Y : q₁ ∈ Y := (Finset.mem_filter.mp hq₁).1
      have hq₂Y : q₂ ∈ Y := (Finset.mem_filter.mp hq₂).1
      have hq₃Y : q₃ ∈ Y := (Finset.mem_filter.mp hq₃).1
      have hdq₁ : dist p₀ q₁ = D := (Finset.mem_filter.mp hq₁).2
      have hdq₂ : dist p₀ q₂ = D := (Finset.mem_filter.mp hq₂).2
      have hdq₃ : dist p₀ q₃ = D := (Finset.mem_filter.mp hq₃).2
      let u₁ : Pt := D⁻¹ • (q₁ - p₀)
      let u₂ : Pt := D⁻¹ • (q₂ - p₀)
      let u₃ : Pt := D⁻¹ • (q₃ - p₀)
      have hDne : D ≠ 0 := ne_of_gt hD
      have hDinv : 0 < D⁻¹ := inv_pos.mpr hD
      have hnorm_pt : ∀ q : Pt, dist p₀ q = D → ‖D⁻¹ • (q - p₀)‖ = 1 := by
        intro q hd
        rw [norm_smul, Real.norm_of_nonneg (le_of_lt hDinv), norm_sub_rev, ← dist_eq_norm, hd,
          inv_mul_cancel₀ hDne]
      have hu₁ : ‖u₁‖ = 1 := hnorm_pt q₁ hdq₁
      have hu₂ : ‖u₂‖ = 1 := hnorm_pt q₂ hdq₂
      have hu₃ : ‖u₃‖ = 1 := hnorm_pt q₃ hdq₃
      have h_inj : ∀ a b : Pt, a ≠ b → D⁻¹ • (a - p₀) ≠ D⁻¹ • (b - p₀) := by
        intro a b hab heq
        apply hab
        have hsub : a - p₀ = b - p₀ := smul_right_injective Pt (inv_ne_zero hDne) heq
        exact sub_left_inj.mp hsub
      have hin : ∀ a b : Pt, a ∈ Y → b ∈ Y → dist p₀ a = D → dist p₀ b = D →
          (1 / 2 : ℝ) ≤ inner ℝ (D⁻¹ • (a - p₀)) (D⁻¹ • (b - p₀)) := by
        intro a b haY hbY hda hdb
        have hdist_le : ‖D⁻¹ • (a - p₀) - D⁻¹ • (b - p₀)‖ ≤ 1 := by
          rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_of_nonneg (le_of_lt hDinv),
            ← dist_eq_norm]
          calc
            D⁻¹ * dist a b ≤ D⁻¹ * D := mul_le_mul_of_nonneg_left (hdiam a haY b hbY) (le_of_lt hDinv)
            _ = 1 := inv_mul_cancel₀ hDne
        have hsq : ‖D⁻¹ • (a - p₀) - D⁻¹ • (b - p₀)‖ ^ 2 ≤ 1 := by
          nlinarith [norm_nonneg (D⁻¹ • (a - p₀) - D⁻¹ • (b - p₀))]
        have hexp : ‖D⁻¹ • (a - p₀) - D⁻¹ • (b - p₀)‖ ^ 2 =
            ‖D⁻¹ • (a - p₀)‖ ^ 2 + ‖D⁻¹ • (b - p₀)‖ ^ 2 -
              2 * inner ℝ (D⁻¹ • (a - p₀)) (D⁻¹ • (b - p₀)) := by
          rw [norm_sq_pt (D⁻¹ • (a - p₀) - D⁻¹ • (b - p₀)), norm_sq_pt, norm_sq_pt, inner_pt]
          simp only [PiLp.sub_apply]; ring
        rw [hnorm_pt a hda, hnorm_pt b hdb] at hexp
        linarith
      have hmid_all := unit_cone_middle_vector hu₁ hu₂ hu₃
        (h_inj q₁ q₂ h12) (h_inj q₁ q₃ h13) (h_inj q₂ q₃ h23)
        (hin q₁ q₂ hq₁Y hq₂Y hdq₁ hdq₂) (hin q₁ q₃ hq₁Y hq₃Y hdq₁ hdq₃)
        (hin q₂ q₃ hq₂Y hq₃Y hdq₂ hdq₃)
      have kill_mid : ∀ q_a q_b q_m : Pt, q_a ∈ Y → q_b ∈ Y → q_m ∈ Y →
          dist p₀ q_a = D → dist p₀ q_b = D → dist p₀ q_m = D →
          (∃ α β : ℝ, 0 < α ∧ 0 < β ∧ 1 < α + β ∧
            D⁻¹ • (q_m - p₀) = α • (D⁻¹ • (q_a - p₀)) + β • (D⁻¹ • (q_b - p₀))) →
          ((Y.powersetCard 2).filter (PairHasDist D)).card ≤ Y.card := by
        rintro q_a q_b q_m hqaY hqbY hqmY hdqa hdqb hdqm ⟨α, β, hα, hβ, hsum, hcomb⟩
        have huniq : ∀ r ∈ Y, dist q_m r = D → r = p₀ := by
          intro r hrY hrm
          have hr0 : D⁻¹ • (r - p₀) = 0 := by
            refine unit_cone_unique_neighbor (hnorm_pt q_a hdqa) (hnorm_pt q_b hdqb)
              (hnorm_pt q_m hdqm) hα hβ hsum hcomb ?_ ?_ ?_ ?_
            · rw [norm_smul, Real.norm_of_nonneg (le_of_lt hDinv), ← dist_eq_norm, dist_comm]
              calc D⁻¹ * dist p₀ r ≤ D⁻¹ * D := mul_le_mul_of_nonneg_left (hdiam p₀ hp₀ r hrY) (le_of_lt hDinv)
                _ = 1 := inv_mul_cancel₀ hDne
            · rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_of_nonneg (le_of_lt hDinv),
                ← dist_eq_norm]
              calc D⁻¹ * dist r q_a ≤ D⁻¹ * D := mul_le_mul_of_nonneg_left (hdiam r hrY q_a hqaY) (le_of_lt hDinv)
                _ = 1 := inv_mul_cancel₀ hDne
            · rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_of_nonneg (le_of_lt hDinv),
                ← dist_eq_norm]
              calc D⁻¹ * dist r q_b ≤ D⁻¹ * D := mul_le_mul_of_nonneg_left (hdiam r hrY q_b hqbY) (le_of_lt hDinv)
                _ = 1 := inv_mul_cancel₀ hDne
            · rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_of_nonneg (le_of_lt hDinv),
                ← dist_eq_norm, dist_comm, hrm, inv_mul_cancel₀ hDne]
          have hsub0 : r - p₀ = 0 := smul_right_injective Pt (inv_ne_zero hDne) (by simpa using hr0)
          exact sub_eq_zero.mp hsub0
        let Y' := Y.erase q_m
        have hY'_card : Y'.card + 1 = Y.card := Finset.card_erase_add_one hqmY
        have hY'_lt : Y'.card < n := by omega
        have hY'_ih := ih Y'.card hY'_lt Y' rfl D hD
          (fun x hx y hy => hdiam x (Finset.erase_subset _ _ hx) y (Finset.erase_subset _ _ hy))
        have hqm_notin : q_m ∉ Y' := Finset.notMem_erase q_m Y
        have hsplit : ((Y.powersetCard 2).filter (PairHasDist D)) =
            (Y'.powersetCard 2).filter (PairHasDist D) ∪ {{q_m, p₀}} := by
          ext e
          simp only [mem_filter, mem_powersetCard, mem_union, mem_singleton]
          constructor
          · rintro ⟨⟨he_sub, he_card⟩, hpd⟩
            by_cases hqm_in : q_m ∈ e
            · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp he_card
              have hdab : dist a b = D := (pairHasDist_pair_iff hab D).mp hpd
              simp only [mem_insert, mem_singleton] at hqm_in
              rcases hqm_in with rfl | rfl
              · have hbY : b ∈ Y := he_sub (mem_insert_of_mem (mem_singleton_self _))
                have hbp : b = p₀ := huniq b hbY hdab
                subst hbp; exact Or.inr rfl
              · have haY : a ∈ Y := he_sub (mem_insert_self _ _)
                have hap : a = p₀ := huniq a haY (by rw [dist_comm]; exact hdab)
                subst hap; exact Or.inr (Finset.pair_comm _ _)
            · refine Or.inl ⟨⟨?_, he_card⟩, hpd⟩
              intro z hz
              exact Finset.mem_erase.mpr ⟨fun h => hqm_in (h ▸ hz), he_sub hz⟩
          · rintro (⟨⟨hs_sub, hs_card⟩, hpd⟩ | rfl)
            · exact ⟨⟨hs_sub.trans (Finset.erase_subset _ _), hs_card⟩, hpd⟩
            · have hqp : q_m ≠ p₀ := fun h => by rw [h, dist_self] at hdqm; exact absurd hdqm.symm (ne_of_gt hD)
              refine ⟨⟨Finset.insert_subset_iff.mpr ⟨hqmY, Finset.singleton_subset_iff.mpr hp₀⟩,
                Finset.card_pair hqp⟩, ?_⟩
              exact (pairHasDist_pair_iff hqp D).mpr (by rw [dist_comm]; exact hdqm)
        have hdisj : Disjoint ((Y'.powersetCard 2).filter (PairHasDist D)) {{q_m, p₀}} := by
          rw [Finset.disjoint_singleton_right]
          intro hmem
          exact hqm_notin ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp hmem).1).1 (mem_insert_self _ _))
        rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_singleton]
        omega
      rcases hmid_all with h | h | h
      · exact kill_mid q₁ q₂ q₃ hq₁Y hq₂Y hq₃Y hdq₁ hdq₂ hdq₃ h
      · exact kill_mid q₂ q₃ q₁ hq₂Y hq₃Y hq₁Y hdq₂ hdq₃ hdq₁ h
      · exact kill_mid q₃ q₁ q₂ hq₃Y hq₁Y hq₂Y hdq₃ hdq₁ hdq₂ h

theorem diameter_multiplicity_le_card {X : Finset Pt} (hX : 2 ≤ X.card) :
    ∃ D ∈ distSet X, (∀ x ∈ X, ∀ y ∈ X, dist x y ≤ D) ∧ distMult X D ≤ X.card := by
  have hne : (distSet X).Nonempty := by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < X.card)
    exact ⟨dist a b, (mem_distSet_iff X _).mpr ⟨a, ha, b, hb, hab, rfl⟩⟩
  let D := (distSet X).max' hne
  have hD_mem : D ∈ distSet X := Finset.max'_mem (distSet X) hne
  have hD_pos : 0 < D := pos_of_mem_distSet hD_mem
  have hdiam : ∀ x ∈ X, ∀ y ∈ X, dist x y ≤ D := by
    intro x hx y hy
    by_cases hxy : x = y
    · subst hxy; rw [dist_self]; exact le_of_lt hD_pos
    · exact Finset.le_max' (distSet X) _ ((mem_distSet_iff X _).mpr ⟨x, hx, y, hy, hxy, rfl⟩)
  exact ⟨D, hD_mem, hdiam, hopf_pannwitz_aux X.card X rfl D hD_pos hdiam⟩

theorem one_le_card_rareDistances {X : Finset Pt} (hX : 2 ≤ X.card) :
    1 ≤ (rareDistances X).card := by
  obtain ⟨D, hD_mem, _, hD_mult⟩ := diameter_multiplicity_le_card hX
  exact Finset.card_pos.mpr ⟨D, Finset.mem_filter.mpr ⟨hD_mem, hD_mult⟩⟩

end HopfPannwitz

end Matematyka.Erdos132

namespace OMA.S_erdos_132

open Finset Matematyka.Erdos132
open scoped Classical

theorem ordered_count (X : Finset Pt) (d : ℝ) :
    (X.offDiag.filter (fun p => dist p.1 p.2 = d)).card = 2 * distMult X d := by
  classical
  let S := X.offDiag.filter fun p => dist p.1 p.2 = d
  let T := (X.powersetCard 2).filter (PairHasDist d)
  let f (p : Pt × Pt) : Finset Pt := {p.1, p.2}
  have maps : (S : Set (Pt × Pt)).MapsTo f T := by
    rintro ⟨a, b⟩ hp
    obtain ⟨hab, hd⟩ := mem_filter.mp hp
    obtain ⟨ha, hb, hn⟩ := mem_offDiag.mp hab
    exact mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨insert_subset_iff.mpr ⟨ha, singleton_subset_iff.mpr hb⟩, card_pair hn⟩,
      (pairHasDist_pair_iff hn d).mpr hd⟩
  have two (t : Finset Pt) (ht : t ∈ T) : (S.filter (fun p => f p = t)).card = 2 := by
    obtain ⟨hsub, hd⟩ := mem_filter.mp ht
    obtain ⟨hin, hc⟩ := mem_powersetCard.mp hsub
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hc
    have ha := hin (mem_insert_self a {b})
    have hb := hin (mem_insert_of_mem (mem_singleton_self b))
    have hd' := (pairHasDist_pair_iff hab d).mp hd
    have eq : S.filter (fun p => f p = {a, b}) = {(a,b), (b,a)} := by
      ext ⟨x,y⟩
      constructor
      · intro h
        obtain ⟨hs, hp⟩ := mem_filter.mp h
        have hne := (mem_offDiag.mp (mem_filter.mp hs).1).2.2
        have hx : x ∈ ({a,b} : Finset Pt) := hp ▸ mem_insert_self x {y}
        have hy : y ∈ ({a,b} : Finset Pt) := hp ▸ mem_insert_of_mem (mem_singleton_self y)
        simp only [mem_insert, mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all
      · simp only [mem_insert, mem_singleton, Prod.mk.injEq]
        rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
        · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_offDiag.mpr ⟨ha,hb,hab⟩, hd'⟩, rfl⟩
        · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_offDiag.mpr ⟨hb,ha,hab.symm⟩,
            (dist_comm _ _).trans hd'⟩, pair_comm _ _⟩
    rw [eq, card_pair (by simp [hab] : (a,b) ≠ (b,a))]
  have count := card_eq_sum_card_fiberwise maps
  change S.card = 2 * T.card
  rw [count, sum_congr rfl two]
  simp [Nat.mul_comm]

theorem pairMultiplicity_eq_distMult (X : Finset Pt) (d : ℝ) :
    pairMultiplicity X d = distMult X d := by
  unfold pairMultiplicity
  rw [ordered_count]
  omega

theorem rareDistances_eq (X : Finset Pt) :
    OMA.S_erdos_132.rareDistances X = Matematyka.Erdos132.rareDistances X := by
  ext d
  change d ∈ ((distSet X).filter (fun t => 1 ≤ pairMultiplicity X t ∧
    pairMultiplicity X t ≤ X.card)) ↔ d ∈ ((distSet X).filter (fun t => distMult X t ≤ X.card))
  simp only [mem_filter, pairMultiplicity_eq_distMult]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, distMult_pos_of_mem_distSet h.1, h.2⟩⟩

theorem diameter_is_rare {X : Finset Pt} (hX : 2 ≤ X.card) :
    ∃ d ∈ OMA.S_erdos_132.rareDistances X, ∀ x ∈ X, ∀ y ∈ X, dist x y ≤ d := by
  obtain ⟨d, hd, hmax, hmult⟩ := diameter_multiplicity_le_card hX
  rw [rareDistances_eq]
  exact ⟨d, mem_filter.mpr ⟨hd, hmult⟩, hmax⟩

theorem frequent_distance_budget (X : Finset Pt) :
    ((distSet X).card - (OMA.S_erdos_132.rareDistances X).card) * (X.card + 1)
      ≤ X.card.choose 2 := by
  rw [rareDistances_eq]
  let D := distSet X
  let R := Matematyka.Erdos132.rareDistances X
  have sub : R ⊆ D := filter_subset _ _
  have cap (d : ℝ) (hd : d ∈ D \ R) : X.card + 1 ≤ distMult X d := by
    obtain ⟨hD, hR⟩ := mem_sdiff.mp hd
    exact Nat.lt_of_not_ge (fun h => hR (mem_filter.mpr ⟨hD, h⟩))
  change (D.card - R.card) * (X.card + 1) ≤ _
  rw [← card_sdiff_of_subset sub, ← sum_distMult_eq_choose]
  calc
    _ = ∑ _d ∈ D \ R, (X.card + 1) := by simp
    _ ≤ ∑ d ∈ D \ R, distMult X d := sum_le_sum cap
    _ ≤ ∑ d ∈ D, distMult X d :=
      sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => Nat.zero_le _)

theorem palette_bound_of_few_rare {X : Finset Pt} {k : ℕ}
    (hpos : 0 < X.card) (hk : (OMA.S_erdos_132.rareDistances X).card ≤ k)
    (hlarge : 2 * k ≤ X.card) : (distSet X).card + 1 ≤ X.card := by
  have budget := frequent_distance_budget X
  rw [Nat.choose_two_right, Nat.le_div_iff_mul_le (by decide : 0 < 2)] at budget
  by_contra! h
  have lower : X.card ≤ 2 * ((distSet X).card - (OMA.S_erdos_132.rareDistances X).card) := by omega
  have times := Nat.mul_le_mul_right (X.card + 1) lower
  have upper := Nat.mul_le_mul_left X.card (Nat.sub_le X.card 1)
  nlinarith only [budget, times, upper, hpos]

end OMA.S_erdos_132
