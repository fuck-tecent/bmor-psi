import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.OrderedAverage
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.ActiveRate
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.InteriorBoxes

/- Adapted for the range 3*k < n from Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.CenteredEnergy (goldbach-proofs, commit 2089407, Apache-2.0). -/

namespace MaynardBilinear

open Finset NumberField CMGold Filter MaynardMaximal MaynardCell MaynardComparison
open MaynardOrderPartition MaynardClassOrbit
open scoped Classical Topology nonZeroDivisors

noncomputable section

variable {K : Type} [Field K] [NumberField K] {β : Type*} {n k θ M H Y : ℕ} {a c : ℝ}

def relevantRows (W S T U : Finset (Ideal (𝓞 K))) (r : Ideal (𝓞 K) → ℕ) :=
  S.filter fun J => ∃ F ∈ T, F*J ∈ W ∧ first U r F ≤ first U r J

omit [NumberField K] in
theorem restrict_rows (W S T U : Finset (Ideal (𝓞 K))) (r : Ideal (𝓞 K) → ℕ)
    (g w : Ideal (𝓞 K) → ℝ) :
    orderedSum W S T U r g w = orderedSum W (relevantRows W S T U r) T U r g w := by
  apply sum_congr rfl
  intro F hF
  refine sum_congr ?_ fun _ _ => rfl
  ext J
  simp only [relevantRows,mem_filter]
  exact ⟨fun h => ⟨⟨h.1,F,hF,h.2⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩

def centered (S T U B : Finset (Ideal (𝓞 K))) (r : Ideal (𝓞 K) → ℕ)
    (g : Ideal (𝓞 K) → ℝ) (p : Ideal (𝓞 K) → β) (z i j : ℕ) :=
  let q := windowWeight (columnSet S T U r i j) g
  q - columnMean B p z q

def energy (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (b : Fin (n-k) → Fin M) (H Y : ℕ) (C : ℝ) (S T U : Finset (Ideal (𝓞 K)))
    (r : Ideal (𝓞 K) → ℕ) (g : Ideal (𝓞 K) → ℝ) (p : Ideal (𝓞 K) → β) (z i : ℕ)
    (D : ClassGroup (𝓞 K)) (t : ℕ) : ℝ :=
  ∑ j ∈ blocks (depth S T) i, secondMoment hn E b H (representative K D) (2^t) C
    (idealBall K Y) (centered S T U (idealBall K Y) r g p z i j)

private theorem energy_collect {ι : Type*} (s : Finset ι) (u V : ι → ℝ) (d : ι → ℕ) {N : ℕ}
    (h : ∀ j ∈ s, |u j|^2 ≤ (d j:ℝ)*V j) (hs : ∑ j ∈ s, d j ≤ N) (hv : ∀ j, 0 ≤ V j) :
    ∑ j ∈ s, |u j| ≤ Real.sqrt ((N:ℝ)*∑ j ∈ s, V j) := by
  refine (sum_le_sum fun j hj => Real.le_sqrt_of_sq_le (h j hj)).trans ?_
  simp_rw [Real.sqrt_mul (Nat.cast_nonneg (d _))]
  refine (Real.sum_sqrt_mul_sqrt_le s (fun j => Nat.cast_nonneg (d j)) hv).trans ?_
  rw [←Nat.cast_sum, ← Real.sqrt_mul (Nat.cast_nonneg _)]
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs)
    (sum_nonneg fun j _ => hv j))

theorem centered_dispersion (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K) (M : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ k H : ℕ, 0 < H → ∀ (b : Fin (n-k) → Fin M) (a c : ℝ),
      0 < a → a < c → MaynardCell.inBand (n:=n) (k:=k) θ b a c →
      ∀ (S T U : Finset (Ideal (𝓞 K))) (r : Ideal (𝓞 K) → ℕ)
        (g : Ideal (𝓞 K) → ℝ) (p : Ideal (𝓞 K) → β) (z : ℕ),
      let Y := ⌊c*(H:ℝ)^n⌋₊
      S ⊆ idealBall K Y →
      |orderedSum (window K n a c H) S T U r g (discrepancy hn E b a c H) -
        modelDifference hn E b H a c S T U r g p z| ≤
        ∑ i ∈ range (depth S T+1), ∑ D : ClassGroup (𝓞 K), ∑ t ∈ range (rowDepth K Y),
          Real.sqrt (((rowPart S D t).card:ℝ)*energy hn E b H Y C S T U r g p z i D t) := by
  obtain ⟨C,hC,hdisp⟩ := dispersion hn E M
  refine ⟨C,hC,?_⟩
  intro k H hH b a c ha hac hb S T U r g p z Y hS
  rw [centered_partition hn E ha hac hb hH]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro i _
  let V := rowSet S T U r i
  let B := idealBall K Y
  let A := blocks (depth S T) i
  let f := centered S T U B r g p z i
  let v := multiplicity hn E b H
  have hs (j) : V j ⊆ B := (filter_subset ..).trans hS
  apply (abs_sum_le_sum_abs ..).trans
  refine (sum_le_sum (s:=A) fun j _ => row_partition_bound (V j) (hs j) B (f j) v).trans ?_
  rw [sum_comm]
  apply sum_le_sum
  intro D _
  rw [sum_comm]
  apply sum_le_sum
  intro t _
  let I := representative K D
  let u := fun j => bilinear (rowPart (V j) D t) B (fun _ => 1) (f j) v
  let m := fun j => secondMoment hn E b H I (2^t) C B (f j)
  refine energy_collect A u m (fun j => (rowPart (V j) D t).card)
    ?_ (disjoint_rows S T U r i D t) (fun j => secondMoment_nonneg ..)
  intro j _
  apply hdisp I (2^t) (by positivity) k H b (rowPart (V j) D t) B (fun _ => 1) (f j)
  · intro J hJ
    obtain ⟨hj,hc,hl,hu⟩ := rowPart_bounds (hs j) hJ
    exact ⟨hj,hc,hl,hu,by simp⟩
  · exact fun _ h => (mem_idealBall.mp h).1

theorem relevant_range (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (k : ℕ) (ha : 0 < a) (hac : a < c) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ H : ℕ in atTop, ∀ (S T U : Finset (Ideal (𝓞 K))) (r : Ideal (𝓞 K) → ℕ)
      (D : ClassGroup (𝓞 K)) (t : ℕ),
      (∀ F ∈ T, (H:ℝ)^((k:ℝ)+ε) ≤ F.absNorm ∧ (F.absNorm:ℝ) ≤ (H:ℝ)^((n:ℝ)-2*k-ε)) →
      (rowPart (relevantRows (window K n a c H) S T U r) D t).Nonempty →
        (H:ℝ)^(((k:ℝ)+ε/2)/n) ≤ (H:ℝ)/2^t ∧
        (H:ℝ)/2^t ≤ (H:ℝ)^(((n:ℝ)-2*k-ε/2)/n) := by
  filter_upwards [row_scale_range E hn k ha hac hε] with H h
  rintro S T U r D t hf ⟨J,hj⟩
  obtain ⟨_,F,hF,hw,_⟩ := mem_filter.mp (mem_rowPart.mp hj).1
  exact h hj (hf F hF).1 (hf F hF).2 hw

end
end MaynardBilinear

namespace MaynardBilinear

open Finset NumberField CMGold Filter MaynardMaximal MaynardCell MaynardComparison
open scoped Classical Topology

variable {K : Type} [Field K] [NumberField K] {n θ : ℕ} {a c ε : ℝ}

private theorem centered_log_absorb (m : ℕ) {L R η : ℝ} (hη : 0 < η) :
    ∀ᶠ H : ℕ in atTop, L*(Real.log H)^2*(R*((H:ℝ)^m/(Real.log H)^5)) ≤
      η*MaynardStatement.scale m H := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hsq := (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp ht
  filter_upwards [hsq.eventually_ge_atTop (L*R/η),eventually_gt_atTop (1:ℕ)] with H hh hH
  have hl : 0 < Real.log (H:ℝ) := Real.log_pos (by exact_mod_cast hH)
  have hb : L*R ≤ (Real.log H)^2*η := (div_le_iff₀ hη).mp hh
  calc
    _ = L*R*((H:ℝ)^m/(Real.log H)^3) := by field_simp
    _ ≤ (Real.log H)^2*η*((H:ℝ)^m/(Real.log H)^3) :=
      mul_le_mul_of_nonneg_right hb (by positivity)
    _ = _ := by rw [MaynardStatement.scale]; field_simp

private theorem centered_sum_upper {Y : ℕ} (S T : Finset (Ideal (𝓞 K))) (W : ℝ)
    (V : ℕ → ClassGroup (𝓞 K) → ℕ → ℝ)
    (hw : 0 ≤ W)
    (h : ∀ i ∈ range (depth S T+1), ∀ D t, (rowPart S D t).Nonempty →
      Real.sqrt (((rowPart S D t).card:ℝ)*V i D t) ≤ W) :
    (∑ i ∈ range (depth S T+1), ∑ D : ClassGroup (𝓞 K), ∑ t ∈ range (rowDepth K Y),
      Real.sqrt (((rowPart S D t).card:ℝ)*V i D t)) ≤
    (((depth S T+1)*Fintype.card (ClassGroup (𝓞 K))*rowDepth K Y:ℕ):ℝ)*W := by
  calc
    _ ≤ ∑ _i ∈ range (depth S T+1), ∑ _D : ClassGroup (𝓞 K), ∑ _t ∈ range (rowDepth K Y), W := by
      refine sum_le_sum fun i hi => sum_le_sum fun D _ => sum_le_sum fun t _ => ?_
      rcases (rowPart S D t).eq_empty_or_nonempty with he | hn
      · simpa only [he,card_empty,Nat.cast_zero,zero_mul,Real.sqrt_zero] using hw
      · exact h i hi D t hn
    _ = _ := by simp [mul_assoc]

theorem centered_energy_bound (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K) (M k : ℕ)
    (ha : 0 < a) (hac : a < c) (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ η : ℝ, 0 < η → ∀ᶠ H : ℕ in atTop,
      ∀ b : Fin (n-k) → Fin M, MaynardCell.inBand (n:=n) (k:=k) θ b a c →
      ∀ (S T U : Finset (Ideal (𝓞 K))) (r : Ideal (𝓞 K) → ℕ)
        (g : Ideal (𝓞 K) → ℝ) (p : Ideal (𝓞 K) → ℤ) (z : ℕ),
      let Y := ⌊c*(H:ℝ)^n⌋₊
      let S' := relevantRows (window K n a c H) S T U r
      S ⊆ idealBall K Y → T ⊆ idealBall K (H^(2*n)) →
      (∀ F ∈ T, (H:ℝ)^((k:ℝ)+ε) ≤ F.absNorm ∧ (F.absNorm:ℝ) ≤ (H:ℝ)^((n:ℝ)-2*k-ε)) →
      (∀ i ∈ range (depth S' T+1), ∀ D t,
        (H:ℝ)^(((k:ℝ)+ε/2)/n) ≤ (H:ℝ)/2^t →
        (H:ℝ)/2^t ≤ (H:ℝ)^(((n:ℝ)-2*k-ε/2)/n) →
        energy hn E b H Y C S' T U r g p z i D t ≤
          (H:ℝ)^(2*(n-k))/((2:ℝ)^t)^n/(Real.log H)^10) →
      |orderedSum (window K n a c H) S T U r g (discrepancy hn E b a c H) -
        modelDifference hn E b H a c S' T U r g p z| ≤ η*MaynardStatement.scale (n-k) H := by
  obtain ⟨C,hC,hdisp⟩ := centered_dispersion (β:=ℤ) hn E M
  obtain ⟨R,hR,hr⟩ := energy_sqrt hn E k
  obtain ⟨L,_,hdepth⟩ := block_depth_bound K hn (ha.trans hac)
  refine ⟨C,hC,fun η hη => ?_⟩
  filter_upwards [hdepth,relevant_range hn E k ha hac hε,
    centered_log_absorb (n-k) (L:=L) (R:=R) hη,eventually_gt_atTop (1:ℕ)]
    with H hdep hrel habs hH
  intro b hb S T U r g p z Y S' hs ht hf he
  have hs' : S' ⊆ idealBall K Y := (filter_subset ..).trans hs
  have hl : 0 < Real.log (H:ℝ) := Real.log_pos (by exact_mod_cast hH)
  let W := R*((H:ℝ)^(n-k)/(Real.log H)^5)
  have hw : 0 ≤ W := by unfold W; positivity
  rw [restrict_rows]
  apply (hdisp k H (by omega) b a c ha hac hb S' T U r g p z hs').trans
  refine (centered_sum_upper (Y:=Y) S' T W (energy hn E b H Y C S' T U r g p z) hw ?_).trans ?_
  · intro i hi D t hrow
    obtain ⟨hlow,hhigh⟩ := hrel S T U r D t hf hrow
    exact hr H hH S' D t _ (he i hi D t hlow hhigh)
  · exact (mul_le_mul_of_nonneg_right (hdep S' T hs' ht) hw).trans habs

end MaynardBilinear
