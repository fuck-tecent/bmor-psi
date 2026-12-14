import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.PrimeGroups
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.RadTransfer

namespace RadicalSieve
open Finset Filter NumberField MaynardTruncated MaynardBilinear MaynardMaximal CMGold
open MaynardCell MaynardComparison MaynardHarman
open scoped Classical Topology
noncomputable section
variable {K : Type} [Field K] [NumberField K] {n k H θ M : ℕ}
variable {δ τ a c ε : ℝ} {b s : Multiset ℕ}

theorem group_range (K : Type) [Field K] [NumberField K]
    (hn : 0 < n) (hkn : 22*k ≤ 7*n) (hH : 1 < (H:ℝ))
    (hδ : 0 < δ) (hε : ε ≤ dust) (hd : (b.card:ℝ)*δ ≤ dust)
    (hl : border ≤ width δ b) (hu : width δ b ≤ topCut) (z : ℕ) :
    columnRange n k H ε (group K n H z (span n) δ b) := by
  intro D hD
  obtain ⟨A,hs,he,rfl⟩ := mem_group.mp hD
  have hn' : (1:ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hk' : 22*(k:ℝ) ≤ 7*n := by exact_mod_cast hkn
  obtain ⟨h₁,h₂⟩ := width_ht n hH hδ hs he
  have h₃ : border - dust ≤ ht n H (modulus A) := by linarith
  constructor
  · refine le_trans ?_ ((le_ht_iff hn hH (modulus_ne_zero hs) _).mp h₃)
    apply Real.rpow_le_rpow_of_exponent_le hH.le
    unfold border dust
    unfold dust at hε
    linarith
  refine ((ht_le_iff hn hH (modulus_ne_zero hs) _).mp (h₁.trans hu)).trans ?_
  apply Real.rpow_le_rpow_of_exponent_le hH.le
  unfold topCut
  unfold dust at hε
  linarith

theorem group_ball (K : Type) [Field K] [NumberField K]
    (hn : 0 < n) (hH : 1 < (H:ℝ)) (hδ : 0 < δ)
    (hu : width δ b ≤ topCut) (z : ℕ) :
    group K n H z (span n) δ b ⊆ idealBall K (H^(2*n)) := by
  intro D hD
  have hh := group_span hn hH hδ hu hD
  rw [show span n = ((2*n:ℕ):ℝ) by simp [span],Real.rpow_natCast] at hh
  exact mem_idealBall.mpr ⟨group_ne hD,by exact_mod_cast hh⟩

def emptySlices (K : Type) [Field K] [NumberField K] (H : ℕ) (τ v : ℝ) :
    PrimeSlices K H τ v where
  support := ∅
  primes := fun _ => ∅
  lo := fun _ => 0
  hi := fun _ => 0
  rank := fun _ => 0
  supp := empty_subset _
  lower := by simp
  upper := by simp
  bounds := by simp
  covers := by simp

def allGroup (K : Type) [Field K] [NumberField K] (n H : ℕ) (τ δ : ℝ) (s : Multiset ℕ) :=
  group K n H (cutoff H τ) (span n) δ s

def rowGroup (K : Type) [Field K] [NumberField K] (n H : ℕ) (c τ δ : ℝ) (s : Multiset ℕ) :=
  idealBall K ⌊c*(H:ℝ)^n⌋₊ ∩ allGroup K n H τ δ s

def pairTotal (W S T : Finset (Ideal (𝓞 K))) (w : Ideal (𝓞 K) → ℝ) : ℝ :=
  PrimeSlices.rect W S T w

theorem group_rect (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (hk : 1 ≤ k) (hkn : 22*k ≤ 7*n) (hθpos : 0 < θ)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ)
    (ha : 0 < a) (hac : a < c) (u : Fin (n-k) → Fin M)
    (hband : MaynardCell.inBand (n:=n) (k:=k) θ u a c) (hb : ∀ i, 1 ≤ (u i).val)
    (hε : buffer n ε) (he : ε ≤ dust) (hτ : 0 < τ) (ht : τ ≤ ε)
    (hδ : 0 < δ) (hd : (b.card:ℝ)*δ ≤ dust)
    (hl : border ≤ width δ b) (hu : width δ b ≤ topCut) (s : Multiset ℕ) :
    Tendsto (fun H => pairTotal (window K n a c H)
      (rowGroup K n H c τ δ s) (allGroup K n H τ δ b)
      (discrepancy hn E u a c H) / MaynardStatement.scale (n-k) H) atTop (𝓝 0) := by
  have hB (H : ℕ) : ∃ B : PrimeSlices K H τ (span n),
      1 < (H:ℝ) → B.columns = allGroup K n H τ δ b := by
    by_cases hH : 1 < (H:ℝ)
    · obtain ⟨B,hB⟩ := exists_slices K hn hH hδ hτ hl hu
      exact ⟨B,fun _ => hB⟩
    exact ⟨emptySlices ..,fun h => (hH h).elim⟩
  choose B hB using hB
  have hτv : τ ≤ span n := by
    have hn' := Nat.one_le_cast (α:=ℝ) |>.mpr hn
    unfold span
    unfold dust at he
    linarith
  let S := fun H => rowGroup K n H c τ δ s
  have hp : ∀ᶠ H : ℕ in atTop, S H ⊆ idealBall K ⌊c*(H:ℝ)^n⌋₊ ∧
      (∀ J ∈ S H, (primorial ⌊(H:ℝ)^τ⌋₊).Coprime J.absNorm) ∧
      (B H).columns ⊆ idealBall K (H^(2*n)) ∧ columnRange n k H ε (B H).columns := by
    filter_upwards [eventually_gt_atTop (1:ℕ)] with H hH
    have hH' : 1 < (H:ℝ) := by exact_mod_cast hH
    rw [hB H hH']
    exact ⟨inter_subset_left,fun _ h => group_coprime (mem_inter.mp h).2,
      group_ball K hn hH' hδ hu _,group_range K hn hkn hH' hδ he hd hl hu _⟩
  apply (PrimeSlices.transfer hn E hk (by omega) hθpos hθ ha hac u hband hb
    hε hτ ht hτv B S hp).congr'
  filter_upwards [eventually_gt_atTop (1:ℕ)] with H hH
  rw [hB H (by exact_mod_cast hH)]
  rfl


end
end RadicalSieve
