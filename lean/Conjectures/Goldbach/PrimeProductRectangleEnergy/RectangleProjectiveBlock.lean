import Conjectures.Goldbach.PrimeProductRectangleEnergy.RectangleProjectiveField
import Conjectures.Goldbach.PrimeProductRectangleEnergy.RectangleProjectiveRepeat
import Conjectures.Goldbach.PrimeProductRectangleEnergy.RectangleProjectionAlgebra
import Conjectures.Goldbach.PrimeProductRectangleEnergy.RectangleControlRatios

namespace RectangleProjectiveBlock
open Finset RectangleSharp

def ints (X : Finset ℕ) : Finset ℤ := X.image (fun n : ℕ => (n:ℤ))

theorem ints_card (X : Finset ℕ) : (ints X).card=X.card := by
  apply Finset.card_image_of_injective
  exact Nat.cast_injective

theorem ints_width (X : Finset ℕ) {l u K : ℕ}
    (hu : ∀ x∈X,l < x ∧ x ≤ u) (h : u ≤ l+K) :
    ∀ x∈ints X,∀ y∈ints X,y-x < (K:ℤ) := by
  intro x hx y hy
  simp only [ints] at hx hy
  obtain ⟨x,hxX,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨y,hyX,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨hx₁,hx₂⟩ := hu x hxX
  obtain ⟨hy₁,hy₂⟩ := hu y hyX
  omega

theorem red_eq (s : ℕ) [Fact s.Prime] (U : Finset ℕ) (hU : ∀ u∈U,u.Prime) :
    RectangleControlModular.nzImage s (ints U) = (U.erase s).image (fun n : ℕ => (n:ZMod s)) := by
  have hs := (Fact.out : s.Prime)
  ext x
  constructor
  · intro hx
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨ha,hn⟩ := Finset.mem_filter.mp ha
    obtain ⟨n,hnU,rfl⟩ := Finset.mem_image.mp ha
    have hne : n≠s := by
      intro h
      subst n
      apply hn
      simp
    exact Finset.mem_image.mpr ⟨n,Finset.mem_erase.mpr ⟨hne,hnU⟩,by simp⟩
  · intro hx
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hne,hnU⟩ := Finset.mem_erase.mp hn
    have hnz : (n:ZMod s)≠0 := by
      intro he
      have hd := (ZMod.natCast_eq_zero_iff n s).mp he
      exact hne (((Nat.dvd_prime (hU n hnU)).mp hd).resolve_left hs.ne_one).symm
    refine Finset.mem_image.mpr ⟨(n:ℤ),Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem _ hnU, by simpa using hnz⟩,by simp⟩

theorem level_le {M j : ℕ} (hM : 1 ≤ M) (hj : j ≤ Nat.log 2 (M^2)) :
    max (M:ℝ) ((2:ℝ)^j) ≤ (M:ℝ)^2 := by
  have hm : (1:ℝ) ≤ M := by exact_mod_cast hM
  apply max_le
  · simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg M)
  · have h1 : (2:ℕ)^j ≤ (2:ℕ)^(Nat.log 2 (M^2)) := Nat.pow_le_pow_right (by decide) hj
    exact_mod_cast h1.trans (Nat.pow_log_le_self 2 (by positivity : M^2≠0))

theorem per_pin_atoms {K M j k s : ℕ} [Fact s.Prime] (A B : Finset ℕ)
    (hK : 0 < K) (hM : 1 ≤ M) (hscale : M^3 ≤ K)
    (hj : j ≤ Nat.log 2 (M^2)) (hk : k ≤ Nat.log 2 (M^2))
    (hA : ∀ a∈A,a.Prime ∧ K < a ∧ a ≤ 2*K)
    (hB : ∀ b∈B,b.Prime ∧ 3*K < b ∧ b ≤ 4*K)
    (ha : A.card ≤ M) (hb : B.card ≤ M) (hs : s∈B)
    (hPA : RectangleControlBlocks.Profile K M j (ints A))
    (hPB : RectangleControlBlocks.Profile K M k (ints B)) :
    let a := max (M:ℝ) ((2:ℝ)^j)
    let b := max (M:ℝ) ((2:ℝ)^k)
    let L := ((Nat.log 2 (M+K)+1:ℕ):ℝ)
    ((ProjectiveEnergy.integerPin A B s).card:ℝ)*root3 (a*b) ≤ 6000008*L^6*(M:ℝ)^5*root3 M := by
  let a := max (M:ℝ) ((2:ℝ)^j)
  let b := max (M:ℝ) ((2:ℝ)^k)
  let L := ((Nat.log 2 (M+K)+1:ℕ):ℝ)
  change ((ProjectiveEnergy.integerPin A B s).card:ℝ)*root3 (a*b) ≤ _
  let X := RectangleControlModular.nzImage s (ints A)
  let Y := RectangleControlModular.nzImage s (ints B)
  have hSa : 3*K < s := (hB s hs).2.1
  have hsp : K < s := by omega
  have hse : M^3 ≤ s := hscale.trans hsp.le
  have heA : A.erase s=A := Finset.erase_eq_of_notMem (by
    intro hS
    have haS := (hA s hS).2.2
    omega)
  have hx : X=A.image (fun n : ℕ => (n:ZMod s)) := by
    dsimp [X]
    rw [red_eq s A (fun n hn => (hA n hn).1),heA]
  have hy : Y=(B.erase s).image (fun n : ℕ => (n:ZMod s)) :=
    red_eq s B (fun n hn => (hB n hn).1)
  have hn : (ProjectiveEnergy.integerPin A B s).card ≤ (ProjectiveEnergy.modularDot X Y).card := by
    rw [hx,hy]
    exact ProjectiveEnergy.integer_pin_le_modular_dot A B hSa
      (fun n hn => ⟨(hA n hn).2.1.le,(hA n hn).2.2⟩)
      (fun n hn => ⟨(hB n hn).2.1.le,(hB n hn).2.2⟩)
  have hX : X.card ≤ M := (RectangleControlModular.nz_card s _).trans (by simpa [ints_card] using ha)
  have hY : Y.card ≤ M := (RectangleControlModular.nz_card s _).trans (by simpa [ints_card] using hb)
  have hnzX : 0∉X := fun hh => (RectangleControlModular.nz_nonzero s _ hh) rfl
  have hnzY : 0∉Y := fun hh => (RectangleControlModular.nz_nonzero s _ hh) rfl
  have hscale' : M^6 ≤ s^3 := by
    calc
      _ ≤ M^9 := pow_le_pow_right₀ hM (by decide)
      _ = (M^3)^3 := by ring
      _ ≤ _ := Nat.pow_le_pow_left hse 3
  have hdot := RectangleProjectiveField.modular_dot_bound s M (Fact.out : s.Prime).ne_zero X Y hnzX hnzY hX hY hscale'
  have hIX : (ints A).card ≤ M := by simpa [ints_card] using ha
  have hIY : (ints B).card ≤ M := by simpa [ints_card] using hb
  have hWA := ints_width A (fun n hn => (hA n hn).2) (by omega : 2*K ≤ K+K)
  have hWB := ints_width B (fun n hn => (hB n hn).2) (by omega : 4*K ≤ 3*K+K)
  have hAX := (RectangleControlRatios.block_budgets hK (ints A) hIX hWA hPA).2 s hsp hse
  have hBY := (RectangleControlRatios.block_budgets hK (ints B) hIY hWB hPB).2 s hsp hse
  have hL : 1 ≤ L := by
    dsimp [L]
    exact_mod_cast (show 1 ≤ Nat.log 2 (M+K)+1 by omega)
  have hLL : ((Nat.log 2 M+1:ℕ):ℝ) ≤ L := by
    dsimp [L]
    exact_mod_cast Nat.succ_le_succ (Nat.log_mono_right (Nat.le_add_right M K))
  let D₁ := (∑ x : ZMod s,((ProjectiveEnergy.matchScale X x).card:ℝ)^3)
  let D₂ := (∑ x : ZMod s,((ProjectiveEnergy.matchScale Y x).card:ℝ)^3)
  have hAx : D₁*a ≤ 500000*L^5*(M:ℝ)^5 := by
    simpa [D₁,X,a,L,RectangleControlRatios.ratioMoment,ProjectiveEnergy.matchScale] using hAX
  have hBy : D₂*b ≤ 500000*L^5*(M:ℝ)^5 := by
    simpa [D₂,Y,b,L,RectangleControlRatios.ratioMoment,ProjectiveEnergy.matchScale] using hBY
  have hD1 : 0 ≤ D₁ := Finset.sum_nonneg (fun i _ => by positivity)
  have hD2 : 0 ≤ D₂ := Finset.sum_nonneg (fun i _ => by positivity)
  have ham : 0 ≤ a := (Nat.cast_nonneg _).trans (le_max_left _ _)
  have hbm : 0 ≤ b := (Nat.cast_nonneg _).trans (le_max_left _ _)
  have hn' : ((ProjectiveEnergy.integerPin A B s).card:ℝ) ≤ ((ProjectiveEnergy.modularDot X Y).card:ℝ) := by
    exact_mod_cast hn
  exact RectangleProjectionAlgebra.per_pin (Nat.cast_nonneg _) hL (by positivity) hLL ham hbm
    (level_le hM hj) (level_le hM hk) hD1 hD2 hAx hBy (hn'.trans hdot)

theorem block_projective {K M j k : ℕ} (A B : Finset ℕ)
    (hK : 32 ≤ K) (hM : 1 ≤ M) (hscale : M^3 ≤ K)
    (hj : j ≤ Nat.log 2 (M^2)) (hk : k ≤ Nat.log 2 (M^2))
    (hA : ∀ a∈A,a.Prime ∧ K < a ∧ a ≤ 2*K)
    (hB : ∀ b∈B,b.Prime ∧ 3*K < b ∧ b ≤ 4*K)
    (ha : A.card ≤ M) (hb : B.card ≤ M)
    (hPA : RectangleControlBlocks.Profile K M j (ints A))
    (hPB : RectangleControlBlocks.Profile K M k (ints B)) :
    let a := max (M:ℝ) ((2:ℝ)^j)
    let b := max (M:ℝ) ((2:ℝ)^k)
    let L := ((Nat.log 2 (M+K)+1:ℕ):ℝ)
    ((RectangleProjectiveSplit.solutions A B).card:ℝ)^3*((M:ℝ)^2*a*((M:ℝ)^2*b)) ≤ 
      (6000017:ℝ)^3*L^18*(M:ℝ)^23 := by
  have hE := RectangleProjectiveRepeat.repeats A B hK hM hA hB ha hb
  have hEr : ((RectangleProjectiveSplit.solutions A B).card:ℝ) ≤ 
      9*(M:ℝ)^5+∑ s∈B,((ProjectiveEnergy.integerPin A B s).card:ℝ) := by exact_mod_cast hE
  have hL : (1:ℝ) ≤ ((Nat.log 2 (M+K)+1:ℕ):ℝ) := by
    exact_mod_cast (show 1 ≤ Nat.log 2 (M+K)+1 by omega)
  apply RectangleProjectionAlgebra.global_projective B _ (Nat.cast_nonneg M) hL
    ((Nat.cast_nonneg M).trans (le_max_left _ _)) ((Nat.cast_nonneg M).trans (le_max_left _ _))
    (by positivity) (level_le hM hj) (level_le hM hk) (by exact_mod_cast hb) hEr
  intro s hs
  letI : Fact s.Prime := ⟨(hB s hs).1⟩
  exact per_pin_atoms A B (by omega) hM hscale hj hk hA hB ha hb hs hPA hPB

end RectangleProjectiveBlock
