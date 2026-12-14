import Conjectures.Goldbach.RoughSemiprimeJointTenth.RosserAllocation

/-!
Dyadic labels and the two families of initial sum constraints.
Adapted from RoughSemiprimeJointTenth/RosserAllocation.lean at
goldbach-proofs 535756d182695a46dcc52db63def774131db933d, Apache-2.0.
That file in turn adapts WangS1.Split and WangS1.Split565 in
PortWangSieveS1BaseCountLowerPremise and WeakChenLi2026S1SieveLower,
commit d4e785c37e7733e64e175f86b07156eb324f7f0f, Apache-2.0.
-/

open Finset WangSieve Dyadic2k.RI Goldbach.Dyadic2k.HighModulus
open WangS1.Split (term acc acc_succ acc_fin term_out term_fin initial mem_initial mass
  Rows support_iff Grid fourier_tuple)
open scoped Classical
noncomputable section
namespace Wang2.Sort

abbrev bin := JointTenth.Sort.bin
abbrev tagWeight := JointTenth.Sort.tagWeight
abbrev marked := JointTenth.Sort.marked

/-- The right factors carry zero, one and two copies in the spectral length. -/
def Color {α : Type*} (v : α → ℝ) (xs : List α) (A B h K : ℝ) : Prop :=
  ∃ l a b c : List α, xs.Perm (l ++ a ++ b ++ c) ∧ mass v l ≤ A ∧
    mass v a + mass v b + mass v c ≤ B ∧ mass v b + 2 * mass v c ≤ K ∧
    h ≤ mass v b + 2 * mass v c + 2 * (B - (mass v a + mass v b + mass v c))

structure Profile {r : ℕ} (v : Fin r → ℝ) (θ : ℝ) (u : Bool) : Prop where
  pos : ∀ i, 0 ≤ v i
  cap : ∀ i, v i ≤ 201/1000
  mono : Antitone v
  square : ∀ i : Fin r, acc v (List.finRange r) i.val + 2 * v i ≤ θ
  cube : ∀ i : Fin r, marked u i.val → acc v (List.finRange r) i.val + 3 * v i ≤ θ

structure Frame (θ : ℝ) (k Pₗ : ℕ) (P : Finset ℕ) : Prop where
  level₂ : 2 ≤ Pₗ
  cost : (Pₗ : ℝ) ≤ (2^k:ℝ)^(θ-1/100000)
  level_cap : Pₗ ≤ 2^k
  prime : ∀ p ∈ P, p.Prime
  cap : ∀ p ∈ P, (p : ℝ) ≤ (2^k : ℝ)^(162/1000 : ℝ)
  cap' : ∀ p ∈ P, p ≤ 2^k

variable {r k D : ℕ} {x j : Fin r → ℕ} {v : Fin r → ℝ} {u : Bool}
  {P : Finset ℕ} {θ : ℝ}

lemma make_profile (hθ : 51/100 ≤ θ) (hpos : ∀ i, 0 ≤ v i)
    (hcap : ∀ i, v i ≤ 201/1000) (hm : Antitone v)
    (hc : ∀ i : Fin r, marked u i.val → acc v (List.finRange r) i.val + 3 * v i ≤ θ) :
    Profile v θ u := by
  refine ⟨hpos,hcap,hm,?_,hc⟩
  rintro ⟨_|i,hi⟩
  · change acc _ _ 0 + _ ≤ _
    rw [WangS1.Split.acc_zero]
    linarith [hcap ⟨0,hi⟩]
  · by_cases he : marked u (i+1)
    · linarith [hc ⟨i+1,hi⟩ he,hpos ⟨i+1,hi⟩]
    have hi' : i < r := by omega
    change acc v (List.finRange r) (i+1) + _ ≤ _
    rw [acc_succ,term_fin hi']
    have hle : v ⟨i+1,hi⟩ ≤ v ⟨i,hi'⟩ :=
      hm (show (⟨i,hi'⟩ : Fin r) ≤ ⟨i+1,hi⟩ from Nat.le_succ i)
    linarith [hc ⟨i,hi'⟩ (JointTenth.Sort.prior_marked he)]

lemma bin_profile (hθ : 51/100 ≤ θ) (hk : (r+2)*100000 ≤ k)
    (hp : ∀ j, 0 < x j) (hD : (D:ℝ) ≤ (2^k:ℝ)^(θ-1/100000))
    (h : tupleRosserCut D u x) : Profile (fun j => bin k (x j)) θ u := by
  apply make_profile hθ (fun i => JointTenth.Sort.bin_nonneg _ _)
    (fun i => JointTenth.Sort.bin_le _ _)
    (fun _ _ hij => JointTenth.Sort.bin_mono _ (h.1.antitone hij))
  intro i ho
  have hj := h.2.2 i ho
  have he : Iic i = initial r (i.val+1) := by
    ext t
    rw [mem_Iic,mem_initial]
    exact (Nat.lt_succ_iff (m := t.val) (n := i.val)).symm
  rw [he] at hj
  have h₀ := JointTenth.Sort.prefix_log_bound hk hp hD _ _ hj
  rw [← acc_fin (show i.val+1 ≤ r from i.isLt),acc_succ,term_fin i.isLt] at h₀
  change acc (fun j => bin k (x j)) _ _ + 3 * bin k (x i) ≤ _
  linarith

theorem frame_profile (f : Frame θ k D P) (hθ : 51/100 ≤ θ) (hk : (r+2)*100000 ≤ k)
    (hx : x ∈ Fintype.piFinset (fun i => primeBin P (j i))) (ht : tupleRosserCut D u x) :
    Profile (fun i => tagWeight k (j i)) θ u := by
  rw [← JointTenth.Sort.weight_eq (k:=k) hx]
  exact bin_profile hθ hk (fun i =>
    (f.prime _ (mem_filter.mp (Fintype.mem_piFinset.mp hx i)).1).pos) f.cost ht

theorem rows_of_bin (f : Frame θ k D P) (hk : 0 < k)
    (hrough : ∀ p ∈ P, p ∉ r3Primes (2^k)) {g : Fin r → ArithmeticFunction ℂ}
    (hg : ∀ i n, ‖g i n‖ ≤ 1 ∧ (g i n ≠ 0 → n ∈ primeBin P (j i))) :
    Rows k (fun i => tagWeight k (j i)) g := by
  refine ⟨fun i n => (hg i n).1,?_,?_⟩
  · intro i n hn
    obtain ⟨hp,he⟩ := mem_filter.mp ((hg i n).2 hn)
    have hc := (f.cap n hp).trans (Real.rpow_le_rpow_of_exponent_le
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) (by norm_num : (162:ℝ)/1000 ≤ 201/1000))
    have hh := JointTenth.Sort.bin_covers hk hc
    rw [JointTenth.Sort.bin,he] at hh
    exact hh
  intro i n hn
  have hm := (mem_filter.mp ((hg i n).2 hn)).1
  have hp := f.prime _ hm
  refine support_iff.mpr ⟨hp.pos,?_⟩
  intro a ha h
  rw [(Nat.prime_dvd_prime_iff_eq ha hp).mp h]
  exact hrough _ hm

theorem fourier (f : Frame θ k D P) (u : Bool) (j : Fin r → ℕ) :
    ∃ (w : Grid k r → ℂ) (g : Grid k r → Fin r → ArithmeticFunction ℂ),
      (∑ a, ‖w a‖) ≤ (3 + 2 * Real.log (rosserGridModulus (2^k) r)) ^ Fintype.card (RosserRow r) ∧
      (∀ a i n, ‖g a i n‖ ≤ 1 ∧ (g a i n ≠ 0 → n ∈ primeBin P (j i))) ∧
      ∀ d, rosserBoxCount P j D u d = ∑ a, w a * (∏ i, g a i) d :=
  fourier_tuple f.level₂ f.level_cap f.prime f.cap' u j

end Wang2.Sort

end
