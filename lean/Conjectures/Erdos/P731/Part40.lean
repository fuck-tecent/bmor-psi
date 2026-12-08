import Mathlib
import Conjectures.Erdos.P731.Part21
import Conjectures.Erdos.P731.Part39

/-
Adapted from ericlisg/erdos731 (arXiv:2606.29062),
licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Modifications notice (Apache-2.0 Section 4(b)):
Bundled into <= 64 helper modules under Conjectures.Erdos.P731,
sanitized comments/options for Goldbach static checks, and adapted to compiler 4.36.0.
-/

-- === Erdos731.StripConcretePacketAssembly ===
section
/-!
# Summing the concrete dyadic packet bounds in `L²`

This module performs the finite Minkowski bookkeeping that follows the
single-packet large-sieve estimates.  It converts bounds proportional to the
one- and two-coordinate concrete packet weights into bounds uniform in both the
Fourier cutoff and the number of dyadic scales.  Tail versions record that the
contribution of packets with a high dyadic coordinate tends to zero uniformly.
-/

namespace Erdos731

open Classical
open scoped BigOperators Real

/-
Finite Minkowski followed by a weighted family of individual bounds.
-/
theorem l2X_finset_sum_le_weighted
    {ι : Type*} (X : ℕ) (s : Finset ι) (F : ι → ℕ → ℝ)
    (A : ℝ) (w : ι → ℝ)
    (hF : ∀ i ∈ s, l2X X (F i) ≤ A * w i) :
    l2X X (fun n => ∑ i ∈ s, F i n) ≤ A * ∑ i ∈ s, w i := by
  convert Erdos731.l2X_sum_le X s F |> le_trans <| ?_ using 1;
  rw [ Finset.mul_sum _ _ _ ] ; exact Finset.sum_le_sum hF

/-
The analogous weighted estimate for a rectangular family.
-/
theorem l2X_double_sum_le_weighted
    {ι κ : Type*} (X : ℕ) (s : Finset ι) (t : Finset κ)
    (F : ι → κ → ℕ → ℝ) (A : ℝ) (u : ι → ℝ) (v : κ → ℝ)
    (hF : ∀ i ∈ s, ∀ j ∈ t,
      l2X X (F i j) ≤ A * (u i * v j)) :
    l2X X (fun n => ∑ i ∈ s, ∑ j ∈ t, F i j n) ≤
      A * ((∑ i ∈ s, u i) * ∑ j ∈ t, v j) := by
  refine' le_trans ( l2X_finset_sum_le_weighted X s ( fun i => fun n => ∑ j ∈ t, F i j n ) ( A * ∑ j ∈ t, v j ) ( fun i => u i ) _ ) _;
  · intro i hi; convert l2X_finset_sum_le_weighted X t ( fun j => F i j ) ( A * u i ) v _ using 1 ; ring;
    exact fun j hj => by simpa only [ mul_assoc ] using hF i hi j hj;
  · linarith

/-
Uniform completion of all one-coordinate dyadic packets.  Any family whose
single-packet norm is bounded by `√M` times the concrete coordinate weight has
a total norm `O(√M)`, independently of the Fourier cutoff and scale cutoff.
-/
theorem exists_uniform_one_coordinate_packet_l2_bound
    (eta : ℝ) (heta0 : 0 < eta) (heta1 : eta ≤ 1 / 100)
    (d X : ℕ) (mass : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K q : ℕ)
      (F : Fin d → ℕ → ℕ → ℝ),
      (∀ i : Fin d, ∀ k ∈ Finset.range (q + 1),
        l2X X (F i k) ≤ Real.sqrt mass *
          Real.sqrt (((2 : ℕ) ^ k : ℝ) *
            normalizedDyadicEnergy eta i.1 K (2 ^ k))) →
      l2X X (fun n => ∑ i : Fin d, ∑ k ∈ Finset.range (q + 1), F i k n) ≤
        C * Real.sqrt mass := by
  obtain ⟨ C, hC₀, hC ⟩ := exists_uniform_all_coordinates_packetWeight_bound eta heta0 heta1 d; use C; refine ⟨ hC₀, fun K q F hF => ?_ ⟩ ;
  refine' le_trans ( Erdos731.l2X_sum_le X _ _ ) _;
  refine' le_trans ( Finset.sum_le_sum fun i _ => _ ) _;
  use fun i => Real.sqrt mass * ∑ k ∈ Finset.range ( q + 1 ), Real.sqrt ( 2 ^ k * normalizedDyadicEnergy eta i.1 K ( 2 ^ k ) );
  · refine' le_trans ( Erdos731.l2X_sum_le X _ _ ) _;
    simpa only [ Finset.mul_sum _ _ _ , Nat.cast_pow , Nat.cast_ofNat ] using Finset.sum_le_sum fun k hk => hF i k hk;
  · simpa [ mul_comm, Finset.mul_sum _ _ _ ] using mul_le_mul_of_nonneg_left ( hC K q ) ( Real.sqrt_nonneg mass )

/-
Uniform completion of all two-coordinate dyadic packets.  This is the
Minkowski summation pattern used for the paper's nonterminal `(r,M,N)` blocks.
-/
theorem exists_uniform_two_coordinate_packet_l2_bound
    (eta : ℝ) (heta0 : 0 < eta) (heta1 : eta ≤ 1 / 100)
    (d X : ℕ) (mass : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K q : ℕ)
      (F : Fin d → Fin d → ℕ → ℕ → ℕ → ℝ),
      (∀ i j : Fin d, ∀ k ∈ Finset.range (q + 1),
        ∀ l ∈ Finset.range (q + 1),
        l2X X (F i j k l) ≤ Real.sqrt mass *
          (Real.sqrt (((2 : ℕ) ^ k : ℝ) *
              normalizedDyadicEnergy eta i.1 K (2 ^ k)) *
           Real.sqrt (((2 : ℕ) ^ l : ℝ) *
              normalizedDyadicEnergy eta j.1 K (2 ^ l)))) →
      l2X X (fun n => ∑ i : Fin d, ∑ j : Fin d,
        ∑ k ∈ Finset.range (q + 1), ∑ l ∈ Finset.range (q + 1),
          F i j k l n) ≤ C * Real.sqrt mass := by
  -- By `exists_uniform_two_coordinates_packetWeight_bound`, obtain a uniform bound C for the quadruple sum of packet weights.
  obtain ⟨C, hC⟩ := exists_uniform_two_coordinates_packetWeight_bound eta heta0 heta1 d;
  use C;
  refine' ⟨ hC.1, fun K q F hF => le_trans _ ( mul_le_mul_of_nonneg_right ( hC.2 K q ) ( Real.sqrt_nonneg mass ) ) ⟩;
  convert l2X_double_sum_le_weighted X ( Finset.univ : Finset ( Fin d ) ) ( Finset.univ : Finset ( Fin d ) ) ( fun i j => fun n => ∑ k ∈ Finset.range ( q + 1 ), ∑ l ∈ Finset.range ( q + 1 ), F i j k l n ) ( Real.sqrt mass ) ( fun i => ∑ k ∈ Finset.range ( q + 1 ), Real.sqrt ( 2 ^ k * normalizedDyadicEnergy eta i.1 K ( 2 ^ k ) ) ) ( fun j => ∑ l ∈ Finset.range ( q + 1 ), Real.sqrt ( 2 ^ l * normalizedDyadicEnergy eta j.1 K ( 2 ^ l ) ) ) _ using 1;
  · norm_num [ Finset.sum_mul _ _ _, mul_assoc, mul_comm, mul_left_comm, Finset.mul_sum ];
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans ( Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring );
  · intro i hi j hj; convert l2X_double_sum_le_weighted X ( Finset.range ( q + 1 ) ) ( Finset.range ( q + 1 ) ) ( fun k l => F i j k l ) ( Real.sqrt mass ) ( fun k => Real.sqrt ( 2 ^ k * normalizedDyadicEnergy eta i.1 K ( 2 ^ k ) ) ) ( fun l => Real.sqrt ( 2 ^ l * normalizedDyadicEnergy eta j.1 K ( 2 ^ l ) ) ) _ using 1;
    grind

/-
Uniform high-frequency tail for one-coordinate packet families.
-/
theorem exists_uniform_one_coordinate_packet_l2_tail
    (eta : ℝ) (heta0 : 0 < eta) (heta1 : eta ≤ 1 / 100)
    (d X : ℕ) (mass : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K q N : ℕ)
      (F : Fin d → ℕ → ℕ → ℝ),
      (∀ i : Fin d, ∀ k ∈ Finset.Ico q (q + N),
        l2X X (F i k) ≤ Real.sqrt mass *
          Real.sqrt (((2 : ℕ) ^ k : ℝ) *
            normalizedDyadicEnergy eta i.1 K (2 ^ k))) →
      l2X X (fun n => ∑ i : Fin d, ∑ k ∈ Finset.Ico q (q + N), F i k n) ≤
        (C / (2 : ℝ) ^ q) * Real.sqrt mass := by
  obtain ⟨C, hC⟩ := exists_uniform_all_coordinates_packetWeight_tail_bound eta heta0 heta1 d;
  refine' ⟨ C, hC.1, fun K q N F hF => _ ⟩;
  refine' le_trans ( l2X_finset_sum_le_weighted X ( Finset.univ : Finset ( Fin d ) ) ( fun i => fun n => ∑ k ∈ Finset.Ico q ( q + N ), F i k n ) _ _ _ ) _;
  exact Real.sqrt mass;
  use fun i => ∑ k ∈ Finset.Ico q ( q + N ), Real.sqrt ( 2 ^ k * normalizedDyadicEnergy eta i K ( 2 ^ k ) );
  · intro i hi;
    convert l2X_finset_sum_le_weighted X ( Finset.Ico q ( q + N ) ) ( fun k => F i k ) _ _ _ using 1;
    grind;
  · rw [ mul_comm ] ; gcongr ; aesop

/-
Uniform high-frequency tail when one coordinate of a two-coordinate packet
is large.  This supplies a quantitative cutoff-removal estimate for
nonterminal packet sums.
-/
theorem exists_uniform_two_coordinate_packet_l2_one_tail
    (eta : ℝ) (heta0 : 0 < eta) (heta1 : eta ≤ 1 / 100)
    (d X : ℕ) (mass : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K q N m : ℕ)
      (F : Fin d → Fin d → ℕ → ℕ → ℕ → ℝ),
      (∀ i j : Fin d, ∀ k ∈ Finset.Ico q (q + N),
        ∀ l ∈ Finset.range (m + 1),
        l2X X (F i j k l) ≤ Real.sqrt mass *
          (Real.sqrt (((2 : ℕ) ^ k : ℝ) *
              normalizedDyadicEnergy eta i.1 K (2 ^ k)) *
           Real.sqrt (((2 : ℕ) ^ l : ℝ) *
              normalizedDyadicEnergy eta j.1 K (2 ^ l)))) →
      l2X X (fun n => ∑ i : Fin d, ∑ j : Fin d,
        ∑ k ∈ Finset.Ico q (q + N), ∑ l ∈ Finset.range (m + 1),
          F i j k l n) ≤
        (C / (2 : ℝ) ^ q) * Real.sqrt mass := by
  by_contra h_contra;
  obtain ⟨C, hC⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ (K q N m : ℕ),
    (∑ i : Fin d, ∑ j : Fin d,
      ∑ k ∈ Finset.Ico q (q + N), ∑ l ∈ Finset.range (m + 1),
        (Real.sqrt (((2 : ℕ) ^ k : ℝ) *
          normalizedDyadicEnergy eta i.1 K (2 ^ k)) *
         Real.sqrt (((2 : ℕ) ^ l : ℝ) *
          normalizedDyadicEnergy eta j.1 K (2 ^ l)))) ≤
      C / (2 : ℝ) ^ q := by
        apply exists_uniform_two_coordinates_one_tail_bound eta heta0 heta1 d;
  refine' h_contra ⟨ C, hC.1, fun K q N m F hF => _ ⟩;
  refine' le_trans _ ( mul_le_mul_of_nonneg_right ( hC.2 K q N m ) ( Real.sqrt_nonneg _ ) );
  convert l2X_double_sum_le_weighted X ( Finset.univ : Finset ( Fin d ) ) ( Finset.univ : Finset ( Fin d ) ) ( fun i j => fun n => ∑ k ∈ Finset.Ico q ( q + N ), ∑ l ∈ Finset.range ( m + 1 ), F i j k l n ) ( Real.sqrt mass ) ( fun i => ∑ k ∈ Finset.Ico q ( q + N ), Real.sqrt ( 2 ^ k * normalizedDyadicEnergy eta i K ( 2 ^ k ) ) ) ( fun j => ∑ l ∈ Finset.range ( m + 1 ), Real.sqrt ( 2 ^ l * normalizedDyadicEnergy eta j K ( 2 ^ l ) ) ) _ using 1;
  · simp +decide only [mul_comm];
    simp +decide only [Finset.mul_sum, Finset.sum_mul _ _ _];
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans ( Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by norm_cast );
  · intro i hi j hj;
    convert l2X_double_sum_le_weighted X ( Finset.Ico q ( q + N ) ) ( Finset.range ( m + 1 ) ) ( fun k l => F i j k l ) ( Real.sqrt mass ) ( fun k => Real.sqrt ( 2 ^ k * normalizedDyadicEnergy eta i K ( 2 ^ k ) ) ) ( fun l => Real.sqrt ( 2 ^ l * normalizedDyadicEnergy eta j K ( 2 ^ l ) ) ) _ using 1;
    exact fun k hk l hl => hF i j k hk l hl

/-
Squaring an `O(√M)` packet estimate produces the variance-scale `O(M)` estimate.
-/
theorem packet_l2_square_le
    (X : ℕ) (mass C : ℝ) (F : ℕ → ℝ)
    (hmass : 0 ≤ mass)
    (hF : l2X X F ≤ C * Real.sqrt mass) :
    (l2X X F) ^ 2 ≤ C ^ 2 * mass := by
  exact le_trans ( pow_le_pow_left₀ ( by exact Real.sqrt_nonneg _ ) hF 2 ) ( by rw [ mul_pow, Real.sq_sqrt hmass ] )

/-
Variance-scale completion of every finite one-coordinate packet family.
-/
theorem exists_uniform_one_coordinate_packet_square_bound
    (eta : ℝ) (heta0 : 0 < eta) (heta1 : eta ≤ 1 / 100)
    (d X : ℕ) (mass : ℝ) (hmass : 0 ≤ mass) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K q : ℕ) (F : Fin d → ℕ → ℕ → ℝ),
      (∀ i : Fin d, ∀ k ∈ Finset.range (q + 1),
        l2X X (F i k) ≤ Real.sqrt mass * Real.sqrt (((2 : ℕ) ^ k : ℝ) *
          normalizedDyadicEnergy eta i.1 K (2 ^ k))) →
      (l2X X (fun n => ∑ i : Fin d, ∑ k ∈ Finset.range (q + 1), F i k n)) ^ 2
        ≤ C * mass := by
  obtain ⟨D, hD0, hD⟩ := exists_uniform_one_coordinate_packet_l2_bound eta heta0 heta1 d X mass;
  exact ⟨ D ^ 2, sq_nonneg _, fun K q F hF => by nlinarith [ hD K q F hF, show 0 ≤ l2X X ( fun n => ∑ i : Fin d, ∑ k ∈ Finset.range ( q + 1 ), F i k n ) from l2X_nonneg X _, Real.mul_self_sqrt hmass ] ⟩

/-
Variance-scale completion of every finite two-coordinate packet family.
-/
theorem exists_uniform_two_coordinate_packet_square_bound
    (eta : ℝ) (heta0 : 0 < eta) (heta1 : eta ≤ 1 / 100)
    (d X : ℕ) (mass : ℝ) (hmass : 0 ≤ mass) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K q : ℕ)
      (F : Fin d → Fin d → ℕ → ℕ → ℕ → ℝ),
      (∀ i j : Fin d, ∀ k ∈ Finset.range (q + 1), ∀ l ∈ Finset.range (q + 1),
        l2X X (F i j k l) ≤ Real.sqrt mass *
          (Real.sqrt (((2 : ℕ) ^ k : ℝ) * normalizedDyadicEnergy eta i.1 K (2 ^ k)) *
           Real.sqrt (((2 : ℕ) ^ l : ℝ) * normalizedDyadicEnergy eta j.1 K (2 ^ l)))) →
      (l2X X (fun n => ∑ i : Fin d, ∑ j : Fin d,
        ∑ k ∈ Finset.range (q + 1), ∑ l ∈ Finset.range (q + 1), F i j k l n)) ^ 2
        ≤ C * mass := by
  -- Choose C to be the square of the constant C from `exists_uniform_two_coordinate_packet_l2_bound`.
  obtain ⟨C, hC⟩ := exists_uniform_two_coordinate_packet_l2_bound eta heta0 heta1 d X mass;
  refine' ⟨ C ^ 2, sq_nonneg _, fun K q F hF => _ ⟩;
  exact le_trans ( pow_le_pow_left₀ ( by exact l2X_nonneg X _ ) ( hC.2 K q F hF ) 2 ) ( by rw [ mul_pow, Real.sq_sqrt hmass ] )

end Erdos731
end
