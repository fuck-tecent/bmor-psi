import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Rational
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Spectrum


namespace FullMoment.Germ
open Dwork PowerSeries Finset
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] {X : Finset I → Type}
    [∀ t, DecidableEq (X t)] {w : ∀ t, X t → PosReal}

abbrev evenFamily (U : FredFamily w) :
    FredFamily (I := fun s : {t : Finset I // Even t.card} => X s.val) (fun s => w s.val) :=
  fun s => U s.val

abbrev oddFamily (U : FredFamily w) :
    FredFamily (I := fun s : {t : Finset I // Odd t.card} => X s.val) (fun s => w s.val) :=
  fun s => U s.val

abbrev spectralWedge (U : FredFamily w) (z : K) (k : ℕ) :=
  Coh.graded (fun t => genEigenspace (U t) z k)

abbrev wedgeRank (U : FredFamily w) (z : K) (k : ℕ) : ℤ :=
  (fdRank (evenFamily U) z k : ℤ) - fdRank (oddFamily U) z k

abbrev wedgeWeight (U : FredFamily w) : K → ℤ :=
  weight (fdProduct (oddFamily U)) (fdProduct (evenFamily U))

omit [∀ t, DecidableEq (X t)] in
lemma fdRank_parity (U : FredFamily w) (z : K) (k : ℕ)
    [∀ t, FiniteDimensional K (genEigenspace (U t) z k)] :
    Coh.altDim K (spectralWedge U z k) (Fintype.card I) = wedgeRank U z k :=
  Coh.graded_parity K (fun t => genEigenspace (U t) z k)

theorem wedge_order (U : FredFamily w) (hu : ∀ t, IsNuclear (U t)) {z : K} (hz : z ≠ 0) :
    ∃ k₀, ∀ k ≥ k₀, (∀ t, FiniteDimensional K (genEigenspace (U t) z k)) ∧
      wedgeWeight U z = wedgeRank U z k := by
  obtain ⟨a,ha⟩ := fd_hasOrder (evenFamily U) (fun s => hu s.val) hz
  obtain ⟨b,hb⟩ := fd_hasOrder (oddFamily U) (fun s => hu s.val) hz
  refine ⟨max a b, fun k hk => ?_⟩
  obtain ⟨ha₁,ha₂⟩ := ha k ((le_max_left _ _).trans hk)
  obtain ⟨hb₁,hb₂⟩ := hb k ((le_max_right _ _).trans hk)
  refine ⟨fun t => ?_, ?_⟩
  · rcases Nat.even_or_odd t.card with h | h
    · exact ha₂ ⟨t,h⟩
    · exact hb₂ ⟨t,h⟩
  · rw [wedgeWeight, weight, ha₁.order_eq hz, hb₁.order_eq hz]

theorem wedge_orders (U : FredFamily w) (hu : ∀ t, IsNuclear (U t))
    (S : Finset K) (hs : ∀ z ∈ S, z ≠ 0) :
    ∃ k₀, ∀ k ≥ k₀, ∀ z ∈ S, (∀ t, FiniteDimensional K (genEigenspace (U t) z k)) ∧
      wedgeWeight U z = wedgeRank U z k := by
  choose m hm using fun z : ↥S => wedge_order U hu (hs z z.property)
  refine ⟨∑ z, m z, fun k hk z hz => hm ⟨z,hz⟩ k ?_⟩
  exact (single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (mem_univ _)).trans hk

abbrev wedgeDiff (U : FredFamily w) (z : K) (k : ℕ) :=
  ∀ d, spectralWedge U z k d →ₗ[K] spectralWedge U z k (d+1)

omit [∀ t, DecidableEq (X t)] in
section
variable {U : FredFamily w} {z : K} {k : ℕ}
    [∀ t, FiniteDimensional K (genEigenspace (U t) z k)]
    {D : wedgeDiff U z k}

lemma wedge_euler (h : Coh.SquareZero D) :
    wedgeRank U z k =
      ∑ d ∈ range (Fintype.card I + 1), (-1 : ℤ)^d * Coh.hdim D d :=
  (fdRank_parity U z k).symm.trans (Coh.euler h _ (Coh.graded_top K _ D))

lemma wedge_top (h : Coh.SquareZero D) (he : ∀ d < Fintype.card I, Coh.ExactAt D d) :
    (-1 : ℤ)^(Fintype.card I) * wedgeRank U z k = (Coh.hdim D (Fintype.card I) : ℤ) := by
  rw [← fdRank_parity]
  exact Coh.top_sign h _ (Coh.graded_top K _ D) he

lemma wedge_top_two (h : Coh.SquareZero D) {n : ℕ} (hn : Fintype.card I = n+1)
    (he : ∀ d < n, Coh.ExactAt D d) :
    (-1 : ℤ)^(n+1) * wedgeRank U z k =
      (Coh.hdim D (n+1) : ℤ) - Coh.hdim D n := by
  have ht : D (n+1) = 0 := hn ▸ Coh.graded_top K _ D
  rw [← fdRank_parity, hn, Coh.top_two h n ht he, ← mul_assoc, ← pow_add,
    (show Even (n + 1 + (n + 1)) from ⟨n + 1,rfl⟩).neg_one_pow, one_mul]

lemma wedge_top_two_control (h : Coh.SquareZero D) {n : ℕ} (hn : Fintype.card I = n+1)
    (he : ∀ d < n, Coh.ExactAt D d) :
    ((-1 : ℤ)^(n+1) * wedgeRank U z k).toNat ≤ Coh.hdim D (n+1) ∧
      (-((-1 : ℤ)^(n+1) * wedgeRank U z k)).toNat ≤ Coh.hdim D n := by
  rw [wedge_top_two h hn he]
  omega

lemma wedge_dim_two (h : Coh.SquareZero D) (hn : Fintype.card I = 2)
    (he : Function.Injective (D 0)) :
    wedgeRank U z k = (Coh.hdim D 2 : ℤ) - Coh.hdim D 1 := by
  have h0 : Coh.ExactAt D 0 := by
    intro x hx
    rw [Coh.boundaries, Submodule.mem_bot]
    exact (injective_iff_map_eq_zero (D 0)).mp he x hx
  have ht := wedge_top_two h (n := 1) hn (by
    intro d hd
    obtain rfl : d = 0 := by omega
    exact h0)
  simpa using ht

end

section
variable {U : FredFamily w} {k : ℕ} {S : Finset K}
    (hord : ∀ z ∈ S, (∀ t, FiniteDimensional K (genEigenspace (U t) z k)) ∧
      wedgeWeight U z = wedgeRank U z k)
    {D : ∀ z : ↥S, wedgeDiff U z.val k}

include hord

theorem wedge_sum_top_two {n : ℕ} (hn : Fintype.card I = n + 1)
    (h : ∀ z, Coh.SquareZero (D z)) (he : ∀ z, ∀ d < n, Coh.ExactAt (D z) d) :
    (∑ z ∈ S, ((-1 : ℤ)^(n+1) * wedgeWeight U z).toNat) ≤
        ∑ z : ↥S, Coh.hdim (D z) (n+1) ∧
      (∑ z ∈ S, (-((-1 : ℤ)^(n+1) * wedgeWeight U z)).toNat) ≤
        ∑ z : ↥S, Coh.hdim (D z) n := by
  have hc (z : ↥S) :
      ((-1 : ℤ)^(n+1) * wedgeWeight U z.val).toNat ≤ Coh.hdim (D z) (n+1) ∧
      (-((-1 : ℤ)^(n+1) * wedgeWeight U z.val)).toNat ≤ Coh.hdim (D z) n := by
    obtain ⟨hfd,hw⟩ := hord z z.property
    rw [hw]
    exact wedge_top_two_control (h z) hn (he z)
  rw [← sum_coe_sort, ← sum_coe_sort S (fun z => (-((-1 : ℤ)^(n+1) * wedgeWeight U z)).toNat)]
  exact ⟨sum_le_sum fun z _ => (hc z).1, sum_le_sum fun z _ => (hc z).2⟩

theorem wedge_sum_dim_two (hn : Fintype.card I = 2)
    (h : ∀ z, Coh.SquareZero (D z)) (he : ∀ z, Function.Injective (D z 0)) :
    (∑ z ∈ S, (wedgeWeight U z).toNat) ≤ ∑ z : ↥S, Coh.hdim (D z) 2 ∧
      (∑ z ∈ S, (-wedgeWeight U z).toNat) ≤ ∑ z : ↥S, Coh.hdim (D z) 1 := by
  have hx (z : ↥S) (d : ℕ) (hd : d < 1) : Coh.ExactAt (D z) d := by
    obtain rfl : d = 0 := by omega
    intro x hx
    rw [Coh.boundaries, Submodule.mem_bot]
    exact (injective_iff_map_eq_zero (D z 0)).mp (he z) x hx
  simpa using wedge_sum_top_two hord hn h hx

theorem wedge_sum_top (h : ∀ z, Coh.SquareZero (D z))
    (he : ∀ z, ∀ d < Fintype.card I, Coh.ExactAt (D z) d) :
    (∑ z ∈ S, ((-1 : ℤ)^Fintype.card I * wedgeWeight U z).toNat) =
        ∑ z : ↥S, Coh.hdim (D z) (Fintype.card I) ∧
      ∀ z ∈ S, 0 ≤ (-1 : ℤ)^Fintype.card I * wedgeWeight U z := by
  have hc (z : ↥S) :
      (-1 : ℤ)^Fintype.card I * wedgeWeight U z.val = (Coh.hdim (D z) (Fintype.card I) : ℤ) := by
    obtain ⟨hfd,hw⟩ := hord z z.property
    rw [hw]
    exact wedge_top (h z) (he z)
  rw [← sum_coe_sort]
  refine ⟨sum_congr rfl fun z _ => ?_,fun z hz => ?_⟩
  · rw [hc, Int.toNat_natCast]
  · exact (hc ⟨z,hz⟩).symm ▸ Int.natCast_nonneg _

end
end
end FullMoment.Germ
