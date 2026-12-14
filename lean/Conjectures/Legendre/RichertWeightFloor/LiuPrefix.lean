import Conjectures.Legendre.RichertWeightFloor.LiuGroup
import Conjectures.Legendre.RichertWeightFloor.BilinearScales
import Conjectures.Goldbach.IwaniecLaborde1981P2ShortIntervals9over20.BilinearPoisson
import Conjectures.Goldbach.IwaniecLaborde1981P2ShortIntervals9over20.VanDerCorput

section LiuScalesPart

open Finset IwaniecLaborde

namespace LegendreFloor.Bilinear
noncomputable section


def LiuFrequency : Prop :=
  ∀ (τ ε : ℝ), 50*ε ≤ τ → τ < 1/1000 → 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ {μ ν x y ξ : ℝ} {M N H : ℕ},
      16 ≤ x → 1000 ≤ x^(ε/20) → x^((1:ℝ)/2-ε) ≤ y →
      x/2 ≤ ξ → ξ ≤ x → 2 ≤ M → 1 ≤ N → 1 ≤ H → H ≤ N →
      (M:ℝ) = x^μ → (N:ℝ) = x^ν → μ ≤ 1/2-τ → ν ≤ 1/6-τ → 7/10 ≤ μ+2*ν →
      (H:ℝ) ≤ 8*((M:ℝ)*(N:ℝ))/y*x^(2*(ε/20)) →
      ∀ (a b : ℕ → ℝ), (∀ m, |a m| ≤ 1) → (∀ n, |b n| ≤ 1) →
      ‖liuSum M N H a b ξ‖ ≤ C*x^(-(ε/40))

/-- Common scales for the localized Cauchy estimate. -/
structure LiuSetup (x ξ μ ν η : ℝ) (M N : ℕ) : Prop where
  hx : 16 ≤ x
  hη : 0 < η
  hxη : 1000 ≤ x^η
  hlo : x/2 ≤ ξ
  hhi : ξ ≤ x
  hM : 2 ≤ M
  hN : 1 ≤ N
  hm : (M:ℝ) = x^μ
  hn : (N:ℝ) = x^ν
  hμ : μ ≤ 1/2 - 1000*η
  hν : ν ≤ 1/6 - 1000*η
  hl : 7/10 ≤ μ + 2*ν

def liuKExp (μ ν η : ℝ) : ℝ := 2*μ + 2*ν - 1 + 65*η

end
end LegendreFloor.Bilinear

end LiuScalesPart

section LiuFreqScalesPart

open Finset IwaniecLaborde

namespace LegendreFloor.Bilinear
noncomputable section

variable {x ξ μ ν η : ℝ} {M N q K : ℕ}

namespace LiuSetup

lemma xp (s : LiuSetup x ξ μ ν η M N) : 0 < x := by linarith only [s.hx]
lemma x1 (s : LiuSetup x ξ μ ν η M N) : 1 ≤ x := by linarith only [s.hx]
lemma ξp (s : LiuSetup x ξ μ ν η M N) : 0 < ξ := by linarith only [s.hlo,s.hx]
lemma np (s : LiuSetup x ξ μ ν η M N) : 0 < (N:ℝ) := by exact_mod_cast s.hN
lemma mp (s : LiuSetup x ξ μ ν η M N) : 0 < (M:ℝ) := by
  exact_mod_cast (by linarith only [s.hM] : 0 < M)
lemma ηsmall (s : LiuSetup x ξ μ ν η M N) : η < 1/10000 := by
  linarith only [s.hl,s.hμ,s.hν]
lemma kp (s : LiuSetup x ξ μ ν η M N)
    (hKx : (K:ℝ) ≤ x^(liuKExp μ ν η)) : (K:ℝ) ≤ x := by
  apply hKx.trans
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le s.x1
    (show liuKExp μ ν η ≤ 1 by unfold liuKExp; linarith only [s.hμ,s.hν,s.hη])

lemma nle (s : LiuSetup x ξ μ ν η M N) : (N:ℝ) ≤ x := by
  rw [s.hn]
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le s.x1
    (show ν ≤ 1 by linarith only [s.hν,s.hη])

lemma q_bounds (_s : LiuSetup x ξ μ ν η M N)
    (hq : q ∈ Ioc (N^2) (4*N^2)) :
    1 ≤ q ∧ (N:ℝ)^2 ≤ q ∧ (q:ℝ) ≤ 4*(N:ℝ)^2 := by
  obtain ⟨ha,hb⟩ := mem_Ioc.mp hq
  exact ⟨by omega,by exact_mod_cast ha.le,by exact_mod_cast hb⟩

lemma coarse (s : LiuSetup x ξ μ ν η M N) :
    80 * ((M:ℝ) * (N:ℝ)^2) ≤ x ∧ (M:ℝ)^((11:ℝ)/10) ≤
    (2/3) * (ξ / (4 * (N:ℝ)^2)) := by
  have hM : (M:ℝ)^((11:ℝ)/10) = x^(μ*(11/10)) := by rw [s.hm, Real.rpow_mul s.xp.le]
  have hx := s.xp
  have hf : ∀ a : ℝ, a + η ≤ 1 → 80 * x^a ≤ x := by
    intro a ha
    calc 80 * x^a ≤ x^a * x^η := by rw [mul_comm]; gcongr; linarith only [s.hxη]
      _ ≤ x := by rw [← Real.rpow_add s.xp]; simpa using Real.rpow_le_rpow_of_exponent_le s.x1 ha
  refine ⟨by rw [product_pow s.xp s.hm s.hn]; exact hf _ (by linarith only [s.hμ,s.hν,s.hη]), ?_⟩
  have hm : 80 * ((M:ℝ)^((11:ℝ)/10) * (N:ℝ)^2) ≤ x := by
    rw [product_pow s.xp hM s.hn]
    exact hf _ (by linarith only [s.hμ,s.hν,s.hη])
  have hn := s.np
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  linarith only [hm,s.hlo,s.hx]

lemma freq (s : LiuSetup x ξ μ ν η M N) (hq : q ∈ Ioc (N^2) (4*N^2)) (hK : 1 ≤ K) :
    10 ≤ ξ / ((q : ℝ) * (M : ℝ)) ∧
    ξ / ((q : ℝ) * (M : ℝ)) ≤ x^(1-μ-2*ν) ∧
    (M : ℝ)^((11 : ℝ)/10) ≤ (K : ℝ)*ξ/(q : ℝ) := by
  obtain ⟨hq1,hqn,hqN⟩ := s.q_bounds hq
  have hqp : 0 < (q:ℝ) := by exact_mod_cast hq1
  have hx := s.xp
  have hξ := s.ξp
  have hn := s.np
  have hm := s.mp
  refine ⟨?_,?_,s.coarse.2.trans ?_⟩
  · rw [le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hqN hm.le,s.coarse.1,s.hlo]
  · calc
      _ ≤ x / ((M:ℝ) * (N:ℝ)^2) := by rw [mul_comm (q:ℝ)]; gcongr; exact s.hhi
      _ = _ := by
        rw [product_pow s.xp s.hm s.hn, show (1:ℝ)-μ-2*ν = 1-(μ+2*ν) by ring,
          Real.rpow_sub s.xp, Real.rpow_one]
  · rw [← mul_div_assoc]
    gcongr
    exact le_trans (by norm_num : (2:ℝ)/3 ≤ 1) (by exact_mod_cast hK)

end LiuSetup

end
end LegendreFloor.Bilinear

end LiuFreqScalesPart

section LiuPrefixCorePart

open Finset IwaniecLaborde

namespace LegendreFloor.Bilinear
noncomputable section

variable {x ξ μ ν η : ℝ} {M N q K : ℕ}

def LiuBlockBound (η C : ℝ) : Prop :=
  ∀ {x ξ μ ν : ℝ} {M N K : ℕ}, LiuSetup x ξ μ ν η M N →
    1 ≤ K → (K:ℝ) ≤ x^(liuKExp μ ν η) →
    ∀ (α : ℕ → ℝ) (J : ℕ → ℕ), (∀ q, J q ≤ 2*K) →
      let U := fun q : ℕ => ‖∑ k ∈ Ioc K (J q),
        eC (-α q * (k:ℝ)) * phiSumBR (phiOrderBR (1/10)) (M:ℝ) ((k:ℝ)*ξ/(q:ℝ))‖
      (∀ q ∈ Ioc (N^2) (4*N^2), U q ≤ C*x^(μ-80*η)) ∧
      (∑ q ∈ Ioc (N^2) (4*N^2), U q) ≤ C*(N:ℝ)^2*x^(2*μ-1/2-80*η)

def LiuPrefixBound (η C : ℝ) : Prop :=
  ∀ {x ξ μ ν : ℝ} {M N K : ℕ}, LiuSetup x ξ μ ν η M N →
    (K:ℝ) ≤ x^(liuKExp μ ν η) → ∃ U : ℕ → ℝ,
      (∀ q ∈ Ioc (N^2) (4*N^2), 0 ≤ U q) ∧
      (∀ q ∈ Ioc (N^2) (4*N^2), U q ≤ C*x^(μ-60*η)) ∧
      (∑ q ∈ Ioc (N^2) (4*N^2), U q) ≤ C*(N:ℝ)^2*x^(2*μ-1/2-60*η) ∧
      (∀ q ∈ Ioc (N^2) (4*N^2), ∀ J ≤ K, ∀ α : ℝ,
        ‖∑ k ∈ Icc 1 J, eC (-α * (k:ℝ)) *
          phiSumBR (phiOrderBR (1/10)) (M:ℝ) ((k:ℝ)*ξ/(q:ℝ))‖ ≤ U q)

end
end LegendreFloor.Bilinear

end LiuPrefixCorePart

section LiuWeightGeometryPart

open Finset MeasureTheory IwaniecLaborde

namespace LegendreFloor.Bilinear

noncomputable section

/-! The interval covering adapts the construction in the community module
`IwaniecLaborde1981P2ShortIntervals9over20.BilinearPoisson`. The count here retains
the gcd of the two fixed frequencies. -/

private lemma card_nearest_pairs {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) {D : ℝ} (hD : 0 ≤ D) :
    (((Icc 0 (n₁ : ℤ) ×ˢ Icc 0 (n₂ : ℤ)).filter fun k =>
      |((k.1 * (n₂ : ℤ) - k.2 * (n₁ : ℤ) : ℤ) : ℝ)| ≤ D).card : ℝ) ≤
      4 * D + 2 * (n₁.gcd n₂ : ℝ) := by
  classical
  let g := n₁.gcd n₂
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hn₁
  have hgZ : (0 : ℤ) < (g : ℤ) := by exact_mod_cast hg
  have hgR : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg
  have hgi : Int.gcd (n₁ : ℤ) (n₂ : ℤ) = g := rfl
  obtain ⟨a, b, hab, h₁, h₂⟩ := Int.exists_gcd_one (hgi ▸ hg)
  rw [hgi] at h₁ h₂
  have ha : 0 < a := by
    have h₁pos : (0 : ℤ) < (n₁ : ℤ) := by exact_mod_cast hn₁
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg h hgZ.le)) (h₁ ▸ h₁pos)
  let S := (Icc 0 (n₁ : ℤ) ×ˢ Icc 0 (n₂ : ℤ)).filter fun k =>
    |((k.1 * (n₂ : ℤ) - k.2 * (n₁ : ℤ) : ℤ) : ℝ)| ≤ D
  let L : ℕ := ⌊D / (g : ℝ)⌋₊
  let T := Icc (-(L : ℤ)) (L : ℤ) ×ˢ Icc 0 (g : ℤ)
  let F : ℤ × ℤ → ℤ × ℤ := fun k => (k.1 * b - k.2 * a, k.1 / a)
  have hcard : S.card ≤ T.card := by
    apply Finset.card_le_card_of_injOn F
    · intro k hk
      obtain ⟨⟨hkbox, _⟩, hkD⟩ := (Finset.mem_filter.mp hk)
        |>.imp_left Finset.mem_product.mp
      have hk₁ := Finset.mem_Icc.mp hkbox
      refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp ?_), Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩
      · rw [← Int.natCast_natAbs]
        apply Int.ofNat_le.mpr
        apply Nat.le_floor
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, le_div_iff₀ hgR,
          ← abs_of_nonneg hgR.le, ← abs_mul, ← Int.cast_natCast (R := ℝ), ← Int.cast_mul]
        have hsplit : (F k).1 * (g : ℤ) = k.1 * (n₂ : ℤ) - k.2 * (n₁ : ℤ) := by
          dsimp [F]
          rw [h₁, h₂]
          ring
        rwa [hsplit]
      · exact Int.ediv_nonneg hk₁.1 ha.le
      · apply Int.ediv_le_of_le_mul ha
        rw [mul_comm, ← h₁]
        exact hk₁.2
    · intro x _ y _ hxy
      have hDet : x.1 * b - x.2 * a = y.1 * b - y.2 * a := congrArg Prod.fst hxy
      have hQuot : x.1 / a = y.1 / a := congrArg Prod.snd hxy
      have hDvd : a ∣ (x.1 - y.1) * b := ⟨x.2 - y.2, by linarith only [hDet]⟩
      obtain ⟨j, hj⟩ := Int.dvd_of_dvd_mul_left_of_gcd_one hDvd hab
      have hshift : x.1 = y.1 + a * j := by linarith only [hj]
      rw [hshift, Int.add_mul_ediv_left _ _ ha.ne'] at hQuot
      have hj0 : j = 0 := by omega
      have hx₁ : x.1 = y.1 := by simp [hshift, hj0]
      have hx₂ : x.2 = y.2 := by
        rw [hx₁] at hDet
        exact mul_right_cancel₀ ha.ne' (by linarith only [hDet])
      exact Prod.ext hx₁ hx₂
  have hT : T.card = (2 * L + 1) * (g + 1) := by
    simp only [T, Finset.card_product, Int.card_Icc]
    congr 1; omega
  have hLR : (L : ℝ) ≤ D / (g : ℝ) := Nat.floor_le (div_nonneg hD hgR.le)
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  calc (S.card : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast hcard
    _ = (2 * (L : ℝ) + 1) * ((g : ℝ) + 1) := by rw [hT]; push_cast; rfl
    _ ≤ (2 * (D / (g : ℝ)) + 1) * (2 * (g : ℝ)) := by gcongr; linarith
    _ = 4 * D + 2 * (g : ℝ) := by field_simp; ring

private lemma round_mem_Icc {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    round (α * (n : ℝ)) ∈ Icc 0 (n : ℤ) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hlo : 0 ≤ α * (n : ℝ) := mul_nonneg hα.1 hn
  have hhi : α * (n : ℝ) ≤ (n : ℝ) := mul_le_of_le_one_left hn hα.2
  have ha := abs_le.mp (abs_sub_round (α * (n : ℝ)))
  have hL : ((-1 : ℤ) : ℝ) < (round (α * (n : ℝ)) : ℝ) := by push_cast; linarith
  have hU : (round (α * (n : ℝ)) : ℝ) < ((n : ℤ) + 1 : ℤ) := by push_cast; linarith
  rw [Finset.mem_Icc]
  have hLo : (-1 : ℤ) < round (α * (n : ℝ)) := by exact_mod_cast hL
  have hHi : round (α * (n : ℝ)) < (n : ℤ) + 1 := by exact_mod_cast hU
  omega

lemma liu_measure_pair_le {N n₁ n₂ : ℕ} (hN : 0 < N)
    (hn₁ : n₁ ∈ Ioc N (2 * N)) (hn₂ : n₂ ∈ Ioc N (2 * N))
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ : δ₁ ≤ δ₂) :
    volume.real {α ∈ Set.Icc (0 : ℝ) 1 |
      distToInt (α * (n₁ : ℝ)) ≤ δ₁ ∧ distToInt (α * (n₂ : ℝ)) ≤ δ₂} ≤
      (2 * δ₁ / (N : ℝ)) * (16 * δ₂ * (N : ℝ) + 2 * (n₁.gcd n₂ : ℝ)) := by
  classical
  have hn₁pos : 0 < n₁ := hN.trans (mem_Ioc.mp hn₁).1
  have hn₁R : (0 : ℝ) < n₁ := by exact_mod_cast hn₁pos
  have hδ₂ : 0 ≤ δ₂ := hδ₁.trans hδ
  have hN₁ : (N : ℝ) ≤ n₁ := by exact_mod_cast (mem_Ioc.mp hn₁).1.le
  have hb₁ : (n₁ : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (mem_Ioc.mp hn₁).2
  have hb₂ : (n₂ : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (mem_Ioc.mp hn₂).2
  let S := (Icc 0 (n₁ : ℤ) ×ˢ Icc 0 (n₂ : ℤ)).filter fun k =>
    |((k.1 * (n₂ : ℤ) - k.2 * (n₁ : ℤ) : ℤ) : ℝ)| ≤ 4 * δ₂ * (N : ℝ)
  let J : ℤ × ℤ → Set ℝ := fun k =>
    Set.Icc (((k.1 : ℝ) - δ₁) / (n₁ : ℝ)) (((k.1 : ℝ) + δ₁) / (n₁ : ℝ))
  have hsub : {α ∈ Set.Icc (0 : ℝ) 1 |
      distToInt (α * (n₁ : ℝ)) ≤ δ₁ ∧ distToInt (α * (n₂ : ℝ)) ≤ δ₂} ⊆
      ⋃ k ∈ S, J k := by
    rintro α ⟨hα, h₁, h₂⟩
    let k₁ := round (α * (n₁ : ℝ))
    let k₂ := round (α * (n₂ : ℝ))
    refine Set.mem_biUnion (x := (k₁, k₂)) ?_ ?_
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_product.mpr ⟨round_mem_Icc hα n₁, round_mem_Icc hα n₂⟩, ?_⟩
      push_cast
      change |(k₁ : ℝ) * (n₂ : ℝ) - (k₂ : ℝ) * (n₁ : ℝ)| ≤ _
      rw [show (k₁ : ℝ) * (n₂ : ℝ) - (k₂ : ℝ) * (n₁ : ℝ) =
        (α * (n₂ : ℝ) - (k₂ : ℝ)) * (n₁ : ℝ) -
          (α * (n₁ : ℝ) - (k₁ : ℝ)) * (n₂ : ℝ) by ring]
      apply (abs_sub _ _).trans
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n₁),
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n₂)]
      change distToInt (α * (n₂ : ℝ)) * (n₁ : ℝ) +
        distToInt (α * (n₁ : ℝ)) * (n₂ : ℝ) ≤ _
      calc _ ≤ δ₂ * (2 * (N : ℝ)) + δ₁ * (2 * (N : ℝ)) := by gcongr
        _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg (α := ℝ) N)]
    · change |α * (n₁ : ℝ) - (k₁ : ℝ)| ≤ δ₁ at h₁
      simp only [J, Set.mem_Icc, div_le_iff₀ hn₁R, le_div_iff₀ hn₁R]
      exact ⟨by linarith only [(abs_le.mp h₁).1], by linarith only [(abs_le.mp h₁).2]⟩
  have hfinite : volume (⋃ k ∈ S, J k) ≠ ⊤ :=
    (measure_biUnion_lt_top (Finset.finite_toSet _) (fun _ _ => measure_Icc_lt_top)).ne
  calc volume.real _ ≤ volume.real (⋃ k ∈ S, J k) := measureReal_mono hsub hfinite
    _ ≤ ∑ k ∈ S, volume.real (J k) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _k ∈ S, 2 * δ₁ / (N : ℝ) := by
      refine Finset.sum_le_sum fun k _ => ?_
      dsimp only [J]
      rw [Real.volume_real_Icc_of_le (by gcongr; linarith),
        show ((k.1 : ℝ) + δ₁) / (n₁ : ℝ) - ((k.1 : ℝ) - δ₁) / (n₁ : ℝ) =
          2 * δ₁ / (n₁ : ℝ) by ring]
      exact div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr hN) hN₁
    _ = (S.card : ℝ) * (2 * δ₁ / (N : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (4 * (4 * δ₂ * (N : ℝ)) + 2 * (n₁.gcd n₂ : ℝ)) * (2 * δ₁ / (N : ℝ)) :=
      mul_le_mul_of_nonneg_right (card_nearest_pairs hn₁pos (by positivity))
        (by positivity)
    _ = _ := by ring

end

end LegendreFloor.Bilinear

end LiuWeightGeometryPart

section LiuWeightPointwisePart

open Finset MeasureTheory IwaniecLaborde

namespace LegendreFloor.Bilinear

noncomputable section

/-! The dyadic majorant follows the community module
`IwaniecLaborde1981P2ShortIntervals9over20.BilinearPoisson`, Lemma 5. -/

private lemma measurableSet_dist_le (n : ℕ) (δ : ℝ) :
    MeasurableSet {α : ℝ | distToInt (α * (n : ℝ)) ≤ δ} := by
  have heq : {α : ℝ | distToInt (α * (n : ℝ)) ≤ δ} =
      ⋃ k : ℤ, {α : ℝ | |α * (n : ℝ) - (k : ℝ)| ≤ δ} := by
    ext α
    simp [distToInt_le_iff]
  rw [heq]
  refine MeasurableSet.iUnion fun k => ?_
  exact measurableSet_le
    ((continuous_id.mul continuous_const |>.sub continuous_const).abs.measurable)
    measurable_const

private lemma continuous_dirichlet (H : ℕ) : Continuous (dirichletSum H) := by
  unfold dirichletSum
  exact continuous_finsetSum _ fun _ _ => continuous_eC.comp (continuous_id.mul continuous_const)

private lemma liuW_le_log {H N n₁ n₂ : ℕ} (hH : 1 ≤ H) (hN : 0 < N)
    (hn₁ : n₁ ∈ Ioc N (2 * N)) (hn₂ : n₂ ∈ Ioc N (2 * N)) :
    liuW H n₁ n₂ ≤
      512 * ((Nat.log 2 H : ℝ) + 1) ^ 2 *
        (1 + (H : ℝ) * (n₁.gcd n₂ : ℝ) / (N : ℝ)) := by
  classical
  let K := Nat.log 2 H
  let Δ : ℕ → ℝ := fun j => (1 / 2 : ℝ) ^ j
  let B := Finset.range (K + 1)
  let Q : ℕ × ℕ → Set ℝ := fun j =>
    {α | distToInt (α * (n₁ : ℝ)) ≤ Δ j.1 ∧ distToInt (α * (n₂ : ℝ)) ≤ Δ j.2}
  let A : ℕ × ℕ → ℝ := fun j => 16 / (Δ j.1 * Δ j.2)
  let f : ℕ × ℕ → ℝ → ℝ := fun j α => A j * Set.indicator (Q j) (fun _ => (1 : ℝ)) α
  let G := 1 + (H : ℝ) * (n₁.gcd n₂ : ℝ) / (N : ℝ)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hHpos : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  have hΔpos (j : ℕ) : 0 < Δ j := by dsimp [Δ]; positivity
  have hinv (j : ℕ) : (Δ j)⁻¹ = (2 : ℝ) ^ j := by
    dsimp [Δ]
    rw [one_div, inv_pow, inv_inv]
  have hΔH (j : ℕ) (hj : j ∈ B) : (Δ j)⁻¹ ≤ (H : ℝ) := by
    rw [hinv]
    have hjK : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact_mod_cast (Nat.pow_le_pow_right (by norm_num : 0 < 2) hjK).trans
      (Nat.pow_log_le_self 2 (by omega : H ≠ 0))
  have hcover {u : ℝ} (hu : (H : ℝ)⁻¹ ≤ u) (hu₁ : u ≤ 1) :
      ∃ j ∈ B, Δ j / 2 < u ∧ u ≤ Δ j := by
    have hKlt : Δ (K + 1) < (H : ℝ)⁻¹ := by
      have hlt : H < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self one_lt_two H
      have hltR : (H : ℝ) < (2 : ℝ) ^ (K + 1) := by exact_mod_cast hlt
      rw [← inv_inv (Δ (K + 1)), hinv]
      exact inv_strictAnti₀ hHpos hltR
    have hNonempty : (B.filter fun j => u ≤ Δ j).Nonempty :=
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ K), by simpa [Δ] using hu₁⟩⟩
    let j := (B.filter fun j => u ≤ Δ j).max' hNonempty
    have hj := Finset.mem_filter.mp (Finset.max'_mem _ hNonempty)
    refine ⟨j, hj.1, ?_, hj.2⟩
    have hnext : Δ (j + 1) = Δ j / 2 := by dsimp [Δ]; rw [pow_succ]; ring
    rw [← hnext]
    by_contra! hx
    have hjK : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj.1)
    rcases eq_or_lt_of_le hjK with he | hl
    · exact (not_le_of_gt (hKlt.trans_le hu)) (he ▸ hx)
    · have hmem : j + 1 ∈ B.filter (fun i => u ≤ Δ i) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_lt_succ hl), hx⟩
      have hmax : j + 1 ≤ j := Finset.le_max' _ _ hmem
      omega
  have hpt (α : ℝ) :
      ‖dirichletSum H (α * (n₂ : ℝ)) * dirichletSum H (-α * (n₁ : ℝ))‖ ≤
        ∑ j ∈ B ×ˢ B, f j α := by
    let u₁ := max ((H : ℝ)⁻¹) (distToInt (α * (n₁ : ℝ)))
    let u₂ := max ((H : ℝ)⁻¹) (distToInt (α * (n₂ : ℝ)))
    have hHinv : (H : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hH)
    obtain ⟨j₁, hj₁, hu₁, hd₁⟩ := hcover (u := u₁) (le_max_left _ _)
      (max_le hHinv ((distToInt_le_half _).trans (by norm_num)))
    obtain ⟨j₂, hj₂, hu₂, hd₂⟩ := hcover (u := u₂) (le_max_left _ _)
      (max_le hHinv ((distToInt_le_half _).trans (by norm_num)))
    have hmem : α ∈ Q (j₁, j₂) :=
      ⟨(le_max_right _ _).trans hd₁, (le_max_right _ _).trans hd₂⟩
    have h₁ : ‖dirichletSum H (-α * (n₁ : ℝ))‖ ≤ 2 / u₁ := by
      have hh := norm_dirichletSum_le_inv_max hH (-α * (n₁ : ℝ))
      rw [neg_mul, distToInt_neg] at hh
      rw [neg_mul]
      exact hh
    have h₂ : ‖dirichletSum H (α * (n₂ : ℝ))‖ ≤ 2 / u₂ :=
      norm_dirichletSum_le_inv_max hH _
    have hu₁pos : 0 < u₁ := (inv_pos.mpr hHpos).trans_le (le_max_left _ _)
    have hu₂pos : 0 < u₂ := (inv_pos.mpr hHpos).trans_le (le_max_left _ _)
    rw [norm_mul]
    calc _ ≤ (2 / u₂) * (2 / u₁) := mul_le_mul h₂ h₁ (norm_nonneg _) (by positivity)
      _ ≤ (2 / (Δ j₂ / 2)) * (2 / (Δ j₁ / 2)) := by gcongr
      _ = f (j₁, j₂) α := by
        simp only [f, A, Set.indicator_of_mem hmem, mul_one]
        field_simp [(hΔpos j₁).ne', (hΔpos j₂).ne']
        norm_num
      _ ≤ _ := Finset.single_le_sum (f := fun j => f j α)
        (fun i _ => mul_nonneg (by dsimp [A]; positivity)
          (Set.indicator_nonneg (fun _ _ => zero_le_one) _))
        (Finset.mem_product.mpr ⟨hj₁, hj₂⟩)
  have hQ (j : ℕ × ℕ) : MeasurableSet (Q j) :=
    (measurableSet_dist_le _ _).inter (measurableSet_dist_le _ _)
  have hf (j : ℕ × ℕ) : IntervalIntegrable (f j) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact ((integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator (hQ j)).const_mul _
  have hlhs : IntervalIntegrable (fun α : ℝ =>
      ‖dirichletSum H (α * (n₂ : ℝ)) * dirichletSum H (-α * (n₁ : ℝ))‖) volume 0 1 :=
    (((continuous_dirichlet H).comp (continuous_id.mul continuous_const)).mul
      ((continuous_dirichlet H).comp (continuous_id.neg.mul continuous_const))).norm.intervalIntegrable 0 1
  have h_int_scale {d₁ d₂ : ℝ} (h₁ : 0 < d₁) (h₂ : 0 < d₂) (hd₂H : d₂⁻¹ ≤ (H : ℝ)) :
      (16 / (d₁ * d₂)) * ((2 * d₁ / (N : ℝ)) *
        (16 * d₂ * (N : ℝ) + 2 * (n₁.gcd n₂ : ℝ))) ≤ 512 * G := by
    calc _ = 512 + 64 * d₂⁻¹ * ((n₁.gcd n₂ : ℝ) / (N : ℝ)) := by
          field_simp [h₁.ne', h₂.ne', hNpos.ne']
          ring
      _ ≤ 512 + 64 * (H : ℝ) * ((n₁.gcd n₂ : ℝ) / (N : ℝ)) := by gcongr
      _ = 512 + 64 * ((H : ℝ) * (n₁.gcd n₂ : ℝ) / (N : ℝ)) := by ring
      _ ≤ 512 + 512 * ((H : ℝ) * (n₁.gcd n₂ : ℝ) / (N : ℝ)) := by gcongr; norm_num
      _ = _ := by dsimp only [G]; ring
  have hOne (j : ℕ × ℕ) (hj : j ∈ B ×ˢ B) :
      (∫ α in (0 : ℝ)..1, f j α) ≤ 512 * G := by
    obtain ⟨hj₁, hj₂⟩ := Finset.mem_product.mp hj
    have hMeas : volume.real (Set.Ioc (0 : ℝ) 1 ∩ Q j) ≤
        volume.real (Set.Icc (0 : ℝ) 1 ∩ Q j) :=
      measureReal_mono (Set.inter_subset_inter_left _ Set.Ioc_subset_Icc_self)
        ((measure_mono (Set.inter_subset_left.trans (Set.Subset.refl (Set.Icc (0 : ℝ) 1)))).trans_lt
          (measure_Icc_lt_top (μ := volume))).ne
    calc (∫ α in (0 : ℝ)..1, f j α)
        = A j * volume.real (Set.Ioc (0 : ℝ) 1 ∩ Q j) := by
          dsimp only [f]
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one,
            setIntegral_indicator (hQ j), setIntegral_const, smul_eq_mul, mul_one]
      _ ≤ A j * volume.real (Set.Icc (0 : ℝ) 1 ∩ Q j) :=
        mul_le_mul_of_nonneg_left hMeas (by dsimp [A]; positivity)
      _ ≤ _ := by
        rcases le_total (Δ j.1) (Δ j.2) with h | h
        · have hm := liu_measure_pair_le hN hn₁ hn₂ (hΔpos j.1).le h
          apply le_trans (mul_le_mul_of_nonneg_left hm (by dsimp [A]; positivity))
          exact h_int_scale (hΔpos j.1) (hΔpos j.2) (hΔH j.2 hj₂)
        · have hm := liu_measure_pair_le hN hn₂ hn₁ (hΔpos j.2).le h
          have hswap : Set.Icc (0 : ℝ) 1 ∩ Q j =
              {α ∈ Set.Icc (0 : ℝ) 1 | distToInt (α * (n₂ : ℝ)) ≤ Δ j.2 ∧
                distToInt (α * (n₁ : ℝ)) ≤ Δ j.1} := by ext; simp [Q, and_comm]
          rw [hswap]
          dsimp only [A]
          rw [mul_comm (Δ j.1) (Δ j.2)]
          rw [Nat.gcd_comm n₂ n₁] at hm
          exact (mul_le_mul_of_nonneg_left hm (by positivity)).trans
            (h_int_scale (hΔpos j.2) (hΔpos j.1) (hΔH j.1 hj₁))
  have hint : IntervalIntegrable (fun α : ℝ => ∑ j ∈ B ×ˢ B, f j α) volume 0 1 := by
    convert IntervalIntegrable.sum (B ×ˢ B) (fun j _ => hf j) using 1
    ext α
    simp
  calc liuW H n₁ n₂ ≤ ∫ α in (0 : ℝ)..1, ∑ j ∈ B ×ˢ B, f j α :=
      intervalIntegral.integral_mono_on zero_le_one hlhs hint (fun α _ => hpt α)
    _ = ∑ j ∈ B ×ˢ B, ∫ α in (0 : ℝ)..1, f j α :=
      intervalIntegral.integral_finsetSum (fun j _ => hf j)
    _ ≤ ∑ _j ∈ B ×ˢ B, 512 * G := Finset.sum_le_sum hOne
    _ = _ := by simp [B, K, G, Finset.card_product, nsmul_eq_mul]; ring

/-- The fixed-frequency circle weight, with the excess controlled by the gcd. -/
theorem liuW_le (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ {H N n₁ n₂ : ℕ}, 1 ≤ H → H ≤ N →
      n₁ ∈ Ioc N (2 * N) → n₂ ∈ Ioc N (2 * N) →
      liuW H n₁ n₂ ≤ C * (N : ℝ) ^ η * (1 + (H : ℝ) * (n₁.gcd n₂ : ℝ) / (N : ℝ)) := by
  obtain ⟨C, hC, hlog⟩ := natLog_sq_le_rpow η hη
  refine ⟨512 * C * (2 : ℝ) ^ η, by positivity, fun {H N n₁ n₂} hH hHN hn₁ hn₂ => ?_⟩
  have hN : 0 < N := hH.trans hHN
  have hHN' : (H : ℝ) + 1 ≤ 2 * (N : ℝ) := by
    have hHNR : (H : ℝ) ≤ N := by exact_mod_cast hHN
    have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hpow : ((H : ℝ) + 1) ^ η ≤ (2 : ℝ) ^ η * (N : ℝ) ^ η := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (Nat.cast_nonneg N)]
    exact Real.rpow_le_rpow (by positivity) hHN' hη.le
  calc
    _ ≤ 512 * ((Nat.log 2 H : ℝ) + 1) ^ 2 *
        (1 + (H : ℝ) * (n₁.gcd n₂ : ℝ) / (N : ℝ)) := liuW_le_log hH hN hn₁ hn₂
    _ ≤ 512 * (C * ((H : ℝ) + 1) ^ η) *
        (1 + (H : ℝ) * (n₁.gcd n₂ : ℝ) / (N : ℝ)) := by
      gcongr
      exact hlog H hH
    _ ≤ 512 * (C * ((2 : ℝ) ^ η * (N : ℝ) ^ η)) *
        (1 + (H : ℝ) * (n₁.gcd n₂ : ℝ) / (N : ℝ)) := by gcongr
    _ = _ := by ring

end

end LegendreFloor.Bilinear

end LiuWeightPointwisePart

section LiuWeightPart

open Finset IwaniecLaborde

namespace LegendreFloor.Bilinear

noncomputable section

private lemma liu_product_mem {N n₁ n₂ : ℕ}
    (hn₁ : n₁ ∈ Ioc N (2 * N)) (hn₂ : n₂ ∈ Ioc N (2 * N)) :
    n₁ * n₂ ∈ Ioc (N ^ 2) (4 * N ^ 2) := by
  obtain ⟨h₁, h₁'⟩ := mem_Ioc.mp hn₁
  obtain ⟨h₂, h₂'⟩ := mem_Ioc.mp hn₂
  refine mem_Ioc.mpr ⟨?_, ?_⟩
  · rw [pow_two]
    exact Nat.mul_lt_mul_of_lt_of_lt h₁ h₂
  · simpa only [pow_two, show (2 * N) * (2 * N) = 4 * (N * N) by ring] using
      Nat.mul_le_mul h₁' h₂'

private lemma sum_product_le {N : ℕ} {D : ℝ} (U : ℕ → ℝ)
    (hU : ∀ q ∈ Ioc (N ^ 2) (4 * N ^ 2), 0 ≤ U q)
    (hD : ∀ q ∈ Ioc (N ^ 2) (4 * N ^ 2), (q.divisors.card : ℝ) ≤ D) :
    (∑ n₁ ∈ Ioc N (2 * N), ∑ n₂ ∈ Ioc N (2 * N), U (n₁ * n₂)) ≤
      D * ∑ q ∈ Ioc (N ^ 2) (4 * N ^ 2), U q := by
  let S := Ioc N (2 * N) ×ˢ Ioc N (2 * N)
  let Q := Ioc (N ^ 2) (4 * N ^ 2)
  let F : ℕ × ℕ → ℕ := fun p => p.1 * p.2
  have hmap (p : ℕ × ℕ) (hp : p ∈ S) : F p ∈ Q :=
    liu_product_mem (mem_product.mp hp).1 (mem_product.mp hp).2
  rw [← Finset.sum_product (f := fun p : ℕ × ℕ => U (F p))]
  rw [← Finset.sum_fiberwise_of_maps_to hmap, Finset.mul_sum]
  refine Finset.sum_le_sum fun q hq => ?_
  have hcard : (S.filter (fun p => F p = q)).card ≤ q.divisors.card := by
    have hsub : S.filter (fun p => F p = q) ⊆ q.divisorsAntidiagonal := fun p hp =>
      Nat.mem_divisorsAntidiagonal.mpr
        ⟨(Finset.mem_filter.mp hp).2, (Nat.zero_lt_of_lt (mem_Ioc.mp hq).1).ne'⟩
    exact (Finset.card_le_card hsub).trans_eq (by rw [← Nat.map_div_right_divisors, Finset.card_map])
  calc
    _ = ((S.filter (fun p => F p = q)).card : ℝ) * U q := by
      calc
        _ = ∑ _p ∈ S.filter (fun p => F p = q), U q :=
          Finset.sum_congr rfl fun p hp => congrArg U (Finset.mem_filter.mp hp).2
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hcard).trans (hD q hq)) (hU q hq)

private lemma card_multiples_le (N d : ℕ) (hd : 0 < d) :
    ((Ioc N (2 * N)).filter fun n => d ∣ n).card ≤ (2 * N) / d := by
  have hmaps (n : ℕ) (hn : n ∈ (Ioc N (2 * N)).filter (fun n => d ∣ n)) :
      n / d ∈ Icc 1 (2 * N / d) := by
    obtain ⟨hn', hdiv⟩ := mem_filter.mp hn
    obtain ⟨hl, hu⟩ := mem_Ioc.mp hn'
    have hnpos : 0 < n := Nat.zero_lt_of_lt hl
    exact mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le hd).mpr (by simp [Nat.le_of_dvd hnpos hdiv]),
      Nat.div_le_div_right hu⟩
  have hinj : Set.InjOn (fun n : ℕ => n / d) (↑((Ioc N (2 * N)).filter fun n => d ∣ n) : Set ℕ) := by
    intro n hn m hm hnm
    have hn' := Nat.mul_div_cancel' (mem_filter.mp hn).2
    have hm' := Nat.mul_div_cancel' (mem_filter.mp hm).2
    change n / d = m / d at hnm
    rw [← hn', ← hm', hnm]
  exact (Finset.card_le_card_of_injOn (fun n : ℕ => n / d) hmaps hinj).trans_eq (by simp)

private lemma sum_gcd_le (N n₁ : ℕ) (hn₁ : 0 < n₁) :
    (∑ n₂ ∈ Ioc N (2 * N), n₁.gcd n₂) ≤ n₁.divisors.card * (2 * N) := by
  classical
  let S := Ioc N (2 * N)
  have hterm (n₂ : ℕ) :
      n₁.gcd n₂ ≤ ∑ d ∈ n₁.divisors, if d ∣ n₂ then d else 0 := by
    have hg : n₁.gcd n₂ ∈ n₁.divisors :=
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, hn₁.ne'⟩
    simpa only [Nat.gcd_dvd_right, ite_true] using
      Finset.single_le_sum (f := fun d => if d ∣ n₂ then d else 0) (fun _ _ => Nat.zero_le _) hg
  calc (∑ n₂ ∈ S, n₁.gcd n₂)
      ≤ ∑ n₂ ∈ S, ∑ d ∈ n₁.divisors, if d ∣ n₂ then d else 0 :=
      Finset.sum_le_sum fun n₂ _ => hterm n₂
    _ = ∑ d ∈ n₁.divisors, ∑ n₂ ∈ S, if d ∣ n₂ then d else 0 := Finset.sum_comm
    _ ≤ ∑ _d ∈ n₁.divisors, (2 * N) := by
      refine Finset.sum_le_sum fun d hd => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      exact (Nat.mul_le_mul_right d (card_multiples_le N d (Nat.pos_of_mem_divisors hd))).trans
        (Nat.div_mul_le_self _ _)
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]

/-- The product regrouping contributes the regular term. The common-divisor
contribution uses the uniform bound on the product weights. -/
theorem liuW_sum_le (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ {H N : ℕ} {E : ℝ} (U : ℕ → ℝ), 1 ≤ H → H ≤ N →
      (∀ q ∈ Ioc (N ^ 2) (4 * N ^ 2), 0 ≤ U q) →
      (∀ q ∈ Ioc (N ^ 2) (4 * N ^ 2), U q ≤ E) →
      (∑ n₁ ∈ Ioc N (2 * N), ∑ n₂ ∈ Ioc N (2 * N), U (n₁ * n₂) * liuW H n₁ n₂) ≤
        C * (N : ℝ) ^ η *
          ((∑ q ∈ Ioc (N ^ 2) (4 * N ^ 2), U q) + (N : ℝ) * (H : ℝ) * E) := by
  obtain ⟨Cw, hCw, hw⟩ := liuW_le (η / 2) (by positivity)
  obtain ⟨Cd, hCd, hd⟩ := tau_le_rpow (η / 4) (by positivity)
  let D := Cd * (2 : ℝ) ^ (η / 2)
  refine ⟨2 * Cw * D, by dsimp [D]; positivity,
    fun {H N E} U hH hHN hU hUE => ?_⟩
  have hN : 0 < N := hH.trans hHN
  have hNR : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hE : 0 ≤ E := by
    have hn : 2 * N ∈ Ioc N (2 * N) := mem_Ioc.mpr ⟨by omega, le_rfl⟩
    have hq := liu_product_mem hn hn
    exact (hU _ hq).trans (hUE _ hq)
  let S := Ioc N (2 * N)
  let Q := Ioc (N ^ 2) (4 * N ^ 2)
  let P := (N : ℝ) ^ (η / 2)
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hD (q : ℕ) (hql : 1 ≤ q) (hqu : q ≤ 4 * N ^ 2) :
      (q.divisors.card : ℝ) ≤ D * P := by
    refine (hd q hql).trans ?_
    have hq' : (q : ℝ) ≤ (2 * (N : ℝ)) ^ (2 : ℝ) := by
      rw [Real.rpow_two]
      have hh : (q : ℝ) ≤ 4 * (N : ℝ) ^ 2 := by exact_mod_cast hqu
      nlinarith only [hh]
    calc Cd * (q : ℝ) ^ (η / 4) ≤ Cd * ((2 * (N : ℝ)) ^ (2 : ℝ)) ^ (η / 4) := by
          gcongr
      _ = D * P := by
        rw [← Real.rpow_mul (by positivity), show (2 : ℝ) * (η / 4) = η / 2 by ring,
          Real.mul_rpow (by norm_num) hNR.le]
        simp only [D, P, mul_assoc]
  have hregular : (∑ n₁ ∈ S, ∑ n₂ ∈ S, U (n₁ * n₂)) ≤ (D * P) * ∑ q ∈ Q, U q :=
    sum_product_le U hU (fun q hq => hD q (Nat.zero_lt_of_lt (mem_Ioc.mp hq).1) (mem_Ioc.mp hq).2)
  have hgcd : (∑ n₁ ∈ S, ∑ n₂ ∈ S, (n₁.gcd n₂ : ℝ)) ≤
        (2 * (N : ℝ) ^ 2) * (D * P) := by
    calc
      _ ≤ ∑ n₁ ∈ S, (D * P) * (2 * (N : ℝ)) := by
        refine Finset.sum_le_sum fun n₁ hn₁ => ?_
        obtain ⟨hn₁l, hn₁u⟩ := mem_Ioc.mp hn₁
        have hn₁pos := Nat.zero_lt_of_lt hn₁l
        have hn₁q : n₁ ≤ 4 * N ^ 2 := by nlinarith
        have hg := sum_gcd_le N n₁ hn₁pos
        calc
          _ ≤ (n₁.divisors.card : ℝ) * (2 * (N : ℝ)) := by exact_mod_cast hg
          _ ≤ _ := mul_le_mul_of_nonneg_right (hD _ hn₁pos hn₁q) (by positivity)
      _ = _ := by
        have hcard : S.card = N := by simp [S, Nat.card_Ioc]; omega
        rw [Finset.sum_const, nsmul_eq_mul, hcard]
        ring
  have hwsum : (∑ n₁ ∈ S, ∑ n₂ ∈ S, U (n₁ * n₂) * liuW H n₁ n₂) ≤
      Cw * P * ((∑ n₁ ∈ S, ∑ n₂ ∈ S, U (n₁ * n₂)) +
        ((H : ℝ) * E / (N : ℝ)) * ∑ n₁ ∈ S, ∑ n₂ ∈ S, (n₁.gcd n₂ : ℝ)) := by
    calc
      _ ≤ ∑ n₁ ∈ S, ∑ n₂ ∈ S, Cw * P * (U (n₁ * n₂) +
          ((H : ℝ) * E / (N : ℝ)) * (n₁.gcd n₂ : ℝ)) := by
        refine Finset.sum_le_sum fun n₁ hn₁ => Finset.sum_le_sum fun n₂ hn₂ => ?_
        have hq := liu_product_mem hn₁ hn₂
        have hup : U (n₁ * n₂) * ((H : ℝ) * (n₁.gcd n₂ : ℝ) / (N : ℝ)) ≤
            E * ((H : ℝ) * (n₁.gcd n₂ : ℝ) / (N : ℝ)) :=
          mul_le_mul_of_nonneg_right (hUE _ hq) (by positivity)
        calc
          _ ≤ U (n₁ * n₂) * (Cw * P *
              (1 + (H : ℝ) * (n₁.gcd n₂ : ℝ) / (N : ℝ))) :=
            mul_le_mul_of_nonneg_left (hw hH hHN hn₁ hn₂) (hU _ hq)
          _ = Cw * P * (U (n₁ * n₂) +
              U (n₁ * n₂) * ((H : ℝ) * (n₁.gcd n₂ : ℝ) / (N : ℝ))) := by ring
          _ ≤ Cw * P * (U (n₁ * n₂) +
              E * ((H : ℝ) * (n₁.gcd n₂ : ℝ) / (N : ℝ))) :=
            mul_le_mul_of_nonneg_left (add_le_add_right hup _) (mul_nonneg hCw.le hP)
          _ = _ := by ring
      _ = _ := by simp_rw [mul_assoc, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  have hgcd' : ((H : ℝ) * E / (N : ℝ)) * (2 * (N : ℝ) ^ 2 * (D * P)) =
      2 * (D * P) * ((N : ℝ) * (H : ℝ) * E) := by field_simp
  have hPpow : P * P = (N : ℝ) ^ η := by
    dsimp only [P]
    rw [← Real.rpow_add hNR, add_halves]
  have hsum0 : 0 ≤ ∑ q ∈ Q, U q := Finset.sum_nonneg hU
  calc
    _ ≤ Cw * P * (((D * P) * ∑ q ∈ Q, U q) +
        ((H : ℝ) * E / (N : ℝ)) * (2 * (N : ℝ) ^ 2 * (D * P))) :=
      hwsum.trans (mul_le_mul_of_nonneg_left
        (add_le_add hregular (mul_le_mul_of_nonneg_left hgcd (by positivity))) (by positivity))
    _ = Cw * D * (N : ℝ) ^ η * ((∑ q ∈ Q, U q) + 2 * ((N : ℝ) * (H : ℝ) * E)) := by
      rw [hgcd', ← hPpow]
      ring
    _ ≤ _ := by
      have h : (∑ q ∈ Q, U q) + 2 * ((N : ℝ) * (H : ℝ) * E) ≤
          2 * ((∑ q ∈ Q, U q) + (N : ℝ) * (H : ℝ) * E) := by linarith only [hsum0]
      convert mul_le_mul_of_nonneg_left h (by dsimp [D]; positivity :
        0 ≤ Cw * D * (N : ℝ) ^ η) using 1; ring

end

end LegendreFloor.Bilinear

end LiuWeightPart

section LiuPrefixMajorantPart

open Finset IwaniecLaborde

namespace LegendreFloor.Bilinear

noncomputable section

/-- For a fixed dyadic block, a single majorant for all twists and endpoints
retains both the uniform estimate and the estimate summed over products. -/
lemma liu_block_majorant {η C x ξ μ ν : ℝ} {M N K : ℕ}
    (h : LiuBlockBound η C) (s : LiuSetup x ξ μ ν η M N)
    (hK : 1 ≤ K) (hKx : (K : ℝ) ≤ x ^ (liuKExp μ ν η)) :
    ∃ F : ℕ → ℝ, (∀ q ∈ Ioc (N ^ 2) (4 * N ^ 2), 0 ≤ F q) ∧
      (∀ q ∈ Ioc (N ^ 2) (4 * N ^ 2), F q ≤ C * x ^ (μ - 80 * η)) ∧
      (∑ q ∈ Ioc (N ^ 2) (4 * N ^ 2), F q) ≤ 2 * C * (N : ℝ) ^ 2 * x ^ (2 * μ - 1 / 2 - 80 * η) ∧
      (∀ q ∈ Ioc (N ^ 2) (4 * N ^ 2), ∀ J ≤ 2 * K, ∀ α : ℝ,
        ‖∑ k ∈ Ioc K J, eC (-α * (k : ℝ)) *
          phiSumBR (phiOrderBR (1 / 10)) (M : ℝ) ((k : ℝ) * ξ / (q : ℝ))‖ ≤ F q) := by
  classical
  let Q := Ioc (N ^ 2) (4 * N ^ 2)
  let f (q J : ℕ) (α : ℝ) :=
    ‖∑ k ∈ Ioc K J, eC (-α * (k : ℝ)) *
      phiSumBR (phiOrderBR (1 / 10)) (M : ℝ) ((k : ℝ) * ξ / (q : ℝ))‖
  let A (q : ℕ) : Set ℝ := {z | ∃ (J : ℕ) (α : ℝ), J ≤ 2 * K ∧ z = f q J α}
  let F (q : ℕ) := sSup (A q)
  have hMem (q J : ℕ) (hJ : J ≤ 2 * K) (α : ℝ) : f q J α ∈ A q :=
    ⟨J, α, hJ, rfl⟩
  have hne (q : ℕ) : (A q).Nonempty := ⟨f q 0 0, hMem q 0 (Nat.zero_le _) 0⟩
  have hbound (q : ℕ) (hq : q ∈ Q) (z : ℝ) (hz : z ∈ A q) : z ≤ C * x ^ (μ - 80 * η) := by
    obtain ⟨J, α, hJ, rfl⟩ := hz
    exact (h s hK hKx (fun _ => α) (fun _ => J) (fun _ => hJ)).1 q hq
  have hmaj (q : ℕ) (hq : q ∈ Q) (J : ℕ) (hJ : J ≤ 2 * K) (α : ℝ) :
      f q J α ≤ F q :=
    le_csSup ⟨_, hbound q hq⟩ (hMem q J hJ α)
  have hwitness (q : ℕ) :
      ∃ (J : ℕ) (α : ℝ), J ≤ 2 * K ∧ (q ∈ Q → F q ≤ 2 * f q J α) := by
    by_cases hq : q ∈ Q
    · by_cases hpos : 0 < F q
      · obtain ⟨z, hz, hgt⟩ := exists_lt_of_lt_csSup (hne q)
          (show F q / 2 < F q by linarith only [hpos])
        obtain ⟨J, α, hJ, rfl⟩ := hz
        exact ⟨J, α, hJ, fun _ => by linarith only [hgt]⟩
      · refine ⟨0, 0, Nat.zero_le _, fun _ => ?_⟩
        exact (le_of_not_gt hpos).trans (mul_nonneg (by norm_num) (norm_nonneg _))
    · exact ⟨0, 0, Nat.zero_le _, fun hq' => (hq hq').elim⟩
  choose J α hJ hF using hwitness
  obtain ⟨_, hsum⟩ := h s hK hKx α J hJ
  refine ⟨F, fun q hq => (norm_nonneg _).trans (hmaj q hq 0 (Nat.zero_le _) 0),
    fun q hq => csSup_le (hne q) (hbound q hq), ?_, hmaj⟩
  calc
    _ ≤ ∑ q ∈ Q, 2 * f q (J q) (α q) := Finset.sum_le_sum hF
    _ = 2 * ∑ q ∈ Q, f q (J q) (α q) := (Finset.mul_sum ..).symm
    _ ≤ 2 * (C * (N : ℝ) ^ 2 * x ^ (2 * μ - 1 / 2 - 80 * η)) :=
      mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ = _ := by ring

end

end LegendreFloor.Bilinear

end LiuPrefixMajorantPart

section LiuPrefixSingletonPart

open Finset IwaniecLaborde

namespace LegendreFloor.Bilinear

noncomputable section

/-- The first frequency in the dyadic decomposition is covered by the
community (B)-process estimate (Iwaniec–Laborde, Lemma 3). -/
lemma liu_prefix_singleton :
    ∃ C : ℝ, 0 < C ∧ ∀ {x ξ μ ν η : ℝ} {M N q : ℕ},
      LiuSetup x ξ μ ν η M N → q ∈ Ioc (N ^ 2) (4 * N ^ 2) →
      ‖phiSumBR (phiOrderBR (1 / 10)) (M : ℝ) (ξ / (q : ℝ))‖ ≤
        C * x ^ (2 * μ - 1 / 2 - 80 * η) := by
  obtain ⟨C, hC, hTriv⟩ := lemma3_trivial_bound (1 / 10) (by norm_num)
  refine ⟨2 * C, by positivity, fun {x ξ μ ν η M N q} s hq => ?_⟩
  obtain ⟨hq₁, _, hqN⟩ := s.q_bounds hq
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr hq₁
  let t := ξ / (q : ℝ)
  let T := (2 / 3 : ℝ) * t
  have hξ := s.ξp
  have ht : 0 < t := div_pos hξ hqpos
  have hT : (M : ℝ) ^ ((11 : ℝ) / 10) ≤ T := s.coarse.2.trans (by dsimp [T, t]; gcongr)
  have hTr := hTriv (M : ℝ) T t (by exact_mod_cast s.hM)
    (by simpa only [show (1 : ℝ) + 1 / 10 = 11 / 10 by norm_num] using hT)
    (by dsimp [T]; linarith only [ht]) (by dsimp [T]; linarith only [ht])
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by have := s.hM; omega)
  have hTlo : (1 : ℝ) ≤ T / (M : ℝ) := by
    rw [one_le_div s.mp]
    have hM' : (M : ℝ) ≤ (M : ℝ) ^ ((11 : ℝ) / 10) := by
      simpa only [Real.rpow_one] using
        (Real.rpow_le_rpow_of_exponent_le hMr (show (1 : ℝ) ≤ 11 / 10 by norm_num))
    exact hM'.trans hT
  have hTM : T / (M : ℝ) ≤ x ^ (1 - μ - 2 * ν) := by
    calc
      _ ≤ t / (M : ℝ) := by dsimp only [T]; gcongr; linarith only [ht]
      _ = ξ / ((q : ℝ) * (M : ℝ)) := by dsimp only [t]; ring
      _ ≤ _ := (s.freq hq (show 1 ≤ (1 : ℕ) by rfl)).2.1
  have hInv : 1 / (M : ℝ) ≤ Real.sqrt (T / (M : ℝ)) :=
    ((div_le_one s.mp).mpr hMr).trans (by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hTlo)
  have hSqrt : Real.sqrt (x ^ (1 - μ - 2 * ν)) ≤ x ^ (2 * μ - 1 / 2 - 80 * η) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul s.xp.le]
    exact Real.rpow_le_rpow_of_exponent_le s.x1 (by linarith only [s.hl, s.hν, s.hη])
  calc
    _ ≤ C * (Real.sqrt (T / (M : ℝ)) + 1 / (M : ℝ)) := hTr
    _ ≤ C * (2 * Real.sqrt (T / (M : ℝ))) := by gcongr; linarith only [hInv]
    _ ≤ C * (2 * x ^ (2 * μ - 1 / 2 - 80 * η)) := by
      gcongr
      exact (Real.sqrt_le_sqrt hTM).trans hSqrt
    _ = _ := by ring

end

end LegendreFloor.Bilinear

end LiuPrefixSingletonPart

section LiuPrefixPart

open Finset IwaniecLaborde

namespace LegendreFloor.Bilinear

noncomputable section

/-- Sum the dyadic majorants to control every initial sum over positive frequencies.
The singleton and dyadic decomposition follow the arrangement in `BilinearU`. -/
theorem liu_prefix (η : ℝ) (hη : 0 < η) (h : ∃ C : ℝ, 0 < C ∧ LiuBlockBound η C) :
    ∃ C : ℝ, 0 < C ∧ LiuPrefixBound η C := by
  obtain ⟨Cb, hCb, hblock⟩ := h
  obtain ⟨Ct, hCt, hsingle⟩ := liu_prefix_singleton
  obtain ⟨Cl, hCl, hlog⟩ := natLog_sq_le_rpow η hη
  let C := 3 * Ct + 2 * Cb * Cl
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, fun {x ξ μ ν M N K} s hKx => ?_⟩
  have hx : 0 < x := s.xp
  by_cases hK0 : K = 0
  · refine ⟨fun _ => 0, fun _ _ => le_rfl, fun _ _ => by positivity, ?_, ?_⟩
    · rw [Finset.sum_const_zero]
      positivity
    · intro q hq J hJ α
      have hJ0 : J = 0 := by omega
      simp [hJ0]
  have hK : 0 < K := Nat.pos_iff_ne_zero.mpr hK0
  let Q := Ioc (N ^ 2) (4 * N ^ 2)
  let R := Finset.range (Nat.log 2 K + 1)
  let A := Ct * x ^ (2 * μ - 1 / 2 - 80 * η)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hQcard : Q.card = 3 * N ^ 2 := by dsimp only [Q]; rw [Nat.card_Ioc]; omega
  have hRcard : (R.card : ℝ) ≤ Cl * x ^ (2 * η) := by
    have h1 : (1 : ℝ) ≤ (Nat.log 2 K : ℝ) + 1 := by
      linarith only [Nat.cast_nonneg (α := ℝ) (Nat.log 2 K)]
    have hK₁ : (K : ℝ) + 1 ≤ x ^ (2 : ℝ) := by
      rw [Real.rpow_two]
      nlinarith only [s.hx, s.kp hKx, mul_nonneg (sub_nonneg.mpr s.hx) hx.le]
    calc
      _ = (Nat.log 2 K : ℝ) + 1 := by simp [R]
      _ ≤ ((Nat.log 2 K : ℝ) + 1) ^ 2 := by nlinarith only [h1, sq_nonneg (Nat.log 2 K : ℝ)]
      _ ≤ Cl * ((K : ℝ) + 1) ^ η := hlog K hK
      _ ≤ Cl * (x ^ (2 : ℝ)) ^ η := by gcongr
      _ = _ := by rw [← Real.rpow_mul hx.le]
  let F (q k : ℕ) (α : ℝ) := eC (-α * (k : ℝ)) *
    phiSumBR (phiOrderBR (1 / 10)) (M : ℝ) ((k : ℝ) * ξ / (q : ℝ))
  have hV (j : ℕ) : ∃ V : ℕ → ℝ, j ∈ R →
      (∀ q ∈ Q, 0 ≤ V q) ∧
      (∀ q ∈ Q, V q ≤ Cb * x ^ (μ - 80 * η)) ∧
      (∑ q ∈ Q, V q) ≤ 2 * Cb * (N : ℝ) ^ 2 * x ^ (2 * μ - 1 / 2 - 80 * η) ∧
      (∀ q ∈ Q, ∀ J ≤ 2 * 2 ^ j, ∀ α : ℝ,
        ‖∑ k ∈ Ioc (2 ^ j) J, F q k α‖ ≤ V q) := by
    by_cases hj : j ∈ R
    · have hjK : j ≤ Nat.log 2 K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hpow : 2 ^ j ≤ K := (Nat.pow_le_pow_right (by decide : 0 < 2) hjK).trans
        (Nat.pow_log_le_self 2 hK0)
      have hpowR : ((2 ^ j : ℕ) : ℝ) ≤ x ^ (liuKExp μ ν η) := (Nat.cast_le.mpr hpow).trans hKx
      obtain ⟨V, hV⟩ := liu_block_majorant hblock s (Nat.one_le_pow j 2 (by decide)) hpowR
      exact ⟨V, fun _ => hV⟩
    · exact ⟨fun _ => 0, fun hj' => (hj hj').elim⟩
  choose V hV using hV
  let U (q : ℕ) := A + ∑ j ∈ R, V j q
  have hAvg80 : x ^ (2 * μ - 1 / 2 - 80 * η) ≤ x ^ (2 * μ - 1 / 2 - 60 * η) :=
    Real.rpow_le_rpow_of_exponent_le s.x1 (by linarith only [hη])
  have hPt80 : x ^ (2 * μ - 1 / 2 - 80 * η) ≤ x ^ (μ - 60 * η) :=
    Real.rpow_le_rpow_of_exponent_le s.x1 (by linarith only [s.hμ, hη])
  have hPtLog : x ^ (2 * η) * x ^ (μ - 80 * η) ≤ x ^ (μ - 60 * η) := by
    rw [← Real.rpow_add hx]
    exact Real.rpow_le_rpow_of_exponent_le s.x1 (by linarith only [hη])
  have hAvgLog : x ^ (2 * η) * x ^ (2 * μ - 1 / 2 - 80 * η) ≤ x ^ (2 * μ - 1 / 2 - 60 * η) := by
    rw [← Real.rpow_add hx]
    exact Real.rpow_le_rpow_of_exponent_le s.x1 (by linarith only [hη])
  refine ⟨U, fun q hq => add_nonneg hA (Finset.sum_nonneg fun j hj => (hV j hj).1 q hq), ?_, ?_, ?_⟩
  · intro q hq
    calc
      _ ≤ A + ∑ _j ∈ R, Cb * x ^ (μ - 80 * η) :=
        by exact add_le_add_right (Finset.sum_le_sum fun j hj => (hV j hj).2.1 q hq) A
      _ = A + (R.card : ℝ) * (Cb * x ^ (μ - 80 * η)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ A + (Cl * x ^ (2 * η)) * (Cb * x ^ (μ - 80 * η)) := by gcongr
      _ = Ct * x ^ (2 * μ - 1 / 2 - 80 * η) +
          Cb * Cl * (x ^ (2 * η) * x ^ (μ - 80 * η)) := by dsimp only [A]; ring
      _ ≤ Ct * x ^ (μ - 60 * η) + Cb * Cl * x ^ (μ - 60 * η) := by gcongr
      _ ≤ _ := by
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right
          (by dsimp only [C]; linarith only [hCt, mul_nonneg hCb.le hCl.le]) (by positivity)
  · calc
      _ = (Q.card : ℝ) * A + ∑ j ∈ R, ∑ q ∈ Q, V j q := by
        simp only [U, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        rw [Finset.sum_comm]
      _ ≤ (Q.card : ℝ) * A + ∑ _j ∈ R, 2 * Cb * (N : ℝ) ^ 2 * x ^ (2 * μ - 1 / 2 - 80 * η) :=
        by exact add_le_add_right (Finset.sum_le_sum fun j hj => (hV j hj).2.2.1) _
      _ = (Q.card : ℝ) * A + (R.card : ℝ) * (2 * Cb * (N : ℝ) ^ 2 * x ^ (2 * μ - 1 / 2 - 80 * η)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Q.card : ℝ) * A + (Cl * x ^ (2 * η)) * (2 * Cb * (N : ℝ) ^ 2 * x ^ (2 * μ - 1 / 2 - 80 * η)) := by
        gcongr
      _ = 3 * Ct * (N : ℝ) ^ 2 * x ^ (2 * μ - 1 / 2 - 80 * η) +
          2 * Cb * Cl * (N : ℝ) ^ 2 * (x ^ (2 * η) * x ^ (2 * μ - 1 / 2 - 80 * η)) := by
        rw [hQcard]
        push_cast
        dsimp only [A]
        ring
      _ ≤ 3 * Ct * (N : ℝ) ^ 2 * x ^ (2 * μ - 1 / 2 - 60 * η) +
          2 * Cb * Cl * (N : ℝ) ^ 2 * x ^ (2 * μ - 1 / 2 - 60 * η) := by gcongr
      _ = _ := by dsimp only [C]; ring
  · intro q hq J hJ α
    by_cases hJ0 : J = 0
    · rw [hJ0]
      simpa using add_nonneg hA (Finset.sum_nonneg (s := R) fun j hj => (hV j hj).1 q hq)
    · have hsplit : Icc 1 J = insert 1 (Icc 2 J) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      change ‖∑ k ∈ Icc 1 J, F q k α‖ ≤ U q
      rw [hsplit, Finset.sum_insert (by simp)]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · dsimp only [F, A]
        rw [norm_mul, norm_eC, one_mul, Nat.cast_one, one_mul]
        exact hsingle s hq
      · rw [sum_Icc_two_eq_sum_dyadic]
        have hsub : Finset.range (Nat.log 2 J + 1) ⊆ R :=
          Finset.range_mono (Nat.succ_le_succ (Nat.log_mono_right hJ))
        calc
          _ ≤ ∑ j ∈ Finset.range (Nat.log 2 J + 1),
              ‖∑ k ∈ Ioc (2 ^ j) (min (2 * 2 ^ j) J), F q k α‖ := norm_sum_le _ _
          _ ≤ ∑ j ∈ Finset.range (Nat.log 2 J + 1), V j q :=
            Finset.sum_le_sum fun j hj => (hV j (hsub hj)).2.2.2 q hq _ (min_le_left _ _) α
          _ ≤ ∑ j ∈ R, V j q :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun j hj _ => (hV j hj).1 q hq

end

end LegendreFloor.Bilinear

end LiuPrefixPart
