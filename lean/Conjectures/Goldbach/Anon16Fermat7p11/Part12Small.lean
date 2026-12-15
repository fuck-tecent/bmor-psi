import Conjectures.Goldbach.Anon16Fermat5p43.Bounds
import Conjectures.Goldbach.Anon16Fermat7p11.Part7QIdeal

/- Specialize the unconditional character argument of quietsmile (77218fb19), Anon16Fermat5p43
Arch and Bounds to the three degree 33 fields. The prime relation
criterion is from Anon16Fermat5p29.Part1Parity. -/
noncomputable section
namespace F711.Short
open NumberField InfinitePlace Complex Fermat529.HalfPlane Fermat543.Bounds
open scoped Real Classical
variable {K : Type} [Field K] [NumberField K]

lemma arch33 (hd : Module.finrank ℚ K = 33) :
    commonArch K (11/10) ≤ Real.log |(discr K:ℝ)| / 2 - 31.9 := by
  have ht (w : InfinitePlace K) : archTerm w (11/10) ≤ -(w.mult : ℝ) := by
    unfold archTerm
    split
    · next h =>
      rw [h.mult_eq_one, Nat.cast_one]
      have hc : 2.719 * ((11/10/2:ℝ)+1) / π ≤ 1.4 :=
        (div_le_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_gt_d20])
      linarith [psi_shift (by norm_num : (0:ℝ) < 11/10/2),
        log_est (by norm_num : 0 < (11/10/2:ℝ)+1) Real.pi_pos]
    · next h =>
      rw [(not_isReal_iff_isComplex.mp h).mult_eq_two,Nat.cast_ofNat]
      have hc : 2.719 * ((11/10:ℝ)+1) / (2*π) ≤ 10/11 :=
        (div_le_iff₀ (by positivity : 0 < 2*π)).mpr (by linarith [Real.pi_gt_d20])
      linarith [psi_shift (by norm_num : (0:ℝ) < 11/10),
        log_est (by norm_num : 0 < (11/10:ℝ)+1) (by positivity : 0 < 2*π)]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun v _ => ht v)
  rw [Finset.sum_neg_distrib,← Nat.cast_sum, sum_mult_eq,hd] at hs
  unfold commonArch
  linarith

open NumberField Ideal IsDedekindDomain Fermat529.Certificate
open Fermat529.HalfPlane Complex
open OAI.NumberTheory.Transcendence.Arith
open scoped Real Topology Classical nonZeroDivisors

set_option maxHeartbeats 1000000 in
theorem detects33 {n : ℕ} (hn : 0 < n) (d : ℝ) (hd : Module.finrank ℚ K = 33)
    (hb : Real.log |(discr K : ℝ)| ≤ d)
    (hs : 132 / 16900 * (130 + 3/5*(d-53))^2 < Real.sqrt n)
    (χ : ClassGroup (𝓞 K) →* ℂˣ) (hχ₀ : χ ≠ 1) (hq : ∀ x, χ (x^2) = 1) :
    ∃ I : (Ideal (𝓞 K))⁰, absNorm (I:Ideal (𝓞 K)) ≤ n ∧ χ (ClassGroup.mk0 I) ≠ 1 := by
  by_contra! hχ
  have hc : ∀ ψ : CFT.Hecke K, (∀ v, ψ.Unramified v) → (∀ w, ψ.parityBit w = 0) →
      ψ⁻¹ = ψ → CompletionData ψ := by
    intro ψ hu hp hi
    obtain ⟨H,hd,hs,⟨C,_,hC⟩,he⟩ := completed_exists ψ hu hp hi
    exact ⟨H,hd,hs,⟨C,0,fun z _ => hC z⟩,he⟩
  obtain ⟨F,hf,he⟩ := compare_one hc 1 (by simp)
  obtain ⟨G,hg,he'⟩ := compare_one hc χ hq
  have hh (x : ℝ) (hx : 11/10 ≤ x) :
      ∃ u v : ℝ, F x = ↑(commonArch K x + 1 / (x-1) - u) ∧
        G x = ↑(commonArch K x - v) ∧
        HasSum (fun i : Powers K => term i x) u ∧
        HasSum (fun i : Powers K => sign χ i * term i x) v := by
    refine ⟨_,_,?_,?_,(summable_term hx).hasSum,(summable_twisted χ hx).hasSum⟩
    · simpa [sign] using he x hx
    · simpa only [ite_eq_right hχ₀,add_zero] using he' x hx
  obtain ⟨u,v,hu,hv,hu',hv'⟩ := hh (11/10) le_rfl
  rw [Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_ofNat] at hu hv
  apply poleN hn hf hg hu hv
  · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ 2)
      (by norm_num : (0:ℝ) ≤ 132/16900)) hs
    · have hp := (hf (11/10) (by norm_num)).2
      have hp' := (hg (11/10) (by norm_num)).2
      rw [hu,ofReal_re] at hp
      rw [hv,ofReal_re] at hp'
      linarith
    · linarith [arch33 hd,initial_bound hu' hv']
  obtain ⟨u₂,v₂,hu₂,hv₂,hu₂',hv₂'⟩ := hh 2 (by norm_num)
  refine ⟨Real.exp (Real.log n * 2) *
    ‖F (↑(2:ℝ)) - G (↑(2:ℝ)) - 1 / ((↑(2:ℝ):ℂ)-1)‖, fun x hx => ?_⟩
  obtain ⟨uₓ,vₓ,huₓ,hvₓ,huₓ',hvₓ'⟩ := hh x (by linarith)
  exact hasSum_le (fun i => term_boundN hn hχ i hx)
    ((difference huₓ hvₓ huₓ' hvₓ').mul_left _) ((difference hu₂ hv₂ hu₂' hv₂').mul_left _)

theorem least33 {n : ℕ} (hn : 0 < n) (d : ℝ) (hd : Module.finrank ℚ K = 33)
    (hb : Real.log |(discr K : ℝ)| ≤ d)
    (hs : 132 / 16900 * (130 + 3/5*(d-53))^2 < Real.sqrt n)
    {P : (Ideal (𝓞 K))⁰} (h : Obstruction P) :
    absNorm (P : Ideal (𝓞 K)) ≤ n := by
  obtain ⟨χ,hχ,hq⟩ := separate h.bad
  obtain ⟨I,hI,hne⟩ := detects33 hn d hd hb hs χ (by rintro rfl; exact hχ rfl) hq
  by_contra! hp
  obtain ⟨x,hx⟩ := (isSquare_iff_exists_sq _).mp (h.least I (hI.trans_lt hp))
  exact hne (hx.symm ▸ hq x)


def Rows (E : Type) [Field E] [NumberField E] (n b : ℕ) : Prop :=
  ∀ P : (Ideal (𝓞 E))⁰, Prime P.val → (b : 𝓞 E) ∉ P.val →
    Ideal.absNorm P.val ≤ n → Relation P

theorem class_one {n b k : ℕ} (hd : Module.finrank ℚ K = 33)
    (hb : (discr K).natAbs ≤ k) {d : ℕ} (hlog : (k : ℝ) ≤ (2718/1000:ℝ)^d)
    (hs : (132 / 16900 * (130 + 3/5*((d : ℝ)-53))^2)^2 < n)
    (bad : ∀ P : (Ideal (𝓞 K))⁰, P.val.IsPrime → (b:𝓞 K) ∈ P.val →
      (QuotientGroup.mk (s := (powMonoidHom (α := ClassGroup (𝓞 K)) 2).range)
        (ClassGroup.mk0 P)) = 1)
    (rows : Rows K n b) : Nat.card (D0.ClTwo K) = 1 := by
  have hlog' : Real.log |(discr K : ℝ)| ≤ d := by
    apply (Real.log_le_iff_le_exp (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K)))).mpr
    rw [← Int.cast_abs,← Int.natCast_natAbs]
    refine (Nat.cast_le.mpr hb).trans (hlog.trans ?_)
    rw [← mul_one (d:ℝ),Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
  have hn : 0 < n := Nat.cast_pos (α := ℝ) |>.mp ((sq_nonneg _).trans_lt hs)
  have ht : 132 / 16900 * (130 + 3/5*((d : ℝ)-53))^2 < Real.sqrt n :=
    (Real.lt_sqrt (by positivity)).mpr hs
  suffices all : ∀ x : D0.ClTwo K, x.val = 1 by
    exact Nat.card_eq_one_iff_unique.mpr ⟨⟨fun x y => Subtype.ext ((all x).trans (all y).symm)⟩,⟨⟨1,one_pow _⟩⟩⟩
  intro x
  exact noTwo (fun P h => least33 hn d hd hlog' ht h) (fun P hp hN => by
    by_cases h : (b:𝓞 K) ∈ P.val
    · apply Or.inl
      obtain ⟨a,ha⟩ := (D0.trivial_iff _).mp (bad P (Ideal.isPrime_of_prime hp) h)
      exact (isSquare_iff_exists_sq _).mpr ⟨a,ha.symm⟩
    exact rows P hp h hN) x.val x.prop

end F711.Short
end
