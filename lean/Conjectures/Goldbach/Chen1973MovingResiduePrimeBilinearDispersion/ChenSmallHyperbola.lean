import Mathlib
open Finset
open scoped Classical
namespace ChenMoving

noncomputable def hyperPrime (X t L U : ℕ) {r : ℕ} (ψ : DirichletCharacter ℂ r) : ℂ :=
  ∑ p ∈ (Ioc L U).filter (fun p => p.Prime ∧ p.Coprime t ∧ p.Coprime X), ψ (p : ZMod r)

noncomputable def hyperCoefficient (X t L U K r : ℕ)
    (g : DirichletCharacter ℂ r → ℕ → ℂ) (ψ : DirichletCharacter ℂ r) : ℂ :=
  ∑ m ∈ Icc 1 K, g ψ m * hyperPrime X t L (min U ((X-1)/m)) ψ

noncomputable def smallPairMass (X t L U K r : ℕ) (g : DirichletCharacter ℂ r → ℕ → ℂ) : ℝ :=
  (∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter (fun ψ => ψ.IsPrimitive ∧ ψ ≠ 1),
    ‖hyperCoefficient X t L U K r g ψ‖) / (r.totient:ℝ)

theorem small_hyperbola_from_prime {X t L U K R:ℕ} (G : (r:ℕ)→DirichletCharacter ℂ r→ℕ→ℂ)
    (hb:∀ r ψ m,m∈Icc 1 K → ‖G r ψ m‖≤1)
    (E : ℕ→ℝ) (hE:∀r,0≤E r) {Z:ℝ} (hZ:0≤Z)
    (hprime:∀ r∈Icc 1 R,∀ (ψ:DirichletCharacter ℂ r),ψ.IsPrimitive → ψ≠1 →
      ∀ v:ℕ, v≤U → ‖hyperPrime X t L v ψ‖ ≤ 2*(r.totient:ℝ)*E r+Z) :
    ∑ r∈Icc 1 R,smallPairMass X t L U K r (G r)
      ≤ (K:ℝ)*(2*(R:ℝ)*(∑r∈Icc 1 R,E r)+(R:ℝ)*Z) := by
  classical
  have bound (r:ℕ) (hr:r∈Icc 1 R) :
      smallPairMass X t L U K r (G r) ≤ (K:ℝ)*(2*(R:ℝ)*E r+Z) := by
    have hr1:1≤r := (mem_Icc.mp hr).1
    have hφ : 0<(r.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hr1
    let T:=(univ:Finset (DirichletCharacter ℂ r)).filter (fun ψ=> ψ.IsPrimitive ∧ ψ≠1)
    have ht : (T.card:ℝ)≤r.totient := by
      have hc : T.card ≤ Fintype.card (DirichletCharacter ℂ r) := Finset.card_filter_le _ _
      have hn : Nat.card (DirichletCharacter ℂ r) = r.totient := by
        let : NeZero r := ⟨by omega⟩
        exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ r
      have hh : Fintype.card (DirichletCharacter ℂ r) = r.totient := by
        rwa [Nat.card_eq_fintype_card] at hn
      exact_mod_cast hc.trans_eq hh
    let B:=2*(r.totient:ℝ)*E r+Z
    have hB:0≤B := by dsimp only [B];positivity [hE r]
    have pair (ψ:DirichletCharacter ℂ r) (hψ:ψ∈T):
        ‖hyperCoefficient X t L U K r (G r) ψ‖ ≤ (K:ℝ)*B := by
      have hh:ψ.IsPrimitive ∧ ψ≠1 := (mem_filter.mp hψ).2
      apply (norm_sum_le _ _).trans
      calc
        _ ≤ ∑ _m∈Icc 1 K,B := by
          apply sum_le_sum;intro m hm;rw [norm_mul]
          simpa only [one_mul] using mul_le_mul (hb r ψ m hm) (hprime r hr ψ hh.1 hh.2 _ (min_le_left ..)) (norm_nonneg _) zero_le_one
        _ = _ := by simp
    unfold smallPairMass
    apply (div_le_iff₀ hφ).mpr
    change (∑ψ∈T,_)≤_
    calc
      _ ≤ ∑ _ψ∈T,(K:ℝ)*B := sum_le_sum pair
      _ = (T.card:ℝ)*((K:ℝ)*B) := by simp
      _ ≤ (r.totient:ℝ)*((K:ℝ)*B) := mul_le_mul_of_nonneg_right ht (by positivity)
      _ ≤ _ := by
        have hrφ:(r.totient:ℝ)≤R := by exact_mod_cast (Nat.totient_le r).trans (mem_Icc.mp hr).2
        have hh: B≤2*(R:ℝ)*E r+Z := by dsimp [B];gcongr;exact hE r
        nlinarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg K)) hφ.le]
  apply (sum_le_sum bound).trans_eq
  simp only [←mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Icc]
  simp

end ChenMoving
