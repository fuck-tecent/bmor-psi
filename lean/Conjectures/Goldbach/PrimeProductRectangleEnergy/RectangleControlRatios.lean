import Conjectures.Goldbach.PrimeProductRectangleEnergy.RectangleControlBlocks

namespace RectangleControlRatios
open Finset

def ratioMoment (p : ℕ) [Fact p.Prime] (F : Finset (ZMod p)) : ℕ :=
  ∑ c : ZMod p, (F.filter (fun x => c*x∈F)).card^3

theorem ratio_fiber (p : ℕ) [Fact p.Prime] (F : Finset (ZMod p))
    (hF : ∀ x∈F,x≠0) (c : ZMod p) :
    (F.filter (fun x => c*x∈F)).card =
      RectangleControlModular.prodWeight p F (F.image fun x => x⁻¹) c := by
  unfold RectangleControlModular.prodWeight
  apply Finset.card_bij (fun x _ => (c*x,x⁻¹))
  · intro x hx
    obtain ⟨hm,hc⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨hc,Finset.mem_image.mpr ⟨x,hm,rfl⟩⟩,?_⟩
    change c*x*x⁻¹=c
    rw [mul_assoc,mul_inv_cancel₀ (hF x hm),mul_one]
  · intro x _ y _ h
    have hh := congrArg (fun z : ZMod p × ZMod p => z.2) h
    exact inv_injective hh
  · intro z hz
    obtain ⟨hp,he⟩ := Finset.mem_filter.mp hz
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hp
    obtain ⟨x,hx,hb⟩ := Finset.mem_image.mp hb
    have hc : c*x=z.1 := by
      change z.1*z.2=c at he
      rw [←he,←hb,mul_assoc,inv_mul_cancel₀ (hF x hx),mul_one]
    exact ⟨x,Finset.mem_filter.mpr ⟨hx,hc.symm ▸ ha⟩,Prod.ext hc hb⟩

theorem ratio_eq (p : ℕ) [Fact p.Prime] (F : Finset (ZMod p)) (hF : ∀ x∈F,x≠0) :
    ratioMoment p F = RectangleControlModular.moment p F (F.image fun x => x⁻¹) := by
  unfold ratioMoment RectangleControlModular.moment
  apply Finset.sum_congr rfl
  intro c _
  rw [ratio_fiber p F hF c]


theorem block_budgets {K M j : ℕ} (hK : 0 < K) (X : Finset ℤ) (hX : X.card ≤ M)
    (hw : ∀ x∈X,∀ y∈X,y-x < (K:ℤ)) (hP : RectangleControlBlocks.Profile K M j X) :
    let T : ℝ := max (M:ℝ) ((2:ℝ)^j)
    (∀ U S : Finset ℤ, (RectangleControlCrop.moment X U S:ℝ) ≤ 8*T*(U.card:ℝ)^2) ∧
    (∀ (p : ℕ) [Fact p.Prime], K < p → M^3 ≤ p →
        (ratioMoment p (RectangleControlModular.nzImage p X):ℝ)*T ≤
          500000*((Nat.log 2 (M+K)+1:ℕ):ℝ)^5*(M:ℝ)^5) := by
  dsimp
  let T := max (M:ℝ) ((2:ℝ)^j)
  have hT : 0 ≤ T := (Nat.cast_nonneg M).trans (le_max_left _ _)
  constructor
  · intro U S
    have hc := RectangleControlMaximum.uniform_bound hK X U S hw
    have hh : RectangleControlMaximum.control K X ≤ 2*T := by
      calc
        _ ≤ (2:ℝ)^(j+1) := hP.1
        _ = 2*(2:ℝ)^j := by rw [pow_succ,mul_comm]
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
    calc
      _ ≤ 4*RectangleControlMaximum.control K X*(U.card:ℝ)^2 := hc
      _ ≤ 4*(2*T)*(U.card:ℝ)^2 := by gcongr
      _ = _ := by ring
  · intro p _ hp hps
    let Z := RectangleControlModular.nzImage p X
    have hZ : ∀ z∈Z,z≠0 := fun _ hz=>RectangleControlModular.nz_nonzero p _ hz
    let Y := Z.image (fun z => z⁻¹)
    have hY : ∀ y∈Y,y≠0 := by
      intro y hy
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
      exact inv_ne_zero (hZ z hz)
    have hZM : Z.card ≤ M := (RectangleControlModular.nz_card p X).trans hX
    have hYM : Y.card ≤ M := Finset.card_image_le.trans hZM
    have hXr : (X.card:ℝ) ≤ M := by exact_mod_cast hX
    have hYr : (Y.card:ℝ) ≤ M := by exact_mod_cast hYM
    have he : ratioMoment p Z = RectangleControlModular.moment p Z Y := ratio_eq p Z hZ
    change (ratioMoment p Z:ℝ)*T ≤ _
    rw [he]
    by_cases ht : (M:ℝ) ≤ (2:ℝ)^j
    · have h1 := hP.2 p hp hps Y hY
      rw [show T=(2:ℝ)^j from max_eq_right ht]
      calc
        _ ≤ RectangleControlBlocks.coeff K M j Y.card*(X.card:ℝ)^3*(2:ℝ)^j :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = 500000*((Nat.log 2 (M+K)+1:ℕ):ℝ)^5*(Y.card:ℝ)^2*(X.card:ℝ)^3 := by
          unfold RectangleControlBlocks.coeff
          field_simp <;> ring
        _ ≤ 500000*((Nat.log 2 (M+K)+1:ℕ):ℝ)^5*(M:ℝ)^2*(M:ℝ)^3 := by gcongr
        _ = _ := by ring
    · have ht' : T=(M:ℝ) := max_eq_left (lt_of_not_ge ht).le
      rw [ht']
      have hu := RectangleControlExtract.moment_trivial p Z Y M hZM hZ hY
      have hur : (RectangleControlModular.moment p Z Y:ℝ) ≤ (M:ℝ)^3*(Y.card:ℝ) := by exact_mod_cast hu
      have hLen : (1:ℝ) ≤ ((Nat.log 2 (M+K)+1:ℕ):ℝ) := by
        exact_mod_cast (show 1≤Nat.log 2 (M+K)+1 by omega)
      have hCoef : 1≤(500000:ℝ)*((Nat.log 2 (M+K)+1:ℕ):ℝ)^5 := by
        have hi := one_le_pow₀ (n:=5) hLen
        nlinarith only [hi]
      calc
        _ ≤ ((M:ℝ)^3*(Y.card:ℝ))*(M:ℝ) := mul_le_mul_of_nonneg_right hur (Nat.cast_nonneg _)
        _ ≤ ((M:ℝ)^3*(M:ℝ))*(M:ℝ) := by gcongr
        _ = (M:ℝ)^5 := by ring
        _ ≤ _ := by simpa using (mul_le_mul_of_nonneg_right hCoef (by positivity : 0≤(M:ℝ)^5))

end RectangleControlRatios
