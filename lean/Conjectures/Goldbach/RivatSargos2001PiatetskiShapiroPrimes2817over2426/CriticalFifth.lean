import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.SymmetricPairs

/-! Fifth-derivative bounds for actual integer blocks at the critical spacing. -/
namespace RivatSargos2001
open Finset
open LeanLab.BakerHarmanPintz1997.PortedVanDerCorput (eK)
noncomputable section
open scoped Classical

private theorem one_subset_moment (S U : Finset ℕ) (hs : U ⊆ S) {L : ℝ} (hL : 0 < L) :
    (∫ y : ℝ in -L..L, rsProfile U (fun _ => 1) y) ≤
      8*∫ y : ℝ in -L..L, rsProfile S (fun _ => 1) y := by
  have h := rs_disjoint_translated_sixth ({()}:Finset Unit) (fun _ => U) S
    (fun _ _ => hs) (by simp) (fun _ => 1) (by simp) hL (-L)
  simpa only [sum_singleton,show -L+2*L=L by ring] using h

private theorem sixth_of_two_rows {a b n D : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hn : 0 ≤ n)
    (h1 : a^6 ≤ D) (h2 : b^6 ≤ D) (h3 : n^6 ≤ D) :
    (2*a+2*b+n)^6 ≤ 5^6*D := by
  let m := max (max a b) n
  have hA : a ≤ m := (le_max_left a b).trans (le_max_left _ _)
  have hB : b ≤ m := (le_max_right a b).trans (le_max_left _ _)
  have hN : n ≤ m := le_max_right _ _
  have hM : m^6 ≤ D := by
    dsimp only [m]
    simp only [max_def]
    split_ifs <;> assumption
  calc
    _ ≤ (5*m)^6 := pow_le_pow_left₀ (by positivity) (by linarith) 6
    _ = 5^6*m^6 := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hM (by positivity)

def fifthMomentFactor (k j₀ : ℕ) (A : ℝ) : ℝ :=
  let T := (2:ℝ)^k
  let H := (2^k:ℕ)^3
  let K := 3*k+3
  let G := ((4*k:ℕ)+1:ℝ)*(1+2*((j₀+5*k:ℕ)+1:ℝ))*(400*A^2)
  let C := 1+2*Real.pi*(2*(A/T)+2+1/6)
  let L := A/(12*T^9)+1/(12*T^12)
  729 + 81*(3+600*G*A)*C^6*1536*(K:ℝ)^6*
    ∫ y : ℝ in -L..L, rsProfile (range (2*H+2)) (fun _ => 1) y

/-- A genuine block-family exponential sum, with no arithmetic or sampling
hypotheses beyond its geometry. Its only variable analytic factor is the
unweighted sixth moment on the full range of shifts in the centered window. -/
theorem critical_block_family {ι : Type*} (k j₀ : ℕ) {A : ℝ} (hA : 1 ≤ A)
    (hA' : 2*A+2 ≤ (2:ℝ)^j₀) (J : Finset ι) (a : ι → ℤ) (R : ι → ℕ)
    (hR : ∀ i ∈ J, R i+1 ≤ (2^k:ℕ)^3)
    (hd : (↑J : Set ι).PairwiseDisjoint (fun i => blockCentres (a i) (R i)))
    (f : ℕ → ℝ → ℝ) (hf : ∀ j < 5, ∀ x, HasDerivAt (f j) (f (j+1) x) x)
    (h5 : ∀ x, f 5 x ∈ Set.Icc (1/((2:ℝ)^k)^16) (A*(1/((2:ℝ)^k)^16)))
    (hdiam : let rows := J.biUnion (fun i => blockCentres (a i) (R i))
      ∀ m ∈ rows, ∀ n ∈ rows, |(m:ℝ)-n| ≤ ((2:ℝ)^k)^7) :
    ‖∑ i ∈ J, ∑ n ∈ range (R i+1), eK (f 0 ((a i:ℝ)+2*n))‖^12 ≤
      (J.card:ℝ)^6*5^6*fifthMomentFactor k j₀ A*((2:ℝ)^k)^53 := by
  let rows := J.biUnion (fun i => blockCentres (a i) (R i))
  let T := (2:ℝ)^k
  let H := (2^k:ℕ)^3
  let L := A/(12*T^9)+1/(12*T^12)
  let C := 1+2*Real.pi*(2*(A/T)+2+1/6)
  let G := ((4*k:ℕ)+1:ℝ)*(1+2*((j₀+5*k:ℕ)+1:ℝ))*(400*A^2)
  let K := 3*k+3
  let I := ∫ y : ℝ in -L..L,rsProfile (range (2*H+2)) (fun _ => 1) y
  have hT : 1 ≤ T := one_le_pow₀ (by norm_num)
  have ht0 := zero_lt_one.trans_le hT
  have ha0 := zero_lt_one.trans_le hA
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hL : 0 < L := by dsimp [L]; positivity
  have hI : 0 ≤ I := intervalIntegral.integral_nonneg (by linarith : -L≤L)
    (fun y _ => rs_profile_nonneg _ _ y)
  have hHt : (H:ℝ)=T^3 := by simp [H,T]
  have hK : 2*H+1 < 2^K := by
    dsimp [K,H]
    rw [pow_add,show 3*k=k*3 by omega,pow_mul]
    have h : 0 < (2^k:ℕ)^3 := by positivity
    omega
  have hc : (rows.card:ℝ) ≤ 3*T^7 := by
    have hh := velocity_diameter_card rows (fun m : ℤ => (m:ℝ)) (d := 1)
      (show 0 ≤ T^7 by positivity) zero_lt_one hdiam (fun m _ n _ hne => by
        rcases lt_or_gt_of_ne hne with h | h
        · rw [abs_of_nonpos (by exact_mod_cast sub_nonpos.mpr h.le : (m:ℝ)-n≤0)]
          exact_mod_cast (show (1:ℤ) ≤ -(m-n) by omega)
        · rw [abs_of_nonneg (by exact_mod_cast sub_nonneg.mpr h.le : 0≤(m:ℝ)-n)]
          exact_mod_cast (show (1:ℤ) ≤ m-n by omega))
    rw [div_one] at hh
    linarith only [hh,one_le_pow₀ hT (n := 7)]
  obtain ⟨l,hl,hsq⟩ := blocks_square_to_rows J a R hd f
  let Z := fun e : ℕ => ∑ m ∈ rows,symmetricRowNorm f (fun j => 2*j+e) l m
  have hZ (e : ℕ) : 0 ≤ Z e := sum_nonneg (fun m _ => norm_nonneg _)
  have hend (m : ℤ) (hm : m ∈ rows) : l m+1 ≤ H ∧ 2*l m+1 ≤ H := by
    obtain ⟨i,hi,him⟩ := mem_biUnion.mp hm
    obtain ⟨s,hs,rfl⟩ := mem_image.mp him
    have hs' : s ≤ 2*R i := by have := mem_range.mp hs; omega
    rw [hl _ hi s hs']
    have h := hR i hi
    dsimp [pairLast]
    omega
  let B := 81*(3+600*G*A)*C^6*1536*(K:ℝ)^6*I
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have h1 (e : ℕ) (he : e≤1) : (Z e)^6 ≤ B*T^53 := by
    let t := fun j : ℕ => 2*j+e
    have ht : StrictMono t := fun _ _ h => by dsimp [t]; omega
    have htf (m : ℤ) (hm : m ∈ rows) : (t (l m):ℝ) ≤ T^3 := by
      rw [←hHt]; exact_mod_cast (show t (l m) ≤ H by dsimp [t]; have := (hend m hm).2; omega)
    have h := critical_symmetric_row_sum k j₀ hA hA' rows f hf h5 hdiam t ht l H K
      (fun m hm => (hend m hm).1) htf (by dsimp [t]; omega)
    have hsub : (range H).image t ⊆ range (2*H+2) := by
      intro n hn
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hn
      have := mem_range.mp hj
      apply mem_range.mpr
      dsimp [t]
      omega
    have hm := one_subset_moment (range (2*H+2)) ((range H).image t) hsub hL
    change _ ≤ 8*I at hm
    change (Z e)^6 ≤ (rows.card:ℝ)^4*((rows.card:ℝ)+600*G*A*T^7)*
      (C^6*(24*T^18)*(8*(K:ℝ)^6*∫ y : ℝ in -L..L, rsProfile ((range H).image t) (fun _ => 1) y)) at h
    apply h.trans
    calc
      _ ≤ (3*T^7)^4*(3*T^7+600*G*A*T^7)*(C^6*(24*T^18)*(8*(K:ℝ)^6*(8*I))) := by
        have hIp : 0 ≤ ∫ y : ℝ in -L..L, rsProfile ((range H).image t) (fun _ => 1) y :=
          intervalIntegral.integral_nonneg (by linarith : -L≤L) (fun y _ => rs_profile_nonneg _ _ y)
        gcongr
      _ = _ := by dsimp [B]; ring
  have hn : (rows.card:ℝ)^6 ≤ 729*T^53 := by
    calc
      _ ≤ (3*T^7)^6 := pow_le_pow_left₀ (Nat.cast_nonneg _) hc 6
      _ = 729*T^42 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT (show 42 ≤ 53 by decide)) (by norm_num)
  have htot : (2*Z 0+2*Z 1+(rows.card:ℝ))^6 ≤ 5^6*((729+B)*T^53) := by
    apply sixth_of_two_rows (hZ 0) (hZ 1) (Nat.cast_nonneg _)
    · linarith only [h1 0 (by decide),show 0 ≤ T^53 by positivity]
    · linarith only [h1 1 (by decide),show 0 ≤ T^53 by positivity]
    · linarith only [hn,show 0 ≤ B*T^53 by positivity]
  have hsq' : ‖∑ i ∈ J,∑ n ∈ range (R i+1),eK (f 0 ((a i:ℝ)+2*n))‖^2 ≤
      (J.card:ℝ)*(2*Z 0+2*Z 1+(rows.card:ℝ)) := by simpa only [Z,Nat.add_zero] using hsq
  have hpow := pow_le_pow_left₀ (sq_nonneg _) hsq' 6
  rw [←pow_mul,mul_pow] at hpow
  apply hpow.trans
  exact (mul_le_mul_of_nonneg_left htot (show 0 ≤ (J.card:ℝ)^6 by positivity)).trans_eq (by
    change (J.card:ℝ)^6*(5^6*((729+B)*T^53))=(J.card:ℝ)^6*5^6*(729+B)*T^53
    ring)

end
end RivatSargos2001
