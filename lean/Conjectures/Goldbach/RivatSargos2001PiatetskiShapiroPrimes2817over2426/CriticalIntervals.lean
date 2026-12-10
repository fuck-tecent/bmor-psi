import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.SymmetricPairs
import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.CriticalFifth

/-! Partition integer intervals into even and odd progressions and short blocks. -/
namespace RivatSargos2001
open Finset
noncomputable section
open scoped Classical

/-- A progression beginning at any integer splits into short blocks with disjoint
integer centre intervals. Their total diameter is bounded by the original span. -/
theorem progression_layout (a : ℤ) (D H B : ℕ) (hH : 0 < H) (hD : D ≤ B*H) :
    ∃ (J : Finset ℕ) (start : ℕ → ℤ) (R : ℕ → ℕ),
      J.card ≤ B ∧ (∀ i ∈ J, R i+1 ≤ H) ∧
      (↑J : Set ℕ).PairwiseDisjoint (fun i => blockCentres (start i) (R i)) ∧
      (∀ m ∈ J.biUnion (fun i => blockCentres (start i) (R i)), a ≤ m ∧ m ≤ a+2*(D-1:ℕ)) ∧
      ∀ z : ℤ → ℂ, (∑ n ∈ range D,z (a+2*n)) =
        ∑ i ∈ J, ∑ n ∈ range (R i+1), z (start i+2*n) := by
  let J := (range D).image (fun n => n/H)
  let w := fun i : ℕ => min H (D-i*H)
  let R := fun i => w i-1
  let start := fun i : ℕ => a+2*(i*H:ℕ)
  have hbase (i : ℕ) (hi : i ∈ J) : i*H < D := by
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hi
    exact (Nat.div_mul_le_self n H).trans_lt (mem_range.mp hn)
  have hw (i : ℕ) (hi : i ∈ J) : R i+1=w i ∧ R i<H ∧ i*H+R i<D := by
    have h := hbase i hi
    dsimp [R,w]
    omega
  have hBounds (i : ℕ) (hi : i ∈ J) (m : ℤ) (hm : m ∈ blockCentres (start i) (R i)) :
      a+2*(i*H:ℕ) ≤ m ∧ m ≤ a+2*((i*H+R i:ℕ):ℤ) := by
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hm
    have hs' := mem_range.mp hs
    dsimp [start]
    omega
  refine ⟨J,start,R,?_,?_,?_,?_,?_⟩
  · apply (card_le_card (t := range B) ?_).trans_eq (card_range B)
    intro i hi
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hH).mpr ((mem_range.mp hn).trans_le hD))
  · intro i hi
    exact (hw i hi).2.1
  · apply Finset.pairwiseDisjoint_iff.mpr
    intro i hi j hj hm
    obtain ⟨m,hm⟩ := hm
    obtain ⟨hm1,hm2⟩ := mem_inter.mp hm
    have h1 := hBounds i hi m hm1
    have h2 := hBounds j hj m hm2
    have hx := (hw i hi).2.1
    have hy := (hw j hj).2.1
    apply le_antisymm
    · by_contra! he
      have he' := Nat.mul_le_mul_right H (Nat.succ_le_of_lt he)
      rw [Nat.succ_mul] at he'
      push_cast at h1 h2
      omega
    · by_contra! he
      have he' := Nat.mul_le_mul_right H (Nat.succ_le_of_lt he)
      rw [Nat.succ_mul] at he'
      push_cast at h1 h2
      omega
  · intro m hm
    obtain ⟨i,hi,him⟩ := mem_biUnion.mp hm
    have h := hBounds i hi m him
    have hu : i*H+R i ≤ D-1 := by have := (hw i hi).2.2; omega
    have h2 : ((i*H+R i:ℕ):ℤ) ≤ (D-1:ℕ) := by exact_mod_cast hu
    obtain ⟨hx,hy⟩ := h
    exact ⟨(le_add_of_nonneg_right (by positivity)).trans hx,by omega⟩
  · intro z
    have hj (n : ℕ) (hn : n ∈ range D) : n/H ∈ J := mem_image_of_mem _ hn
    rw [←sum_fiberwise_of_maps_to hj (fun n : ℕ => z (a+2*n))]
    apply sum_congr rfl
    intro i hi
    have he : (range D).filter (fun n => n/H=i) =
        (range (R i+1)).image (fun j => i*H+j) := by
      ext n
      simp only [mem_filter,mem_range,mem_image]
      rw [(hw i hi).1,Nat.div_eq_iff hH]
      dsimp only [w]
      constructor
      · rintro ⟨hn,h₁,h₂⟩
        exact ⟨n-i*H,by omega,by omega⟩
      · rintro ⟨j,hj,rfl⟩
        omega
    rw [he,sum_image (fun u _ v _ h => by omega)]
    apply sum_congr rfl
    intro n _
    dsimp [start]
    congr 1
    ring

/-- Every finite integer interval is the union of its two parity progressions. -/
theorem interval_parity_sum (a : ℤ) (D : ℕ) (z : ℤ → ℂ) :
    (∑ n ∈ range D,z (a+n)) =
      (∑ n ∈ range ((D+1)/2),z (a+2*n))+
      (∑ n ∈ range (D/2),z ((a+1)+2*n)) := by
  let S₀ := (range ((D+1)/2)).image (fun n => 2*n)
  let S₁ := (range (D/2)).image (fun n => 2*n+1)
  have he : range D=S₀ ∪ S₁ := by
    ext n
    have hParity : Nat.mod n 2 + 2*(n/2)=n := Nat.mod_add_div n 2
    simp only [S₀,S₁,mem_union,mem_image,mem_range]
    constructor
    · intro h
      rcases (show (Nat.mod n 2)=0 ∨ (Nat.mod n 2)=1 by omega) with he | he
      · exact Or.inl ⟨n/2,by omega,by omega⟩
      · exact Or.inr ⟨n/2,by omega,by omega⟩
    · rintro (⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩) <;> omega
  have hd : Disjoint S₀ S₁ := by
    apply Finset.disjoint_left.mpr
    intro n hn h
    obtain ⟨i,_,rfl⟩ := mem_image.mp hn
    obtain ⟨j,_,hj⟩ := mem_image.mp h
    omega
  rw [he,sum_union hd]
  dsimp only [S₀,S₁]
  rw [sum_image (fun i _ j _ h => by omega),
    sum_image (fun i _ j _ h => by omega)]
  push_cast
  congr 1
  apply sum_congr rfl
  intro n _
  congr 1
  ring

end
end RivatSargos2001

/-! The critical bound on integer intervals, including arbitrary truncations. -/
namespace RivatSargos2001
open Finset
open LeanLab.BakerHarmanPintz1997.PortedVanDerCorput (eK)
noncomputable section
open scoped Classical

/-- Every consecutive integer interval of at most T⁷ terms has the critical
twelfth-power saving of seven powers of T. -/
theorem fifth_critical_interval (k j₀ : ℕ) {A : ℝ} (hA : 1 ≤ A) (hA' : 2*A+2 ≤ (2:ℝ)^j₀)
    (a : ℤ) (D : ℕ) (hD : D ≤ (2^k:ℕ)^7)
    (f : ℕ → ℝ → ℝ) (hf : ∀ j < 5, ∀ x, HasDerivAt (f j) (f (j+1) x) x)
    (h5 : ∀ x, f 5 x ∈ Set.Icc (1/((2:ℝ)^k)^16) (A*(1/((2:ℝ)^k)^16))) :
    ‖∑ n ∈ range D, eK (f 0 ((a:ℝ)+n))‖^12 ≤
      2^12*5^6*fifthMomentFactor k j₀ A*((2:ℝ)^k)^77 := by
  let T := (2^k:ℕ)
  let H := T^3
  let B := T^4
  have hH : 0 < H := by dsimp [H,T]; positivity
  have hT : (T:ℝ)=(2:ℝ)^k := by simp [T]
  let z := fun n : ℤ => eK (f 0 n)
  let F := fifthMomentFactor k j₀ A
  let V := 5^6*F*(T:ℝ)^77
  have hprog (b : ℤ) (d : ℕ) (hd : d ≤ D) (hspan : 2*(d-1) ≤ D) :
      ‖∑ n ∈ range d,z (b+2*n)‖^12 ≤ V := by
    have hvol : B*H=T^7 := by dsimp [B,H]; ring
    obtain ⟨J,start,R,hJ,hR,hdis,hbox,hsum⟩ := progression_layout b d H B hH (hvol ▸ (hd.trans hD))
    let rows := J.biUnion (fun i => blockCentres (start i) (R i))
    have hdiam (m : ℤ) (hm : m ∈ rows) (n : ℤ) (hn : n ∈ rows) : |(m:ℝ)-n| ≤ ((2:ℝ)^k)^7 := by
      have hm' := hbox m hm
      have hn' := hbox n hn
      have hlen : 2*(d-1) ≤ T^7 := hspan.trans hD
      have hlenZ : (2:ℤ)*(d-1:ℕ) ≤ (T^7:ℕ) := by exact_mod_cast hlen
      have hx : |m-n| ≤ (T^7:ℕ) := by rw [abs_le]; constructor <;> omega
      rw [←hT]
      exact_mod_cast hx
    have hh := critical_block_family k j₀ hA hA' J start R hR hdis f hf h5 hdiam
    have hJ' : (J.card:ℝ) ≤ (T:ℝ)^4 := by exact_mod_cast hJ
    have hF : 0 ≤ F := by
      have hT0 : 0 < (2:ℝ)^k := by positivity
      have hA0 := zero_lt_one.trans_le hA
      let L := A/(12*((2:ℝ)^k)^9)+1/(12*((2:ℝ)^k)^12)
      have hL : 0 < L := by dsimp [L]; positivity
      have hI : 0 ≤ ∫ y : ℝ in -L..L,rsProfile (range (2*H+2)) (fun _ => 1) y :=
        intervalIntegral.integral_nonneg (by linarith : -L≤L) (fun y _ => rs_profile_nonneg _ _ y)
      change 0 ≤ 729+_*∫ y : ℝ in -L..L,rsProfile (range (2*H+2)) (fun _ => 1) y
      positivity
    rw [hsum z]
    dsimp only [z]
    push_cast
    apply hh.trans
    calc
      _ ≤ ((T:ℝ)^4)^6*5^6*F*((2:ℝ)^k)^53 := by gcongr
      _ = _ := by dsimp [V]; rw [←hT]; ring
  have h₀ := hprog a ((D+1)/2) (by omega) (by omega)
  have h₁ := hprog (a+1) (D/2) (by omega) (by omega)
  let x := ∑ n ∈ range ((D+1)/2),z (a+2*n)
  let y := ∑ n ∈ range (D/2),z ((a+1)+2*n)
  have hxy : ‖x+y‖^12 ≤ 2^12*V := by
    rcases le_total ‖x‖ ‖y‖ with h | h
    · calc
        _ ≤ (2*‖y‖)^12 := pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le x y).trans (by linarith)) 12
        _ = 2^12*‖y‖^12 := mul_pow _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left h₁ (by positivity)
    · calc
        _ ≤ (2*‖x‖)^12 := pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le x y).trans (by linarith)) 12
        _ = 2^12*‖x‖^12 := mul_pow _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left h₀ (by positivity)
  have he : (∑ n ∈ range D, eK (f 0 ((a:ℝ)+n)))=x+y := by
    simpa only [z,x,y,Int.cast_add,Int.cast_natCast] using interval_parity_sum a D z
  rw [he]
  apply hxy.trans_eq
  dsimp [V,F]
  rw [hT]
  ring

end
end RivatSargos2001
