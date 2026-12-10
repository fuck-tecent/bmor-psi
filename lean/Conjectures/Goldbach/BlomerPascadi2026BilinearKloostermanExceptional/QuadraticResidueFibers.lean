import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.SixWordResidues
import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.FixedSquareRoots
import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.AnchoredQuarticTuples
import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.CollisionCoordinates

section

open scoped BigOperators Classical

namespace BlomerPascadiResearch

/-- A uniform estimate for the fixed central class, with arbitrary shift radius. -/
theorem six_word_count_explicit (q H B : ℕ) [NeZero q] (hH : 0 < H) (hB1 : 0 < B) (γ : ZMod q) (hγ : γ^2=1)
    (hB : ∀ n, 0 < n → n ≤ q^2 → n.divisors.card ≤ B) (s : Finset SixShifts)
    (hs : ∀ z ∈ s, z ∈ sixBox H ∧ sixConditions q γ z) :
    (s.card : ℝ) ≤ 3000000*(B:ℝ)^2*(q.divisors.card:ℝ)^2*(H:ℝ)^2*(1+(H:ℝ)^2/q+(H:ℝ)^4/(q:ℝ)^3) := by
  let T := (q.divisors.card:ℝ)
  have hq := Nat.pos_of_ne_zero (NeZero.ne q)
  have hqR : (0:ℝ)<q := by exact_mod_cast hq
  have hq1 : (1:ℝ)≤q := by exact_mod_cast hq
  have hT : 0 ≤ T := Nat.cast_nonneg _
  by_cases he : H≤q
  · have hh := six_word_count_bounded hH he hB1 γ hγ (fun n hn hle => hB n hn (hle.trans (Nat.pow_le_pow_left he 2))) s hs
    have hco : 2000*(B:ℝ)^2*T^2*(H:ℝ)^2 ≤ 3000000*(B:ℝ)^2*T^2*(H:ℝ)^2 := by gcongr <;> norm_num
    have hmon : 1+(H:ℝ)^2/q ≤ 1+(H:ℝ)^2/q+(H:ℝ)^4/(q:ℝ)^3 := le_add_of_nonneg_right (by positivity)
    exact hh.trans (mul_le_mul hco hmon (by positivity) (by positivity))
  have hHQ : (q:ℝ)≤H := by exact_mod_cast (Nat.le_of_not_ge he)
  let S := s.image (reduceSix q)
  let R := 1+2*(H:ℝ)/q
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hS := six_word_count_bounded hq le_rfl hB1 γ hγ hB S (fun u hu => by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hu
    exact ⟨(six_reduction q γ z).1,(six_reduction q γ z).2.mpr (hs z hz).2⟩)
  have hsq : (q:ℝ)^2/(q:ℝ) = (q:ℝ) := by field_simp
  have hSc : (S.card:ℝ) ≤ 4000*(B:ℝ)^2*T^2*(q:ℝ)^3 := by
    rw [hsq] at hS
    calc
      _ ≤ _ := hS
      _ ≤ 2000*(B:ℝ)^2*T^2*(q:ℝ)^2*(2*q) := by gcongr; linarith
      _ = _ := by ring
  have hF : (s.card:ℝ) ≤ (S.card:ℝ)*R^6 := by
    have hh : (s.card:ℝ) = ∑ u ∈ S, ((s.filter fun z => reduceSix q z=u).card:ℝ) := by
      exact_mod_cast (Finset.card_eq_sum_card_fiberwise (fun z hz => Finset.mem_image_of_mem (reduceSix q) hz) :
        s.card = ∑ u ∈ S,(s.filter fun z => reduceSix q z=u).card)
    calc
      _ ≤ ∑ _u ∈ S,R^6 := hh.trans_le (Finset.sum_le_sum fun u _ => six_reduction_fiber s u (fun z hz => (hs z hz).1))
      _ = _ := by simp
  have hR' : R ≤ 3*(H:ℝ)/q := by dsimp only [R]; apply (le_div_iff₀ hqR).mpr; field_simp; linarith
  have hplus : (H:ℝ)^4/(q:ℝ)^3 ≤ 1+(H:ℝ)^2/q+(H:ℝ)^4/(q:ℝ)^3 := le_add_of_nonneg_left (by positivity)
  calc
    _ ≤ _ := hF
    _ ≤ (4000*(B:ℝ)^2*T^2*(q:ℝ)^3)*(3*(H:ℝ)/q)^6 := mul_le_mul hSc (pow_le_pow_left₀ hR hR' 6) (by positivity) (by positivity)
    _ = 2916000*(B:ℝ)^2*T^2*(H:ℝ)^2*((H:ℝ)^4/(q:ℝ)^3) := by field_simp; ring
    _ ≤ 3000000*(B:ℝ)^2*T^2*(H:ℝ)^2*(1+(H:ℝ)^2/q+(H:ℝ)^4/(q:ℝ)^3) := by gcongr <;> norm_num

theorem six_word_count {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q H : ℕ) [NeZero q], 0 < H → ∀ γ : ZMod q, γ^2=1 →
      ∀ s : Finset SixShifts, (∀ z ∈ s, z ∈ sixBox H ∧ sixWordMatrix q z = γ • (1 : Matrix (Fin 2) (Fin 2) (ZMod q))) →
      (s.card:ℝ) ≤ C*(q:ℝ)^η*(H:ℝ)^2*(1+(H:ℝ)^2/q+(H:ℝ)^4/(q:ℝ)^3) := by
  let δ := η/6
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  obtain ⟨V,hV,hτ⟩ := Conjectures.Goldbach.LinnikK3EhOnly.BundledOutside.LinnikK3Outside.MinorDivisorBounds.divisor_card_le_rpow hδ
  refine ⟨3000000*(V+1)^2*V^2,by positivity,?_⟩
  intro q H _ hH γ hγ s hs
  have hq := Nat.pos_of_ne_zero (NeZero.ne q)
  have hqR : 0 < (q:ℝ) := by exact_mod_cast hq
  have hq1 : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  let B := ⌊V*(q:ℝ)^(2*δ)⌋₊+1
  have hB (n : ℕ) (hn : 0<n) (hm : n≤q^2) : n.divisors.card ≤ B := by
    apply Nat.le_succ_of_le
    apply Nat.le_floor
    calc
      _ ≤ _ := hτ n hn
      _ ≤ V*((q:ℝ)^2)^δ := by gcongr; exact_mod_cast hm
      _ = _ := by rw [← Real.rpow_natCast (q:ℝ) 2,← Real.rpow_mul hqR.le]; norm_num
  have hB' : (B:ℝ) ≤ (V+1)*(q:ℝ)^(2*δ) := by
    have hfl := Nat.floor_le (show 0 ≤ V*(q:ℝ)^(2*δ) by positivity)
    have hge : 1 ≤ (q:ℝ)^(2*δ) := Real.one_le_rpow hq1 (by linarith)
    dsimp only [B]; push_cast; nlinarith
  have hr : ((q:ℝ)^(2*δ))^2*((q:ℝ)^δ)^2 = (q:ℝ)^η := by
    rw [← Real.rpow_mul_natCast hqR.le,← Real.rpow_mul_natCast hqR.le,← Real.rpow_add hqR]
    congr 1; dsimp only [δ]; push_cast; ring
  have hh := six_word_count_explicit q H B hH (Nat.succ_pos _) γ hγ hB s
    (fun z hz => ⟨(hs z hz).1,six_scalar_relations q γ z (hs z hz).2⟩)
  apply hh.trans
  gcongr 2
  calc
    _ ≤ 3000000*((V+1)*(q:ℝ)^(2*δ))^2*(V*(q:ℝ)^δ)^2 := by gcongr; exact hτ q hq
    _ = (3000000*(V+1)^2*V^2)*(((q:ℝ)^(2*δ))^2*((q:ℝ)^δ)^2) := by ring
    _ = _ := by rw [hr]

end BlomerPascadiResearch

end

section

open scoped BigOperators Classical
open Matrix

namespace BlomerPascadiResearch

theorem six_word_determinant (q : ℕ) (z : SixShifts) : (sixWordMatrix q z).det=1 := by
  have hd (x : ZMod q) : (stepMatrix x).det=1 := by simp [stepMatrix,Matrix.det_fin_two_of]
  simp [sixWordMatrix,Matrix.det_mul,hd]

theorem six_word_scalar_unique {q : ℕ} (z : SixShifts) (γ : ZMod q)
    (h : sixWordMatrix q z=γ • (1:Matrix (Fin 2) (Fin 2) (ZMod q))) :
    sixWordMatrix q z 0 0=γ ∧ γ^2=1 := by
  have hdet := six_word_determinant q z
  rw [h] at hdet
  constructor
  · simp [h]
  · simpa only [Matrix.det_smul,Fintype.card_fin,Matrix.det_one,mul_one] using hdet

theorem six_scalar_count {η : ℝ} (hη : 0<η) :
    ∃ C : ℝ, 0<C ∧ ∀ q H : ℕ, [NeZero q] → 0<H → ∀ S : Finset SixShifts,
      (∀ z ∈ S, z ∈ sixBox H ∧ ∃ γ : ZMod q, sixWordMatrix q z=γ • (1:Matrix (Fin 2) (Fin 2) (ZMod q))) →
      (S.card:ℝ) ≤ C*(q:ℝ)^η*(H:ℝ)^2*(1+(H:ℝ)^2/q+(H:ℝ)^4/(q:ℝ)^3) := by
  obtain ⟨B,hB,hcount⟩ := six_word_count (show 0<η/2 by linarith)
  obtain ⟨D,hD,htau⟩ := Conjectures.Goldbach.LinnikK3EhOnly.BundledOutside.LinnikK3Outside.MinorDivisorBounds.divisor_card_le_rpow (show 0<η/2 by linarith)
  refine ⟨4*B*D,by positivity,?_⟩
  intro q H _ hH S hS
  classical
  let f (z : SixShifts) := sixWordMatrix q z 0 0
  let T := Finset.univ.filter fun γ : ZMod q => γ^2=1
  let Y := (H:ℝ)^2*(1+(H:ℝ)^2/q+(H:ℝ)^4/(q:ℝ)^3)
  have hq := Nat.pos_of_ne_zero (NeZero.ne q)
  have hqR : 0<(q:ℝ) := by exact_mod_cast hq
  have hm (z : SixShifts) (hz : z∈S) : f z∈T := by
    obtain ⟨γ,hγ⟩ := (hS z hz).2
    obtain ⟨he,hsq⟩ := six_word_scalar_unique z γ hγ
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by change (sixWordMatrix q z 0 0)^2=1; rw [he,hsq]⟩
  have hh (γ : ZMod q) (hγ : γ∈T) : ((S.filter fun z => f z=γ).card:ℝ) ≤ B*(q:ℝ)^(η/2)*Y := by
    refine (hcount q H hH γ (Finset.mem_filter.mp hγ).2 _ ?_).trans_eq ?_
    · intro z hz
      obtain ⟨hzS,he⟩ := Finset.mem_filter.mp hz
      obtain ⟨hbox,δ,hδ⟩ := hS z hzS
      have hδγ : δ=γ := (six_word_scalar_unique z δ hδ).1.symm.trans he
      exact ⟨hbox,hδγ ▸ hδ⟩
    · dsimp only [Y]; ring
  have hT : T.card ≤ 4*q.divisors.card := by simpa [T,Nat.mul_comm] using fixed_square_roots_count q 1 (by decide)
  have hT' : (T.card:ℝ) ≤ 4*(D*(q:ℝ)^(η/2)) := by
    calc
      _ ≤ 4*(q.divisors.card:ℝ) := by exact_mod_cast hT
      _ ≤ _ := by gcongr; exact htau q hq
  have hY : 0≤Y := by dsimp [Y]; positivity
  have he : (q:ℝ)^(η/2)*(q:ℝ)^(η/2) = (q:ℝ)^η := by rw [← Real.rpow_add hqR]; congr 1; ring
  calc
    (S.card:ℝ) = ∑ γ ∈ T,((S.filter fun z => f z=γ).card:ℝ) := by exact_mod_cast Finset.card_eq_sum_card_fiberwise hm
    _ ≤ ∑ _γ ∈ T,B*(q:ℝ)^(η/2)*Y := Finset.sum_le_sum hh
    _ = (T.card:ℝ)*(B*(q:ℝ)^(η/2)*Y) := by simp
    _ ≤ (4*(D*(q:ℝ)^(η/2)))*(B*(q:ℝ)^(η/2)*Y) := mul_le_mul_of_nonneg_right hT' (by positivity)
    _ = (4*B*D)*((q:ℝ)^(η/2)*(q:ℝ)^(η/2))*Y := by ring
    _ = _ := by rw [he]; dsimp [Y]; ring

end BlomerPascadiResearch

end

section

open scoped BigOperators Classical

namespace BlomerPascadiResearch

theorem cancel_integer_factor {n : ℕ} (hn : 0<n) (a b : ℤ) (hab : (n:ℤ) ∣ a*b) :
    ((n / n.gcd a.natAbs : ℕ):ℤ) ∣ b := by
  have h : a*b ≡ a*0 [ZMOD (n:ℤ)] := by simpa only [mul_zero] using hab.modEq_zero_int
  have hc := h.cancel_left_div_gcd (by exact_mod_cast hn)
  apply Int.modEq_zero_iff_dvd.mp
  simpa only [Int.natCast_ediv,Int.gcd,Int.natAbs_natCast] using hc

theorem complete_class_size {q L r : ℕ} [NeZero q] (hL : 0<L) (hr : r*L=q)
    (S : Finset (ZMod q)) (hS : ∀ x ∈ S, ∀ y ∈ S, x.val ≡ y.val [MOD L]) :
    S.card ≤ r := by
  calc
    S.card ≤ (Finset.range r).card := by
      apply Finset.card_le_card_of_injOn (fun x : ZMod q => x.val/L)
      · intro x _
        apply Finset.mem_range.mpr
        exact (Nat.div_lt_iff_lt_mul hL).mpr (hr ▸ ZMod.val_lt x)
      · intro x hx y hy he
        change x.val/L = y.val/L at he
        have hm : x.val % L = y.val % L := hS x hx y hy
        apply ZMod.val_injective q
        calc
          x.val = x.val % L + L*(x.val/L) := (Nat.mod_add_div ..).symm
          _ = y.val % L + L*(y.val/L) := by rw [he,hm]
          _ = y.val := Nat.mod_add_div ..
    _ = _ := Finset.card_range _

theorem quadratic_layer_size {q u v : ℕ} [NeZero q] (hu : 0<u) (hv : 0<v) (huv : u*v=q)
    (A B : ℤ) (x₀ : ℤ) (S : Finset (ZMod q))
    (h₁ : ∀ x ∈ S, (u : ℤ) ∣ (x.val:ℤ)-x₀)
    (h₂ : ∀ x ∈ S, (v : ℤ) ∣ A*((x.val:ℤ)+x₀)+B) :
    let k := v.gcd A.natAbs
    let w := v/k
    S.card ≤ k*u.gcd w := by
  let k := v.gcd A.natAbs
  let w := v/k
  let L := u.lcm w
  have hk : 0<k := Nat.gcd_pos_of_pos_left _ hv
  have hkw : k*w=v := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have hw : 0<w := Nat.div_pos (Nat.le_of_dvd hv (Nat.gcd_dvd_left ..)) hk
  change S.card ≤ k*u.gcd w
  apply complete_class_size (L := L) (Nat.lcm_pos hu hw)
  · calc
      (k*u.gcd w)*L = k*(u*w) := by rw [Nat.mul_assoc,Nat.gcd_mul_lcm]
      _ = u*(k*w) := by ring
      _ = q := by rw [hkw,huv]
  · intro x hx y hy
    apply Nat.modEq_and_modEq_iff_modEq_lcm.mp
    have hsub₁ : (u:ℤ) ∣ (y.val:ℤ)-x.val := by
      convert dvd_sub (h₁ y hy) (h₁ x hx) using 1 <;> ring
    have hsub₂ : (v:ℤ) ∣ A*((y.val:ℤ)-x.val) := by
      convert dvd_sub (h₂ y hy) (h₂ x hx) using 1 <;> ring
    exact ⟨Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hsub₁),
      Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr (cancel_integer_factor hv A _ hsub₂))⟩

end BlomerPascadiResearch

end
