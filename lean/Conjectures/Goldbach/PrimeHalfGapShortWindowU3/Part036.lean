import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part027
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part030
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part031
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part033
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part034
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part035

/- Dec12RowCast.  -/
section
open Finset GreenTao
namespace PrimeHalfGap.Dispersion.RowForms

variable {w W h X M H N a b A : ℕ}

theorem row_window_geometry (hh : h = H/W) (hA : A = M-M % W-(2*h+2)*W)
    (hh20 : 20 ≤ h) (hN : 10*h < N) (hHX : 10*H ≤ X) (hXM : X ≤ M)
    (ha : a < W) :
    W ∣ A ∧ W ≤ A ∧ A ≤ M ∧
      ∀ r : ℕ, A+W*r+a ∈ Ioc M (M+H) → 2*h ≤ r ∧ r+2*h < N := by
  have hw : 0 < W := by omega
  have hi : W*h ≤ H := by rw [hh]; exact Nat.mul_div_le H W
  have hwH : W ≤ H := (Nat.le_mul_of_pos_right W (by omega : 0 < h)).trans hi
  have hm := Nat.mod_lt M hw
  have hH : H < W*h+W := by
    have := Nat.mod_lt H hw
    have he := Nat.mod_add_div H W
    rw [← hh] at he
    omega
  have hs : (2*h+2)*W = 2*(W*h)+2*W := by ring
  have hbase : M = A + (2*(W*h)+2*W) + M % W := by omega
  have hd : W ∣ A := by
    rw [hA]
    apply Nat.dvd_sub
    · exact ⟨M/W,by have := Nat.mod_add_div M W; omega⟩
    · exact dvd_mul_left _ _
  refine ⟨hd,by omega,by omega,?_⟩
  intro r hr
  have := mem_Ioc.mp hr
  constructor
  · by_contra! hl
    have ht := Nat.mul_le_mul_left W hl.le
    rw [show W*(2*h) = 2*(W*h) by ring] at ht
    omega
  · by_contra! hu
    have ht := Nat.mul_le_mul_left W (show 4*h ≤ r by omega)
    have hu' := Nat.mul_le_mul_left W hh20
    rw [show W*(4*h) = 4*(W*h) by ring] at ht
    omega

variable [NeZero N]

private theorem row_inner_cast (hW : W = gtW w) (hh : h = H/W)
    (hHX : 10*H ≤ X) (hXM : X ≤ M) (hMX : M ≤ 2*X) (hXN : 5*X ≤ N^2)
    (hr : gtR 4 N < h) (hb : b < W) (hAW : W ≤ A)
    (u : ZMod N) (hu : A+W*u.val+a ∈ Ioc M (M+H))
    (hlo : 2*h ≤ u.val) (hhi : u.val+2*h < N)
    (g : ZMod N → ℝ) (hg : ∀ d : ZMod N, d.val ∉ Ioc h (2*h) → g d = 0) :
    (∑ d : ZMod N, g d * rowPrime w N (A+a-b) (u-d) * rowPrime w N (A+a+b) (u+d)) =
      ∑ t ∈ Ioc h (2*h), g (t:ZMod N) *
        (((W.totient:ℝ)/W) * weight (A+W*u.val+a-(W*t+b))) *
        (((W.totient:ℝ)/W) * weight (A+W*u.val+a+(W*t+b))) := by
  have hw : 0 < W := by omega
  have hi : W*h ≤ H := by rw [hh]; exact Nat.mul_div_le H W
  have hwH : W ≤ H := (Nat.le_mul_of_pos_right W (by omega : 0 < h)).trans hi
  have hhH : h ≤ H := (Nat.le_mul_of_pos_left h hw).trans hi
  have hq := mem_Ioc.mp hu
  let F (d : ZMod N) := g d * rowPrime w N (A+a-b) (u-d) * rowPrime w N (A+a+b) (u+d)
  have hsup : (∑ d, F d) = ∑ d ∈ univ.filter (fun d : ZMod N => d.val ∈ Ioc h (2*h)), F d := by
    symm
    apply sum_subset (filter_subset _ _)
    intro d hd hn
    have ht := hg d (fun h => hn (mem_filter.mpr ⟨hd,h⟩))
    simp [F,ht]
  apply hsup.trans
  apply sum_nbij' ZMod.val (fun t : ℕ => (t:ZMod N))
  · exact fun d hd => (mem_filter.mp hd).2
  · intro t ht
    exact mem_filter.mpr ⟨mem_univ _, by
      rw [ZMod.val_natCast_of_lt (by have := mem_Ioc.mp ht; omega : t < N)]
      exact ht⟩
  · exact fun d _ => ZMod.natCast_zmod_val d
  · exact fun t ht => ZMod.val_natCast_of_lt (by have := mem_Ioc.mp ht; omega)
  intro d hd
  have hdt := mem_Ioc.mp (mem_filter.mp hd).2
  have hdl : d.val ≤ u.val := by omega
  have hdu : u.val+d.val < N := by omega
  have hdH : W*d.val ≤ 2*H := by
    have hm := Nat.mul_le_mul_left W hdt.2
    rw [show W*(2*h) = 2*(W*h) by ring] at hm
    omega
  have e₁ : W*(u.val-d.val)+(A+a-b) = A+W*u.val+a-(W*d.val+b) := by
    rw [Nat.mul_sub]
    have := Nat.mul_le_mul_left W hdl
    omega
  have e₂ : W*(u.val+d.val)+(A+a+b) = A+W*u.val+a+(W*d.val+b) := by ring
  have hl : gtR 4 N < A+W*u.val+a-(W*d.val+b) ∧ A+W*u.val+a-(W*d.val+b) ≤ N^2 := by omega
  have hu' : gtR 4 N < A+W*u.val+a+(W*d.val+b) ∧ A+W*u.val+a+(W*d.val+b) ≤ N^2 := by omega
  simp only [F,rowPrime,← hW,ZMod.val_sub hdl,ZMod.val_add_of_lt hdu,e₁,e₂,hl,hu',
    and_self,ite_true,ZMod.natCast_zmod_val]

private theorem row_cast_filtered
    (hW : W = gtW w) (hh : h = H/W) (hA : A = M-M % W-(2*h+2)*W)
    (hh20 : 20 ≤ h) (hN : 10*h < N) (hHX : 10*H ≤ X) (hXM : X ≤ M)
    (hMX : M ≤ 2*X) (hXN : 5*X ≤ N^2) (hr : gtR 4 N < h) (ha : a < W) (hb : b < W)
    (B : Finset ℕ) (hB : B ⊆ Ioc M (M+H)) (g : ZMod N → ℝ)
    (hg : ∀ d : ZMod N, d.val ∉ Ioc h (2*h) → g d = 0) (F : ℝ → ℝ) :
    (∑ m ∈ univ.filter (fun m : ZMod N => A+W*m.val+a ∈ B),
      F (∑ d : ZMod N, g d * rowPrime w N (A+a-b) (m-d) * rowPrime w N (A+a+b) (m+d))) =
      ∑ m ∈ B.filter (fun n => n % W=a), F (∑ t ∈ Ioc h (2*h), g (t:ZMod N) *
        (((W.totient:ℝ)/W) * weight (m-(W*t+b))) *
        (((W.totient:ℝ)/W) * weight (m+(W*t+b)))) := by
  obtain ⟨⟨l,hl⟩,hAW,hAM,hgeom⟩ := row_window_geometry hh hA hh20 hN hHX hXM ha
  have hw : 0 < W := by omega
  apply sum_bij (fun u _ => A+W*u.val+a)
  · intro u hu
    refine mem_filter.mpr ⟨(mem_filter.mp hu).2,?_⟩
    rw [hl,← Nat.mul_add,Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha]
  · intro x _ y _ hxy
    exact ZMod.val_injective N (Nat.eq_of_mul_eq_mul_left hw (by omega))
  · intro m hm
    obtain ⟨hmem,hrem⟩ := mem_filter.mp hm
    have hm' := mem_Ioc.mp (hB hmem)
    have hle : l ≤ m/W := (Nat.le_div_iff_mul_le hw).mpr (by rw [Nat.mul_comm,← hl];omega)
    let r := m/W-l
    have er : A+W*r+a = m := by
      have he := Nat.mod_add_div m W
      rw [hrem] at he
      have ht := Nat.mul_le_mul_left W hle
      dsimp [r]
      rw [hl,Nat.mul_sub]
      omega
    have hr' := (hgeom r (by rw [er];exact hB hmem)).2
    have hv : (r:ZMod N).val = r := ZMod.val_natCast_of_lt (by omega)
    refine ⟨(r:ZMod N),mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · rw [hv,er]; exact hmem
    · rw [hv,er]
  · intro u hu
    have hm := hB (mem_filter.mp hu).2
    obtain ⟨h₁,h₂⟩ := hgeom u.val hm
    exact congrArg F (row_inner_cast hW hh hHX hXM hMX hXN hr hb hAW u hm h₁ h₂ g hg)

theorem rowPrime_cast
    (hW : W = gtW w) (hh : h = H/W) (hA : A = M-M % W-(2*h+2)*W)
    (hh20 : 20 ≤ h) (hN : 10*h < N) (hHX : 10*H ≤ X) (hXM : X ≤ M)
    (hMX : M ≤ 2*X) (hXN : 5*X ≤ N^2) (hr : gtR 4 N < h) (ha : a < W) (hb : b < W)
    (B : Finset ℕ) (hB : B ⊆ Ioc M (M+H)) (g : ZMod N → ℝ)
    (hg : ∀ d : ZMod N, d.val ∉ Ioc h (2*h) → g d = 0) :
    (∑ m : ZMod N, ∑ d : ZMod N, g d * rowPrime w N (A+a-b) (m-d) *
      (if A+W*m.val+a ∈ B then (1:ℝ) else 0) * rowPrime w N (A+a+b) (m+d)) =
      ∑ m ∈ B.filter (fun n => n % W=a), ∑ t ∈ Ioc h (2*h), g (t:ZMod N) *
        (((W.totient:ℝ)/W) * weight (m-(W*t+b))) *
        (((W.totient:ℝ)/W) * weight (m+(W*t+b))) := by
  refine Eq.trans ?_ (row_cast_filtered hW hh hA hh20 hN hHX hXM hMX hXN hr ha hb B hB g hg id)
  rw [sum_filter]
  apply sum_congr rfl
  intro m _
  by_cases hm : A+W*m.val+a ∈ B <;> simp [hm]

theorem rowPrime_cast_abs
    (hW : W = gtW w) (hh : h = H/W) (hA : A = M-M % W-(2*h+2)*W)
    (hh20 : 20 ≤ h) (hN : 10*h < N) (hHX : 10*H ≤ X) (hXM : X ≤ M)
    (hMX : M ≤ 2*X) (hXN : 5*X ≤ N^2) (hr : gtR 4 N < h) (ha : a < W) (hb : b < W)
    (B : Finset ℕ) (hB : B ⊆ Ioc M (M+H)) (g : ZMod N → ℝ)
    (hg : ∀ d : ZMod N, d.val ∉ Ioc h (2*h) → g d = 0) :
    (∑ m ∈ B.filter (fun n => n % W=a), |∑ t ∈ Ioc h (2*h), g (t:ZMod N) *
        (((W.totient:ℝ)/W) * weight (m-(W*t+b))) *
        (((W.totient:ℝ)/W) * weight (m+(W*t+b)))|) ≤
      ∑ m : ZMod N, |∑ d : ZMod N, g d * rowPrime w N (A+a-b) (m-d) *
        rowPrime w N (A+a+b) (m+d)| := by
  rw [← row_cast_filtered hW hh hA hh20 hN hHX hXM hMX hXN hr ha hb B hB g hg abs]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => abs_nonneg _)

end PrimeHalfGap.Dispersion.RowForms
end

/- Dec12BlockTransfer.  -/
section
open Finset GreenTao
namespace PrimeHalfGap.Dispersion.RowForms

private noncomputable def Wdiff (W N h b : ℕ) (d : ZMod N) : ℝ :=
  if h < d.val ∧ d.val ≤ 2*h then ((W.totient:ℝ)/W)*weight (W*d.val+b) - 1 else 0

private theorem primeMask_le {w W h H X b N : ℕ}
    (hW : W = gtW w) (hh : h = H/W) (hHX : 10*H ≤ X)
    (hXN : 5*X ≤ N^2) (hr : gtR 4 N < h) (hb : b < W) (x : ZMod N) :
    let g := if h < x.val ∧ x.val ≤ 2*h then ((W.totient:ℝ)/W)*weight (W*x.val+b) else 0
    0 ≤ g ∧ g ≤ rowPrime w N b x := by
  have hw : 0 < W := by omega
  have hi : W*h ≤ H := by rw [hh]; exact Nat.mul_div_le H W
  have hwH : W ≤ H := (Nat.le_mul_of_pos_right W (by omega : 0 < h)).trans hi
  dsimp only
  split_ifs with hd
  · have hlo := Nat.le_mul_of_pos_left x.val hw
    have hhi := Nat.mul_le_mul_left W hd.2
    rw [show W*(2*h) = 2*(W*h) by ring] at hhi
    have hc : gtR 4 N < W*x.val+b ∧ W*x.val+b ≤ N^2 := by omega
    have he : rowPrime w N b x = ((W.totient:ℝ)/W)*weight (W*x.val+b) := by
      dsimp only [rowPrime]
      rw [← hW,ite_eq_left hc]
    rw [← he]
    exact ⟨rowPrime_nonneg ..,le_rfl⟩
  · exact ⟨le_rfl,rowPrime_nonneg ..⟩

private theorem normalize_block {w W N h b : ℕ} [NeZero N] (hW : W = gtW w)
    (hN : 10*h < N) (hb : b.Coprime W) (I : Finset ℕ) :
    (∑ m ∈ I, ∑ t ∈ Ioc h (2*h), gapTerm w m (W*t+b)) =
      (∑ m ∈ I, ∑ t ∈ Ioc h (2*h), Wdiff W N h b (t:ZMod N) *
        (((W.totient:ℝ)/W)*weight (m-(W*t+b))) *
        (((W.totient:ℝ)/W)*weight (m+(W*t+b)))) * (Wheel.normalizer w)^3 := by
  have hw : 0 < W := hW.symm ▸ TZPS.primorial_pos w
  have ht : 0 < W.totient := Nat.totient_pos.mpr hw
  have hm : Wheel.wheelModulus w = W := hW.symm
  rw [sum_mul]
  apply sum_congr rfl
  intro m _
  rw [sum_mul]
  apply sum_congr rfl
  intro t ht'
  have hc : (W*t+b).Coprime W := by
    rw [Nat.add_comm,Nat.coprime_add_mul_left_left]
    exact hb
  have htn : t < N := by have := mem_Ioc.mp ht'; omega
  rw [gapTerm,SmallInput.wheel_eq_cramer,Wheel.normalizer_eq_modulus_div_totient,hm,
    ite_eq_left hc,Wdiff,ZMod.val_natCast_of_lt htn,ite_eq_left (mem_Ioc.mp ht')]
  field_simp

theorem blockTransfer (γ : ℝ) (hγ : 0 < γ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ w₀ : ℕ, ∀ w ≥ w₀, ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N],
      N.Prime → N₀ ≤ N → ∀ {W h X M H a b : ℕ}, W = gtW w → h = H/W →
      20 ≤ h → 10*h < N → 10*H ≤ X → X ≤ M → M ≤ 2*X → 5*X ≤ N^2 →
      gtR 4 N < h → a < W → b < W → b.Coprime W →
      ∀ B : Finset ℕ, B ⊆ Ioc M (M+H) →
      CutSmall 3 N (fun d => if h < d.val ∧ d.val ≤ 2*h then
        ((W.totient:ℝ)/W)*weight (W*d.val+b) - 1 else 0) ε →
      (∑ m ∈ B.filter (fun m => m % W=a), ∑ t ∈ Ioc h (2*h), gapTerm w m (W*t+b)) ≤
        γ * (N:ℝ)^2 * (Wheel.normalizer w)^3 := by
  obtain ⟨ε,hε,w₀,hw⟩ := gap_prime_transfer γ hγ
  refine ⟨ε,hε,w₀,?_⟩
  intro w hw'
  obtain ⟨N₀,hp⟩ := hw w hw'
  refine ⟨N₀,?_⟩
  intro N _ hpr hn W h X M H a b hW hh hh20 hN hHX hXM hMX hXN hr ha hb hcop B hB hcut
  let A := M-M % W-(2*h+2)*W
  let g (d : ZMod N) := if h < d.val ∧ d.val ≤ 2*h then
    ((W.totient:ℝ)/W)*weight (W*d.val+b) else 0
  let r (d : ZMod N) := if h < d.val ∧ d.val ≤ 2*h then (1:ℝ) else 0
  let c (m : ZMod N) := if A+W*m.val+a ∈ B then (1:ℝ) else 0
  have eq (d : ZMod N) : g d - r d = Wdiff W N h b d := by
    unfold g r Wdiff
    split <;> simp
  have hg : CutSmall 3 N (fun d => g d - r d) ε := by
    simp_rw [eq]
    exact hcut
  have ht := hp N hpr hn ![b, A+a-b, 0, A+a+b] g r (rowPrime w N (A+a-b))
    c (rowPrime w N (A+a+b)) (primeMask_le hW hh hHX hXN hr hb)
    (fun x => by unfold r; split <;> norm_num)
    (fun x => ⟨rowPrime_nonneg .., le_rfl⟩)
    (fun x => by unfold c; split <;> norm_num)
    (fun x => ⟨rowPrime_nonneg .., le_rfl⟩) hg
  have hs (d : ZMod N) (hd : d.val ∉ Ioc h (2*h)) : Wdiff W N h b d = 0 :=
    ite_eq_right (fun h => hd (mem_Ioc.mpr h))
  have hcast := rowPrime_cast hW hh (show A = _ from rfl) hh20 hN hHX hXM hMX hXN hr ha hb
    B hB (Wdiff W N h b) hs
  simp only [eq,c] at ht
  have hpos : (0:ℝ) < (N:ℝ)^2 := pow_pos (Nat.cast_pos.mpr hpr.pos) _
  rw [hcast,abs_div,abs_of_pos hpos,div_le_iff₀ hpos] at ht
  rw [normalize_block hW hN hcop]
  apply mul_le_mul_of_nonneg_right ((le_abs_self _).trans ht)
  rw [Wheel.normalizer_eq_modulus_div_totient]
  positivity

end PrimeHalfGap.Dispersion.RowForms
end

/- Dec12MixedFinal.  -/
section
open Filter Finset HalfGapEuler
namespace PrimeHalfGap

theorem mixedUpper_proved : MixedUpper := by
  intro w hw ε hε
  let τ := ε/(2+Real.exp 3)
  have ht : 0 < τ := by dsimp [τ]; positivity
  have hB : 1 ≤ 192 := by decide
  filter_upwards [MovingScale.errors_eventually hB ht,(cutoff_growth hB).1.eventually_ge_atTop w,
    (cutoff_growth hB).2, Wheel.width_tendsto_atTop.eventually_ge_atTop 1,
    eventually_ge_atTop (16 : ℕ)] with X hx hz hzX hH h16
  intro M hM m hm
  let z := MovingScale.cutoff 192 X
  let k := MovingScale.depth X
  let H := width X
  have hn := Wheel.normalizer_bounds (z:=z) ((by decide : 1 ≤ 5).trans (hw.trans hz))
  have hmw : Wheel.normalizer w ≤ z :=
    (Wheel.normalizer_bounds (z:=w) (by omega)).2.trans (Nat.cast_le.mpr hz)
  have hprod : Wheel.normalizer w * Wheel.normalizer z ^ 2 ≤ (z:ℝ)^3 := by
    rw [show (z:ℝ)^3 = z*(z:ℝ)^2 by ring]
    exact mul_le_mul hmw (pow_le_pow_left₀ hn.1 hn.2 2) (sq_nonneg _) (Nat.cast_nonneg _)
  have hhn : (0:ℝ)<H := by exact_mod_cast (show 0 < H from hH)
  have h₁ : (z:ℝ)^3 * ((z:ℝ)+1)^6 /(2:ℝ)^k ≤ τ := hx.1
  have h₂ : (z:ℝ)^(k+3) ≤ τ*(H:ℝ) := (div_le_iff₀ hhn).mp hx.2
  have he : |pairedSieve w X m - (H : ℝ)*Wheel.Sieve.mixedModel w z m| ≤ ε*(H:ℝ) := by
    calc
      _ ≤ _ := Wheel.Sieve.mixed_count_error hw hz (mem_filter.mp hm).2
        (Wheel.centers_above_twice_width h16 hM hm) k
      _ ≤ (z:ℝ)^3 * (2*(H:ℝ)*((z:ℝ)+1)^6/(2:ℝ)^k + (z:ℝ)^k * Real.exp 3) :=
        mul_le_mul_of_nonneg_right hprod (by positivity)
      _ = 2*(H:ℝ)*((z:ℝ)^3*((z:ℝ)+1)^6/(2:ℝ)^k) + (z:ℝ)^(k+3)*Real.exp 3 := by
        rw [pow_add]; ring
      _ ≤ 2*(H:ℝ)*τ + (τ*(H:ℝ))*Real.exp 3 := add_le_add
        (mul_le_mul_of_nonneg_left h₁ (by positivity))
        (mul_le_mul_of_nonneg_right h₂ (Real.exp_nonneg _))
      _ = _ := by dsimp [τ]; field_simp
  have hb : Wheel.Sieve.mixedModel w z m ≤ localModel X m + 54/(w:ℝ)*Z X m :=
    Wheel.Sieve.mixedEuler_upper hw hz hzX m
  change pairedSieve w X m ≤ (H:ℝ) * (localModel X m + 54/(w:ℝ)*Z X m + ε)
  linarith only [(abs_le.mp he).2,mul_le_mul_of_nonneg_left hb hhn.le]

theorem frozen_of_coarse_gap (hg : CoarseGapUpper) : FrozenHalfGapStatement :=
  frozen_of_coarse hg mixedUpper_proved

end PrimeHalfGap
end

/- Dec12FinalReduction.  -/
section
open Finset Filter GreenTao
open scoped Classical
namespace PrimeHalfGap
open Dispersion.RowForms

def DyadicPrimeCut : Prop :=
  ∀ η : ℝ, 0 < η →
    ∃ w₀ : ℕ, 2 ≤ w₀ ∧ ∀ w ≥ w₀,
      ∃ H₀ : ℕ, 1 ≤ H₀ ∧ ∀ H ≥ H₀, ∀ (P : ℕ) [NeZero P], P.Prime →
        10*H < P → P ≤ 20*H → ∀ b : ℕ, b < gtW w → Nat.Coprime b (gtW w) →
        CutSmall 3 P (fun x => if H < x.val ∧ x.val ≤ 2*H then
          (Nat.totient (gtW w) : ℝ) / (gtW w : ℝ) * weight (gtW w*x.val+b) - 1
          else 0) η

private theorem sum_valid_blocks {C γ : ℝ} {w H N : ℕ} (hγ : 0 < γ)
    (hC : 0 < C) (B : Finset ℕ)
    (hscale : N ≤ 20*(H/Wheel.wheelModulus w))
    (hmass : (∑ a ∈ range (Wheel.wheelModulus w), ((goodRows w a).card:ℝ)) *
      (Wheel.normalizer w)^3 ≤ C*(Wheel.wheelModulus w:ℝ)^2)
    (hzero : ∀ a b, b < Wheel.wheelModulus w → b ∉ goodRows w a → gapBlock w H B a b = 0)
    (hbound : ∀ a, a < Wheel.wheelModulus w → ∀ b ∈ goodRows w a,
      gapBlock w H B a b ≤ γ * (N:ℝ)^2 * (Wheel.normalizer w)^3) :
    (∑ a ∈ range (Wheel.wheelModulus w), ∑ b ∈ range (Wheel.wheelModulus w), gapBlock w H B a b)
      ≤ (400*C*γ)*(H:ℝ)^2 := by
  let W := Wheel.wheelModulus w
  let D := (Wheel.normalizer w)^3
  have hrow (a : ℕ) (ha : a ∈ range W) :
      (∑ b ∈ range W, gapBlock w H B a b) ≤ (γ * (N:ℝ)^2) * ((goodRows w a).card*D) := by
    calc
      _ = ∑ b ∈ goodRows w a, gapBlock w H B a b := by
        symm
        exact sum_subset (filter_subset _ _) (fun b hb hn => hzero a b (mem_range.mp hb) hn)
      _ ≤ ∑ _b ∈ goodRows w a, γ * (N:ℝ)^2 * D := sum_le_sum (hbound a (mem_range.mp ha))
      _ = _ := by rw [sum_const,nsmul_eq_mul];ring
  have hs : N*W ≤ 20*H := calc
    _ ≤ (20*(H/W))*W := Nat.mul_le_mul_right W hscale
    _ ≤ _ := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)
  have hs' : (N:ℝ)*W ≤ 20*H := by exact_mod_cast hs
  apply (sum_le_sum hrow).trans
  rw [←mul_sum,←sum_mul]
  apply (mul_le_mul_of_nonneg_left hmass (by positivity : 0 ≤ γ * (N:ℝ)^2)).trans
  change γ * (N:ℝ)^2 * (C*(W:ℝ)^2) ≤ _
  calc
    _ = (γ*C)*((N:ℝ)*W)^2 := by ring
    _ ≤ (γ*C)*(20*(H:ℝ))^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hs' 2) (by positivity)
    _ = _ := by ring

theorem coarse_gap_of_dyadic (hd : DyadicPrimeCut) : CoarseGapUpper := by
  intro ε he
  obtain ⟨C,hC,hmass⟩ := residue_mass
  let γ := ε/(800*C)
  have hγ : 0 < γ := by dsimp [γ]; positivity
  obtain ⟨η,hη,w₁,htrans⟩ := blockTransfer γ hγ
  obtain ⟨w₂,_,hcut⟩ := hd η hη
  filter_upwards [eventually_ge_atTop (5:ℕ),eventually_ge_atTop w₁,eventually_ge_atTop w₂]
    with w hw h₁ h₂
  let W := Wheel.wheelModulus w
  obtain ⟨N₀,hN₀⟩ := htrans w h₁
  obtain ⟨H₀,_,hH₀⟩ := hcut w h₂
  filter_upwards [gap_geometry W (Wheel.wheelModulus_pos w) (max N₀ H₀),
    gap_boundary w hw (ε/2) (by positivity),
    Wheel.width_tendsto_atTop.eventually_ge_atTop W,
    Wheel.width_tendsto_atTop.eventually_gt_atTop w] with X geo bd hW hwH
  let H := width X
  let h := H/W
  obtain ⟨hx,h20,hk,N,hN,hlo,hhi,hsq,hr⟩ := geo
  let : NeZero N := ⟨hN.ne_zero⟩
  have hp : N₀ ≤ N := by omega
  have hcut' := hH₀ h ((le_max_right N₀ H₀).trans hk) N hN hlo hhi
  intro M hl hu B hB
  have hB' : B ⊆ Ioc M (M+H) := hB.trans (filter_subset _ _)
  have u (a : ℕ) (ha : a < W) (b : ℕ) (hb : b ∈ goodRows w a) :
      gapBlock w H B a b ≤ γ * (N:ℝ)^2 * (Wheel.normalizer w)^3 := by
    have hb' := mem_range.mp (mem_filter.mp hb).1
    have hc := goodRows_coprime hb
    exact hN₀ N hN hp (W:=W) (h:=h) (X:=X) (M:=M) (H:=H) (a:=a) (b:=b) rfl rfl
      h20 hlo hx hl hu hsq hr ha hb' hc B hB' (hcut' b hb' hc)
  have hz (a b : ℕ) (hb : b < W) (hb' : b ∉ goodRows w a) : gapBlock w H B a b = 0 :=
    block_zero B hB' hW hwH hx hl hb hb'
  have hall := sum_valid_blocks hγ hC B hhi (hmass w hw) hz u
  apply (bd M hl hu B hB).trans
  apply (add_le_add_left hall _).trans_eq
  dsimp only [H,γ]
  field_simp
  <;> ring

theorem frozen_of_prime_cut (hd : DyadicPrimeCut) : FrozenHalfGapStatement :=
  frozen_of_coarse_gap (coarse_gap_of_dyadic hd)

end PrimeHalfGap
end
