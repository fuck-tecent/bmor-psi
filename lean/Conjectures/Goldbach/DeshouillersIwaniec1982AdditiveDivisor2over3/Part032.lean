import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part031

section
namespace DiAdditiveResearch.Arithmetic
open Set Real Complex MeasureTheory HeathBrown1979
noncomputable section

/-- The modulus cancels from the comparison of the reciprocal and linear
slopes. This separation persists throughout the whole x integration. -/
def separatedBox (M R : ℝ) (g : ℕ) (k l : ℤ) : Prop :=
  0 ≤ (k:ℝ)*l ∨ 64*|(k:ℝ)| * M ≤ |(l:ℝ)| *g*R^2 ∨ 18*|(l:ℝ)| *g*R^2 ≤ |(k:ℝ)| * M

theorem physical_box_separation {M x A a R : ℝ} {g : ℕ} {k l : ℤ} (hg : 0 < g)
    (hA : 0 < A) (ha : 0 < a) (haA : a ≤ 2*A) (hM : 0 < M) (hR : 0 < R)
    (hx : x ∈ Icc (M/2) (4*M)) (hs : separatedBox M R g k l) :
    let u := -(k:ℝ)*x/((g:ℝ)*a)/R
    let b := (l:ℝ)/a*R
    boxOscillation M A R g k l ≤ 2*Real.pi*max |u| |b| ∧
      (u*b ≤ 0 ∨ 16*|u| ≤ |b| ∨ 9*|b| ≤ |u|) := by
  let U := -(k:ℝ)*x/((g:ℝ)*a)/R
  let B := (l:ℝ)/a*R
  let Z := max |U| |B|
  have hx0 : 0 < x := by linarith [hx.1]
  have hg0 : (0:ℝ) < g := Nat.cast_pos.mpr hg
  have hu : |U| = |(k:ℝ)| *x/((g:ℝ)*a*R) := by
    simp only [U,abs_div,abs_mul,abs_neg,abs_of_pos hx0,abs_of_pos hg0,abs_of_pos ha,abs_of_pos hR]; ring
  have hb : |B| = |(l:ℝ)| *R/a := by
    simp only [B,abs_mul,abs_div,abs_of_pos ha,abs_of_pos hR];ring
  have hz : 0 ≤ Z := (abs_nonneg U).trans (le_max_left ..)
  have uZ := le_max_left |U| |B|
  have bZ := le_max_right |U| |B|
  change |U| ≤ Z at uZ
  change |B| ≤ Z at bZ
  rw [hu,div_le_iff₀ (by positivity)] at uZ
  rw [hb,div_le_iff₀ ha] at bZ
  constructor
  · change max _ _ ≤ 2*Real.pi*Z
    have h4 : (4:ℝ)*Z ≤ 2*Real.pi*Z := mul_le_mul_of_nonneg_right (by linarith only [Real.pi_gt_three]) hz
    apply le_trans _ h4
    apply max_le
    · apply (div_le_iff₀ (by positivity)).mpr
      nlinarith only [uZ,mul_le_mul_of_nonneg_left hx.1 (abs_nonneg (k:ℝ)),
        mul_le_mul_of_nonneg_right haA (by positivity : 0 ≤ Z*(g:ℝ)*R)]
    · apply (div_le_iff₀ hA).mpr
      nlinarith only [bZ,mul_le_mul_of_nonneg_left haA hz,mul_nonneg hA.le hz]
  · change U*B ≤ 0 ∨ 16*|U| ≤ |B| ∨ 9*|B| ≤ |U|
    rcases hs with hk | hk | hk
    · left
      have eq : U*B = -((k:ℝ)*l)*(x/((g:ℝ)*a^2)) := by dsimp only [U,B]; field_simp <;> ring
      rw [eq]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk) (by positivity)
    · right; left
      rw [hu,hb]
      field_simp [hg0,ha,hR]
      nlinarith only [mul_le_mul_of_nonneg_left hx.2 (abs_nonneg (k:ℝ)),hk]
    · right; right
      rw [hu,hb]
      field_simp [hg0,ha,hR]
      nlinarith only [mul_le_mul_of_nonneg_left hx.1 (abs_nonneg (k:ℝ)),hk]

theorem separated_mode_power (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (W : ℝ → ℂ) (h g i a : ℕ) (k l : ℤ) (M R x T : ℝ),
      0 < g → 0 < a → 0 < M → 0 < R → x ∈ Icc (M/2) (4*M) →
      0 < T → T ≤ boxOscillation M (2^i) R g k l → separatedBox M R g k l →
      T^n * ‖(radialWeight i a:ℂ)*modeAt W h g a k l R x‖ ≤
        longitudinalSize W h g a x*(R*C) := by
  obtain ⟨C,hC,H⟩ := physical_nonstationary_boundary n
  refine ⟨C,hC,?_⟩
  intro W h g i a k l M R x T hg ha hM hR hx hT hbig hs
  have hL : 0 ≤ longitudinalSize W h g a x := add_nonneg (norm_nonneg _) (norm_nonneg _)
  by_cases hw : radialWeight i a = 0
  · simp only [hw,Complex.ofReal_zero,zero_mul,norm_zero,mul_zero]
    positivity
  letI : NeZero a := ⟨ha.ne'⟩
  let u := -(k:ℝ)*x/((g:ℝ)*a)
  let b := (l:ℝ)/a
  let Z := max |u/R| |b*R|
  have bounds := physical_box_separation hg (A:=(2:ℝ)^i) (by positivity) (Nat.cast_pos.mpr ha)
    (radialWeight_upper hw) hM hR hx hs
  have ht : T ≤ 2*Real.pi*Z := hbig.trans bounds.1
  have hZ : 0 < Z := pos_of_mul_pos_right (hT.trans_le ht) (by positivity)
  have H' := H W h g a R x u b hR hZ bounds.2
  let J := ∫ r in R/2..4*R, radialBoundary W h g a R x r * eC (u/r+b*r)
  have normle : ‖(radialWeight i a:ℂ)*modeAt W h g a k l R x‖ ≤ ‖J‖ := by
    simp only [modeAt,dif_neg (NeZero.ne a),dualMode,norm_mul]
    simp_rw [show ∀ r : ℝ, (l:ℝ)*r/(a:ℝ) = ((l:ℝ)/a)*r by intro r;ring]
    have h := norm_density_kl a (k*((h/g:ℕ):ℤ)) l
    rw [norm_mul] at h
    exact (mul_le_of_le_one_left (by positivity) (radialWeight_norm_le i a)).trans
      (mul_le_of_le_one_left (norm_nonneg J) h)
  exact (mul_le_mul (pow_le_pow_left₀ hT.le ht n) normle (norm_nonneg _) (by positivity)).trans H'
end
end DiAdditiveResearch.Arithmetic
end

section
namespace DiAdditiveResearch.Arithmetic
open Set Real Complex MeasureTheory HeathBrown1979
noncomputable section

theorem separated_block_power_saving {ν : ℝ} (hν : 0 < ν) (P : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (W : ℝ → ℂ), ContDiff ℝ 1 W → ∀ (h g i j : ℕ) (k l : ℤ) (M Δ B : ℝ),
      0 < g → 1 ≤ Δ → Δ ≤ M → (h:ℝ) ≤ M → 0 ≤ B →
      (∀ x ∈ Icc (M/2) (4*M), ‖W x‖ ≤ B) → (∀ x ∈ Icc (M/2) (4*M), Δ*‖deriv W x‖ ≤ B) →
      (i,j) ∈ radialGrid (weilDivisorLimit M h g) →
      M^ν ≤ boxOscillation M (2^i) (2^j) g k l → separatedBox M (2^j) g k l →
      ‖frequencyBlock W h g i (weilDivisorLimit M h g) M (2^j) k l‖ ≤ C*B/M^P := by
  obtain ⟨n,hn⟩ := exists_nat_ge (((P:ℝ)+3)/ν)
  have hn' : (P:ℝ)+3 ≤ ν*n := by simpa only [mul_comm ν (n:ℝ)] using (div_le_iff₀ hν).mp hn
  obtain ⟨D,hD,H⟩ := separated_mode_power n
  obtain ⟨E,hE,HE⟩ := longitudinal_size_uniform
  refine ⟨3360*D*E,by positivity,?_⟩
  intro W hW h g i j k l M Δ B hg hΔ hΔM hh hB hv hd hgrid hbig hs
  let N := weilDivisorLimit M h g
  let R := (2:ℝ)^j
  have hM := hΔ.trans hΔM
  have hm0 := zero_lt_one.trans_le hM
  have hT : 0 < M^ν := Real.rpow_pos_of_pos hm0 _
  have hp : M^(P+3) ≤ (M^ν)^n := by
    rw [← Real.rpow_mul_natCast hm0.le,← Real.rpow_natCast M (P+3)]
    apply Real.rpow_le_rpow_of_exponent_le hM
    simpa using hn'
  have hsq : (N:ℝ)^2 ≤ 20*M := (divisor_range_cost hM hh hg).1
  have hN : (N:ℝ) ≤ 20*M := by
    have hb : N ≤ N^2 := by cases N <;> simp [pow_two]
    exact (by exact_mod_cast hb : (N:ℝ) ≤ (N:ℝ)^2).trans hsq
  have hR : R ≤ 42*M := by
    have hb := (box_scale_size (Finset.mem_product.mp hgrid).2).2
    push_cast at hb; dsimp [R]; change (2:ℝ)^j ≤ 2*((N:ℝ)+1) at hb;linarith
  let G (x : ℝ) := ∑ a ∈ Finset.Icc 1 N, (radialWeight i a:ℂ)*modeAt W h g a k l R x
  let Y := (E*B)*(42*M*D)/M^(P+3)
  have hY : 0 ≤ Y := by dsimp only [Y]; positivity
  have each (x : ℝ) (hx : x ∈ Icc (M/2) (4*M)) (a : ℕ) (ha : a ∈ Finset.Icc 1 N) :
      ‖(radialWeight i a:ℂ)*modeAt W h g a k l R x‖ ≤ Y := by
    have hz := H W h g i a k l M R x (M^ν) hg (Finset.mem_Icc.mp ha).1 hm0 (by positivity) hx hT hbig hs
    have hsize := (HE W hW h g a hg (Finset.mem_Icc.mp ha).1 (one_pos.trans_le hΔ) hΔM hx.1 (hv x hx) (hd x hx)).trans
      (div_le_self (mul_nonneg hE.le hB) hΔ)
    apply (le_div_iff₀ (by positivity : 0 < M^(P+3))).mpr
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right hp (norm_nonneg _)).trans (hz.trans
      (mul_le_mul hsize (mul_le_mul_of_nonneg_right hR hD) (by positivity) (by positivity)))
  have hb (x : ℝ) (hx : x ∈ Icc (M/2) (4*M)) : ‖G x‖ ≤ 20*M*Y := by
    apply (norm_sum_le ..).trans
    apply (Finset.sum_le_sum (fun a ha => each x hx a ha)).trans
    simpa only [Finset.sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul] using mul_le_mul_of_nonneg_right hN hY
  have ans := intervalIntegral.norm_integral_le_of_norm_le_const (a:=M/2) (b:=4*M) (f:=G) (C:=20*M*Y)
    (by intro x hx;rw [uIoc_of_le (by linarith)] at hx;exact hb x ⟨hx.1.le,hx.2⟩)
  apply ans.trans
  rw [abs_of_nonneg (by linarith : 0 ≤ 4*M-M/2)]
  calc _ ≤ 20*M*Y*(4*M) := by gcongr;linarith
       _ = _ := by dsimp only [Y];rw [pow_add];field_simp [hm0.ne'];ring
end
end DiAdditiveResearch.Arithmetic
end

section
namespace DiAdditiveResearch.Arithmetic
open Set Real Complex MeasureTheory HeathBrown1979
noncomputable section

theorem real_transverse_count {M Δ η : ℝ} (hm : 1 ≤ M) (hΔ : 1 ≤ Δ) (he : η ≤ 1) {h g i j : ℕ}
    (hh : (h:ℝ) ≤ M) (hg : 0 < g) (hgM : (g:ℝ) ≤ M) (hs : (i,j) ∈ radialGrid (weilDivisorLimit M h g))
    {k : ℤ} (hk : k ∈ boxFrequencies (gridCutoff M Δ η g (i,j))) :
    let K := transverseCutoff M η (2^j) g i k
    ((Finset.Icc (-⌊K⌋) ⌊K⌋).card:ℝ) ≤ 1000000*M^5 := by
  let N := weilDivisorLimit M h g
  have hN : (N:ℝ) ≤ 20*M := (dual_box_counts hm hΔ he hh hg hgM).1
  have sc (t : ℕ) (ht : t ∈ radialScales N) : 2*(2:ℝ)^t ≤ 84*M := by
    have ht' := (box_scale_size ht).2
    push_cast at ht';linarith
  have hM4 := one_le_pow₀ (n:=4) hm
  have hM5 := one_le_pow₀ (n:=5) hm
  have hp := (Real.rpow_le_rpow_of_exponent_le hm he).trans_eq (Real.rpow_one _)
  have hden : 1 ≤ 2*Real.pi*Δ := by
    have ht : 1 ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
    exact ht.trans (le_mul_of_one_le_right (by positivity) hΔ)
  have hbox : gridCutoff M Δ η g (i,j) ≤ 7056*M^4 := by
    apply max_le (by linarith) _
    calc _ ≤ ((g:ℝ)*(2*2^i)*(2*2^j))*M^η := mul_le_mul_of_nonneg_right (div_le_self (by positivity) hden) (by positivity)
         _ ≤ M*(84*M)*(84*M)*M := mul_le_mul (mul_le_mul (mul_le_mul hgM (sc i (Finset.mem_product.mp hs).1)
           (by positivity) (by positivity)) (sc j (Finset.mem_product.mp hs).2) (by positivity) (by positivity)) hp (by positivity) (by positivity)
         _ = _ := by ring
  have kabs : |(k:ℝ)| ≤ 7056*M^4 := by
    apply le_trans _ hbox
    have hb := Finset.mem_Icc.mp (Finset.mem_erase.mp hk).2
    rw [← Int.cast_abs,←Int.le_floor,abs_le]
    exact ⟨by linarith [hb.1],hb.2⟩
  let K := transverseCutoff M η (2^j) g i k
  have hR : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
  have hπR : 1 ≤ 2*Real.pi*(2:ℝ)^j := by
    have hπ : 1 ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
    exact hπ.trans (le_mul_of_one_le_right (by positivity) hR)
  have hgR : 1 ≤ (g:ℝ)*((2:ℝ)^j)^2 := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hg) (one_le_pow₀ hR)
  have hk' : K ≤ 451584*M^5 := by
    refine max_le (by linarith) (max_le ?_ ?_)
    · apply (div_le_self (by positivity) hgR).trans
      calc 64*|(k:ℝ)| *M ≤ 64*(7056*M^4)*M := by gcongr
           _ = _ := by ring
    · apply (mul_le_mul (div_le_self (by positivity) hπR) hp (by positivity) (by positivity)).trans
      have ht := mul_le_mul_of_nonneg_right (sc i (Finset.mem_product.mp hs).1) (zero_le_one.trans hm)
      have h2 : M^2 ≤ M^5 := pow_le_pow_right₀ hm (by decide)
      nlinarith only [ht,h2,hM5]
  have hK : 0 ≤ K := zero_le_one.trans (le_max_left ..)
  apply (frequency_set_count (Finset.Icc (-⌊K⌋) ⌊K⌋) hK ?_).trans (by linarith only [hk',hM5])
  intro l hl
  rw [← Int.cast_abs,← Int.le_floor,abs_le]
  exact ⟨by linarith [(Finset.mem_Icc.mp hl).1],(Finset.mem_Icc.mp hl).2⟩

def largeSeparated (M T : ℝ) (g : ℕ) (s : ℕ × ℕ) (k l : ℤ) :=
  T < boxOscillation M (2^s.1) (2^s.2) g k l ∧ separatedBox M (2^s.2) g k l

theorem true_separated_portion {ν : ℝ} (hν : 0 < ν) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (W : ℝ → ℂ), ContDiff ℝ 1 W → ∀ (h : ℕ) (M Δ η B : ℝ), 1 ≤ Δ → Δ ≤ M →
      η ≤ 1 → (h:ℝ) ≤ M → 0 ≤ B → (∀ x ∈ Icc (M/2) (4*M), ‖W x‖ ≤ B) →
      (∀ x ∈ Icc (M/2) (4*M), Δ*‖deriv W x‖ ≤ B) →
      ‖modePortion W h M Δ η (largeSeparated M (M^ν))‖ ≤ C*h.divisors.card*B := by
  classical
  obtain ⟨D,hD,H⟩ := separated_block_power_saving hν 11
  refine ⟨4*484*15000*1000000*D,by positivity,?_⟩
  intro W hW h M Δ η B hΔ hΔM he hh hB hv hd
  have hm := hΔ.trans hΔM
  have hm0 := zero_lt_one.trans_le hm
  let E := D*B/M^11
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  let F (g : ℕ) (s : ℕ × ℕ) (k l : ℤ) := frequencyBlock W h g s.1 (weilDivisorLimit M h g) M (2^s.2) k l
  let L (g : ℕ) (s : ℕ × ℕ) (k : ℤ) :=
    let Y := transverseCutoff M η (2^s.2) g s.1 k
    (Finset.Icc (-⌊Y⌋) ⌊Y⌋).filter (largeSeparated M (M^ν) g s k)
  let Z := 484*M^2*(15000*M^4*(1000000*M^5*E))
  have row (g : ℕ) (hg : g ∈ h.divisors) :
      ‖∑ s ∈ radialGrid (weilDivisorLimit M h g), ∑ k ∈ boxFrequencies (gridCutoff M Δ η g s),
        (2*(Real.pi:ℂ)*I*k)⁻¹*∑ l ∈ L g s k,F g s k l‖ ≤ Z := by
    have hg0 := Nat.pos_of_mem_divisors hg
    have hgM : (g:ℝ) ≤ M := (by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr ⟨dvd_rfl,(Nat.mem_divisors.mp hg).2⟩)) (Nat.dvd_of_mem_divisors hg) : (g:ℝ) ≤ h).trans hh
    have counts := dual_box_counts hm hΔ he hh hg0 hgM
    have col (s : ℕ × ℕ) (hs : s ∈ radialGrid (weilDivisorLimit M h g)) (k : ℤ)
        (hk : k ∈ boxFrequencies (gridCutoff M Δ η g s)) :
        ‖(2*(Real.pi:ℂ)*I*k)⁻¹*∑ l ∈ L g s k,F g s k l‖ ≤ 1000000*M^5*E := by
      have hc : ((L g s k).card:ℝ) ≤ 1000000*M^5 :=
        (by
          dsimp only [L]
          exact_mod_cast Finset.card_filter_le _ _ : ((L g s k).card:ℝ) ≤
            ((Finset.Icc (-⌊transverseCutoff M η ((2:ℝ)^s.2) g s.1 k⌋) ⌊transverseCutoff M η ((2:ℝ)^s.2) g s.1 k⌋).card:ℝ)).trans
          (real_transverse_count hm hΔ he hh hg0 hgM hs hk)
      rw [norm_mul]
      refine (mul_le_mul (freq_coefficient_norm hk) (norm_sum_le ..) (norm_nonneg _) zero_le_one).trans ?_
      rw [one_mul]
      apply (Finset.sum_le_sum (g:=fun _ => E) (fun l hl =>
        H W hW h g s.1 s.2 k l M Δ B hg0 hΔ hΔM hh hB hv hd hs (Finset.mem_filter.mp hl).2.1.le
          (Finset.mem_filter.mp hl).2.2)).trans
      simpa only [Finset.sum_const,nsmul_eq_mul] using mul_le_mul_of_nonneg_right hc hE
    apply (norm_sum_le ..).trans
    apply (Finset.sum_le_sum (g:=fun _ => 15000*M^4*(1000000*M^5*E)) (fun s hs => (norm_sum_le ..).trans
      ((Finset.sum_le_sum (fun k hk => col s hs k hk)).trans (by
        simpa only [Finset.sum_const,nsmul_eq_mul] using mul_le_mul_of_nonneg_right (counts.2.2 s hs) (by positivity : 0 ≤ 1000000*M^5*E))))).trans
    simpa only [Finset.sum_const,nsmul_eq_mul,Z] using mul_le_mul_of_nonneg_right counts.2.1 (by positivity : 0 ≤ 15000*M^4*(1000000*M^5*E))
  unfold modePortion
  rw [norm_mul,Complex.norm_ofNat]
  apply (mul_le_mul_of_nonneg_left ((norm_sum_le ..).trans (Finset.sum_le_sum row)) (by norm_num : (0:ℝ) ≤ 4)).trans_eq
  simp only [Finset.sum_const,nsmul_eq_mul,Z,E]
  field_simp [hm0.ne'] <;> ring
end
end DiAdditiveResearch.Arithmetic
end
