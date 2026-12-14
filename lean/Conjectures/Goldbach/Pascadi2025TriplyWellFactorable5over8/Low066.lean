import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Prime045
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispSmall
import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Spectral022
import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Zero044
import Conjectures.Goldbach.Dyadic2kLitHighModulusSingleSmooth

-- Fixed-residue adaptation of LowGroup, LowSieve, LowPay, LowUnweighted.
section SourceLowGroup

open Finset Goldbach.Dyadic2k.HighModulus
open scoped Classical

namespace Pascal.Low

noncomputable section

def characters (f : ℕ) : Finset (DirichletCharacter ℂ f) :=
  univ.filter DirichletCharacter.IsPrimitive

def primitiveBlock (M N k f : ℕ) (B F : ℕ → ℝ) : ℝ :=
  ∑ χ ∈ characters f,
    ‖coprimeCharacterMoment χ k (Ioc M (2*M)) (fun n => (B n : ℂ))‖ *
      ‖coprimeCharacterMoment χ k (Ioc N (2*N)) (fun n => (F n : ℂ))‖

theorem primitiveBlock_nonneg (M N k f : ℕ) (B F : ℕ → ℝ) :
    0 ≤ primitiveBlock M N k f B F :=
  sum_nonneg fun _ _ => by positivity

private theorem kernel_eq_character {a q n : ℕ} (hq : 0 < q) (ha : a.Coprime q) :
    letI : NeZero q := ⟨hq.ne'⟩
    (hbKernel a q n : ℂ) = ((q.totient : ℂ)⁻¹) *
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => 1 < χ.conductor),
        χ (a : ZMod q)⁻¹ * χ (n : ZMod q) := by
  letI : NeZero q := ⟨hq.ne'⟩
  have ha' : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime _ _).mpr ha
  have hcop : IsUnit (n : ZMod q) ↔ n.Coprime q := ZMod.isUnit_iff_coprime _ _
  have he : (a : ZMod q) = (n : ZMod q) ↔ n % q = a % q := by
    rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq, eq_comm]
  have hφ : (q.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr hq).ne'
  rw [nonprincipal_character_sum ha' (n : ZMod q)]
  simp only [hbKernel, he, hcop]
  by_cases h : n % q = a % q <;> by_cases hn : n.Coprime q <;>
    simp [h, hn, hφ, mul_sub, apply_ite] <;> assumption

private theorem masked_induced {q f : ℕ} (hfq : f ∣ q)
    (ψ : DirichletCharacter ℂ f) (s : Finset ℕ) (B : ℕ → ℝ) :
    (∑ n ∈ s, (B n : ℂ) * TwinSwitch.Disp.induced f q ψ (n : ZMod q)) =
      coprimeCharacterMoment ψ (q/f) s (fun n => (B n : ℂ)) := by
  have hmul := Nat.mul_div_cancel' hfq
  generalize hk : q/f = k
  rw [hk] at hmul
  subst q
  simpa only [TwinSwitch.Disp.induced, dite_eq_left (dvd_mul_right f k)] using
    sum_changeLevel_natCast (j := k) ψ s (fun n => (B n : ℂ))

set_option maxHeartbeats 1800000 in
theorem rectangle_le_conductors {a q M N : ℕ} (hq : 0 < q) (ha : a.Coprime q)
    (B F : ℕ → ℝ) :
    |Pascal.Prime.rectangle a q M N B F| ≤
      (q.totient : ℝ)⁻¹ *
        ∑ f ∈ q.divisors.filter (fun f => 1 < f), primitiveBlock M N (q/f) f B F := by
  letI : NeZero q := ⟨hq.ne'⟩
  let S := (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => 1 < χ.conductor)
  let X (χ : DirichletCharacter ℂ q) := ∑ m ∈ Ioc M (2*M), (B m : ℂ) * χ (m : ZMod q)
  let Y (χ : DirichletCharacter ℂ q) := ∑ n ∈ Ioc N (2*N), (F n : ℂ) * χ (n : ZMod q)
  let Z (χ : DirichletCharacter ℂ q) := χ (a : ZMod q)⁻¹ * X χ * Y χ
  have he : (Pascal.Prime.rectangle a q M N B F : ℂ) =
      ((q.totient : ℂ)⁻¹) * ∑ χ ∈ S, Z χ := by
    unfold Pascal.Prime.rectangle
    push_cast
    simp_rw [kernel_eq_character hq ha, Nat.cast_mul, map_mul]
    unfold Z X Y
    simp only [mul_sum, sum_mul, S]
    simp_rw [← mul_sum]
    simp only [mul_sum, sum_mul]
    conv_lhs =>
      enter [2, m]
      rw [sum_comm]
    rw [sum_comm]
    apply sum_congr rfl
    intro χ _
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have heq : |Pascal.Prime.rectangle a q M N B F| =
      ‖(Pascal.Prime.rectangle a q M N B F : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [heq,he,norm_mul,norm_inv,Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold S
  rw [TwinSwitch.Disp.sum_by_conductor (d := q) (1 < ·) Z]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro f hf
  unfold primitiveBlock characters
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro ψ _
  have hfq := Nat.dvd_of_mem_divisors (mem_filter.mp hf).1
  unfold Z X Y
  rw [norm_mul,norm_mul, masked_induced hfq, masked_induced hfq]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right ((TwinSwitch.Disp.induced f q ψ).norm_le_one _) (norm_nonneg _)).trans_eq
      (one_mul _)) (norm_nonneg _)

set_option maxHeartbeats 1800000 in
theorem rectangles_le_primitive_blocks (a D M N : ℕ) (B F : ℕ → ℝ) :
    (∑ q ∈ (Icc 1 D).filter (fun q => q.Coprime a),
      |Pascal.Prime.rectangle a q M N B F|) ≤
    ∑ k ∈ Icc 1 D, (k.totient : ℝ)⁻¹ *
      (∑ f ∈ Icc 2 D, (f.totient : ℝ)⁻¹ * primitiveBlock M N k f B F) := by
  let W (q f : ℕ) := (q.totient : ℝ)⁻¹ * primitiveBlock M N (q/f) f B F
  have hW (q f : ℕ) : 0 ≤ W q f :=
    mul_nonneg (by positivity) (primitiveBlock_nonneg _ _ _ _ _ _)
  calc
    _ ≤ ∑ q ∈ (Icc 1 D).filter (fun q => q.Coprime a),
        ∑ f ∈ q.divisors.filter (fun f => 1 < f), W q f := by
      apply sum_le_sum
      intro q hq
      rw [← mul_sum]
      exact rectangle_le_conductors (mem_Icc.mp (mem_filter.mp hq).1).1
        (mem_filter.mp hq).2.symm B F
    _ ≤ ∑ q ∈ Icc 1 D, ∑ f ∈ (Icc 2 D).filter (fun f => f ∣ q), W q f := by
      apply (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sum_nonneg (fun _ _ => hW _ _))).trans
      apply sum_le_sum
      intro q hq
      apply sum_le_sum_of_subset_of_nonneg
      · intro f hf
        have hd := Nat.dvd_of_mem_divisors (mem_filter.mp hf).1
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_filter.mp hf).2,
          (Nat.le_of_dvd (mem_Icc.mp hq).1 hd).trans (mem_Icc.mp hq).2⟩, hd⟩
      · intro _ _ _
        exact hW _ _
    _ = ∑ f ∈ Icc 2 D, ∑ q ∈ (Icc 1 D).filter (fun q => f ∣ q), W q f := by
      simp only [sum_filter]
      rw [sum_comm]
    _ = ∑ f ∈ Icc 2 D, ∑ k ∈ Icc 1 (D/f), ((f*k).totient : ℝ)⁻¹ * primitiveBlock M N k f B F := by
      apply sum_congr rfl
      intro f hf
      have hf0 : 0 < f := by have := (mem_Icc.mp hf).1; omega
      refine sum_bij (fun q _ => q/f) ?_ ?_ ?_ ?_
      · intro q hq
        have hm := mem_Icc.mp (mem_filter.mp hq).1
        have hd := (mem_filter.mp hq).2
        exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hm.1 hd) hf0, Nat.div_le_div_right hm.2⟩
      · intro q hq q' hq' he
        rw [← Nat.mul_div_cancel' (mem_filter.mp hq).2, ← Nat.mul_div_cancel' (mem_filter.mp hq').2, he]
      · intro k hk
        have hm := mem_Icc.mp hk
        refine ⟨f*k, mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hf0 hm.1, ?_⟩,
          dvd_mul_right _ _⟩, Nat.mul_div_cancel_left _ hf0⟩
        exact (Nat.mul_le_mul_left f hm.2).trans (Nat.mul_div_le D f)
      · intro q hq
        unfold W
        rw [Nat.mul_div_cancel' (mem_filter.mp hq).2]
    _ ≤ ∑ f ∈ Icc 2 D, ∑ k ∈ Icc 1 D,
        (k.totient : ℝ)⁻¹ * ((f.totient : ℝ)⁻¹ * primitiveBlock M N k f B F) := by
      apply sum_le_sum
      intro f hf
      apply (sum_le_sum (g := fun k => (k.totient : ℝ)⁻¹ *
        ((f.totient : ℝ)⁻¹ * primitiveBlock M N k f B F)) ?_).trans
        (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl (Nat.div_le_self _ _))
          (fun k _ _ => mul_nonneg (by positivity) (mul_nonneg (by positivity)
            (primitiveBlock_nonneg M N k f B F))))
      intro k hk
      have hf0 : 0 < f := by have := (mem_Icc.mp hf).1; omega
      have hk0 : 0 < k := (mem_Icc.mp hk).1
      have h := Nat.totient_super_multiplicative k f
      rw [mul_comm k f] at h
      rw [← mul_assoc, ← mul_inv, ← Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right
        (inv_anti₀ (by exact_mod_cast Nat.mul_pos (Nat.totient_pos.mpr hk0) (Nat.totient_pos.mpr hf0))
          (by exact_mod_cast h)) (primitiveBlock_nonneg _ _ _ _ _ _)
    _ = _ := by
      simp only [mul_sum]
      rw [sum_comm]

end

end Pascal.Low

end SourceLowGroup

section SourceLowSieve

open Finset Filter Goldbach.Dyadic2k.HighModulus
open scoped Classical

namespace Pascal.Low

noncomputable section

abbrev energyPower : ℕ := Pascal.Zero.shortLogCost

theorem rectangle_energy {H M : ℕ} {B : ℕ → ℝ}
    (hH : 0 < H) (hM : 0 < M) (hMH : M ≤ H) (hlog : 5 ≤ Real.log H)
    (hB : ∀ n ∈ Ioc M (2*M), |B n| ≤ (Real.log H * (n.divisors.card : ℝ))^6) :
    ∑ n ∈ Ioc M (2*M), (B n)^2 ≤ 2*M*(Real.log H)^energyPower := by
  have h := Pascal.Zero.left_energy_six (K := 0) hH hlog hM hMH
    (F := B) ⟨hB, fun _ _ _ _ hp _ => by simpa using hp.one_lt.le⟩
  apply le_trans _ h
  unfold DistributionSieve.High.Zero.energy DistributionSieve.High.Zero.left
  apply sum_le_sum
  intro n hn
  have hn₀ := hM.trans (mem_Ioc.mp hn).1
  have hdiv : (1:ℝ) ≤ n.divisors.card := by
    exact_mod_cast (Finset.card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr hn₀.ne'⟩)
  rw [sq_abs]
  exact le_mul_of_one_le_right (sq_nonneg _) hdiv

theorem moment_l1 {f M k : ℕ} (χ : DirichletCharacter ℂ f) (B : ℕ → ℝ) :
    ‖coprimeCharacterMoment χ k (Ioc M (2*M)) (fun n => (B n : ℂ))‖ ≤
      ∑ n ∈ Ioc M (2*M), |B n| := by
  unfold coprimeCharacterMoment
  apply (norm_sum_le _ _).trans
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (filter_subset (fun n : ℕ => n.Coprime k) (Ioc M (2*M)))
    (f := fun n => |B n|) (fun _ _ _ => abs_nonneg _))
  apply sum_le_sum
  intro n _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (χ.norm_le_one _)

theorem moment_l1_energy {H M f k : ℕ} (χ : DirichletCharacter ℂ f) (B : ℕ → ℝ)
    (hl : 1 ≤ Real.log H)
    (hB : ∑ n ∈ Ioc M (2*M), (B n)^2 ≤ 2*M*(Real.log H)^energyPower) :
    ‖coprimeCharacterMoment χ k (Ioc M (2*M)) (fun n => (B n : ℂ))‖ ≤
      2*M*(Real.log H)^energyPower := by
  apply (moment_l1 χ B).trans
  have h := sq_sum_le_card_mul_sum_sq (s := Ioc M (2*M)) (f := fun n => |B n|)
  simp only [Nat.card_Ioc, show 2*M-M=M by omega, sq_abs] at h
  apply le_of_sq_le_sq _ (by positivity)
  refine h.trans ((mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg M)).trans ?_)
  have hp : 1 ≤ (Real.log H)^energyPower := one_le_pow₀ hl
  have he : (M:ℝ) ≤ 2*M*(Real.log H)^energyPower :=
    (show (M:ℝ) ≤ 2*M by linarith [Nat.cast_nonneg (α := ℝ) M]).trans (le_mul_of_one_le_right (by positivity) hp)
  rw [pow_two]
  exact mul_le_mul_of_nonneg_right he (by positivity)

set_option maxHeartbeats 1800000 in
theorem small_conductors {H M N k T J : ℕ} {B F : ℕ → ℝ}
    (hl : 1 ≤ Real.log H) (hk : 0 < k) (hkH : (k:ℝ) ≤ (H:ℝ)^2)
    (hT : (T:ℝ) ≤ (Real.log H)^J)
    (hB : ∑ n ∈ Ioc M (2*M), (B n)^2 ≤ 2*M*(Real.log H)^energyPower)
    (hSW : Pascal.Prime.SW H N J 2 J F) :
    (∑ f ∈ Icc 2 T, (f.totient : ℝ)⁻¹ * primitiveBlock M N k f B F) ≤
      (T:ℝ) * ((2*M*(Real.log H)^energyPower) * (N / (Real.log H)^J)) := by
  let C : ℝ := (2*M*(Real.log H)^energyPower) * (N / (Real.log H)^J)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hcard : # (Icc 2 T) ≤ T := by simp [Nat.card_Icc]
  calc
    _ ≤ ∑ _f ∈ Icc 2 T, C := by
      apply sum_le_sum
      intro f hf
      have hf0 : 0 < f := by have := (mem_Icc.mp hf).1; omega
      letI : NeZero f := ⟨hf0.ne'⟩
      have hφ : (0:ℝ) < f.totient := by exact_mod_cast Nat.totient_pos.mpr hf0
      have hcap : (f:ℝ) ≤ (Real.log H)^J :=
        (Nat.cast_le.mpr (mem_Icc.mp hf).2).trans hT
      have hsum : primitiveBlock M N k f B F ≤ (f.totient:ℝ) * C := by
        calc
          _ ≤ ∑ _χ : DirichletCharacter ℂ f, C := by
            apply (sum_le_sum (g := fun _ => C) ?_).trans
              (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => hC))
            intro χ hχ
            have hp := (mem_filter.mp hχ).2
            have hχ1 : χ ≠ 1 := by
              intro he
              have hc := DirichletCharacter.eq_one_iff_conductor_eq_one.mp he
              have h := (mem_Icc.mp hf).1
              change χ.conductor = f at hp
              omega
            exact mul_le_mul (moment_l1_energy χ B hl hB)
              (hSW f χ hχ1 hcap k N (2*N) hk hkH) (norm_nonneg _) (by positivity)
          _ = _ := by
            simp only [sum_const, nsmul_eq_mul, card_univ]
            rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
      exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hφ.le)).trans_eq
        (by rw [← mul_assoc, inv_mul_cancel₀ hφ.ne', one_mul])
    _ = (#(Icc 2 T) : ℝ) * C := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hC

def maskedWeight (k : ℕ) (C : ℕ → ℝ) (n : ℕ) : ℂ :=
  if n.Coprime k then (C n : ℂ) else 0

private theorem moment_eq_masked {f : ℕ} (χ : DirichletCharacter ℂ f) (k T : ℕ) (C : ℕ → ℝ) :
    coprimeCharacterMoment χ k (Ioc T (2*T)) (fun n => (C n : ℂ)) =
      ∑ n ∈ Ioc T (2*T), maskedWeight k C n * χ (n : ZMod f) := by
  unfold coprimeCharacterMoment
  rw [sum_filter]
  apply sum_congr rfl
  intro n _
  by_cases hn : n.Coprime k <;> simp [maskedWeight,hn]

private theorem masked_energy {M k : ℕ} {B : ℕ → ℝ} :
    ∑ n ∈ Ioc M (2*M), ‖maskedWeight k B n‖^2 ≤
      ∑ n ∈ Ioc M (2*M), (B n)^2 := by
  apply sum_le_sum
  intro n _
  unfold maskedWeight
  split_ifs
  · simp [Complex.norm_real, Real.norm_eq_abs]
  · simpa using sq_nonneg (B n)

set_option maxHeartbeats 1800000 in
theorem dyadic_primitiveBlock {H M N k R : ℕ} {B F : ℕ → ℝ}
    (hl : 1 ≤ Real.log H) (hR : 0 < R)
    (hB : ∑ n ∈ Ioc M (2*M), (B n)^2 ≤ 2*M*(Real.log H)^energyPower)
    (hF : ∑ n ∈ Ioc N (2*N), (F n)^2 ≤ 2*N*(Real.log H)^energyPower) :
    (∑ f ∈ Ioc R (2*R), primitiveBlock M N k f B F) ≤
      8*(Real.log H)^energyPower *
        (((M:ℝ)+(R:ℝ)*Real.sqrt M)*((N:ℝ)+(R:ℝ)*Real.sqrt N)) := by
  let K (T : ℕ) (C : ℕ → ℝ) (f : ℕ) :=
    ∑ χ ∈ characters f, ‖coprimeCharacterMoment χ k (Ioc T (2*T)) (fun n => (C n : ℂ))‖^2
  have hK (T : ℕ) (C : ℕ → ℝ)
      (hC : ∑ n ∈ Ioc T (2*T), (C n)^2 ≤ 2*T*(Real.log H)^energyPower) :
      (∑ f ∈ Ioc R (2*R), K T C f) ≤
        (8*(Real.log H)^energyPower) * ((T:ℝ)+(R:ℝ)*Real.sqrt T)^2 := by
    have hsub : Ioc R (2*R) ⊆ Icc 1 (2*R) :=
      fun _ hf => mem_Icc.mpr ⟨hR.trans_le (mem_Ioc.mp hf).1.le, (mem_Ioc.mp hf).2⟩
    have h0 (f : ℕ) : 0 ≤ K T C f := sum_nonneg fun _ _ => sq_nonneg _
    have hls := SwitchSqrt.mult_large_sieve_Ioc (2*R) T (2*T) (by omega) (maskedWeight k C)
    have henergy := (masked_energy (M:=T) (k:=k) (B:=C)).trans hC
    simp only [show 2*T-T=T by omega] at hls
    simp_rw [← sum_filter] at hls
    have hx := (sum_le_sum_of_subset_of_nonneg hsub (fun f _ _ => h0 f)).trans
      (show (∑ f ∈ Icc 1 (2*R), K T C f) ≤ _ from by
        simpa only [K,characters,moment_eq_masked] using hls)
    calc
      _ ≤ (Real.pi*T+((2*R:ℕ):ℝ)^2)*(2*T*(Real.log H)^energyPower) :=
        hx.trans (mul_le_mul_of_nonneg_left henergy (by positivity))
      _ ≤ (4*T+4*(R:ℝ)^2)*(2*T*(Real.log H)^energyPower) := by
        push_cast
        have hh := mul_le_mul_of_nonneg_right Real.pi_lt_four.le (Nat.cast_nonneg (α := ℝ) T)
        nlinarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ 2*T*(Real.log H)^energyPower by positivity)]
      _ ≤ _ := by
        have he : (T:ℝ)^2 + (R:ℝ)^2*T ≤ ((T:ℝ)+R*Real.sqrt T)^2 := by
          rw [add_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg T)]
          linarith only [show 0 ≤ 2*(T:ℝ)*(R*Real.sqrt T) by positivity]
        convert mul_le_mul_of_nonneg_left he (show 0 ≤ 8*(Real.log H)^energyPower by positivity) using 1 <;> ring
  have hg (f : ℕ) : (primitiveBlock M N k f B F)^2 ≤ K M B f * K N F f := by
    unfold primitiveBlock K
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul
    · exact fun _ _ => sq_nonneg _
    · exact fun _ _ => sq_nonneg _
    · exact fun _ _ => le_of_eq (by ring)
  have hn (T : ℕ) (C : ℕ → ℝ) : 0 ≤ ∑ f ∈ Ioc R (2*R), K T C f :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hsq :
      (∑ f ∈ Ioc R (2*R), primitiveBlock M N k f B F)^2 ≤
        (∑ f ∈ Ioc R (2*R), K M B f) * (∑ f ∈ Ioc R (2*R), K N F f) := by
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul
    · exact fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
    · exact fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
    · exact fun f _ => hg f
  apply le_of_sq_le_sq _ (by positivity)
  refine hsq.trans ((mul_le_mul (hK M B hB) (hK N F hF) (hn N F) (by positivity)).trans_eq ?_)
  ring

end

end Pascal.Low

end SourceLowSieve

section SourceLowPay

open Finset Filter
open scoped Classical

namespace Pascal.Low

noncomputable section

private lemma sum_biUnion_le_sum {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion : ∑ b ∈ t a ∪ s.biUnion t, f b ≤ (∑ b ∈ t a, f b) + ∑ b ∈ s.biUnion t, f b := by
      have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      have hnn : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := Finset.sum_nonneg (fun b _ => hf b)
      linarith
    linarith

private theorem dyadic_cover {F₀ D₀ : ℕ} (hF₀ : 0 < F₀) :
    Ioc F₀ D₀ ⊆
      ((range (Nat.log 2 D₀ + 1)).filter (fun j => 2 ^ j * F₀ ≤ D₀)).biUnion
        (fun j => Ioc (2 ^ j * F₀) (2 * (2 ^ j * F₀))) := by
  intro f hf
  have hf1 : F₀ < f := (Finset.mem_Ioc.mp hf).1
  have hf2 : f ≤ D₀ := (Finset.mem_Ioc.mp hf).2
  let j := Nat.log 2 ((f - 1) / F₀)
  have hq_ne : (f - 1) / F₀ ≠ 0 := (Nat.div_pos (by omega) (by omega)).ne'
  have hj_le : j ≤ Nat.log 2 D₀ := Nat.log_mono_right ((Nat.div_le_self (f - 1) F₀).trans (by omega))
  have hlo : 2 ^ j ≤ (f - 1) / F₀ := Nat.pow_log_le_self 2 hq_ne
  have hhi : (f - 1) / F₀ < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have h2jF : 2 ^ j * F₀ < f := by
    have h1 : 2 ^ j * F₀ ≤ ((f - 1) / F₀) * F₀ := Nat.mul_le_mul_right F₀ hlo
    have h2 : ((f - 1) / F₀) * F₀ ≤ f - 1 := Nat.div_mul_le_self (f - 1) F₀
    omega
  refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩,
    Finset.mem_Ioc.mpr ⟨h2jF, ?_⟩⟩
  have h1 : (f - 1) / F₀ + 1 ≤ 2 ^ (j + 1) := by omega
  have h2 : f - 1 < ((f - 1) / F₀ + 1) * F₀ := by
    have := Nat.div_add_mod (f - 1) F₀
    have := Nat.mod_lt (f - 1) (by omega : 0 < F₀)
    rw [add_mul, one_mul, mul_comm F₀] at *
    omega
  have h3 : ((f - 1) / F₀ + 1) * F₀ ≤ 2 ^ (j + 1) * F₀ := Nat.mul_le_mul_right F₀ h1
  have h4 : 2 ^ (j + 1) * F₀ = 2 * (2 ^ j * F₀) := by ring
  omega
set_option maxHeartbeats 1800000 in
theorem large_conductors {H M N k D T : ℕ} {B F : ℕ → ℝ}
    (hl : 1 ≤ Real.log H) (hD : D ≤ H) (hT : 0 < T)
    (hB : ∑ n ∈ Ioc M (2*M), (B n)^2 ≤ 2*M*(Real.log H)^energyPower)
    (hF : ∑ n ∈ Ioc N (2*N), (F n)^2 ≤ 2*N*(Real.log H)^energyPower) :
    (∑ f ∈ Ioc T D, (f.totient : ℝ)⁻¹ * primitiveBlock M N k f B F) ≤
      (Nat.log 2 D + 1 : ℕ) * (40*(Real.log H)^(energyPower+1)) *
        ((M:ℝ)*N/T + M*Real.sqrt N + N*Real.sqrt M + D*(Real.sqrt M*Real.sqrt N)) := by
  let V := (range (Nat.log 2 D + 1)).filter (fun j => 2 ^ j * T ≤ D)
  let g (f : ℕ) := (f.totient:ℝ)⁻¹ * primitiveBlock M N k f B F
  let C := 40*(Real.log H)^(energyPower+1) *
    ((M:ℝ)*N/T + M*Real.sqrt N + N*Real.sqrt M + D*(Real.sqrt M*Real.sqrt N))
  have hnon (f : ℕ) : 0 ≤ g f := mul_nonneg (by positivity) (primitiveBlock_nonneg _ _ _ _ _ _)
  have hC : 0 ≤ C := by unfold C; positivity
  calc
    _ ≤ ∑ f ∈ V.biUnion (fun j => Ioc (2^j*T) (2*(2^j*T))), g f :=
      sum_le_sum_of_subset_of_nonneg (dyadic_cover hT) (fun f _ _ => hnon f)
    _ ≤ ∑ j ∈ V, ∑ f ∈ Ioc (2^j*T) (2*(2^j*T)), g f :=
      sum_biUnion_le_sum _ _ g hnon
    _ ≤ ∑ _j ∈ V, C := by
      apply sum_le_sum
      intro j hj
      let R := 2^j*T
      have hR : 0 < R := Nat.mul_pos (by positivity) hT
      have hRT : T ≤ R := le_mul_of_one_le_left (Nat.zero_le T) (Nat.one_le_two_pow)
      have hRD : R ≤ D := (mem_filter.mp hj).2
      have hRr : 0 < (R:ℝ) := Nat.cast_pos.mpr hR
      have hφ (f : ℕ) (hf : f ∈ Ioc R (2*R)) : (f.totient:ℝ)⁻¹ ≤ 5*(Real.log H)/R := by
        have hf₁ : 1 ≤ f := hR.trans_le (mem_Ioc.mp hf).1.le
        have hf₀ : 0 < (f:ℝ) := Nat.cast_pos.mpr hf₁
        have hfR : (R:ℝ) ≤ f := by exact_mod_cast (mem_Ioc.mp hf).1.le
        have hfH : (f:ℝ) ≤ 2*H := by
          exact_mod_cast (mem_Ioc.mp hf).2.trans (Nat.mul_le_mul_left 2 (hRD.trans hD))
        have hH₀ : 0 < (H:ℝ) := by linarith only [hf₀,hfH]
        have hlog := Real.log_le_log hf₀ hfH
        rw [Real.log_mul (by norm_num) hH₀.ne'] at hlog
        have hh := SwitchSqrt.div_totient_le_two_log_add_one f hf₁
        have hl2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
        apply (le_div_iff₀ hRr).mpr
        calc
          _ ≤ (f.totient:ℝ)⁻¹ * f := mul_le_mul_of_nonneg_left hfR (by positivity)
          _ = (f:ℝ)/f.totient := by ring
          _ ≤ _ := by linarith
      calc
        _ ≤ (5 * Real.log H / R) * ∑ f ∈ Ioc R (2*R), primitiveBlock M N k f B F := by
          rw [mul_sum]
          apply sum_le_sum
          intro f hf
          exact mul_le_mul_of_nonneg_right (hφ f hf) (primitiveBlock_nonneg _ _ _ _ _ _)
        _ ≤ (5 * Real.log H / R) * (8*(Real.log H)^energyPower *
              (((M:ℝ)+(R:ℝ)*Real.sqrt M)*((N:ℝ)+(R:ℝ)*Real.sqrt N))) :=
          mul_le_mul_of_nonneg_left (dyadic_primitiveBlock hl hR hB hF) (by positivity)
        _ = 40*(Real.log H)^(energyPower+1) *
            ((M:ℝ)*N/R + M*Real.sqrt N + N*Real.sqrt M + R*(Real.sqrt M*Real.sqrt N)) := by
          rw [pow_succ]
          field_simp
          <;> ring
        _ ≤ C := by
          unfold C
          have hs := div_le_div_of_nonneg_left (show 0 ≤ (M:ℝ)*N by positivity)
            (Nat.cast_pos.mpr hT) (Nat.cast_le.mpr hRT)
          gcongr
    _ = (V.card:ℝ) * C := by simp
    _ ≤ _ := by
      have hc : V.card ≤ Nat.log 2 D + 1 := (card_filter_le _ _).trans_eq (card_range _)
      have h := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hC
      exact h.trans_eq (by dsimp [C]; ring)

end

end Pascal.Low

end SourceLowPay

section SourceLowUnweighted

open Finset Filter
open SingleSmoothHighModulus.Task3Boundary (L reciprocal_polylog)
open scoped Classical

namespace Pascal.Low

noncomputable section

def moduli (a H : ℕ) (δ : ℝ) : Finset ℕ :=
  (Icc 1 ⌊(H:ℝ)^(1/2-δ)⌋₊).filter (fun q => q.Coprime a)

def conductorCut (A : ℕ) : ℕ := A + energyPower + 5

set_option maxHeartbeats 2000000 in
private theorem conductor_sum_bound {H M N D T p k : ℕ} {B F : ℕ → ℝ} {ℓ : ℝ}
    (heq : ℓ = Real.log H) (hl₁ : 1 ≤ ℓ) (hDH : D ≤ H) (hk : k ∈ Icc 1 D)
    (hT : 1 ≤ T) (hTu : (T:ℝ) ≤ ℓ^p) (hXMN : (M:ℝ)*N ≤ H) (hx : (1:ℝ) ≤ H)
    (hb : (∑ n ∈ Ioc M (2*M), (B n)^2) ≤ 2*M*ℓ^energyPower)
    (hf : (∑ n ∈ Ioc N (2*N), (F n)^2) ≤ 2*N*ℓ^energyPower)
    (hSW : Pascal.Prime.SW H N (2*p) 2 (2*p) F)
    (hlg : ((Nat.log 2 D + 1 : ℕ):ℝ) ≤ 4*ℓ)
    (hsum : (M:ℝ)*N/T + M*Real.sqrt N + N*Real.sqrt M + D*(Real.sqrt M*Real.sqrt N) ≤
      5*H/ℓ^p) :
    (∑ f ∈ Icc 2 D, (f.totient:ℝ)⁻¹ * primitiveBlock M N k f B F) ≤
      900 * H * ℓ^(energyPower+2) / ℓ^p := by
  subst ℓ
  let ℓ := Real.log H
  have hkl : (k:ℝ) ≤ (H:ℝ)^2 :=
    (Nat.cast_le.mpr ((mem_Icc.mp hk).2.trans hDH)).trans (by simpa only [pow_one] using
      (pow_le_pow_right₀ hx (show 1 ≤ (2:ℕ) by decide)))
  have htJ : (T:ℝ) ≤ ℓ^(2*p) :=
    hTu.trans (pow_le_pow_right₀ hl₁ (by omega))
  have hsmall := small_conductors hl₁ (mem_Icc.mp hk).1 hkl htJ hb hSW
  have hlarge := large_conductors (k:=k) hl₁ hDH hT hb hf
  let g (f : ℕ) := (f.totient:ℝ)⁻¹ * primitiveBlock M N k f B F
  have hn (f : ℕ) : 0 ≤ g f := mul_nonneg (by positivity) (primitiveBlock_nonneg _ _ _ _ _ _)
  have hsplit : ∑ f ∈ Icc 2 D, g f ≤ (∑ f ∈ Icc 2 T, g f)+(∑ f ∈ Ioc T D, g f) := by
    have hc : Icc 2 D ⊆ Icc 2 T ∪ Ioc T D := by
      intro f hf
      obtain ⟨hf1,hf2⟩ := mem_Icc.mp hf
      by_cases hft : f ≤ T
      · exact mem_union.mpr (Or.inl (mem_Icc.mpr ⟨hf1,hft⟩))
      · exact mem_union.mpr (Or.inr (mem_Ioc.mpr ⟨lt_of_not_ge hft,hf2⟩))
    apply (sum_le_sum_of_subset_of_nonneg hc (fun f _ _ => hn f)).trans
    rw [sum_union]
    exact disjoint_left.mpr (fun _ ha hb => (mem_Ioc.mp hb).1.not_ge (mem_Icc.mp ha).2)
  have hs : (∑ f ∈ Icc 2 T, g f) ≤ 2*H*ℓ^energyPower/ℓ^p := by
    apply hsmall.trans
    calc
      _ ≤ ℓ^p * ((2*M*ℓ^energyPower) * (N/ℓ^(2*p))) := by gcongr
      _ = 2*((M:ℝ)*N)*ℓ^energyPower/ℓ^p := by
        rw [mul_comm 2 p, pow_mul]
        field_simp
      _ ≤ _ := by gcongr
  have hla : (∑ f ∈ Ioc T D, g f) ≤ 800*H*ℓ^(energyPower+2)/ℓ^p := by
    apply hlarge.trans
    calc
      _ ≤ (4*ℓ)*(40*ℓ^(energyPower+1))*(5*H/ℓ^p) := by gcongr
      _ = _ := by rw [show energyPower+2 = (energyPower+1)+1 by omega,pow_succ]; ring
  exact hsplit.trans ((add_le_add hs hla).trans (by
    have he : 2*H*ℓ^energyPower/ℓ^p ≤ 100*H*ℓ^(energyPower+2)/ℓ^p := by
      have hp' := pow_le_pow_right₀ hl₁ (show energyPower ≤ energyPower+2 by omega)
      gcongr
      norm_num
    have hc : 100*H*ℓ^(energyPower+2)/ℓ^p + 800*H*ℓ^(energyPower+2)/ℓ^p =
        900*H*ℓ^(energyPower+2)/ℓ^p := by
      generalize ℓ^(energyPower+2) = u
      generalize ℓ^p = v
      ring
    exact (add_le_add_left he (800*H*ℓ^(energyPower+2)/ℓ^p)).trans_eq hc))

set_option maxHeartbeats 2000000 in
private theorem arithmetic_sum_bound {p P H M N : ℕ} {δ : ℝ} (hδ₁ : δ ≤ 1/10000)
    (hx : (1:ℝ) ≤ H) (hl₁ : 1 ≤ Real.log H)
    (hp : Real.log H ^ p ≤ (H:ℝ)^δ)
    (hP : Real.log H ^ P ≤ (H:ℝ)^(1/8:ℝ))
    (hN : 1 ≤ N) (hNlo : (H:ℝ)^(59/1000:ℝ) ≤ N)
    (hNhi : (N:ℝ) ≤ (H:ℝ)^(3/8:ℝ)) (hMN : M*N ≤ H)
    (hNM : (H:ℝ)/Real.log H ^ P ≤ (M:ℝ)*N) :
    let ℓ := Real.log H
    let D := ⌊(H:ℝ)^(1/2-δ)⌋₊
    let T := ⌊ℓ^p⌋₊
    (M:ℝ)*N/T + M*Real.sqrt N + N*Real.sqrt M + D*(Real.sqrt M*Real.sqrt N) ≤
      5*H/ℓ^p := by
  intro ℓ D T
  have hx₀ := zero_lt_one.trans_le hx
  have hT : 1 ≤ T := Nat.le_floor (by simpa using one_le_pow₀ hl₁ : _)
  have hT₀ : 0 < (T:ℝ) := Nat.cast_pos.mpr hT
  have hTl : ℓ^p ≤ 2*(T:ℝ) := by
    have h := Nat.lt_floor_add_one (ℓ^p)
    change ℓ^p < (T:ℝ)+1 at h
    linarith [show (1:ℝ) ≤ T by exact_mod_cast hT]
  have hXMN : (M:ℝ)*N ≤ H := by exact_mod_cast hMN
  have hMδ : (H:ℝ)^(2*δ) ≤ M := by
    have hgood : (H:ℝ)^(2*δ) * (Real.log H)^P * N ≤ H := by
      calc
        _ ≤ (H:ℝ)^(2*δ) * (H:ℝ)^(1/8:ℝ) * (H:ℝ)^(3/8:ℝ) := by gcongr
        _ = (H:ℝ)^(2*δ+1/8+3/8) := by rw [← Real.rpow_add hx₀, ← Real.rpow_add hx₀]
        _ ≤ _ := by
          simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx (show 2*δ+1/8+3/8 ≤ 1 by linarith)
    have h : (H:ℝ)^(2*δ) * N ≤ (H:ℝ)/(Real.log H)^P := by
      apply (le_div_iff₀ (show 0 < (Real.log H)^P by positivity)).2
      convert hgood using 1 <;> ring
    exact le_of_mul_le_mul_right (h.trans hNM) (Nat.cast_pos.mpr hN)
  have hNδ : (H:ℝ)^(2*δ) ≤ N :=
    (Real.rpow_le_rpow_of_exponent_le hx (show 2*δ ≤ 59/1000 by linarith)).trans hNlo
  have hroot (Y : ℕ) (hY : (H:ℝ)^(2*δ) ≤ Y) :
      (H:ℝ)^δ ≤ Real.sqrt (Y:ℝ) := by
    apply Real.le_sqrt_of_sq_le
    convert hY using 1
    rw [← Real.rpow_mul_natCast hx₀.le]
    congr 1
    push_cast
    ring
  have hMX := hp.trans (hroot M hMδ)
  have hNX := hp.trans (hroot N hNδ)
  have hDHroot : (D:ℝ) * Real.sqrt H ≤ (H:ℝ)/ℓ^p := by
    have hd : (D:ℝ) ≤ (H:ℝ)^(1/2-δ) := Nat.floor_le (by positivity)
    calc
      _ ≤ (H:ℝ)^(1/2-δ) * Real.sqrt H := mul_le_mul_of_nonneg_right hd (Real.sqrt_nonneg _)
      _ = (H:ℝ)/(H:ℝ)^δ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx₀, show 1/2-δ+1/2=1-δ by ring,
          Real.rpow_sub hx₀, Real.rpow_one]
      _ ≤ _ := div_le_div_of_nonneg_left (Nat.cast_nonneg H) (by positivity) hp
  have hA₁ : (M:ℝ)*N/T ≤ 2*H/ℓ^p := by
    apply (div_le_div_iff₀ hT₀ (by positivity : 0 < ℓ^p)).mpr
    convert mul_le_mul hXMN hTl (by positivity) (by positivity) using 1 <;> ring
  have hA₂ : (M:ℝ)*Real.sqrt N ≤ (H:ℝ)/ℓ^p := by
    apply (le_div_iff₀ (by positivity : 0 < ℓ^p)).mpr
    calc
      _ ≤ (M:ℝ)*Real.sqrt N*Real.sqrt N := by gcongr
      _ ≤ H := by rw [mul_assoc,Real.mul_self_sqrt (Nat.cast_nonneg N)]; exact hXMN
  have hA₃ : (N:ℝ)*Real.sqrt M ≤ (H:ℝ)/ℓ^p := by
    apply (le_div_iff₀ (by positivity : 0 < ℓ^p)).mpr
    calc
      _ ≤ (N:ℝ)*Real.sqrt M*Real.sqrt M := by gcongr
      _ ≤ H := by rw [mul_assoc,Real.mul_self_sqrt (Nat.cast_nonneg M),mul_comm]; exact hXMN
  have hA₄ : (D:ℝ)*(Real.sqrt M*Real.sqrt N) ≤ (H:ℝ)/ℓ^p := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg M)]
    exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hXMN) (Nat.cast_nonneg D)).trans hDHroot
  show (M:ℝ)*N/T + M*Real.sqrt N + N*Real.sqrt M + D*(Real.sqrt M*Real.sqrt N) ≤
      5*H/ℓ^p
  exact
    (add_le_add (add_le_add (add_le_add hA₁ hA₂) hA₃) hA₄).trans_eq (by ring)

set_option maxHeartbeats 3000000 in
private theorem unweighted_at {a A P H M N : ℕ} {δ : ℝ} {B F : ℕ → ℝ}
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1/10000) (hH : 2 ≤ H) (hl : 4000 ≤ Real.log H)
    (hp : Real.log H ^ conductorCut A ≤ (H:ℝ)^δ)
    (hP : Real.log H ^ P ≤ (H:ℝ)^(1/8:ℝ))
    (hM : 1 ≤ M) (hN : 1 ≤ N) (hNlo : (H:ℝ)^(59/1000:ℝ) ≤ N)
    (hNhi : (N:ℝ) ≤ (H:ℝ)^(3/8:ℝ)) (hMN : M*N ≤ H)
    (hNM : (H:ℝ)/Real.log H ^ P ≤ (M:ℝ)*N)
    (hB : ∀ m ∈ Ioc M (2*M), |B m| ≤ (Real.log H*(m.divisors.card:ℝ))^6)
    (hF : ∀ n ∈ Ioc N (2*N), |F n| ≤ (Real.log H*(n.divisors.card:ℝ))^6)
    (hSW : Pascal.Prime.SW H N (2*conductorCut A) 2 (2*conductorCut A) F) :
    (∑ q ∈ moduli a H δ, |Pascal.Prime.rectangle a q M N B F|) ≤
      (H:ℝ)/Real.log H^A := by
  let p := conductorCut A
  let ℓ := Real.log H
  let D := ⌊(H:ℝ)^(1/2-δ)⌋₊
  let T := ⌊ℓ^p⌋₊
  have hx : (1:ℝ) ≤ H := by exact_mod_cast (by omega : 1 ≤ H)
  have hl₁ : 1 ≤ ℓ := by change 4000 ≤ ℓ at hl; linarith
  have hlp : 1 ≤ ℓ^p := one_le_pow₀ hl₁
  have hT : 1 ≤ T := Nat.le_floor (by simpa using hlp)
  have hTu : (T:ℝ) ≤ ℓ^p := Nat.floor_le (by positivity)
  have hD₀ : 1 ≤ D := Nat.le_floor (by simpa using Real.one_le_rpow hx (show 0 ≤ 1/2-δ by linarith))
  have hDH : D ≤ H := Nat.floor_le_of_le (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx (show 1/2-δ ≤ 1 by linarith))
  have hMH : M ≤ H := (Nat.le_mul_of_pos_right M hN).trans hMN
  have hNH : N ≤ H := (Nat.le_mul_of_pos_left N hM).trans hMN
  have hXMN : (M:ℝ)*N ≤ H := by exact_mod_cast hMN
  have hsum := arithmetic_sum_bound hδ₁ hx hl₁ hp hP hN hNlo hNhi hMN hNM
  have hb := rectangle_energy ((by omega : 0 < H)) hM hMH (by linarith) hB
  have hf := rectangle_energy ((by omega : 0 < H)) hN hNH (by linarith) hF
  have hlg : ((Nat.log 2 D + 1 : ℕ):ℝ) ≤ 4*ℓ := by
    have hh := SwitchSqrt.log2_le_two_log D hD₀
    have hlD := Real.log_le_log (Nat.cast_pos.mpr hD₀) (Nat.cast_le.mpr hDH : (D:ℝ) ≤ H)
    push_cast
    linarith
  have hφ := reciprocal_polylog H 0 (by omega) (Icc 1 D) (fun _ => 1)
    (Icc_subset_Icc le_rfl hDH) (by intro _ _; simp)
  simp only [Nat.cast_zero, zero_add, pow_one, abs_one, one_mul, one_div] at hφ
  have hφ' : (∑ k ∈ Icc 1 D, (k.totient:ℝ)⁻¹) ≤ 4*ℓ^2 := by
    apply hφ.trans
    unfold L
    have hh : 1+ℓ ≤ 2*ℓ := by linarith
    nlinarith only [pow_le_pow_left₀ (show 0 ≤ 1+ℓ by positivity) hh 2]
  apply (rectangles_le_primitive_blocks a D M N B F).trans
  calc
    _ ≤ ∑ k ∈ Icc 1 D, (k.totient:ℝ)⁻¹ * (900*H*ℓ^(energyPower+2)/ℓ^p) := by
      exact sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
        (conductor_sum_bound rfl hl₁ hDH hk hT hTu hXMN hx hb hf hSW hlg hsum) (by positivity)
    _ ≤ (4*ℓ^2)*(900*H*ℓ^(energyPower+2)/ℓ^p) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right hφ' (by positivity)
    _ = 3600*(H:ℝ)/ℓ^(A+1) := by
      have he : p = (A+1) + (energyPower+2) + 2 := by dsimp [p,conductorCut]; omega
      rw [he,pow_add,pow_add]
      field_simp
      <;> ring
    _ ≤ _ := by
      rw [pow_succ]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      have h := mul_le_mul_of_nonneg_right (show 3600 ≤ ℓ by linarith) (show 0 ≤ (H:ℝ)*ℓ^A by positivity)
      nlinarith only [h]

theorem eventually_unweighted (a A P : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1/10000) :
    ∀ᶠ H : ℕ in atTop, ∀ (M N : ℕ) (B F : ℕ → ℝ),
      1 ≤ M → 1 ≤ N → (H:ℝ)^(59/1000:ℝ) ≤ N → (N:ℝ) ≤ (H:ℝ)^(3/8:ℝ) →
      M*N ≤ H → (H:ℝ)/Real.log H ^ P ≤ (M:ℝ)*N →
      (∀ m ∈ Ioc M (2*M), |B m| ≤ (Real.log H*(m.divisors.card:ℝ))^6) →
      (∀ n ∈ Ioc N (2*N), |F n| ≤ (Real.log H*(n.divisors.card:ℝ))^6) →
      Pascal.Prime.SW H N (2*conductorCut A) 2 (2*conductorCut A) F →
      (∑ q ∈ moduli a H δ, |Pascal.Prime.rectangle a q M N B F|) ≤
        (H:ℝ)/Real.log H^A := by
  let p := conductorCut A
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop (2 : ℕ),hlog.eventually_ge_atTop 4000,
    TwinSwitch.Disp.log_le_power p δ hδ,
    TwinSwitch.Disp.log_le_power P (1/8) (by norm_num)]
    with H hH hl hp hP
  change 4000 ≤ Real.log H at hl
  rw [Real.rpow_natCast] at hp hP
  exact fun M N B F hM hN hNlo hNhi hMN hNM hB hF hSW =>
    unweighted_at hδ hδ₁ hH hl hp hP hM hN hNlo hNhi hMN hNM hB hF hSW

end

end Pascal.Low

end SourceLowUnweighted
