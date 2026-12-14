import Conjectures.TwinPrimes.RefinedChenCount1715218.LiPack070
import Conjectures.TwinPrimes.RefinedChenCount1715218.IssuedMass
import Conjectures.TwinPrimes.RefinedChenCount1715218.LiPack067

section PartRawPhase

open Finset TwinSwitch.RChenETwo
open scoped Classical ComplexConjugate

namespace Chen1715.Li

noncomputable section

private theorem inv_modEq {a b m : ℕ} (hm : 0 < m) (hab : a ≡ b [MOD m]) :
    WeakChen17693.rChen_zmodInvNat m a = WeakChen17693.rChen_zmodInvNat m b := by
  letI : NeZero m := ⟨hm.ne'⟩
  rw [WeakChen17693.rChen_zmodInvNat_eq, WeakChen17693.rChen_zmodInvNat_eq,
    (ZMod.natCast_eq_natCast_iff a b m).mpr hab]

theorem phase_congr {a b m : ℕ} (hm : 0 < m) (h : a ≡ b [MOD m]) (w : ℤ) :
    phaseInv a m w = phaseInv b m w := by
  rw [phaseInv,phaseInv,inv_modEq hm h]

theorem coprime_of_congr {a b m : ℕ} (h : a ≡ b [MOD m]) : a.Coprime m ↔ b.Coprime m := by
  rw [Nat.coprime_iff_gcd_eq_one, Nat.coprime_iff_gcd_eq_one,
    Nat.gcd_comm a m, Nat.gcd_comm b m, Nat.gcd_rec m a, Nat.gcd_rec m b]
  rw [show a % m = b % m from h]

theorem phase_lift {e i j u v : ℕ} (he : 1 ≤ e) (hi : 0 < i) (hv : 0 < v)
    (hve : v.Coprime e) (hij : i % e = j % e) (hc : (j*u).Coprime (i*v)) (w : ℤ) :
    phaseInv (j*u) (i*v) (w*e) = phaseInv (lift e i j v*u) (i*v) w := by
  have hm : 0 < i*v := Nat.mul_pos hi hv
  have heq := (lift_mul_modEq he hve hij).mul_right u
  have heq' : (lift e i j v*u)*e ≡ j*u [MOD i*v] := by
    rw [show (lift e i j v*u)*e = e*lift e i j v*u by ring]
    exact heq
  have hc' := (coprime_of_congr heq').mpr hc
  have hs := phaseInv_scale (a := lift e i j v*u) (q := i*v) (t := e) (d := 1)
    hm (by decide) (by simpa only [mul_one] using hc') w
  simp only [mul_one, Nat.cast_one, phase_congr hm heq'] at hs
  exact hs.symm

private theorem coprime_lcm_right_iff (a b c : ℕ) :
    a.Coprime (Nat.lcm b c) ↔ a.Coprime b ∧ a.Coprime c := by
  constructor
  · intro h
    exact ⟨.coprime_dvd_right (Nat.dvd_lcm_left _ _) h,.coprime_dvd_right (Nat.dvd_lcm_right _ _) h⟩
  · rintro ⟨hb,hc⟩
    exact (Nat.coprime_mul_iff_right.mpr ⟨hb,hc⟩).coprime_dvd_right
      (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))

private theorem packed_modulus {s : ℕ} {f : ℤ} {p p' : Triple} :
    (pack s f p p').σ = s * Nat.lcm p.2.1 p'.2.1 := rfl

theorem individual_dvd_packed (s : ℕ) (f : ℤ) (p p' : Triple) :
    s*p.2.1 ∣ (pack s f p p').σ ∧ s*p'.2.1 ∣ (pack s f p p').σ := by
  rw [packed_modulus]
  exact ⟨Nat.mul_dvd_mul_left s (Nat.dvd_lcm_left _ _),Nat.mul_dvd_mul_left s (Nat.dvd_lcm_right _ _)⟩

theorem packed_coprime {e s : ℕ} {f : ℤ} {p p' : Triple}
    (hp : (s*p.2.1).Coprime e) (hp' : (s*p'.2.1).Coprime e) :
    (pack s f p p').σ.Coprime e := by
  rw [packed_modulus,Nat.coprime_mul_iff_left]
  obtain ⟨hs,ha⟩ := Nat.coprime_mul_iff_left.mp hp
  obtain ⟨_,hb⟩ := Nat.coprime_mul_iff_left.mp hp'
  exact ⟨hs, ((coprime_lcm_right_iff _ _ _).mpr ⟨ha.symm,hb.symm⟩).symm⟩

theorem lift_coprime_iff {e i j u v : ℕ}
    (he : 1 ≤ e) (hie : i.Coprime e) (hve : v.Coprime e) (hij : i % e = j % e) :
    (lift e i j v*u).Coprime (i*v) ↔ (j*u).Coprime (i*v) := by
  have h := coprime_of_congr ((lift_mul_modEq he hve hij).mul_right u)
  rw [mul_assoc,Nat.coprime_mul_iff_left] at h
  have hcE : e.Coprime (i*v) := Nat.coprime_mul_iff_right.mpr ⟨hie.symm,hve.symm⟩
  exact ⟨fun hh => h.mp ⟨hcE,hh⟩,fun hh => (h.mpr hh).2⟩

theorem merged_lift_coprime_iff {e s i j : ℕ} (f : ℤ) {J : Finset Triple}
    (he : 1 ≤ e) (hij : i % e = j % e) (hJ : CrossGood s J)
    {p p' : Triple} (hp : p ∈ J) (hp' : p' ∈ J)
    (hve : (pack s f p p').σ.Coprime e) :
    ((lift e i j (pack s f p p').σ) * (pack s f p p').ρ).Coprime
        (i * (pack s f p p').σ) ↔
      (lift e i j (s*p.2.1)*p.1).Coprime (i*(s*p.2.1)) ∧
      (lift e i j (s*p'.2.1)*p'.1).Coprime (i*(s*p'.2.1)) := by
  obtain ⟨hd,hd'⟩ := individual_dvd_packed s f p p'
  let z := lift e i j (pack s f p p').σ
  have h := coprime_of_congr ((lift_compat he hve hij hd).mul_right p.1)
  have h' := coprime_of_congr ((lift_compat he hve hij hd').mul_right p'.1)
  change (z*p.1).Coprime (i*(s*p.2.1)) ↔ _ at h
  change (z*p'.1).Coprime (i*(s*p'.2.1)) ↔ _ at h'
  rw [← h, ← h']
  have hx := pack_coprime_iff (i := i) (j := z) f hJ hp hp'
  rw [hx]
  have hps := (hJ.2.1 p hp).2.2
  have hps' := (hJ.2.1 p' hp').2.2
  have hp₀ := hJ.2.2 p hp p hp
  have hp₀' := hJ.2.2 p' hp' p' hp'
  simp only [Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_right,
    show z.Coprime i ↔ i.Coprime z from Nat.coprime_comm,
    show p.1.Coprime i ↔ i.Coprime p.1 from Nat.coprime_comm,
    show p'.1.Coprime i ↔ i.Coprime p'.1 from Nat.coprime_comm,hps,hps',hp₀,hp₀',and_true]
  tauto

theorem phase_merge_lift {e s i j : ℕ} {f : ℤ} (he : 1 ≤ e) (hi : 0 < i)
    (hs : 0 < s) (hij : i % e = j % e) {p p' : Triple}
    (hp : 0 < p.2.1) (hp' : 0 < p'.2.1)
    (hve : (pack s f p p').σ.Coprime e)
    (hc : (lift e i j (pack s f p p').σ * (pack s f p p').ρ).Coprime
      (i*(pack s f p p').σ)) :
    phaseInv (lift e i j (s*p.2.1)*p.1) (i*(s*p.2.1)) (2*p.2.2*f) *
      conj (phaseInv (lift e i j (s*p'.2.1)*p'.1) (i*(s*p'.2.1)) (2*p'.2.2*f)) =
    phaseInv (lift e i j (pack s f p p').σ * (pack s f p p').ρ)
      (i*(pack s f p p').σ) (pack s f p p').w := by
  obtain ⟨hd,hd'⟩ := individual_dvd_packed s f p p'
  have ha := phase_congr (Nat.mul_pos hi (Nat.mul_pos hs hp))
    ((lift_compat he hve hij hd).mul_right p.1).symm (2*p.2.2*f)
  have hb := phase_congr (Nat.mul_pos hi (Nat.mul_pos hs hp'))
    ((lift_compat he hve hij hd').mul_right p'.1).symm (2*p'.2.2*f)
  rw [ha,hb]
  simpa only [pack, mul_assoc i s] using (pack s f p p').phase_merge hi hs hp hp' hc

end
end Chen1715.Li

end PartRawPhase

section PartRawSquare

open Finset TwinSwitch.RChenETwo
open scoped Classical ComplexConjugate

namespace Chen1715.Li

noncomputable section

def lineE (e : ℕ) (J : Finset Triple) (ξ : Triple → ℂ)
    (f : ℤ) (i j s : ℕ) : ℂ :=
  ∑ p ∈ J, if (lift e i j (s*p.2.1)*p.1).Coprime (i*(s*p.2.1)) then
    ξ p * phaseInv (lift e i j (s*p.2.1)*p.1) (i*(s*p.2.1)) (2*p.2.2*f) else 0

def lineMassE (e : ℕ) (ψ : ℕ → ℝ) (N : ℝ) (J : Finset Triple) (ξ : Triple → ℂ)
    (f : ℤ) (s : ℕ) : ℝ :=
  ∑ i ∈ Icc 1 ⌈5*N⌉₊, ∑ j ∈ Icc 1 ⌈5*N⌉₊,
    if i % e = j % e then ψ i*ψ j*‖lineE e J ξ f i j s‖^2 else 0

lemma lineE_eq {e i j s : ℕ} (he : 1 ≤ e) (hi : 0 < i) (hs : 0 < s)
    (hie : i.Coprime e) (hij : i % e = j % e) (hcij : i.Coprime j) (hcjs : j.Coprime s)
    {J : Finset Triple} (hJ : ∀ p ∈ J,
      0 < p.2.1 ∧ p.1.Coprime s ∧ p.1.Coprime p.2.1 ∧ (s*p.2.1).Coprime e)
    (ξ : Triple → ℂ) (f : ℤ) :
    lineE e J ξ f i j s = line J ξ (f*e) i j s := by
  unfold lineE line
  apply sum_congr rfl
  intro p hp
  obtain ⟨ha₂,hps,hp₂,hve⟩ := hJ p hp
  have hcop : (j*p.1).Coprime (i*(s*p.2.1)) ↔ i.Coprime p.1 ∧ j.Coprime p.2.1 := by
    simp only [Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_right,
      show j.Coprime i ↔ i.Coprime j from Nat.coprime_comm,
      show p.1.Coprime i ↔ i.Coprime p.1 from Nat.coprime_comm,
      ]
    tauto
  have hl := lift_coprime_iff (u := p.1) he hie hve hij
  have hiff := hl.trans hcop
  by_cases hcp : i.Coprime p.1 ∧ j.Coprime p.2.1
  · have hc : (lift e i j (s*p.2.1)*p.1).Coprime (i*(s*p.2.1)) := hiff.mpr hcp
    rw [ite_eq_left hc,ite_eq_left hcp]
    rw [← phase_lift he hi (Nat.mul_pos hs ha₂) hve hij (hcop.mpr hcp), ← mul_assoc i s]
    rw [mul_assoc (2*p.2.2)]
  · have hc : ¬ (lift e i j (s*p.2.1)*p.1).Coprime (i*(s*p.2.1)) := fun h => hcp (hiff.mp h)
    rw [ite_eq_right hc,ite_eq_right hcp]

private theorem sum_four_swap {α β γ : Type*} [AddCommMonoid γ]
    (A : Finset α) (B : Finset β) (F : α → α → β → β → γ) :
    (∑ i ∈ A, ∑ j ∈ A, ∑ p ∈ B, ∑ p' ∈ B, F i j p p') =
      ∑ p ∈ B, ∑ p' ∈ B, ∑ i ∈ A, ∑ j ∈ A, F i j p p' := by
  calc
    _ = ∑ i ∈ A, ∑ p ∈ B, ∑ j ∈ A, ∑ p' ∈ B, F i j p p' :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ p ∈ B, ∑ i ∈ A, ∑ j ∈ A, ∑ p' ∈ B, F i j p p' := Finset.sum_comm
    _ = ∑ p ∈ B, ∑ i ∈ A, ∑ p' ∈ B, ∑ j ∈ A, F i j p p' :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

 
theorem lineMassE_eq {e : ℕ} (he : 1 ≤ e) (ψ : ℕ → ℝ) (N : ℝ)
    (J : Finset Triple) (ξ : Triple → ℂ) (f : ℤ) (s : ℕ)
    (hJ : CrossGood s J) (heJ : ∀ p ∈ J, (s*p.2.1).Coprime e) :
    (lineMassE e ψ N J ξ f s : ℂ) =
      ∑ p ∈ J, ∑ p' ∈ J, ξ p * conj (ξ p') *
        kernelWith ψ e N (pack s f p p').ρ (pack s f p p').σ (pack s f p p').w := by
  let A := Icc 1 ⌈5*N⌉₊
  let F (i j : ℕ) (p p' : Triple) : ℂ :=
    let m := pack s f p p'
    if i % e = j % e ∧ (lift e i j m.σ*m.ρ).Coprime (i*m.σ) then
      ξ p * conj (ξ p') * ((ψ i : ℂ) * (ψ j : ℂ) * phaseInv (lift e i j m.σ*m.ρ) (i*m.σ) m.w)
    else 0
  calc
    _ = ∑ i ∈ A, ∑ j ∈ A, ∑ p ∈ J, ∑ p' ∈ J, F i j p p' := by
      unfold lineMassE
      simp only [Complex.ofReal_sum]
      apply sum_congr rfl
      intro i hi
      have hi₀ : 0 < i := (mem_Icc.mp hi).1
      apply sum_congr rfl
      intro j _
      by_cases hcut : i % e = j % e
      · have hn : (↑(‖lineE e J ξ f i j s‖^2) : ℂ) =
            lineE e J ξ f i j s * conj (lineE e J ξ f i j s) := by
          rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
        rw [ite_eq_left hcut,Complex.ofReal_mul,Complex.ofReal_mul,hn]
        unfold lineE
        rw [map_sum, Finset.sum_mul]
        simp only [Finset.mul_sum]
        apply sum_congr rfl
        intro p hp
        apply sum_congr rfl
        intro p' hp'
        have hve := packed_coprime (f := f) (heJ p hp) (heJ p' hp')
        let m := pack s f p p'
        have hiff := merged_lift_coprime_iff (e := e) f he hcut hJ hp hp' hve
        by_cases hc : (lift e i j m.σ*m.ρ).Coprime (i*m.σ)
        · obtain ⟨hpC,hp'C⟩ := hiff.mp hc
          have hp₂ := (hJ.2.1 p hp).2.1
          have hp₂' := (hJ.2.1 p' hp').2.1
          have hm := phase_merge_lift he hi₀ hJ.1 hcut hp₂ hp₂' hve hc
          have hcut' : i % e = j % e ∧
              (lift e i j (pack s f p p').σ * (pack s f p p').ρ).Coprime
                (i * (pack s f p p').σ) := ⟨hcut,hc⟩
          simp only [F, ite_eq_left hcut',ite_eq_left hpC,ite_eq_left hp'C,map_mul]
          rw [← hm]
          ring
        · by_cases hpC : (lift e i j (s*p.2.1)*p.1).Coprime (i*(s*p.2.1))
          · have hp'C : ¬ (lift e i j (s*p'.2.1)*p'.1).Coprime (i*(s*p'.2.1)) :=
              fun h => hc (hiff.mpr ⟨hpC,h⟩)
            simp [F,m,hcut,hc,hp'C]
          · simp [F,m,hcut,hc,hpC]
      · simp [F,hcut]
    _ = ∑ p ∈ J, ∑ p' ∈ J, ∑ i ∈ A, ∑ j ∈ A, F i j p p' := sum_four_swap A J F
    _ = _ := by
      apply sum_congr rfl
      intro p hp
      apply sum_congr rfl
      intro p' hp'
      have hve := packed_coprime (f := f) (heJ p hp) (heJ p' hp')
      simp only [kernelWith, ite_eq_left hve, Finset.mul_sum]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      unfold F
      split <;> simp_all

end
end Chen1715.Li

end PartRawSquare

section PartRawPack

open Finset TwinSwitch.RChenETwo
open scoped Classical ComplexConjugate

namespace Chen1715.Li

noncomputable section

private theorem norm_sq_average_le {α : Type*} [Fintype α] (z : α → ℂ) :
    ‖(∑ a, z a) / (Fintype.card α : ℂ)‖ ^ 2 ≤
      (∑ a, ‖z a‖ ^ 2) / (Fintype.card α : ℝ) := by
  rw [norm_div, Complex.norm_natCast]
  calc
    _ ≤ ((∑ a, ‖z a‖) / (Fintype.card α : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right
        (norm_sum_le Finset.univ z) (Nat.cast_nonneg _)) _
    _ ≤ _ := by
      simpa only [Finset.card_univ] using
        (sum_div_card_sq_le_sum_sq_div_card (s := (univ : Finset α)) (f := fun a => ‖z a‖))

 
theorem exists_color_lineMassE_ge
    (e : ℕ) (ψ : ℕ → ℝ) (N : ℝ) (F L : ℕ) (J : Finset Triple) (ξ : Triple → ℂ)
    (B : ℝ) (s : ℕ) (hs : 0 < s) (hψ : ∀ n, 0 ≤ ψ n)
    (hJ : ∀ p ∈ J, 0 < p.1 ∧ 0 < p.2.1 ∧ p.1.Coprime s ∧ p.1.Coprime p.2.1)
    (hL : ∀ p ∈ J, 2 ^ (p.1.primeFactors.card + p.2.1.primeFactors.card) ≤ L)
    (hξ : ∀ p ∈ J, ‖ξ p‖ ≤ B) :
    ∃ J' : Finset Triple, ∃ ξ' : Triple → ℂ, J' ⊆ J ∧ CrossGood s J' ∧
      (∀ p ∈ J', ‖ξ' p‖ ≤ (L : ℝ) * B) ∧
      (∑ f ∈ freqs F, lineMassE e ψ N J ξ f s) ≤ ∑ f ∈ freqs F, lineMassE e ψ N J' ξ' f s := by
  let P := J.biUnion fun p => p.1.primeFactors
  let weight (χ : P → Bool) (p : Triple) := primeColorWeight P χ p.1 p.2.1
  let block (χ : P → Bool) := J.filter fun p => weight χ p ≠ 0
  let coeff (χ : P → Bool) (p : Triple) := (weight χ p : ℂ) * ξ p
  have hP : ∀ p ∈ J, p.1.primeFactors ⊆ P :=
    fun p hp k hk => Finset.mem_biUnion.mpr ⟨p, hp, hk⟩
  have hline (f : ℤ) (i j : ℕ) :
      lineE e J ξ f i j s = (∑ χ : P → Bool, lineE e (block χ) (coeff χ) f i j s) /
        (Fintype.card (P → Bool) : ℂ) := by
    let c (p : Triple) : ℂ := if (lift e i j (s*p.2.1)*p.1).Coprime (i*(s*p.2.1)) then
      ξ p * phaseInv (lift e i j (s*p.2.1)*p.1) (i*(s*p.2.1)) (2*p.2.2*f) else 0
    have h := sum_coprime_eq_color_average J P Prod.fst (fun (p : Triple) => p.2.1) c
      (fun p hp => (hJ p hp).1.ne') (fun p hp => (hJ p hp).2.1.ne') hP
    rw [Finset.filter_true_of_mem (fun p hp => (hJ p hp).2.2.2)] at h
    change (∑ p ∈ J, c p) = _
    rw [h]
    congr 1
    apply Finset.sum_congr rfl
    intro χ _
    unfold lineE block
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hw : weight χ p = 0
    · simp [← show weight χ p = primeColorWeight P χ p.1 p.2.1 from rfl, hw]
    · by_cases hp : (lift e i j (s*p.2.1)*p.1).Coprime (i*(s*p.2.1)) <;>
        simp [← show weight χ p = primeColorWeight P χ p.1 p.2.1 from rfl, hw, hp,
          c, coeff, mul_assoc]
  let A := Icc 1 ⌈5*N⌉₊
  let C : ℝ := Fintype.card (P → Bool)
  have hC : 0 < C := Nat.cast_pos.mpr Fintype.card_pos
  let term (χ : P → Bool) (f : ℤ) (i j : ℕ) :=
    if i % e = j % e then ψ i * ψ j * ‖lineE e (block χ) (coeff χ) f i j s‖^2
    else 0
  have hMass (f : ℤ) : lineMassE e ψ N J ξ f s ≤
      (∑ χ : P → Bool, lineMassE e ψ N (block χ) (coeff χ) f s) / C := by
    calc
      _ ≤ ∑ i ∈ A, ∑ j ∈ A, (∑ χ : P → Bool, term χ f i j) / C := by
        unfold lineMassE
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        by_cases hc : i % e = j % e
        · simp only [term, ite_eq_left hc, ← Finset.mul_sum, mul_div_assoc]
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hψ i) (hψ j))
          rw [hline]
          exact norm_sq_average_le _
        · simp [term, hc]
      _ = _ := by
        simp only [← Finset.sum_div]
        congr 1
        calc
          _ = ∑ i ∈ A, ∑ χ : P → Bool, ∑ j ∈ A, term χ f i j :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := Finset.sum_comm
  let score (χ : P → Bool) := ∑ f ∈ freqs F, lineMassE e ψ N (block χ) (coeff χ) f s
  obtain ⟨χ, _, hmax⟩ := Finset.exists_max_image (univ : Finset (P → Bool)) score univ_nonempty
  refine ⟨block χ, coeff χ, filter_subset _ _, ⟨hs, ?_, ?_⟩, ?_, ?_⟩
  · intro p hp
    exact ⟨(hJ p (mem_filter.mp hp).1).1, (hJ p (mem_filter.mp hp).1).2.1,
      (hJ p (mem_filter.mp hp).1).2.2.1⟩
  · intro p hp p' hp'
    have hpJ := (mem_filter.mp hp).1
    have hp'J := (mem_filter.mp hp').1
    exact coprime_of_primeColorWeight_ne_zero (hJ p hpJ).1.ne' (hJ p' hp'J).2.1.ne'
      (hP p hpJ) (mem_filter.mp hp).2 (mem_filter.mp hp').2
  · intro p hp
    have hpJ := (mem_filter.mp hp).1
    have hw : weight χ p ≤ L := (primeColorWeight_le_card P χ p.1 p.2.1).trans (hL p hpJ)
    change ‖(weight χ p : ℂ) * ξ p‖ ≤ _
    rw [norm_mul, Complex.norm_natCast]
    exact mul_le_mul (Nat.cast_le.mpr hw) (hξ p hpJ) (norm_nonneg _) (Nat.cast_nonneg _)
  · calc
      _ ≤ ∑ f ∈ freqs F, (∑ χ' : P → Bool, lineMassE e ψ N (block χ') (coeff χ') f s) / C :=
        Finset.sum_le_sum fun f _ => hMass f
      _ = (∑ χ' : P → Bool, score χ') / C := by rw [← Finset.sum_div, Finset.sum_comm]
      _ ≤ score χ := by
        apply (div_le_iff₀ hC).2
        calc
          _ ≤ ∑ _χ' : P → Bool, score χ := Finset.sum_le_sum fun x hx => hmax x hx
          _ = _ := by simp [C, mul_comm]

 
theorem exists_color_lineMassE_ge_of_divisor_bound
    (e : ℕ) (ψ : ℕ → ℝ) (N : ℝ) (F : ℕ) (J : Finset Triple) (ξ : Triple → ℂ)
    (B D : ℝ) (s : ℕ) (hs : 0 < s) (hψ : ∀ n, 0 ≤ ψ n) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hJ : ∀ p ∈ J, 0 < p.1 ∧ 0 < p.2.1 ∧ p.1.Coprime s ∧ p.1.Coprime p.2.1)
    (hτ : ∀ p ∈ J, (p.1.divisors.card : ℝ) ≤ D ∧ (p.2.1.divisors.card : ℝ) ≤ D)
    (hξ : ∀ p ∈ J, ‖ξ p‖ ≤ B) :
    ∃ J' : Finset Triple, ∃ ξ' : Triple → ℂ, J' ⊆ J ∧ CrossGood s J' ∧
      (∀ p ∈ J', ‖ξ' p‖ ≤ D ^ 2 * B) ∧
      (∑ f ∈ freqs F, lineMassE e ψ N J ξ f s) ≤ ∑ f ∈ freqs F, lineMassE e ψ N J' ξ' f s := by
  let L := ⌊D ^ 2⌋₊
  have hL (p : Triple) (hp : p ∈ J) :
      2 ^ (p.1.primeFactors.card + p.2.1.primeFactors.card) ≤ L := by
    apply Nat.le_floor
    have ha : (2 : ℝ) ^ p.1.primeFactors.card ≤ p.1.divisors.card := by
      exact_mod_cast two_pow_primeFactors_card_le_divisors_card (hJ p hp).1.ne'
    have hb : (2 : ℝ) ^ p.2.1.primeFactors.card ≤ p.2.1.divisors.card := by
      exact_mod_cast two_pow_primeFactors_card_le_divisors_card (hJ p hp).2.1.ne'
    push_cast
    rw [pow_add, pow_two]
    exact mul_le_mul (ha.trans (hτ p hp).1) (hb.trans (hτ p hp).2) (by positivity) hD
  obtain ⟨J', ξ', hsub, hCross, hξ', hMass⟩ :=
    exists_color_lineMassE_ge e ψ N F L J ξ B s hs hψ hJ hL hξ
  exact ⟨J', ξ', hsub, hCross, fun p hp => (hξ' p hp).trans
    (mul_le_mul_of_nonneg_right (Nat.floor_le (sq_nonneg D)) hB), hMass⟩

private abbrev PackIndex := Σ _ : ℕ, Σ _ : ℤ, Triple × Triple

private def packEmbedding : PackIndex ↪ MassPoint where
  toFun x := pack x.1 x.2.1 x.2.2.1 x.2.2.2
  inj' := by
    intro a b hab
    let unpack (p : MassPoint) : PackIndex :=
      ⟨p.s, p.f, (p.a₁, p.a₂, p.h), (p.a₁', p.a₂', p.h')⟩
    exact congrArg unpack hab

 
theorem exists_pack_lineMassE
    {e : ℕ} (he : 1 ≤ e) (ψ : ℕ → ℝ) (N : ℝ) (T R S H F : ℕ)
    (J : ℕ → Finset Triple) (ξ : ℕ → Triple → ℂ) (B D : ℝ)
    (hS : 0 < S) (hψ : ∀ n, 0 ≤ ψ n) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hbox : ∀ s ∈ Icc S (2*S), ∀ p ∈ J s,
      p.1 ∈ Icc T (4*T) ∧ p.2.1 ∈ Icc R (2*R) ∧ p.2.2.natAbs ∈ Icc 1 H)
    (hJ : ∀ s ∈ Icc S (2*S), ∀ p ∈ J s,
      0 < p.1 ∧ 0 < p.2.1 ∧ p.1.Coprime s ∧ p.1.Coprime p.2.1)
    (hτ : ∀ s ∈ Icc S (2*S), ∀ p ∈ J s,
      (p.1.divisors.card : ℝ) ≤ D ∧ (p.2.1.divisors.card : ℝ) ≤ D)
    (heJ : ∀ s ∈ Icc S (2*S), ∀ p ∈ J s, (s*p.2.1).Coprime e)
    (hξ : ∀ s ∈ Icc S (2*S), ∀ p ∈ J s, ‖ξ s p‖ ≤ B) :
    ∃ U : Finset MassPoint, ∃ v : MassPoint → ℂ, (∀ p ∈ U, p.InBox T R S H F) ∧
      (∀ p ∈ U, ‖v p‖ ≤ (D^2 * B)^2) ∧
      (∑ s ∈ Icc S (2*S), ∑ f ∈ freqs F, lineMassE e ψ N (J s) (ξ s) f s) ≤
        ‖∑ p ∈ U, v p * kernelWith ψ e N p.ρ p.σ p.w‖ := by
  let W := Icc S (2*S)
  have hchoice (s : ℕ) : ∃ Js : Finset Triple, ∃ ξs : Triple → ℂ, s ∈ W →
      Js ⊆ J s ∧ CrossGood s Js ∧ (∀ p ∈ Js, ‖ξs p‖ ≤ D^2 * B) ∧
      (∑ f ∈ freqs F, lineMassE e ψ N (J s) (ξ s) f s) ≤
        ∑ f ∈ freqs F, lineMassE e ψ N Js ξs f s := by
    by_cases hs : s ∈ W
    · obtain ⟨Js, ξs, hJs⟩ :=
        exists_color_lineMassE_ge_of_divisor_bound e ψ N F (J s) (ξ s) B D s
          (hS.trans_le (mem_Icc.mp hs).1) hψ hB hD (hJ s hs) (hτ s hs) (hξ s hs)
      exact ⟨Js, ξs, fun _ => hJs⟩
    · exact ⟨∅, ξ s, fun h => (hs h).elim⟩
  choose Js ξs hJs using hchoice
  let I : Finset PackIndex := W.sigma fun s => (freqs F).sigma fun _ => Js s ×ˢ Js s
  let U := I.map packEmbedding
  let v (p : MassPoint) :=
    ξs p.s (p.a₁, p.a₂, p.h) * conj (ξs p.s (p.a₁', p.a₂', p.h'))
  have hmem (x : PackIndex) (hx : x ∈ I) :
      x.1 ∈ W ∧ x.2.1 ∈ freqs F ∧ x.2.2.1 ∈ Js x.1 ∧ x.2.2.2 ∈ Js x.1 := by
    simpa only [I, Finset.mem_sigma, Finset.mem_product] using hx
  refine ⟨U, v, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨hs, hf, ha, hb⟩ := hmem x hx
    obtain ⟨h₁, h₂, hh⟩ := hbox x.1 hs x.2.2.1 ((hJs x.1 hs).1 ha)
    obtain ⟨h₁', h₂', hh'⟩ := hbox x.1 hs x.2.2.2 ((hJs x.1 hs).1 hb)
    have hf' : x.2.1.natAbs ∈ Icc 1 F := by
      simp only [freqs, mem_erase, mem_Icc] at hf ⊢
      omega
    exact ⟨h₁, h₁', h₂, h₂', hs, hh, hh', hf'⟩
  · intro p hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨hs, _, ha, hb⟩ := hmem x hx
    change ‖ξs x.1 x.2.2.1 * conj (ξs x.1 x.2.2.2)‖ ≤ _
    rw [norm_mul, Complex.norm_conj, pow_two]
    exact mul_le_mul ((hJs x.1 hs).2.2.1 _ ha) ((hJs x.1 hs).2.2.1 _ hb)
      (norm_nonneg _) (mul_nonneg (sq_nonneg D) hB)
  · let E := ∑ s ∈ W, ∑ f ∈ freqs F, lineMassE e ψ N (Js s) (ξs s) f s
    have heq : (E : ℂ) = ∑ p ∈ U, v p * kernelWith ψ e N p.ρ p.σ p.w := by
      simp only [E, Complex.ofReal_sum, U, Finset.sum_map, I, Finset.sum_sigma, Finset.sum_product]
      apply Finset.sum_congr rfl
      intro s hs
      apply Finset.sum_congr rfl
      intro f _
      rw [lineMassE_eq he ψ N (Js s) (ξs s) f s (hJs s hs).2.1
        (fun p hp => heJ s hs p ((hJs s hs).1 hp))]
      rfl
    calc
      _ ≤ E := Finset.sum_le_sum fun s hs => (hJs s hs).2.2.2
      _ ≤ |E| := le_abs_self _
      _ = _ := by rw [← heq, Complex.norm_real, Real.norm_eq_abs]

end
end Chen1715.Li

end PartRawPack

section PartRawOuter

open Finset MeasureTheory TwinSwitch.RChenETwo
open scoped Classical ComplexConjugate

namespace Chen1715.Li

noncomputable section

def outerE (e N Q : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (outerSet N Q).filter fun p =>
    p.1.Coprime e ∧ p.2.1.Coprime e ∧ p.2.2.Coprime e ∧
      p.2.1 % e = p.2.2 % e

def quotientE (e : ℕ) (p : ℕ × ℕ × ℕ) : ℤ × ℕ × ℕ :=
  (compDiv (p.1*e) p.2.1 p.2.2, p.2.1, p.2.2)

 
def rawE (α lwt : ℕ → ℂ) (e M N Q R S H : ℕ) (M₀ : ℝ) : ℂ :=
  ∑ p ∈ outerE e N Q,
    (SwitchSqrt.bumpFun ((p.1:ℝ)/Q):ℂ) * α p.2.1 * conj (α p.2.2) *
      rawInner lwt M H (R*S) M₀ p.1 p.2.1 p.2.2

lemma outerE_cond {e N Q : ℕ} {p : ℕ × ℕ × ℕ}
    (hp : p ∈ outerE e N Q) : pairCond (p.1*e) p.2.1 p.2.2 := by
  obtain ⟨hm,hq,_,_,he⟩ := mem_filter.mp hp
  have h := (mem_outerSet.mp hm).2.2.2
  refine ⟨h.1,h.2.1,?_⟩
  exact (Nat.modEq_and_modEq_iff_modEq_mul hq).mp ⟨h.2.2,he⟩

lemma quotientE_eq {e N Q : ℕ} {p : ℕ × ℕ × ℕ} (hp : p ∈ outerE e N Q) :
    compDiv p.1 p.2.1 p.2.2 = (quotientE e p).1 * e := by
  have hp' := (mem_filter.mp hp).1
  have hq := (mem_filter.mp (mem_outerSet.mp hp').1).1
  have hq₀ : (p.1:ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (mem_Icc.mp hq).1)
  apply mul_right_cancel₀ hq₀
  rw [compDiv_mul (mem_outerSet.mp hp').2.2.2]
  have h := compDiv_mul (outerE_cond hp)
  unfold quotientE
  push_cast at h
  linear_combination -h

lemma quotientE_mem {e N Q F : ℕ} (hQ : 1 ≤ Q) (he : 1 ≤ e) (hF : 2*N ≤ F*(Q*e))
    {p : ℕ × ℕ × ℕ} (hp : p ∈ outerE e N Q) :
    quotientE e p ∈ freqs F ×ˢ Icc N (2*N) ×ˢ Icc N (2*N) := by
  obtain ⟨hq,hi,hj,_⟩ := mem_outerSet.mp (mem_filter.mp hp).1
  refine mem_product.mpr ⟨mem_freqs.mpr (mem_Icc.mpr ⟨?_,?_⟩),mem_product.mpr ⟨hi,hj⟩⟩
  · exact Int.natAbs_pos.mpr (compDiv_ne_zero (outerE_cond hp))
  · have hh := congrArg Int.natAbs (compDiv_mul (outerE_cond hp))
    rw [Int.natAbs_mul, Int.natAbs_natCast] at hh
    have hq' := (mem_filter.mp hq).2.1
    have hQe : 1 ≤ Q*e := Nat.mul_pos hQ he
    apply Nat.le_of_mul_le_mul_right _ hQe
    change (compDiv (p.1*e) p.2.1 p.2.2).natAbs * (Q*e) ≤ F*(Q*e)
    calc
      _ ≤ (compDiv (p.1*e) p.2.1 p.2.2).natAbs * ((2*p.1)*e) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hq')
      _ = 2 * ((p.2.1:ℤ)-p.2.2).natAbs := by rw [← hh]; ring
      _ ≤ 2*N := by
        have hi' := mem_Icc.mp hi
        have hj' := mem_Icc.mp hj
        omega
      _ ≤ _ := hF

lemma quotientE_inj {e N Q : ℕ} (he : 1 ≤ e) :
    Set.InjOn (quotientE e) (outerE e N Q) := by
  rintro ⟨q,i,j⟩ hp ⟨q',i',j'⟩ hp' h
  simp only [quotientE, Prod.mk.injEq] at h
  obtain ⟨h,rfl,rfl⟩ := h
  have hc := outerE_cond hp
  have hc' := outerE_cond hp'
  have hqe : ((q*e:ℕ):ℤ) = ((q'*e:ℕ):ℤ) :=
    mul_left_cancel₀ (compDiv_ne_zero hc) ((compDiv_mul hc).trans
      (by rw [h,compDiv_mul hc']))
  exact Prod.ext (Nat.eq_of_mul_eq_mul_right he (by exact_mod_cast hqe)) rfl

lemma outerE_card {e N Q F : ℕ} (hN : 1 ≤ N) (hQ : 1 ≤ Q) (he : 1 ≤ e)
    (hF : 2*N ≤ F*(Q*e)) (hF' : F*(Q*e) ≤ 3*N) (hF1 : 1 ≤ F) :
    (outerE e N Q).card * e ≤ 54*N^2 := by
  let f : ℕ × ℕ × ℕ → ℕ × ℕ × ℤ :=
    fun p => (p.1,p.2.1,(quotientE e p).1)
  have hcard : (outerE e N Q).card ≤
      (Icc 1 (3*Q) ×ˢ Icc N (2*N) ×ˢ Icc (-(F:ℤ)) F).card := by
    apply card_le_card_of_injOn f
    · intro p hp
      obtain ⟨hq,hi,hj,_⟩ := mem_outerSet.mp (mem_filter.mp hp).1
      exact mem_product.mpr ⟨(mem_filter.mp hq).1, mem_product.mpr
        ⟨hi, (mem_erase.mp (mem_product.mp (quotientE_mem hQ he hF hp)).1).2⟩⟩
    · rintro ⟨q,i,j⟩ hp ⟨q',i',j'⟩ hp' hh
      simp only [f, quotientE, Prod.mk.injEq] at hh
      obtain ⟨rfl,rfl,hh⟩ := hh
      have h := compDiv_mul (outerE_cond hp)
      rw [hh,compDiv_mul (outerE_cond hp')] at h
      change (i:ℤ) - j' = (i:ℤ)-j at h
      have hjj : j = j' := by omega
      subst j'
      rfl
  apply (Nat.mul_le_mul_right e hcard).trans
  rw [card_product,card_product]
  have h₁ : (Icc 1 (3*Q)).card ≤ 3*Q := by rw [Nat.card_Icc]; omega
  have h₂ : (Icc N (2*N)).card ≤ 2*N := by rw [Nat.card_Icc]; omega
  have h₃ : (Icc (-(F:ℤ)) F).card ≤ 3*F := by rw [Int.card_Icc]; omega
  calc
    _ ≤ (3*Q*(2*N*(3*F)))*e := Nat.mul_le_mul_right e (Nat.mul_le_mul h₁ (Nat.mul_le_mul h₂ h₃))
    _ = 18*N*(F*(Q*e)) := by ring
    _ ≤ 18*N*(3*N) := Nat.mul_le_mul_left _ hF'
    _ = _ := by ring

lemma rawE_eq_integral (α lwt : ℕ → ℂ) (H : ℕ)
    {e M N Q R S : ℕ} {M₀ : ℝ}
    (hM : 1 ≤ M) (hM₀ : |M₀| ≤ 4*M) (hN : 1 ≤ N) (hT : 1 ≤ R*S) :
    rawE α lwt e M N Q R S H M₀ =
      ∫ τ in τSet Q, ∑ p ∈ outerE e N Q, outerTerm α lwt M Q (R*S) H M₀ p τ := by
  have hcont (p : ℕ × ℕ × ℕ) :
      Continuous (outerTerm α lwt M Q (R*S) H M₀ p) :=
    continuous_const.mul ((density_continuous _ _ _ _).mul (bare_continuous _ _ _ _ _ _ _))
  unfold τSet
  rw [integral_finsetSum _ fun p _ => (hcont p).integrableOn_Icc]
  unfold rawE
  apply sum_congr rfl
  intro p hp
  obtain ⟨hq,hi,_,_⟩ := mem_outerSet.mp (mem_filter.mp hp).1
  rw [rawInner_eq_integral lwt H p.2.2 hM hM₀ (hN.trans (mem_Icc.mp hi).1) hT hq,
    ← integral_const_mul]
  rfl

lemma rawE_bound {α : ℕ → ℂ} (lwt : ℕ → ℂ) {e M N Q R S H : ℕ} {M₀ A U : ℝ}
    (hM : 1 ≤ M) (hM₀ : |M₀| ≤ 4*M) (hN : 1 ≤ N) (hT : 1 ≤ R*S)
    (hα : ∀ n ∈ Icc N (2*N), ‖α n‖ ≤ A)
    (hU : ∀ τ : ℝ, ∑ p ∈ outerE e N Q,
      ‖bare lwt M H (R*S) ((quotientE e p).1*e) p.2.1 p.2.2 τ‖ ≤ U) :
    ‖rawE α lwt e M N Q R S H M₀‖ ≤ A^2*U*(40/Q) := by
  have hvol : volume.real (τSet Q) = 40 / Q := by
    rw [τSet, Real.volume_real_Icc_of_le]
    · ring
    · exact le_trans (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
        (by positivity)
  rw [rawE_eq_integral α lwt H hM hM₀ hN hT, ← hvol]
  refine norm_setIntegral_le_of_norm_le_const (measure_Icc_lt_top) ?_
  intro τ _
  refine (norm_sum_le _ _).trans ?_
  have hterm (p : ℕ × ℕ × ℕ) (hp : p ∈ outerE e N Q) :
      ‖outerTerm α lwt M Q (R*S) H M₀ p τ‖ ≤
        A^2 * ‖bare lwt M H (R*S) ((quotientE e p).1*e) p.2.1 p.2.2 τ‖ := by
    rw [← quotientE_eq hp]
    exact outerTerm_norm hα lwt M (R*S) H M₀ (mem_filter.mp hp).1 τ
  refine (sum_le_sum hterm).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (hU τ) (sq_nonneg _)

lemma rawE_one (α lwt : ℕ → ℂ) (M N Q R S H : ℕ) (M₀ : ℝ) :
    rawE α lwt 1 M N Q R S H M₀ = raw α lwt M N Q R S H M₀ := by
  unfold rawE outerE
  rw [filter_true_of_mem (fun p _ => by simp [Nat.mod_one])]
  simp only [outerSet,sum_filter,sum_product,raw]

lemma rawE_zero (α lwt : ℕ → ℂ) (e M N Q R S : ℕ) (M₀ : ℝ) :
    rawE α lwt e M N Q R S 0 M₀ = 0 := by
  have h : freqs 0 = ∅ := by
    ext i
    simp [mem_freqs]
  simp [rawE, rawInner, h]

end
end Chen1715.Li

end PartRawOuter

section PartRawLine

open Finset TwinSwitch.RChenETwo
open scoped Classical ComplexConjugate

namespace Chen1715.Li

noncomputable section

def triplesE (e R S H s : ℕ) : Finset Triple :=
  (triples R S H s).filter fun p => (s*p.2.1).Coprime e

lemma mem_triples_aux {R S H s : ℕ} {p : Triple} :
    p ∈ triples R S H s ↔
      p.1 ∈ Icc (R*S) (4*(R*S)) ∧ p.2.1 ∈ Icc R (2*R) ∧ p.2.2.natAbs ∈ Icc 1 H ∧
        p.1.Coprime p.2.1 ∧ p.1.Coprime s ∧ Odd p.1 ∧ Odd (p.2.1*s) := by
  simp only [triples, mem_filter, mem_product, mem_freqs, and_assoc]

lemma old_line_eq_filtered {e R S H s : ℕ} (hs : s ∈ Icc S (2*S))
    (w : ℕ → ℕ → ℂ) (hw : ∀ r ∈ Icc R (2*R), ∀ s ∈ Icc S (2*S), ¬(r*s).Coprime e → w r s = 0)
    (M : ℕ) (τ : ℝ) (f : ℤ) (i j : ℕ) :
    line (triples R S H s) (coeff w M R S τ s) f i j s =
      line (triplesE e R S H s) (coeff w M R S τ s) f i j s := by
  unfold line
  symm
  apply sum_subset (filter_subset _ _)
  intro p hp hn
  have h := (mem_triples_aux.mp hp).2.1
  have hc : ¬ (p.2.1*s).Coprime e := by
    intro hh
    exact hn (mem_filter.mpr ⟨hp, by rwa [mul_comm]⟩)
  simp [coeff,hw _ h _ hs hc]

lemma lineMass_boundE {e N Q R S H F : ℕ} (he : 1 ≤ e) (hN : 1 ≤ N)
    (hQ : 1 ≤ Q) (hR : 1 ≤ R) (hS : 1 ≤ S) (hF : 2*N ≤ F*(Q*e))
    (w : ℕ → ℕ → ℂ) (hw : ∀ r ∈ Icc R (2*R), ∀ s ∈ Icc S (2*S), ¬(r*s).Coprime e → w r s = 0)
    (M : ℕ) (τ : ℝ) {s : ℕ} (hs : s ∈ Icc S (2*S)) :
    ∑ p ∈ outerE e N Q,
      ‖if p.2.2.Coprime s then line (triples R S H s) (coeff w M R S τ s)
        ((quotientE e p).1*e) p.2.1 p.2.2 s else 0‖^2 ≤
      ∑ f ∈ freqs F, lineMassE e (spectralWeight N) N
        (triplesE e R S H s) (coeff w M R S τ s) f s := by
  let g (v : ℤ × ℕ × ℕ) : ℝ :=
    if v.2.1 % e = v.2.2 % e then spectralWeight N v.2.1 * spectralWeight N v.2.2 *
      ‖lineE e (triplesE e R S H s) (coeff w M R S τ s) v.1 v.2.1 v.2.2 s‖^2 else 0
  let I := Icc 1 ⌈5*(N:ℝ)⌉₊
  have hI : Icc N (2*N) ⊆ I := by
    intro i hi
    obtain ⟨hi₁,hi₂⟩ := mem_Icc.mp hi
    apply mem_Icc.mpr
    refine ⟨hN.trans hi₁, ?_⟩
    exact hi₂.trans ((show 2*N ≤ 5*N by omega).trans
      (by exact_mod_cast Nat.le_ceil (5*(N:ℝ))))
  have hsub : (outerE e N Q).image (quotientE e) ⊆ freqs F ×ˢ I ×ˢ I := by
    intro v hv
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
    obtain ⟨hf,hij⟩ := mem_product.mp (quotientE_mem hQ he hF hp)
    exact mem_product.mpr ⟨hf,mem_product.mpr ⟨hI (mem_product.mp hij).1, hI (mem_product.mp hij).2⟩⟩
  have hψ (i : ℕ) (hi : i ∈ Icc N (2*N)) : spectralWeight N i = 1 :=
    spectralWeight_full (by exact_mod_cast hN) i
      (by exact_mod_cast (mem_Icc.mp hi).1) (by exact_mod_cast (mem_Icc.mp hi).2)
  have hnn (v : ℤ × ℕ × ℕ) : 0 ≤ g v := by
    unfold g
    split
    · exact mul_nonneg (mul_nonneg (spectralWeight_bounds _ _).1 (spectralWeight_bounds _ _).1) (sq_nonneg _)
    · exact le_rfl
  calc
    _ ≤ ∑ p ∈ outerE e N Q, g (quotientE e p) := by
      refine sum_le_sum ?_
      intro p hp
      obtain ⟨ho,_,hie,_,heq⟩ := mem_filter.mp hp
      obtain ⟨_,hi,hj,hpair⟩ := mem_outerSet.mp ho
      by_cases hjs : p.2.2.Coprime s
      · rw [ite_eq_left hjs,old_line_eq_filtered hs w hw]
        have htr (t : Triple) (ht : t ∈ triplesE e R S H s) :
            0 < t.2.1 ∧ t.1.Coprime s ∧ t.1.Coprime t.2.1 ∧ (s*t.2.1).Coprime e := by
          obtain ⟨h₁,h₂⟩ := mem_filter.mp ht
          obtain ⟨_,htR,_,htr,hts,_⟩ := mem_triples_aux.mp h₁
          exact ⟨hR.trans (mem_Icc.mp htR).1,hts,htr,h₂⟩
        have hline := lineE_eq he (hN.trans (mem_Icc.mp hi).1) (hS.trans (mem_Icc.mp hs).1)
          hie heq hpair.2.1 hjs htr (coeff w M R S τ s) (quotientE e p).1
        rw [← hline]
        dsimp only [g]
        change _ ≤ if p.2.1 % e = p.2.2 % e then spectralWeight N p.2.1 * spectralWeight N p.2.2 *
          ‖lineE e (triplesE e R S H s) (coeff w M R S τ s) (quotientE e p).1 p.2.1 p.2.2 s‖^2 else 0
        simp only [heq,ite_true,hψ _ hi,hψ _ hj,one_mul,le_refl]
      · simpa only [ite_eq_right hjs,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] using
          hnn (quotientE e p)
    _ = ∑ v ∈ (outerE e N Q).image (quotientE e), g v := (sum_image (quotientE_inj he)).symm
    _ ≤ ∑ v ∈ freqs F ×ˢ I ×ˢ I, g v :=
      sum_le_sum_of_subset_of_nonneg hsub fun v _ _ => hnn v
    _ = _ := by simp only [sum_product,lineMassE,g,I]

end
end Chen1715.Li

end PartRawLine

section PartRawLineBound

open Finset TwinSwitch.RChenETwo
open scoped Classical

namespace Chen1715.Li

set_option maxHeartbeats 600000 in
lemma bare_sum_sqE {e N Q R S F : ℕ}
    (he : 1 ≤ e) (hN : 1 ≤ N) (hQ : 1 ≤ Q) (hR : 1 ≤ R) (hS : 1 ≤ S)
    (hF : 2*N ≤ F*(Q*e)) (hF' : F*(Q*e) ≤ 3*N) (hF1 : 1 ≤ F)
    (w : ℕ → ℕ → ℂ)
    (hw : ∀ r ∈ Icc R (2*R), ∀ s ∈ Icc S (2*S), ¬(r*s).Coprime e → w r s = 0)
    (M H : ℕ) (τ : ℝ) :
    (∑ p ∈ outerE e N Q,
      ‖bare (splitWeight R S w) M H (R*S) ((quotientE e p).1*e) p.2.1 p.2.2 τ‖)^2 ≤
      108 * (N:ℝ)^2 * S / e * (∑ s ∈ Icc S (2*S), ∑ f ∈ freqs F,
        lineMassE e (spectralWeight N) N (triplesE e R S H s) (coeff w M R S τ s) f s) := by
  let D := Icc S (2*S) ×ˢ outerE e N Q
  let g (v : ℕ × ℕ × ℕ × ℕ) : ℝ :=
    ‖if v.2.2.2.Coprime v.1 then
      line (triples R S H v.1) (coeff w M R S τ v.1) ((quotientE e v.2).1*e)
        v.2.2.1 v.2.2.2 v.1 else 0‖
  have hsum : ∑ p ∈ outerE e N Q,
      ‖bare (splitWeight R S w) M H (R*S) ((quotientE e p).1*e) p.2.1 p.2.2 τ‖ ≤
      ∑ v ∈ D, g v := by
    unfold D
    rw [sum_product, sum_comm]
    refine sum_le_sum fun p hp => ?_
    rw [bare_eq_lines]
    exact norm_sum_le _ _
  have hc : (D.card:ℝ) ≤ 108*(N:ℝ)^2*S/e := by
    have hc' : D.card * e ≤ 108*N^2*S := by
      unfold D
      rw [card_product,mul_assoc]
      have hs : (Icc S (2*S)).card ≤ 2*S := by rw [Nat.card_Icc]; omega
      exact (Nat.mul_le_mul hs (outerE_card hN hQ he hF hF' hF1)).trans_eq (by ring)
    exact (le_div_iff₀ (Nat.cast_pos.mpr he)).mpr (by exact_mod_cast hc')
  have hsq : (∑ v ∈ D, g v)^2 ≤ (D.card:ℝ) * ∑ v ∈ D, g v ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  apply le_trans (pow_le_pow_left₀ (by positivity) hsum 2)
  refine hsq.trans (mul_le_mul hc ?_ (by positivity) (by positivity))
  unfold D
  rw [sum_product]
  exact sum_le_sum fun s hs => lineMass_boundE he hN hQ hR hS hF w hw M τ hs

theorem exists_pack_coeffE {e : ℕ} (he : 1 ≤ e) (N : ℝ) (M R S H F : ℕ)
    (w : ℕ → ℕ → ℂ) (τ B D : ℝ)
    (hR : 1 ≤ R) (hS : 1 ≤ S) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hd : ∀ t ∈ Icc 1 (4*(R*S)), (t.divisors.card : ℝ) ≤ D)
    (hw : ∀ r ∈ Icc R (2*R), ∀ s ∈ Icc S (2*S), ‖w r s‖ ≤ B) :
    ∃ U : Finset MassPoint, ∃ v : MassPoint → ℂ, (∀ p ∈ U, p.InBox (R*S) R S H F) ∧
      (∀ p ∈ U, ‖v p‖ ≤ (D^3 * B^2 / ((R*S : ℕ) : ℝ)^2)^2) ∧
      (∑ s ∈ Icc S (2*S), ∑ f ∈ freqs F,
        lineMassE e (spectralWeight N) N (triplesE e R S H s) (coeff w M R S τ s) f s) ≤
        ‖∑ p ∈ U, v p * kernel e N p.ρ p.σ p.w‖ := by
  have hT : 1 ≤ R*S := Nat.mul_pos hR hS
  have hRT : R ≤ R*S := by simpa only [mul_one] using Nat.mul_le_mul_left R hS
  have hbox (s : ℕ) (_hs : s ∈ Icc S (2*S)) (p : Triple) (hp : p ∈ triplesE e R S H s) :
      p.1 ∈ Icc (R*S) (4*(R*S)) ∧ p.2.1 ∈ Icc R (2*R) ∧ p.2.2.natAbs ∈ Icc 1 H :=
    let ⟨ht, hr, hh, _⟩ := mem_triples_aux.mp (mem_filter.mp hp).1
    ⟨ht, hr, hh⟩
  have hJ (s : ℕ) (_hs : s ∈ Icc S (2*S)) (p : Triple) (hp : p ∈ triplesE e R S H s) :
      0 < p.1 ∧ 0 < p.2.1 ∧ p.1.Coprime s ∧ p.1.Coprime p.2.1 :=
    let ⟨ht, hr, _, htr, hts, _, _⟩ := mem_triples_aux.mp (mem_filter.mp hp).1
    ⟨hT.trans (mem_Icc.mp ht).1, hR.trans (mem_Icc.mp hr).1, hts, htr⟩
  have hτ (s : ℕ) (_hs : s ∈ Icc S (2*S)) (p : Triple) (hp : p ∈ triplesE e R S H s) :
      (p.1.divisors.card : ℝ) ≤ D ∧ (p.2.1.divisors.card : ℝ) ≤ D := by
    obtain ⟨ht, hr, _⟩ := mem_triples_aux.mp (mem_filter.mp hp).1
    obtain ⟨ht₁, ht₂⟩ := mem_Icc.mp ht
    obtain ⟨hr₁, hr₂⟩ := mem_Icc.mp hr
    exact ⟨hd _ (mem_Icc.mpr ⟨hT.trans ht₁, ht₂⟩),
      hd _ (mem_Icc.mpr ⟨hR.trans hr₁, by omega⟩)⟩
  have hcoeff (s : ℕ) (hs : s ∈ Icc S (2*S)) (p : Triple) (hp : p ∈ triplesE e R S H s) :
      ‖coeff w M R S τ s p‖ ≤ D * B^2 / ((R*S : ℕ) : ℝ)^2 :=
    norm_coeff_le w τ hR hS hB hd hw hs (mem_filter.mp hp).1
  have hscale : D^2 * (D * B^2 / ((R*S : ℕ) : ℝ)^2) =
      D^3 * B^2 / ((R*S : ℕ) : ℝ)^2 := by ring
  simpa only [hscale,kernel] using
    exists_pack_lineMassE he (spectralWeight N) N (R*S) R S H F (triplesE e R S H) (coeff w M R S τ)
      (D * B^2 / ((R*S : ℕ) : ℝ)^2) D hS (fun n => (spectralWeight_bounds N n).1) (by positivity) hD hbox hJ hτ (fun _ _ _ hp => (mem_filter.mp hp).2) hcoeff

end Chen1715.Li

end PartRawLineBound

section PartRawMassCore

open Finset TwinSwitch.RChenETwo
open scoped Classical

namespace Chen1715.Li

set_option maxHeartbeats 400000 in
theorem mass_block_squaredE {x y N C : ℝ} {e : ℕ} {T R S H F : ℕ}
    (hn : 1 ≤ N) (hc : 1 ≤ C) (hψ : SpectralAt e x N C)
    (m : MassScales y T R S H F) (hy : y ≤ x)
    (hlo : x^(1/10^8:ℝ) ≤ (T:ℝ)^2/2)
    (U : Finset MassPoint) (t : MassTile)
    (hne : U.Nonempty) (hU : ∀ p ∈ U, p.InBox T R S H F)
    (ht : ∀ p ∈ U, p.w ≠ 0 ∧ p.tile = t) (b : MassPoint → ℂ) :
    ‖∑ p ∈ U, b p * kernel e N p.ρ p.σ p.w‖^2 ≤
      C * x ^ (1/10^12 : ℝ) * (e:ℝ)^6 * (81920 * massCost N R S) *
        (∑ j ∈ t.window, ‖∑ p ∈ U.filter (fun p => p.key = j), b p‖^2) := by
  obtain ⟨hTX,hRX,hSX,hHX,hFX⟩ := m.floor_bounds
  have hmem (p : MassPoint) (hp : p ∈ U) : p.key ∈ t.window := by
    obtain ⟨hρ,_,hσ,_⟩ := MassPoint.key_sizes m.ht m.hr m.hs hTX hRX hSX hHX hFX (hU p hp)
    rw [← (ht p hp).2]
    exact MassTile.key_mem hρ hσ (ht p hp).1
  obtain ⟨p,hp⟩ := hne
  have hparams := MassPoint.tile_parameters m (hU p hp) (ht p hp).1
  have hu : (1 : ℝ) ≤ t.u := by
    rw [← (ht p hp).2]
    exact_mod_cast dyStart_pos p.ρ
  rw [(ht p hp).2] at hparams
  obtain ⟨hv,hw,hwuv,_,hup,hvp⟩ := hparams
  have hρ : T^2 ≤ p.ρ := by
    rw [sq]
    exact Nat.mul_le_mul (mem_Icc.mp (hU p hp).1).1 (mem_Icc.mp (hU p hp).2.1).1
  have hu' : (T:ℝ)^2 ≤ 2*(t.u:ℝ) := by
    rw [← (ht p hp).2]
    exact_mod_cast hρ.trans (le_twice_dyStart p.ρ)
  have hxlow : x^(1/10^8:ℝ) ≤ (t.u:ℝ) := by linarith only [hlo,hu']
  have huR : (t.u : ℝ) ≤ 16 * ((R : ℝ)*S)^2 := by
    rw [m.eq, Nat.cast_mul] at hup
    exact hup
  have hcost := diCost_bound (zero_le_one.trans hn) hu hv hw (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) hwuv huR hvp
  let B := fun u v w => ∑ q ∈ U.filter (fun q => q.key = (u,v,w)), b q
  have hsp := hψ t.u t.v t.k t.neg B hv hw hwuv hxlow
    (hup.trans (m.upper.trans hy)) (hvp.trans (m.upper'.trans hy))
  rw [MassTile.regroup t U hmem b, MassTile.sum_window]
  refine hsp.trans ?_
  have hx : 0 ≤ x := (by positivity : (0 : ℝ) ≤ 16 * (T : ℝ)^2).trans (m.upper.trans hy)
  have hc' : 0 ≤ C := zero_le_one.trans hc
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcost (by positivity))
    (by positivity)

private lemma block_norm_of_square {a C Y A B d z : ℝ}
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hB : 0 ≤ B) (hY : 0 ≤ Y)
    (hd : 0 ≤ d) (hz : 0 ≤ z)
    (h : a^2 ≤ C * Y * (81920 * d) * (A * z * B^2)) :
    a ≤ Real.sqrt (81920*C*A*Y) * B * Real.sqrt (d*z) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  exact h.trans_eq (by ring)

theorem mass_di_nonzeroE {x y N C : ℝ} {e : ℕ} {T R S H F : ℕ} {A B : ℝ}
    (hn : 1 ≤ N) (hc : 1 ≤ C) (hψ : SpectralAt e x N C)
    (m : MassScales y T R S H F) (hy : y ≤ x)
    (hlo : x^(1/10^8:ℝ) ≤ (T:ℝ)^2/2) (hA : 0 ≤ A) (c : MassControl T R S H F A)
    (U : Finset MassPoint) (hU : ∀ p ∈ U, p.InBox T R S H F)
    (b : MassPoint → ℂ) (hB : 0 ≤ B) (hb : ∀ p ∈ U, ‖b p‖ ≤ B) :
    ‖∑ p ∈ U.filter (fun p => ¬ p.w = 0), b p * kernel e N p.ρ p.σ p.w‖ ≤
      A * (Real.sqrt (81920*C*A*(x^(1/10^12 : ℝ)*(e:ℝ)^6)) * B *
        Real.sqrt (massCost N R S * squareVolume T R S H F)) := by
  let V := U.filter (fun p => ¬ p.w = 0)
  let I := V.image MassPoint.tile
  let L := Real.sqrt (81920*C*A*(x^(1/10^12 : ℝ)*(e:ℝ)^6)) * B *
    Real.sqrt (massCost N R S * squareVolume T R S H F)
  have hv : ∀ p ∈ V, p.InBox T R S H F := fun p hp => hU p (mem_filter.mp hp).1
  have hmaps : ∀ p ∈ V, p.tile ∈ I := fun p hp => mem_image_of_mem _ hp
  have hfiber (t : MassTile) (ht : t ∈ I) :
      ‖∑ p ∈ V.filter (fun p => p.tile = t), b p * kernel e N p.ρ p.σ p.w‖ ≤ L := by
    let W := V.filter (fun p => p.tile = t)
    have hw : ∀ p ∈ W, p.InBox T R S H F := fun p hp => hv p (mem_filter.mp hp).1
    have htile : ∀ p ∈ W, p.w ≠ 0 ∧ p.tile = t :=
      fun p hp => ⟨(mem_filter.mp (mem_filter.mp hp).1).2,(mem_filter.mp hp).2⟩
    have hne : W.Nonempty := by
      obtain ⟨p,hp,hpt⟩ := mem_image.mp ht
      exact ⟨p,mem_filter.mpr ⟨hp,hpt⟩⟩
    have hmass := c.off W hw b B hB
      (fun p hp => hb p (mem_filter.mp (mem_filter.mp hp).1).1) t.window t.window_nonzero
    have hcost : 0 ≤ massCost N R S := by unfold massCost; positivity
    have hz : 0 ≤ squareVolume T R S H F := by unfold squareVolume; positivity
    have hx : 0 ≤ x := ((by positivity : 0 ≤ 16*(T:ℝ)^2).trans m.upper).trans hy
    have hh := (mass_block_squaredE hn hc hψ m hy hlo W t hne hw htile b).trans
      (mul_le_mul_of_nonneg_left hmass (by positivity))
    apply block_norm_of_square (zero_le_one.trans hc) hA hB (by positivity) hcost hz
    convert hh using 1 <;> ring
  rw [← sum_fiberwise_of_maps_to hmaps (fun p => b p * kernel e N p.ρ p.σ p.w)]
  refine (norm_sum_le _ _).trans ((sum_le_sum hfiber).trans ?_)
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (c.tiles V hv) (by unfold L; positivity)

end Chen1715.Li

end PartRawMassCore
