import Mathlib

open Finset

namespace MaucAux

lemma U_facts {p r U : ℕ} (hp : p.Prime) (hr : 1 ≤ r) (hU : U = p ^ r) :
    0 < U ∧ 1 < U ∧ p ∣ U := by
  subst hU
  exact ⟨pow_pos hp.pos r, Nat.one_lt_pow (by omega) hp.one_lt, dvd_pow_self p (by omega)⟩

lemma mem_Ir {p r U u : ℕ} (hp : p.Prime) (hr : 1 ≤ r) (hU : U = p ^ r)
    (hu : u ∈ (Icc 1 U).filter (fun m => Nat.Coprime m p)) : 0 < u ∧ u < U ∧ u.Coprime p := by
  obtain ⟨h0, h1, hpU⟩ := U_facts hp hr hU
  rw [mem_filter, mem_Icc] at hu
  refine ⟨by omega, lt_of_le_of_ne hu.1.2 ?_, hu.2⟩
  rintro rfl
  have := Nat.Coprime.coprime_dvd_left hpU hu.2
  exact hp.one_lt.ne' ((Nat.coprime_self p).mp this)

lemma cop_q {p r U q n : ℕ} (hU : U = p ^ r) (hq : q = U * U) (h : n.Coprime p) :
    n.Coprime q := by
  rw [hq, hU]
  exact Nat.Coprime.mul_right (Nat.Coprime.pow_right r h) (Nat.Coprime.pow_right r h)

lemma inj {p r U q u u' t t' : ℕ} (hp : p.Prime) (hr : 1 ≤ r) (hU : U = p ^ r) (hq : q = U * U)
    (hu : u ∈ (Icc 1 U).filter (fun m => Nat.Coprime m p))
    (hu' : u' ∈ (Icc 1 U).filter (fun m => Nat.Coprime m p))
    (ht : t < U) (ht' : t' < U)
    (h : u * (1 + U * t) ≡ u' * (1 + U * t') [MOD q]) : u = u' ∧ t = t' := by
  obtain ⟨hU0, hU1, hpU⟩ := U_facts hp hr hU
  obtain ⟨hu0, huU, hup⟩ := mem_Ir hp hr hU hu
  obtain ⟨hu0', huU', hup'⟩ := mem_Ir hp hr hU hu'
  have hUq : U ∣ q := ⟨U, hq⟩
  have h1 : u * (1 + U * t) ≡ u' * (1 + U * t') [MOD U] := Nat.ModEq.of_dvd hUq h
  have e1 : ∀ v s : ℕ, v * (1 + U * s) ≡ v [MOD U] := by
    intro v s
    unfold Nat.ModEq
    rw [show v * (1 + U * s) = v + U * (v * s) by ring, Nat.add_mul_mod_self_left]
  have huu : u = u' :=
    Nat.ModEq.eq_of_lt_of_lt (((e1 u t).symm.trans h1).trans (e1 u' t')) huU huU'
  subst huu
  refine ⟨rfl, ?_⟩
  have hcop : Nat.gcd q u = 1 := Nat.Coprime.symm (cop_q hU hq hup)
  have h2 := Nat.ModEq.cancel_left_of_coprime hcop h
  have h3 : U * t ≡ U * t' [MOD U * U] := by rw [← hq]; exact Nat.ModEq.add_left_cancel' 1 h2
  exact Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.mul_left_cancel' hU0.ne' h3) ht ht'

lemma card_Ir {p r U : ℕ} (hp : p.Prime) (hr : 1 ≤ r) (hU : U = p ^ r) :
    ((Icc 1 U).filter (fun m => Nat.Coprime m p)).card = U.totient := by
  have := Nat.filter_coprime_Ico_eq_totient U 1
  rw [← this]
  have e : Ico 1 (1 + U) = Icc 1 U := by ext x; simp; omega
  rw [e]
  congr 1
  apply Finset.filter_congr
  intro x _
  rw [hU, Nat.coprime_pow_left_iff (by omega), Nat.coprime_comm]

lemma decomp {p r U q : ℕ} (hp : p.Prime) (hr : 1 ≤ r) (hU : U = p ^ r) (hq : q = U * U)
    (g : ℕ → ℂ) (hg : ∀ m, g (m % q) = g m) :
    ∑ m ∈ (Icc 1 q).filter (fun m => Nat.Coprime m p), g m =
      ∑ u ∈ (Icc 1 U).filter (fun m => Nat.Coprime m p), ∑ t ∈ range U, g (u * (1 + U * t)) := by
  obtain ⟨hU0, hU1, hpU⟩ := U_facts hp hr hU
  have hpq : p ∣ q := hq ▸ dvd_mul_of_dvd_left hpU U
  have hq1 : 1 < q := by rw [hq]; nlinarith
  set Ir := (Icc 1 U).filter (fun m => Nat.Coprime m p) with hIr
  set M := (Icc 1 q).filter (fun m => Nat.Coprime m p) with hM
  rw [← Finset.sum_product' (f := fun u t => g (u * (1 + U * t)))]
  simp_rw [← hg (_ * _)]
  set φ : ℕ × ℕ → ℕ := fun x => x.1 * (1 + U * x.2) % q with hφ
  have hinj : Set.InjOn φ ↑(Ir ×ˢ range U) := by
    rintro ⟨u, t⟩ hx ⟨u', t'⟩ hx' he
    simp only [coe_product, Set.mem_prod, mem_coe, mem_range] at hx hx'
    obtain ⟨h1, h2⟩ := inj hp hr hU hq hx.1 hx'.1 hx.2 hx'.2 he
    rw [h1, h2]
  have hcopx : ∀ x ∈ Ir ×ˢ range U, (x.1 * (1 + U * x.2)).Coprime p := by
    rintro ⟨u, t⟩ hx
    simp only [mem_product, mem_range] at hx
    obtain ⟨_, _, hup⟩ := mem_Ir hp hr hU hx.1
    refine Nat.coprime_mul_iff_left.mpr ⟨hup, ?_⟩
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
    intro hd
    have : p ∣ U * t := Dvd.dvd.mul_right hpU t
    have := (Nat.dvd_add_right this).mp (by rwa [add_comm] at hd)
    exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  have hsub : (Ir ×ˢ range U).image φ ⊆ M := by
    intro m hm
    rw [mem_image] at hm
    obtain ⟨x, hx, rfl⟩ := hm
    have hc := hcopx x hx
    have hc' : (x.1 * (1 + U * x.2) % q).Coprime p := by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp] at hc ⊢
      rwa [Nat.dvd_mod_iff hpq]
    rw [hM, mem_filter, mem_Icc]
    refine ⟨⟨?_, (Nat.mod_lt _ (by omega)).le⟩, hc'⟩
    rcases Nat.eq_zero_or_pos (x.1 * (1 + U * x.2) % q) with h0 | h0
    · rw [h0] at hc'
      exact absurd (Nat.coprime_zero_left p |>.mp hc') hp.one_lt.ne'
    · exact h0
  have hcard : M.card ≤ ((Ir ×ˢ range U).image φ).card := by
    rw [card_image_of_injOn hinj, card_product, card_range, hIr, card_Ir hp hr hU]
    have := Nat.filter_coprime_Ico_eq_totient q 1
    have e : Ico 1 (1 + q) = Icc 1 q := by ext x; simp; omega
    rw [e] at this
    have e2 : M = (Icc 1 q).filter (fun x => q.Coprime x) := by
      rw [hM]
      apply Finset.filter_congr
      intro x _
      rw [hq, hU, ← pow_add, Nat.coprime_pow_left_iff (by omega), Nat.coprime_comm]
    rw [e2, this, hq, Nat.totient_mul_of_dvd (dvd_refl U), mul_comm]
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  rw [← heq, Finset.sum_image hinj]


lemma eU_pow (U k : ℕ) :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((k : ℂ) / (U : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I / U) ^ k := by
  rw [← Complex.exp_nat_mul]; congr 1; ring

lemma eq_mul {U q : ℕ} (hq : q = U * U) (hU0 : U ≠ 0) (u t : ℕ) :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((u * (1 + U * t) : ℕ) : ℂ) / (q : ℂ))) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((u : ℂ) / (q : ℂ))) *
        Complex.exp (2 * Real.pi * Complex.I / U) ^ (u * t) := by
  rw [← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  have : (U : ℂ) ≠ 0 := by exact_mod_cast hU0
  rw [hq]; push_cast; field_simp

lemma eq_mod (q m : ℕ) (hq : q ≠ 0) :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((m % q : ℕ) : ℂ) / (q : ℂ))) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) / (q : ℂ))) := by
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq
  conv_rhs => rw [← Nat.mod_add_div m q]
  rw [show 2 * (Real.pi : ℂ) * Complex.I * ((((m % q + q * (m / q)) : ℕ) : ℂ) / (q : ℂ)) =
      2 * (Real.pi : ℂ) * Complex.I * (((m % q : ℕ) : ℂ) / (q : ℂ)) + ((m / q : ℕ) : ℂ) * (2 * Real.pi * Complex.I) by
    push_cast; field_simp]
  rw [Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

lemma chi_pow {U q : ℕ} [NeZero q] (hq : q = U * U) (χ : DirichletCharacter ℂ q) (t : ℕ) :
    χ ((1 + U * t : ℕ) : ZMod q) = χ ((1 + U : ℕ) : ZMod q) ^ t := by
  have hUU : (U : ZMod q) * U = 0 := by rw [← Nat.cast_mul, ← hq, ZMod.natCast_self]
  rw [← map_pow]
  congr 1
  induction t with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← ih]
    push_cast
    linear_combination (-(n : ZMod q)) * hUU

lemma zeta_pow {U q : ℕ} [NeZero q] (hq : q = U * U) (χ : DirichletCharacter ℂ q) :
    χ ((1 + U : ℕ) : ZMod q) ^ U = 1 := by
  rw [← chi_pow hq, ← hq]
  simp

lemma gs {U : ℕ} (z : ℂ) (hz : z ^ U = 1) :
    ∑ t ∈ range U, z ^ t = if z = 1 then (U : ℂ) else 0 := by
  split_ifs with h
  · simp [h]
  · rw [geom_sum_eq h, hz]; simp

lemma inner_sum {U q : ℕ} [NeZero q] (hq : q = U * U) (hU0 : U ≠ 0) (χ : DirichletCharacter ℂ q)
    (u : ℕ) :
    ∑ t ∈ range U, star (χ ((u * (1 + U * t) : ℕ) : ZMod q)) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((u * (1 + U * t) : ℕ) : ℂ) / (q : ℂ))) =
      star (χ (u : ZMod q)) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((u : ℂ) / (q : ℂ))) *
        (if χ ((1 + U : ℕ) : ZMod q) = Complex.exp (2 * Real.pi * Complex.I / U) ^ u
          then (U : ℂ) else 0) := by
  set ζ := χ ((1 + U : ℕ) : ZMod q) with hζ
  set ω := Complex.exp (2 * Real.pi * Complex.I / U) with hω
  have hωU : ω ^ U = 1 := (Complex.isPrimitiveRoot_exp U hU0).pow_eq_one
  have hζU : ζ ^ U = 1 := zeta_pow hq χ
  have hnorm : ‖ζ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hζU hU0
  have hss : star ζ * ζ = 1 := by
    have := RCLike.conj_mul ζ
    rw [hnorm] at this
    simpa using this
  have key : ∀ t, star (χ ((u * (1 + U * t) : ℕ) : ZMod q)) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((u * (1 + U * t) : ℕ) : ℂ) / (q : ℂ))) =
      star (χ (u : ZMod q)) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((u : ℂ) / (q : ℂ))) *
        (star ζ * ω ^ u) ^ t := by
    intro t
    rw [eq_mul hq hU0, Nat.cast_mul, map_mul, chi_pow hq, star_mul', star_pow, mul_pow, ← pow_mul,
      mul_comm u t]
    ring
  rw [sum_congr rfl (fun t _ => key t), ← mul_sum, gs]
  · congr 1
    apply if_congr _ rfl rfl
    constructor
    · intro h
      calc ζ = ζ * (star ζ * ω ^ u) := by rw [h, mul_one]
        _ = (star ζ * ζ) * ω ^ u := by ring
        _ = ω ^ u := by rw [hss, one_mul]
    · intro h; rw [← h, hss]
  · rw [mul_pow, ← star_pow, hζU, ← pow_mul, mul_comm u U, pow_mul, hωU]; simp


lemma W_facts {p r U q : ℕ} (hp : p.Prime) (hr : 1 ≤ r) (hU : U = p ^ r) (hq : q = U * U) :
    p ^ (2 * r - 1) ∣ q ∧ p ^ (2 * r - 1) = U * p ^ (r - 1) ∧ p ^ (2 * r - 1) < q ∧
      1 < p ^ (2 * r - 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hq, hU, ← pow_add]; exact pow_dvd_pow p (by omega)
  · rw [hU, ← pow_add]; congr 1; omega
  · rw [hq, hU, ← pow_add]; exact Nat.pow_lt_pow_right hp.one_lt (by omega)
  · exact Nat.one_lt_pow (by omega) hp.one_lt

lemma primP {p r U q c : ℕ} [NeZero q] (hp : p.Prime) (hr : 1 ≤ r) (hU : U = p ^ r)
    (hq : q = U * U) (χ : DirichletCharacter ℂ q) (hc : c.Coprime p)
    (hζ : χ ((1 + U : ℕ) : ZMod q) = Complex.exp (2 * Real.pi * Complex.I / U) ^ c) :
    χ.IsPrimitive := by
  obtain ⟨hU0, hU1, hpU⟩ := U_facts hp hr hU
  obtain ⟨hWq, hUW, hWlt, hW1⟩ := W_facts hp hr hU hq
  by_contra hnp
  set W := p ^ (2 * r - 1) with hW
  have hcd : χ.conductor ∣ W := by
    have h1 : χ.conductor ∣ p ^ (2 * r) := by
      have hq2 : q = p ^ (2 * r) := by rw [hq, hU, ← pow_add, two_mul]
      exact χ.conductor_dvd_level.trans (dvd_of_eq hq2)
    obtain ⟨k, hk, hk'⟩ := (Nat.dvd_prime_pow hp).mp h1
    have hk2 : k ≠ 2 * r := by
      intro h; apply hnp
      rw [DirichletCharacter.isPrimitive_def, hk', h, hq, hU, ← pow_add, two_mul]
    rw [hk', hW]; exact pow_dvd_pow p (by omega)
  have hft : χ.FactorsThrough W := DirichletCharacter.FactorsThrough.mono χ χ.factorsThrough_conductor hcd hWq
  have h1W : χ ((1 + W : ℕ) : ZMod q) = 1 := by
    obtain ⟨hd, χ₀, hχ₀⟩ := hft
    have hcop : IsCoprime ((1 + W : ℕ) : ℤ) (q : ℤ) := by
      rw [Nat.isCoprime_iff_coprime]
      apply cop_q hU hq
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
      intro hd'
      have : p ∣ W := dvd_pow_self p (by omega)
      exact hp.one_lt.ne' (Nat.dvd_one.mp ((Nat.dvd_add_left this).mp hd'))
    have := DirichletCharacter.changeLevel_eq_cast_of_dvd' χ₀ hd hcop
    rw [hχ₀]
    have e : ((1 + W : ℕ) : ZMod q) = (((1 + W : ℕ) : ℤ) : ZMod q) := by push_cast; rfl
    rw [e, this]
    have e2 : (((1 + W : ℕ) : ℤ) : ZMod W) = 1 := by push_cast; simp
    rw [e2, map_one]
  rw [hUW, chi_pow hq, hζ, ← pow_mul] at h1W
  have hdvd := (Complex.isPrimitiveRoot_exp U hU0.ne').pow_eq_one_iff_dvd _ |>.mp h1W
  rw [hU] at hdvd
  have hpr : p ^ r = p ^ (r - 1) * p := by rw [← pow_succ]; congr 1; omega
  rw [hpr, mul_comm c] at hdvd
  have hpc : p ∣ c := Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos _) hdvd
  exact (Nat.Prime.coprime_iff_not_dvd hp).mp (Nat.coprime_comm.mp hc) hpc

lemma primQ {p r U q k : ℕ} [NeZero q] (hp : p.Prime) (hr : 1 ≤ r) (hU : U = p ^ r)
    (hq : q = U * U) (χ : DirichletCharacter ℂ q) (hk : p ∣ k)
    (hζ : χ ((1 + U : ℕ) : ZMod q) = Complex.exp (2 * Real.pi * Complex.I / U) ^ k) :
    ¬ χ.IsPrimitive := by
  obtain ⟨hU0, hU1, hpU⟩ := U_facts hp hr hU
  obtain ⟨hWq, hUW, hWlt, hW1⟩ := W_facts hp hr hU hq
  set W := p ^ (2 * r - 1) with hW
  intro hprim
  have hft : χ.FactorsThrough W := by
    rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap hWq]
    intro y hy
    rw [MonoidHom.mem_ker] at hy ⊢
    have hy' : ((ZMod.unitsMap hWq y : (ZMod W)ˣ) : ZMod W) = 1 := by rw [hy]; rfl
    rw [ZMod.unitsMap_val, ZMod.cast_eq_val, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff'] at hy'
    rw [Nat.mod_eq_of_lt hW1] at hy'
    have hyv : (y : ZMod q) = ((1 + U * (p ^ (r - 1) * ((y : ZMod q).val / W)) : ℕ) : ZMod q) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val (y : ZMod q), ← Nat.mod_add_div (y : ZMod q).val W]
      rw [hy', hUW, mul_assoc]
    ext
    rw [MulChar.coe_toUnitHom, hyv, chi_pow hq, hζ, ← pow_mul]
    obtain ⟨k', rfl⟩ := hk
    have : p * k' * (p ^ (r - 1) * ((y : ZMod q).val / W)) = U * (k' * ((y : ZMod q).val / W)) := by
      rw [hU]
      have hpr : p ^ r = p * p ^ (r - 1) := by rw [← pow_succ']; congr 1; omega
      rw [hpr]; ring
    rw [this, pow_mul, (Complex.isPrimitiveRoot_exp U hU0.ne').pow_eq_one, one_pow]
    rfl
  have : χ.conductor ≤ W := Nat.sInf_le hft
  rw [DirichletCharacter.isPrimitive_def] at hprim
  omega


lemma tau_formula {p r U q : ℕ} [NeZero q] (hp : p.Prime) (hr : 1 ≤ r) (hU : U = p ^ r)
    (hq : q = U * U) (χ : DirichletCharacter ℂ q) :
    ∑ m ∈ (Icc 1 q).filter (fun m => Nat.Coprime m p),
        star (χ (m : ZMod q)) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) / (q : ℂ))) =
      ∑ u ∈ (Icc 1 U).filter (fun m => Nat.Coprime m p),
        star (χ (u : ZMod q)) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((u : ℂ) / (q : ℂ))) *
        (if χ ((1 + U : ℕ) : ZMod q) = Complex.exp (2 * Real.pi * Complex.I / U) ^ u
          then (U : ℂ) else 0) := by
  obtain ⟨hU0, hU1, hpU⟩ := U_facts hp hr hU
  refine (decomp hp hr hU hq _ ?_).trans ?_
  · intro m
    rw [eq_mod q m (NeZero.ne q), ZMod.natCast_mod]
  · exact sum_congr rfl (fun u _ => inner_sum hq hU0.ne' χ u)

lemma omega_inj {p r U u u' : ℕ} (hp : p.Prime) (hr : 1 ≤ r) (hU : U = p ^ r)
    (hu : u ∈ (Icc 1 U).filter (fun m => Nat.Coprime m p))
    (hu' : u' ∈ (Icc 1 U).filter (fun m => Nat.Coprime m p))
    (h : Complex.exp (2 * Real.pi * Complex.I / U) ^ u = Complex.exp (2 * Real.pi * Complex.I / U) ^ u') :
    u = u' := by
  obtain ⟨hU0, hU1, hpU⟩ := U_facts hp hr hU
  exact (Complex.isPrimitiveRoot_exp U hU0.ne').pow_inj (mem_Ir hp hr hU hu).2.1
    (mem_Ir hp hr hU hu').2.1 h

lemma part1 {p r U q : ℕ} [NeZero q] (hp : p.Prime) (hr : 1 ≤ r) (hU : U = p ^ r)
    (hq : q = U * U) (χ : DirichletCharacter ℂ q) :
    let tauBar : ℂ := Finset.sum ((Finset.Icc 1 q).filter (fun m => Nat.Coprime m p)) (fun m => star (χ (m : ZMod q)) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) / (q : ℂ))));
    (¬ χ.IsPrimitive → tauBar = 0) ∧ (χ.IsPrimitive → ∃! c : ℕ, c ∈ (Finset.Icc 1 U).filter (fun m => Nat.Coprime m p) ∧ χ ((1 + U : ℕ) : ZMod q) = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((c : ℂ) / (U : ℂ))) ∧ tauBar = (U : ℂ) * star (χ (c : ZMod q)) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((c : ℂ) / (q : ℂ)))) := by
  intro tauBar
  obtain ⟨hU0, hU1, hpU⟩ := U_facts hp hr hU
  have hprim := Complex.isPrimitiveRoot_exp U hU0.ne'
  have htau : tauBar = _ := tau_formula hp hr hU hq χ
  have hval : ∀ c ∈ (Icc 1 U).filter (fun m => Nat.Coprime m p),
      χ ((1 + U : ℕ) : ZMod q) = Complex.exp (2 * Real.pi * Complex.I / U) ^ c →
      tauBar = (U : ℂ) * star (χ (c : ZMod q)) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((c : ℂ) / (q : ℂ))) := by
    intro c hc hζ
    rw [htau, sum_eq_single c]
    · rw [if_pos hζ]; ring
    · intro b hb hbc
      rw [if_neg, mul_zero]
      intro h
      exact hbc (omega_inj hp hr hU hb hc (h.symm.trans hζ))
    · intro h; exact absurd hc h
  constructor
  · intro hnp
    rw [htau]
    apply sum_eq_zero
    intro u hu
    rw [if_neg, mul_zero]
    intro h
    exact hnp (primP hp hr hU hq χ (mem_Ir hp hr hU hu).2.2 h)
  · intro hpr
    haveI : NeZero U := ⟨hU0.ne'⟩
    obtain ⟨k, hk, hkζ⟩ := hprim.eq_pow_of_pow_eq_one (zeta_pow hq χ)
    have hkp : ¬ p ∣ k := fun h => primQ hp hr hU hq χ h hkζ.symm hpr
    have hkIr : k ∈ (Icc 1 U).filter (fun m => Nat.Coprime m p) := by
      rw [mem_filter, mem_Icc]
      refine ⟨⟨?_, hk.le⟩, ?_⟩
      · rcases Nat.eq_zero_or_pos k with h0 | h0
        · exact absurd (h0 ▸ dvd_zero p) hkp
        · exact h0
      · exact Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hkp)
    refine ⟨k, ⟨hkIr, by rw [eU_pow]; exact hkζ.symm, hval k hkIr hkζ.symm⟩, ?_⟩
    rintro c ⟨hc, hcζ, _⟩
    rw [eU_pow] at hcζ
    exact omega_inj hp hr hU hc hkIr (hcζ.symm.trans hkζ.symm)


lemma star_chi {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {b : ZMod q} (hb : IsUnit b) :
    star (χ b) = χ b⁻¹ := by
  rw [MulChar.star_apply', MulChar.inv_apply_eq_inv']
  have h1 : χ b * χ b⁻¹ = 1 := by rw [← map_mul, ZMod.mul_inv_of_unit b hb, map_one]
  exact (eq_inv_of_mul_eq_one_right h1).symm

lemma orth {q : ℕ} [NeZero q] (a b : ZMod q) (hb : IsUnit b) :
    ∑ χ : DirichletCharacter ℂ q, χ a * star (χ b) = if a = b then (q.totient : ℂ) else 0 := by
  calc ∑ χ : DirichletCharacter ℂ q, χ a * star (χ b)
      = ∑ χ : DirichletCharacter ℂ q, χ b⁻¹ * χ a :=
        sum_congr rfl (fun χ _ => by rw [star_chi χ hb, mul_comm])
    _ = if b = a then (q.totient : ℂ) else 0 := DirichletCharacter.sum_char_inv_mul_char_eq ℂ hb a
    _ = if a = b then (q.totient : ℂ) else 0 := by
        by_cases h : a = b
        · rw [if_pos h, if_pos h.symm]
        · rw [if_neg h, if_neg (Ne.symm h)]

lemma ind_sum {U q : ℕ} [NeZero q] (hq : q = U * U) (hU0 : U ≠ 0) (χ : DirichletCharacter ℂ q)
    (c : ℕ) :
    ∑ t ∈ range U, (star (χ ((1 + U : ℕ) : ZMod q)) * Complex.exp (2 * Real.pi * Complex.I / U) ^ c) ^ t =
      if χ ((1 + U : ℕ) : ZMod q) = Complex.exp (2 * Real.pi * Complex.I / U) ^ c
        then (U : ℂ) else 0 := by
  set ζ := χ ((1 + U : ℕ) : ZMod q) with hζ
  set ω := Complex.exp (2 * Real.pi * Complex.I / U) with hω
  have hωU : ω ^ U = 1 := (Complex.isPrimitiveRoot_exp U hU0).pow_eq_one
  have hζU : ζ ^ U = 1 := zeta_pow hq χ
  have hnorm : ‖ζ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hζU hU0
  have hss : star ζ * ζ = 1 := by
    have := RCLike.conj_mul ζ
    rw [hnorm] at this
    simpa using this
  rw [gs]
  · apply if_congr _ rfl rfl
    constructor
    · intro h
      calc ζ = ζ * (star ζ * ω ^ c) := by rw [h, mul_one]
        _ = (star ζ * ζ) * ω ^ c := by ring
        _ = ω ^ c := by rw [hss, one_mul]
    · intro h; rw [← h, hss]
  · rw [mul_pow, ← star_pow, hζU, ← pow_mul, mul_comm c U, pow_mul, hωU]; simp

lemma cast_eq_iff {p r U q w w' t : ℕ} [NeZero q] (hp : p.Prime) (hr : 1 ≤ r) (hU : U = p ^ r)
    (hq : q = U * U)
    (hw : w ∈ (Icc 1 U).filter (fun m => Nat.Coprime m p))
    (hw' : w' ∈ (Icc 1 U).filter (fun m => Nat.Coprime m p)) (ht : t < U) :
    ((w : ℕ) : ZMod q) = ((w' * (1 + U * t) : ℕ) : ZMod q) ↔ w' = w ∧ t = 0 := by
  obtain ⟨hU0, hU1, hpU⟩ := U_facts hp hr hU
  constructor
  · intro h
    rw [ZMod.natCast_eq_natCast_iff] at h
    have h' : w * (1 + U * 0) ≡ w' * (1 + U * t) [MOD q] := by simpa using h
    obtain ⟨h1, h2⟩ := inj hp hr hU hq hw hw' hU0 ht h'
    exact ⟨h1.symm, h2.symm⟩
  · rintro ⟨rfl, rfl⟩
    simp

lemma mem_M {p r U q m : ℕ} (hp : p.Prime) (hr : 1 ≤ r) (hU : U = p ^ r) (hq : q = U * U)
    (hm : m ∈ (Icc 1 q).filter (fun m => Nat.Coprime m p)) : m < q ∧ m.Coprime p := by
  obtain ⟨hU0, hU1, hpU⟩ := U_facts hp hr hU
  have hpq : p ∣ q := hq ▸ dvd_mul_of_dvd_left hpU U
  rw [mem_filter, mem_Icc] at hm
  refine ⟨lt_of_le_of_ne hm.1.2 ?_, hm.2⟩
  rintro rfl
  have := Nat.Coprime.coprime_dvd_left hpq hm.2
  exact hp.one_lt.ne' ((Nat.coprime_self p).mp this)

lemma natmod_mem_M {p r U q N : ℕ} (hp : p.Prime) (hr : 1 ≤ r) (hU : U = p ^ r) (hq : q = U * U)
    (hN : N.Coprime p) : N % q ∈ (Icc 1 q).filter (fun m => Nat.Coprime m p) := by
  obtain ⟨hU0, hU1, hpU⟩ := U_facts hp hr hU
  have hpq : p ∣ q := hq ▸ dvd_mul_of_dvd_left hpU U
  have hq0 : 0 < q := by rw [hq]; positivity
  have hc' : (N % q).Coprime p := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp] at hN ⊢
    rwa [Nat.dvd_mod_iff hpq]
  rw [mem_filter, mem_Icc]
  refine ⟨⟨?_, (Nat.mod_lt _ hq0).le⟩, hc'⟩
  rcases Nat.eq_zero_or_pos (N % q) with h0 | h0
  · rw [h0] at hc'
    exact absurd (Nat.coprime_zero_left p |>.mp hc') hp.one_lt.ne'
  · exact h0

lemma fhat_eval {p r U q c : ℕ} [NeZero q] (hp : p.Prime) (hr : 1 ≤ r) (hU : U = p ^ r)
    (hq : q = U * U) (χ : DirichletCharacter ℂ q)
    (hc : c ∈ (Icc 1 U).filter (fun m => Nat.Coprime m p)) :
    ∑ m ∈ (Icc 1 q).filter (fun m => Nat.Coprime m p),
      (if m % U = c % U then star (χ (m : ZMod q)) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) / (q : ℂ))) else 0) =
      star (χ (c : ZMod q)) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((c : ℂ) / (q : ℂ))) *
        (if χ ((1 + U : ℕ) : ZMod q) = Complex.exp (2 * Real.pi * Complex.I / U) ^ c
          then (U : ℂ) else 0) := by
  obtain ⟨hU0, hU1, hpU⟩ := U_facts hp hr hU
  have hUq : U ∣ q := ⟨U, hq⟩
  have e1 : ∀ v s : ℕ, v * (1 + U * s) % U = v % U := by
    intro v s
    rw [show v * (1 + U * s) = v + U * (v * s) by ring, Nat.add_mul_mod_self_left]
  refine (decomp hp hr hU hq _ ?_).trans ?_
  · intro m
    rw [eq_mod q m (NeZero.ne q), ZMod.natCast_mod, Nat.mod_mod_of_dvd m hUq]
  · rw [sum_eq_single c]
    · rw [← inner_sum hq hU0.ne' χ c]
      apply sum_congr rfl
      intro t _
      rw [if_pos (e1 c t)]
    · intro b hb hbc
      apply sum_eq_zero
      intro t _
      rw [if_neg]
      rw [e1 b t, Nat.mod_eq_of_lt (mem_Ir hp hr hU hb).2.1, Nat.mod_eq_of_lt (mem_Ir hp hr hU hc).2.1]
      exact hbc
    · intro h; exact absurd hc h

lemma inversion {p r U q c N : ℕ} [NeZero q] (hp : p.Prime) (hr : 1 ≤ r) (hU : U = p ^ r)
    (hq : q = U * U) (hN : N.Coprime p) :
    ∑ χ : DirichletCharacter ℂ q, χ (N : ZMod q) *
      ∑ m ∈ (Icc 1 q).filter (fun m => Nat.Coprime m p),
        (if m % U = c % U then star (χ (m : ZMod q)) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) / (q : ℂ))) else 0) =
      (q.totient : ℂ) * (if N % U = c % U then
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((N : ℂ) / (q : ℂ))) else 0) := by
  obtain ⟨hU0, hU1, hpU⟩ := U_facts hp hr hU
  have hUq : U ∣ q := ⟨U, hq⟩
  simp_rw [mul_sum]
  rw [sum_comm]
  have key : ∀ m ∈ (Icc 1 q).filter (fun m => Nat.Coprime m p),
      ∑ χ : DirichletCharacter ℂ q, χ (N : ZMod q) *
        (if m % U = c % U then star (χ (m : ZMod q)) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) / (q : ℂ))) else 0) =
      if N % q = m then (q.totient : ℂ) * (if N % U = c % U then
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((N : ℂ) / (q : ℂ))) else 0) else 0 := by
    intro m hm
    obtain ⟨hmq, hmp⟩ := mem_M hp hr hU hq hm
    have hunit : IsUnit (m : ZMod q) := (ZMod.isUnit_iff_coprime m q).mpr (cop_q hU hq hmp)
    have hcast : ((N : ℕ) : ZMod q) = (m : ZMod q) ↔ N % q = m := by
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hmq]
    by_cases hmc : m % U = c % U
    · simp_rw [if_pos hmc]
      have : ∀ χ : DirichletCharacter ℂ q, χ (N : ZMod q) * (star (χ (m : ZMod q)) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) / (q : ℂ)))) =
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) / (q : ℂ))) *
            (χ (N : ZMod q) * star (χ (m : ZMod q))) := fun χ => by ring
      rw [sum_congr rfl (fun χ _ => this χ), ← mul_sum, orth _ _ hunit]
      by_cases hNm : N % q = m
      · rw [if_pos (hcast.mpr hNm), if_pos hNm, ← hNm, eq_mod q N (NeZero.ne q)]
        rw [← hNm, Nat.mod_mod_of_dvd N hUq] at hmc
        rw [if_pos hmc]; ring
      · rw [if_neg (fun h => hNm (hcast.mp h)), if_neg hNm, mul_zero]
    · simp_rw [if_neg hmc, mul_zero, sum_const_zero]
      by_cases hNm : N % q = m
      · rw [if_pos hNm, if_neg, mul_zero]
        rw [← hNm, Nat.mod_mod_of_dvd N hUq] at hmc
        exact hmc
      · rw [if_neg hNm]
  rw [sum_congr rfl key, sum_ite_eq]
  rw [if_pos (natmod_mem_M hp hr hU hq hN)]


lemma cop_mul {p r U u t : ℕ} (hp : p.Prime) (hr : 1 ≤ r) (hU : U = p ^ r)
    (hu : u ∈ (Icc 1 U).filter (fun m => Nat.Coprime m p)) : (u * (1 + U * t)).Coprime p := by
  obtain ⟨hU0, hU1, hpU⟩ := U_facts hp hr hU
  obtain ⟨_, _, hup⟩ := mem_Ir hp hr hU hu
  refine Nat.coprime_mul_iff_left.mpr ⟨hup, ?_⟩
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
  intro hd
  have : p ∣ U * t := Dvd.dvd.mul_right hpU t
  have := (Nat.dvd_add_right this).mp (by rwa [add_comm] at hd)
  exact hp.one_lt.ne' (Nat.dvd_one.mp this)

lemma reorder {ι α β γ : Type*} (X : Finset ι) (T : Finset α) (W : Finset β) (W' : Finset γ)
    (F : ι → α → β → γ → ℂ) :
    ∑ x ∈ X, ∑ t ∈ T, ∑ w ∈ W, ∑ w' ∈ W', F x t w w' =
      ∑ t ∈ T, ∑ w ∈ W, ∑ w' ∈ W', ∑ x ∈ X, F x t w w' := by
  rw [sum_comm]; apply sum_congr rfl; intro t _; rw [sum_comm]; apply sum_congr rfl
  intro w _; rw [sum_comm]

lemma pc {p r U q : ℕ} [NeZero q] (hp : p.Prime) (hr : 1 ≤ r) (hU : U = p ^ r)
    (hq : q = U * U) (α : ℕ → ℂ) (c : ℕ) :
    ∑ χ : DirichletCharacter ℂ q,
      (if χ ((1 + U : ℕ) : ZMod q) = Complex.exp (2 * Real.pi * Complex.I / U) ^ c then
        (U : ℝ) * ‖∑ w ∈ (Icc 1 U).filter (fun m => Nat.Coprime m p), α w * χ (w : ZMod q)‖ ^ 2
        else 0) =
      (q.totient : ℝ) * ∑ w ∈ (Icc 1 U).filter (fun m => Nat.Coprime m p), ‖α w‖ ^ 2 := by
  obtain ⟨hU0, hU1, hpU⟩ := U_facts hp hr hU
  set Ir := (Icc 1 U).filter (fun m => Nat.Coprime m p) with hIr
  set ω := Complex.exp (2 * Real.pi * Complex.I / U) with hω
  have hnsq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
    intro z; rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have key : ∀ χ : DirichletCharacter ℂ q,
      (((if χ ((1 + U : ℕ) : ZMod q) = ω ^ c then
        (U : ℝ) * ‖∑ w ∈ Ir, α w * χ (w : ZMod q)‖ ^ 2 else 0) : ℝ) : ℂ) =
      ∑ t ∈ range U, ∑ w ∈ Ir, ∑ w' ∈ Ir, ω ^ (c * t) * (α w * star (α w')) *
        (χ (w : ZMod q) * star (χ ((w' * (1 + U * t) : ℕ) : ZMod q))) := by
    intro χ
    have h1 : (((if χ ((1 + U : ℕ) : ZMod q) = ω ^ c then
        (U : ℝ) * ‖∑ w ∈ Ir, α w * χ (w : ZMod q)‖ ^ 2 else 0) : ℝ) : ℂ) =
        (if χ ((1 + U : ℕ) : ZMod q) = ω ^ c then (U : ℂ) else 0) *
          ((∑ w ∈ Ir, α w * χ (w : ZMod q)) * star (∑ w ∈ Ir, α w * χ (w : ZMod q))) := by
      split_ifs
      · rw [Complex.ofReal_mul, hnsq]; push_cast; ring
      · simp
    rw [h1, ← ind_sum hq hU0.ne' χ c, sum_mul]
    apply sum_congr rfl
    intro t _
    rw [star_sum, sum_mul_sum, mul_sum]
    apply sum_congr rfl
    intro w _
    rw [mul_sum]
    apply sum_congr rfl
    intro w' _
    rw [Nat.cast_mul, map_mul, chi_pow hq]
    simp only [star_mul', star_pow, ← hω]
    rw [pow_mul, mul_pow]
    ring
  have hterm : ∀ t ∈ range U, ∀ w ∈ Ir, ∀ w' ∈ Ir,
      ∑ χ : DirichletCharacter ℂ q, ω ^ (c * t) * (α w * star (α w')) *
        (χ (w : ZMod q) * star (χ ((w' * (1 + U * t) : ℕ) : ZMod q))) =
      if w' = w ∧ t = 0 then (q.totient : ℂ) * (α w * star (α w)) else 0 := by
    intro t ht w hw w' hw'
    have hunit : IsUnit ((w' * (1 + U * t) : ℕ) : ZMod q) :=
      (ZMod.isUnit_iff_coprime _ q).mpr (cop_q hU hq (cop_mul hp hr hU hw'))
    rw [← mul_sum, orth _ _ hunit]
    have hiff := cast_eq_iff (q := q) hp hr hU hq hw hw' (mem_range.mp ht)
    by_cases h : w' = w ∧ t = 0
    · rw [if_pos h, if_pos (hiff.mpr h)]
      obtain ⟨rfl, rfl⟩ := h
      simp only [mul_zero, pow_zero, one_mul]; ring
    · rw [if_neg h, if_neg (fun h' => h (hiff.mp h')), mul_zero]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, sum_congr rfl (fun χ _ => key χ), reorder]
  rw [sum_congr rfl (fun t ht => sum_congr rfl (fun w hw => sum_congr rfl
    (fun w' hw' => hterm t ht w hw w' hw')))]
  rw [sum_eq_single 0]
  · rw [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_natCast, mul_sum]
    apply sum_congr rfl
    intro w hw
    rw [sum_eq_single w]
    · rw [if_pos ⟨rfl, rfl⟩, hnsq]
    · intro b _ hb; rw [if_neg (fun h => hb h.1)]
    · intro h; exact absurd hw h
  · intro t _ ht0
    apply sum_eq_zero; intro w _; apply sum_eq_zero; intro w' _
    rw [if_neg (fun h => ht0 h.2)]
  · intro h; exact absurd (mem_range.mpr hU0) h

lemma final_ineq (Ir : Finset ℕ) (Sn : ℕ → ℝ) (hnn : ∀ c, 0 ≤ Sn c) (q : ℝ) (hq : 0 < q) (K : ℝ)
    (hK : 0 ≤ K) (hb : ∀ c ∈ Ir, Sn c ≤ K * Real.sqrt q * Ir.card) (hcard : 0 < Ir.card) :
    (Real.sqrt q / Ir.card) * ((∑ c ∈ Ir, Sn c) / (q ^ ((3 : ℝ) / 2))) ^ 2 ≤
        (∑ c ∈ Ir, Sn c ^ 2) / (q ^ ((5 : ℝ) / 2)) ∧
      (∑ c ∈ Ir, Sn c ^ 2) / (q ^ ((5 : ℝ) / 2)) ≤
        K * ((Ir.card : ℝ) / Real.sqrt q) * ((∑ c ∈ Ir, Sn c) / (q ^ ((3 : ℝ) / 2))) := by
  set s := Real.sqrt q with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr hq
  have hsq : q = s ^ 2 := (Real.sq_sqrt hq.le).symm
  have h32 : q ^ ((3 : ℝ) / 2) = s ^ 3 := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hq, Real.rpow_one,
      ← Real.sqrt_eq_rpow, hsq]
    rw [Real.sqrt_sq hs0.le]; ring
  have h52 : q ^ ((5 : ℝ) / 2) = s ^ 5 := by
    rw [show (5 : ℝ) / 2 = 2 + 1 / 2 by norm_num, Real.rpow_add hq, Real.rpow_two,
      ← Real.sqrt_eq_rpow, hsq]
    rw [Real.sqrt_sq hs0.le]; ring
  set L := ∑ c ∈ Ir, Sn c with hL
  set E := ∑ c ∈ Ir, Sn c ^ 2 with hE
  set n : ℝ := (Ir.card : ℝ) with hn
  have hn0 : 0 < n := by rw [hn]; exact_mod_cast hcard
  have hL0 : 0 ≤ L := sum_nonneg (fun c _ => hnn c)
  have hCS : L ^ 2 ≤ n * E := sq_sum_le_card_mul_sum_sq
  have hEL : E ≤ K * s * n * L := by
    rw [hE, hL, mul_sum]
    apply sum_le_sum
    intro c hc
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hb c hc) (hnn c) |>.trans_eq (by ring)
  rw [h32, h52]
  constructor
  · rw [div_pow, ← pow_mul]
    rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hn0 (pow_pos hs0 _)) (pow_pos hs0 5)]
    calc s * L ^ 2 * s ^ 5 = s ^ 6 * L ^ 2 := by ring
      _ ≤ s ^ 6 * (n * E) := mul_le_mul_of_nonneg_left hCS (pow_nonneg hs0.le 6)
      _ = E * (n * s ^ (3 * 2)) := by ring
  · rw [div_le_iff₀ (pow_pos hs0 5)]
    have : K * (n / s) * (L / s ^ 3) * s ^ 5 = K * s * n * L := by field_simp
    rw [this]; exact hEL

lemma prod4 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (X : Finset ℕ) (a : ℕ)
    (f1 f2 f3 f4 : ℕ → ℂ) :
    ∑ t ∈ (X ×ˢ X) ×ˢ (X ×ˢ X), f1 t.1.1 * f2 t.1.2 * f3 t.2.1 * f4 t.2.2 *
      χ ((a * t.1.1 * t.1.2 * t.2.1 * t.2.2 : ℕ) : ZMod q) =
    χ (a : ZMod q) * ((∑ x ∈ X, f4 x * χ (x : ZMod q)) * (∑ x ∈ X, f3 x * χ (x : ZMod q)) *
      (∑ x ∈ X, f2 x * χ (x : ZMod q)) * (∑ x ∈ X, f1 x * χ (x : ZMod q))) := by
  simp only [Finset.sum_product, Finset.sum_mul, Finset.mul_sum, Nat.cast_mul, map_mul]
  refine sum_congr rfl (fun x1 _ => sum_congr rfl (fun x2 _ => sum_congr rfl
    (fun y1 _ => sum_congr rfl (fun y2 _ => by ring))))

lemma part2 {p r U q a : ℕ} [NeZero q] (hp : p.Prime) (hr : 1 ≤ r) (hU : U = p ^ r)
    (hq : q = U * U) (α₁ α₂ α₃ α₄ : ℕ → ℂ) (C : ℝ) (ha : a.Coprime p) (hC : 0 < C) :
    let Ir : Finset ℕ := (Finset.Icc 1 U).filter (fun m => Nat.Coprime m p); (∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ‖Finset.sum Ir (fun x => α₁ x * χ (x : ZMod q))‖ ≤ C * ((q : ℝ) ^ ((1 : ℝ) / 4)) ∧ ‖Finset.sum Ir (fun x => α₂ x * χ (x : ZMod q))‖ ≤ C * ((q : ℝ) ^ ((1 : ℝ) / 4))) → Finset.sum Ir (fun w => ‖α₃ w‖ ^ 2) ≤ (Ir.card : ℝ) → Finset.sum Ir (fun u => ‖α₄ u‖ ^ 2) ≤ (Ir.card : ℝ) → let S : ℕ → ℂ := fun c => Finset.sum (((Ir ×ˢ Ir) ×ˢ (Ir ×ˢ Ir)).filter (fun t => (a * t.1.1 * t.1.2 * t.2.1 * t.2.2) % U = c % U)) (fun t => α₁ t.1.1 * α₂ t.1.2 * α₃ t.2.1 * α₄ t.2.2 * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((a * t.1.1 * t.1.2 * t.2.1 * t.2.2 : ℕ) : ℂ) / (q : ℂ)))); let E2 : ℝ := Finset.sum Ir (fun c => ‖S c‖ ^ 2); let L1 : ℝ := Finset.sum Ir (fun c => ‖S c‖); (∀ c ∈ Ir, ‖S c‖ ≤ C ^ 2 * Real.sqrt (q : ℝ) * (Ir.card : ℝ)) ∧ (Real.sqrt (q : ℝ) / (Ir.card : ℝ)) * (L1 / ((q : ℝ) ^ ((3 : ℝ) / 2))) ^ 2 ≤ E2 / ((q : ℝ) ^ ((5 : ℝ) / 2)) ∧ E2 / ((q : ℝ) ^ ((5 : ℝ) / 2)) ≤ C ^ 2 * ((Ir.card : ℝ) / Real.sqrt (q : ℝ)) * (L1 / ((q : ℝ) ^ ((3 : ℝ) / 2))) := by
  intro Ir hA h3 h4 S E2 L1
  obtain ⟨hU0, hU1, hpU⟩ := U_facts hp hr hU
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (NeZero.pos q)
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hIr0 : 0 < Ir.card := by
    rw [card_Ir hp hr hU]; exact Nat.totient_pos.mpr hU0
  have hsq4 : ((q : ℝ) ^ ((1 : ℝ) / 4)) * ((q : ℝ) ^ ((1 : ℝ) / 4)) = Real.sqrt q := by
    rw [← Real.rpow_add hq0, Real.sqrt_eq_rpow]; norm_num
  have hS : ∀ c ∈ Ir, ‖S c‖ ≤ C ^ 2 * Real.sqrt (q : ℝ) * (Ir.card : ℝ) := by
    intro c hc
    have hcop_c := (mem_Ir hp hr hU hc).2.2
    have hSc : S c = ((q.totient : ℂ))⁻¹ * ∑ χ : DirichletCharacter ℂ q,
        (∑ m ∈ (Icc 1 q).filter (fun m => Nat.Coprime m p),
          (if m % U = c % U then star (χ (m : ZMod q)) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) / (q : ℂ))) else 0)) *
        (χ (a : ZMod q) * ((∑ x ∈ Ir, α₁ x * χ (x : ZMod q)) * (∑ x ∈ Ir, α₂ x * χ (x : ZMod q)) *
          (∑ x ∈ Ir, α₃ x * χ (x : ZMod q)) * (∑ x ∈ Ir, α₄ x * χ (x : ZMod q)))) := by
      simp only [S]
      rw [sum_filter]
      have hφc : (q.totient : ℂ) ≠ 0 := by exact_mod_cast hφ.ne'
      have e : ∀ t ∈ (Ir ×ˢ Ir) ×ˢ (Ir ×ˢ Ir),
          (if a * t.1.1 * t.1.2 * t.2.1 * t.2.2 % U = c % U then α₁ t.1.1 * α₂ t.1.2 * α₃ t.2.1 *
            α₄ t.2.2 * Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
              (((a * t.1.1 * t.1.2 * t.2.1 * t.2.2 : ℕ) : ℂ) / (q : ℂ))) else 0) =
          ((q.totient : ℂ))⁻¹ * ∑ χ : DirichletCharacter ℂ q,
            (∑ m ∈ (Icc 1 q).filter (fun m => Nat.Coprime m p),
              (if m % U = c % U then star (χ (m : ZMod q)) *
                Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) / (q : ℂ))) else 0)) *
            (α₁ t.1.1 * α₂ t.1.2 * α₃ t.2.1 * α₄ t.2.2 *
              χ ((a * t.1.1 * t.1.2 * t.2.1 * t.2.2 : ℕ) : ZMod q)) := by
        intro t ht
        simp only [mem_product] at ht
        have hN : (a * t.1.1 * t.1.2 * t.2.1 * t.2.2).Coprime p :=
          Nat.coprime_mul_iff_left.mpr ⟨Nat.coprime_mul_iff_left.mpr ⟨Nat.coprime_mul_iff_left.mpr
            ⟨Nat.coprime_mul_iff_left.mpr ⟨ha, (mem_Ir hp hr hU ht.1.1).2.2⟩,
              (mem_Ir hp hr hU ht.1.2).2.2⟩, (mem_Ir hp hr hU ht.2.1).2.2⟩,
              (mem_Ir hp hr hU ht.2.2).2.2⟩
        have hinv := inversion (c := c) hp hr hU hq hN
        rw [← sum_congr rfl (fun χ _ => by ring : ∀ χ ∈ (univ : Finset (DirichletCharacter ℂ q)),
          (α₁ t.1.1 * α₂ t.1.2 * α₃ t.2.1 * α₄ t.2.2) *
            (χ ((a * t.1.1 * t.1.2 * t.2.1 * t.2.2 : ℕ) : ZMod q) *
            (∑ m ∈ (Icc 1 q).filter (fun m => Nat.Coprime m p),
              (if m % U = c % U then star (χ (m : ZMod q)) *
                Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) / (q : ℂ))) else 0))) = _),
          ← mul_sum, hinv]
        split_ifs
        · field_simp
        · simp
      rw [sum_congr rfl e, ← mul_sum, sum_comm]
      congr 1
      apply sum_congr rfl
      intro χ _
      rw [← mul_sum, prod4]
      ring
    rw [hSc, norm_mul, norm_inv, Complex.norm_natCast]
    have hpt : ∀ χ : DirichletCharacter ℂ q,
        ‖(∑ m ∈ (Icc 1 q).filter (fun m => Nat.Coprime m p),
          (if m % U = c % U then star (χ (m : ZMod q)) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) / (q : ℂ))) else 0)) *
        (χ (a : ZMod q) * ((∑ x ∈ Ir, α₁ x * χ (x : ZMod q)) * (∑ x ∈ Ir, α₂ x * χ (x : ZMod q)) *
          (∑ x ∈ Ir, α₃ x * χ (x : ZMod q)) * (∑ x ∈ Ir, α₄ x * χ (x : ZMod q))))‖ ≤
        if χ ((1 + U : ℕ) : ZMod q) = Complex.exp (2 * Real.pi * Complex.I / U) ^ c then
          (U : ℝ) * (C ^ 2 * Real.sqrt q) * ((‖∑ x ∈ Ir, α₃ x * χ (x : ZMod q)‖ ^ 2 +
            ‖∑ x ∈ Ir, α₄ x * χ (x : ZMod q)‖ ^ 2) / 2) else 0 := by
      intro χ
      rw [fhat_eval hp hr hU hq χ hc]
      split_ifs with hP
      · have hprim := primP hp hr hU hq χ hcop_c hP
        obtain ⟨b1, b2⟩ := hA χ hprim
        have hfn : ‖star (χ (c : ZMod q)) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((c : ℂ) / (q : ℂ))) * (U : ℂ)‖ ≤ U := by
          rw [norm_mul, norm_mul, norm_star, Complex.norm_natCast, Complex.norm_exp]
          have h0 : (2 * (Real.pi : ℂ) * Complex.I * ((c : ℂ) / (q : ℂ))).re = 0 := by
            simp
          rw [h0, Real.exp_zero, mul_one]
          have := DirichletCharacter.norm_le_one χ (c : ZMod q)
          nlinarith
        have hχa : ‖χ (a : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
        have h12 : ‖∑ x ∈ Ir, α₁ x * χ (x : ZMod q)‖ * ‖∑ x ∈ Ir, α₂ x * χ (x : ZMod q)‖ ≤
            C ^ 2 * Real.sqrt q := by
          calc _ ≤ (C * (q : ℝ) ^ ((1 : ℝ) / 4)) * (C * (q : ℝ) ^ ((1 : ℝ) / 4)) :=
                mul_le_mul b1 b2 (norm_nonneg _) (by positivity)
            _ = C ^ 2 * Real.sqrt q := by rw [← hsq4]; ring
        have h34 : ‖∑ x ∈ Ir, α₃ x * χ (x : ZMod q)‖ * ‖∑ x ∈ Ir, α₄ x * χ (x : ZMod q)‖ ≤
            (‖∑ x ∈ Ir, α₃ x * χ (x : ZMod q)‖ ^ 2 + ‖∑ x ∈ Ir, α₄ x * χ (x : ZMod q)‖ ^ 2) / 2 := by
          nlinarith [sq_nonneg (‖∑ x ∈ Ir, α₃ x * χ (x : ZMod q)‖ - ‖∑ x ∈ Ir, α₄ x * χ (x : ZMod q)‖)]
        calc _ = ‖star (χ (c : ZMod q)) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((c : ℂ) / (q : ℂ))) * (U : ℂ)‖ *
              ‖χ (a : ZMod q)‖ *
              (‖∑ x ∈ Ir, α₁ x * χ (x : ZMod q)‖ * ‖∑ x ∈ Ir, α₂ x * χ (x : ZMod q)‖) *
              (‖∑ x ∈ Ir, α₃ x * χ (x : ZMod q)‖ * ‖∑ x ∈ Ir, α₄ x * χ (x : ZMod q)‖) := by
                simp only [norm_mul]; ring
          _ ≤ (U : ℝ) * 1 * (C ^ 2 * Real.sqrt q) *
              ((‖∑ x ∈ Ir, α₃ x * χ (x : ZMod q)‖ ^ 2 +
                ‖∑ x ∈ Ir, α₄ x * χ (x : ZMod q)‖ ^ 2) / 2) := by gcongr
          _ = _ := by ring
      · simp
    calc ((q.totient : ℝ))⁻¹ * ‖∑ χ : DirichletCharacter ℂ q, _‖
        ≤ ((q.totient : ℝ))⁻¹ * ∑ χ : DirichletCharacter ℂ q,
          (if χ ((1 + U : ℕ) : ZMod q) = Complex.exp (2 * Real.pi * Complex.I / U) ^ c then
          (U : ℝ) * (C ^ 2 * Real.sqrt q) * ((‖∑ x ∈ Ir, α₃ x * χ (x : ZMod q)‖ ^ 2 +
            ‖∑ x ∈ Ir, α₄ x * χ (x : ZMod q)‖ ^ 2) / 2) else 0) := by
          gcongr
          exact (norm_sum_le _ _).trans (sum_le_sum fun χ _ => hpt χ)
      _ = ((q.totient : ℝ))⁻¹ * ((C ^ 2 * Real.sqrt q / 2) *
          ((∑ χ : DirichletCharacter ℂ q,
            (if χ ((1 + U : ℕ) : ZMod q) = Complex.exp (2 * Real.pi * Complex.I / U) ^ c then
              (U : ℝ) * ‖∑ x ∈ Ir, α₃ x * χ (x : ZMod q)‖ ^ 2 else 0)) +
          (∑ χ : DirichletCharacter ℂ q,
            (if χ ((1 + U : ℕ) : ZMod q) = Complex.exp (2 * Real.pi * Complex.I / U) ^ c then
              (U : ℝ) * ‖∑ x ∈ Ir, α₄ x * χ (x : ZMod q)‖ ^ 2 else 0)))) := by
          congr 1
          rw [← sum_add_distrib, mul_sum]
          apply sum_congr rfl
          intro χ _
          split_ifs <;> ring
      _ = ((q.totient : ℝ))⁻¹ * ((C ^ 2 * Real.sqrt q / 2) *
          ((q.totient : ℝ) * ∑ w ∈ Ir, ‖α₃ w‖ ^ 2 + (q.totient : ℝ) * ∑ w ∈ Ir, ‖α₄ w‖ ^ 2)) := by
          rw [pc hp hr hU hq α₃ c, pc hp hr hU hq α₄ c]
      _ ≤ ((q.totient : ℝ))⁻¹ * ((C ^ 2 * Real.sqrt q / 2) *
          ((q.totient : ℝ) * Ir.card + (q.totient : ℝ) * Ir.card)) := by
          gcongr
      _ = C ^ 2 * Real.sqrt (q : ℝ) * (Ir.card : ℝ) := by
          field_simp; ring
  refine ⟨hS, final_ineq Ir (fun c => ‖S c‖) (fun c => norm_nonneg _) (q : ℝ) hq0 (C ^ 2)
    (by positivity) hS hIr0⟩

end MaucAux

theorem Conjectures.Goldbach.PostgrhPadicMauclaireGaussAndPostnikov : (by
  classical
  exact (∀ (p r : ℕ), Nat.Prime p → 2 ≤ r → let q : ℕ := p ^ (2 * r); let U : ℕ := p ^ r; ∀ [NeZero q] (χ : DirichletCharacter ℂ q), let tauBar : ℂ := Finset.sum ((Finset.Icc 1 q).filter (fun m => Nat.Coprime m p)) (fun m => star (χ (m : ZMod q)) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) / (q : ℂ)))); (¬ χ.IsPrimitive → tauBar = 0) ∧ (χ.IsPrimitive → ∃! c : ℕ, c ∈ (Finset.Icc 1 U).filter (fun m => Nat.Coprime m p) ∧ χ ((1 + U : ℕ) : ZMod q) = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((c : ℂ) / (U : ℂ))) ∧ tauBar = (U : ℂ) * star (χ (c : ZMod q)) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((c : ℂ) / (q : ℂ))))) ∧ (∀ (p r : ℕ) (a : ℕ) (α₁ α₂ α₃ α₄ : ℕ → ℂ) (C : ℝ), Nat.Prime p → 2 ≤ r → Nat.Coprime a p → 0 < C → let q : ℕ := p ^ (2 * r); let U : ℕ := p ^ r; let Ir : Finset ℕ := (Finset.Icc 1 U).filter (fun m => Nat.Coprime m p); ∀ [NeZero q], (∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ‖Finset.sum Ir (fun x => α₁ x * χ (x : ZMod q))‖ ≤ C * ((q : ℝ) ^ ((1 : ℝ) / 4)) ∧ ‖Finset.sum Ir (fun x => α₂ x * χ (x : ZMod q))‖ ≤ C * ((q : ℝ) ^ ((1 : ℝ) / 4))) → Finset.sum Ir (fun w => ‖α₃ w‖ ^ 2) ≤ (Ir.card : ℝ) → Finset.sum Ir (fun u => ‖α₄ u‖ ^ 2) ≤ (Ir.card : ℝ) → let S : ℕ → ℂ := fun c => Finset.sum (((Ir ×ˢ Ir) ×ˢ (Ir ×ˢ Ir)).filter (fun t => (a * t.1.1 * t.1.2 * t.2.1 * t.2.2) % U = c % U)) (fun t => α₁ t.1.1 * α₂ t.1.2 * α₃ t.2.1 * α₄ t.2.2 * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((a * t.1.1 * t.1.2 * t.2.1 * t.2.2 : ℕ) : ℂ) / (q : ℂ)))); let E2 : ℝ := Finset.sum Ir (fun c => ‖S c‖ ^ 2); let L1 : ℝ := Finset.sum Ir (fun c => ‖S c‖); (∀ c ∈ Ir, ‖S c‖ ≤ C ^ 2 * Real.sqrt (q : ℝ) * (Ir.card : ℝ)) ∧ (Real.sqrt (q : ℝ) / (Ir.card : ℝ)) * (L1 / ((q : ℝ) ^ ((3 : ℝ) / 2))) ^ 2 ≤ E2 / ((q : ℝ) ^ ((5 : ℝ) / 2)) ∧ E2 / ((q : ℝ) ^ ((5 : ℝ) / 2)) ≤ C ^ 2 * ((Ir.card : ℝ) / Real.sqrt (q : ℝ)) * (L1 / ((q : ℝ) ^ ((3 : ℝ) / 2))))) := by
  refine ⟨?_, ?_⟩
  · intro p r hp hr q U _ χ
    exact MaucAux.part1 (U := U) hp (by omega) rfl (by show p ^ (2 * r) = p ^ r * p ^ r; ring) χ
  · intro p r a α₁ α₂ α₃ α₄ C hp hr ha hC q U Ir _
    exact MaucAux.part2 (U := U) (q := q) hp (by omega) rfl
      (by show p ^ (2 * r) = p ^ r * p ^ r; ring) α₁ α₂ α₃ α₄ C ha hC
