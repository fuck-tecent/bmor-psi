import Mathlib
import Conjectures.Goldbach.KcDeviationSqrtLogExistenceV2.Archive.VmPart1

/- Source: KcDeviationWindowPowerManyPairs.VmPart2, caciniep. -/

section PPValSplit
open Finset
open scoped Classical

noncomputable section
namespace PrimePowerVM

variable {p R n d l : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι]

lemma root_val_split (hp : 17 ≤ p) (hn : 1 ≤ n)
    (hl₀ : 1 ≤ l) (hl : l < d)
    (D : Packet ι d) (α : Freq p R d) :
    val n D 0 0 α ^ tri d ≤
      (4 : ℝ)^tri d / (p : ℝ)^tri d *
        (∑ i ∈ range p, val n D 1 (i : ℤ) α ^ tri d) +
      (p : ℝ)^(2*tri d + 2*tri l) *
        (∑ i ∈ range p, ∑ j ∈ range p,
          if i ≠ j then
            hmono d l (val n D 1 (i : ℤ) α) (val n D 1 (j : ℤ) α)
          else 0) := by
  have hp0 : 0 < (p : ℝ) := by
    exact_mod_cast (Fact.out : p.Prime).pos
  have hp1 : 1 ≤ (p : ℝ) := by
    exact_mod_cast (show 1 ≤ p by omega)
  have hs : 3 ≤ tri d :=
    show tri 2 ≤ tri d from interp_tri_mono (by omega)
  have hu : tri l < tri d := tri_strict hl
  let q : ℝ := (p : ℝ)^(n-1)
  let F : ℕ → ℂ := fun i => amp n D 1 (i : ℤ) α
  let X : ℕ → ℝ := fun i => val n D 1 (i : ℤ) α
  let A : ℝ := ∑ i ∈ range p, X i ^ tri d
  let M : ℝ := ∑ i ∈ range p, ∑ j ∈ range p,
    if i ≠ j then hmono d l (X i) (X j) else 0
  have hq : 0 < q := pow_pos hp0 _
  have hpn : (p : ℝ)^n = q * (p : ℝ) := by
    dsimp only [q]
    rw [← pow_succ, Nat.sub_add_cancel hn]
  have hsplit : amp n D 0 0 α = ∑ i ∈ range p, F i := by
    simpa [F, center] using
      amp_split n D (show 0 ≤ (1 : ℕ) by omega) 0 α
  have hpow (i r : ℕ) : ‖F i‖^(2*r) = q^r * X i^r := by
    have h0 : q * X i = ‖F i‖^2 := by
      change q * (‖F i‖^2 / q) = ‖F i‖^2
      rw [mul_comm, div_mul_cancel₀ _ hq.ne']
    rw [pow_mul, ← mul_pow, h0]
  have hA :
      (∑ i ∈ range p, ‖F i‖^(2*tri d)) = q^tri d * A := by
    dsimp only [A]
    rw [mul_sum]
    exact sum_congr rfl fun i _ => hpow i (tri d)
  have hM :
      (∑ i ∈ range p, ∑ j ∈ range p,
        if i ≠ j then ‖F i‖^(2*tri l) * ‖F j‖^(2*(tri d-tri l))
        else 0) = q^tri d * M := by
    dsimp only [M]
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    by_cases hij : i ≠ j
    · rw [if_pos hij, if_pos hij, hpow, hpow, hmono]
      have hqpow : q^tri d = q^tri l * q^(tri d-tri l) := by
        rw [← pow_add, Nat.add_sub_of_le hu.le]
      rw [hqpow]
      ring
    · simp [hij]
  have hm : 0 ≤ M := by
    have hx (i : ℕ) : 0 ≤ X i := val_nonneg _ _ _ _ _
    refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
    split
    · exact mul_nonneg (pow_nonneg (hx i) _) (pow_nonneg (hx j) _)
    · exact le_rfl
  have hroot := PrimePowerMoment.root_split F hp hs (tri_pos hl₀) hu
  rw [← hsplit, hA, hM] at hroot
  have hv : val n D 0 0 α ^ tri d =
      ‖amp n D 0 0 α‖^(2*tri d) / (q^tri d * (p : ℝ)^tri d) := by
    rw [val, Nat.sub_zero, div_pow, ← pow_mul, hpn, mul_pow]
  change val n D 0 0 α ^ tri d ≤
    (4 : ℝ)^tri d / (p : ℝ)^tri d * A +
    (p : ℝ)^(2*tri d + 2*tri l) * M
  rw [hv]
  calc
    _ ≤ (4 : ℝ)^tri d / (p : ℝ)^tri d * A +
        (p : ℝ)^(2*tri d + 2*tri l) / (p : ℝ)^tri d * M := by
      apply (div_le_iff₀ (mul_pos (pow_pos hq _) (pow_pos hp0 _))).mpr
      refine hroot.trans_eq ?_
      field_simp
      <;> ring
    _ ≤ _ := add_le_add le_rfl
      (mul_le_mul_of_nonneg_right
        (div_le_self (by positivity) (one_le_pow₀ hp1)) hm)

lemma root_val_sum_split (p R : ℕ) [Fact p.Prime]
    (hp : 17 ≤ p) (hn : 1 ≤ n)
    (hl₀ : 1 ≤ l) (hl : l < d) (D : Packet ι d) :
    (∑ α : Freq p R d, val n D 0 0 α ^ tri d) ≤
      (4 : ℝ)^tri d / (p : ℝ)^tri d *
        (∑ i ∈ range p, ∑ α : Freq p R d,
          val n D 1 (i : ℤ) α ^ tri d) +
      (p : ℝ)^(2*tri d + 2*tri l) *
        (∑ i ∈ range p, ∑ j ∈ range p,
          if i ≠ j then bil p R n l D 1 1 (i : ℤ) (j : ℤ) else 0) := by
  refine (sum_le_sum (s := univ)
    (fun (α : Freq p R d) _ => root_val_split hp hn hl₀ hl D α)).trans_eq ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  refine congrArg₂ (· + ·)
    (congrArg ((4 : ℝ)^tri d / (p : ℝ)^tri d * ·) Finset.sum_comm)
    (congrArg ((p : ℝ)^(2*tri d + 2*tri l) * ·) ?_)
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j _ => ?_
  by_cases hij : i ≠ j <;> simp [hij, bil]


end PrimePowerVM
end
end PPValSplit

section PPCoarse
open Finset
open scoped Classical
noncomputable section
namespace PrimePowerVM
variable {p R n d l a b c r : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι]

lemma coarse_at (D : Packet ι d) (x : ℤ) (α : Freq p R d)
    (hr : 1 ≤ r) (hac : a ≤ c) (hcn : c ≤ n) :
    val n D a x α ^ r ≤ (p:ℝ)^((c-a)*r) *
      ((∑ j ∈ range (p^(c-a)), val n D c (center p a x j) α ^ r) / (p:ℝ)^(c-a)) := by
  have hp := (Fact.out : p.Prime).pos
  have hc := PrimePowerMoment.coarse_split (range (p^(c-a)))
    (fun j => amp n D c (center p a x j) α) hr
  simp only [card_range, Nat.cast_pow, ← amp_split n D hac x α, pow_mul _ 2 r] at hc
  have hd : (p:ℝ)^(n-a) = (p:ℝ)^(c-a)*(p:ℝ)^(n-c) := by
    rw [← pow_add, show c-a+(n-c)=n-a by omega]
  simp only [val,div_pow,← sum_div,hd]
  refine (div_le_div_of_nonneg_right hc (by positivity : 0 ≤ ((p:ℝ)^(c-a)*(p:ℝ)^(n-c))^r)).trans_eq ?_
  rw [pow_mul (p:ℝ) (c-a), mul_pow]
  have hh : ((p:ℝ)^(c-a))^(2*r-1) * (p:ℝ)^(c-a) = ((p:ℝ)^(c-a))^r * ((p:ℝ)^(c-a))^r := by
    rw [← pow_succ, ← pow_add, show 2*r-1+1=r+r by omega]
  field_simp
  linear_combination (∑ j ∈ range (p^(c-a)), (‖amp n D c (center p a x j) α‖^2)^r) * hh

lemma coarse_avg {Ω : Type} [Fintype Ω] (V F : Ω → ℝ) (W : ℕ → Ω → ℝ)
    (bill' : ℕ → ℝ) (q B K : ℝ) (m : ℕ) (hF : ∀ α, 0 ≤ F α) (hq : 0 ≤ q)
    (hV : ∀ α, V α ≤ q * ((∑ j ∈ range m, W j α) / m))
    (hB : (∑ j ∈ range m, bill' j) / m = B)
    (hW : ∀ j, (∑ α, W j α * F α) ≤ K * bill' j) :
    (∑ α, V α * F α) ≤ q * K * B := by
  refine (sum_le_sum (s:=univ) (fun α _ => mul_le_mul_of_nonneg_right (hV α) (hF α))).trans ?_
  simp only [mul_assoc,div_mul_eq_mul_div, sum_mul, ← mul_sum, ← sum_div]
  rw [sum_comm]
  have hh := sum_le_sum (s:=range m) (fun j _ => hW j)
  rw [← mul_sum] at hh
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hh (Nat.cast_nonneg _)) hq).trans_eq ?_
  rw [mul_div_assoc,hB]

lemma coarse_first {K : ℝ} (ha : 1 ≤ a) (hc : a ≤ c) (hcn : c ≤ n) (hl : 1 ≤ l)
    (h : Mixed p d n l c b K) :
    Mixed p d n l a b ((p:ℝ)^((c-a)*tri l)*K) := by
  intro R hR ι inst D hD x y hxy
  refine coarse_avg (fun α : Freq p R d => val n D a x α ^ tri l)
    (fun α => val n D b y α ^ (tri d-tri l))
    (fun j α => val n D c (center p a x j) α ^ tri l)
    (fun j => bill d l (mass p R n D c (center p a x j)) (mass p R n D b y))
    _ _ K (p^(c-a)) (fun α => pow_nonneg (val_nonneg _ _ _ _ _) _) (by positivity) ?_ ?_ ?_
  · intro α
    rw [Nat.cast_pow]
    exact coarse_at D x α (tri_pos hl) hc hcn
  · rw [Nat.cast_pow]
    exact mass_bill p R D x _ l hc hcn
  · intro j
    exact h R hR D hD _ y (by simpa [center, zero_pow (show a≠0 by omega)] using hxy)

lemma coarse_second {K : ℝ} (hb : 1 ≤ b) (hc : b ≤ c) (hcn : c ≤ n) (hl : l < d)
    (h : Mixed p d n l a c K) :
    Mixed p d n l a b ((p:ℝ)^((c-b)*(tri d-tri l))*K) := by
  intro R hR ι inst D hD x y hxy
  have hp := (Fact.out : p.Prime).pos
  unfold bil hmono
  simp_rw [mul_comm (val n D a x _ ^ tri l)]
  refine coarse_avg (fun α : Freq p R d => val n D b y α ^ (tri d-tri l))
    (fun α => val n D a x α ^ tri l)
    (fun j α => val n D c (center p b y j) α ^ (tri d-tri l))
    (fun j => bill d l (mass p R n D a x) (mass p R n D c (center p b y j)))
    _ _ K (p^(c-b)) (fun α => pow_nonneg (val_nonneg _ _ _ _ _) _) (by positivity) ?_ ?_ ?_
  · intro α
    rw [Nat.cast_pow]
    exact coarse_at D y α (Nat.sub_pos_of_lt (tri_strict hl)) hc hcn
  · unfold bill
    rw [Nat.cast_pow,sum_add_distrib, sum_const, ← mul_sum, card_range, nsmul_eq_mul,
      Nat.cast_pow, add_div, mul_div_assoc ((tri d-tri l:ℕ):ℝ),
      mass_mean p R D y hc hcn, mul_div_cancel_left₀ _ (by positivity)]
  · intro j
    have hne : (x:ZMod p) ≠ (center p b y j:ZMod p) := by
      simpa [center,zero_pow (show b ≠ 0 by omega)] using hxy
    simpa only [bil,hmono,mul_comm] using h R hR D hD _ _ hne

end PrimePowerVM
end
end PPCoarse

section PPDepth
namespace PrimePowerVM

private lemma depth_factor {d r b q : ℕ}
    (hb : d.factorial ^ (r + 1) ∣ b)
    (hq : q ∣ d.factorial) :
    q * d.factorial ^ r ∣ b := by
  rw [pow_succ'] at hb
  exact (Nat.mul_dvd_mul hq (dvd_refl (d.factorial ^ r))).trans hb

lemma depth_initial {d l r b : ℕ}
    (hl₀ : 1 ≤ l) (hl : l < d)
    (hb : d.factorial ^ (r + 1) ∣ b) :
    ∃ a : ℕ, l * a = (d - l + 1) * b := by
  obtain ⟨m, hm⟩ :=
    depth_factor hb (Nat.dvd_factorial hl₀ hl.le)
  refine ⟨d.factorial ^ r * ((d - l + 1) * m), ?_⟩
  rw [hm]
  ring

lemma depth_cross_dvd {d l r a b : ℕ}
    (hl₀ : 1 ≤ l) (hl : l < d)
    (hb : d.factorial ^ (r + 1) ∣ b)
    (hab : l * a = (d - l + 1) * b) :
    (d - l) * d.factorial ^ r ∣ a := by
  have hf : l * (d - l) ∣ d.factorial := by
    have h₁ : l ∣ l.factorial :=
      Nat.dvd_factorial hl₀ le_rfl
    have h₂ : d - l ∣ (d - l).factorial :=
      Nat.dvd_factorial (Nat.sub_pos_of_lt hl) le_rfl
    exact (Nat.mul_dvd_mul h₁ h₂).trans
      (Nat.factorial_mul_factorial_dvd_factorial hl.le)
  obtain ⟨m, hm⟩ := depth_factor hb hf
  refine ⟨(d - l + 1) * m, ?_⟩
  apply Nat.mul_left_cancel (show 0 < l from hl₀)
  rw [hab, hm]
  ring

lemma depth_bounds {d l r a b n : ℕ}
    (hd : 2 ≤ d) (hl₀ : 1 ≤ l) (hl : l < d)
    (hb₀ : 1 ≤ b)
    (hb : d.factorial ^ (r + 1) ∣ b)
    (hab : l * a = (d - l + 1) * b)
    (hn : d ^ (r + 2) * b ≤ n) :
    1 ≤ a ∧
    d.factorial ^ r ∣ a ∧
    d.factorial ^ r ∣ b ∧
    a ≤ d * b ∧
    b ≤ d * a ∧
    d ^ (r + 1) * a ≤ n ∧
    d ^ (r + 1) * b ≤ n := by
  have ha' := depth_cross_dvd hl₀ hl hb hab
  have ha : d.factorial ^ r ∣ a :=
    (Nat.dvd_mul_left _ _).trans ha'
  have hb' : d.factorial ^ r ∣ b := by
    apply dvd_trans _ hb
    rw [pow_succ]
    exact Nat.dvd_mul_right _ _
  have hab' : a ≤ d * b := by
    calc
      a ≤ l * a := Nat.le_mul_of_pos_left _ hl₀
      _ = (d - l + 1) * b := hab
      _ ≤ d * b := Nat.mul_le_mul_right b (by omega)
  have hba' : b ≤ d * a := by
    calc
      b ≤ (d - l + 1) * b :=
        Nat.le_mul_of_pos_left _ (by omega)
      _ = l * a := hab.symm
      _ ≤ d * a := Nat.mul_le_mul_right a hl.le
  have ha₀ : 1 ≤ a := by
    by_contra h
    have hz : a = 0 := by omega
    rw [hz, mul_zero] at hba'
    omega
  have hbnd (x : ℕ) (hx : x ≤ d * b) :
      d ^ (r + 1) * x ≤ n := by
    calc
      d ^ (r + 1) * x ≤ d ^ (r + 1) * (d * b) :=
        Nat.mul_le_mul_left _ hx
      _ = d ^ (r + 2) * b := by
        rw [show r + 2 = (r + 1) + 1 by omega,
          pow_succ d (r + 1), mul_assoc]
      _ ≤ n := hn
  exact ⟨ha₀, ha, hb', hab', hba', hbnd a hab',
    hbnd b (Nat.le_mul_of_pos_left _ (by omega))⟩

lemma depth_small {d r x n : ℕ}
    (hd : 2 ≤ d) (hx : d ^ (r + 1) * x ≤ n) :
    d * x ≤ n := by
  calc
    d * x ≤ d ^ r * (d * x) :=
      Nat.le_mul_of_pos_left _ (pow_pos (show 0 < d by omega) r)
    _ = d ^ (r + 1) * x := by rw [pow_succ, mul_assoc]
    _ ≤ n := hx

lemma depth_shift {d n q t x y m : ℕ}
    (hq : 0 < q) (ht : t ≤ d)
    (hdiv : q * m ∣ x)
    (hlo : q * y ≤ t * x)
    (hx : d * x ≤ n) :
    ∃ z : ℕ, y ≤ z ∧ z ≤ n ∧ q * z = t * x ∧
      z ≤ d * x ∧ m ∣ z := by
  obtain ⟨w, hw⟩ := hdiv
  let z := m * (t * w)
  have hz : q * z = t * x := by
    unfold z
    rw [hw]
    ring
  have hlow : y ≤ z :=
    Nat.le_of_mul_le_mul_left (hlo.trans_eq hz.symm) hq
  have hu : z ≤ d * x := by
    calc
      z ≤ q * z := Nat.le_mul_of_pos_left _ hq
      _ = t * x := hz
      _ ≤ d * x := Nat.mul_le_mul_right x ht
  exact ⟨z, hlow, hu.trans hx, hz, hu, ⟨t * w, rfl⟩⟩

lemma depth_swap {d l r a b n : ℕ}
    (hd : 2 ≤ d) (hl₀ : 1 ≤ l) (hl : l < d)
    (hb : d.factorial ^ (r + 1) ∣ b)
    (hab : l * a = (d - l + 1) * b)
    (hna : d ^ (r + 1) * a ≤ n) :
    ∃ c : ℕ, b ≤ c ∧ c ≤ n ∧
      (d - l) * c = (l + 1) * a ∧ c ≤ d * a := by
  have hdiv := depth_cross_dvd hl₀ hl hb hab
  have hlo : (d - l) * b ≤ (l + 1) * a := by
    calc
      (d - l) * b ≤ (d - l + 1) * b :=
        Nat.mul_le_mul_right b (by omega)
      _ = l * a := hab.symm
      _ ≤ (l + 1) * a := Nat.mul_le_mul_right a (by omega)
  obtain ⟨c, hbc, hcn, hce, hcu, _⟩ :=
    depth_shift (Nat.sub_pos_of_lt hl)
      (show l + 1 ≤ d by omega)
      hdiv hlo (depth_small hd hna)
  exact ⟨c, hbc, hcn, hce, hcu⟩

lemma depth_lower {d l r a b n : ℕ}
    (hd : 2 ≤ d) (hl₁ : 1 < l) (hl : l < d)
    (hb : d.factorial ^ (r + 1) ∣ b)
    (hab : l * a = (d - l + 1) * b)
    (hnb : d ^ (r + 1) * b ≤ n) :
    ∃ c' : ℕ, a ≤ c' ∧ c' ≤ n ∧
      (l - 1) * c' = (d - l + 2) * b ∧ c' ≤ d * b := by
  have hdiv : (l - 1) * d.factorial ^ r ∣ b :=
    depth_factor hb
      (Nat.dvd_factorial (show 0 < l - 1 by omega)
        (show l - 1 ≤ d by omega))
  have hlo : (l - 1) * a ≤ (d - l + 2) * b := by
    calc
      (l - 1) * a ≤ l * a :=
        Nat.mul_le_mul_right a (by omega)
      _ = (d - l + 1) * b := hab
      _ ≤ (d - l + 2) * b := Nat.mul_le_mul_right b (by omega)
  obtain ⟨c', hac, hcn, hce, hcu, _⟩ :=
    depth_shift (show 0 < l - 1 by omega)
      (show d - l + 2 ≤ d by omega)
      hdiv hlo (depth_small hd hnb)
  exact ⟨c', hac, hcn, hce, hcu⟩

end PrimePowerVM
end PPDepth

section PPAbsorb
open Finset Filter
open scoped Classical

noncomputable section
namespace PrimePowerVM

lemma linear_mono {p d n : ℕ} [Fact p.Prime] {K T : ℝ}
    (h : Linear p d n K) (hk : K ≤ T) :
    Linear p d n T := by
  intro R hR ι inst D hD
  exact (h R hR D hD).trans
    (mul_le_mul_of_nonneg_right hk (mass_nonneg p R n D 0 0))

lemma absorb_lower_dimensions {p d : ℕ} [Fact p.Prime]
    (hd : 2 ≤ d) {e : ℝ} (he : 0 < e)
    (hD : ∀ i : ℕ, 1 ≤ i → i < d → ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
        Linear p i n (C * (p : ℝ)^(ε * (n : ℝ)))) :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ b : ℕ, B ≤ b →
      ∀ i t : ℕ, 1 ≤ i → i < d → t ≤ d*d*b →
        Linear p i t ((p : ℝ)^(e / (2 * (d : ℝ)) * (b : ℝ))) := by
  have hp : 1 < (p : ℝ) := by
    exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : 0 < (p : ℝ) := zero_lt_one.trans hp
  have hd0 : 0 < (d : ℝ) := by
    exact_mod_cast (show 0 < d by omega)
  let a : ℝ := e / (2 * (d : ℝ))
  let δ : ℝ := (a / 2) / ((d : ℝ) * (d : ℝ))
  have ha : 0 < a := by
    dsimp only [a]
    positivity
  have hδ : 0 < δ := by
    dsimp only [δ]
    positivity
  have hδmul : δ * ((d : ℝ) * (d : ℝ)) = a / 2 := by
    dsimp only [δ]
    exact div_mul_cancel₀ _ (by positivity)
  have hg : 1 < (p : ℝ)^(a / 2) :=
    Real.one_lt_rpow hp (half_pos ha)
  have hall :
      ∀ᶠ b : ℕ in atTop, ∀ i ∈ Finset.Ico 1 d,
        ∀ t : ℕ, t ≤ d*d*b →
          Linear p i t ((p : ℝ)^(a * (b : ℝ))) := by
    rw [Filter.eventually_all_finset]
    intro i hi
    obtain ⟨hi1, hid⟩ := Finset.mem_Ico.mp hi
    obtain ⟨C, _, hC⟩ := hD i hi1 hid δ hδ
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt C hg
    filter_upwards [eventually_ge_atTop m] with b hb
    intro t ht
    have hc : C ≤ (p : ℝ)^(a / 2 * (b : ℝ)) := by
      rw [Real.rpow_mul_natCast hp0.le]
      exact hm.le.trans (pow_le_pow_right₀ hg.le hb)
    have ht' : (t : ℝ) ≤ (d : ℝ) * (d : ℝ) * (b : ℝ) := by
      exact_mod_cast ht
    have hδt : δ * (t : ℝ) ≤ a / 2 * (b : ℝ) := by
      calc
        _ ≤ δ * ((d : ℝ) * (d : ℝ) * (b : ℝ)) :=
          mul_le_mul_of_nonneg_left ht' hδ.le
        _ = _ := by rw [← mul_assoc, hδmul]
    apply linear_mono (hC t)
    calc
      C * (p : ℝ)^(δ * (t : ℝ)) ≤
          (p : ℝ)^(a / 2 * (b : ℝ)) * (p : ℝ)^(δ * (t : ℝ)) :=
        mul_le_mul_of_nonneg_right hc (by positivity)
      _ = (p : ℝ)^(a / 2 * (b : ℝ) + δ * (t : ℝ)) :=
        (Real.rpow_add hp0 _ _).symm
      _ ≤ (p : ℝ)^(a * (b : ℝ)) := by
        apply Real.rpow_le_rpow_of_exponent_le hp.le
        linarith
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp hall
  refine ⟨max 1 B, le_max_left _ _, ?_⟩
  intro b hb i t hi hid ht
  exact hB b ((le_max_right 1 B).trans hb) i
    (Finset.mem_Ico.mpr ⟨hi, hid⟩) t ht


end PrimePowerVM
end
end PPAbsorb

section PPIter
open Finset
open scoped Classical
noncomputable section
namespace PrimePowerVM

variable {p n d B : ℕ} [Fact p.Prime] {e C : ℝ}

def Lower (p d B : ℕ) [Fact p.Prime] (e : ℝ) : Prop :=
  ∀ b : ℕ, B ≤ b → ∀ i t : ℕ, 1 ≤ i → i < d → t ≤ d*d*b → Linear p i t (fee p d e b)

def Smaller (p d n : ℕ) [Fact p.Prime] (e C : ℝ) : Prop :=
  ∀ t < n, Linear p d t (C * (p:ℝ)^(e*t))

lemma smaller_le (hs : Smaller p d n e C) (he : 0 < e) (hC : 0 < C)
    {a : ℕ} (ha : 1 ≤ a) (han : a ≤ n) :
    Linear p d (n-a) (C * (p:ℝ)^(e*n)) := by
  have hp : (1:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  apply linear_mono (hs _ (by omega : n-a < n))
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hp (mul_le_mul_of_nonneg_left
      (by exact_mod_cast Nat.sub_le n a) he.le)) hC.le

lemma zero_bill (hs : Smaller p d n e C) (he : 0 < e) (hC : 0 < C)
    (hd : d < p) (hd₀ : 2 ≤ d) (r a : ℕ) {b : ℕ} (hb : 1 ≤ b) (hbn : b ≤ n) :
    Mixed p d n 0 a b (fee p d e b * charge p d e C n r 0 b) := by
  have hp : (1:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have hf : 1 ≤ fee p d e b :=
    Real.one_le_rpow hp (by positivity)
  have hz : gain d e r 0 = e := by cases r <;> simp [gain]
  have heq : charge p d e C n r 0 b = C * (p:ℝ)^(e*((n-b:ℕ):ℝ)) := by
    rw [charge,hz,Nat.cast_sub hbn,mul_sub]
  rw [heq]
  have hpos : 0 ≤ C * (p:ℝ)^(e*((n-b:ℕ):ℝ)) := by positivity
  exact mixed_mono (mixed_zero hd (by omega) hb hbn hpos (hs _ (by omega)))
    (le_mul_of_one_le_left hpos hf)

theorem iterate (hd : d < p) (hd₀ : 2 ≤ d) (he : 0 < e) (hC : 0 < C)
    (hB : 1 ≤ B) (hlow : Lower p d B e) (hs : Smaller p d n e C)
    (r l a b : ℕ) (hl₀ : 1 ≤ l) (hl : l < d)
    (hb : d^r * B ≤ b) (hdiv : d.factorial^r ∣ b)
    (hab : l*a=(d-l+1)*b) (hn : d^(r+1)*b ≤ n) :
    Mixed p d n l a b (charge p d e C n r l b) := by
  have hpos : 0 < d := by omega
  have hp := (Fact.out : p.Prime).pos
  induction r generalizing l a b with
  | zero =>
    have hb₀ : 1 ≤ b := by simpa using (Nat.mul_le_mul_left (d^0) hB).trans hb
    rw [pow_one] at hn
    have ha : 1 ≤ a := by
      by_contra h
      rw [show a = 0 by omega, mul_zero] at hab
      exact (Nat.mul_pos (by omega : 0 < d-l+1) hb₀).ne' hab.symm
    have han : a ≤ n := calc
      a ≤ l*a := Nat.le_mul_of_pos_left _ hl₀
      _ = (d-l+1)*b := hab
      _ ≤ d*b := Nat.mul_le_mul_right _ (by omega)
      _ ≤ n := hn
    have hbn := (Nat.le_mul_of_pos_left b hpos).trans hn
    rw [charge,gain,if_neg (by omega : l ≠ 0),zero_mul,sub_zero]
    exact mixed_start hd hl₀ hl ha han hb₀ hbn (by positivity)
      (smaller_le hs he hC ha han) (smaller_le hs he hC hb₀ hbn)
  | succ r ih =>
    have hBb : B ≤ b := (Nat.le_mul_of_pos_left B (pow_pos hpos _)).trans hb
    have hb₀ := hB.trans hBb
    obtain ⟨ha,hda,hdb,hab',hba',hna,hnb⟩ :=
      depth_bounds hd₀ hl₀ hl hb₀ hdiv hab hn
    have hb' : d^r*B ≤ b :=
      (Nat.mul_le_mul_right B (Nat.pow_le_pow_right hpos (Nat.le_succ r))).trans hb
    have ha' : d^r*B ≤ a := by
      apply Nat.le_of_mul_le_mul_left _ hpos
      rw [← mul_assoc, ← pow_succ']
      exact hb.trans hba'
    have hsmall (i t : ℕ) (hi : 1 ≤ i) (hid : i < d) (ht : t ≤ d*d*b) :=
      hlow b hBb i t hi hid ht
    have hfee : 0 < fee p d e b := fee_pos d e b
    refine mixed_combine hl₀ hl
      (mul_pos hfee (charge_pos d e hC n r (d-l) a))
      (mul_pos hfee (charge_pos d e hC n r (l-1) b))
      (charge_pos d e hC n (r+1) l b) (charge_step n r e C hl₀ hl hab) ?_ ?_
    · obtain ⟨c,hbc,hcn,hce,hcu⟩ := depth_swap hd₀ hl₀ hl hdiv hab hna
      rw [show l+1 = d-(d-l)+1 by omega] at hce
      have hc : c-b ≤ d*d*b :=
        (Nat.sub_le _ _).trans (hcu.trans ((Nat.mul_le_mul_left d hab').trans_eq (mul_assoc _ _ _).symm))
      refine lift_mixed hd (by omega) (by omega) hb₀ hbc hcn hce.le hfee.le
        (hsmall _ _ (by omega) (by omega) hc) ?_
      exact ih (d-l) c a (by omega) (by omega) ha' hda hce hna
    · by_cases h : 1 < l
      · obtain ⟨c,hac,hcn,hce,hcu⟩ := depth_lower hd₀ h hl hdiv hab hnb
        rw [show d-l+2 = d-(l-1)+1 by omega] at hce
        have hc : c-a ≤ d*d*b :=
          (Nat.sub_le _ _).trans (hcu.trans (Nat.mul_le_mul_right b (Nat.le_mul_of_pos_left _ hpos)))
        refine lift_mixed hd (by omega) (by omega) ha hac hcn hce.le hfee.le
          (hsmall _ _ (by omega) (by omega) hc) ?_
        exact ih (l-1) c b (by omega) (by omega) hb' hdb hce hnb
      · rw [show l-1 = 0 by omega]
        exact zero_bill hs he hC hd hd₀ r a hb₀
          ((Nat.le_mul_of_pos_left _ (pow_pos hpos _)).trans hnb)

end PrimePowerVM
end
end PPIter

section PPAssemble
open Finset
open scoped Classical
noncomputable section
namespace PrimePowerVM

variable {p d l b n B r : ℕ} [Fact p.Prime] {K C e : ℝ}

lemma root_step (hp : 17 ≤ p) (hd : d < p) (hl₀ : 1 ≤ l) (hl : l < d)
    (hn : 1 ≤ n) (hb : 5*tri d+4 ≤ b) (hK : 0 < K)
    (hlin : Linear p d (n-1) K) (hmix : Mixed p d n l 1 1 (K/(p:ℝ)^b)) :
    Linear p d n K := by
  intro R hR ι _ D hD
  have hp₀ : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hs : 3 ≤ tri d := show tri 2 ≤ tri d from interp_tri_mono (by omega)
  let M := mass p R n D 0 0
  have hm : 0 ≤ M := mass_nonneg _ _ _ _ _ _
  have hsum : (∑ i ∈ range p, mass p R n D 1 (i:ℤ)) = M * (p:ℝ) := by
    apply (div_eq_iff hp₀.ne').mp
    simpa [center,M] using mass_mean (a:=0) (c:=1) p R D 0 (by decide) hn
  have hdiag := sum_le_sum (s:=range p) (fun i _ =>
    local_linear hlin hd (by omega) hR (by decide : 1 ≤ 1) hn D hD (i:ℤ))
  rw [← mul_sum, hsum] at hdiag
  have hoff := mixed_root_sum hn hl₀ hl (by positivity) hmix hR D hD
  refine (root_val_sum_split p R hp hn hl₀ hl D).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left hdiag (by positivity))
    (mul_le_mul_of_nonneg_left hoff (by positivity))).trans ?_
  have ha := mul_le_mul_of_nonneg_right (scalar_four hp hs) (mul_nonneg hK.le hm)
  have hc := mul_le_mul_of_nonneg_right (scalar_tail hp (tri_strict hl) hb) (mul_nonneg hK.le hm)
  dsimp only [M] at *
  linear_combination ha + hc

lemma small_mixed (hp : 17 ≤ p) (hd : d < p) (hd₀ : 2 ≤ d)
    (he : 0 < e) (hC : 0 < C) (hB : 1 ≤ B)
    (hlow : Lower p d B e) (hs : Smaller p d n e C)
    (hl₀ : 1 ≤ l) (hl : l < d) (hg : (d:ℝ) * tri d + 1 < gain d e r l)
    (hb : d^r * B ≤ b) (hdiv : d.factorial^(r+1) ∣ b) (hn : d^(r+1)*b ≤ n) :
    Mixed p d n l 1 1 (C * (p:ℝ)^(e*n)/(p:ℝ)^b) := by
  obtain ⟨a,hab⟩ := depth_initial hl₀ hl hdiv
  have hpos : 0 < d := by omega
  have hb₀ : 1 ≤ b := hB.trans ((Nat.le_mul_of_pos_left B (pow_pos hpos _)).trans hb)
  have ha₀ : 1 ≤ a := by
    have ht : 0 < l*a := by rw [hab]; exact Nat.mul_pos (by omega) hb₀
    exact Nat.pos_of_mul_pos_left ht
  have had : a ≤ d*b :=
    calc
      a ≤ l*a := Nat.le_mul_of_pos_left _ hl₀
      _ = _ := hab
      _ ≤ d*b := Nat.mul_le_mul_right _ (by omega)
  have hbn := depth_small hd₀ hn
  have hdb := dvd_trans (pow_dvd_pow d.factorial (Nat.le_succ r)) hdiv
  have H := iterate hd hd₀ he hC hB hlow hs r l a b hl₀ hl hb hdb hab hn
  have H' := coarse_second le_rfl hb₀ ((Nat.le_mul_of_pos_left b hpos).trans hbn) hl H
  refine mixed_mono (coarse_first le_rfl ha₀ (had.trans hbn) hl₀ H') ?_
  have hp₀ : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hc := mul_le_mul_of_nonneg_right
    (scalar_gain hp hd₀ had (interp_tri_mono hl.le) hg.le)
    (by positivity : 0 ≤ C*(p:ℝ)^(e*n))
  rw [charge, sub_eq_add_neg, ← neg_mul, Real.rpow_add hp₀]
  convert hc using 1 <;> ring

end PrimePowerVM
end
end PPAssemble

section PPCrude
open Finset
open scoped Classical

noncomputable section
namespace PrimePowerVM

lemma crude_linear {p d : ℕ} [Fact p.Prime] (hd : 1 ≤ d) (n : ℕ) :
    Linear p d n (((p : ℝ)^n)^tri d) := by
  intro R _ ι inst D _
  have ht : 1 ≤ tri d := by
    unfold tri
    have : 2 ≤ d * (d + 1) := by nlinarith
    omega
  have hp := (Fact.out : p.Prime).pos
  have hq : 0 < (p : ℝ)^n := by positivity
  have h (α : Freq p R d) :
      val n D 0 0 α ^ tri d ≤
        ((p : ℝ)^n)^tri d *
          ((∑ j ∈ range (p^n),
            val n D n (center p 0 0 j) α ^ tri d) / (p : ℝ)^n) := by
    have hs : amp n D 0 0 α =
        ∑ j ∈ range (p^n), amp n D n (center p 0 0 j) α := by
      simpa only [Nat.sub_zero] using amp_split n D (Nat.zero_le n) 0 α
    have hc := PrimePowerMoment.coarse_split (range (p^n))
      (fun j => amp n D n (center p 0 0 j) α) ht
    simp only [card_range, Nat.cast_pow, ← hs, pow_mul _ 2 (tri d)] at hc
    simp only [val, Nat.sub_zero, Nat.sub_self, pow_zero, div_one, div_pow]
    rw [← mul_div_assoc, div_le_div_iff₀ (pow_pos hq _) hq]
    refine (mul_le_mul_of_nonneg_right hc hq.le).trans_eq ?_
    rw [mul_right_comm, ← pow_succ,
      show 2 * tri d - 1 + 1 = 2 * tri d by omega, two_mul, pow_add]
    ring
  refine (sum_le_sum (s := univ) (fun α _ => h α)).trans_eq ?_
  rw [← mul_sum, ← sum_div, Finset.sum_comm]
  simp only [mass, L, Nat.sub_zero]


end PrimePowerVM
end
end PPCrude

section PPBase
open Finset Polynomial
open scoped Classical

noncomputable section

namespace PrimePowerVM

lemma regular_one_lift {p : ℕ} (hp : p.Prime)
    {φ : PolynomialFamily 1} (hφ : regular p φ) :
    ∃ (v : ℤ) (G : Polynomial ℤ), ¬ (p : ℤ) ∣ v ∧
      φ 0 = C v * X + C (p : ℤ) * G := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨u, hu, hmap⟩ := hφ
  let v : ℤ := (u.val : ℤ)
  have hv : (v : ZMod p) = u := by
    simp [v]
  have hv' : ¬ (p : ℤ) ∣ v := by
    intro hd
    exact hu (hv.symm.trans ((ZMod.intCast_zmod_eq_zero_iff_dvd v p).mpr hd))
  have hlin : (φ 0).map (Int.castRingHom (ZMod p)) = C u * X := by
    simpa using hmap 0
  have hzero :
      (φ 0 - C v * X).map (Int.castRingHom (ZMod p)) = 0 := by
    rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_X, hlin]
    have hv'' : (Int.castRingHom (ZMod p)) v = u := hv
    rw [hv'', sub_self]
  have hd : C (p : ℤ) ∣ φ 0 - C v * X := by
    apply (Polynomial.C_dvd_iff_dvd_coeff _ _).mpr
    intro i
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    have he := congrArg (fun P : Polynomial (ZMod p) => P.coeff i) hzero
    change ((φ 0 - C v * X).map (Int.castRingHom (ZMod p))).coeff i =
      (0 : Polynomial (ZMod p)).coeff i at he
    rw [Polynomial.coeff_map, Polynomial.coeff_zero] at he
    exact he
  obtain ⟨G, hG⟩ := hd
  exact ⟨v, G, hv', (sub_eq_iff_eq_add.mp hG).trans (add_comm _ _)⟩

lemma regular_one_diff_dvd {p : ℕ} (hp : p.Prime)
    {φ : PolynomialFamily 1} (hφ : regular p φ) (n : ℕ) (t t' : ℤ) :
    (p : ℤ)^n ∣ (φ 0).eval t - (φ 0).eval t' ↔
      (p : ℤ)^n ∣ t - t' := by
  obtain ⟨v, G, hv, hG⟩ := regular_one_lift hp hφ
  obtain ⟨w, hw⟩ := Polynomial.sub_dvd_eval_sub t t' G
  have hc : IsCoprime (p : ℤ) (v + (p : ℤ)*w) := by
    apply (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr
    intro hd
    apply hv
    simpa using dvd_sub hd (dvd_mul_right (p : ℤ) w)
  have hcn : IsCoprime ((p : ℤ)^n) (v + (p : ℤ)*w) := hc.pow_left
  have he :
      (φ 0).eval t - (φ 0).eval t' =
        (t - t') * (v + (p : ℤ)*w) := by
    rw [hG]
    simp only [Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    calc
      _ = v * (t - t') + (p : ℤ) * (G.eval t - G.eval t') := by ring
      _ = _ := by rw [hw]; ring
  rw [he]
  exact ⟨hcn.dvd_of_dvd_mul_right, fun h => dvd_mul_of_dvd_left h _⟩

lemma scaled_int_zero_iff {p R n : ℕ} (hp : p.Prime) (hn : n ≤ R)
    (z : ℤ) :
    (z : RingP p R) * (p : RingP p R)^(R-n) = 0 ↔
      (p : ℤ)^n ∣ z := by
  have he :
      ((z * (p : ℤ)^(R-n) : ℤ) : ZMod (p^R)) =
        (z : RingP p R) * (p : RingP p R)^(R-n) := by
    simp
  have hpow : (p : ℤ)^R = (p : ℤ)^n * (p : ℤ)^(R-n) := by
    rw [← pow_add, Nat.add_sub_of_le hn]
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [← he, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow, hpow]
  exact mul_dvd_mul_iff_right (pow_ne_zero _ hp0)

lemma regular_one_scaled_iff {p R n : ℕ}
    (hp : p.Prime) (hn : n ≤ R)
    {φ : PolynomialFamily 1} (hφ : regular p φ) (t t' : ℤ) :
    ((↑((φ 0).eval t) : RingP p R) - (↑((φ 0).eval t') : RingP p R)) *
      (p : RingP p R)^(R-n) = 0 ↔ (p : ℤ)^n ∣ t - t' := by
  rw [← Int.cast_sub, scaled_int_zero_iff hp hn,
    regular_one_diff_dvd hp hφ n t t']

lemma regular_one_phase_iff {p R n : ℕ}
    (hp : p.Prime) (hn : n ≤ R)
    {φ : PolynomialFamily 1} (hφ : regular p φ) (t t' : ℤ) :
    (∀ α : Freq p R 1, phase n φ t α = phase n φ t' α) ↔
      (p : ℤ)^n ∣ t - t' := by
  have he (α : Freq p R 1) :
      phase n φ t α - phase n φ t' α =
        α 0 * (((↑((φ 0).eval t) : RingP p R) -
          (↑((φ 0).eval t') : RingP p R)) * (p : RingP p R)^(R-n)) := by
    simp only [phase, Fin.sum_univ_one, one_mul]
    ring
  constructor
  · intro h
    apply (regular_one_scaled_iff hp hn hφ t t').mp
    have hh := he (fun _ => 1)
    rw [h (fun _ => 1), sub_self, one_mul] at hh
    exact hh.symm
  · intro hd α
    apply sub_eq_zero.mp
    rw [he, (regular_one_scaled_iff hp hn hφ t t').mpr hd, mul_zero]

end PrimePowerVM

end
end PPBase

section PPOne
open Finset
open scoped Classical ComplexConjugate

noncomputable section
namespace PrimePowerVM

variable {p R n : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι]

lemma amp_one_shift (hn : n ≤ R) (D : Packet ι 1)
    (hD : regular p D.φ) (x : ℤ) (α β : Freq p R 1) :
    amp n D n x (α + β) =
      amp n D n x α * ZMod.stdAddChar (phase n D.φ x β) := by
  unfold amp
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : block p n x (D.t i)
  · have he := (regular_one_phase_iff (Fact.out : p.Prime) hn
      hD (D.t i) x).mpr hi β
    rw [if_pos hi, if_pos hi, phase_add, he,
      AddChar.map_add_eq_mul, mul_assoc]
  · simp [hi]

lemma amp_one_cross_zero (hn : n ≤ R) (D : Packet ι 1)
    (hD : regular p D.φ) {i j : ℕ}
    (hi : i ∈ range (p^n)) (hj : j ∈ range (p^n)) (hij : i ≠ j) :
    (∑ α : Freq p R 1,
      amp n D n (i : ℤ) α * conj (amp n D n (j : ℤ) α)) = 0 := by
  have hp : p.Prime := Fact.out
  have hsep : ¬ ∀ β : Freq p R 1,
      phase n D.φ (i : ℤ) β = phase n D.φ (j : ℤ) β := by
    intro he
    have hd : block p n (j : ℤ) (i : ℤ) :=
      (regular_one_phase_iff hp hn hD (i : ℤ) (j : ℤ)).mp he
    have hj' := (block_digit_iff hp.two_le (i : ℤ) hj).mp hd
    have hi' := (block_digit_iff hp.two_le (i : ℤ) hi).mp
      (by simp [block])
    exact hij (hi'.trans hj'.symm)
  obtain ⟨β, hβ⟩ := not_forall.mp hsep
  let u : ℂ := ZMod.stdAddChar (phase n D.φ (i : ℤ) β)
  let v : ℂ := ZMod.stdAddChar (phase n D.φ (j : ℤ) β)
  let f : Freq p R 1 → ℂ := fun α =>
    amp n D n (i : ℤ) α * conj (amp n D n (j : ℤ) α)
  have huv : u ≠ v := by
    intro h
    exact hβ (ZMod.injective_stdAddChar h)
  have hv : conj v * v = 1 := by
    have hv' : ‖v‖ = 1 :=
      phase_unit (phase n D.φ (j : ℤ) β)
    rw [Complex.conj_mul', hv']
    simp
  have hneq : u * conj v ≠ 1 := by
    intro h
    apply huv
    calc
      u = u * (conj v * v) := by rw [hv, mul_one]
      _ = (u * conj v) * v := by rw [mul_assoc]
      _ = v := by rw [h, one_mul]
  have hshift (α : Freq p R 1) :
      f (α + β) = f α * (u * conj v) := by
    dsimp only [f]
    rw [amp_one_shift hn D hD (i : ℤ) α β,
      amp_one_shift hn D hD (j : ℤ) α β, map_mul]
    dsimp only [u, v]
    ring
  have hsum : (∑ α, f α) * (u * conj v) = (∑ α, f α) * 1 := by
    rw [mul_one, sum_mul]
    calc
      _ = ∑ α, f (α + β) :=
        sum_congr rfl fun α _ => (hshift α).symm
      _ = ∑ α, f α :=
        Fintype.sum_equiv (Equiv.addRight β)
          (fun α => f (α + β)) f (fun _ => rfl)
  change (∑ α, f α) = 0
  by_contra hne
  exact hneq (mul_left_cancel₀ hne hsum)

lemma orthogonal_sum_sq {J K : Type*} [Fintype K]
    (T : Finset J) (f : J → K → ℂ)
    (h : ∀ i ∈ T, ∀ j ∈ T, i ≠ j →
      (∑ α, f i α * conj (f j α)) = 0) :
    (∑ α, ‖∑ i ∈ T, f i α‖^2) =
      ∑ i ∈ T, ∑ α, ‖f i α‖^2 := by
  have he (α : K) :
      ((‖∑ i ∈ T, f i α‖^2 : ℝ) : ℂ) =
        ∑ i ∈ T, ∑ j ∈ T, f i α * conj (f j α) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, sum_mul]
    exact sum_congr rfl fun i _ => by rw [mul_sum]
  suffices hc :
      ((∑ α, ‖∑ i ∈ T, f i α‖^2 : ℝ) : ℂ) =
        ((∑ i ∈ T, ∑ α, ‖f i α‖^2 : ℝ) : ℂ) by
    simpa only [Complex.ofReal_re] using congrArg Complex.re hc
  simp only [Complex.ofReal_sum, he]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single_of_mem i hi]
  · simp only [Complex.ofReal_pow, ← Complex.mul_conj']
  · intro j hj hji
    exact h i hi j hj hji.symm

lemma amp_one_energy (hn : n ≤ R) (D : Packet ι 1)
    (hD : regular p D.φ) :
    (∑ α : Freq p R 1, ‖amp n D 0 0 α‖^2) =
      ∑ j ∈ range (p^n), ∑ α : Freq p R 1,
        ‖amp n D n (j : ℤ) α‖^2 := by
  have hsplit (α : Freq p R 1) :
      amp n D 0 0 α =
        ∑ j ∈ range (p^n), amp n D n (j : ℤ) α := by
    simpa [center] using amp_split n D (Nat.zero_le n) 0 α
  simp_rw [hsplit]
  exact orthogonal_sum_sq (range (p^n))
    (fun j (α : Freq p R 1) => amp n D n (j : ℤ) α)
    (fun _ hi _ hj hij => amp_one_cross_zero hn D hD hi hj hij)

lemma linear_one {p : ℕ} [Fact p.Prime] (n : ℕ) : Linear p 1 n 1 := by
  intro R hR ι inst D hD
  have hn : n ≤ R := by simpa using hR
  have he := amp_one_energy hn D hD
  have htri : tri 1 = 1 := by decide
  simp only [mass, L, val, htri, pow_one, Nat.sub_zero,
    Nat.sub_self, pow_zero, div_one, one_mul, center, zero_add]
  rw [← Finset.sum_div, he]


end PrimePowerVM
end
end PPOne

section PPSizes
open Filter Finset Real
open scoped Topology
noncomputable section
namespace PrimePowerShift

def primes (m : ℕ) : Finset ℕ := (Icc 1 m).filter Nat.Prime

def cut (a : ℝ) (n : ℕ) : ℕ := ⌊(Real.log n) ^ a⌋₊

theorem cut_tend {a : ℝ} (ha : 0 < a) : Tendsto (cut a) atTop atTop := by
  exact tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop ha).comp
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))))

theorem log_power_small (a c : ℝ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, (log n) ^ a ≤ c * n := by
  have h := (isLittleO_log_rpow_rpow_atTop a (show (0:ℝ) < 1 by norm_num)).bound hc
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually h, eventually_ge_atTop 1] with n hn h1
  have hb : 1 ≤ (n:ℝ) := by exact_mod_cast h1
  simpa only [Function.comp_apply, Real.rpow_one, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hb) a),
    abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)] using hn

theorem log_absorb (d : ℕ) {a b : ℝ} (_ha : 0 < a) (hb : 0 ≤ b)
    (he : a * b = (d:ℝ) + 1) {N : ℕ} (hn : 1 ≤ N) (hm : 1 ≤ cut a N) :
    (log N) ^ (d+1) ≤ (2 : ℝ)^b * (cut a N : ℝ)^b := by
  have hl : 0 ≤ log N := Real.log_nonneg (by exact_mod_cast hn)
  have h : (log N) ^ a ≤ 2 * (cut a N : ℝ) := by
    have h₁ : (1:ℝ) ≤ cut a N := by exact_mod_cast hm
    have h₂ : (log N) ^ a < (cut a N : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have h' := Real.rpow_le_rpow (Real.rpow_nonneg hl a) h hb
  rw [← Real.rpow_mul hl, he, ← Nat.cast_add_one, Real.rpow_natCast,
    Real.mul_rpow (by norm_num) (by positivity)] at h'
  exact h'

theorem prime_lower {u : ℝ} (hu : 0 < u) :
    ∀ᶠ m : ℕ in atTop, (m:ℝ) ^ (1-u) ≤ ((primes m).card:ℝ) := by
  have h := (isLittleO_log_rpow_atTop hu).bound (show 0 < log 2 by positivity)
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually h,
    eventually_ge_atTop 4] with m hm h4
  have ha : 1 < (m:ℝ) := by exact_mod_cast (show 1 < m by omega)
  have hp := Real.log_pos ha
  have h0 : (0:ℝ) < m := by linarith
  have hlog : log m ≤ log 2 * (m:ℝ) ^ u := by
    simpa only [Real.norm_eq_abs, abs_of_pos hp, abs_of_pos (Real.rpow_pos_of_pos h0 u)] using hm
  have heq : primes m = Nat.primesLE m := by
    ext p
    simp only [primes, mem_filter, mem_Icc, Nat.mem_primesLE]
    exact ⟨fun h => ⟨h.1.2,h.2⟩, fun h => ⟨⟨h.2.one_le,h.1⟩,h.2⟩⟩
  rw [heq, Nat.primesLE_card_eq_primeCounting]
  refine le_trans ?_ (Chebyshev.pi_ge_of_four_le h4)
  rw [le_div_iff₀ hp]
  calc
    _ ≤ (m:ℝ)^(1-u) * (log 2 * (m:ℝ)^u) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = m * log 2 := by
      rw [mul_left_comm, ← Real.rpow_add h0, sub_add_cancel, Real.rpow_one, mul_comm]

theorem scale_small (k : ℕ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ N : ℕ in atTop, 1 ≤ cut a N ∧ 2000 * 2 * (cut a N)^k ≤ N ∧
      (2:ℝ) * Real.sqrt (((cut a N)^k : ℕ) : ℝ) ≤ (N:ℝ) / (log N)^4 := by
  filter_upwards [eventually_ge_atTop 2, (cut_tend ha).eventually_ge_atTop 1,
    log_power_small (a*k) (1/4000) (by norm_num),
    log_power_small (a*k+4) (1/2) (by norm_num)] with N hN hm h1 h2
  have hp : 0 < log N := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hk : (((cut a N)^k : ℕ) : ℝ) ≤ (log N) ^ (a*(k:ℝ)) := by
    rw [Nat.cast_pow, Real.rpow_mul_natCast hp.le]
    exact pow_le_pow_left₀ (by positivity) (Nat.floor_le (by positivity)) _
  refine ⟨hm, ?_, ?_⟩
  · have h₃ : (2000:ℝ) * 2 * (((cut a N)^k : ℕ) : ℝ) ≤ N := by linarith
    exact_mod_cast h₃
  · have hpos : (1:ℝ) ≤ (((cut a N)^k : ℕ) : ℝ) := by
      exact_mod_cast one_le_pow₀ hm
    have h₃ : Real.sqrt (((cut a N)^k : ℕ) : ℝ) ≤ (((cut a N)^k : ℕ) : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨by positivity, le_self_pow₀ hpos (by decide)⟩
    have h₄ := mul_le_mul_of_nonneg_right (h₃.trans hk) (pow_nonneg hp.le 4)
    rw [Real.rpow_add hp, Real.rpow_ofNat] at h2
    rw [le_div_iff₀ (by positivity : 0 < (log N)^4)]
    linarith only [h₄,h2]

end PrimePowerShift
end
end PPSizes

section PPBudget
open Filter Finset Real
open scoped Topology
noncomputable section
namespace PrimePowerShift

theorem absorb_constants (C : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (d : ℕ) {e u : ℝ} (hu : 0 < u) (h : e < (1-u)*d) :
    ∀ᶠ m : ℕ in atTop, C * (m:ℝ)^e ≤ (δ * ((primes m).card:ℝ))^d := by
  have hlim := (tendsto_rpow_atTop (sub_pos.mpr h)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hlim.eventually_ge_atTop (C/δ^d), prime_lower hu,
    eventually_ge_atTop 1] with m hm hp h1
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast h1
  have hh : C ≤ (m:ℝ)^((1-u)*d-e)*δ^d := (div_le_iff₀ (by positivity)).mp hm
  calc
    _ ≤ (m:ℝ)^((1-u)*d-e)*δ^d * (m:ℝ)^e :=
      mul_le_mul_of_nonneg_right hh (by positivity)
    _ = (δ * (m:ℝ)^(1-u))^d := by
      rw [mul_right_comm, ← Real.rpow_add hm0, sub_add_cancel,
        Real.rpow_mul_natCast hm0.le, mul_pow, mul_comm]
    _ ≤ _ := pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left hp hδ.le) _

theorem product_bound (k d m : ℕ) (b u C D L V : ℝ)
    (hm : 0 < m) (hL : 0 ≤ L) (hc : 0 ≤ C) (hD : 0 ≤ D)
    (hl : L^(d+1) ≤ (2:ℝ)^b * (m:ℝ)^b)
    (hv : V ≤ D * (m:ℝ)^((d:ℝ)-k+u)) :
    C * L^(d+1) * √((m^k:ℕ):ℝ) * V ≤
      C * (2:ℝ)^b * D * (m:ℝ)^((d:ℝ) - k/2 + u + b) := by
  have h0 : (0:ℝ) < m := by exact_mod_cast hm
  have he : √((m^k:ℕ):ℝ) = (m:ℝ)^((k:ℝ)/2) := by
    rw [Real.sqrt_eq_rpow, Nat.cast_pow, ← Real.rpow_natCast_mul h0.le]
    congr 1
    ring
  rw [he]
  calc
    _ ≤ C * L^(d+1) * (m:ℝ)^((k:ℝ)/2) * (D * (m:ℝ)^((d:ℝ)-k+u)) :=
      mul_le_mul_of_nonneg_left hv (by positivity)
    _ ≤ C * ((2:ℝ)^b * (m:ℝ)^b) * (m:ℝ)^((k:ℝ)/2) *
        (D * (m:ℝ)^((d:ℝ)-k+u)) := by gcongr
    _ = _ := by
      rw [show (d:ℝ)-k/2+u+b = b + (k:ℝ)/2 + ((d:ℝ)-k+u) by ring,
        Real.rpow_add h0 (b+(k:ℝ)/2) ((d:ℝ)-k+u), Real.rpow_add h0 b ((k:ℝ)/2)]
      ring

theorem budget {a δ : ℝ} {k d : ℕ} (ha : 0 < a) (hδ : 0 < δ)
    (hexp : ((d:ℝ)+1)/a < (k:ℝ)/2) :
    ∃ u : ℝ, 0 < u ∧ ∀ C D : ℝ, 0 < C → 0 < D →
      ∀ᶠ N : ℕ in atTop, ∀ V : ℝ,
        V ≤ D * (cut a N : ℝ)^((d:ℝ)-k+u) →
        C * (log N)^(d+1) * √(((cut a N)^k:ℕ):ℝ) * V ≤
          (δ * ((primes (cut a N)).card:ℝ))^d := by
  let b := ((d:ℝ)+1)/a
  let u := ((k:ℝ)/2-b)/((d:ℝ)+2)
  have hgap : 0 < (k:ℝ)/2-b := sub_pos.mpr hexp
  have hu : 0 < u := div_pos hgap (by positivity)
  have he : (d:ℝ)-k/2+u+b < (1-u)*d := by
    have hz : u*((d:ℝ)+2) = (k:ℝ)/2-b := div_mul_cancel₀ _ (by positivity)
    linarith
  refine ⟨u,hu,?_⟩
  intro C D hc hD
  filter_upwards [eventually_ge_atTop 1,(cut_tend ha).eventually_ge_atTop 1,
    (cut_tend ha).eventually (absorb_constants (C*(2:ℝ)^b*D) hδ d hu he)]
    with N hn hm hh V hv
  have hb : 0 ≤ b := by unfold b; positivity
  have hab : a*b = (d:ℝ)+1 := by unfold b; field_simp
  exact (product_bound k d _ b u C D (log N) V hm (log_nonneg (by exact_mod_cast hn))
    hc.le hD.le (log_absorb d ha hb hab hn hm) hv).trans hh

end PrimePowerShift
end
end PPBudget

section PPMain
open Finset Real Filter MeasureTheory
open scoped Topology Classical
noncomputable section
namespace PrimePowerShift

def Bad (N M k : ℕ) : Finset ℕ := (primes M).filter fun l =>
  ¬∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ N = p₁ + p₂ + 2 * l ^ k

def shifts (A : Finset ℕ) (k : ℕ) : Finset ℤ :=
  A.image fun l => -((l^k:ℕ):ℤ)

def moment (A : Finset ℕ) (k d : ℕ) : ℝ :=
  ∫ α in (0:ℝ)..1, ‖∑ m ∈ shifts A k,
    Complex.exp (((2 * Real.pi * (m : ℝ) * α : ℝ) : ℂ) * Complex.I)‖ ^ d

def MomentBound (k d : ℕ) : Prop :=
  ∀ u : ℝ, 0 < u → ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop,
    ∀ A : Finset ℕ, A ⊆ Icc 1 m → moment A k d ≤ C * (m:ℝ)^((d:ℝ)-k+u)

lemma bad_sub (N M k : ℕ) : Bad N M k ⊆ Icc 1 M :=
  (filter_subset _ _).trans (filter_subset _ _)

lemma shift_size (A : Finset ℕ) {k : ℕ} (hk : 0 < k) :
    (shifts A k).card = A.card := by
  refine Finset.card_image_of_injective _ ?_
  intro x y h
  change -((x^k:ℕ):ℤ) = -((y^k:ℕ):ℤ) at h
  exact Nat.pow_left_injective hk.ne' (Int.ofNat_inj.mp (neg_inj.mp h))

def half (k : ℕ) := if k=3 then 4 else if k=4 then 8 else k*(k+1)/2


end PrimePowerShift
end
end PPMain

section PPHua
open Finset
open scoped Classical ComplexConjugate

noncomputable section
namespace PrimePowerHua

def child (A : Finset ℕ) (h : ℕ) : Finset ℕ :=
  A.filter (fun x => x+h ∈ A)

def df (f : ℕ → ℤ) (h x : ℕ) : ℤ :=
  f (x+h) - f x

def wave (E : ℤ → ℂ) (A : Finset ℕ) (f : ℕ → ℤ) : ℂ :=
  ∑ x ∈ A, E (f x)

lemma child_sub (A : Finset ℕ) (h : ℕ) :
    child A h ⊆ A :=
  filter_subset _ _

lemma child_bounds {A : Finset ℕ} {f : ℕ → ℤ} {h M : ℕ}
    (hm : StrictMono f) (hh : 0 < h)
    (hf : ∀ x ∈ A, 0 ≤ f x ∧ f x ≤ (M : ℤ)) :
    ∀ x ∈ child A h, 0 < df f h x ∧ df f h x ≤ (M : ℤ) := by
  intro x hx
  obtain ⟨hx₀,hx₁⟩ := mem_filter.mp hx
  have hlt := hm (show x < x+h by omega)
  have hlo := (hf x hx₀).1
  have hhi := (hf (x+h) hx₁).2
  unfold df
  omega

lemma upper_triangle (A : Finset ℕ) (M : ℕ)
    (hA : ∀ x ∈ A, x ≤ M) (W : ℕ → ℕ → ℝ) :
    (∑ x ∈ A, ∑ y ∈ A, if x < y then W x y else 0) =
      ∑ h ∈ Icc 1 M, ∑ x ∈ child A h, W x (x+h) := by
  classical
  have row (x : ℕ) :
      (∑ y ∈ A, if x < y then W x y else 0) =
      ∑ h ∈ Icc 1 M, if x+h ∈ A then W x (x+h) else 0 := by
    rw [← sum_filter, ← sum_filter]
    refine sum_bij (fun y _ => y-x) ?_ ?_ ?_ ?_
    · intro y hy
      obtain ⟨hyA,hxy⟩ := mem_filter.mp hy
      have hyM := hA y hyA
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
      rwa [show x+(y-x)=y by omega]
    · intro y hy z hz he
      have hy' := (mem_filter.mp hy).2
      have hz' := (mem_filter.mp hz).2
      omega
    · intro h hh
      obtain ⟨hhI,hhA⟩ := mem_filter.mp hh
      have hh1 := (mem_Icc.mp hhI).1
      exact ⟨x+h,mem_filter.mpr ⟨hhA,by omega⟩,by omega⟩
    · intro y hy
      have hy' := (mem_filter.mp hy).2
      rw [show x+(y-x)=y by omega]
  calc
    _ = ∑ x ∈ A, ∑ h ∈ Icc 1 M,
        if x+h ∈ A then W x (x+h) else 0 :=
      sum_congr rfl (fun x _ => row x)
    _ = ∑ h ∈ Icc 1 M, ∑ x ∈ A,
        if x+h ∈ A then W x (x+h) else 0 := sum_comm
    _ = _ := by simp only [child,sum_filter]

lemma square_expand (E : ℤ → ℂ)
    (hzero : E 0 = 1)
    (hsub : ∀ a b : ℤ, E (a-b) = E a * conj (E b))
    (A : Finset ℕ) (M : ℕ) (f : ℕ → ℤ)
    (hA : ∀ x ∈ A, x ≤ M) :
    ‖wave E A f‖^2 = (A.card : ℝ) +
      2 * ∑ h ∈ Icc 1 M, (wave E (child A h) (df f h)).re := by
  classical
  let W : ℕ → ℕ → ℝ := fun x y => (E (f y - f x)).re
  have symmW (x y : ℕ) : W x y = W y x := by
    simp only [W,hsub,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    ring
  have pair :
      ‖wave E A f‖^2 = ∑ x ∈ A, ∑ y ∈ A, W x y := by
    calc
      _ = (conj (wave E A f) * wave E A f).re := by
        rw [mul_comm,Complex.mul_conj,Complex.ofReal_re,
          Complex.normSq_eq_norm_sq]
      _ = _ := by
        unfold wave
        rw [map_sum,sum_mul,Complex.re_sum]
        refine sum_congr rfl ?_
        intro x _
        rw [mul_sum,Complex.re_sum]
        refine sum_congr rfl ?_
        intro y _
        dsimp only [W]
        rw [hsub,mul_comm]
  have splitW (x y : ℕ) :
      W x y = (if x = y then (1:ℝ) else 0) +
        (if x < y then W x y else 0) +
        (if y < x then W y x else 0) := by
    by_cases h : x = y
    · subst y
      simp [W,hzero]
    rcases lt_or_gt_of_ne h with hl | hl
    · simp [h,hl,not_lt.mpr hl.le]
    · simpa [h,hl,not_lt.mpr hl.le] using symmW x y
  have diag :
      (∑ x ∈ A, ∑ y ∈ A, if x = y then (1:ℝ) else 0) =
        (A.card : ℝ) := by
    calc
      _ = ∑ _x ∈ A, (1:ℝ) := by
        refine sum_congr rfl ?_
        intro x hx
        simp [hx]
      _ = _ := by simp
  have swap :
      (∑ x ∈ A, ∑ y ∈ A, if y < x then W y x else 0) =
      ∑ x ∈ A, ∑ y ∈ A, if x < y then W x y else 0 :=
    sum_comm
  calc
    _ = ∑ x ∈ A, ∑ y ∈ A,
        ((if x=y then (1:ℝ) else 0) +
         (if x<y then W x y else 0) +
         (if y<x then W y x else 0)) := by
      rw [pair]
      exact sum_congr rfl
        (fun x _ => sum_congr rfl (fun y _ => splitW x y))
    _ = _ := by
      simp only [sum_add_distrib]
      rw [diag,swap,upper_triangle A M hA W,two_mul]
      simp only [wave,Complex.re_sum,df,W]
      ring

lemma flatCS {ι : Type*} (S : Finset ι) (Z : ι → ℂ) :
    (∑ i ∈ S, (Z i).re)^2 ≤
      (S.card : ℝ) * ∑ i ∈ S, ‖Z i‖^2 := by
  refine le_trans
    (sq_sum_le_card_mul_sum_sq (s:=S) (f:=fun i => (Z i).re)) ?_
  refine mul_le_mul_of_nonneg_left (sum_le_sum ?_) (Nat.cast_nonneg _)
  intro i _
  linarith [Complex.sq_norm_sub_sq_re (Z i),sq_nonneg (Z i).im]

/-- t is the square norm of the original wave.
    s₁, s₂, s₃ are sums of real parts of the positive differences. -/
lemma pointwise_hua {m t s₁ s₂ s₃ : ℝ}
    (hm : 1 ≤ m) (ht : 0 ≤ t)
    (h₀ : t ≤ m + 2*s₁)
    (h₁ : s₁^2 ≤ m * (m^2 + 2*s₂))
    (h₂ : s₂^2 ≤ m^2 * (m^3 + 2*s₃)) :
    t^2 ≤ 10*m^3 + 16*m*s₂ ∧
    t^4 ≤ 712*m^7 + 1024*m^4*s₃ := by
  have h4 : t^2 ≤ 10*m^3 + 16*m*s₂ := by
    calc
      _ ≤ (m + 2*s₁)^2 := pow_le_pow_left₀ ht h₀ 2
      _ ≤ 2*m^2 + 8*s₁^2 := by
        nlinarith only [sq_nonneg (m-2*s₁)]
      _ ≤ _ := by
        nlinarith only [h₁,mul_nonneg (sq_nonneg m) (sub_nonneg.mpr hm)]
  refine ⟨h4,?_⟩
  calc
    t^4 = (t^2)^2 := by ring
    _ ≤ (10*m^3 + 16*m*s₂)^2 :=
      pow_le_pow_left₀ (sq_nonneg t) h4 2
    _ ≤ 200*m^6 + 512*m^2*s₂^2 := by
      nlinarith only [sq_nonneg (10*m^3-16*m*s₂)]
    _ ≤ _ := by
      nlinarith only [mul_le_mul_of_nonneg_left h₂ (sq_nonneg m),
        mul_nonneg (show 0 ≤ m^6 by positivity) (sub_nonneg.mpr hm)]

/-- For a fixed target frequency, at most one x per admissible shift tuple.
    B is the finite set of admissible tuples of divisors. -/
lemma fixed_hits {ι : Type*} (I B : Finset ι)
    (S : ι → Finset ℕ) (F : ι → ℕ → ℤ) (D : ℤ)
    (hmono : ∀ i ∈ I, StrictMono (F i))
    (hdiv : ∀ i ∈ I, ∀ x ∈ S i, F i x = D → i ∈ B) :
    (∑ i ∈ I, ∑ x ∈ S i, if F i x = D then (1:ℝ) else 0) ≤
      (B.card : ℝ) := by
  classical
  calc
    _ ≤ ∑ i ∈ I, if i ∈ B then (1:ℝ) else 0 := by
      refine sum_le_sum ?_
      intro i hi
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
      by_cases hb : i ∈ B
      · rw [if_pos hb]
        have hh : ((S i).filter (fun x => F i x = D)).card ≤ 1 := by
          refine card_le_one.mpr ?_
          intro x hx y hy
          exact (hmono i hi).injective
            ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
        exact_mod_cast hh
      · rw [if_neg hb]
        have he : (S i).filter (fun x => F i x = D) = ∅ := by
          refine eq_empty_iff_forall_notMem.mpr ?_
          intro x hx
          exact hb (hdiv i hi x (mem_filter.mp hx).1 (mem_filter.mp hx).2)
        simp [he]
    _ ≤ _ := by
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
      have hsub : I.filter (fun i => i ∈ B) ⊆ B :=
        fun i hi => (mem_filter.mp hi).2
      exact_mod_cast card_le_card hsub

def monomial (k x : ℕ) : ℤ := (x:ℤ)^k

lemma first_mono {k a : ℕ} (hk : k=3 ∨ k=4) (ha : 0<a) :
    StrictMono (df (monomial k) a) := by
  have ha' : (0:ℤ) < a := by exact_mod_cast ha
  rcases hk with rfl | rfl <;>
    apply strictMono_nat_of_lt_succ <;>
    intro x <;>
    apply sub_pos.mp <;>
    unfold df monomial <;>
    push_cast <;>
    ring_nf <;>
    positivity

lemma second_mono {k a b : ℕ} (hk : k=3 ∨ k=4)
    (ha : 0<a) (hb : 0<b) :
    StrictMono (df (df (monomial k) a) b) := by
  have ha' : (0:ℤ) < a := by exact_mod_cast ha
  have hb' : (0:ℤ) < b := by exact_mod_cast hb
  rcases hk with rfl | rfl <;>
    apply strictMono_nat_of_lt_succ <;>
    intro x <;>
    apply sub_pos.mp <;>
    unfold df monomial <;>
    push_cast <;>
    ring_nf <;>
    positivity

lemma third_mono {a b c : ℕ} (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    StrictMono (df (df (df (monomial 4) a) b) c) := by
  have ha' : (0:ℤ) < a := by exact_mod_cast ha
  have hb' : (0:ℤ) < b := by exact_mod_cast hb
  have hc' : (0:ℤ) < c := by exact_mod_cast hc
  apply strictMono_nat_of_lt_succ
  intro x
  apply sub_pos.mp
  unfold df monomial
  push_cast
  ring_nf
  positivity

lemma first_dvd (k a x : ℕ) : (a:ℤ) ∣ df (monomial k) a x := by
  unfold df monomial
  push_cast
  have hd : (a:ℤ) ∣ ((x:ℤ)+a) - x := by simp
  exact dvd_trans hd (sub_dvd_pow_sub_pow _ _ k)

lemma df_comm (f : ℕ → ℤ) (a b x : ℕ) :
    df (df f a) b x = df (df f b) a x := by
  unfold df
  rw [show x+b+a=x+a+b by omega]
  ring

lemma second_dvd (k a b x : ℕ) :
    (a:ℤ) ∣ df (df (monomial k) a) b x ∧
    (b:ℤ) ∣ df (df (monomial k) a) b x := by
  constructor
  · exact dvd_sub (first_dvd k a (x+b)) (first_dvd k a x)
  · rw [df_comm]
    exact dvd_sub (first_dvd k b (x+a)) (first_dvd k b x)

lemma third_dvd (k a b c x : ℕ) :
    (a:ℤ) ∣ df (df (df (monomial k) a) b) c x ∧
    (b:ℤ) ∣ df (df (df (monomial k) a) b) c x ∧
    (c:ℤ) ∣ df (df (df (monomial k) a) b) c x := by
  refine ⟨dvd_sub (second_dvd k a b (x+c)).1 (second_dvd k a b x).1,
    dvd_sub (second_dvd k a b (x+c)).2 (second_dvd k a b x).2,?_⟩
  rw [df_comm (df (monomial k) a) b c x]
  exact dvd_sub (second_dvd k a c (x+b)).2 (second_dvd k a c x).2

lemma divisor_mem {a : ℕ} {D : ℤ}
    (hd : (a:ℤ) ∣ D) (hD : 0 < D) :
    a ∈ D.natAbs.divisors := by
  exact Nat.mem_divisors.mpr ⟨Int.natCast_dvd.mp hd,by omega⟩

/-- Particularly useful for the last step of the fourth-power bound. -/
lemma third_hits (M : ℕ) (A : Finset ℕ) (D : ℤ) (hD : 0 < D) :
    (∑ z ∈ Icc 1 M ×ˢ (Icc 1 M ×ˢ Icc 1 M),
      ∑ x ∈ child (child (child A z.1) z.2.1) z.2.2,
        if df (df (df (monomial 4) z.1) z.2.1) z.2.2 x = D
        then (1:ℝ) else 0) ≤ (D.natAbs.divisors.card : ℝ)^3 := by
  classical
  let B := D.natAbs.divisors
  let I := Icc 1 M ×ˢ (Icc 1 M ×ˢ Icc 1 M)
  let S := fun z : ℕ × ℕ × ℕ =>
    child (child (child A z.1) z.2.1) z.2.2
  let F := fun z : ℕ × ℕ × ℕ =>
    df (df (df (monomial 4) z.1) z.2.1) z.2.2
  refine le_trans (fixed_hits I (B ×ˢ (B ×ˢ B)) S F D ?_ ?_) ?_
  · intro z hz
    obtain ⟨ha,hbc⟩ := mem_product.mp hz
    obtain ⟨hb,hc⟩ := mem_product.mp hbc
    exact third_mono (mem_Icc.mp ha).1 (mem_Icc.mp hb).1
      (mem_Icc.mp hc).1
  · intro z _ x _ he
    have hd := third_dvd 4 z.1 z.2.1 z.2.2 x
    change df (df (df (monomial 4) z.1) z.2.1) z.2.2 x = D at he
    rw [he] at hd
    exact mem_product.mpr ⟨divisor_mem hd.1 hD,
      mem_product.mpr ⟨divisor_mem hd.2.1 hD,divisor_mem hd.2.2 hD⟩⟩
  · simp only [B,card_product,Nat.cast_mul]
    exact le_of_eq (by ring)

lemma final_moments {m T I₂ I₄ I₈ I₁₆ : ℝ}
    (hm : 1 ≤ m) (hT : 1 ≤ T)
    (h₂ : I₂ ≤ m)
    (h₄ : I₄ ≤ m*I₂ + 2*T*m^2)
    (h₈ : I₈ ≤ 10*m^3*I₄ + 16*m*T^2*m^4)
    (h₁₆ : I₁₆ ≤ 712*m^7*I₈ + 1024*m^4*T^3*m^8) :
    I₄ ≤ 3*T*m^2 ∧ I₈ ≤ 46*T^2*m^5 ∧ I₁₆ ≤ 33776*T^3*m^12 := by
  have hm0 : 0 ≤ m := by linarith
  have hT0 : 0 ≤ T := by linarith
  have b4 : I₄ ≤ 3*T*m^2 := by
    nlinarith only [h₄,mul_le_mul_of_nonneg_left h₂ hm0,
      mul_nonneg (sub_nonneg.mpr hT) (sq_nonneg m)]
  have b8 : I₈ ≤ 46*T^2*m^5 := by
    nlinarith only [h₈,mul_le_mul_of_nonneg_left b4
      (show 0 ≤ 10*m^3 by positivity),
      mul_nonneg (sub_nonneg.mpr hT)
        (show 0 ≤ T*m^5 by positivity)]
  refine ⟨b4,b8,?_⟩
  nlinarith only [h₁₆,mul_le_mul_of_nonneg_left b8
    (show 0 ≤ 712*m^7 by positivity),
    mul_nonneg (sub_nonneg.mpr hT)
      (show 0 ≤ T^2*m^12 by positivity)]

end PrimePowerHua
end
end PPHua

section PPMixed
open Finset MeasureTheory
open scoped ComplexConjugate Classical
noncomputable section
namespace PrimePowerMoment

def E (t : ℝ) (m : ℤ) := wave (-m) t
lemma E_zero (t : ℝ) : E t 0 = 1 := by simp [E,wave]

lemma E_sub (t : ℝ) (a b : ℤ) : E t (a-b) = E t a * conj (E t b) := by
  unfold E wave
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

lemma E_sum (A : Finset ℕ) {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    PrimePowerHua.wave (E t) A (PrimePowerHua.monomial k) = powerSum A k t := by
  have hi : Function.Injective (fun n : ℕ => -((n^k : ℕ) : ℤ)) := by
    intro x y he
    exact Nat.pow_left_injective (show k ≠ 0 by omega)
      (Int.ofNat_inj.mp (neg_inj.mp he))
  unfold powerSum
  rw [sum_image hi.injOn]
  simp only [PrimePowerHua.wave, PrimePowerHua.monomial,E,Nat.cast_pow]

lemma orth_real (m : ℤ) :
    (∫ t in (0:ℝ)..1, (wave m t).re) = if m = 0 then 1 else 0 := by
  have hi := (wave_continuous m).intervalIntegrable (μ:=volume) 0 1
  have h := congrArg Complex.re (wave_orth m)
  rw [intervalIntegral.integral_of_le zero_le_one] at h ⊢
  have h' := Complex.reCLM.integral_comp_comm hi.1
  change (∫ x in Set.Ioc (0:ℝ) 1, (wave m x).re) =
    (∫ x in Set.Ioc (0:ℝ) 1, wave m x).re at h'
  rw [h', h]
  split <;> simp

lemma powerSum_cont (A : Finset ℕ) (k : ℕ) : Continuous (powerSum A k) := by
  unfold powerSum
  exact continuous_finsetSum _ (fun i _ => wave_continuous i)

def diff (A : Finset ℕ) (k s : ℕ) (z : Vec A s × Vec A s) : ℤ :=
  (score A k s z.2 : ℤ) - (score A k s z.1 : ℤ)

lemma weighted_re (A : Finset ℕ) {k : ℕ} (hk : 1 ≤ k) (s : ℕ) (m : ℤ) (t : ℝ) :
    (E t m).re * ‖powerSum A k t‖^(2*s) =
    ∑ z : Vec A s × Vec A s, (wave (diff A k s z - m) t).re := by
  have hu : ((‖powerSum A k t‖^(2*s):ℝ):ℂ) =
      ∑ z : Vec A s × Vec A s, wave (diff A k s z) t := by
    rw [Nat.mul_comm 2 s, pow_mul, ← norm_pow, powerSum_pow A k s hk t]
    exact square_point (score A k s) t
  rw [mul_comm, ← Complex.re_ofReal_mul, hu, sum_mul, Complex.re_sum]
  refine sum_congr rfl fun z _ => ?_
  congr 1
  unfold E wave
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma separate {ι : Type*} (I : Finset ι) (f : ι → ℝ → ℝ)
    (hc : ∀ i, Continuous (f i)) :
    (∫ t in (0:ℝ)..1, ∑ i ∈ I, f i t) = ∑ i ∈ I, ∫ t in (0:ℝ)..1, f i t :=
  intervalIntegral.integral_finsetSum (f:=f) (fun i _ => (hc i).intervalIntegrable _ _)

lemma mixed_atom (A : Finset ℕ) {k : ℕ} (hk : 1 ≤ k) (s : ℕ) (m : ℤ) :
    (∫ t in (0:ℝ)..1, (E t m).re * ‖powerSum A k t‖^(2*s)) =
    ∑ z : Vec A s × Vec A s, if m = diff A k s z then (1:ℝ) else 0 := by
  simp_rw [weighted_re A hk]
  rw [separate univ (fun z t => (wave (diff A k s z - m) t).re)
    (fun z => Complex.continuous_re.comp (wave_continuous _))]
  exact sum_congr rfl (fun z _ => by
    rw [orth_real]
    by_cases h : m = diff A k s z
    · simp [h]
    · simp [h, sub_ne_zero.mpr (Ne.symm h)])

lemma mixed_bound {ι : Type*} (I : Finset ι) (S : ι → Finset ℕ) (F : ι → ℕ → ℤ)
    (A : Finset ℕ) {k M : ℕ} (hk : 1 ≤ k) (s : ℕ) (hA : A ⊆ Icc 1 M)
    {T : ℝ} (ht : 0 ≤ T)
    (hf : ∀ D : ℤ, (∑ i ∈ I, ∑ x ∈ S i, if F i x = D then (1:ℝ) else 0) ≤ T) :
    (∫ t in (0:ℝ)..1, (∑ i ∈ I, (PrimePowerHua.wave (E t) (S i) (F i)).re)
      * ‖powerSum A k t‖^(2*s)) ≤ T * (M:ℝ)^(2*s) := by
  let atom (i : ι) (x : ℕ) (t : ℝ) := (E t (F i x)).re * ‖powerSum A k t‖^(2*s)
  have hc (i : ι) (x : ℕ) : Continuous (atom i x) :=
    (Complex.continuous_re.comp (wave_continuous (-(F i x)))).mul ((powerSum_cont A k).norm.pow _)
  simp only [PrimePowerHua.wave, Complex.re_sum, sum_mul]
  rw [separate I (fun i t => ∑ x ∈ S i, atom i x t)
    (fun i => continuous_finsetSum _ (fun x _ => hc i x))]
  have hrow (i : ι) : (∫ t in (0:ℝ)..1, ∑ x ∈ S i, atom i x t) =
      ∑ z : Vec A s × Vec A s, ∑ x ∈ S i, if F i x = diff A k s z then (1:ℝ) else 0 := by
    rw [separate (S i) (atom i) (hc i),sum_comm (s:=univ)]
    exact sum_congr rfl fun x _ => mixed_atom A hk s (F i x)
  simp_rw [hrow]
  rw [sum_comm]
  refine (sum_le_sum (fun z _ => hf (diff A k s z))).trans ?_
  have hcard : A.card ≤ M := by simpa using card_le_card hA
  rw [sum_const, nsmul_eq_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ ht
  simp only [Vec, card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_coe, Nat.cast_mul, Nat.cast_pow, two_mul, pow_add]
  gcongr

end PrimePowerMoment
end
end PPMixed

section PPRec
open Finset MeasureTheory
open scoped Classical
noncomputable section
namespace PrimePowerMoment
open PrimePowerShift

lemma second_moment {A : Finset ℕ} {k M : ℕ} (hk : 1 ≤ k) (hA : A ⊆ Icc 1 M) :
    moment A k 2 ≤ M := by
  have he : solutions A k 1 = (univ : Finset (Vec A 1)).diag := by
    ext z
    simp only [solutions, mem_filter, mem_univ, true_and, mem_diag, score,
      Fin.sum_univ_one]
    constructor
    · intro h
      funext i
      fin_cases i
      exact Subtype.ext (Nat.pow_left_injective (by omega : k ≠ 0) h)
    · exact fun e => by rw [e]
  change moment A k (2*1) ≤ _
  unfold moment shifts
  rw [powerMoment_eq _ k 1 hk, he]
  have hc : A.card ≤ M := by simpa using card_le_card hA
  simpa [Vec] using hc

lemma moment_step {ι : Type*} (I : Finset ι) (S : ι → Finset ℕ) (F : ι → ℕ → ℤ)
    (A : Finset ℕ) {k M : ℕ} (hk : 1 ≤ k) (s : ℕ) (hA : A ⊆ Icc 1 M)
    {T c b : ℝ} (ht : 0 ≤ T) (hb : 0 ≤ b)
    (hf : ∀ D : ℤ, (∑ i ∈ I, ∑ x ∈ S i, if F i x = D then (1:ℝ) else 0) ≤ T)
    (hpt : ∀ t : ℝ, ‖powerSum A k t‖^(2*s) ≤ c + b *
      ∑ i ∈ I, (PrimePowerHua.wave (E t) (S i) (F i)).re) :
    moment A k (2*s+2*s) ≤ c * moment A k (2*s) + b * (T * (M:ℝ)^(2*s)) := by
  let G (t : ℝ) := ∑ i ∈ I, (PrimePowerHua.wave (E t) (S i) (F i)).re
  let U (t : ℝ) := ‖powerSum A k t‖^(2*s)
  have hG : Continuous G := by
    unfold G PrimePowerHua.wave E wave
    fun_prop
  have hU : Continuous U := (powerSum_cont _ _).norm.pow _
  have hu : Continuous (fun t => c * U t) := continuous_const.mul hU
  have hv : Continuous (fun t => b * (G t * U t)) :=
    continuous_const.mul (hG.mul hU)
  have hw : Continuous (fun t => ‖powerSum A k t‖^(2*s+2*s)) :=
    (powerSum_cont _ _).norm.pow _
  change (∫ t in (0:ℝ)..1, ‖powerSum A k t‖^(2*s+2*s)) ≤
    c * (∫ t in (0:ℝ)..1, U t) + _
  calc
    _ ≤ ∫ t in (0:ℝ)..1, c * U t + b * (G t * U t) := by
      refine intervalIntegral.integral_mono_on zero_le_one
        (hw.intervalIntegrable _ _) ((hu.add hv).intervalIntegrable _ _) ?_
      intro t _
      rw [pow_add, ← mul_assoc, ← add_mul]
      exact mul_le_mul_of_nonneg_right (hpt t) (by positivity)
    _ ≤ _ := by
      rw [intervalIntegral.integral_add (hu.intervalIntegrable _ _) (hv.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (mixed_bound I S F A hk s hA ht hf) hb)

end PrimePowerMoment
end
end PPRec

section PPStep
open Finset
open scoped Classical ComplexConjugate

noncomputable section
namespace PrimePowerHua

def I1 (M : ℕ) : Finset ℕ :=
  Icc 1 M

def I2 (M : ℕ) : Finset (ℕ × ℕ) :=
  Icc 1 M ×ˢ Icc 1 M

def I3 (M : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  Icc 1 M ×ˢ (Icc 1 M ×ˢ Icc 1 M)

def S1 (A : Finset ℕ) (a : ℕ) : Finset ℕ :=
  child A a

def S2 (A : Finset ℕ) (z : ℕ × ℕ) : Finset ℕ :=
  child (child A z.1) z.2

def S3 (A : Finset ℕ) (z : ℕ × ℕ × ℕ) : Finset ℕ :=
  child (child (child A z.1) z.2.1) z.2.2

def F1 (k a : ℕ) : ℕ → ℤ :=
  df (monomial k) a

def F2 (k : ℕ) (z : ℕ × ℕ) : ℕ → ℤ :=
  df (df (monomial k) z.1) z.2

def F3 (k : ℕ) (z : ℕ × ℕ × ℕ) : ℕ → ℤ :=
  df (df (df (monomial k) z.1) z.2.1) z.2.2

def realWaves {ι : Type*} (E : ℤ → ℂ) (I : Finset ι)
    (S : ι → Finset ℕ) (F : ι → ℕ → ℤ) : ℝ :=
  ∑ i ∈ I, (wave E (S i) (F i)).re

lemma family_step {ι : Type*} (E : ℤ → ℂ)
    (hzero : E 0 = 1)
    (hsub : ∀ a b : ℤ, E (a-b) = E a * conj (E b))
    (I : Finset ι) (S : ι → Finset ℕ) (F : ι → ℕ → ℤ)
    (M : ℕ) (hS : ∀ i ∈ I, S i ⊆ Icc 1 M) :
    (realWaves E I S F)^2 ≤
      (I.card : ℝ) * ((I.card : ℝ) * M +
        2 * ∑ i ∈ I, ∑ h ∈ Icc 1 M,
          (wave E (child (S i) h) (df (F i) h)).re) := by
  refine le_trans (flatCS I (fun i => wave E (S i) (F i))) ?_
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ i ∈ I, ((M : ℝ) +
        2 * ∑ h ∈ Icc 1 M,
          (wave E (child (S i) h) (df (F i) h)).re) := by
      refine sum_le_sum ?_
      intro i hi
      rw [square_expand E hzero hsub (S i) M (F i)
        (fun x hx => (mem_Icc.mp (hS i hi hx)).2)]
      have hc : (S i).card ≤ M := by
        simpa [Nat.card_Icc] using card_le_card (hS i hi)
      exact add_le_add (by exact_mod_cast hc) le_rfl
    _ = _ := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]

lemma wave_points (E : ℤ → ℂ)
    (hzero : E 0 = 1)
    (hsub : ∀ a b : ℤ, E (a-b) = E a * conj (E b))
    {M : ℕ} (hm : 1 ≤ M) {A : Finset ℕ} (hA : A ⊆ Icc 1 M)
    (k : ℕ) :
    ‖wave E A (monomial k)‖^2 ≤
        (M : ℝ) + 2 * realWaves E (I1 M) (S1 A) (F1 k) ∧
    ‖wave E A (monomial k)‖^4 ≤
        10*(M : ℝ)^3 +
          16*(M : ℝ)*realWaves E (I2 M) (S2 A) (F2 k) ∧
    ‖wave E A (monomial k)‖^8 ≤
        712*(M : ℝ)^7 +
          1024*(M : ℝ)^4*realWaves E (I3 M) (S3 A) (F3 k) := by
  have hc : (Icc 1 M).card = M := by simp [Nat.card_Icc]
  have h₀ : ‖wave E A (monomial k)‖^2 ≤
      (M : ℝ) + 2 * realWaves E (I1 M) (S1 A) (F1 k) := by
    rw [square_expand E hzero hsub A M (monomial k)
      (fun x hx => (mem_Icc.mp (hA hx)).2)]
    have ha : A.card ≤ M := (card_le_card hA).trans_eq hc
    exact add_le_add (by exact_mod_cast ha) le_rfl
  have cs₁ := family_step E hzero hsub (I1 M) (S1 A) (F1 k) M
    (fun a _ => (child_sub A a).trans hA)
  have h₁ : (realWaves E (I1 M) (S1 A) (F1 k))^2 ≤
      (M : ℝ) * ((M : ℝ)^2 +
        2 * realWaves E (I2 M) (S2 A) (F2 k)) := by
    simpa only [I1,I2,S1,S2,F1,F2,realWaves,
      Finset.sum_product,hc,sq] using cs₁
  have cs₂ := family_step E hzero hsub (I2 M) (S2 A) (F2 k) M
    (fun z _ =>
      (child_sub (child A z.1) z.2).trans ((child_sub A z.1).trans hA))
  have h₃pow : (M : ℝ)^3 = (M : ℝ)*(M : ℝ)*(M : ℝ) := by ring
  have h₂ : (realWaves E (I2 M) (S2 A) (F2 k))^2 ≤
      (M : ℝ)^2 * ((M : ℝ)^3 +
        2 * realWaves E (I3 M) (S3 A) (F3 k)) := by
    simpa only [I2,I3,S2,S3,F2,F3,realWaves,
      Finset.sum_product,card_product,hc,Nat.cast_mul,h₃pow,sq] using cs₂
  obtain ⟨h4,h8⟩ := pointwise_hua
    (show (1 : ℝ) ≤ M by exact_mod_cast hm)
    (sq_nonneg _) h₀ h₁ h₂
  rw [← pow_mul] at h4 h8
  exact ⟨h₀,h4,h8⟩

/-- The support bound is inherited by each positive difference.
    The exponent on the right is a natural-number power before casting. -/
lemma support_one {k M a : ℕ} {A : Finset ℕ}
    (hk : 0 < k) (hA : A ⊆ Icc 1 M) (ha : 0 < a) :
    ∀ x ∈ S1 A a, 0 < F1 k a x ∧ F1 k a x ≤ ((M^k : ℕ) : ℤ) := by
  have hmono : StrictMono (monomial k) := by
    intro x y hxy
    unfold monomial
    exact pow_lt_pow_left₀ (by exact_mod_cast hxy) (by positivity) hk.ne'
  refine child_bounds (A:=A) (f:=monomial k) (M:=M^k) (h:=a)
    hmono ha ?_
  intro x hx
  have hxM := (mem_Icc.mp (hA hx)).2
  unfold monomial
  refine ⟨by positivity,?_⟩
  exact_mod_cast Nat.pow_le_pow_left hxM k

lemma support_two {k M a b : ℕ} {A : Finset ℕ}
    (hk : k=3 ∨ k=4) (hA : A ⊆ Icc 1 M)
    (ha : 0 < a) (hb : 0 < b) :
    ∀ x ∈ S2 A (a,b),
      0 < F2 k (a,b) x ∧ F2 k (a,b) x ≤ ((M^k : ℕ) : ℤ) := by
  have h₁ := support_one (k:=k) (by omega) hA ha
  refine child_bounds (A:=child A a) (f:=df (monomial k) a)
    (M:=M^k) (h:=b) (first_mono hk ha) hb ?_
  intro x hx
  exact ⟨(h₁ x hx).1.le,(h₁ x hx).2⟩

lemma support_three {M a b c : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Icc 1 M)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∀ x ∈ S3 A (a,b,c),
      0 < F3 4 (a,b,c) x ∧ F3 4 (a,b,c) x ≤ ((M^4 : ℕ) : ℤ) := by
  have h₂ := support_two (k:=4) (Or.inr rfl) hA ha hb
  refine child_bounds (A:=child (child A a) b)
    (f:=df (df (monomial 4) a) b) (M:=M^4) (h:=c)
    (second_mono (Or.inr rfl) ha hb) hc ?_
  intro x hx
  exact ⟨(h₂ x hx).1.le,(h₂ x hx).2⟩

/-- A hit forces the target into the genuine frequency support.
    In particular this handles D ≤ 0 and D > M^k with no divisor cost. -/
lemma bounded_hits {ι : Type*} (I : Finset ι)
    (S : ι → Finset ℕ) (F : ι → ℕ → ℤ)
    {M k j : ℕ} {T : ℝ}
    (hm : 1 ≤ M)
    (hT : ∀ d : ℕ, 0 < d → d ≤ M^k → (d.divisors.card : ℝ) ≤ T)
    (hbound : ∀ i ∈ I, ∀ x ∈ S i,
      0 < F i x ∧ F i x ≤ ((M^k : ℕ) : ℤ))
    (hfix : ∀ D : ℤ, 0 < D →
      (∑ i ∈ I, ∑ x ∈ S i, if F i x = D then (1:ℝ) else 0)
        ≤ (D.natAbs.divisors.card : ℝ)^j)
    (D : ℤ) :
    (∑ i ∈ I, ∑ x ∈ S i, if F i x = D then (1:ℝ) else 0) ≤ T^j := by
  classical
  by_cases hex : ∃ i ∈ I, ∃ x ∈ S i, F i x = D
  · obtain ⟨i,hi,x,hx,he⟩ := hex
    have hb := hbound i hi x hx
    rw [he] at hb
    have hd : 0 < D.natAbs := by omega
    have hu : D.natAbs ≤ M^k := by omega
    exact (hfix D hb.1).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (hT D.natAbs hd hu) j)
  · have hM : 0 < M := by omega
    have hMk : 1 ≤ M^k := Nat.succ_le_of_lt (pow_pos hM k)
    have ht : 0 ≤ T :=
      (Nat.cast_nonneg (α:=ℝ) _).trans (hT 1 (by decide) hMk)
    have hz :
        (∑ i ∈ I, ∑ x ∈ S i, if F i x = D then (1:ℝ) else 0) = 0 := by
      refine sum_eq_zero ?_
      intro i hi
      refine sum_eq_zero ?_
      intro x hx
      exact if_neg (fun he => hex ⟨i,hi,x,hx,he⟩)
    rw [hz]
    exact pow_nonneg ht j

lemma hits_one {M k : ℕ} {A : Finset ℕ} {T : ℝ}
    (hm : 1 ≤ M) (hk : k=3 ∨ k=4) (hA : A ⊆ Icc 1 M)
    (hT : ∀ d : ℕ, 0 < d → d ≤ M^k → (d.divisors.card : ℝ) ≤ T)
    (D : ℤ) :
    (∑ a ∈ I1 M, ∑ x ∈ S1 A a,
      if F1 k a x = D then (1:ℝ) else 0) ≤ T^1 := by
  refine bounded_hits (I1 M) (S1 A) (F1 k) (j:=1) hm hT ?_ ?_ D
  · intro a ha
    exact support_one (k:=k) (by omega) hA (mem_Icc.mp ha).1
  · intro d hd
    rw [pow_one]
    refine fixed_hits (I1 M) d.natAbs.divisors (S1 A) (F1 k) d ?_ ?_
    · intro a ha
      exact first_mono hk (mem_Icc.mp ha).1
    · intro a _ x _ he
      have hp := first_dvd k a x
      change df (monomial k) a x = d at he
      rw [he] at hp
      exact divisor_mem hp hd

lemma hits_two {M k : ℕ} {A : Finset ℕ} {T : ℝ}
    (hm : 1 ≤ M) (hk : k=3 ∨ k=4) (hA : A ⊆ Icc 1 M)
    (hT : ∀ d : ℕ, 0 < d → d ≤ M^k → (d.divisors.card : ℝ) ≤ T)
    (D : ℤ) :
    (∑ z ∈ I2 M, ∑ x ∈ S2 A z,
      if F2 k z x = D then (1:ℝ) else 0) ≤ T^2 := by
  refine bounded_hits (I2 M) (S2 A) (F2 k) (j:=2) hm hT ?_ ?_ D
  · intro z hz
    obtain ⟨ha,hb⟩ := mem_product.mp hz
    exact support_two hk hA (mem_Icc.mp ha).1 (mem_Icc.mp hb).1
  · intro d hd
    let B := d.natAbs.divisors
    refine le_trans
      (fixed_hits (I2 M) (B ×ˢ B) (S2 A) (F2 k) d ?_ ?_) ?_
    · intro z hz
      obtain ⟨ha,hb⟩ := mem_product.mp hz
      exact second_mono hk (mem_Icc.mp ha).1 (mem_Icc.mp hb).1
    · intro z _ x _ he
      have hp := second_dvd k z.1 z.2 x
      change df (df (monomial k) z.1) z.2 x = d at he
      rw [he] at hp
      exact mem_product.mpr ⟨divisor_mem hp.1 hd,divisor_mem hp.2 hd⟩
    · simp [B,card_product,pow_two]

lemma hits_three {M : ℕ} {A : Finset ℕ} {T : ℝ}
    (hm : 1 ≤ M) (hA : A ⊆ Icc 1 M)
    (hT : ∀ d : ℕ, 0 < d → d ≤ M^4 → (d.divisors.card : ℝ) ≤ T)
    (D : ℤ) :
    (∑ z ∈ I3 M, ∑ x ∈ S3 A z,
      if F3 4 z x = D then (1:ℝ) else 0) ≤ T^3 := by
  refine bounded_hits (I3 M) (S3 A) (F3 4) (j:=3) hm hT ?_ ?_ D
  · intro z hz
    obtain ⟨ha,hbc⟩ := mem_product.mp hz
    obtain ⟨hb,hc⟩ := mem_product.mp hbc
    exact support_three hA (mem_Icc.mp ha).1
      (mem_Icc.mp hb).1 (mem_Icc.mp hc).1
  · intro d hd
    exact third_hits M A d hd

end PrimePowerHua
end
end PPStep

section PPDiv
noncomputable section
namespace PrimePowerHua

/- Divisor estimate from GoldbachBurgessPrefix in the published
   Conjectures.Goldbach.FixedModulusZeroClassSquare, after enaslund,
   GradedNear/BurgessReduction.lean, revision ecdbe3e3e08ad499d2c749ff417cc461f57334c5. -/
private lemma divisor_factor_le {ε : ℝ} (hε : 0 < ε) {K : ℕ} (hK : (2 : ℝ) ^ (1 / ε) ≤ K)
    {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (a : ℝ) + 1 ≤
      (if p < K then max 1 (1 / ((2 : ℝ) ^ ε - 1)) else 1) * ((p : ℝ) ^ ε) ^ a := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  split_ifs with hpK
  · set b : ℝ := (2 : ℝ) ^ ε with hb
    have hb1 : 1 < b := Real.one_lt_rpow (by norm_num) hε
    have hbp : b ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow (by norm_num) hp2 hε.le
    set M := max 1 (1 / (b - 1)) with hM
    have hM1 : 1 ≤ M := le_max_left _ _
    have hb' : 0 < b - 1 := by linarith
    have hMb : 1 ≤ M * (b - 1) := by
      have h1 : 1 / (b - 1) ≤ M := le_max_right _ _
      calc (1 : ℝ) = 1 / (b - 1) * (b - 1) := by field_simp
        _ ≤ M * (b - 1) := by gcongr
    have hbern : 1 + (a : ℝ) * (b - 1) ≤ b ^ a := by
      have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ b - 1 by linarith) a
      simpa using h
    have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    calc (a : ℝ) + 1 ≤ M * (1 + a * (b - 1)) := by
          nlinarith [mul_nonneg ha (sub_nonneg.mpr hMb)]
      _ ≤ M * b ^ a := by gcongr
      _ ≤ M * ((p : ℝ) ^ ε) ^ a := by gcongr
  · have hpK' : K ≤ p := not_lt.mp hpK
    have h2 : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
      calc (2 : ℝ) = ((2 : ℝ) ^ (1 / ε)) ^ ε := by
            rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hε.ne', Real.rpow_one]
        _ ≤ (p : ℝ) ^ ε := by
            apply Real.rpow_le_rpow (by positivity) _ hε.le
            exact hK.trans (by exact_mod_cast hpK')
    calc (a : ℝ) + 1 ≤ 2 ^ a := by
          have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 by norm_num) a
          norm_num at h
          linarith
      _ ≤ ((p : ℝ) ^ ε) ^ a := by gcongr
      _ = 1 * ((p : ℝ) ^ ε) ^ a := (one_mul _).symm

/-- The divisor bound `τ(n) ≪_ε n^ε`. -/
theorem card_divisors_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, n ≠ 0 → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  set K : ℕ := ⌈(2 : ℝ) ^ (1 / ε)⌉₊
  have hK : (2 : ℝ) ^ (1 / ε) ≤ K := Nat.le_ceil _
  set M : ℝ := max 1 (1 / ((2 : ℝ) ^ ε - 1)) with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  refine ⟨M ^ K, by positivity, fun n hn => ?_⟩
  set g : ℕ → ℝ := fun p => if p < K then M else 1 with hg
  have hτ : (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
    rw [Nat.card_divisors hn]
    push_cast
    rfl
  have hn' : (n : ℝ) ^ ε = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ ε) ^ (n.factorization p) := by
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn]
    push_cast
    rw [← Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [Real.rpow_pow_comm (by positivity)]
  have hgK : ∏ p ∈ n.primeFactors, g p ≤ M ^ K := by
    have h1 : ∏ p ∈ n.primeFactors, g p = M ^ (n.primeFactors.filter (· < K)).card := by
      simp only [hg]
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    rw [h1]
    apply pow_le_pow_right₀ hM1
    calc (n.primeFactors.filter (· < K)).card ≤ (Finset.range K).card := by
          apply Finset.card_le_card
          intro p hp
          simp only [Finset.mem_filter] at hp
          simpa using hp.2
      _ = K := Finset.card_range K
  calc (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := hτ
    _ ≤ ∏ p ∈ n.primeFactors, (g p * ((p : ℝ) ^ ε) ^ (n.factorization p)) := by
        apply Finset.prod_le_prod₀ (fun p _ => by positivity)
        intro p hp
        exact divisor_factor_le hε hK (Nat.prime_of_mem_primeFactors hp) _
    _ = (∏ p ∈ n.primeFactors, g p) * (n : ℝ) ^ ε := by rw [Finset.prod_mul_distrib, hn']
    _ ≤ M ^ K * (n : ℝ) ^ ε := by gcongr


lemma divisor_budget (k : ℕ) (hk : 1 ≤ k) {u : ℝ} (hu : 0 < u) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 1 ≤ M → ∃ T : ℝ, 1 ≤ T ∧
      (∀ d : ℕ, 0 < d → d ≤ M^k → (d.divisors.card:ℝ) ≤ T) ∧
      T^3 = C * (M:ℝ)^u := by
  have hk' : (0:ℝ) < k := by positivity
  let e := u / (3 * (k:ℝ))
  have he : 0 < e := by unfold e; positivity
  obtain ⟨D,hD,h⟩ := card_divisors_le_rpow he
  refine ⟨D^3,by positivity,?_⟩
  intro M hM
  have hm : (0:ℝ) < M := by positivity
  let T := D * ((M:ℝ)^k)^e
  have ht (d : ℕ) (hd : 0 < d) (hdk : d ≤ M^k) : (d.divisors.card:ℝ) ≤ T := by
    refine (h d hd.ne').trans (mul_le_mul_of_nonneg_left ?_ hD.le)
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hdk) he.le
  refine ⟨T,by simpa using ht 1 (by decide) (one_le_pow₀ hM),ht,?_⟩
  dsimp only [T]
  rw [mul_pow, ← Real.rpow_natCast_mul hm.le, ← Real.rpow_mul_natCast hm.le,
    show (k:ℝ)*e*((3:ℕ):ℝ) = u by unfold e; push_cast; field_simp]

end PrimePowerHua
end
end PPDiv

section PPLow
open Finset Real Filter
open scoped Classical
noncomputable section
namespace PrimePowerHua
open PrimePowerShift PrimePowerMoment

lemma low_eight {k M : ℕ} {A : Finset ℕ} {T : ℝ}
    (hm : 1 ≤ M) (hk : k = 3 ∨ k = 4) (hA : A ⊆ Icc 1 M) (ht : 1 ≤ T)
    (hT : ∀ d : ℕ, 0 < d → d ≤ M^k → (d.divisors.card:ℝ) ≤ T) :
    moment A k 8 ≤ 46 * T^2 * (M:ℝ)^5 := by
  have hk1 : 1 ≤ k := by omega
  have hp (t : ℝ) := wave_points (E t) (E_zero t) (E_sub t) hm hA k
  simp_rw [E_sum A hk1] at hp
  have ht0 : 0 ≤ T := by linarith
  have h₄ := moment_step (I1 M) (S1 A) (F1 k) A hk1 1 hA
    (pow_nonneg ht0 1) (by norm_num : (0:ℝ) ≤ 2) (hits_one hm hk hA hT) (fun t => (hp t).1)
  have h₈ := moment_step (I2 M) (S2 A) (F2 k) A hk1 2 hA
    (pow_nonneg ht0 2) (by positivity : (0:ℝ) ≤ 16*M) (hits_two hm hk hA hT) (fun t => (hp t).2.1)
  have h₂ := second_moment hk1 hA
  have h₁ := (show (1:ℝ) ≤ M by exact_mod_cast hm)
  have hM : (0:ℝ) ≤ M := by positivity
  have hb : moment A k 4 ≤ 3*T*(M:ℝ)^2 := by
    norm_num at h₄
    nlinarith only [h₄,mul_le_mul_of_nonneg_left h₂ hM,
      mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg (M:ℝ))]
  norm_num at h₈
  nlinarith only [h₈, mul_le_mul_of_nonneg_left hb (by positivity : (0:ℝ) ≤ 10*M^3),
    mul_nonneg (sub_nonneg.mpr ht) (by positivity : (0:ℝ) ≤ T*M^5)]

lemma low_sixteen {M : ℕ} {A : Finset ℕ} {T : ℝ}
    (hm : 1 ≤ M) (hA : A ⊆ Icc 1 M) (ht : 1 ≤ T)
    (hT : ∀ d : ℕ, 0 < d → d ≤ M^4 → (d.divisors.card:ℝ) ≤ T) :
    moment A 4 16 ≤ 33776 * T^3 * (M:ℝ)^12 := by
  have hp (t : ℝ) := wave_points (E t) (E_zero t) (E_sub t) hm hA 4
  simp_rw [E_sum A (by decide : 1 ≤ 4)] at hp
  have ht0 : 0 ≤ T := by linarith
  have h₁₆ := moment_step (I3 M) (S3 A) (F3 4) A (by decide) 4 hA
    (pow_nonneg ht0 3) (by positivity : (0:ℝ) ≤ 1024*M^4) (hits_three hm hA hT)
    (fun t => (hp t).2.2)
  have hb := low_eight hm (Or.inr rfl) hA ht hT
  norm_num at h₁₆
  nlinarith only [h₁₆, mul_le_mul_of_nonneg_left hb (by positivity : (0:ℝ) ≤ 712*M^7),
    mul_nonneg (sub_nonneg.mpr ht) (by positivity : (0:ℝ) ≤ T^2*M^12)]

theorem hua_bound {k : ℕ} (hk : k=3 ∨ k=4) : MomentBound k (2*half k) := by
  intro u hu
  obtain ⟨C,hc,h⟩ := divisor_budget k (by omega) hu
  refine ⟨33776*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1] with M hm A hA
  obtain ⟨T,ht,hT,he⟩ := h M hm
  have h0 : (0:ℝ) < M := by positivity
  rcases hk with rfl | rfl
  · have h8 := low_eight hm (Or.inl rfl) hA ht hT
    change moment A 3 8 ≤ 33776*C*(M:ℝ)^(((8:ℕ):ℝ)-((3:ℕ):ℝ)+u)
    rw [show ((8:ℕ):ℝ)-((3:ℕ):ℝ)+u = (5:ℝ)+u by norm_num,
      Real.rpow_add h0, Real.rpow_ofNat]
    refine h8.trans ?_
    calc
      _ ≤ 33776*T^3*(M:ℝ)^5 := by gcongr <;> norm_num
      _ = _ := by rw [he]; ring
  · have h16 := low_sixteen hm hA ht hT
    change moment A 4 16 ≤ 33776*C*(M:ℝ)^(((16:ℕ):ℝ)-((4:ℕ):ℝ)+u)
    rw [show ((16:ℕ):ℝ)-((4:ℕ):ℝ)+u = (12:ℝ)+u by norm_num,
      Real.rpow_add h0, Real.rpow_ofNat]
    exact h16.trans_eq (by rw [he]; ring)

end PrimePowerHua
end
end PPLow

section PPFinish
open Finset Filter Real
open scoped Classical

noncomputable section
namespace PrimePowerVM

open PrimePowerMoment PrimePowerShift

/-- The full-system estimate at the critical index. -/
def HighFull : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∀ u : ℝ, 0 < u →
    ∃ p : ℕ, 2 ≤ p ∧ ∃ C : ℝ, 0 < C ∧
      ∀ n M : ℕ, 1 ≤ M → M ≤ p^n →
        ∀ A : Finset ℕ, A ⊆ Icc 1 M →
          ((fullSolutions A k (k*(k+1)/2)).card : ℝ) ≤
            C * ((p : ℝ)^n)^(((k*(k+1)/2 : ℕ) : ℝ)+u)

/-- The rounded power scale includes M and costs at most a factor p.
    The M=1 case has clog p M = 0. -/
lemma clog_window {p M : ℕ} (hp : 2 ≤ p) (hM : 1 ≤ M) :
    M ≤ p^(Nat.clog p M) ∧ p^(Nat.clog p M) ≤ p*M := by
  have hp1 : 1 < p := by omega
  refine ⟨Nat.le_pow_clog hp1 M,?_⟩
  by_cases hz : Nat.clog p M = 0
  · rw [hz,pow_zero]
    exact Nat.succ_le_of_lt (Nat.mul_pos (by omega) (by omega))
  have hpred : Nat.clog p M - 1 < Nat.clog p M := by omega
  have hlt : p^(Nat.clog p M - 1) < M :=
    Nat.pow_lt_of_lt_clog hpred
  calc
    _ = p^(Nat.clog p M - 1 + 1) := by
      rw [Nat.sub_add_cancel (show 1 ≤ Nat.clog p M by omega)]
    _ = p * p^(Nat.clog p M - 1) := pow_succ' _ _
    _ ≤ p*M := Nat.mul_le_mul_left p hlt.le

/-- The loss for forgetting the first k-1 coordinates is exactly s-k. -/
lemma critical_index {k : ℕ} (hk : 1 ≤ k) :
    k*(k-1)/2 + k = k*(k+1)/2 := by
  have he : k*(k+1) = k*(k-1)+2*k := by
    rw [show k+1 = k-1+2 by omega,Nat.mul_add,Nat.mul_comm k 2]
  omega

lemma critical_exponent {k s b : ℕ} (he : b+k = s) (u : ℝ) :
    ((2*s : ℕ) : ℝ) - (k : ℝ) + u =
      (b : ℝ) + ((s : ℝ) + u) := by
  have hc : (b : ℝ) + (k : ℝ) = (s : ℝ) := by
    exact_mod_cast he
  rw [Nat.cast_mul,Nat.cast_ofNat]
  linarith only [hc]

/-- Transfer one full-system bound at a rounded scale to the actual
    one-dimensional moment on the original set A. -/
lemma transfer_full {k s b p n M : ℕ} {u C : ℝ}
    (hk : 1 ≤ k) (hindex : b+k=s)
    (hb : b = k*(k-1)/2)
    (hM : 1 ≤ M) (hu : 0 < u) (hC : 0 < C)
    (hscale : p^n ≤ p*M)
    {A : Finset ℕ} (hA : A ⊆ Icc 1 M)
    (hfull : ((fullSolutions A k s).card : ℝ) ≤
      C * ((p : ℝ)^n)^((s : ℝ)+u)) :
    moment A k (2*s) ≤
      (((s : ℝ)+1)^(k-1) * C * (p : ℝ)^((s : ℝ)+u)) *
        (M : ℝ)^(((2*s : ℕ) : ℝ) - (k : ℝ) + u) := by
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have heq : moment A k (2*s) = ((solutions A k s).card : ℝ) :=
    powerMoment_eq A k s hk
  have hcount :
      ((solutions A k s).card : ℝ) ≤
        ((s : ℝ)+1)^(k-1) * (M : ℝ)^b *
          ((fullSolutions A k s).card : ℝ) := by
    rw [hb]
    exact_mod_cast solutions_le_full_strong hA hM k s hk
  have hscale' : (p : ℝ)^n ≤ (p : ℝ)*(M : ℝ) := by
    exact_mod_cast hscale
  have hpw :
      ((p : ℝ)^n)^((s : ℝ)+u) ≤
        ((p : ℝ)*(M : ℝ))^((s : ℝ)+u) :=
    Real.rpow_le_rpow (by positivity) hscale' (by positivity)
  calc
    moment A k (2*s) = ((solutions A k s).card : ℝ) := heq
    _ ≤ ((s : ℝ)+1)^(k-1) * (M : ℝ)^b *
          ((fullSolutions A k s).card : ℝ) := hcount
    _ ≤ ((s : ℝ)+1)^(k-1) * (M : ℝ)^b *
          (C * ((p : ℝ)^n)^((s : ℝ)+u)) :=
      mul_le_mul_of_nonneg_left hfull (by positivity)
    _ ≤ ((s : ℝ)+1)^(k-1) * (M : ℝ)^b *
          (C * ((p : ℝ)*(M : ℝ))^((s : ℝ)+u)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hpw hC.le) (by positivity)
    _ = _ := by
      rw [Real.mul_rpow (Nat.cast_nonneg p) (Nat.cast_nonneg M),
          critical_exponent hindex u,
          Real.rpow_add hM0 (b : ℝ) ((s : ℝ)+u),
          Real.rpow_natCast]
      ring

/-- The prime and constant may depend on k,u but are fixed before M,A. -/
theorem high_moment_bound (hfull : HighFull)
    {k : ℕ} (hk : 5 ≤ k) :
    MomentBound k (2*half k) := by
  let s := k*(k+1)/2
  let b := k*(k-1)/2
  have hk1 : 1 ≤ k := by omega
  have hs : half k = s := by
    unfold half
    rw [if_neg (show k ≠ 3 by omega),if_neg (show k ≠ 4 by omega)]
  have hindex : b+k=s := critical_index hk1
  rw [hs]
  intro u hu
  obtain ⟨p,hp,C,hC,hraw⟩ := hfull k hk u hu
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  refine ⟨((s : ℝ)+1)^(k-1) * C * (p : ℝ)^((s : ℝ)+u),
    by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with M hM A hA
  obtain ⟨hlo,hhi⟩ := clog_window hp hM
  have hF : ((fullSolutions A k s).card : ℝ) ≤
      C * ((p : ℝ)^(Nat.clog p M))^((s : ℝ)+u) :=
    hraw (Nat.clog p M) M hM hlo A hA
  exact transfer_full (k:=k) (s:=s) (b:=b)
    (p:=p) (n:=Nat.clog p M) (M:=M)
    hk1 hindex rfl hM hu hC hhi hA hF

theorem all_moment_bounds (hfull : HighFull) :
    ∀ k : ℕ, 3 ≤ k → MomentBound k (2*half k) := by
  intro k hk
  by_cases h : k=3 ∨ k=4
  · exact PrimePowerHua.hua_bound h
  · exact high_moment_bound hfull (by omega)

end PrimePowerVM
end
end PPFinish

section PPMono
open Finset Polynomial
open scoped Classical

noncomputable section
namespace PrimePowerVM

open PrimePowerMoment

def LinearInput : Prop :=
  ∀ (d p : ℕ) [Fact p.Prime], 1 ≤ d → d < p → 17 ≤ p →
    ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, Linear p d n (C * (p : ℝ)^(e * (n : ℝ)))

def monoPacket (A : Finset ℕ) (d : ℕ) : Packet (↥A) d where
  φ i := Polynomial.X ^ (i.val + 1)
  t i := ((i : ℕ) : ℤ)
  w _ := 1

lemma mono_regular (p d : ℕ) [Fact p.Prime] (A : Finset ℕ) :
    regular p (monoPacket A d).φ := by
  refine ⟨1, one_ne_zero, ?_⟩
  intro j
  simp [monoPacket]

variable {p n d R M : ℕ} [Fact p.Prime] {A : Finset ℕ}

lemma mono_root (A : Finset ℕ) (n : ℕ) (α : Freq p (d*n) d) :
    amp n (monoPacket A d) 0 0 α = residueSum A α := by
  simp [amp, monoPacket, block, phase, residueSum]

lemma mono_leaf_unique (hA : A ⊆ Icc 1 M) (hM : M ≤ p^n)
    (y : ℤ) {i j : ↥A}
    (hi : block p n y ((i : ℕ) : ℤ))
    (hj : block p n y ((j : ℕ) : ℤ)) :
    i = j := by
  have h1 := mem_Icc.mp (hA i.property)
  have h2 := mem_Icc.mp (hA j.property)
  have hd : (p : ℤ)^n ∣ ((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) := by
    unfold block at hi hj
    rw [show ((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) =
        (((i : ℕ) : ℤ) - y) - (((j : ℕ) : ℤ) - y) by ring]
    exact dvd_sub hi hj
  have hd' : p^n ∣ (((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)).natAbs := by
    apply Int.natCast_dvd.mp
    rw [Nat.cast_pow]
    exact hd
  apply Subtype.ext
  by_contra h
  have hpos : 0 < (((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)).natAbs := by
    omega
  have hle := Nat.le_of_dvd hpos hd'
  omega

lemma mono_leaf_val (hA : A ⊆ Icc 1 M) (hM : M ≤ p^n)
    (y : ℤ) (α : Freq p R d) :
    val n (monoPacket A d) n y α ≤ 1 := by
  classical
  let I := (univ : Finset ↥A).filter
    (fun i => block p n y ((monoPacket A d).t i))
  have hcard : I.card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro i hi j hj
    exact mono_leaf_unique hA hM y
      (i := i) (j := j) (mem_filter.mp hi).2 (mem_filter.mp hj).2
  have hnorm : ‖amp n (monoPacket A d) n y α‖ ≤ 1 := by
    unfold amp
    rw [← Finset.sum_filter]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _i ∈ I, (1 : ℝ) := by
        refine Finset.sum_le_sum ?_
        intro i _
        rw [norm_mul, phase_unit]
        simp [monoPacket]
      _ ≤ (1 : ℝ) := by
        rw [sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast hcard
  simpa only [val, Nat.sub_self, pow_zero, div_one, one_pow] using
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2

lemma mono_mass_le (R d : ℕ)
    (hA : A ⊆ Icc 1 M) (hM : M ≤ p^n) :
    mass p R n (monoPacket A d) 0 0 ≤
      (Fintype.card (Freq p R d) : ℝ) := by
  have hp0 : (0 : ℝ) < p :=
    Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hleaf (y : ℤ) :
      (∑ α : Freq p R d, val n (monoPacket A d) n y α ^ tri d) ≤
        (Fintype.card (Freq p R d) : ℝ) := by
    calc
      _ ≤ ∑ _α : Freq p R d, (1 : ℝ) := by
        refine Finset.sum_le_sum ?_
        intro α _
        simpa only [one_pow] using
          pow_le_pow_left₀ (val_nonneg n (monoPacket A d) n y α)
            (mono_leaf_val hA hM y α) (tri d)
      _ = _ := by simp
  unfold mass L
  simp only [Nat.sub_zero]
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    _ ≤ ∑ _j ∈ range (p^n), (Fintype.card (Freq p R d) : ℝ) :=
      Finset.sum_le_sum (fun j _ => hleaf (center p 0 0 j))
    _ = _ := by
      rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_pow, mul_comm]

lemma mono_full {K : ℝ} (hK : 0 ≤ K)
    (h : Linear p d n K) (hM : M ≤ p^n) (hA : A ⊆ Icc 1 M) :
    ((fullSolutions A d (tri d)).card : ℝ) ≤
      K * ((p : ℝ)^n)^tri d := by
  have hp0 : (0 : ℝ) < p :=
    Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hlin :=
    h (d*n) le_rfl (monoPacket A d) (mono_regular p d A)
  have hz : 0 < (Fintype.card (Freq p (d*n) d) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hnorm :
      (∑ α : Freq p (d*n) d, ‖residueSum A α‖^(2*tri d)) /
          ((p : ℝ)^n)^tri d =
        ∑ α : Freq p (d*n) d, val n (monoPacket A d) 0 0 α ^ tri d := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl ?_
    intro α _
    rw [val, Nat.sub_zero, div_pow, mono_root,
      pow_mul ‖residueSum A α‖ 2 (tri d)]
  have hm := hlin.trans
    (mul_le_mul_of_nonneg_left (mono_mass_le (d*n) d hA hM) hK)
  have hn := (div_le_iff₀
    (by positivity : 0 < ((p : ℝ)^n)^tri d)).mp (hnorm.trans_le hm)
  refine (fullSolutions_le_residueMoment A d (tri d) (p^(d*n))).trans ?_
  change
    (∑ α : Freq p (d*n) d, ‖residueSum A α‖^(2*tri d)) /
        (Fintype.card (Freq p (d*n) d) : ℝ) ≤ _
  apply (div_le_iff₀ hz).mpr
  exact hn.trans_eq (by ring)

theorem high_of_linear (h : LinearInput) : HighFull := by
  intro d hd e he
  obtain ⟨p, hpl, hp⟩ := Nat.exists_infinite_primes (d+17)
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨C, hC, hlin⟩ :=
    h d p (by omega) (by omega) (by omega) e he
  refine ⟨p, hp.two_le, C, hC, ?_⟩
  intro n M _ hM A hA
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hh := mono_full
    (by positivity : 0 ≤ C * (p : ℝ)^(e * (n : ℝ)))
    (hlin n) hM hA
  change ((fullSolutions A d (tri d)).card : ℝ) ≤
    C * ((p : ℝ)^n)^((tri d : ℝ) + e)
  have heq : ((p : ℝ)^n)^e = (p : ℝ)^(e * (n : ℝ)) := by
    rw [← Real.rpow_natCast_mul hp0.le, mul_comm (n : ℝ) e]
  refine hh.trans_eq ?_
  rw [Real.rpow_add (pow_pos hp0 n),
    Real.rpow_natCast ((p : ℝ)^n) (tri d), heq]
  ring


end PrimePowerVM
end
end PPMono

section PPAll
open Finset
open scoped Classical
noncomputable section
namespace PrimePowerVM

theorem linear_all : LinearInput := by
  intro d p inst hd₁ hd hp
  have hp₀ : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp₁ : 1 ≤ (p:ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro e he
    by_cases h : d = 1
    · subst d
      refine ⟨1,one_pos,fun n => linear_mono (linear_one n) ?_⟩
      rw [one_mul]
      exact Real.one_le_rpow hp₁ (by positivity)
    have hd₀ : 2 ≤ d := by omega
    obtain ⟨B,hB,hlow⟩ := absorb_lower_dimensions (p:=p) hd₀ he
      (fun i hi hid => ih i hid hi (hid.trans hd))
    obtain ⟨r,l,hl₀,hl,hg⟩ := gain_large hd₀ he ((d:ℝ)*tri d + 1)
    let b := d.factorial^(r+1) * max (d^r*B) (5*tri d+4)
    have hb : max (d^r*B) (5*tri d+4) ≤ b :=
      Nat.le_mul_of_pos_left _ (pow_pos (Nat.factorial_pos _) _)
    have hb₁ := (le_max_left _ _).trans hb
    have hb₂ := (le_max_right _ _).trans hb
    have hdiv : d.factorial^(r+1) ∣ b := dvd_mul_right _ _
    let m := d^(r+1)*b
    let C := ((p:ℝ)^m)^tri d
    have hC : 0 < C := by unfold C; positivity
    refine ⟨C,hC,?_⟩
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih' =>
      by_cases hn : n < m
      · refine linear_mono (crude_linear hd₁ n) ?_
        refine le_trans ?_ (le_mul_of_one_le_right hC.le (Real.one_le_rpow hp₁ (by positivity)))
        exact pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ hp₁ hn.le) _
      have hn' : m ≤ n := le_of_not_gt hn
      have h1 : 1 ≤ n :=
        (show 1 ≤ b by omega).trans ((Nat.le_mul_of_pos_left b
          (pow_pos (show 0 < d by omega) _)).trans hn')
      have hs : Smaller p d n e C := ih'
      exact root_step hp hd hl₀ hl h1 hb₂ (by positivity)
        (smaller_le hs he hC le_rfl h1)
        (small_mixed hp hd hd₀ he hC hB hlow hs hl₀ hl hg hb₁ hdiv hn')

theorem critical_all : HighFull := high_of_linear linear_all
end PrimePowerVM
end
end PPAll
