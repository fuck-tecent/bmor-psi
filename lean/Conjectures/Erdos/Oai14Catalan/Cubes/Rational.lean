import Conjectures.Erdos.Oai14Catalan.Cubes.Quartic

namespace CatalanCubes

theorem primitive {m n q : ℕ} {s : ℤ} (co : m.Coprime n) (nd : ¬3 ∣ m)
    (eq : (q:ℤ) = (m:ℤ)^2 + 3*s*m*n + 3*n^2) : (m*n).Coprime q := by
  apply Nat.coprime_of_dvd
  intro p pr pmn pq
  have hq : (p:ℤ) ∣ q := by exact_mod_cast pq
  rcases pr.dvd_mul.mp pmn with pm|pn
  · have h : (p:ℤ) ∣ m := by exact_mod_cast pm
    have h3 : (p:ℤ) ∣ 3*(n:ℤ)^2 := by
      rw [show 3*(n:ℤ)^2 = (q:ℤ)-m*(m+3*s*n) by rw [eq]; ring]
      exact dvd_sub hq (dvd_mul_of_dvd_left h _)
    have hd : p ∣ 3*n^2 := by exact_mod_cast h3
    rcases pr.dvd_mul.mp hd with h|h
    · exact nd ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp h ▸ pm)
    · exact absurd_common co pr pm (pr.dvd_of_dvd_pow h)
  · have h : (p:ℤ) ∣ n := by exact_mod_cast pn
    have hm : (p:ℤ) ∣ (m:ℤ)^2 := by
      rw [show (m:ℤ)^2 = (q:ℤ)-n*(3*s*m+3*n) by rw [eq]; ring]
      exact dvd_sub hq (dvd_mul_of_dvd_left h _)
    have hd : p ∣ m^2 := by exact_mod_cast hm
    exact absurd_common co pr (pr.dvd_of_dvd_pow hd) pn

theorem classify_int {m n q : ℕ} {s : ℤ} (sg : s^2=1) (co : m.Coprime n)
    (nd : ¬3 ∣ m) (np : 0 < n) (qp : 0 < q)
    (eq : (q:ℤ) = (m:ℤ)^2 + 3*s*m*n + 3*n^2) (sq : IsSquare (m*n*q)) :
    s = -1 ∧ m = 1 ∧ n = 1 := by
  obtain ⟨k,hk⟩ := sq
  rw [← pow_two] at hk
  have cmq := primitive co nd eq
  obtain ⟨t,ht⟩ := take_power cmq hk
  obtain ⟨C,hC⟩ := take_power cmq.symm ((mul_comm _ _).trans hk)
  obtain ⟨a,ha⟩ := take_power co ht
  obtain ⟨b,hb⟩ := take_power co.symm ((mul_comm _ _).trans ht)
  have cab : a.Coprime b := by
    apply Nat.coprime_of_dvd
    intro p hp pa pb
    apply absurd_common co hp
    · rw [ha]
      exact dvd_pow pa (by decide : 2 ≠ 0)
    · rw [hb]
      exact dvd_pow pb (by decide : 2 ≠ 0)
  have a3 : ¬3 ∣ a := by
    intro h
    apply nd
    rw [ha]
    exact dvd_pow h (by decide : 2 ≠ 0)
  have bp : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at hb; omega)
  have cp : 0 < C := Nat.pos_of_ne_zero (by rintro rfl; simp at hC; omega)
  rw [hC,ha,hb] at eq
  push_cast at eq
  have hQ : (C:ℤ)^2 = (a:ℤ)^4 + 3*s*a^2*b^2 + 3*b^4 := by
    linear_combination eq
  obtain ⟨se,ae,be⟩ := quartic sg cab a3 bp (by exact_mod_cast cp) hQ
  exact ⟨se, by simp [ha,ae], by simp [hb,be]⟩

theorem classify_fraction {m n : ℕ} {s : ℤ} {W : ℚ}
    (sg : s^2=1) (co : m.Coprime n) (nd : ¬3 ∣ m)
    (mp : 0 < m) (np : 0 < n) (nw : W ≠ 0)
    (eq : W^2 = ((m:ℚ)/n)*(((m:ℚ)/n)^2+3*s*((m:ℚ)/n)+3)) :
    s = -1 ∧ m = 1 ∧ n = 1 := by
  let Q : ℤ := (m:ℤ)^2 + 3*s*m*n + 3*n^2
  have nn : (n:ℚ) ≠ 0 := by positivity
  have h : (W*(n:ℚ)^2)^2 = (m:ℚ)*n*Q := by
    rw [mul_pow,eq]
    dsimp [Q]
    push_cast
    field_simp
    <;> ring
  have qp : 0 < Q := by
    have hp : (0:ℚ) < (m:ℚ)*n*Q := h ▸ sq_pos_of_ne_zero (mul_ne_zero nw (pow_ne_zero _ nn))
    have hq : (0:ℚ) < Q := pos_of_mul_pos_right hp (by positivity)
    exact_mod_cast hq
  let q := Q.toNat
  have hq : (q:ℤ) = Q := Int.toNat_of_nonneg qp.le
  apply classify_int (q := q) sg co nd np (by omega) hq
  apply Rat.isSquare_natCast_iff.mp
  refine ⟨W*(n:ℚ)^2,?_⟩
  rw [← pow_two,h,← hq]
  push_cast
  <;> rfl

theorem classify_shift {s : ℤ} {T W : ℚ} (sg : s^2 = 1) (ht : 0 < T)
    (nw : W ≠ 0) (eq : W^2 = T*(T^2 + 3*s*T + 3)) :
    s = -1 ∧ (T = 1 ∨ T = 3) := by
  let m := T.num.natAbs
  let n := T.den
  have hnum : 0 < T.num := Rat.num_pos.mpr ht
  have hm : (m:ℤ) = T.num := by dsimp [m]; omega
  have mp : 0 < m := by omega
  have np : 0 < n := T.den_pos
  have co : m.Coprime n := T.reduced
  have hT : (m:ℚ)/n = T := by
    rw [← Int.cast_natCast,hm]
    exact T.num_div_den
  by_cases nd : 3 ∣ m
  · obtain ⟨k,hk⟩ := nd
    have kp : 0 < k := by omega
    have ck : n.Coprime k := by
      apply Nat.coprime_of_dvd
      intro p hp pn pk
      exact absurd_common co hp (by rw [hk]; exact dvd_mul_of_dvd_right pk _) pn
    have nn : ¬ 3 ∣ n := by
      intro h
      exact absurd_common co Nat.prime_three ⟨k,hk⟩ h
    have kq : (k:ℚ) ≠ 0 := by positivity
    have nq : (n:ℚ) ≠ 0 := by positivity
    have iq : (n:ℚ)/k = 3/T := by
      rw [← hT,hk]
      push_cast
      field_simp
    have tn : T ≠ 0 := ht.ne'
    have ne : 3*W/T^2 ≠ 0 := div_ne_zero (mul_ne_zero (by decide) nw) (pow_ne_zero 2 tn)
    have heq : (3*W/T^2)^2 = ((n:ℚ)/k)*(((n:ℚ)/k)^2+3*s*((n:ℚ)/k)+3) := by
      rw [iq,div_pow,mul_pow,eq]
      field_simp
      <;> ring
    obtain ⟨se,en,ek⟩ := classify_fraction sg ck nn np kp ne heq
    refine ⟨se,Or.inr ?_⟩
    rw [← hT,hk,en,ek]
    norm_num
  · have heq := eq
    rw [← hT] at heq
    obtain ⟨se,em,en⟩ := classify_fraction sg co nd mp np nw heq
    refine ⟨se,Or.inl ?_⟩
    rw [← hT,em,en]
    norm_num

theorem classify_curve {s : ℤ} {X W : ℚ} (sg : s^2 = 1) (hx : X ≠ 0)
    (hw : W ≠ 0) (eq : W^2 = X^3-s) : s = -1 ∧ W^2 = 9 := by
  have sgq : (s:ℚ)^2 = 1 := by exact_mod_cast sg
  let T := X-(s:ℚ)
  have htq : W^2 = T*(T^2 + 3*s*T + 3) := by
    dsimp [T]
    linear_combination eq + (3*X-2*(s:ℚ))*sgq
  have hf : 0 < T^2 + 3*(s:ℚ)*T + 3 := by
    nlinarith [sq_nonneg (2*T + 3*(s:ℚ))]
  have ht : 0 < T := by
    exact pos_of_mul_pos_left (htq ▸ sq_pos_of_ne_zero hw) hf.le
  obtain ⟨se,h⟩ := classify_shift sg ht hw htq
  refine ⟨se,?_⟩
  dsimp [T] at h
  rw [se] at h eq
  norm_num at h eq
  rcases h with h|h
  · exfalso
    exact hx (by linarith)
  · have ex : X = 2 := by linarith
    rw [eq,ex]
    norm_num

theorem unit_eq {a : ℚ} (h : |a| = 1) : a = 1 ∨ a = -1 := by
  rcases le_total 0 a with ha|ha
  · rw [abs_of_nonneg ha] at h
    exact Or.inl h
  · rw [abs_of_nonpos ha] at h
    exact Or.inr (by linarith)

theorem classify (x y u v : ℚ) (hx : x ≠ 0) (hy : y ≠ 0)
    (hu : |u| = 1) (hv : |v| = 1) (he : u*x^2 + v*y^3 = 1) :
    u*x^2 = 9 ∧ v*y^3 = -8 := by
  rcases unit_eq hu with rfl|rfl <;> rcases unit_eq hv with rfl|rfl
  · have h : x^2 = (-y)^3 - ((-1:ℤ):ℚ) := by push_cast; linarith
    have z := (classify_curve (s := -1) (by decide) (neg_ne_zero.mpr hy) hx h).2
    constructor <;> linarith
  · have h : x^2 = y^3 - ((-1:ℤ):ℚ) := by push_cast; linarith
    have z := (classify_curve (s := -1) (by decide) hy hx h).2
    constructor <;> linarith
  · have h : x^2 = y^3 - ((1:ℤ):ℚ) := by push_cast; linarith
    have z := (classify_curve (s := 1) (by decide) hy hx h).1
    omega
  · have h : x^2 = (-y)^3 - ((1:ℤ):ℚ) := by push_cast; linarith
    have z := (classify_curve (s := 1) (by decide) (neg_ne_zero.mpr hy) hx h).1
    omega

end CatalanCubes
