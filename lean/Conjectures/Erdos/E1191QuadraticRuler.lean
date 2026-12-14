import Mathlib

theorem Conjectures.Erdos.E1191QuadraticRuler : (by
  classical
  exact ∀ (p α h k R : ℕ), Nat.Prime p → 2 < p → α % p ≠ 0 →
    let b := fun i : ℕ => 4 * p * i + R + (α * (i + h) ^ 2 + k) % p
    let T := (Finset.range p).image b
    let sidon := fun S : Finset ℕ =>
      ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ∀ w ∈ S,
        x < y → z < w → y - x = w - z → x = z ∧ y = w
    T.card = p ∧ sidon T ∧
      ∀ i j : ℕ, i < j → j < p →
        3 * p * (j - i) < b j - b i ∧ b j - b i < 5 * p * (j - i)) := by
  intro p α h k R hp hp2 ha b T sidon
  letI : Fact p.Prime := ⟨hp⟩
  let r (i : ℕ) := (α * (i+h)^2 + k) % p
  have hr (i : ℕ) : r i < p := Nat.mod_lt _ hp.pos
  have eb (i : ℕ) : b i = 4 * p * i + R + r i := rfl
  have bounds (i j : ℕ) (hij : i < j) :
      3*p*(j-i) < b j - b i ∧ b j - b i < 5*p*(j-i) := by
    rw [eb, eb, Nat.mul_sub, Nat.mul_sub]
    have hij' := Nat.mul_le_mul_left p (show i+1 ≤ j from hij)
    simp only [Nat.mul_add, Nat.mul_one, Nat.mul_assoc] at hij' ⊢
    have := hr i
    have := hr j
    omega
  have mono : StrictMono b := by
    intro i j hij
    have := (bounds i j hij).1
    omega
  refine ⟨(Finset.card_image_of_injective _ mono.injective).trans (Finset.card_range p), ?_,
    fun i j hij _ => bounds i j hij⟩
  intro x hx y hy z hz w hw hxy hzw he
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
  simp only [Finset.mem_range] at hi hj hu hv
  have hij := mono.lt_iff_lt.mp hxy
  have hsum : b j + b u = b v + b i := by omega
  have hd : j + u = v + i := by
    simp only [eb, Nat.mul_assoc] at hsum
    have less (a b c d : ℕ) (h : a+b < c+d) : p*a+p*b+p ≤ p*c+p*d := by
      simpa [Nat.mul_add] using Nat.mul_le_mul_left p (show a+b+1 ≤ c+d from h)
    have ri := hr i
    have rj := hr j
    have ru := hr u
    have rv := hr v
    rcases lt_trichotomy (j+u) (v+i) with l|e|l
    · have := less j u v i l; omega
    · exact e
    · have := less v i j u l; omega
  have rem : r j + r u = r v + r i := by
    have eq := congrArg (fun t => 4*p*t) hd
    simp only [Nat.mul_add] at eq
    simp only [eb] at hsum
    omega
  have modr (a : ℕ) : (r a : ZMod p) = α*((a:ZMod p)+h)^2+k := by simp [r]
  have eq := congrArg (fun t : ℕ => (t : ZMod p)) rem
  simp only [Nat.cast_add,modr] at eq
  have hm := congrArg (fun t : ℕ => (t : ZMod p)) hd
  simp only [Nat.cast_add] at hm
  have ev : (v : ZMod p) = j + u - i := by linear_combination -hm
  rw [ev] at eq
  have prod : (α:ZMod p) * 2 * ((j:ZMod p)-i) * ((i:ZMod p)-u) = 0 := by linear_combination eq
  have inj (a b : ℕ) (ha : a < p) (hb : b < p) (e : (a:ZMod p) = b) : a = b :=
    Nat.ModEq.eq_of_lt_of_lt ((ZMod.natCast_eq_natCast_iff a b p).mp e) ha hb
  have hα : (α : ZMod p) ≠ 0 := fun e => ha (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp e))
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro e
    have := inj 2 0 hp2 hp.pos (by simpa using e)
    omega
  have hji : (j:ZMod p)-i ≠ 0 := fun e => hij.ne' (inj j i hj hi (sub_eq_zero.mp e))
  have hiu := inj i u hi hu (sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left (mul_ne_zero (mul_ne_zero hα htwo) hji)))
  exact ⟨congrArg b hiu,congrArg b (by omega)⟩
