import Conjectures.Goldbach.Anon16Fermat7p11.Part7QReduced

noncomputable section
namespace F711.D0
open Polynomial Height Descent

def smallPolys (b : ℝ) : Set K[X] :=
  {u | u.natDegree ≤ 5 ∧ ∀ i : Fin 6, logHeight₁ (u.coeff i) ≤ b}

theorem finite_smallPolys (b : ℝ) : (smallPolys b).Finite := by
  have hf := NumberField.finite_setOfPred_logHeight₁_le K b
  let A := {x : K | logHeight₁ x ≤ b}
  let : Finite A := hf
  let f : smallPolys b → Fin 6 → A := fun u i => ⟨u.val.coeff i,u.prop.2 i⟩
  apply Finite.of_injective f
  intro u v h
  apply Subtype.ext
  ext i
  by_cases hi : i < 6
  · exact congrArg Subtype.val (congrFun h ⟨i,hi⟩)
  have hu := u.prop.1
  have hv := v.prop.1
  rw [coeff_eq_zero_of_natDegree_lt (show u.val.natDegree < i by omega),
    coeff_eq_zero_of_natDegree_lt (show v.val.natDegree < i by omega)]

variable {p : K[X]}

/-- Classes with a reduced presentation of bounded logarithmic coefficient heights. -/
def bounded (p : K[X]) (b : ℝ) : Set (Jac p) :=
  {X | ∃ u ∈ smallPolys b, ∃ v ∈ smallPolys b, u.Monic ∧ v.degree < u.degree ∧
    u ∣ p-v^2 ∧ (X = cls (pairIdeal p u v) ∨ X = -cls (pairIdeal p u v))}

theorem finite_bounded (p : K[X]) (b : ℝ) : (bounded p b).Finite := by
  let f (q : K[X] × K[X]) := cls (pairIdeal p q.1 q.2)
  let S := (smallPolys b) ×ˢ (smallPolys b)
  have hS : S.Finite := (finite_smallPolys b).prod (finite_smallPolys b)
  refine ((hS.image f).union (hS.image (fun q => -f q))).subset ?_
  rintro x ⟨u,hu,v,hv,_,_,_,h|h⟩
  · exact Or.inl ⟨(u,v),⟨hu,hv⟩,h.symm⟩
  · exact Or.inr ⟨(u,v),⟨hu,hv⟩,h.symm⟩

theorem mem_bounded (hp : Irreducible p) (hd : p.natDegree = 11) (x : Jac p) (a : ℝ) :
    ∃ b ≥ a, x ∈ bounded p b := by
  obtain ⟨u,v,hu,hb,hv,_,hdv,he⟩ := reduced_pair hp hd x
  let f (i : Fin 6) := max (logHeight₁ (u.coeff i)) (logHeight₁ (v.coeff i))
  let b := max a (⨆ i, f i)
  have hi (i : Fin 6) : f i ≤ b := (Finite.le_ciSup f i).trans (le_max_right _ _)
  have hvb : v.natDegree ≤ 5 :=
    natDegree_le_of_degree_le (hv.le.trans (degree_le_of_natDegree_le hb))
  exact ⟨b,le_max_left _ _,u,⟨hb,fun i => (le_max_left _ _).trans (hi i)⟩,
    v,⟨hvb,fun i => (le_max_right _ _).trans (hi i)⟩,hu,hv,hdv,he⟩

/-- One can use an iterate of doubling. Only boundedness of backwards
orbits is needed, and only above a fixed threshold. -/
def Growth (p : K[X]) : Prop :=
  ∃ (n : ℕ) (a : ℝ), 0 < n ∧ ∀ b ≥ a, ∀ x : Jac p, (2^n : ℕ) • x ∈ bounded p b →
    x ∈ bounded p b

theorem torsion_of_growth (hp : Irreducible p) (hd : p.natDegree = 11) (hg : Growth p)
    (hs : ∀ x : Jac p, ∃ y, x = 2 • y) (x : Jac p) : Torsion x := by
  obtain ⟨n,a,hn,H⟩ := hg
  obtain ⟨b,hb,hx⟩ := mem_bounded hp hd x a
  have cover (m : ℕ) (y : Jac p) : ∃ z, y = (2^m : ℕ) • z := by
    induction m generalizing y with
    | zero => exact ⟨y,by simp⟩
    | succ m ih =>
      obtain ⟨t,ht⟩ := hs y
      obtain ⟨z,hz⟩ := ih t
      exact ⟨z,by rw [ht,hz,pow_succ',mul_smul]⟩
  have chain (m : ℕ) : ∃ y : bounded p b, x = ((2^n)^m : ℕ) • y.val := by
    induction m with
    | zero => exact ⟨⟨x,hx⟩,by simp⟩
    | succ m ih =>
      obtain ⟨y,hy⟩ := ih
      obtain ⟨z,hz⟩ := cover n y
      exact ⟨⟨z,H b hb z (hz ▸ y.prop)⟩,by rw [pow_succ,mul_smul,← hz];exact hy⟩
  choose y hy using chain
  let : Finite (bounded p b) := finite_bounded p b
  obtain ⟨i,j,hij,he⟩ := Finite.exists_ne_map_eq_of_infinite y
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm he.symm (by omega)
  have ht := hy i
  rw [he] at ht
  have hpos : 1 < (2^n : ℕ) := one_lt_pow₀ (by decide) hn.ne'
  refine ⟨(2^n : ℕ)^(j-i)-1, Nat.sub_pos_of_lt (one_lt_pow₀ hpos (by omega)), ?_⟩
  apply add_right_cancel (b := (1:ℕ) • x)
  rw [← add_smul,Nat.sub_add_cancel (one_le_pow₀ hpos.le),zero_add,one_smul]
  calc
    (2^n : ℕ)^(j-i) • x = (2^n : ℕ)^(j-i) • ((2^n : ℕ)^i • (y j).val) := congrArg _ ht
    _ = x := by rw [← mul_smul,← pow_add,Nat.sub_add_cancel hlt.le,← hy]

end F711.D0
end
