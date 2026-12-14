import Mathlib

open Filter
open scoped Classical
noncomputable section
namespace FiniteLevel.Generic

/- A single exceptional element of the domain controls all branches of a
   finite calculation. No infinitude assumption on the evaluation family. -/
variable {ι : Type*} {R : Type} [CommRing R] [IsDomain R]
  {K : ι → Type} [∀ i, Field (K i)] (e : ∀ i, R →+* K i)

def locus : Filter ι where
  sets := {s | ∃ z : R, z ≠ 0 ∧ ∀ i, e i z ≠ 0 → i ∈ s}
  univ_sets := ⟨1,one_ne_zero,fun _ _ => Set.mem_univ _⟩
  sets_of_superset := by
    rintro s t ⟨z,hz,h⟩ ht
    exact ⟨z,hz,fun i hi => ht (h i hi)⟩
  inter_sets := by
    rintro s t ⟨z,hz,h⟩ ⟨w,hw,k⟩
    refine ⟨z*w,mul_ne_zero hz hw,fun i hi => ?_⟩
    rw [map_mul,mul_ne_zero_iff] at hi
    exact ⟨h i hi.1,k i hi.2⟩

lemma avoids {z : R} (hz : z ≠ 0) : ∀ᶠ i in locus e, e i z ≠ 0 :=
  ⟨z,hz,fun _ h => h⟩

def Stable (b : ι → Prop) : Prop := (∀ᶠ i in locus e, b i) ∨ ∀ᶠ i in locus e, ¬ b i

def Reg (x : ∀ i, K i) : Prop :=
  ∃ a b : R, ∀ᶠ i in locus e, e i b ≠ 0 ∧ x i = e i a / e i b

variable {e} {x y : ∀ i, K i} {b c : ι → Prop}

lemma Reg.ring (a : R) : Reg e (fun i => e i a) :=
  ⟨a,1,Eventually.of_forall fun _ => by simp⟩

lemma Reg.int (a : ℤ) : Reg e (fun _ => a) := by
  simpa only [map_intCast] using (Reg.ring (e := e) (a : R))

lemma Reg.nat (a : ℕ) : Reg e (fun _ => a) := by
  simpa only [map_natCast] using (Reg.ring (e := e) (a : R))

lemma Reg.zero : Reg e (fun _ => 0) := by
  simpa only [map_zero] using (Reg.ring (e := e) 0)

lemma Reg.two : Reg e (fun _ => 2) := by
  simpa only [map_ofNat] using (Reg.ring (e := e) 2)

lemma Reg.three : Reg e (fun _ => 3) := by
  simpa only [map_ofNat] using (Reg.ring (e := e) 3)

lemma Reg.add (hx : Reg e x) (hy : Reg e y) : Reg e (fun i => x i + y i) := by
  obtain ⟨a,b,h⟩ := hx
  obtain ⟨c,d,k⟩ := hy
  refine ⟨a*d+b*c,b*d,?_⟩
  filter_upwards [h,k] with i hi ki
  simp only [map_add,map_mul,hi.2,ki.2]
  exact ⟨mul_ne_zero hi.1 ki.1, div_add_div _ _ hi.1 ki.1⟩

lemma Reg.mul (hx : Reg e x) (hy : Reg e y) : Reg e (fun i => x i * y i) := by
  obtain ⟨a,b,h⟩ := hx
  obtain ⟨c,d,k⟩ := hy
  refine ⟨a*c,b*d,?_⟩
  filter_upwards [h,k] with i hi ki
  simp only [map_mul,hi.2,ki.2]
  exact ⟨mul_ne_zero hi.1 ki.1, div_mul_div_comm ..⟩

lemma Reg.neg (hx : Reg e x) : Reg e (fun i => - x i) := by
  obtain ⟨a,b,h⟩ := hx
  refine ⟨-a,b,?_⟩
  filter_upwards [h] with i hi
  rw [map_neg,hi.2,neg_div]
  exact ⟨hi.1,rfl⟩

lemma Reg.sub (hx : Reg e x) (hy : Reg e y) : Reg e (fun i => x i - y i) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

lemma Reg.pow (hx : Reg e x) (n : ℕ) : Reg e (fun i => x i ^ n) := by
  obtain ⟨a,b,h⟩ := hx
  refine ⟨a^n,b^n,?_⟩
  filter_upwards [h] with i hi
  simpa only [map_pow,hi.2,div_pow] using And.intro (pow_ne_zero n hi.1)
    (rfl : (e i a)^n / (e i b)^n = _)

lemma Reg.inv (hx : Reg e x) : Reg e (fun i => (x i)⁻¹) := by
  obtain ⟨a,b,h⟩ := hx
  by_cases ha : a = 0
  · refine ⟨0,1,?_⟩
    filter_upwards [h] with i hi
    simp [hi.2,ha]
  refine ⟨b,a,?_⟩
  filter_upwards [h,avoids e ha] with i hi hai
  rw [hi.2,inv_div]
  exact ⟨hai,rfl⟩

lemma Reg.div (hx : Reg e x) (hy : Reg e y) : Reg e (fun i => x i / y i) := by
  simpa only [div_eq_mul_inv] using hx.mul hy.inv

lemma Stable.congr (h : Stable e b) (k : ∀ i, b i ↔ c i) : Stable e c :=
  (funext fun i => propext (k i)) ▸ h

lemma Stable.const (p : Prop) : Stable e (fun _ => p) :=
  (em p).imp (fun h => Eventually.of_forall fun _ => h) (fun h => Eventually.of_forall fun _ => h)

lemma Stable.eq (hx : Reg e x) (hy : Reg e y) : Stable e (fun i => x i = y i) := by
  obtain ⟨a,b,h⟩ := hx.sub hy
  by_cases ha : a = 0
  · left
    filter_upwards [h] with i hi
    exact sub_eq_zero.mp (by simpa [ha] using hi.2)
  right
  filter_upwards [h,avoids e ha] with i hi hai
  exact sub_ne_zero.mp (hi.2.symm ▸ div_ne_zero hai hi.1)

lemma Stable.neg (h : Stable e b) : Stable e (fun i => ¬ b i) :=
  h.symm.imp id fun k => k.mono fun _ hi => not_not.mpr hi

lemma Stable.and (h : Stable e b) (k : Stable e c) : Stable e (fun i => b i ∧ c i) := by
  rcases h with h | h
  · rcases k with k | k
    · exact Or.inl (h.and k)
    · exact Or.inr (k.mono fun _ hi t => hi t.2)
  exact Or.inr (h.mono fun _ hi t => hi t.1)

lemma Stable.or (h : Stable e b) (k : Stable e c) : Stable e (fun i => b i ∨ c i) :=
  (h.neg.and k.neg).neg.congr (fun _ => by tauto)

lemma Stable.cond [∀ i, Decidable (b i)] (h : Stable e b)
    (hx : Reg e x) (hy : Reg e y) : Reg e (fun i => if b i then x i else y i) := by
  rcases h with h | h
  · obtain ⟨a,d,hd⟩ := hx
    refine ⟨a,d,?_⟩
    filter_upwards [h,hd] with i hi hdi
    rwa [ite_eq_left hi]
  obtain ⟨a,d,hd⟩ := hy
  refine ⟨a,d,?_⟩
  filter_upwards [h,hd] with i hi hdi
  rwa [ite_eq_right hi]

lemma Reg.branch {z w : ∀ i, K i} [∀ i, Decidable (x i = y i)] (hx : Reg e x) (hy : Reg e y)
    (hz : Reg e z) (hw : Reg e w) : Reg e (fun i => if x i = y i then z i else w i) :=
  (Stable.eq hx hy).cond hz hw

end FiniteLevel.Generic
end
