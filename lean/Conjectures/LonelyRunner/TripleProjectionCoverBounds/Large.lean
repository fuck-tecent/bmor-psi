import Conjectures.LonelyRunner.TripleProjectionCoverBounds.Eight

open Set MeasureTheory
namespace TripleCover
noncomputable section

def Cyclic : Prop :=
  ∀ (k : ℕ) (L x : ℝ) (b : Fin k → ℤ), Function.Injective b →
    3 ≤ k → 0 < x → x < L → L < 1 / 2 → 0 < (k : ℝ) * x - ((k : ℝ) * L - 1) →
    volume.real {t ∈ Ioo (0:ℝ) 1 | ∀ y : ℝ, ∃ i, distZ (y + (b i : ℝ) * t) ≤ L / 2} ≤
      (Nat.choose k 2 : ℝ) * x ^ 2 / ((k : ℝ) * x - ((k : ℝ) * L - 1))

variable {p : ℕ} {u : ℤ} {a : Idx → ℤ} {c : Idx → ℕ}
    {k : ℕ}

theorem cyclic_apply (H : Cyclic)
    (hinj : Function.Injective (fun i => (speed p u a c i).natAbs))
    (hs : (triples c).card = k) (hk : 3 ≤ k) (L x : ℝ) (hx : 0 < x) (hxl : x < L)
    (hL : L < 1/2) (hpos : 0 < (k : ℝ) * x - ((k : ℝ) * L - 1))
    (h : ∀ t ∈ badSet p u a c, ∀ y : ℝ, ∃ i ∈ triples c, distZ (y + a i * t) ≤ L/2) :
    volume.real (badSet p u a c) ≤
      (Nat.choose k 2 : ℝ) * x ^ 2 / ((k:ℝ) * x - ((k:ℝ) * L - 1)) := by
  classical
  let e : Fin k ≃ ↥(triples c) :=
    (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using hs)).symm
  let b : Fin k → ℤ := fun i => a (e i).val
  have inj : Function.Injective b := by
    intro i j hij
    apply e.injective
    apply Subtype.ext
    apply hinj
    change a (e i).val = a (e j).val at hij
    simp only [speed,in_triples.mp (e i).property,in_triples.mp (e j).property,hij]
  let U := {t ∈ Ioo (0:ℝ) 1 | ∀ y : ℝ, ∃ i, distZ (y + (b i : ℝ) * t) ≤ L/2}
  have inc : badSet p u a c ⊆ U := by
    intro t ht
    refine ⟨ht.1,?_⟩
    intro y
    obtain ⟨i,hi,hiy⟩ := h t ht y
    refine ⟨e.symm ⟨i,hi⟩,?_⟩
    simpa only [b,Equiv.apply_symm_apply] using hiy
  have hfin : volume U ≠ ⊤ :=
    measure_ne_top_of_subset (show U ⊆ Ioo (0:ℝ) 1 from fun _ ht => ht.1)
      (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  exact (measureReal_mono inc hfin).trans (H k L x b inj hk hx hxl hL hpos)

theorem ten (H : Cyclic) (hinj : Function.Injective (fun i => (speed p u a c i).natAbs))
    (hc : ∀ i, 1 ≤ c i ∧ c i ≤ 3) (hS : Spread (badSet p u a c) a c)
    (hs : (triples c).card = 10) :
    volume.real (badSet p u a c) ≤ 27/200 := by
  refine (cyclic_apply H hinj hs (by decide) (43/400) (3/200)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_).trans ?_
  · intro t ht y
    obtain ⟨_,d,_,hd,hb⟩ := hS t ht
    obtain ⟨i,hi,hi'⟩ := projected hc hb (by omega) y
    exact ⟨i,hi,((near_iff _ _).mp hi').le.trans (by linarith)⟩
  · norm_num [show Nat.choose 10 2 = 45 by decide]

theorem eleven (H : Cyclic) (hinj : Function.Injective (fun i => (speed p u a c i).natAbs))
    (hp : p.Prime) (hp' : 400 < p) (hu : ¬(p:ℤ) ∣ u)
    (hs : (triples c).card = 11) :
    volume.real (badSet p u a c) ≤ 51/220 := by
  have ht : triples c = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simp [hs,Idx]
  have h3 (i : Idx) : c i = 3 := in_triples.mp (by rw [ht]; simp)
  have hu' : ¬ (p:ℤ) ∣ 3*u := by
    intro h
    rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h with h' | h'
    · have h0 : p ∣ 3 := by exact_mod_cast h'
      have h1 := Nat.le_of_dvd (by decide : 0 < 3) h0
      omega
    · exact hu h'
  have hp0 : (400:ℝ) < p := by exact_mod_cast hp'
  refine (cyclic_apply H hinj hs (by decide) (41/400) (51/2200)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_).trans ?_
  · intro t ht' y
    let k := round ((p:ℝ)*y - ((3*u:ℤ):ℝ)*t)
    obtain ⟨l,z,hz⟩ := representative p (3*u) k hp hu'
    obtain ⟨i,hi⟩ := ht'.2 l
    refine ⟨i,in_triples.mpr (h3 i),?_⟩
    have hr : distZ (((p:ℤ)*a i+(1:ℕ)*(3*u) : ℤ) * (t + (l.val:ℝ)) / (p:ℝ)) ≤ 1/20 := by
      simpa [speed,h3] using hi
    have h := expand p (3*u) (a i) 1 t y l k z (by linarith) (by decide)
      (abs_sub_round _) hz hr ((41/400)/2) (by
        push_cast
        have h0 : (1:ℝ)/(2*p) < 1/800 := by
          rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
          linarith
        linarith)
    simpa only [Nat.cast_one,one_mul] using ((near_iff _ _).mp h).le
  · norm_num [show Nat.choose 11 2 = 55 by decide]

end
end TripleCover
