import Conjectures.LonelyRunner.TripleProjectionCoverBounds.Volume

open Set
namespace TripleCover
noncomputable section

def width (c : ℕ) := (1:ℝ)/20+c/800

def speed (p : ℕ) (u : ℤ) (a : Idx → ℤ) (c : Idx → ℕ) (i : Idx) : ℤ :=
  p * a i + c i * u

def badSet (p : ℕ) (u : ℤ) (a : Idx → ℤ) (c : Idx → ℕ) : Set ℝ :=
  {t ∈ Ioo (0:ℝ) 1 | ∀ l : Fin p, ∃ i,
    distZ ((speed p u a c i : ℝ) * (t + (l.val : ℝ)) / (p : ℝ)) ≤ 1/20}

def triples (c : Idx → ℕ) : Finset Idx :=
  Finset.univ.filter fun i => c i = 3

@[simp] theorem in_triples {i : Idx} {c : Idx → ℕ} : i ∈ triples c ↔ c i = 3 := by
  simp [triples]

theorem representative (p : ℕ) (u k : ℤ) (hp : p.Prime) (hu : ¬ (p:ℤ) ∣ u) :
    ∃ l : Fin p, ∃ z : ℤ, u * (l.val:ℤ) = k + p * z := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  have h : (u : ZMod p) ≠ 0 := by
    intro h0
    have e := (ZMod.intCast_eq_intCast_iff u 0 p).mp (by simpa using h0)
    exact hu (by simpa using e.dvd)
  let x : ZMod p := (k : ZMod p) / u
  have eq : (k:ZMod p) = ((u * (x.val:ℤ) : ℤ):ZMod p) := by
    rw [Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val]
    exact (mul_div_cancel₀ _ h).symm
  obtain ⟨z,hz⟩ := ((ZMod.intCast_eq_intCast_iff _ _ _).mp eq).dvd
  exact ⟨⟨x.val,x.val_lt⟩,z,by dsimp; linarith⟩

theorem expand (p : ℕ) (u a : ℤ) (c : ℕ) (t x : ℝ) (l : Fin p)
    (k z : ℤ) (hp : 0 < (p:ℝ)) (hc : 0 < c)
    (hk : |(p:ℝ)*x-u*t-k| ≤ 1/2) (hl : u * (l.val:ℤ) = k + p*z)
    (hr : distZ (((p:ℤ)*a+c*u : ℤ) * (t + (l.val:ℝ)) / (p:ℝ)) ≤ 1/20)
    (d : ℝ) (hd : 1/20 + (c:ℝ)/(2*p) < d) :
    near ((c:ℝ)*x+a*t) d := by
  let v : ℝ := (((p:ℤ)*a+c*u : ℤ) * (t + (l.val:ℝ)) / (p:ℝ))
  have h1 : |v - (round v:ℤ)| ≤ 1/20 := by rw [round_small]; exact hr
  have hl' : (u:ℝ) * l.val = k + (p:ℝ)*z := by exact_mod_cast hl
  refine ⟨round v - (a * l.val + c*z), ?_⟩
  have he : (c:ℝ)*x+a*t-((round v - (a * l.val + c*z):ℤ):ℝ) =
      (v - (round v:ℤ)) + (c:ℝ)/p*((p:ℝ)*x-u*t-k) := by
    conv_rhs => lhs; lhs; unfold v
    push_cast
    field_simp
    linear_combination - (c : ℝ) * hl'
  rw [he]
  refine (abs_add_le _ _).trans_lt ?_
  rw [abs_mul,abs_of_pos (show (0:ℝ)<(c:ℝ)/p by positivity)]
  have h2 := mul_le_mul_of_nonneg_left hk (show 0 ≤ (c:ℝ)/p by positivity)
  linarith [show (c:ℝ)/p*(1/2)=c/(2*(p:ℝ)) by ring]

def Broad (a : Idx → ℤ) (c : Idx → ℕ) (t d : ℝ) : Prop :=
  ∀ x : ℝ, ∃ i, near ((c i:ℝ)*x+a i*t) (if c i = 3 then d else width (c i))

theorem broaden {p : ℕ} {u : ℤ} {a : Idx → ℤ} {c : Idx → ℕ} {t : ℝ}
    (hp : p.Prime) (hp' : 400 < p) (hu : ¬ (p:ℤ) ∣ u)
    (hc : ∀ i, 1 ≤ c i ∧ c i ≤ 3) (ht : t ∈ badSet p u a c) :
    ∃ d : ℝ, 0 < d ∧ d < 43/800 ∧ Broad a c t d := by
  have h0 : (400:ℝ) < p := by exact_mod_cast hp'
  have hp0 : 0 < (p:ℝ) := by linarith
  have hsmall (j : ℕ) (hj : 0 < j) : 1/20 + (j:ℝ)/(2*p) < width j := by
    unfold width
    rw [add_lt_add_iff_left,div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [(show 0 < (j:ℝ) by positivity)]
  have h3 : (1:ℝ)/20+3/(2*p) < 43/800 := by
    have hr := hsmall 3 (by decide)
    norm_num [width] at hr
    exact hr
  obtain ⟨d,hd,hd'⟩ := exists_between h3
  refine ⟨d,lt_trans (by positivity) hd,hd',?_⟩
  intro x
  let k := round ((p:ℝ)*x-u*t)
  obtain ⟨l,z,hz⟩ := representative p u k hp hu
  obtain ⟨i,hi⟩ := ht.2 l
  refine ⟨i,expand p u (a i) (c i) t x l k z hp0 (hc i).1 (abs_sub_round _) hz hi _ ?_⟩
  split
  · rename_i h
    rw [h]
    push_cast
    exact hd
  · exact hsmall _ (hc i).1

end
end TripleCover
