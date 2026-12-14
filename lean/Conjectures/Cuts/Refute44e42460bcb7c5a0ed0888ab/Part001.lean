import Mathlib

/- Vendored from the open-math-agents registry (Apache-2.0): github.com/lefttosolve2/open-math-agents
   file proofs/Erdos713.erdos_713.parts.i.lean, PR 266490 by jsk1004ha (head 894b82023a149da3f5fe50ded2ecc17828eb83ea,
   merged into main as 349cb6593b810f34beb1ed69f1a1ff8c1073db11 on 2026-12-12). Mathematics: Wang and Zhao,
   A Turan number with no asymptotic leading coefficient, hexagonmath 2612.00389; Janzer and Sudakov, Forum Math Sigma 12 (2024).
   Changes: comments removed, the final wrapper over the upstream statement removed, a few identifiers renamed for the
   static guard, split into parts. -/

section

open SimpleGraph Finset
open scoped Classical
namespace Long713

open Filter

set_option maxRecDepth 100000 in
def Statement : Prop :=
    ∀ (q : ℕ) (G : SimpleGraph (Fin q)), G.IsBipartite → 2 ≤ G.edgeFinset.card →
      ∃ α c : ℝ, α ∈ Set.Ico 1 2 ∧ 0 < c ∧
        Asymptotics.IsEquivalent atTop
          (fun n : ℕ => (extremalNumber n G : ℝ))
          (fun n : ℕ => c * (n : ℝ) ^ α)

set_option maxRecDepth 100000 in
def point (j : Fin 2) (i : ℕ) : Fin 1793 :=
  ⟨256 * j.val + i % 256, by omega⟩

set_option maxRecDepth 100000 in
def label (j : Fin 2) (i : ℕ) : Fin 1793 :=
  ⟨512 + i % 256 + (if i % 256 = 255 then j.val else 0), by split <;> omega⟩

set_option maxRecDepth 100000 in
def wit (j : Fin 2) (i : Fin 256) (k : Fin 2) : Fin 1793 :=
  ⟨769 + 512 * j.val + 2 * i.val + k.val, by omega⟩

set_option maxRecDepth 100000 in
def InTriple (j : Fin 2) (i : Fin 256) (v : Fin 1793) : Prop :=
  v = point j i.val ∨ v = point j (i.val + 1) ∨ v = label j i.val

set_option maxRecDepth 100000 in
def H : SimpleGraph (Fin 1793) :=
  fromRel fun v w => ∃ j i k, InTriple j i v ∧ w = wit j i k

set_option maxRecDepth 100000 in
lemma point_lt (j : Fin 2) (i : ℕ) : (point j i).val < 512 := by
  simp only [point]
  omega

set_option maxRecDepth 100000 in
lemma point_ne_label (j : Fin 2) (i m : ℕ) : point j i ≠ label j m := by
  intro he
  have h := point_lt j i
  rw [he] at h
  simp only [label] at h
  omega

set_option maxRecDepth 100000 in
lemma consecutive_ne (j : Fin 2) (i : Fin 256) :
    point j i.val ≠ point j (i.val + 1) := by
  intro he
  have h := congrArg Fin.val he
  simp only [point, Nat.mod_eq_of_lt i.isLt] at h
  omega

set_option maxRecDepth 100000 in
lemma triple_lt {j : Fin 2} {i : Fin 256} {v : Fin 1793} (h : InTriple j i v) :
    v.val < 769 := by
  rcases h with rfl | rfl | rfl
  · exact lt_trans (point_lt _ _) (by decide)
  · exact lt_trans (point_lt _ _) (by decide)
  · simp only [label]
    split <;> omega

set_option maxRecDepth 100000 in
lemma wit_ge (j : Fin 2) (i : Fin 256) (k : Fin 2) : ¬(wit j i k).val < 769 := by
  simp only [wit]
  omega

set_option maxRecDepth 100000 in
lemma incident {v : Fin 1793} (j : Fin 2) (i : Fin 256) (k : Fin 2) (h : InTriple j i v) :
    H.Adj v (wit j i k) := by
  refine (fromRel_adj _ _ _).mpr ⟨?_, Or.inl ⟨j, i, k, h, rfl⟩⟩
  rintro rfl
  exact wit_ge j i k (triple_lt h)

set_option maxRecDepth 100000 in
lemma bipartite : H.IsBipartite := by
  refine ⟨Coloring.mk (fun v => if v.val < 769 then 0 else 1) ?_⟩
  intro v w hw
  rcases ((fromRel_adj _ _ _).mp hw).2 with
    ⟨j,i,k,h,rfl⟩ | ⟨j,i,k,h,rfl⟩ <;> simp [triple_lt h, wit_ge]

set_option maxRecDepth 100000 in
lemma two_edges : 2 ≤ H.edgeFinset.card := by
  have h : ({s(0,769), s(0,770)} : Finset (Sym2 (Fin 1793))) ⊆ H.edgeFinset := by
    intro e he
    rw [mem_edgeFinset]
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl
    · exact incident (v := 0) 0 0 0 (Or.inl rfl)
    · exact incident (v := 0) 0 0 1 (Or.inl rfl)
  have hn : (s(0,769) : Sym2 (Fin 1793)) ≠ s(0,770) := by simp
  simpa [hn] using card_le_card h

set_option maxRecDepth 100000 in
lemma forced_equal {A : Type*} [AddCommGroup A] (x y p q : ℕ → A) (r : ℕ)
    (hx : ∀ i, i ≤ 2*r+1 → x i + x (i+1) + p i = 0)
    (hy : ∀ i, i ≤ 2*r+1 → y i + y (i+1) + q i = 0)
    (hp : ∀ i, i < 2*r+1 → p i = q i)
    (cx : x (2*r+2) = x 0) (cy : y (2*r+2) = y 0) :
    p (2*r+1) = q (2*r+1) := by
  have alt (i : ℕ) (hi : i < 2*r+1) : x (i+1) - y (i+1) = -(x i - y i) := by
    have a := hx i hi.le
    have b := hy i hi.le
    rw [hp i hi] at a
    apply sub_eq_zero.mp
    calc
      _ = (x i + x (i+1) + q i) - (y i + y (i+1) + q i) := by abel
      _ = 0 := by rw [a, b, sub_self]
  have ev (s : ℕ) (hs : s ≤ r) : x (2*s) - y (2*s) = x 0 - y 0 := by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [Nat.mul_succ, show 2*s+2 = 2*s+1+1 by omega, alt (2*s+1) (by omega),
        alt (2*s) (by omega), neg_neg]
      exact ih (by omega)
  have odd := alt (2*r) (by omega)
  rw [ev r le_rfl] at odd
  have a := hx (2*r+1) le_rfl
  have b := hy (2*r+1) le_rfl
  change x (2*r+1) + x (2*r+2) + p (2*r+1) = 0 at a
  change y (2*r+1) + y (2*r+2) + q (2*r+1) = 0 at b
  rw [cx] at a
  rw [cy] at b
  apply sub_eq_zero.mp
  calc
    _ = (x (2*r+1) + x 0 + p (2*r+1)) - (y (2*r+1) + y 0 + q (2*r+1)) -
        ((x (2*r+1) - y (2*r+1)) + (x 0 - y 0)) := by abel
    _ = 0 := by rw [a, b, odd]; abel

set_option maxRecDepth 100000 in
lemma free_of_zero_sum {V A : Type*} [AddCommGroup A] (G : SimpleGraph V)
    (L : V → A) (inj : Function.Injective L)
    (h : ∀ x y z u v : V, x ≠ y → y ≠ z → x ≠ z → u ≠ v →
      G.Adj x u → G.Adj y u → G.Adj z u → G.Adj x v → G.Adj y v → G.Adj z v →
      L x + L y + L z = 0) : H.Free G := by
  rintro ⟨g⟩
  let X := fun j i => L (g (point j i))
  let Z := fun j i => L (g (label j i))
  have E (j : Fin 2) (i : ℕ) (hi : i ≤ 2*127+1) :
      X j i + X j (i+1) + Z j i = 0 := by
    let m : Fin 256 := ⟨i, by omega⟩
    have hw : wit j m 0 ≠ wit j m 1 := by simp [wit]
    have ha (k : Fin 2) : H.Adj (point j i) (wit j m k) := incident j m k (Or.inl rfl)
    have hb (k : Fin 2) : H.Adj (point j (i+1)) (wit j m k) :=
      incident j m k (Or.inr (Or.inl rfl))
    have hc (k : Fin 2) : H.Adj (label j i) (wit j m k) :=
      incident j m k (Or.inr (Or.inr rfl))
    exact h _ _ _ (g (wit j m 0)) (g (wit j m 1))
      (g.injective.ne (consecutive_ne j m)) (g.injective.ne (point_ne_label j (i+1) i))
      (g.injective.ne (point_ne_label j i i)) (g.injective.ne hw)
      (g.toHom.map_rel' (ha 0)) (g.toHom.map_rel' (hb 0)) (g.toHom.map_rel' (hc 0))
      (g.toHom.map_rel' (ha 1)) (g.toHom.map_rel' (hb 1)) (g.toHom.map_rel' (hc 1))
  have hp (i : ℕ) (hi : i < 2*127+1) : Z 0 i = Z 1 i := by
    have he : label 0 i = label 1 i := by
      simp [label, Nat.mod_eq_of_lt (show i < 256 by omega), show i ≠ 255 by omega]
    simp only [Z, he]
  have he := forced_equal (X 0) (X 1) (Z 0) (Z 1) 127 (E 0) (E 1) hp rfl rfl
  exact (show label 0 255 ≠ label 1 255 by decide) (g.injective (inj he))

section Field
variable (K : Type) [Field K] [CharP K 3]

set_option maxRecDepth 100000 in
def psi : K →+ K where
  toFun x := x ^ 3 - x
  map_zero' := by simp
  map_add' x y := by rw [add_pow_char]; abel

variable {K}

set_option maxRecDepth 100000 in
lemma ker_psi {x : K} : psi K x = 0 ↔ x = 0 ∨ x = 1 ∨ x = -1 := by
  change x ^ 3 - x = 0 ↔ _
  rw [show x ^ 3 - x = x * ((x - 1) * (x + 1)) by ring]
  simp [mul_eq_zero, sub_eq_zero, eq_neg_iff_add_eq_zero]

set_option maxRecDepth 100000 in
lemma pair_inverse {x y : K} (hx : psi K x = 0) (hy : psi K y = 0)
    (nx : x ≠ 0) (ny : y ≠ 0) (ne : x ≠ y) : x + y = 0 := by
  rcases (ker_psi.mp hx).resolve_left nx with rfl | rfl <;>
    rcases (ker_psi.mp hy).resolve_left ny with rfl | rfl <;> simp_all

set_option maxRecDepth 100000 in
abbrev Pt (K : Type) [Field K] [CharP K 3] := K × (psi K).range

set_option maxRecDepth 100000 in
def incidence (x u : Pt K) : Prop := x.2.val + u.2.val = psi K (x.1 * u.1)

set_option maxRecDepth 100000 in
def P (K : Type) [Field K] [CharP K 3] : SimpleGraph (Pt K) := fromRel incidence

set_option maxRecDepth 100000 in
lemma incid {x u : Pt K} (h : (P K).Adj x u) : incidence x u := by
  rcases ((fromRel_adj _ _ _).mp h).2 with a | a
  · exact a
  · unfold incidence at *
    rwa [add_comm, mul_comm]

set_option maxRecDepth 100000 in
lemma fst_ne {x y u : Pt K} (hne : x ≠ y) (a : incidence x u) (b : incidence y u) :
    x.1 ≠ y.1 := by
  intro e
  unfold incidence at a b
  rw [e] at a
  exact hne (Prod.ext e (Subtype.ext (add_right_cancel (a.trans b.symm))))

set_option maxRecDepth 100000 in
lemma cross {x y u v : Pt K} (a : incidence x u) (b : incidence y u)
    (c : incidence x v) (d : incidence y v) :
    psi K ((y.1 - x.1) * (u.1 - v.1)) = 0 := by
  unfold incidence at *
  rw [mul_sub, sub_mul, sub_mul, map_sub, map_sub, map_sub, ← a, ← b, ← c, ← d]
  abel

set_option maxRecDepth 100000 in
lemma field_free : H.Free (P K) := by
  apply free_of_zero_sum (P K) (fun x : Pt K => (x.1,x.2.val))
  · intro x y h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    exact Prod.ext h₁ (Subtype.ext h₂)
  intro x y z u v hxy hyz hxz huv a b c d e f
  have aux := fst_ne hxy (incid a) (incid b)
  have auz := fst_ne hxz (incid a) (incid c)
  have ayz := fst_ne hyz (incid b) (incid c)
  have auv := fst_ne huv (incid a.symm) (incid d.symm)
  have nv := sub_ne_zero.mpr auv
  have h := pair_inverse (cross (incid a) (incid b) (incid d) (incid e))
    (cross (incid a) (incid c) (incid d) (incid f))
    (mul_ne_zero (sub_ne_zero.mpr aux.symm) nv) (mul_ne_zero (sub_ne_zero.mpr auz.symm) nv)
    (fun he => ayz (sub_left_injective (mul_right_cancel₀ nv he)))
  rw [← add_mul] at h
  have h' := (mul_eq_zero.mp h).resolve_right nv
  have h3 : (3 : K) = 0 := by simpa using CharP.cast_eq_zero K 3
  have hs : x.1 + y.1 + z.1 = 0 := by linear_combination h' + x.1 * h3
  apply Prod.ext
  · exact hs
  · change x.2.val + y.2.val + z.2.val = 0
    have ht : psi K ((x.1+y.1+z.1)*u.1) = 0 := by rw [hs, zero_mul, map_zero]
    rw [add_mul, add_mul, map_add, map_add, ← incid a, ← incid b, ← incid c] at ht
    linear_combination ht - u.2.val * h3

variable (K)

set_option maxRecDepth 100000 in
lemma ker_card : Nat.card (psi K).ker = 3 := by
  have h : ((psi K).ker : Set K) = ↑({0,1,-1} : Finset K) := by
    ext x
    simp [ker_psi]
  have : Fact (2 < 3) := ⟨by decide⟩
  have hn : (1 : K) ≠ -1 := (CharP.neg_one_ne_one K 3).symm
  change Nat.card ↥((psi K).ker : Set K) = 3
  rw [h, Nat.card_eq_fintype_card]
  simp [hn]

variable [Fintype K]

set_option maxRecDepth 100000 in
lemma pt_card : Fintype.card (Pt K) * 3 = (Fintype.card K)^2 := by
  have e := (psi K).ker.card_eq_card_quotient_mul_card_addSubgroup
  rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivRange (psi K)).toEquiv,
    ker_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at e
  rw [Fintype.card_prod, mul_assoc, ← e, pow_two]

set_option maxRecDepth 100000 in
lemma d_lower (x : Pt K) : Fintype.card K - 1 ≤ (P K).degree x := by
  let f : K → Pt K := fun b =>
    (b, (⟨psi K (x.1*b), AddMonoidHom.mem_range.mpr ⟨x.1*b,rfl⟩⟩ : (psi K).range) - x.2)
  have hinj : Function.Injective f := fun _ _ h => congrArg Prod.fst h
  have hs : (univ.erase x.1).image f ⊆ (P K).neighborFinset x := by
    intro y hy
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    rw [mem_neighborFinset, P, fromRel_adj]
    refine ⟨fun he => (mem_erase.mp hb).1 (congrArg Prod.fst he.symm), Or.inl ?_⟩
    change x.2.val + (psi K (x.1*b) - x.2.val) = psi K (x.1*b)
    abel
  rw [← card_neighborFinset_eq_degree]
  simpa [card_image_of_injective _ hinj, card_erase_of_mem] using card_le_card hs

set_option maxRecDepth 100000 in
lemma size_lower : Fintype.card (Pt K) * (Fintype.card K - 1) ≤
    2 * extremalNumber (Fintype.card (Pt K)) H := by
  calc
    _ = ∑ _x : Pt K, (Fintype.card K - 1) := by simp
    _ ≤ ∑ x : Pt K, (P K).degree x := sum_le_sum fun x _ => d_lower K x
    _ = 2 * (P K).edgeFinset.card := (P K).sum_degrees_eq_twice_card_edges
    _ ≤ _ := Nat.mul_le_mul_left _ (card_edgeFinset_le_extremalNumber field_free)

end Field

set_option maxRecDepth 100000 in
theorem odd_power_lower (j : ℕ) :
    3^(2*j+1) * (3^(j+1) - 1) ≤ 2 * extremalNumber (3^(2*j+1)) H := by
  let K := GaloisField 3 (j+1)
  let _ : Fintype K := Fintype.ofFinite K
  have hk : Fintype.card K = 3^(j+1) := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 3 (j+1) (by omega)
  have hp : Fintype.card (Pt K) = 3^(2*j+1) := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < 3 by decide)
    rw [pt_card, hk, ← pow_mul, ← pow_succ, show (j+1)*2 = 2*j+1+1 by omega]
  simpa only [hk, hp] using size_lower K

open Filter Topology Asymptotics

set_option maxRecDepth 100000 in
noncomputable def density (n : ℕ) : ℝ := (extremalNumber n H : ℝ) / ((n : ℝ) * Real.sqrt n)

set_option maxRecDepth 100000 in
lemma odd_density (j : ℕ) :
    Real.sqrt 3 / 2 - 1 / (2 * Real.sqrt ((3 : ℝ)^(2*j+1))) ≤ density (3^(2*j+1)) := by
  have a : (3 : ℝ)^(2*j+1) * (3^(j+1) - 1) ≤
      2 * (extremalNumber (3^(2*j+1)) H : ℝ) := by
    have h : (1 : ℕ) ≤ 3^(j+1) := Nat.one_le_pow _ _ (by decide)
    exact_mod_cast odd_power_lower j
  have b : Real.sqrt 3 * Real.sqrt ((3 : ℝ)^(2*j+1)) = (3:ℝ)^(j+1) := by
    rw [← Real.sqrt_mul (by norm_num), ← pow_succ',
      show 2*j+1+1 = (j+1)*2 by omega, pow_mul, Real.sqrt_sq (by positivity)]
  unfold density
  rw [Nat.cast_pow, Nat.cast_ofNat]
  apply (le_div_iff₀ (by positivity)).mpr
  have hs : 0 < Real.sqrt ((3:ℝ)^(2*j+1)) := by positivity
  calc
    _ = (3 : ℝ)^(2*j+1) * ((Real.sqrt 3 * Real.sqrt ((3:ℝ)^(2*j+1))) - 1) / 2 := by
      field_simp
    _ ≤ _ := by rw [b]; linarith

set_option maxRecDepth 100000 in
lemma infinitely_often_large {b : ℝ} (hb : b < Real.sqrt 3 / 2) :
    ∃ᶠ n in atTop, b < density n := by
  have f : Tendsto (fun j : ℕ => 2*j+1) atTop atTop :=
    tendsto_atTop_mono (fun j => by change j ≤ 2*j+1; omega) tendsto_id
  have t : Tendsto (fun j : ℕ => (3:ℝ)^(2*j+1)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 3)).comp f
  have ts := (tendsto_rpow_atTop (show (0:ℝ) < 1/2 by norm_num)).comp t
  have tp : Tendsto (fun j : ℕ => 2 * Real.sqrt ((3:ℝ)^(2*j+1))) atTop atTop := by
    simp only [Real.sqrt_eq_rpow]
    exact ts.const_mul_atTop (by norm_num)
  have tl : Tendsto (fun j : ℕ => Real.sqrt 3 / 2 - 1 / (2 * Real.sqrt ((3:ℝ)^(2*j+1))))
      atTop (𝓝 (Real.sqrt 3 / 2)) := by
    simpa [one_div] using (tendsto_const_nhds (x := Real.sqrt 3 / 2)).sub tp.inv_tendsto_atTop
  have tn : Tendsto (fun j : ℕ => (3:ℕ)^(2*j+1)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 3)).comp f
  apply frequently_atTop.mpr
  intro m
  obtain ⟨j,hj,hm⟩ := ((tl.eventually (lt_mem_nhds hb)).and
    (tn.eventually (eventually_ge_atTop m))).exists
  exact ⟨_,hm,lt_of_lt_of_le hj (odd_density j)⟩

set_option maxRecDepth 100000 in
lemma power_law_floor {α c : ℝ} (hc : 0 < c)
    (ht : IsEquivalent atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ α)) :
    ∀ b < Real.sqrt 3 / 2, ∀ᶠ n in atTop, b < density n := by
  obtain ⟨φ,hφ,he⟩ := ht.exists_eq_mul
  have hf : ∀ᶠ n : ℕ in atTop, density n = φ n * (c * (n:ℝ) ^ (α - 3/2)) := by
    filter_upwards [he, eventually_gt_atTop 0] with n hn hn0
    change (extremalNumber n H : ℝ) = φ n * (c * (n:ℝ)^α) at hn
    unfold density
    have hpos : 0 < (n:ℝ) := by exact_mod_cast hn0
    rw [hn, Real.rpow_sub hpos, show (3:ℝ)/2 = 1 + 1/2 by norm_num,
      Real.rpow_add hpos, Real.rpow_one, Real.sqrt_eq_rpow]
    ring
  intro b hb
  rcases lt_trichotomy α (3/2) with ha|ha|ha
  · have ht0 : Tendsto (fun n : ℕ => (n:ℝ) ^ (α - 3/2)) atTop (𝓝 0) := by
      rw [← neg_sub]
      exact (tendsto_rpow_neg_atTop (sub_pos.mpr ha)).comp tendsto_natCast_atTop_atTop
    have td : Tendsto density atTop (𝓝 0) := by
      apply (tendsto_congr' hf).mpr
      simpa using hφ.mul (ht0.const_mul c)
    have hp : 0 < Real.sqrt 3 / 4 := by positivity
    have hh := infinitely_often_large (show Real.sqrt 3 / 4 < Real.sqrt 3 / 2 by linarith)
    obtain ⟨n,h₁,h₂⟩ := (hh.and_eventually (td.eventually (gt_mem_nhds hp))).exists
    exact False.elim (lt_asymm h₁ h₂)
  · subst α
    have td : Tendsto density atTop (𝓝 c) := by
      apply (tendsto_congr' hf).mpr
      simpa using hφ.mul_const c
    have hbc : b < c := by
      by_contra! h
      obtain ⟨m,hm,hm'⟩ := exists_between hb
      obtain ⟨n,h₁,h₂⟩ := ((infinitely_often_large hm').and_eventually
        (td.eventually (gt_mem_nhds (h.trans_lt hm)))).exists
      exact lt_asymm h₁ h₂
    exact td.eventually (lt_mem_nhds hbc)
  · have ht' : Tendsto (fun n : ℕ => c * (n:ℝ) ^ (α - 3/2)) atTop atTop :=
      ((tendsto_rpow_atTop (sub_pos.mpr ha)).comp tendsto_natCast_atTop_atTop).const_mul_atTop hc
    filter_upwards [hf, hφ.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1)),
      ht'.eventually (eventually_gt_atTop (max (2*b) 0))] with n hn hφ' hx
    rw [hn]
    change 1/2 < φ n at hφ'
    have ⟨hx₁,hx₂⟩ := max_lt_iff.mp hx
    exact lt_of_lt_of_le (by linarith : b < 1/2 * (c * (n:ℝ) ^ (α - 3/2)))
      (mul_le_mul_of_nonneg_right hφ'.le hx₂.le)

set_option maxRecDepth 100000 in
theorem disproof_of_gap (gap : ∃ b < Real.sqrt 3 / 2, ∃ᶠ n in atTop, density n ≤ b) :
    ¬ Statement := by
  rintro h
  obtain ⟨α,c,_,hc,ht⟩ := h 1793 H bipartite two_edges
  obtain ⟨b,hb,hfreq⟩ := gap
  obtain ⟨n,h₁,h₂⟩ := (hfreq.and_eventually (power_law_floor hc ht b hb)).exists
  exact (not_lt_of_ge h₁) h₂

end Long713

open Matrix
namespace Long713

variable {ι : Type*} [Fintype ι]

set_option maxRecDepth 100000 in
lemma frobenius_nonneg (M : Matrix ι ι ℝ) : 0 ≤ trace (Mᵀ * M) := by
  simp only [trace, diag_apply, Matrix.mul_apply, transpose_apply]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

variable [DecidableEq ι]

set_option maxRecDepth 100000 in
lemma trace_inner (A X : Matrix ι ι ℝ) (hA : Aᵀ = A) (hX : Xᵀ = X)
    {k u v : ℕ} (hu : u ≤ k) (hv : v ≤ k) :
    trace ((A^u * X * A^(k-u))ᵀ * (A^v * X * A^(k-v))) =
      trace (X * A^(u+v) * X * A^(k+k-(u+v))) := by
  rw [transpose_mul, transpose_mul, transpose_pow, transpose_pow, hA, hX]
  rw [Matrix.mul_assoc (A^(k-u)), trace_mul_comm (A^(k-u))]
  rw [show k+k-(u+v) = (k-v)+(k-u) by omega, pow_add, pow_add]
  simp only [Matrix.mul_assoc]

set_option maxRecDepth 100000 in
lemma trace_midpoint (A X : Matrix ι ι ℝ) (hA : Aᵀ = A) (hX : Xᵀ = X)
    {k u v : ℕ} (hu : u ≤ k) (hv : v ≤ k) :
    2 * trace (X * A^(u+v) * X * A^(k+k-(u+v))) ≤
      trace (X * A^(u+u) * X * A^(k+k-(u+u))) +
      trace (X * A^(v+v) * X * A^(k+k-(v+v))) := by
  have h := frobenius_nonneg (A^u * X * A^(k-u) - A^v * X * A^(k-v))
  simp only [transpose_sub, Matrix.sub_mul, Matrix.mul_sub, trace_sub] at h
  rw [trace_inner A X hA hX hu hu, trace_inner A X hA hX hu hv,
    trace_inner A X hA hX hv hu, trace_inner A X hA hX hv hv,
    Nat.add_comm v u] at h
  linarith

set_option maxRecDepth 100000 in
theorem trace_interpolation (A X : Matrix ι ι ℝ) (hA : Aᵀ = A) (hX : Xᵀ = X)
    {m b j : ℕ} (hm : Even m) (hb : Even b) (h₁ : b ≤ j) (h₂ : j ≤ m-b) :
    trace (X * A^j * X * A^(m-j)) ≤ trace (X * A^b * X * A^(m-b)) := by
  obtain ⟨k, rfl⟩ := hm
  obtain ⟨r, rfl⟩ := hb
  let f (i : ℕ) := trace (X * A^i * X * A^(k+k-i))
  let S := Finset.Icc (r+r) (k+k-(r+r))
  have hj : j ∈ S := Finset.mem_Icc.mpr ⟨h₁, h₂⟩
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image S f ⟨j, hj⟩
  obtain ⟨hl, hr⟩ := Finset.mem_Icc.mp ha
  have mid (u v : ℕ) (hu : u ≤ k) (hv : v ≤ k) :
      2 * f (u+v) ≤ f (u+u) + f (v+v) :=
    trace_midpoint A X hA hX hu hv
  apply le_trans (hmax j hj)
  change f a ≤ f (r+r)
  by_cases h : a ≤ k
  · have ht := mid r (a-r) (by omega) (by omega)
    rw [show r+(a-r) = a by omega] at ht
    have hm := hmax ((a-r)+(a-r)) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    linarith
  · have he : f ((k-r)+(k-r)) = f (r+r) := by
      unfold f
      rw [show k+k-((k-r)+(k-r)) = r+r by omega,
        show (k-r)+(k-r) = k+k-(r+r) by omega]
      simpa only [Matrix.mul_assoc] using trace_mul_comm (X * A^(k+k-(r+r))) (X * A^(r+r))
    have ht := mid (k-r) (a-(k-r)) (by omega) (by omega)
    rw [show (k-r)+(a-(k-r)) = a by omega, he] at ht
    have hm := hmax ((a-(k-r))+(a-(k-r))) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    linarith

end Long713

namespace Long713

open Filter

set_option maxRecDepth 100000 in
def NearOrderRigidity : Prop :=
  ∀ n : ℕ → ℕ, Tendsto n atTop atTop →
    (∀ k : ℕ, Real.sqrt 3 / 2 - 1 / ((k : ℝ) + 1) ≤ density (n k)) →
      ∀ᶠ k in atTop, ∃ j : ℕ,
        n k ≤ 2 * 3^(2*j+1) ∧ 3^(2*j+1) ≤ 2 * n k

set_option maxRecDepth 100000 in
lemma even_odd_separated (k j : ℕ) :
    ¬ ((3:ℕ)^(2*k) ≤ 2 * 3^(2*j+1) ∧ 3^(2*j+1) ≤ 2 * 3^(2*k)) := by
  rintro ⟨ha,hb⟩
  by_cases h : k ≤ j
  · have hc := Nat.pow_le_pow_right (by decide : 0 < (3:ℕ))
      (show 2*k+1 ≤ 2*j+1 by omega)
    rw [pow_succ (3:ℕ) (2*k)] at hc
    have hp : 0 < (3:ℕ)^(2*k) := by positivity
    omega
  · have hc := Nat.pow_le_pow_right (by decide : 0 < (3:ℕ))
      (show 2*j+1+1 ≤ 2*k by omega)
    rw [pow_succ (3:ℕ) (2*j+1)] at hc
    have hp : 0 < (3:ℕ)^(2*j+1) := by positivity
    omega

set_option maxRecDepth 100000 in
lemma even_orders_tend : Tendsto (fun k : ℕ => (3:ℕ)^(2*k)) atTop atTop := by
  have t : Tendsto (fun k : ℕ => 2*k) atTop atTop :=
    tendsto_atTop_mono (fun k => by change k ≤ 2*k; omega) tendsto_id
  exact (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 3)).comp t

set_option maxRecDepth 100000 in
theorem even_gap_of_rigidity (rigid : NearOrderRigidity) :
    ∃ b < Real.sqrt 3 / 2, ∀ᶠ k : ℕ in atTop, density (3^(2*k)) ≤ b := by
  by_contra hgap
  have hs (k : ℕ) : ∃ m : ℕ, k ≤ m ∧
      Real.sqrt 3 / 2 - 1 / ((k:ℝ)+1) ≤ density (3^(2*m)) := by
    by_contra! h
    apply hgap
    refine ⟨Real.sqrt 3 / 2 - 1 / ((k:ℝ)+1), sub_lt_self _ (by positivity), ?_⟩
    exact eventually_atTop.mpr ⟨k, fun m hm => (h m hm).le⟩
  choose m hm hd using hs
  have tm : Tendsto m atTop atTop := tendsto_atTop_mono hm tendsto_id
  have near := rigid (fun k => 3^(2*m k)) (even_orders_tend.comp tm) hd
  obtain ⟨k, j, hj⟩ := near.exists
  exact even_odd_separated (m k) j hj

set_option maxRecDepth 100000 in
theorem disproof_of_rigidity (rigid : NearOrderRigidity) : ¬ Statement := by
  obtain ⟨b, hb, he⟩ := even_gap_of_rigidity rigid
  apply disproof_of_gap
  refine ⟨b, hb, frequently_atTop.mpr ?_⟩
  intro m
  obtain ⟨k, hk, hm⟩ := (he.and (even_orders_tend.eventually (eventually_ge_atTop m))).exists
  exact ⟨_, hm, hk⟩

end Long713

namespace Long713

open Filter

set_option maxRecDepth 100000 in
def OrderException {A : Type*} [AddCommGroup A] (g : A) (xy : A × A) : Prop :=
  (2 : ℕ) • (xy.2 - xy.1) ≠ 0 ∧ (3 : ℕ) • xy.2 ≠ g

set_option maxRecDepth 100000 in
private lemma two_shifts {A : Type*} [AddCommGroup A] {k : ℕ} {a : A}
    (ha : k • a ≠ 0) (x c : A) :
    ∃ i : Bool, k • (x + if i then a else 0) ≠ c := by
  by_cases h : k • x = c
  · refine ⟨true, ?_⟩
    simp [smul_add, h, ha]
  · exact ⟨false, by simpa using h⟩

set_option maxRecDepth 100000 in
lemma exponent_of_few_exceptions {A : Type*} [AddCommGroup A] [Finite A] (g : A)
    (h : 4 * Nat.card {xy : A × A // OrderException g xy} < Nat.card A ^ 2) :
    (∀ x : A, (2 : ℕ) • x = 0) ∨ ∀ x : A, (3 : ℕ) • x = 0 := by
  by_contra! h'
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := h'
  let S := {xy : A × A // OrderException g xy}
  let f : S × (Bool × Bool) → A × A := fun z =>
    let s := if z.2.1 then a else 0
    let t := if z.2.2 then b else 0
    (z.1.val.1 + s - t, z.1.val.2 - t)
  have hs : Function.Surjective f := by
    rintro ⟨x, y⟩
    obtain ⟨i, hi⟩ := two_shifts ha (y - x) 0
    obtain ⟨j, hj⟩ := two_shifts hb y g
    let s := if i then a else 0
    let t := if j then b else 0
    have bad : OrderException g (x - s + t, y + t) := by
      refine ⟨?_, hj⟩
      change (2 : ℕ) • (y + t - (x - s + t)) ≠ 0
      rw [show y + t - (x - s + t) = y - x + s by abel]
      exact hi
    refine ⟨(⟨_, bad⟩, i, j), ?_⟩
    change (x - s + t + s - t, y + t - t) = (x, y)
    congr 1 <;> abel
  have hc := Nat.card_le_card_of_surjective f hs
  rw [Nat.card_prod, Nat.card_prod, Nat.card_prod, show Nat.card Bool = 2 from
    by simp, ← pow_two, show (2 : ℕ) * 2 = 4 from rfl, mul_comm (Nat.card S)] at hc
  exact (not_lt_of_ge hc) h

set_option maxRecDepth 100000 in
lemma order_prime_power {A : Type*} [AddCommGroup A] [Finite A] {p : ℕ}
    (hp : Nat.Prime p) (h : ∀ x : A, p • x = 0) : ∃ k : ℕ, Nat.card A = p ^ k := by
  have hd : Nat.card A ∣ p ^ Nat.card A := by
    apply (Nat.dvd_pow_self_iff Nat.card_pos.ne' hp.ne_zero).mpr
    intro q hq
    obtain ⟨hpr, hdiv, _⟩ := Nat.mem_primeFactors.mp hq
    obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' q (hp := ⟨hpr⟩) hdiv
    exact Nat.mem_primeFactors.mpr ⟨hpr, hx ▸ addOrderOf_dvd_iff_nsmul_eq_zero.mpr
      (h x), hp.ne_zero⟩
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp hd
  exact ⟨k, hk⟩

set_option maxRecDepth 100000 in
lemma order_ratio {p k j : ℕ} (hp : 2 ≤ p) (hp' : p ≤ 3)
    (low : 5 * p^k < 2 * (p^j)^2) (high : 2 * (p^j)^2 < 7 * p^k) :
    p = 3 ∧ ∃ i : ℕ, k = 2*i+1 := by
  rw [← pow_mul] at low high
  have lo : k < j*2 := by
    apply (Nat.pow_lt_pow_iff_right (show 1 < p by omega)).mp
    omega
  have hi : j*2 < k+2 := by
    apply (Nat.pow_lt_pow_iff_right (show 1 < p by omega)).mp
    have hs := Nat.mul_le_mul_left (p^k) (show 4 ≤ p^2 from Nat.pow_le_pow_left hp 2)
    rw [pow_add]
    omega
  have hk : j*2 = k+1 := by omega
  rw [hk, pow_succ] at low
  have ne : p ≠ 2 := by
    rintro rfl
    omega
  exact ⟨by omega, j-1, by omega⟩

set_option maxRecDepth 100000 in
theorem odd_group_order {A : Type*} [AddCommGroup A] [Finite A]
    (J : AddSubgroup A) (g : A)
    (low : 5 * Nat.card A < 2 * Nat.card J ^ 2)
    (high : 2 * Nat.card J ^ 2 < 7 * Nat.card A)
    (few : 4 * Nat.card {xy : A × A // OrderException g xy} < Nat.card A ^ 2) :
    ∃ i : ℕ, Nat.card A = 3^(2*i+1) := by
  have aux {p : ℕ} (hp : Nat.Prime p) (hp' : p ≤ 3) (h : ∀ x : A, p • x = 0) :
      ∃ i : ℕ, Nat.card A = 3^(2*i+1) := by
    have hJ (x : J) : p • x = 0 := by
      apply Subtype.ext
      rw [J.coe_nsmul]
      exact h x
    obtain ⟨k, hk⟩ := order_prime_power hp h
    obtain ⟨j, hj⟩ := order_prime_power hp hJ
    rw [hk, hj] at low high
    obtain ⟨hp3, i, hi⟩ := order_ratio hp.two_le hp' low high
    exact ⟨i, by rw [hk, hp3, hi]⟩
  rcases exponent_of_few_exceptions g few with h | h
  · exact aux Nat.prime_two (by decide) h
  · exact aux Nat.prime_three le_rfl h

set_option maxRecDepth 100000 in
def GroupCertificate (n : ℕ) : Prop :=
  ∃ (A : Type) (_ : AddCommGroup A) (_ : Finite A) (J : AddSubgroup A) (g : A),
    Nat.card A ≤ 2 * n ∧ n ≤ 2 * Nat.card A ∧
    5 * Nat.card A < 2 * Nat.card J ^ 2 ∧ 2 * Nat.card J ^ 2 < 7 * Nat.card A ∧
    4 * Nat.card {xy : A × A // OrderException g xy} < Nat.card A ^ 2

set_option maxRecDepth 100000 in
theorem odd_order_of_certificate {n : ℕ} (cert : GroupCertificate n) :
    ∃ j : ℕ, n ≤ 2 * 3^(2*j+1) ∧ 3^(2*j+1) ≤ 2 * n := by
  obtain ⟨A, inst, fin, J, g, hu, hl, low, high, few⟩ := cert
  obtain ⟨j, hj⟩ := odd_group_order J g low high few
  exact ⟨j, hj ▸ hl, hj ▸ hu⟩

set_option maxRecDepth 100000 in
def NearOrderCertificates : Prop :=
  ∀ n : ℕ → ℕ, Tendsto n atTop atTop →
    (∀ k : ℕ, Real.sqrt 3 / 2 - 1 / ((k : ℝ) + 1) ≤ density (n k)) →
      ∀ᶠ k in atTop, GroupCertificate (n k)

set_option maxRecDepth 100000 in
theorem rigidity_of_certificates (certs : NearOrderCertificates) : NearOrderRigidity := by
  intro n hn hd
  filter_upwards [certs n hn hd] with k hk
  exact odd_order_of_certificate hk

set_option maxRecDepth 100000 in
theorem disproof_of_certificates (certs : NearOrderCertificates) : ¬ Statement :=
  disproof_of_rigidity (rigidity_of_certificates certs)

end Long713

end

section

open SimpleGraph Finset Filter Topology Asymptotics
open scoped Classical
noncomputable section
namespace Long713.Trim

variable {n : ℕ}

set_option maxRecDepth 100000 in
lemma add_edge_bound (G : SimpleGraph (Fin n)) (x y : Fin n) (d : ℕ)
    (hg : ∀ v, G.degree v ≤ d) (hx : G.degree x < d) (hy : G.degree y < d) :
    ∀ v, (G ⊔ edge x y).degree v ≤ d := by
  intro v
  rw [← card_neighborFinset_eq_degree]
  by_cases h : v = x ∨ v = y
  · rcases h with rfl | rfl
    · have t : (G ⊔ edge v y).neighborFinset v ⊆ insert y (G.neighborFinset v) := by
        intro w hw
        simp only [mem_neighborFinset,sup_adj,edge_adj,mem_insert] at *
        grind
      have c := (card_le_card t).trans (card_insert_le _ _)
      rw [card_neighborFinset_eq_degree] at c
      exact c.trans hx
    · have t : (G ⊔ edge x v).neighborFinset v ⊆ insert x (G.neighborFinset v) := by
        intro w hw
        simp only [mem_neighborFinset,sup_adj,edge_adj,mem_insert] at *
        grind
      have c := (card_le_card t).trans (card_insert_le _ _)
      rw [card_neighborFinset_eq_degree] at c
      exact c.trans hy
  · have t : (G ⊔ edge x y).neighborFinset v ⊆ G.neighborFinset v := by
      intro w hw
      simp only [mem_neighborFinset,sup_adj,edge_adj] at *
      grind
    exact (card_le_card t).trans ((G.card_neighborFinset_eq_degree v).le.trans (hg v))

set_option maxRecDepth 100000 in
lemma saturated_subgraph (G : SimpleGraph (Fin n)) (d : ℕ) :
    ∃ F : SimpleGraph (Fin n), F ≤ G ∧ (∀ v, F.degree v ≤ d) ∧
      ∀ x y, G.Adj x y → ¬ F.Adj x y → d ≤ F.degree x ∨ d ≤ F.degree y := by
  let p := fun F : SimpleGraph (Fin n) => F ≤ G ∧ ∀ v, F.degree v ≤ d
  have hp : ∃ F, p F := ⟨⊥,bot_le,by simp⟩
  obtain ⟨F,dec,hF⟩ := (exists_isExtremal_iff_exists p).mpr hp
  obtain ⟨hle,hdeg⟩ := hF.prop
  refine ⟨F,hle,hdeg,?_⟩
  intro x y hxy hne
  by_contra! ht
  have h' : p (F ⊔ edge x y) := ⟨sup_le hle ((edge_le_iff _).mpr (Or.inr hxy)),
    by convert! add_edge_bound F x y d hdeg ht.1 ht.2⟩
  exact (lt_sup_edge F x y hxy.ne hne).ne ((hF.le_iff_eq h').mp le_sup_left)

set_option maxRecDepth 100000 in
lemma cover_sets (k : ℕ) (hk : 0 < k) (Z : Finset (Fin n)) (hz : Z.card ≤ n/k+1)
    (hn : 2*(n/k+1) ≤ n) :
    ∃ T : Fin k → Finset (Fin n),
      (∀ i, Z ⊆ T i ∧ #(T i) = 2*(n/k+1)) ∧ ∀ v, ∃ i, v ∈ T i := by
  let B : Fin k → Finset (Fin n) := fun i : Fin k => {v : Fin n | v.val % k = i.val}
  have hb (i : Fin k) : (B i).card ≤ n/k+1 := by
    have bound (v : Fin n) : v.val / k < n/k+1 :=
      Nat.lt_succ_of_le (Nat.div_le_div_right v.isLt.le)
    let f := fun v : Fin n => (⟨v.val / k,bound v⟩ : Fin (n/k+1))
    have inj : Set.InjOn f ↑(B i) := by
      intro a ha b hb he
      have eq : a.val/k = b.val/k := congrArg Fin.val he
      have ea := (mem_filter.mp ha).2
      have eb := (mem_filter.mp hb).2
      have c := Nat.mod_add_div a.val k
      rw [ea,eq] at c
      have c' := Nat.mod_add_div b.val k
      rw [eb] at c'
      exact Fin.ext (c.symm.trans c')
    simpa using card_le_card_of_injOn (s := B i) (t := univ) f
      (fun _ _ => mem_univ _) inj
  have ex (i : Fin k) : ∃ t : Finset (Fin n), Z ∪ B i ⊆ t ∧ t.card = 2*(n/k+1) := by
    apply exists_superset_card_eq
    · exact (card_union_le _ _).trans (by have := hb i; omega)
    · simpa using hn
  choose T hT hT' using ex
  refine ⟨T,fun i => ⟨subset_union_left.trans (hT i), hT' i⟩,?_⟩
  intro v
  refine ⟨⟨v.val % k, Nat.mod_lt _ hk⟩, hT _ (mem_union_right _ ?_)⟩
  exact mem_filter.mpr ⟨mem_univ _,rfl⟩

set_option maxRecDepth 100000 in
def slice (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
  (G.induce (T : Set (Fin n))).edgeFinset.image (Sym2.map Subtype.val)

set_option maxRecDepth 100000 in
lemma slice_mem {G : SimpleGraph (Fin n)} {T : Finset (Fin n)} {x y : Fin n}
    (he : G.Adj x y) (hx : x ∈ T) (hy : y ∈ T) : s(x,y) ∈ slice G T := by
  apply mem_image.mpr
  refine ⟨s((⟨x,hx⟩ : (T : Set (Fin n))), (⟨y,hy⟩ : (T : Set (Fin n)))), ?_, rfl⟩
  rw [mem_edgeFinset,mem_edgeSet,induce_adj]
  exact he

set_option maxRecDepth 100000 in
lemma slice_bound (G : SimpleGraph (Fin n)) (hG : H.Free G) (T : Finset (Fin n)) :
    (slice G T).card ≤ extremalNumber T.card H := by
  have h : H.Free (G.induce (T : Set (Fin n))) :=
    fun hc => hG (hc.trans ⟨Copy.induce G _⟩)
  have hc := card_edgeFinset_le_extremalNumber h
  rw [show Fintype.card (T : Set (Fin n)) = T.card from Fintype.card_coe T] at hc
  exact card_image_le.trans hc

set_option maxRecDepth 100000 in
lemma edge_cover (G F : SimpleGraph (Fin n)) (hG : H.Free G)
    (k d : ℕ) (hk : 0 < k) (hn : 2*(n/k+1) ≤ n)
    (hs : ∀ x y, G.Adj x y → ¬ F.Adj x y → d ≤ F.degree x ∨ d ≤ F.degree y)
    (hz : #{v | d ≤ F.degree v} ≤ n/k+1) :
    G.edgeFinset.card ≤ F.edgeFinset.card + k * extremalNumber (2*(n/k+1)) H := by
  obtain ⟨T,ht,hc⟩ := cover_sets k hk _ hz hn
  have he : G.edgeFinset ⊆ F.edgeFinset ∪ univ.biUnion (fun i => slice G (T i)) := by
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      rw [mem_union,mem_edgeFinset,mem_edgeSet,mem_edgeFinset,mem_edgeSet]
      intro hxy
      by_cases hf : F.Adj x y
      · exact Or.inl hf
      right
      apply mem_biUnion.mpr
      rcases hs x y hxy hf with hx | hy
      · obtain ⟨i,hi⟩ := hc y
        exact ⟨i,mem_univ _,slice_mem hxy ((ht i).1 (mem_filter.mpr ⟨mem_univ _,hx⟩)) hi⟩
      · obtain ⟨i,hi⟩ := hc x
        exact ⟨i,mem_univ _,slice_mem hxy hi ((ht i).1 (mem_filter.mpr ⟨mem_univ _,hy⟩))⟩
  refine (card_le_card he).trans ((card_union_le _ _).trans (Nat.add_le_add le_rfl
    (card_biUnion_le.trans ?_)))
  have h (i : Fin k) : (slice G (T i)).card ≤ extremalNumber (2*(n/k+1)) H := by
    rw [← (ht i).2]
    exact slice_bound _ hG _
  simpa using sum_le_sum (s := univ) fun i _ => h i

set_option maxRecDepth 100000 in
lemma few_saturated (F : SimpleGraph (Fin n)) (k : ℕ) (hk : 0 < k)
    (h : (∑ v, F.degree v) < 2*n*(n.sqrt+1)) :
    #{v | 2*k*(n.sqrt+1) ≤ F.degree v} ≤ n/k+1 := by
  let d := 2*k*(n.sqrt+1)
  let Z : Finset (Fin n) := {v | d ≤ F.degree v}
  have t : Z.card * d ≤ ∑ v, F.degree v := by
    calc
      _ = ∑ _v ∈ Z, d := by simp
      _ ≤ ∑ v ∈ Z, F.degree v := sum_le_sum fun _ hv => (mem_filter.mp hv).2
      _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
  have b : Z.card*k ≤ n := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 2*(n.sqrt+1) by omega)
    rw [show Z.card*k*(2*(n.sqrt+1)) = Z.card*d by unfold d; ring,
      show n*(2*(n.sqrt+1)) = 2*n*(n.sqrt+1) by ring]
    exact t.trans h.le
  exact ((Nat.le_div_iff_mul_le hk).mpr b).trans (Nat.le_succ _)

set_option maxRecDepth 100000 in
lemma enough {m : ℕ} (hm : 2*n*(n.sqrt+1) ≤ m) :
    (3*10^90-1)*n^3 ≤ 10^90*m^2 := by
  have hs : n ≤ (n.sqrt+1)^2 := (Nat.lt_succ_sqrt n).le.trans (sq _).ge
  calc
    _ ≤ 10^90 * (2*n)^2 * n := by
      rw [show 10^90 * (2*n)^2 * n = (4*10^90)*n^3 by ring]
      apply Nat.mul_le_mul_right
      omega
    _ ≤ 10^90 * (2*n)^2 * (n.sqrt+1)^2 := Nat.mul_le_mul_left _ hs
    _ ≤ _ := by
      rw [mul_assoc,← mul_pow]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm _)

set_option maxRecDepth 100000 in
lemma after_loss {e f loss : ℕ}
    (he : (3*10^92-1)*n^3 ≤ 10^92*(2*e)^2)
    (hl : 10^92*loss ≤ e) (hf : e ≤ f + loss) :
    (3*10^90-1)*n^3 ≤ 10^90*(2*f)^2 := by
  have h : (10^92-1)*(2*e) ≤ 10^92*(2*f) := by omega
  have h' := Nat.pow_le_pow_left h 2
  rw [mul_pow,mul_pow (10^92)] at h'
  omega

set_option maxRecDepth 100000 in
theorem finite_trim (k : ℕ) (hk : 0 < k) (hn : 2*(n/k+1) ≤ n)
    (he : (3*10^92-1)*n^3 ≤ 10^92*(2*extremalNumber n H)^2)
    (hl : 10^92*(k*extremalNumber (2*(n/k+1)) H) ≤ extremalNumber n H) :
    ∃ G : SimpleGraph (Fin n), H.Free G ∧
      (∀ v, G.degree v ≤ 2*k*(n.sqrt+1)) ∧
      (3*10^90-1)*n^3 ≤ 10^90*(∑ v, G.degree v)^2 := by
  have hh : H ≠ ⊥ := by
    intro e
    have h := incident (v := point 0 0) 0 0 0 (Or.inl rfl)
    rw [e] at h
    exact h
  obtain ⟨G,dec,hG⟩ := exists_isExtremal_free (V := Fin n) hh
  obtain ⟨F,hF,hdeg,hs⟩ := saturated_subgraph G (2*k*(n.sqrt+1))
  have hg : H.Free G := hG.prop
  have free : H.Free F := fun hc => hg (hc.trans ⟨Copy.ofLE _ _ hF⟩)
  refine ⟨F,free,hdeg,?_⟩
  by_cases h : 2*n*(n.sqrt+1) ≤ ∑ v, F.degree v
  · exact enough h
  have ht := edge_cover G F hg k _ hk hn hs (few_saturated F k hk (not_le.mp h))
  have hc := card_edgeFinset_of_isExtremal_free hG
  rw [Fintype.card_fin] at hc
  rw [F.sum_degrees_eq_twice_card_edges]
  apply after_loss he hl
  rw [← hc]
  convert! ht

set_option maxRecDepth 100000 in
lemma exponent {α c : ℝ}
    (ht : IsEquivalent atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ α)) : 3/2 ≤ α := by
  by_contra! ha
  obtain ⟨φ,hφ,he⟩ := ht.exists_eq_mul
  have hf : ∀ᶠ n : ℕ in atTop, density n = φ n * (c * (n:ℝ) ^ (α - 3/2)) := by
    filter_upwards [he, eventually_gt_atTop 0] with n hn hn0
    change (extremalNumber n H : ℝ) = φ n * (c * (n:ℝ) ^ α) at hn
    unfold density
    have hpos : 0 < (n:ℝ) := by exact_mod_cast hn0
    rw [hn, Real.rpow_sub hpos, show (3:ℝ)/2 = 1 + 1/2 by norm_num,
      Real.rpow_add hpos, Real.rpow_one, Real.sqrt_eq_rpow]
    ring
  have ht0 : Tendsto (fun n : ℕ => (n:ℝ) ^ (α - 3/2)) atTop (𝓝 0) := by
    rw [← neg_sub]
    exact (tendsto_rpow_neg_atTop (sub_pos.mpr ha)).comp tendsto_natCast_atTop_atTop
  have td : Tendsto density atTop (𝓝 0) := by
    apply (tendsto_congr' hf).mpr
    simpa using hφ.mul (ht0.const_mul c)
  have hp : 0 < Real.sqrt 3 / 4 := by positivity
  obtain ⟨n,h₁,h₂⟩ := ((infinitely_often_large (show Real.sqrt 3 / 4 < Real.sqrt 3 / 2 by linarith)).and_eventually (td.eventually
    (gt_mem_nhds hp))).exists
  exact lt_asymm h₁ h₂

set_option maxRecDepth 100000 in
lemma density_large {α c : ℝ} (hc : 0 < c)
    (ht : IsEquivalent atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ α)) :
    ∀ᶠ n : ℕ in atTop, (3*10^92-1)*n^3 ≤ 10^92*(2*extremalNumber n H)^2 := by
  let B : ℝ := 10^92
  have hb : 0 < B := by unfold B; positivity
  have h₀ : 0 ≤ (3*B-1)/B := by unfold B; norm_num
  have h₁ : Real.sqrt ((3*B-1)/B) / 2 < Real.sqrt 3 / 2 :=
    div_lt_div_of_pos_right (Real.sqrt_lt_sqrt h₀
      ((div_lt_iff₀ hb).mpr (by linarith))) (by norm_num)
  filter_upwards [power_law_floor hc ht _ h₁, eventually_gt_atTop 0] with n hn hn'
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn'
  unfold density at hn
  have h₂ := (div_lt_div_iff₀ (by norm_num : (0:ℝ)<2)
    (by positivity : 0 < (n:ℝ) * Real.sqrt n)).mp hn
  rw [mul_comm _ (2:ℝ)] at h₂
  have h₃ := pow_le_pow_left₀ (by positivity) h₂.le 2
  rw [mul_pow, Real.sq_sqrt h₀, mul_pow, Real.sq_sqrt hn0.le,
      ← pow_succ, div_mul_eq_mul_div, div_le_iff₀ hb, mul_comm ((2 * (extremalNumber n H : ℝ))^2) B] at h₃
  unfold B at h₃
  rw [show (3:ℝ)*10^92-1 = ↑(3*10^92-1 : ℕ) by norm_num] at h₃
  exact_mod_cast h₃

set_option maxRecDepth 100000 in
lemma scaling {α : ℝ} (ha : 3/2 ≤ α) (L m n : ℕ) (hl : 1 ≤ L)
    (hm : m*L^2 ≤ n) : (m:ℝ)^α * (L:ℝ)^3 ≤ (n:ℝ)^α := by
  have hl' : (1:ℝ) ≤ L := by exact_mod_cast hl
  have hpow : (L:ℝ)^3 ≤ ((L:ℝ)^2)^α := by
    rw [← Real.rpow_natCast_mul, ← Real.rpow_natCast] <;> try positivity
    apply Real.rpow_le_rpow_of_exponent_le hl'
    push_cast
    linarith
  calc
    _ ≤ (m:ℝ)^α * ((L:ℝ)^2)^α := mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = ((m:ℝ)*L^2)^α := (Real.mul_rpow (by positivity) (by positivity)).symm
    _ ≤ _ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hm) (by linarith)

set_option maxRecDepth 100000 in
lemma loss_bound {α c : ℝ} (hc : 0 < c)
    (ht : IsEquivalent atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ α)) :
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ n : ℕ in atTop,
      2*(n/k+1) ≤ n ∧ 10^92*(k*extremalNumber (2*(n/k+1)) H) ≤ extremalNumber n H := by
  let L : ℕ := 10^94
  let k := 4*L^2
  have hl : 1 ≤ L := by unfold L; norm_num
  have hk : 0 < k := by unfold k L; positivity
  have hL : 4*10^92*k ≤ L^3 := by unfold k L; norm_num
  refine ⟨k,hk,?_⟩
  obtain ⟨φ,hφ,he⟩ := ht.exists_eq_mul
  obtain ⟨N,hN⟩ := eventually_atTop.mp (he.and ((hφ.eventually
    (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1))).and
    (hφ.eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2)))))
  filter_upwards [eventually_ge_atTop (N*k),eventually_ge_atTop k] with n hn hn'
  let m := 2*(n/k+1)
  have hmk : m*L^2 ≤ n := by
    have h₀ : 1 ≤ n/k := (Nat.le_div_iff_mul_le hk).mpr (by simpa using hn')
    calc
      _ ≤ (4*(n/k))*L^2 := Nat.mul_le_mul_right _ (by unfold m; omega)
      _ = k*(n/k) := by unfold k; ring
      _ ≤ _ := Nat.mul_div_le _ _
  have hmn : m ≤ n := (Nat.le_mul_of_pos_right _ (by have : 0 < L := hl; positivity)).trans hmk
  have hnm : N ≤ m := by
    have := (Nat.le_div_iff_mul_le hk).mpr hn
    unfold m
    omega
  refine ⟨hmn,?_⟩
  obtain ⟨hem,_,hum⟩ := hN m hnm
  obtain ⟨hen,hln,_⟩ := hN n (hnm.trans hmn)
  change (extremalNumber m H : ℝ) = φ m * (c * (m : ℝ)^α) at hem
  change (extremalNumber n H : ℝ) = φ n * (c * (n : ℝ)^α) at hen
  have hcmp : (10:ℝ)^92 * (k * (extremalNumber m H : ℝ)) ≤
      (extremalNumber n H : ℝ) := by
    rw [hem,hen]
    have hs : 4*(10:ℝ)^92*(k:ℝ) ≤ (L:ℝ)^3 := by exact_mod_cast hL
    calc
      _ ≤ (10:ℝ)^92 * (k * (2 * (c * (m : ℝ)^α))) := by gcongr
      _ = 1/2 * (c * ((m:ℝ)^α * (4*10^92*k))) := by ring
      _ ≤ 1/2 * (c * ((m:ℝ)^α * (L:ℝ)^3)) := by gcongr
      _ ≤ 1/2 * (c * (n:ℝ)^α) := by
        gcongr
        exact scaling (exponent ht) L m n hl hmk
      _ ≤ _ := by gcongr
  exact_mod_cast hcmp

end Long713.Trim

namespace Long713

set_option maxRecDepth 100000 in
theorem trimmed_of_power_law {α c : ℝ} (hc : 0 < c)
    (ht : IsEquivalent atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ α)) :
    ∃ C : ℕ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n),
      H.Free G ∧ (∀ v, G.degree v ≤ C*(n.sqrt+1)) ∧
      (3*10^90-1)*n^3 ≤ 10^90*(∑ v, G.degree v)^2 := by
  obtain ⟨k,hk,hk'⟩ := Trim.loss_bound hc ht
  refine ⟨2*k,by omega,?_⟩
  filter_upwards [Trim.density_large hc ht,hk'] with n he hl
  exact Trim.finite_trim k hk hl.1 he hl.2

end Long713

end
end

section

open SimpleGraph Finset
open scoped Classical
namespace Long713

set_option maxRecDepth 100000 in
lemma reassign_injection {ι V : Type*} [Fintype ι] [Fintype V]
    (f : ι → V) (hf : Function.Injective f) (S : Finset ι) (P : ι → V → Prop)
    [∀ i, DecidablePred (P i)]
    (many : ∀ i ∈ S, Fintype.card ι ≤ (univ.filter (P i)).card) :
    ∃ g : ι → V, Function.Injective g ∧
      (∀ i ∈ S, P i (g i)) ∧ ∀ i ∉ S, g i = f i := by
  induction S using Finset.induction_on with
  | empty => exact ⟨f, hf, by simp, fun _ _ => rfl⟩
  | @insert i S hi ih =>
    obtain ⟨g,hg,hgS,hgF⟩ := ih fun j hj => many j (mem_insert_of_mem hj)
    have small : ((univ.erase i).image g).card < (univ.filter (P i)).card := by
      refine lt_of_le_of_lt card_image_le (lt_of_lt_of_le ?_ (many i (mem_insert_self _ _)))
      exact card_erase_lt_of_mem (mem_univ i)
    obtain ⟨y,hy,hy'⟩ := exists_mem_notMem_of_card_lt_card small
    have ny (j : ι) (hj : j ≠ i) : g j ≠ y := by
      intro e
      exact hy' (mem_image.mpr ⟨j,mem_erase.mpr ⟨hj,mem_univ _⟩,e⟩)
    refine ⟨fun j => if j = i then y else g j, ?_, ?_, ?_⟩
    · intro a b hab
      by_cases ha : a = i <;> by_cases hb : b = i
      · exact ha.trans hb.symm
      · exact False.elim (ny b hb (by simpa only [if_pos ha,if_neg hb] using hab.symm))
      · exact False.elim (ny a ha (by simpa only [if_neg ha,if_pos hb] using hab))
      · exact hg (by simpa only [if_neg ha,if_neg hb] using hab)
    · intro j hj
      dsimp only
      split
      · subst j; exact (mem_filter.mp hy).2
      · exact hgS j ((mem_insert.mp hj).resolve_left (by assumption))
    · intro j hj
      simp only [mem_insert,not_or] at hj
      simp only [if_neg hj.1]
      exact hgF j hj.2

set_option maxRecDepth 100000 in
lemma witness_indices {j j' : Fin 2} {i i' : Fin 256} {k k' : Fin 2}
    (e : wit j i k = wit j' i' k') : j = j' ∧ i = i' ∧ k = k' := by
  have he := congrArg Fin.val e
  simp only [wit] at he
  omega

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

set_option maxRecDepth 100000 in
noncomputable def commonSet (A : Finset V) : Finset V :=
  univ.filter fun y => ∀ x ∈ A, G.Adj x y

set_option maxRecDepth 100000 in
noncomputable def badTriples (A : Finset V) : Finset (Finset V) :=
  (A.powersetCard 3).filter fun T => (commonSet G T).card < 1793

set_option maxRecDepth 100000 in
lemma copy_of_rich_triples (A : Finset V) (hA : A.card = 1793)
    (rich : ∀ T ∈ A.powersetCard 3, 1793 ≤ (commonSet G T).card) :
    Nonempty (H.Copy G) := by
  let e := (Finset.equivFinOfCardEq hA).symm
  let f : Fin 1793 → V := fun i => (e i).val
  have hf : Function.Injective f := Subtype.val_injective.comp e.injective
  have hmem (v : Fin 1793) : f v ∈ A := (e v).property
  let S := univ.filter fun v => ∃ j i k, v = wit j i k
  let P := fun (v : Fin 1793) (y : V) =>
    ∀ j i k, v = wit j i k → ∀ u, InTriple j i u → G.Adj (f u) y
  have many (v : Fin 1793) (hv : v ∈ S) :
      Fintype.card (Fin 1793) ≤ (univ.filter (P v)).card := by
    obtain ⟨j,i,k,rfl⟩ := (mem_filter.mp hv).2
    let T : Finset V := {f (point j i.val), f (point j (i.val+1)), f (label j i.val)}
    have ht : T ∈ A.powersetCard 3 := by
      refine mem_powersetCard.mpr ⟨?_,?_⟩
      · intro u hu
        simp only [T,mem_insert,mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> exact hmem _
      · simp [T,hf.eq_iff,consecutive_ne j i,point_ne_label]
    rw [Fintype.card_fin]
    refine le_trans (rich T ht) (card_le_card ?_)
    intro y hy
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro j' i' k' he u hu
    obtain ⟨rfl,rfl,rfl⟩ := witness_indices he
    apply (mem_filter.mp hy).2
    rcases hu with rfl | rfl | rfl <;> simp [T]
  obtain ⟨g,hg,hP,fix⟩ := reassign_injection f hf S P many
  have adj {v : Fin 1793} (j : Fin 2) (i : Fin 256) (k : Fin 2) (hv : InTriple j i v) :
      G.Adj (g v) (g (wit j i k)) := by
    have hn : v ∉ S := by
      intro h
      obtain ⟨j',i',k',rfl⟩ := (mem_filter.mp h).2
      exact wit_ge j' i' k' (triple_lt hv)
    rw [fix _ hn]
    exact hP _ (mem_filter.mpr ⟨mem_univ _,j,i,k,rfl⟩) j i k rfl v hv
  refine ⟨⟨⟨g,?_⟩,hg⟩⟩
  intro v w hvw
  rcases ((fromRel_adj _ _ _).mp hvw).2 with ⟨j,i,k,h,rfl⟩ | ⟨j,i,k,h,rfl⟩
  · exact adj j i k h
  · exact (adj j i k h).symm

set_option maxRecDepth 100000 in
theorem exists_bad_triple (hfree : H.Free G) (A : Finset V) (hA : A.card = 1793) :
    (badTriples G A).Nonempty := by
  by_contra h
  apply hfree
  apply copy_of_rich_triples G A hA
  intro T hT
  exact le_of_not_gt fun ht => h ⟨T,mem_filter.mpr ⟨hT,ht⟩⟩

set_option maxRecDepth 100000 in
theorem bad_triples_cover (hfree : H.Free G) (A : Finset V) (hA : 1793 ≤ A.card) :
    A.card.choose 3 ≤ (badTriples G A).card * Nat.choose 1793 3 := by
  let R := fun U T : Finset V => T ⊆ U
  have hit (U) (hU : U ∈ A.powersetCard 1793) :
      1 ≤ ((badTriples G A).bipartiteAbove R U).card := by
    obtain ⟨sub,cu⟩ := mem_powersetCard.mp hU
    obtain ⟨T,hT⟩ := exists_bad_triple G hfree U cu
    obtain ⟨ht,hb⟩ := mem_filter.mp hT
    exact card_pos.mpr ⟨T,(mem_bipartiteAbove R).mpr
      ⟨mem_filter.mpr ⟨powersetCard_mono sub ht,hb⟩,(mem_powersetCard.mp ht).1⟩⟩
  have cap (T) (hT : T ∈ badTriples G A) :
      ((A.powersetCard 1793).bipartiteBelow R T).card ≤
        (A.card - 3).choose (1793 - 3) := by
    obtain ⟨sub,ct⟩ := mem_powersetCard.mp (mem_filter.mp hT).1
    change ((A.powersetCard 1793).filter (T ⊆ ·)).card ≤ _
    rw [card_filter_powersetCard_subset T A 1793 sub (by omega),ct]
  have hc := card_mul_le_card_mul R hit cap
  rw [card_powersetCard,mul_one] at hc
  apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos (show 1793-3 ≤ A.card-3 by omega))
  rw [← Nat.choose_mul (show 3 ≤ 1793 by decide),mul_right_comm (badTriples G A).card]
  exact Nat.mul_le_mul_right _ hc

set_option maxRecDepth 100000 in
theorem sum_bad_inter (A : Finset V) :
    ∑ p : V, (badTriples G (A ∩ G.neighborFinset p)).card ≤
      A.card.choose 3 * 1792 := by
  let R := fun (p : V) (T : Finset V) => ∀ a ∈ T, G.Adj a p
  have row (p : V) :
      badTriples G (A ∩ G.neighborFinset p) = (badTriples G A).bipartiteAbove R p := by
    ext T
    rw [mem_bipartiteAbove, badTriples,badTriples,mem_filter,mem_filter,
      mem_powersetCard,mem_powersetCard]
    constructor
    · rintro ⟨⟨sub,ct⟩,hb⟩
      refine ⟨⟨⟨sub.trans inter_subset_left,ct⟩,hb⟩,?_⟩
      intro a ha
      exact ((G.mem_neighborFinset p a).mp (mem_inter.mp (sub ha)).2).symm
    · rintro ⟨⟨⟨sub,ct⟩,hb⟩,hR⟩
      exact ⟨⟨fun a ha => mem_inter.mpr ⟨sub ha,(G.mem_neighborFinset p a).mpr (hR a ha).symm⟩,ct⟩,hb⟩
  simp_rw [row]
  rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R]
  calc
    _ ≤ ∑ _T ∈ badTriples G A, (1792 : ℕ) := by
      refine sum_le_sum fun T hT => ?_
      change (commonSet G T).card ≤ 1792
      exact Nat.le_of_lt_succ (mem_filter.mp hT).2
    _ = (badTriples G A).card * 1792 := by simp only [sum_const,smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ ((card_filter_le _ _).trans_eq (card_powersetCard 3 A))

set_option maxRecDepth 100000 in
lemma cube_le_choose_three {s : ℕ} (hs : 4 ≤ s) : s^3 ≤ 48 * s.choose 3 := by
  calc
    _ ≤ (2*(s+1-3))^3 := Nat.pow_le_pow_left (by omega) _
    _ = 2^3 * (s+1-3)^3 := mul_pow _ _ _
    _ ≤ 2^3 * s.descFactorial 3 := Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial s 3)
    _ = _ := by rw [Nat.descFactorial_eq_factorial_mul_choose,← mul_assoc]; rfl

set_option maxRecDepth 100000 in
noncomputable def momentCodegree (x p : V) : ℕ :=
  (G.neighborFinset x ∩ G.neighborFinset p).card

set_option maxRecDepth 100000 in
def momentConstant : ℕ := 48 * Nat.choose 1793 3 * 1792

set_option maxRecDepth 100000 in
theorem local_cubic_moment (hfree : H.Free G) (x : V) :
    (∑ p : V, if 1793 ≤ momentCodegree G x p then (momentCodegree G x p)^3 else 0)
      ≤ momentConstant * (G.degree x)^3 := by
  let A := G.neighborFinset x
  calc
    _ ≤ ∑ p : V, (48 * Nat.choose 1793 3) * (badTriples G (A ∩ G.neighborFinset p)).card := by
      refine sum_le_sum fun p _ => ?_
      split
      · next hs =>
        apply le_trans (cube_le_choose_three (by omega : 4 ≤ momentCodegree G x p))
        rw [mul_assoc,mul_comm (Nat.choose 1793 3)]
        exact Nat.mul_le_mul_left _ (bad_triples_cover G hfree _ hs)
      · exact Nat.zero_le _
    _ ≤ (48 * Nat.choose 1793 3) * (A.card.choose 3 * 1792) := by
      rw [← mul_sum]
      exact Nat.mul_le_mul_left _ (sum_bad_inter G A)
    _ ≤ (48 * Nat.choose 1793 3) * (A.card^3 * 1792) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.choose_le_pow _ _))
    _ = _ := by
      rw [mul_comm (A.card ^ 3), ← mul_assoc, show A.card = G.degree x from
        card_neighborFinset_eq_degree _ _]
      rfl

set_option maxRecDepth 100000 in
theorem cubic_moment (hfree : H.Free G) (D : ℕ) (hD : ∀ x : V, G.degree x ≤ D) :
    (∑ x : V, ∑ p : V, if 1793 ≤ momentCodegree G x p then (momentCodegree G x p)^3 else 0)
      ≤ momentConstant * Fintype.card V * D^3 := by
  calc
    _ ≤ ∑ _x : V, momentConstant * D^3 := by
      refine sum_le_sum fun x _ => ?_
      exact (local_cubic_moment G hfree x).trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (hD x) _))
    _ = _ := by rw [sum_const,card_univ,smul_eq_mul,mul_left_comm,← mul_assoc]

set_option maxRecDepth 100000 in
theorem moment_class_bound (hfree : H.Free G) (D m : ℕ) (hD : ∀ x : V, G.degree x ≤ D)
    (hm : 1793 ≤ m) (C : Finset (V × V))
    (hC : ∀ q ∈ C, m ≤ momentCodegree G q.1 q.2) :
    m^2 * (∑ q ∈ C, momentCodegree G q.1 q.2) ≤
      momentConstant * Fintype.card V * D^3 := by
  let f (q : V × V) := if 1793 ≤ momentCodegree G q.1 q.2 then
    (momentCodegree G q.1 q.2)^3 else 0
  calc
    _ ≤ ∑ q ∈ C, f q := by
      rw [mul_sum]
      refine sum_le_sum fun q hq => ?_
      dsimp only [f]
      rw [if_pos (hm.trans (hC q hq)),pow_succ _ 2]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (hC q hq) _)
    _ ≤ ∑ q : V × V, f q :=
      sum_le_sum_of_subset_of_nonneg (subset_univ C) fun _ _ _ => Nat.zero_le _
    _ ≤ _ := by rw [Fintype.sum_prod_type]; exact cubic_moment G hfree D hD

set_option maxRecDepth 100000 in
theorem first_moment_bound (D : ℕ) (hD : ∀ x : V, G.degree x ≤ D) :
    (∑ x : V, ∑ p : V, momentCodegree G x p) ≤ Fintype.card V * D^2 := by
  have row (x : V) : (∑ p : V, momentCodegree G x p) ≤ D^2 := by
    let R := fun p y => G.Adj p y
    have eq (p : V) : G.neighborFinset x ∩ G.neighborFinset p =
        (G.neighborFinset x).bipartiteAbove R p := by
      ext y; simp [R]
    simp_rw [momentCodegree,eq]
    rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R]
    calc
      _ ≤ ∑ _y ∈ G.neighborFinset x, D := by
        refine sum_le_sum fun y _ => ?_
        have col : univ.bipartiteBelow R y = G.neighborFinset y := by
          ext p
          simp [R,adj_comm]
        rw [col,card_neighborFinset_eq_degree]
        exact hD y
      _ ≤ D^2 := by
        rw [sum_const,smul_eq_mul,card_neighborFinset_eq_degree,pow_two]
        exact Nat.mul_le_mul_right _ (hD x)
  simpa only [sum_const,smul_eq_mul,card_univ] using sum_le_sum (s := univ) (fun x _ => row x)

end Long713

end
