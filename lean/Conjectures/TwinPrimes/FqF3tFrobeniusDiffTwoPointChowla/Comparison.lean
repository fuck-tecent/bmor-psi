import Conjectures.TwinPrimes.FqF3tFrobeniusDiffTwoPointChowla.Walks

/-
Approximate the vertex tests using a bounded number of residues. Compare the mean weight of
a closed walk with its expectation under independent residues. The degree budget is charged
to the tests along that walk.
-/

section

open Polynomial Wave151A Finset
open scoped Classical

namespace F3Chowla

noncomputable section

def Independent (n : ℕ) (f g : Poly → ℝ) : Prop :=
  avg n (fun x => f x * g x) = avg n f * avg n g

theorem Independent.symm {n : ℕ} {f g : Poly → ℝ} (h : Independent n f g) :
    Independent n g f := by
  rw [Independent, mul_comm (avg n g), ← h]
  exact avg_congr fun x _ => mul_comm _ _

inductive Low (s : Finset Poly) (k : ℕ) : (Poly → ℝ) → Prop where
  | localFn {f : Poly → ℝ} (a : Finset Poly) (ha : a ⊆ s) (hc : a.card ≤ k)
      (hf : LocalAt (pack a) f) : Low s k f
  | plus {f g : Poly → ℝ} (hf : Low s k f) (hg : Low s k g) : Low s k (fun x => f x + g x)
  | minus {f g : Poly → ℝ} (hf : Low s k f) (hg : Low s k g) : Low s k (fun x => f x - g x)

variable {n k j : ℕ} {s t : Finset Poly} {f g : Poly → ℝ}

theorem Low.const (s : Finset Poly) (k : ℕ) (c : ℝ) : Low s k (fun _ => c) :=
  .localFn ∅ (empty_subset _) (by rw [card_empty]; omega) fun _ _ _ => rfl

theorem Low.independent (hf : Low s k f)
    (h : ∀ a ⊆ s, a.card ≤ k → ∀ u, LocalAt (pack a) u → Independent n u g) :
    Independent n f g := by
  induction hf with
  | localFn a ha hc hu => exact h a ha hc _ hu
  | plus _ _ ih₁ ih₂ =>
    unfold Independent at *
    simp only [add_mul, avg_add, ih₁, ih₂]
  | minus _ _ ih₁ ih₂ =>
    unfold Independent at *
    simp only [sub_mul, avg_sub, ih₁, ih₂]

theorem Low.disjoint (hf : Low s k f) (hg : Low t j g)
    (hs : Packet s) (ht : Packet t) (hd : Disjoint s t)
    (hdeg : ∀ a ⊆ s, a.card ≤ k → ∀ b ⊆ t, b.card ≤ j →
      (pack a).natDegree + (pack b).natDegree ≤ n) : Independent n f g := by
  apply hf.independent
  intro a ha hc u hu
  apply Independent.symm
  apply hg.independent
  intro b hb hc' v hv
  exact Independent.symm (avg_independent (hs.sub ha).monic (ht.sub hb).monic
    ((hs.sub ha).coprime (ht.sub hb) (hd.mono ha hb)) (hdeg a ha hc b hb hc') hu hv)

def truncErr (k : ℕ) (v : ℝ) : ℝ := (2 * v)^k / k.factorial

theorem trunc_nonneg {v : ℝ} (hv : 0 ≤ v) (k : ℕ) : 0 ≤ truncErr k v := by
  unfold truncErr
  positivity

theorem trunc_mono {v w : ℝ} (hv : 0 ≤ v) (hle : v ≤ w) (k : ℕ) :
    truncErr k v ≤ truncErr k w :=
  div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left hle (by norm_num)) _) (by positivity)

theorem trunc_step {v w : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w) (k : ℕ) :
    truncErr (k + 1) v + 2 * w * truncErr k v ≤ truncErr (k + 1) (w + v) := by
  have h := pow_add_mul_le_add_pow (a := 2 * v) (b := 2 * w)
    (by positivity) (by positivity) (k + 1)
  rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, ← mul_add, add_comm v w] at h
  have hfac : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  unfold truncErr
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp
  linarith

theorem trunc_tiny {v c : ℝ} (hc : 0 < c) {l : ℕ}
    (hl : c * (2*v)^2 ≤ l + 1) : truncErr (l + l) v ≤ (c^l)⁻¹ := by
  have hh : (l + 1 : ℝ)^l ≤ ((l + l).factorial : ℝ) := by
    have hnat : (l + 1)^l ≤ (l + l).factorial :=
      le_trans (Nat.le_mul_of_pos_left _ (Nat.factorial_pos l))
        Nat.factorial_mul_pow_le_factorial
    exact_mod_cast hnat
  have hl' : c^l * (2*v)^(l+l) ≤ ((l + l).factorial : ℝ) := by
    have h := pow_le_pow_left₀ (show 0 ≤ c * (2*v)^2 by positivity) hl l
    rw [mul_pow, ← pow_mul, two_mul l] at h
    exact h.trans hh
  rw [truncErr, ← one_div, div_le_div_iff₀ (by positivity) (by positivity),
    one_mul, mul_comm]
  exact hl'

def hits (e : Poly → Poly → Prop) (s : Finset Poly) (x : Poly) :=
  s.filter fun p => e p x

def allHit (e : Poly → Poly → Prop) (a : Finset Poly) (x : Poly) : ℝ :=
  ∏ p ∈ a, flag (e p x)

def chance (n : ℕ) (e : Poly → Poly → Prop) (p : Poly) : ℝ :=
  avg n (fun x => flag (e p x))

def prob (n : ℕ) (e : Poly → Poly → Prop) (a : Finset Poly) : ℝ :=
  ∏ p ∈ a, chance n e p

def rate (n : ℕ) (e : Poly → Poly → Prop) (s : Finset Poly) : ℝ :=
  ∑ p ∈ s, chance n e p

theorem chance_nonneg (n : ℕ) (e : Poly → Poly → Prop) (p : Poly) : 0 ≤ chance n e p :=
  avg_nonneg fun _ _ => flag_pos _

theorem rate_nonneg (n : ℕ) (e : Poly → Poly → Prop) (s : Finset Poly) : 0 ≤ rate n e s :=
  sum_nonneg fun _ _ => chance_nonneg _ _ _

theorem prob_nonneg (n : ℕ) (e : Poly → Poly → Prop) (s : Finset Poly) : 0 ≤ prob n e s :=
  prod_nonneg fun _ _ => chance_nonneg _ _ _

theorem allHit_nonneg (e : Poly → Poly → Prop) (a : Finset Poly) (x : Poly) :
    0 ≤ allHit e a x := prod_nonneg fun _ _ => flag_pos _

def Sensor (e : Poly → Poly → Prop) : Prop := ∀ p, LocalAt p (fun x => flag (e p x))

theorem Sensor.localAll {e : Poly → Poly → Prop} (he : Sensor e) (a : Finset Poly) :
    LocalAt (pack a) (allHit e a) :=
  LocalAt.prod (f := fun p x => flag (e p x)) (fun p _ => he p)

theorem Sensor.avg_all {e : Poly → Poly → Prop} (he : Sensor e) (hs : Packet s)
    (hd : (pack s).natDegree ≤ n) : avg n (allHit e s) = prob n e s :=
  avg_prod (f := fun p x => flag (e p x)) hs hd (fun p _ => he p)

def Response (F : Finset Poly → Poly → ℝ) : Prop :=
  (∀ a, LocalAt (pack a) (F a)) ∧ ∀ a x, |F a x| ≤ 1

theorem pack_dvd {a b : Finset Poly} (ha : a ⊆ b) : pack a ∣ pack b :=
  ⟨_, by rw [mul_comm]; exact (pack_sdiff ha).symm⟩

theorem Response.omit {F : Finset Poly → Poly → ℝ} (h : Response F) (p : Poly) :
    Response (fun a => F (a.erase p)) :=
  ⟨fun _ => (h.1 _).of_dvd (pack_dvd (erase_subset _ _)), fun _ x => h.2 _ x⟩

end

end F3Chowla

end

section

open Polynomial Wave151A Finset
open scoped Classical

namespace F3Chowla

noncomputable section

def Approx (n : ℕ) (S : Finset Poly) (K : ℕ) (f : Poly → ℝ) (u : ℝ) : Prop :=
  ∃ g l, Low S K g ∧ Low S K l ∧ (∀ x, |f x - g x| ≤ l x) ∧ avg n l ≤ u

variable {n K : ℕ} {S : Finset Poly} {f g : Poly → ℝ} {u v : ℝ}

theorem Approx.weaken (h : Approx n S K f u) (hu : u ≤ v) : Approx n S K f v := by
  obtain ⟨a,b,ha,hb,hd,he⟩ := h
  exact ⟨a,b,ha,hb,hd,he.trans hu⟩

theorem Approx.exactFn (hf : Low S K f) (hu : 0 ≤ u) : Approx n S K f u :=
  ⟨f,fun _ => 0,hf,Low.const _ _ _,fun x => by rw [sub_self, abs_zero],
    (avg_const n 0).le.trans hu⟩

theorem Approx.plus (h : Approx n S K f u) (h' : Approx n S K g v) :
    Approx n S K (fun x => f x + g x) (u + v) := by
  obtain ⟨a,b,ha,hb,hd,he⟩ := h
  obtain ⟨c,d,hc,hd',hk,hl⟩ := h'
  refine ⟨_,_,ha.plus hc,hb.plus hd',fun x => ?_,(avg_add _ _ _).le.trans (add_le_add he hl)⟩
  rw [show f x + g x - (a x + c x) = (f x - a x) + (g x - c x) by ring]
  exact (abs_add_le _ _).trans (add_le_add (hd x) (hk x))

theorem Approx.minus (h : Approx n S K f u) (h' : Approx n S K g v) :
    Approx n S K (fun x => f x - g x) (u + v) := by
  obtain ⟨a,b,ha,hb,hd,he⟩ := h
  obtain ⟨c,d,hc,hd',hk,hl⟩ := h'
  refine ⟨_,_,ha.minus hc,hb.plus hd',fun x => ?_,(avg_add _ _ _).le.trans (add_le_add he hl)⟩
  rw [show f x - g x - (a x - c x) = (f x - a x) - (g x - c x) by ring]
  exact (abs_sub _ _).trans (add_le_add (hd x) (hk x))

def probe (e : Poly → Poly → Prop) (F : Finset Poly → Poly → ℝ)
    (a s : Finset Poly) (x : Poly) : ℝ :=
  allHit e a x * F (a ∪ hits e s x) x

theorem probe_split {p : Poly} {a s : Finset Poly} (hpa : p ∉ a) (hps : p ∉ s)
    (e : Poly → Poly → Prop) (F : Finset Poly → Poly → ℝ) :
    probe e F a (insert p s) = fun x =>
      probe e F a s x + (probe e F (insert p a) s x -
        probe e (fun t => F (t.erase p)) (insert p a) s x) := by
  ext x
  have hnot : p ∉ a ∪ hits e s x := fun h =>
    (mem_union.mp h).elim hpa (fun h => hps (mem_filter.mp h).1)
  have h₁ : allHit e (insert p a) x = flag (e p x) * allHit e a x := prod_insert hpa
  have h₂ : hits e (insert p s) x =
      if e p x then insert p (hits e s x) else hits e s x := filter_insert _ _ _
  simp only [probe, h₁, h₂, Finset.insert_union, erase_insert hnot]
  by_cases hp : e p x
  · rw [flag_yes hp, ite_eq_left hp, Finset.union_insert, one_mul]
    ring
  · rw [flag_no hp, ite_eq_right hp, zero_mul, zero_mul, zero_mul, sub_zero, add_zero]

theorem approx_probe {e : Poly → Poly → Prop} (he : Sensor e) (hS : Packet S)
    (hdeg : ∀ a ⊆ S, a.card ≤ K → (pack a).natDegree ≤ n)
    (s : Finset Poly) (hs : s ⊆ S) (a : Finset Poly) (ha : a ⊆ S) (hd : Disjoint a s)
    (k : ℕ) (hk : a.card + k ≤ K) {F : Finset Poly → Poly → ℝ} (hf : Response F) :
    Approx n S K (probe e F a s) (prob n e a * truncErr k (rate n e s)) := by
  induction s using Finset.induction_on generalizing k a F with
  | empty =>
    apply Approx.exactFn _ (mul_nonneg (prob_nonneg _ _ _)
      (trunc_nonneg (rate_nonneg _ _ _) _))
    apply Low.localFn a ha (by omega)
    intro x y hxy
    simp only [probe, hits, filter_empty, Finset.union_empty, he.localAll a x y hxy, hf.1 a x y hxy]
  | @insert p s hps ih =>
    have hs' := (subset_insert p s).trans hs
    have hp := hs (mem_insert_self _ _)
    rw [disjoint_insert_right] at hd
    cases k with
    | zero =>
      have hc : a.card ≤ K := by omega
      refine ⟨_,_,Low.const S K 0, .localFn a ha hc (he.localAll a), ?_, ?_⟩
      · intro x
        rw [probe, sub_zero, abs_mul, abs_of_nonneg (allHit_nonneg _ _ _)]
        exact mul_le_of_le_one_right (allHit_nonneg _ _ _) (hf.2 _ _)
      · rw [he.avg_all (hS.sub ha) (hdeg a ha hc), truncErr, Nat.factorial_zero, pow_zero,
          Nat.cast_one, div_one, mul_one]
    | succ k =>
      have h₀ := ih hs' a ha hd.2 (k+1) hk hf
      have hk' : (insert p a).card + k ≤ K := by rw [card_insert_of_notMem hd.1]; omega
      have hd' : Disjoint (insert p a) s := disjoint_insert_left.mpr ⟨hps,hd.2⟩
      have h₁ := ih hs' (insert p a) (insert_subset hp ha) hd' k hk' hf
      have h₂ := ih hs' (insert p a) (insert_subset hp ha) hd' k hk' (hf.omit p)
      rw [probe_split hd.1 hps]
      apply (h₀.plus (h₁.minus h₂)).weaken
      have hp' : prob n e (insert p a) = chance n e p * prob n e a := prod_insert hd.1
      have hs'' : rate n e (insert p s) = chance n e p + rate n e s := sum_insert hps
      rw [hp', hs'']
      apply le_trans _ (mul_le_mul_of_nonneg_left
        (trunc_step (rate_nonneg _ _ _) (chance_nonneg _ _ _) k) (prob_nonneg _ _ _))
      exact le_of_eq (by ring)

theorem approx_hits {e : Poly → Poly → Prop} (he : Sensor e) (hS : Packet S)
    (hdeg : ∀ a ⊆ S, a.card ≤ K → (pack a).natDegree ≤ n)
    {F : Finset Poly → Poly → ℝ} (hf : Response F) :
    Approx n S K (fun x => F (hits e S x) x) (truncErr K (rate n e S)) := by
  have hh : probe e F ∅ S = fun x => F (hits e S x) x := by
    ext x
    simp only [probe, allHit, prod_empty, one_mul, Finset.empty_union]
  simpa only [hh, prob, prod_empty, one_mul] using
    approx_probe he hS hdeg S (Subset.refl _) ∅ (empty_subset _)
      (by simp) K (by rw [card_empty, zero_add]) hf

end

end F3Chowla

end

section

open Polynomial Wave151A Finset
open scoped Classical

namespace F3Chowla

noncomputable section

theorem avg_diff {n : ℕ} {f g l : Poly → ℝ} (h : ∀ x, |f x - g x| ≤ l x) :
    |avg n f - avg n g| ≤ avg n l := by
  rw [← avg_sub]
  exact (avg_abs _ _).trans (avg_le fun x _ => h x)

theorem mul_diff_real {a b c d e f : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (h₁ : |a - c| ≤ e) (h₂ : |b - d| ≤ f) :
    |a * b - c * d| ≤ e + f + e * f := by
  have he := (abs_nonneg _).trans h₁
  have hf := (abs_nonneg _).trans h₂
  have hc : |c| ≤ 1 + e := by
    calc
      _ = |a - (a - c)| := by rw [sub_sub_cancel]
      _ ≤ _ := (abs_sub _ _).trans (add_le_add ha h₁)
  rw [show a * b - c * d = (a - c) * b + c * (b - d) by ring]
  apply le_trans (abs_add_le _ _)
  rw [abs_mul, abs_mul]
  apply le_trans (add_le_add
    (mul_le_mul h₁ hb (abs_nonneg _) he)
    (mul_le_mul hc h₂ (abs_nonneg _) (by linarith)))
  exact le_of_eq (by ring)

theorem Approx.covariance {n k j : ℕ} {s t : Finset Poly} {f g : Poly → ℝ} {u v : ℝ}
    (hf : Approx n s k f u) (hg : Approx n t j g v)
    (hf' : ∀ x, |f x| ≤ 1) (hg' : ∀ x, |g x| ≤ 1)
    (hs : Packet s) (ht : Packet t) (hd : Disjoint s t)
    (hdeg : ∀ a ⊆ s, a.card ≤ k → ∀ b ⊆ t, b.card ≤ j →
      (pack a).natDegree + (pack b).natDegree ≤ n) :
    |avg n (fun x => f x * g x) - avg n f * avg n g| ≤ 2 * (u + v + u * v) := by
  obtain ⟨a,b,ha,hb,he,hu⟩ := hf
  obtain ⟨c,d,hc,hd',hl,hv⟩ := hg
  have h₀ := avg_diff (n := n) he
  have h₁ := avg_diff (n := n) hl
  have hb' := (abs_nonneg _).trans h₀
  have hq := mul_diff_real (avg_bound (n := n) fun x _ => hf' x)
    (avg_bound (n := n) fun x _ => hg' x) (h₀.trans hu) (h₁.trans hv)
  have h₂ := avg_diff (n := n) (f := fun x => f x * g x)
    (g := fun x => a x * c x) (l := fun x => b x + d x + b x * d x)
    (fun x => mul_diff_real (hf' x) (hg' x) (he x) (hl x))
  rw [avg_add, avg_add, hb.disjoint hd' hs ht hd hdeg,
    ha.disjoint hc hs ht hd hdeg] at h₂
  have h₃ := h₂.trans (add_le_add (add_le_add hu hv)
    (mul_le_mul hu hv ((abs_nonneg _).trans h₁) (hb'.trans hu)))
  rw [← sub_sub_sub_cancel_right _ _ (avg n a * avg n c), two_mul]
  exact (abs_sub _ _).trans (add_le_add h₃ hq)

def visit (Z : Finset Poly) (q x : Poly) : Prop := ∃ z ∈ Z, q ∣ x + z

theorem visit_sensor (Z : Finset Poly) : Sensor (visit Z) := by
  intro q x y hd
  have he (z : Poly) : q ∣ x + z ↔ q ∣ y + z :=
    dvd_congr_sub (by rwa [add_sub_add_right_eq_sub])
  unfold visit
  simp only [he]

theorem rate_visit {S : Finset Poly} {n : ℕ} (hs : Packet S)
    (hd : ∀ q ∈ S, q.natDegree ≤ n) (Z : Finset Poly) :
    rate n (visit Z) S ≤ (Z.card : ℝ) * mass S := by
  unfold rate mass
  rw [mul_sum]
  apply sum_le_sum
  intro q hq
  have he (x : Poly) : flag (visit Z q x) ≤ ∑ z ∈ Z, hit q z x := by
    have hh : ∀ z ∈ Z, 0 ≤ hit q z x := fun _ _ => flag_pos _
    by_cases h : visit Z q x
    · rw [flag_yes h]
      obtain ⟨z,hz,h⟩ := h
      exact le_trans (flag_yes h).symm.le (single_le_sum hh hz)
    · rw [flag_no h]
      exact sum_nonneg hh
  apply le_trans (avg_le (n := n) fun x _ => he x)
  rw [avg_sum n Z (hit q)]
  simp only [avg_hit (hs q hq).1 (hd q hq), sum_const, nsmul_eq_mul, le_refl]

theorem trace_decouple {n k m B : ℕ} {s t : Finset Poly} {Z : Finset Poly}
    {F : Finset Poly → Poly → ℝ} {g : Poly → ℝ}
    (hs : Packet s) (ht : Packet t) (hd : Disjoint s t)
    (hs' : ∀ q ∈ s, q.natDegree ≤ B) (ht' : ∀ q ∈ t, q.natDegree ≤ B)
    (hc : t.card ≤ m) (hB : B ≤ n) (hh : (k + m) * B ≤ n)
    (hf : Response F) (hg : LocalAt (pack t) g) (hg' : ∀ x, |g x| ≤ 1) :
    |avg n (fun x => F (hits (visit Z) s x) x * g x) -
        avg n (fun x => F (hits (visit Z) s x) x) * avg n g| ≤
      2 * truncErr k ((Z.card : ℝ) * mass s) := by
  have hdeg (a : Finset Poly) (ha : a ⊆ s) (hk : a.card ≤ k) :
      (pack a).natDegree ≤ k * B :=
    ((hs.sub ha).bound fun q hq => hs' q (ha hq)).trans (Nat.mul_le_mul_right _ hk)
  rw [add_mul] at hh
  have h := approx_hits (K := k) (n := n) (visit_sensor Z) hs
    (fun a ha h => (hdeg a ha h).trans (by omega)) hf
  have h' := h.weaken (trunc_mono (rate_nonneg _ _ _)
    (rate_visit hs (fun q hq => (hs' q hq).trans hB) Z) k)
  have ha : Approx n t m g 0 := Approx.exactFn (.localFn t (Subset.refl _) hc hg) le_rfl
  have hcov := h'.covariance ha (fun x => hf.2 _ _) hg' hs ht hd (by
    intro a ha hk b hb hj
    have hbt := ((ht.sub hb).bound (k := B) fun q hq =>
      ht' q (hb hq)).trans (Nat.mul_le_mul_right _ hj)
    exact le_trans (Nat.add_le_add (hdeg _ ha hk) hbt) hh)
  simpa only [add_zero, mul_zero] using hcov

end

end F3Chowla

end

section

open Polynomial Wave151A Finset
open scoped Classical

namespace F3Chowla

noncomputable section

structure Network where
  primes : Finset Poly
  aux : Finset Poly
  choices : Finset Move
  jump : Poly → Move → Poly
  gate : Poly → Move → Finset Poly → Finset Poly → Prop

def divides (s : Finset Poly) (x : Poly) : Finset Poly := s.filter (· ∣ x)

theorem divides_local {s : Finset Poly} {x y : Poly} (h : pack s ∣ x - y) :
    divides s x = divides s y := by
  apply filter_congr
  exact fun p hp => dvd_congr_sub (dvd_trans (dvd_prod_of_mem id hp) h)

theorem divides_restrict {s t : Finset Poly} {x : Poly} (ht : t ⊆ s) (hx : divides s x ⊆ t) :
    divides t x = divides s x := by
  apply Subset.antisymm (filter_subset_filter _ ht)
  intro p hp
  exact mem_filter.mpr ⟨hx hp, (mem_filter.mp hp).2⟩

namespace Network

variable (G : Network)

def useEdge (p : Poly) (a : Move) (s : Finset Poly) (x : Poly) : Prop :=
  G.gate p a (divides s x) (divides s (x + G.jump p a))

def board (x : Poly) : Board where
  primes := G.primes
  row z p := G.choices.filter fun a => G.useEdge p a G.aux (x + z)
  dest z p a := z + G.jump p a

def number : ℝ := G.primes.card * (G.choices.card : ℝ)

theorem number_nonneg : 0 ≤ G.number := by unfold number; positivity

theorem walk_step (t : Poly → ℝ) (k : ℕ) (z x y : Poly) :
    walk (G.board x) t (k+1) z y = ∑ p ∈ G.primes, ∑ a ∈ G.choices,
      flag (G.useEdge p a G.aux (x + z)) *
      (fluct p z y * walk (G.board x) t k (z + G.jump p a) y) := by
  rw [walk]
  exact sum_congr rfl fun p _ => (flag_sum G.choices
    (fun a => G.useEdge p a G.aux (x + z))
    (fun a => fluct p z y * walk (G.board x) t k (z + G.jump p a) y)).symm

def Prefix (Z : Finset Poly) (F : Finset Poly → Poly → ℝ) : Prop :=
  Response F ∧ ∀ x, ∀ s ⊆ G.aux, hits (visit Z) G.aux x ⊆ s → F s x = F G.aux x

def extend (F : Finset Poly → Poly → ℝ) (z p : Poly) (a : Move) (s : Finset Poly)
    (x : Poly) : ℝ := F s x * flag (G.useEdge p a s (x + z))

theorem next_prefix {F : Finset Poly → Poly → ℝ} {Z : Finset Poly} (h : G.Prefix Z F)
    (z p : Poly) (a : Move) :
    G.Prefix (insert z (insert (z + G.jump p a) Z)) (G.extend F z p a) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro s x y hd
    have hd₁ : pack s ∣ x + z - (y + z) := by rwa [add_sub_add_right_eq_sub]
    have hd₂ : pack s ∣ x + z + G.jump p a - (y + z + G.jump p a) := by
      rwa [add_sub_add_right_eq_sub]
    rw [extend, extend, h.1.1 s _ _ hd, useEdge, useEdge, divides_local hd₁, divides_local hd₂]
  · intro s x
    rw [extend, abs_mul, abs_of_nonneg (flag_pos _)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (flag_le _)).trans (h.1.2 _ _)
  · intro x s hs hsub
    let T := insert z (insert (z + G.jump p a) Z)
    have he (w : Poly) (hw : w ∈ T) : divides s (x + w) = divides G.aux (x + w) := by
      apply divides_restrict hs
      intro q hq
      obtain ⟨hq,hd⟩ := mem_filter.mp hq
      exact hsub (mem_filter.mpr ⟨hq,w,hw,hd⟩)
    have hZ : Z ⊆ T := (subset_insert _ _).trans (subset_insert _ _)
    have he' : hits (visit Z) G.aux x ⊆ s := by
      intro q hq
      obtain ⟨hq,w,hw,hd⟩ := mem_filter.mp hq
      exact hsub (mem_filter.mpr ⟨hq,w,hZ hw,hd⟩)
    rw [extend, extend, h.2 x s hs he', useEdge, useEdge, add_assoc,
      he z (mem_insert_self _ _), he _ (mem_insert_of_mem (mem_insert_self _ _))]

def dev (n : ℕ) (t : Poly → ℝ) (k : ℕ) (z : Poly) (F : Finset Poly → Poly → ℝ)
    (g : Poly → ℝ) : ℝ :=
  avg n (fun x => F G.aux x * (g x * walk (G.board x) t k z x)) -
    avg n (fun x => F G.aux x * avg n (fun y => g y * walk (G.board x) t k z y))

theorem dev_step (n : ℕ) (t : Poly → ℝ) (k : ℕ) (z : Poly) (F : Finset Poly → Poly → ℝ)
    (g : Poly → ℝ) :
    G.dev n t (k+1) z F g = ∑ p ∈ G.primes, ∑ a ∈ G.choices,
      G.dev n t k (z + G.jump p a) (G.extend F z p a) (fun y => g y * fluct p z y) := by
  let W := fun p a x y => walk (G.board x) t k (z + G.jump p a) y
  let E := fun p a x => flag (G.useEdge p a G.aux (x + z))
  let L := fun p a x y => (g y * fluct p z y) * W p a x y
  have he (x y : Poly) :
      g y * walk (G.board x) t (k+1) z y =
        ∑ p ∈ G.primes, ∑ a ∈ G.choices, E p a x * L p a x y := by
    rw [G.walk_step]
    simp only [mul_sum]
    refine sum_congr rfl fun p _ => sum_congr rfl fun a _ => ?_
    dsimp [W,E,L]
    ring
  have hw (x : Poly) : avg n (fun y => g y * walk (G.board x) t (k+1) z y) =
      ∑ p ∈ G.primes, ∑ a ∈ G.choices, E p a x * avg n (L p a x) := by
    simp only [he]
    rw [avg_sum n G.primes (fun p y => ∑ a ∈ G.choices, E p a x * L p a x y)]
    refine sum_congr rfl fun p _ => ?_
    rw [avg_sum n G.choices (fun a y => E p a x * L p a x y)]
    exact sum_congr rfl fun _ _ => avg_smul _ _ _
  unfold dev
  simp only [hw]
  simp only [he, mul_sum, sum_sub_distrib]
  rw [avg_sum n G.primes (fun p x => ∑ a ∈ G.choices, F G.aux x * (E p a x * L p a x x)),
    avg_sum n G.primes (fun p x =>
      ∑ a ∈ G.choices, F G.aux x * (E p a x * avg n (L p a x)))]
  congr 1
  · refine sum_congr rfl fun p _ => ?_
    rw [avg_sum n G.choices (fun a x => F G.aux x * (E p a x * L p a x x))]
    exact sum_congr rfl fun a _ => avg_congr fun x _ => (mul_assoc _ _ _).symm
  · refine sum_congr rfl fun p _ => ?_
    rw [avg_sum n G.choices (fun a x => F G.aux x * (E p a x * avg n (L p a x)))]
    exact sum_congr rfl fun a _ => avg_congr fun x _ => (mul_assoc _ _ _).symm

end Network

end

end F3Chowla

end

section

open Polynomial Wave151A Finset
open scoped Classical

namespace F3Chowla

noncomputable section

namespace Network

def depth (m : ℕ) : ℕ := 768 * m ^ 2 + 768 * m ^ 2

structure Separated (G : Network) (n m B : ℕ) : Prop where
  core : Packet G.aux
  center : Packet G.primes
  apart : Disjoint G.aux G.primes
  core_degrees : ∀ q ∈ G.aux, q.natDegree ≤ B
  center_degrees : ∀ q ∈ G.primes, q.natDegree ≤ B
  range_le : B ≤ n
  total : (depth m + m) * B ≤ n
  core_mass : mass G.aux ≤ 4
  count : G.number ≤ (3 : ℝ) ^ m

variable {G : Network} {n m B : ℕ}

theorem dev_zero (h : G.Separated n m B) {t : Poly → ℝ} (ht : ∀ z, |t z| ≤ 1)
    (z : Poly) {F : Finset Poly → Poly → ℝ} {Z : Finset Poly} (hF : G.Prefix Z F)
    (hZ : Z.card ≤ 2 * m) {g : Poly → ℝ} {s : Finset Poly} (hs : s ⊆ G.primes)
    (hsc : s.card ≤ m) (hg : LocalAt (pack s) g) (hg' : ∀ x, |g x| ≤ 1) :
    |G.dev n t 0 z F g| ≤ 2 * truncErr (depth m) (8 * m) := by
  have he : (fun x => F (hits (visit Z) G.aux x) x) = F G.aux :=
    funext fun x => hF.2 x _ (filter_subset _ _) (Subset.refl _)
  have hcov := trace_decouple (Z := Z) h.core (h.center.sub hs) (h.apart.mono_right hs)
    h.core_degrees (fun q hq => h.center_degrees q (hs hq)) hsc h.range_le h.total
    hF.1 hg hg'
  have haux (x : Poly) : F (hits (visit Z) G.aux x) x = F G.aux x := congrFun he x
  simp only [haux] at hcov
  have hrate : (Z.card : ℝ) * mass G.aux ≤ 8 * m := by
    have hc : (Z.card : ℝ) ≤ 2 * m := by exact_mod_cast hZ
    linarith [mul_le_mul hc h.core_mass (mass_pos _) (by positivity)]
  unfold dev
  simp only [walk, ← mul_assoc, avg_mul]
  rw [← sub_mul, abs_mul]
  apply le_trans (mul_le_of_le_one_right (abs_nonneg _) (ht _))
  have := mass_pos G.aux
  exact hcov.trans (mul_le_mul_of_nonneg_left (trunc_mono (by positivity) hrate _) (by norm_num))

theorem dev_bound (h : G.Separated n m B) {t : Poly → ℝ} (ht : ∀ z, |t z| ≤ 1)
    (k : ℕ) (z : Poly) {F : Finset Poly → Poly → ℝ} {Z : Finset Poly} (hF : G.Prefix Z F)
    (hZ : Z.card + 2 * k ≤ 2 * m) {g : Poly → ℝ} {s : Finset Poly} (hs : s ⊆ G.primes)
    (hsc : s.card + k ≤ m) (hg : LocalAt (pack s) g) (hg' : ∀ x, |g x| ≤ 1) :
    |G.dev n t k z F g| ≤ G.number ^ k * (2 * truncErr (depth m) (8 * m)) := by
  induction k generalizing z F Z g s with
  | zero =>
    rw [pow_zero, one_mul]
    exact dev_zero h ht z hF (by omega) hs (by omega) hg hg'
  | succ k ih =>
    let C := G.number ^ k * (2 * truncErr (depth m) (8 * m))
    have he (p : Poly) (hp : p ∈ G.primes) (a : Move) :
        |G.dev n t k (z + G.jump p a) (G.extend F z p a)
          (fun y => g y * fluct p z y)| ≤ C := by
      have hm := card_insert_le (z + G.jump p a) Z
      have hn := card_insert_le z (insert (z + G.jump p a) Z)
      have hc := card_insert_le p s
      apply ih _ (G.next_prefix hF z p a) (by omega) (insert_subset hp hs) (by omega)
      · intro x y hd
        have hd₁ := dvd_trans (pack_dvd (subset_insert p s)) hd
        have hd₂ := dvd_trans (dvd_prod_of_mem id (mem_insert_self p s)) hd
        dsimp only
        rw [hg _ _ hd₁, local_fluct p z _ _ hd₂]
      · intro y
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (fluct_le _ _ _)).trans (hg' _)
    rw [dev_step]
    apply le_trans (abs_sum_le_sum_abs _ _)
    apply le_trans (b := ∑ _p ∈ G.primes, ∑ _a ∈ G.choices, C)
    · exact sum_le_sum fun p hp => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => he p hp a)
    simp only [sum_const, nsmul_eq_mul, C, pow_succ]
    unfold number
    exact le_of_eq (by ring)

theorem walk_decouple (h : G.Separated n m B) {t : Poly → ℝ} (ht : ∀ z, |t z| ≤ 1)
    (hm : 0 < m) :
    |avg n (fun x => walk (G.board x) t m 0 x) -
      avg n (fun x => avg n (walk (G.board x) t m 0))| ≤ ((3 : ℝ)^m)⁻¹ := by
  have hF : G.Prefix ∅ (fun _ _ => 1) := by
    refine ⟨⟨fun _ _ _ _ => rfl, fun _ _ => (abs_one).le⟩,fun _ _ _ _ => rfl⟩
  have h₀ := dev_bound h ht m 0 hF (by rw [card_empty, zero_add]) (empty_subset _)
    (by rw [card_empty, zero_add]) (g := fun _ => 1) (fun _ _ _ => rfl) (fun _ => abs_one.le)
  simp only [dev, one_mul] at h₀
  apply h₀.trans
  have h₁ : 3 * (2 * (8 * (m : ℝ))) ^ 2 ≤ ((768 * m ^ 2 : ℕ) : ℝ) + 1 := by
    push_cast
    linarith
  apply le_trans (mul_le_mul
    (pow_le_pow_left₀ G.number_nonneg h.count m)
    (mul_le_mul_of_nonneg_left (trunc_tiny (by norm_num : (0 : ℝ) < 3) h₁) (by norm_num))
    (mul_nonneg (by norm_num) (trunc_nonneg (by positivity) _)) (by positivity))
  rw [← pow_mul, ← mul_assoc, ← div_eq_mul_inv, ← one_div,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  calc
    _ ≤ (3 : ℝ)^(m*m) * 3 * 3^m := by gcongr; norm_num
    _ = (3 : ℝ)^(m*m + 1 + m) := by rw [pow_add, pow_succ]
    _ ≤ _ := by
      apply pow_le_pow_right₀ (by norm_num)
      nlinarith [Nat.mul_le_mul_right m hm]

end Network

end

end F3Chowla

end
