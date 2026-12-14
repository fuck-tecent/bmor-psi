import Mathlib
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14Config
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14TorusSpec
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14Kalman
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14P012
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14P013
-- OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0 (see LICENSE).
-- Modified for version 4.36.0. Merged, pruned and adapted for B14.

-- MixedTate.LoopD.WorldProof
section
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.LoopD

open Arith Mobile MixedTate.Kalman Matrix
open Real (exp log)

end OAI.NumberTheory.Transcendence.LoopD

end
end

noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile

open Arith
open Real (exp log)

theorem Charge.of_tuple_arch {ι : Type*} [Finite ι] (x : ι → qbar)
    {H C : ℝ} (hC : 0 ≤ C) (hH : affineHeight x + C ≤ H)
    {Bound : Emb qbar → ℝ → Prop}
    (h : ∀ (v : Emb qbar) (r : ℝ), 0 ≤ r →
      (∀ i, ‖v.cHom (x i)‖ ≤ exp r) → Bound v (r + v.arch C)) :
    Charge H Bound := by
  have hx := Set.finite_range x
  refine ⟨fun v => v.logsAff x + v.arch C,
    (Emb.light_logsAff hx).add (Emb.light_arch C),
    fun v => add_nonneg (v.logsAff_nonneg hx) (v.arch_nonneg hC), ?_, ?_⟩
  · rwa [Emb.mean_add, Emb.mean_logsAff hx, Emb.mean_arch]
  intro v
  exact h v _ (v.logsAff_nonneg hx)
    (fun i => (v.norm_cHom _).le.trans (v.abv_le_exp_logsAff hx i))

theorem Charge.of_tuple {ι : Type*} [Finite ι] (x : ι → qbar)
    {H : ℝ} (hH : affineHeight x ≤ H)
    {Bound : Emb qbar → ℝ → Prop}
    (h : ∀ (v : Emb qbar) (r : ℝ), 0 ≤ r →
      (∀ i, ‖v.cHom (x i)‖ ≤ exp r) → Bound v r) :
    Charge H Bound := by
  apply Charge.of_tuple_arch x (le_refl 0) (by simpa using hH)
  intro v r hr hx
  simpa using h v r hr hx

variable {τ b : Type} [Fintype τ] [Fintype b]
    {c : Config} {F : Matrix τ b qbar} {l : Labels b c}

theorem family_valid_tuple {ι : Type} [Finite ι] (x : ι → qbar)
    (idx : τ → b → ι) (hF : ∀ i j, F i j = x (idx i j))
    (h : affineHeight x + log (Fintype.card τ) + log (Fintype.card b) + 1 ≤ c.ℓ) :
    (family c F l).Valid := by
  have hC : 0 ≤ log (Fintype.card τ) + log (Fintype.card b) + 1 := add_nonneg (add_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _))
      zero_le_one
  apply Charge.of_tuple_arch x hC (by simpa only [← add_assoc] using h)
  intro v r _ hx u hu s j
  have hF' : ∀ i j, ‖v.cHom (F i j)‖ ≤ exp r := by
    simpa only [hF] using fun i j => hx (idx i j)
  by_cases hv : v.base = none
  · simpa only [Emb.arch, ite_eq_left hv, ← add_assoc] using family_bound v.cHom hF' hu s j
  · have := completedAt.isUltrametricDist hv
    simpa only [Emb.arch, ite_eq_right hv, add_zero] using family_bound_ultra v.cHom hF' hu s j

theorem family_valid
    (h : affineHeight (fun i : τ × b => F i.1 i.2)
      + log (Fintype.card τ) + log (Fintype.card b) + 1 ≤ c.ℓ) :
    (family c F l).Valid :=
  family_valid_tuple _ Prod.mk (fun _ _ => rfl) h

theorem graph_valid {f : b → qbar}
    (h : affineHeight f + log (Fintype.card b) + 1 ≤ c.ℓ) :
    (graph c f l).Valid := by
  apply family_valid_tuple f (fun _ j => j) (fun _ _ => rfl)
  simpa using h

end OAI.NumberTheory.Transcendence.Mobile

namespace OAI.NumberTheory.Transcendence.LoopD

open Arith Mobile MixedTate.Kalman Matrix
open Real (exp log)

variable {s : ℕ} {p : Nat.Primes} {B : ℝ} {b : Type}

lemma le_bits (s : ℕ) (hB : 1 ≤ B) : B ≤ bits s B :=
  le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))

lemma s_le_bits (s : ℕ) (hB : 1 ≤ B) : (s:ℝ) ≤ bits s B := by
  have h : (s:ℝ) ≤ 2 ^ s := by exact_mod_cast (Nat.lt_two_pow_self (n := s)).le
  exact h.trans (le_mul_of_one_le_right (by positivity) hB)

lemma log_card_le [Fintype b] (h : Fintype.card b ≤ s)
    (hpos : 0 < Fintype.card b) : log (Fintype.card b) ≤ s :=
  (Real.log_le_self (by positivity)).trans (Nat.cast_le.mpr h)

lemma WorldBounds.ten [Fintype b] (h : WorldBounds s p B b) :
    10 * bits s B ≤ (cfg s p B).ℓ := by
  have : 1 ≤ (level s p : ℝ) := by exact_mod_cast NeZero.one_le
  exact (le_add_of_nonneg_right (Real.log_nonneg this)).trans h.ell

lemma mass_degree {d : ℕ} (hd : 0 < d) (hds : d ≤ 2^s) :
    (cfg s p B).mass ≤ (d : ℝ)⁻¹ := by
  change exp (-((s:ℝ)^2)) ≤ _
  rw [Real.exp_neg]
  apply inv_anti₀ (by positivity)
  calc
    (d:ℝ) ≤ 2 ^ s := by exact_mod_cast hds
    _ ≤ exp 1 ^ s := by
      gcongr
      linarith only [Real.add_one_le_exp 1]
    _ ≤ _ := by
      rw [← Real.exp_nat_mul, mul_one, Real.exp_le_exp]
      exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) s

lemma primary_le : primary s p ≤ level s p :=
  Nat.le_of_dvd (NeZero.pos _) (primary_dvd_level s p)

section Multiples

def multiple (t : ℕ) (v : b → ℤ) : b → ℤ :=
  fun i => t * v i

lemma reduce_multiple (n t : ℕ) (v : b → ℤ) :
    reduce n (multiple t v) = fun i => t * (v i : ZMod n) := by
  funext i
  simp only [reduce, multiple, Int.cast_mul, Int.cast_natCast]

lemma norm_frac_multiple (n t : ℕ) (v : b → ℤ) (i : b) :
    ‖frac n (multiple t v) i‖ = t * ‖v i‖ / n := by
  simp [frac, multiple, Int.norm_eq_abs]

variable [Fintype b] [DecidableEq b]
    (P : GL b ℂ) (f : b → qbar) (v : b → ℤ)

lemma read_frac (n t : ℕ) :
    (refHom ∘ f) ⬝ᵥ (P.val *ᵥ frac n (multiple t v)) =
      (t / (n : ℂ)) * reading P f v := by
  have hf : frac n (multiple t v) = (t / (n : ℂ)) • (fun i => (v i : ℂ)) := by
    funext i
    simp only [frac, multiple, Int.cast_mul, Int.cast_natCast,
      Pi.smul_apply, smul_eq_mul]
    ring
  rw [hf, mulVec_smul, dotProduct_smul]
  rfl

lemma separation {n : ℕ} [NeZero n] {j k : ℕ} (h : j ≠ k) {a q : ℝ}
    (ha : a + log n ≤ q)
    (hr : exp q ≤ ‖reading P f v‖) :
    exp a ≤
      ‖(refHom ∘ f) ⬝ᵥ (P.val *ᵥ frac n (multiple j v)) -
       (refHom ∘ f) ⬝ᵥ (P.val *ᵥ frac n (multiple k v))‖ := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  rw [read_frac, read_frac, ← sub_mul, ← sub_div, div_mul_eq_mul_div,
    norm_div, norm_mul, Complex.norm_natCast]
  apply (le_div_iff₀ hn).mpr
  have h1 := Real.exp_le_exp.mpr ha
  rw [Real.exp_add, Real.exp_log hn] at h1
  refine h1.trans (hr.trans (le_mul_of_one_le_left (norm_nonneg _) ?_))
  have hd : 1 ≤ |(j : ℤ) - k| := by rw [le_abs]; omega
  rw [← Complex.ofReal_natCast j, ← Complex.ofReal_natCast k,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact_mod_cast hd

end Multiples

variable [Fintype b] [DecidableEq b]
    {P : GL b ℂ} {f : b → qbar} {e : b → ℤ}


lemma WorldBounds.graph_tiny (h : WorldBounds s p B b)
    {H : ℝ} (hH : H ≤ hcap s B)
    {σ : GQ} (hσ : conjHom σ ∘ f = refHom ∘ f)
    {i : b} (hi : exp (-(bits s B)) ≤ ‖(refHom ∘ f) i‖)
    (he : ∀ i, ‖e i‖ ≤ 2 ^ s)
    (htiny : ‖reading P f e‖ ≤ exp (-(precision s * B)))
    {g : GL b (ZMod ((cfg s p B)).n)}
    {l l' : Labels b (cfg s p B)}
    (t : Sample b (cfg s p B) → ℕ) (ht : ∀ a, t a ≤ primary s p)
    (ht' : ∀ a, g.val *ᵥ l a + reduce ((cfg s p B)).n (multiple (t a) e) = l' a) :
    Tiny (graph (cfg s p B) f l) (graph (cfg s p B) f l') P H σ g := by
  have hin : (refHom ∘ f) i ≠ 0 := norm_pos_iff.mp ((Real.exp_pos _).trans_le hi)
  have hf : f ≠ 0 := Function.ne_iff.mpr ⟨i, (map_ne_zero refHom).mp hin⟩
  intro u _
  let desired (a : Sample b (cfg s p B)) :=
    (graph (cfg s p B) f l).atPlace (conjHom σ) u a - P.val *ᵥ frac ((cfg s p B)).n (multiple (t a) e)
  choose v hv _ hnorm using fun a => correct (desired a) hin
  obtain ⟨u', hu'⟩ := graph_surj refHom l' hf hv
  refine ⟨u', fun a => multiple (t a) e, ht', ?_, ?_⟩
  · intro a j
    rw [norm_frac_multiple]
    apply le_trans _ h.tiny
    rw [cfg_n]
    gcongr
    · exact ht a
    · exact he j
  intro a j
  rw [hu']
  apply (hnorm a j).trans
  have hz := graph_dot (conjHom σ) u a
  rw [hσ] at hz
  unfold desired
  rw [dotProduct_sub, hz, zero_sub, read_frac,
      norm_div, norm_neg, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  have hn : 0 < (((cfg s p B)).n : ℝ) := Nat.cast_pos.mpr (NeZero.pos (level s p))
  have ht1 : (t a : ℝ) / ((cfg s p B)).n ≤ 1 :=
    (div_le_one hn).mpr (Nat.cast_le.mpr ((ht a).trans primary_le))
  calc
    _ ≤ (1 * exp (-(precision s * B))) / exp (-(bits s B)) := by gcongr
    _ ≤ _ := by
      rw [one_mul, ← Real.exp_sub, Real.exp_le_exp]
      have hstep : ((cfg s p B)).stepPrec H ≤ ((cfg s p B)).stepPrec (hcap s B) := by
        unfold Config.stepPrec
        gcongr
      linarith only [hstep, h.step]

lemma functional_ne {q : ℝ} (h : exp q ≤ ‖reading P f e‖) : f ≠ 0 := by
  intro hf
  have : reading P f e = 0 := by simp [reading, hf, dotProduct]
  rw [this, norm_zero] at h
  exact (Real.exp_pos q).not_ge h

variable {K : IntermediateField ℚ ℂ}

section
omit [DecidableEq b]

lemma Admissible.dim (a : Admissible s K B f e) : Fintype.card b ≤ s :=
  (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans a.dim_le

lemma Admissible.conj (a : Admissible s K B f e) {σ : GQ} (h : σ ∈ GK K) :
    conjHom σ ∘ f = refHom ∘ f := by
  funext i
  exact congrArg refHom ((mem_GK K).mp h _ (a.defined_over i))

lemma Admissible.valid (a : Admissible s K B f e) (h : WorldBounds s p B b)
    (l : Labels b (cfg s p B)) : (graph (cfg s p B) f l).Valid :=
  graph_valid (by
    linarith only [le_bits s a.height_ge, s_le_bits s a.height_ge, h.ten,
      a.height_ge, a.height_le, log_card_le a.dim h.valid.b_pos])

end
variable [NumberField K]

section
omit [DecidableEq b]

lemma Admissible.joint (a : Admissible s K B f e) :
    jointDegree f * affineHeight f ≤ bits s B := by
  have h : jointDegree f ≤ 2 ^ s := by
    rw [← jointDegree_map refHom f]
    exact (jointDegree_le_of_mem K a.defined_over).trans a.field_le
  exact mul_le_mul (by exact_mod_cast h) a.height_le (affineHeight_nonneg _) (by positivity)

lemma Admissible.norm_le (a : Admissible s K B f e) (i : b) :
    ‖refHom (f i)‖ ≤ exp (bits s B) :=
  (Emb.abv_le_affineHeight ⟨none, refHom⟩ (Set.finite_range f) i).trans
    (Real.exp_le_exp.mpr a.joint)

end

lemma Admissible.grid (a : Admissible s K B f e) (h : WorldBounds s p B b)
    (hP : GLBound (bits s B) P) {r U q : ℝ}
    (hr : r ≤ bits s B)
    (hq : (bits s B - U) + log (level s p) ≤ q)
    {v : b → ℤ}
    (hlift : ∀ i, ((cfg s p B)).D b * ‖v i‖ / level s p ≤ exp r)
    (hread : exp q ≤ ‖reading P f v‖)
    {W : Set (b → ZMod (level s p))}
    (hW : ∀ t : ℕ, (fun i => t * (v i : ZMod (level s p))) ∈ W) :
    ∃ l : Labels b (cfg s p B), (∀ x, l x ∈ W) ∧ (graph (cfg s p B) f l).GridAligned P r U := by
  obtain ⟨l, hm, hg⟩ := exists_good_graph hr
    (a.height_ge.trans (le_bits s a.height_ge))
    ((log_card_le a.dim h.valid.b_pos).trans (s_le_bits s a.height_ge))
    h.ten hP (functional_ne hread) a.norm_le (fun j => multiple j.val v)
    (fun j i => by
      rw [norm_frac_multiple]
      apply le_trans _ (hlift i)
      rw [cfg_n]
      gcongr
      exact j.isLt.le)
    (fun _ _ hj => separation _ _ _ (Fin.val_ne_of_ne hj) hq hread)
  refine ⟨l, fun x => ?_, hg⟩
  obtain ⟨j, hj⟩ := hm x
  rw [hj, reduce_multiple]
  exact hW _

lemma ordinary_grid {v : b → ℤ} (test : Test s p K P B f e v)
    (h : WorldBounds s p B b) (hP : GLBound (bits s B) P)
    {W : Set (b → ZMod (level s p))}
    (hW : ∀ t : ℕ, (fun i => t * (v i : ZMod (level s p))) ∈ W) :
    ∃ l : Labels b (cfg s p B), (∀ x, l x ∈ W) ∧ (graph (cfg s p B) f l).Good P := by
  obtain ⟨l, hm, hg⟩ := (admissible_of_test test).grid h hP
    (s_le_bits s test.height_ge) (U := ((cfg s p B)).ℓ) (q := -B) (by
      rw [cfg_ell]
      linarith only [le_bits s test.height_ge, test.height_ge, h.ell])
    (fun i => by
      have hn := Nat.cast_pos (α := ℝ) |>.mpr (NeZero.pos (level s p))
      apply le_trans _ (Real.one_le_exp (by positivity))
      rw [div_le_one hn, mul_comm]
      exact (mul_le_mul_of_nonneg_left h.grid (norm_nonneg _)).trans (test.lift_le i))
    test.separation hW
  exact ⟨l, hm, hg.good⟩

lemma WorldBounds.terminal (h : WorldBounds s p B b)
    (hf : f ≠ 0)
    {W : Set (b → ZMod (level s p))} (hw : W.ncard ≤ lastWidth s)
    {l : Labels b (cfg s p B)} (hm : ∀ a, l a ∈ W)
    (σ : GQ) (g : GL b (ZMod ((cfg s p B)).n)) :
    Terminal (graph (cfg s p B) f l) P σ g := by
  classical
  intro u _
  let normal := conjHom σ ∘ f
  let lift x := Layout.vals (g.val *ᵥ x)
  let response x := normal ⬝ᵥ (P.val *ᵥ frac ((cfg s p B)).n (lift x))
  refine ⟨fun a => lift (l a), normal ᵥ* P.val, W.toFinset.image response,
    fun a => Layout.reduce_vals _,
    fun a => (Layout.vals_bound _).mono (by unfold Config.frameBound; positivity), ?_, ?_, ?_⟩
  · intro h0
    apply postcomp_ne_zero (conjHom σ) hf
    have h1 := congrArg (· ᵥ* P⁻¹.val) h0
    simpa only [vecMul_vecMul, Units.mul_inv, vecMul_one, zero_vecMul] using h1
  · rw [Set.ncard_eq_toFinset_card'] at hw
    exact (Nat.cast_le.mpr (Finset.card_image_le.trans hw)).trans h.plane
  · intro a
    rw [← dotProduct_mulVec, P_sumPoint, dotProduct_add]
    unfold normal
    rw [graph_dot, zero_add]
    exact Finset.mem_image.mpr ⟨l a, Set.mem_toFinset.mpr (hm a), rfl⟩

variable {J : Type} [Fintype J] [DecidableEq J]

lemma WorldBounds.collapse (h : WorldBounds s p B b)
    {w : World b (cfg s p B) J} {gal : GK K →* GL b (ZMod (level s p))}
    (input : WorldInputs w gal)
    (a : Admissible s K B f e) (hf : f ≠ 0)
    (htiny : ‖reading (w.P false) f e‖ ≤ exp (-(precision s * B)))
    {d : ℕ} {W} (win : Win s p K gal e d W)
    {l : Labels b (cfg s p B)} (hm : ∀ x, l x ∈ W) :
    Collapse w (graph (cfg s p B) f l) d := by
  obtain ⟨i, hne : f i ≠ 0⟩ := Function.ne_iff.mp hf
  have hi : exp (-(bits s B)) ≤ ‖(refHom ∘ f) i‖ :=
    (Real.exp_le_exp.mpr (neg_le_neg a.joint)).trans
      (Emb.le_abv_affineHeight ⟨none, refHom⟩ (Set.finite_range f) hne)
  induction d generalizing W l with
  | zero =>
    rw [Win] at win
    rw [Collapse]
    refine ⟨input.valid, a.valid h _, input.localizes,
      (Often.fixing K).mono (mass_degree Module.finrank_pos a.field_le)
        (fun σ hσ => ⟨_, input.remarks ⟨σ, hσ⟩, h.terminal hf win hm σ _⟩)⟩
  | succ d ih =>
    rw [Win] at win
    rw [Collapse]
    refine ⟨input.valid, a.valid h _, .inl ⟨input.localizes, win.mono le_rfl ?_⟩⟩
    rintro σ ⟨hσ, W', win', hall⟩
    choose t ht ht' using fun x => hall (l x) (hm x)
    let l' : Labels b (cfg s p B) :=
      fun x => (gal ⟨σ, hσ⟩).val *ᵥ l x + reduce ((cfg s p B)).n (multiple (t x) e)
    have hm' (x) : l' x ∈ W' := by simpa only [l', reduce_multiple] using ht' x
    exact ⟨_, _, input.remarks ⟨σ, hσ⟩,
      h.graph_tiny input.capped (a.conj hσ) hi a.impulse_le htiny t ht (fun _ => rfl),
      ih win' hm'⟩

lemma depth_le {x : ℝ} (h : x ≤ exp ((s:ℝ)^2)) : x ≤ ((cfg s p B)).maxDepth := by
  change x ≤ exp (2 * (s:ℝ)^2)
  exact h.trans (Real.exp_le_exp.mpr (by linarith only [sq_nonneg (s:ℝ)]))

theorem WorldLaw.assemblyStep (m : MobilePrinciple)
    (scales : WorldScales) : WorldLaw := by
  obtain ⟨S, obstruction⟩ := m
  filter_upwards [scales, Filter.eventually_ge_atTop S] with s scale hs
  intro p B K _ b _ _ J _ _ _ w gal input good f e v test d hd W contain win
  have : Nonempty b := ⟨w.r⟩
  have a := admissible_of_test test
  have h := scale p test.prime_le B a.height_ge b a.dim
  obtain ⟨l, hm, hg⟩ := ordinary_grid test h
    ((input.valid.P_bound false).mono (s_le_bits s a.height_ge)) contain
  exact obstruction b _ hs h.valid J input.card_le w _ good hg d (depth_le hd)
    (h.collapse input a (functional_ne test.separation) test.tiny win hm)

end OAI.NumberTheory.Transcendence.LoopD
end
end
