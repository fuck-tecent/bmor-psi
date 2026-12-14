import Mathlib
import Conjectures.Erdos.MerelEndomorphismInvariance.Sequence

namespace EIDLocalSeparated

open Filter
open scoped Topology

variable {G : Type} [AddCommGroup G]

private lemma pull_small (B : ℝ → Set G) (p : ℕ)
    (hs : Function.Surjective (fun x : G => p • x))
    (b r : ℝ) (hb : 1 ≤ b) (hr : 0 < r)
    (hback : ∀ t : ℝ, 0 < t → t ≤ r → ∀ x : G, p • x ∈ B t →
       ∃ y : G, p • y = 0 ∧ x-y ∈ B (t/b))
    (m : ℕ) (x : G) (hx : p^m • x ∈ B r) :
    ∃ y : G, p^m • y = 0 ∧ x-y ∈ B (r/b^m) := by
  have hb' : 0 < b := lt_of_lt_of_le one_pos hb
  induction m generalizing x with
  | zero => exact ⟨0,by simp,by simpa using hx⟩
  | succ m ih =>
    rw [pow_succ, mul_smul] at hx
    obtain ⟨y,hy,he⟩ := ih _ hx
    obtain ⟨z,hz⟩ := hs y
    change p • z = y at hz
    have hsmall : p • (x-z) ∈ B (r/b^m) := by rw [smul_sub,hz]; exact he
    obtain ⟨w,hw,hw'⟩ := hback _ (by positivity)
      (div_le_self hr.le (one_le_pow₀ hb)) _ hsmall
    refine ⟨z+w, ?_, ?_⟩
    · rw [pow_succ,mul_smul,smul_add,hz,hw,add_zero,hy]
    · rw [show r / b^(m+1) = (r / b^m) / b by rw [pow_succ]; field_simp,
        ← sub_sub]
      exact hw'

set_option maxHeartbeats 1400000 in
lemma extinguish (B : ℝ → Set G) (mono : Monotone B)
    (cov : ∀ t : ℝ, 0 < t → ∃ F : Finset G, ∀ x : G, ∃ a ∈ F, x-a ∈ B t)
    (hsub : ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧
      ∀ t : ℝ, 0 < t → t ≤ ρ → ∀ x ∈ B t, ∀ y ∈ B t, x-y ∈ B (C*t))
    (hs : ∀ n : ℕ, 1 ≤ n → Function.Surjective (fun x : G => n • x))
    (hback : ∃ r b : ℝ, 0 < r ∧ 1 < b ∧
      ∀ t : ℝ, 0 < t → t ≤ r → ∀ x : G, (3 : ℕ) • x ∈ B t →
         ∃ y : G, (3 : ℕ) • y = 0 ∧ x-y ∈ B (t/b))
    (f : G →+ G) (hf : ∀ n : ℕ, ∀ x : G, (3^n : ℕ) • x = 0 → f x = 0)
    (hcl : ∀ w : G, w ≠ 0 → ∃ t : ℝ, 0 < t ∧ ∀ x ∈ B t, f x ≠ w)
    (x : G) : f x = 0 := by
  classical
  by_contra hx
  obtain ⟨r,b,hr,hb,back⟩ := hback
  obtain ⟨ρ,C,hρ,hC,sub⟩ := hsub
  let δ := min ρ (r/C)
  have hp : 0 < δ := lt_min hρ (div_pos hr hC)
  obtain ⟨F,hF⟩ := cov δ hp
  let k := F.card+1
  obtain ⟨v,hv⟩ := hs k.factorial (Nat.factorial_pos k) x
  change k.factorial • v = x at hv
  let y (i : Fin k) := i.val • v
  have sep (i j : Fin k) (h : i.val < j.val) : f (y i) ≠ f (y j) := by
    intro hij
    obtain ⟨a,ha⟩ := Nat.dvd_factorial (show 0 < j.val - i.val by omega)
      (show j.val - i.val ≤ k by omega)
    have he : (j.val - i.val) • f v = 0 := by
      have hh : (j.val-i.val) • f v + i.val • f v = j.val • f v := by
        rw [← add_smul,Nat.sub_add_cancel h.le]
      have hh' : i.val • f v = j.val • f v := by
        simpa only [y,map_nsmul] using hij
      exact add_right_cancel ((hh.trans hh'.symm).trans (zero_add _).symm)
    apply hx
    rw [← hv,map_nsmul,ha,mul_comm,mul_smul,he,smul_zero]
  have sep' (i j : Fin k) (h : i ≠ j) : f (y i-y j) ≠ 0 := by
    rw [map_sub,sub_ne_zero]
    rcases lt_or_gt_of_ne h with h'|h'
    · exact sep i j h'
    · exact (sep j i h').symm
  have tend : Tendsto (fun m : ℕ => r / b^m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt hb)
  have cut : ∀ᶠ m : ℕ in atTop, ∀ i j : Fin k, i ≠ j →
      ∀ z ∈ B (r / b^m), f z ≠ f (y i-y j) := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases h : i = j
    · exact Eventually.of_forall fun _ hn => (hn h).elim
    obtain ⟨t,ht,ht'⟩ := hcl _ (sep' i j h)
    exact (tend.eventually (eventually_lt_nhds ht)).mono fun _ hm _ z hz => ht' z (mono hm.le hz)
  obtain ⟨m,hm⟩ := cut.exists
  choose u hu hu' using fun i : Fin k => hF ((3^m : ℕ) • y i)
  let box : Fin k → F := fun i => ⟨u i,hu i⟩
  have inj : Function.Injective box := by
    intro i j h
    by_contra hn
    have he : u i = u j := congrArg Subtype.val h
    have hsmall := sub δ hp (min_le_left _ _) _ (hu' i) _ (hu' j)
    rw [he,sub_sub_sub_cancel_right,← smul_sub] at hsmall
    have hle : C*δ ≤ r := by
      rw [mul_comm]
      exact (le_div_iff₀ hC).mp (min_le_right _ _)
    obtain ⟨z,hz,hz'⟩ := pull_small B 3 (hs 3 (by decide)) b r hb.le hr back m
      (y i - y j) (mono hle hsmall)
    exact hm i j hn _ hz' (by rw [map_sub f (y i-y j) z,hf m z hz,sub_zero])
  have hc := Fintype.card_le_of_injective box inj
  rw [Fintype.card_fin,Fintype.card_coe] at hc
  exact (Nat.not_succ_le_self F.card) hc

lemma torsion_const {ι : Type*}
    (hs : Function.Surjective (fun x : G => (3 : ℕ) • x))
    (z : ι → ℕ → G →+ G)
    (dz : ∀ i, ∃ j, ∀ n : ℕ, ∀ x : G, z i (n+1) x = z i n x + (3 : ℕ) • z j n x)
    (i : ι) (m : ℕ) (hm : 0 < m) (hp : ∀ n : ℕ, z i (n+m) = z i n)
    (k : ℕ) (x : G) (hx : (3^k : ℕ) • x = 0) : z i 1 x = z i 0 x := by
  classical
  let W : Set G := {a | ∃ n : ℕ, (3^n : ℕ) • a = 0}
  let T := AddSubgroup.closure W
  have base (a : G) (ha : a ∈ T) : a ∈ W := by
    apply AddSubgroup.closure_induction (p := fun t _ => t ∈ W) _ _ _ _ ha
    · exact fun _ h => h
    · exact ⟨0,smul_zero _⟩
    · intro b c _ _ hb hc
      obtain ⟨r,hr⟩ := hb
      obtain ⟨s,hs'⟩ := hc
      refine ⟨r+s,?_⟩
      rw [smul_add,pow_add,mul_smul _ _ c,hs',smul_zero,mul_comm,mul_smul,hr,smul_zero,zero_add]
    · intro b _ hb
      obtain ⟨r,hr⟩ := hb
      exact ⟨r,by rw [smul_neg,hr,neg_zero]⟩
  have sur (a : T) : ∃ b : T, (3 : ℕ) • b = a := by
    obtain ⟨b,hb⟩ := hs a
    change (3 : ℕ) • b = a.val at hb
    obtain ⟨s,hs'⟩ := base a a.property
    have mem : b ∈ W := ⟨s+1,by rw [pow_succ,mul_smul,hb,hs']⟩
    exact ⟨⟨b,AddSubgroup.subset_closure mem⟩,Subtype.ext hb⟩
  let v := fun j n => (z j n).comp T.subtype
  have step (j : ι) : ∃ l, ∀ n, v j (n+1) = v j n + (3 : ℕ) • v l n := by
    obtain ⟨l,h⟩ := dz j
    exact ⟨l,fun n => AddMonoidHom.ext fun a => h n a⟩
  have can (w : T →+ G) (hw : (3 : ℕ) • w = 0) : w = 0 := by
    apply AddMonoidHom.ext
    intro a
    obtain ⟨b,rfl⟩ := sur a
    rw [map_nsmul]
    exact DFunLike.congr_fun hw b
  have sep (w : T →+ G) (hw : ∀ r : ℕ, ∃ u, w = (3^r : ℕ) • u) : w = 0 := by
    apply AddMonoidHom.ext
    intro a
    obtain ⟨r,hr⟩ := base a a.property
    have he : (3^r : ℕ) • a = 0 := Subtype.ext hr
    obtain ⟨u,hu⟩ := hw r
    rw [hu]
    change (3^r : ℕ) • u a = 0
    rw [← map_nsmul,he,map_zero]
  have eq := sequence_constant v step can sep i m hm (fun n => by unfold v; rw [hp])
  let a : T := ⟨x,AddSubgroup.subset_closure (show x ∈ W from ⟨k,hx⟩)⟩
  exact DFunLike.congr_fun eq a

end EIDLocalSeparated
