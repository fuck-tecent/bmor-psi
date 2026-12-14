import Mathlib
import Conjectures.Erdos.MerelProjectorTorsion.MaxChart
import Conjectures.Erdos.MerelProjectorTorsion.Displacement
import Conjectures.Erdos.MerelProjectorTorsion.ChartBridge
import Conjectures.Erdos.MerelProjectorTorsion.PackingChart

open CategoryTheory AlgebraicGeometry

namespace MPTLocalCompact

set_option maxHeartbeats 2000000 in
lemma complex_count {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    (X : Over (Spec (CommRingCat.of K))) [IsProper X.hom]
    (G : ∀ Y : Over (Spec (CommRingCat.of K)), AddCommGroup (Y ⟶ X))
    (hG : ∀ (Y Z : Over (Spec (CommRingCat.of K))) (f : Y ⟶ Z) (u v : Z ⟶ X),
      f ≫ (@Add.add _ (G Z).toAdd u v) =
      @Add.add _ (G Y).toAdd (f ≫ u) (f ≫ v))
    (g n : ℕ) (hd : topologicalKrullDim X.left = g) (hn : 2 ≤ n)
    (hfin : let _ := G (test (chartBase K)); Finite {x : Pt (chartBase K) X // n • x = 0})
    (hsur : let _ := G (test (chartBase K)); Function.Surjective (fun x : Pt (chartBase K) X => n • x)) :
    let _ := G (test (chartBase K))
    Nat.card {x : Pt (chartBase K) X // n • x = 0} = n^(2*g) := by
  classical
  let κ := chartBase K
  let _ : AddCommGroup (Pt κ X) := G (test κ)
  obtain ⟨A,_c,_nt,_alg,_ft,j,hjopen,hj,hd'⟩ := MPTLocalChart.maxChart X g hd
  let D := X.left.affineOpenCover
  let t : Spec C := Classical.arbitrary _
  let y := (0 : Pt κ X).left t
  let j₀ : Spec (D.X (D.idx y)) ⟶ X.left := D.f (D.idx y)
  have hr : Set.range (0 : Pt κ X).left ⊆ Set.range j₀ := by
    rintro _ ⟨u,rfl⟩
    have uniq : ∀ a b : Spec C, a = b := fun _ _ => Subsingleton.elim _ _
    rw [uniq u t]
    exact D.covers y
  obtain ⟨e,he⟩ := liftToAffine j₀ (0 : Pt κ X).left hr
  obtain ⟨E,hE⟩ := spanning X j₀
  exact MPTLocalPacking.of_chart (K := K) (A := A) hd' (mk X j hj)
    (mk_injective X j hj) n hn hfin hsur (fun t => {x | Near κ X j₀ E e t x})
    (near_mono κ X j₀ E e)
    (fun _ ht => near_cover κ X j₀ E G hG 0 e he ht)
    (chart_cover X j hj G hG)
    (chart_forward X j hj G hG j₀ hE e he)
    (chart_reverse X j hj G hG j₀ hE e he)
    (sub_control κ X G hG j₀ hE e he)
    (ker_iso κ X G hG j₀ hE e he n hn)
    (ker_expand κ X G hG j₀ hE e he n hn)

end MPTLocalCompact
