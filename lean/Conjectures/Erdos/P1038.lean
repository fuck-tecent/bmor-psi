import Conjectures.Erdos.P1038.Part031

/-
External proof source: Shouqiao Wang; plby/lean-proofs revision 8822f7ddef30fadbd92e1c6ab4ed897af356af5e.
Public snapshot: https://github.com/plby/lean-proofs/tree/8822f7ddef30fadbd92e1c6ab4ed897af356af5e
MIT License

Copyright (c) 2026 Shouqiao Wang

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

theorem adapter_filter_classical {α : Type*} (p : α → Prop)
    (d : DecidablePred p) (s : Multiset α) :
    @Multiset.filter α p d s =
      @Multiset.filter α p (fun x => Classical.propDecidable (p x)) s := by
  exact congrArg (fun d' : DecidablePred p => @Multiset.filter α p d' s)
    (Subsingleton.elim d (fun x => Classical.propDecidable (p x)))

theorem Conjectures.Erdos.P1038 :
(
letI := Classical.propDecidable;
ENNReal.ofReal (1834 / 1000 : ℝ) ≤
  ⨅ f : {f : Polynomial ℝ // f.Monic ∧ f ≠ 1 ∧
      (f.roots.filter fun x => x ∈ Set.Icc (-1 : ℝ) 1).card = f.natDegree},
    MeasureTheory.volume {x : ℝ | |f.1.eval x| < 1}
) := by
  classical
  have h : Erdos1038.MainTheorem := Erdos1038.mainTheorem
  rcases h with ⟨_, _, _, _, _, _, _, _, _, hLo, _, hInf, _⟩
  have hNum : (1834 / 1000 : ℝ) ≤ Erdos1038.L := by linarith
  have hRaw : ENNReal.ofReal (1834 / 1000 : ℝ) ≤ Erdos1038.infimumLength := by
    rw [hInf]
    exact ENNReal.ofReal_le_ofReal hNum
  refine le_iInf (fun f => ?_)
  have hf : Erdos1038.IsAdmissible f.1 := by
    unfold Erdos1038.IsAdmissible
    refine ⟨f.property.1, f.property.2.1, ?_⟩
    simpa only [adapter_filter_classical] using f.property.2.2
  have hInfLe : Erdos1038.infimumLength ≤ Erdos1038.sublevelVolume f.1 := by
    exact iInf_le
      (fun g : Erdos1038.AdmissiblePolynomial => Erdos1038.sublevelVolume g.1)
      (⟨f.1, hf⟩ : Erdos1038.AdmissiblePolynomial)
  simpa only [Erdos1038.sublevelVolume, Erdos1038.sublevelSet] using
    hRaw.trans hInfLe
