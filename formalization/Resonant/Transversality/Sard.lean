module
public import Resonant.Transversality.Compact

@[expose] public noncomputable section
namespace Corner.Transversality
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 550000
open scoped ContDiff
open MeasureTheory TopologicalSpace TauCeti Physical Nonlinear Folds
open scoped RealInnerProductSpace
variable {N : ℕ} {d : Data N} {B : Base N} {x y : E N} {D K U : Set (E N)} {p f g φ : Field N}
  {i j n M : ℕ} {a b k h r s t R C ε : ℝ} {u v w z : X B} {H : ℕ → ℝ}
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {π : Z →L[ℝ] X B} {c : Z}


def good (k b R : ℝ) (U : Set (E N)) (z : X B) :=
  ∀ q ∈ block k b R U z, Function.Surjective (diff k b z q)

lemma selected (k b : ℝ) (hR : 0 < R) (U : Set (E N)) (z : X B) (π : Z →L[ℝ] X B) :
    Selected univ univ (family k b z π) (fun c => block k b R U (z+π c)) := by
  refine ⟨fun _ _ _ h => ⟨mem_univ _,h.2.2.2.2⟩,?_⟩
  intro c _ A _ ht Q hQ
  exact block_compact hR (tendsto_const_nhds.add (π.continuous.continuousAt.tendsto.comp ht)) hQ

lemma regular (k b R : ℝ) (U : Set (E N)) (z : X B) (π : Z →L[ℝ] X B) :
    RegularParameters univ (family k b z π) (fun c => block k b R U (z+π c)) =
      {c | good k b R U (z+π c)} := by
  ext c
  simp only [RegularParameters,mem_ofPred_eq,partial_eq,good,mem_univ,true_and]

theorem open_good (B : Base N) (k b : ℝ) (hR : 0 < R) (U : Set (E N)) :
    IsOpen {z : X B | good k b R U z} := by
  let π := ContinuousLinearMap.id ℝ (X B)
  have h := Slice.regular_open isOpen_univ isOpen_univ (slices k b 0 π) (selected k b hR U 0 π)
  rw [regular] at h
  simpa only [π,ContinuousLinearMap.id_apply,zero_add] using h

def smoothValue (z : X B) := ∃ p, ∃ hp : Smooth B.d.closed p, z = restricted B hp

theorem dense_good (hU : Room B U) (ht : Covers π U)
    (hz : ∀ c, smoothValue (z+π c)) (k b : ℝ) (hR : 0 < R) (hε : 0 < ε) :
    ∃ c, good k b R U (z+π c) ∧ ‖c‖ < ε := by
  have h (c) (_ : c ∈ univ) (q) (hq : q ∈ block k b R U (z+π c)) :
      AugmentedOnto (family k b z π) q c := by
    obtain ⟨u,t⟩ := q
    obtain ⟨p,hp,he⟩ := hz c
    exact augmented hU ht hp he
      (fun x hx => ((inv_pos.mpr hR).trans_le (hq.2.2.2.1 x hx)).ne')
      ((inv_pos.mpr hR).trans_le hq.2.1.1) hq.2.2.2.2
  have hs := Slice.regular_dense isOpen_univ isOpen_univ (slices k b z π)
    (selected k b hR U z π) h (mem_univ (0:Z))
  rw [regular] at hs
  obtain ⟨c,hc,hc'⟩ := Metric.mem_closure_iff.mp hs ε hε
  exact ⟨c,hc,by simpa only [dist_zero_left] using hc'⟩

end Corner.Transversality
