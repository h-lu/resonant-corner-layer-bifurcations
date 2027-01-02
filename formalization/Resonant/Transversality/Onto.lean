module
public import Resonant.Transversality.Map
public import Resonant.Common.Series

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


structure Room (B : Base N) (U : Set (E N)) : Prop where
  op : IsOpen U
  sub : U ⊆ B.d.Ω
  ne : U.Nonempty

lemma dual (hU : Room B U) (hn : ∀ x : B.d.closed, ↑x ∈ U → (u-mean B) x ≠ 0)
    (ha : 0 < a) (he : equation a u (mean B) = 0)
    (l : X B →L[ℝ] ℝ) (hl : ∀ w, l (L a u w) = 0)
    (hd : ∀ w, Test B U w → l (variation u (mean B) w) = 0) :
    ∀ w, l w = 0 := by
  obtain ⟨v,hv,hl'⟩ := annihilator ha l.toLinearMap hl
  change ∀ x, l x = _ at hl'
  have hz : v = 0 := by
    apply vanish ha (eqn_first ha (show eqn a u 0 = 0 from he)) hv hU.op hU.sub hU.ne
    apply detect hU.sub hU.op
    intro w hw
    apply cancel_gap hU.sub hn _ (pair B v).continuous _ hw.supported
    intro r hr
    have h := hd r hr
    rw [variation,map_neg,map_smul,smul_eq_mul,hl',covector_S hv,neg_eq_zero] at h
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left two_ne_zero)).resolve_left ha.ne'
  simp [hl',hz,covector]

def spans (k b t : ℝ) (u z : X B) (π : Z →L[ℝ] X B) :=
  (diff k b z (u,t)).IsFredholm ∧
  (diff k b z (u,t)).range ⊔ Submodule.span ℝ (range (fun r : Z => variation u z (π r))) = ⊤

lemma spans_mean (hU : Room B U) (ht : Covers π U)
    (hn : ∀ x : B.d.closed, ↑x ∈ U → (u-mean B) x ≠ 0)
    (ha : 0 < k*t+b) (he : equation (k*t+b) u (mean B) = 0) :
    spans k b t u (mean B) π := by
  have hf := diff_fredholm ha u
  refine ⟨hf,onto_of_dual _ hf _ ?_⟩
  intro l hl hd
  apply dual hU hn ha he l
  · intro w
    simpa only [diff_apply,mul_zero,zero_smul,add_zero] using hl (w,0)
  · intro w hw
    obtain ⟨r,rfl⟩ := ht w hw
    exact hd r

lemma partial_eq (k b : ℝ) (z : X B) (π : Z →L[ℝ] X B) (q : X B × ℝ) (c : Z) :
    PartialX (family k b z π) (q,c) = diff k b (z+π c) q := rfl

lemma augmented_iff (k b t : ℝ) (u z : X B) (π : Z →L[ℝ] X B) (c : Z) :
    AugmentedOnto (family k b z π) (u,t) c ↔ spans k b t u (z+π c) π := by
  have h (v : Z) : deriv (fun r : ℝ => family k b z π ((u,t),c+r • v)) 0 =
      variation u (z+π c) (π v) := by
    simp only [family,path,map_add,map_smul,← add_assoc]
    exact (diff_mean ..).deriv
  simp only [AugmentedOnto,partial_eq,spans,h]

lemma augmented (hU : Room B U) (ht : Covers π U)
    (hp : Smooth B.d.closed p) (hz : z+π c = restricted B hp)
    (hn : ∀ x : B.d.closed, ↑x ∈ U → (u-(z+π c)) x ≠ 0)
    (ha : 0 < k*t+b) (he : equation (k*t+b) u (z+π c) = 0) :
    AugmentedOnto (family k b z π) (u,t) c := by
  rw [augmented_iff,hz]
  rw [hz] at hn he
  exact spans_mean (B := Common.replace B hp) (u := u) (π := π)
    ⟨hU.op,hU.sub,hU.ne⟩ ht hn ha he

end Corner.Transversality
