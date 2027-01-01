module
public import Resonant.Passage.Projected
public import Resonant.Locality.Tube
@[expose] public noncomputable section
namespace Corner.Passage
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Crossing
variable {N : ℕ} {d : Data N} {D : Set (E N)} {v : Normal} {U : Family N}
  {x y : E N} {ψ f : Field N} {χ : Line} {a b c r s t h C ε : ℝ}
  {H l : ℕ → ℝ} {Ψ : ℕ → Field N} {L γ : ℝ}

lemma alpha_cont (v : Normal) (hd : Geometry d) (hl : Label d D) :
    ContinuousOn (alpha v d) D := by
  have hk : ContinuousOn d.κ D := fun y hy =>
    (smooth_grad (k := ∞) ((hd.gap_smooth _ (hl.1 hy).1).of_le
      (by simp))).continuousAt.norm.continuousWithinAt
  exact continuousOn_const.mul (hk.rpow_const fun y hy => Or.inl (hd.positive y (hl.1 hy)).ne')

lemma mass (f : Field N) (D : Set (E N)) :
    surfacePair D f f = ∫ y in D, (f y)^2 ∂area N := by simp [surfacePair,sq]

lemma sandwich (hd : Geometry d) (hl : Label d D)
    (hx : IsMinOn (alpha v d) D x) (hy : IsMaxOn (alpha v d) D y)
    (hp : 0 < surfacePair D f f) (b : ℝ) :
    (∫ z in D, (alpha v d z + b)*(f z)^2 ∂area N) ∈
      Icc ((alpha v d x + b)*surfacePair D f f) ((alpha v d y + b)*surfacePair D f f) := by
  rw [mass] at *
  have hi : IntegrableOn (fun y => (f y)^2) D (area N) := by
    by_contra hf
    exact hp.ne' (integral_undef hf)
  have hc := Locality.label_compact hd hl
  have hj := IntegrableOn.continuousOn_mul ((alpha_cont v hd hl).add
    (continuousOn_const (c := b))) hi hc
  rw [mem_Icc,← integral_const_mul,← integral_const_mul]
  exact ⟨setIntegral_mono_on (hi.const_mul _) hj hc.measurableSet fun z hz =>
    mul_le_mul_of_nonneg_right (add_le_add_left (hx hz) _) (sq_nonneg _),
    setIntegral_mono_on hj (hi.const_mul _) hc.measurableSet fun z hz =>
    mul_le_mul_of_nonneg_right (add_le_add_left (hy hz) _) (sq_nonneg _)⟩


end Corner.Passage
