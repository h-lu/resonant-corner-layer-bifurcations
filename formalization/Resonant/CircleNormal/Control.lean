module
public import Resonant.CircleNormal.Regular

@[expose] public noncomputable section
namespace Corner.CircleNormal
open Set Filter Topology MeasureTheory Metric
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
open MovingJet RadialJet BlockSpeed
variable {k n m j l : ℕ} {x y u w : E k} {Φ Ψ : E k → ℝ} {F G Q : E k → E k}
    {a b c d s t r A B C H ε δ η ρ p : ℝ} {J K : E k →L[ℝ] E k} {tor : Bool}
variable {θ φ ρ₀ ν : E 1} {z w₀ : E 2} {R : ℝ}
open CircleFrame PhaseFiber PhaseAtlas RootAnnulus
variable {v u₀ : E 1} {W₀ F₀ G₀ : E 2 → E 2} {Φ₀ : E 2 → ℝ} {γ : E 1 → E 1}

open DilateField (base)

lemma compression (hR : 0 < R) (hs : 4*b*R^2 = a) (θ y : E 1) :
    (circle R).proj θ (fderiv ℝ (base (radial b) (-a)) ((circle R).center θ)
      ((circle R).inc θ y)) = scalar 1 (2*a) y := by
  rw [DilateField.fderiv_base _ (smooth_radial b),_root_.add_apply,scalar_apply,
    deriv_radial,size hR,hs,← add_assoc,← add_smul,neg_add_cancel,zero_smul,zero_add]
  apply line.injective
  change line (proj θ ((8*b*⟪R • dir θ,normal θ y⟫) • R • dir θ)) =
    line ((2*a) • y)
  rw [proj_line,normal_apply,real_inner_smul_left,real_inner_smul_right,real_inner_smul_right,
    real_inner_smul_right,real_inner_self_eq_norm_sq,norm_dir,map_smul,smul_eq_mul,← hs]
  ring

lemma control (ha : 0 < a) (hb : 0 < b) :
    PhaseFiber.Control (circle (radius a b)) (base (radial b) (-a)) (scalar 1 (2*a))
      (radius a b) a := by
  have hR := RootAnnulus.positive ha hb
  have hs := RootAnnulus.square ha hb
  refine ⟨ha,hR,fun θ => (size hR θ).le,?_,?_,?_,compression hR hs⟩
  · exact (scalar 2 (-a)).contDiff.add (smooth_radial b)
  · intro θ
    rw [radial_form,size hR,hs,neg_add_cancel,zero_smul]
  · intro y
    rw [scalar_apply,norm_smul,Real.norm_of_nonneg (by positivity)]

lemma robust (ha : 0 < a) : Robust (scalar 1 (2*a)) a 0 := by
  intro M hM he
  exact NearZero.positive hM (by positivity : 0 < 2*a) (by linarith)

end Corner.CircleNormal
