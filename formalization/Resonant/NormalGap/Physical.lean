module
public import Resonant.NormalGap.Scale
public import Resonant.Velocity.Scales

@[expose] public noncomputable section
namespace Corner.NormalGap
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 470000
variable {V f g w φ : Line} {v : Normal} {r s t a b c h q M L R δ ε γ : ℝ}
  {n : ℕ} {j : LineJet}
open Physical Outside Compression Velocity
variable {N : ℕ} {d : Data N} {D : Set (E N)} {x y : E N} {T : Collar d}
  {u ψ : Field N} {U : Family N} {χ η : Line} {B C A c₀ l : ℝ}
def bare (v : Normal) (d : Data N) (h : ℝ) (y : E N) (r : ℝ) :=
  fiber v d y (r/h) / Real.sqrt h

lemma bare_eq (hd : Geometry d) (hy : y ∈ d.surface) (h : ℝ) (v : Normal) :
    bare v d h y = Dilation.scale (Zoom.root d y / h) v.φ := by
  have hp := hd.positive _ hy
  have hs : Real.sqrt (Zoom.root d y) = d.κ y ^ (1/6:ℝ) := by
    rw [Zoom.root,Real.sqrt_eq_rpow,← Real.rpow_mul hp.le]
    norm_num
  funext r
  rw [bare,fiber,Dilation.scale,Real.sqrt_div (root_pos hd hy).le,hs,
    show Zoom.root d y / h * r = Zoom.root d y * (r/h) by ring]
  change _ * v.φ (Zoom.root d y * _) / _ = _
  ring

lemma shape_eq : shape v d χ h y r = χ r * bare v d h y r := by
  rw [shape,bare,mul_div_assoc]

def penalty (D : Set (E N)) (y : E N) (M : ℝ) := if y ∈ D then M else 0

def normalForm (v : Normal) (d : Data N) (D : Set (E N)) (h : ℝ) (y : E N) (f : Line) :=
  ∫ r, h^2 * deriv f r ^ 2 + 2 * W₀ v d D y (r/h) * f r ^ 2

lemma point_gap (hd : Geometry d) (hl : Label d D) (hy : y ∈ d.surface) (hh : 0 < h)
    (hlow : Inequality v.lower v.φ γ M) (hup : Inequality v.upper v.φ γ 0)
    (hf : ContDiff ℝ 1 f) (hk : HasCompactSupport f) :
    Zoom.root d y ^ 2 * (γ * (∫ r, f r ^ 2) -
      penalty D y M * (∫ r, f r * bare v d h y r)^2) ≤ normalForm v d D h y f := by
  rw [bare_eq hd hy h,normalForm,Zoom.W_value hd hl hy,← root_sq hd hy,penalty]
  by_cases hx : y ∈ D
  · rw [ite_eq_left hx,ite_eq_left hx]
    exact hlow.physical (root_pos hd hy) hh hf hk
  rw [ite_eq_right hx,ite_eq_right hx]
  exact hup.physical (root_pos hd hy) hh hf hk

structure Gap (v : Normal) (d : Data N) (D : Set (E N)) (γ M : ℝ) : Prop where
  pos : 0 < γ
  cost : 0 < M
  bound : ∀ y ∈ d.surface, ∀ h > 0, ∀ f, ContDiff ℝ 1 f → HasCompactSupport f →
    γ * (∫ r, f r ^ 2) - penalty D y M * (∫ r, f r * bare v d h y r)^2 ≤
      normalForm v d D h y f

theorem gap (hv : Calibrated v) (hd : Geometry d) (hl : Label d D) :
    ∃ γ M, Gap v d D γ M := by
  obtain ⟨γ,hγ,hlow,hup⟩ := both hv
  have hc : ContinuousOn (Zoom.root d) d.surface :=
    fun _ hy => (Zoom.kappa_around hd hy).self_of_nhds.2.continuousAt.continuousWithinAt
  obtain ⟨a,ha,h₁⟩ := RefBuild.compact_lower hd.surface_compact hc (fun _ => root_pos hd)
  obtain ⟨b,hb,h₂⟩ := RefBuild.compact_upper hd.surface_compact hc
  have hp := hv.a_pos
  refine ⟨a^2 * γ,b^2 * (γ+v.a),by positivity,by positivity,?_⟩
  intro y hy h hh f hf hk
  refine le_trans ?_ (point_gap hd hl hy hh hlow hup hf hk)
  have hu := pow_le_pow_left₀ (root_pos hd hy).le (h₂ _ hy) 2
  have hv' := pow_le_pow_left₀ ha.le (h₁ _ hy) 2
  rw [mul_sub,← mul_assoc,← mul_assoc]
  refine sub_le_sub (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hv' hγ.le) (integral_nonneg fun _ => sq_nonneg _)) ?_
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  by_cases hx : y ∈ D
  · simp only [penalty,ite_eq_left hx]
    exact mul_le_mul_of_nonneg_right hu (by positivity)
  simp [penalty,hx]



lemma bare_mass (hv : Calibrated v) (hd : Geometry d) (hy : y ∈ d.surface) (hh : 0 < h) :
    (∫ t, bare v d h y t ^ 2) = 1 := by
  rw [bare_eq hd hy h,Dilation.square (div_pos (root_pos hd hy) hh),hv.mode.2.2.1]

lemma bare_mem (hv : Calibrated v) (hd : Geometry d) (hy : y ∈ d.surface) (hh : 0 < h) :
    MemLp (bare v d h y) 2 volume := by
  rw [bare_eq hd hy h]
  exact Dilation.mem (div_pos (root_pos hd hy) hh) hv.mode.mem


end Corner.NormalGap
