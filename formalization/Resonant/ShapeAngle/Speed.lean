module
public import Resonant.ShapeAngle.Inverse

@[expose] public noncomputable section
namespace Corner.ShapeAngle
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {v : Normal} {M : Cylinder} {P : Revolution} {Y : ℝ → Cylinder}
  {F G : ℝ → Line} {f g : Line} {a b x h c r s u t C B ε δ ρ η : ℝ}
  {n m j i : ℕ} {K : Set ℝ} {W : ShapeJets} {p : ℝ × ℝ}
  {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

lemma inverse_smooth (hf : TorusFamily P) (hr : ρ ∈ P.I) :
    ContDiff ℝ ∞ (inverse P ρ) := contDiff_iff_contDiffAt.mpr fun x =>
  (regular_inverse hf hr x).comp (f := fun x => (ρ,x)) x (contDiffAt_const.prodMk contDiffAt_id)

lemma rate (hf : TorusFamily P) (hr : ρ ∈ P.I) (x : ℝ) :
    HasDerivAt (inverse P ρ) ((ρ*density P ρ (inverse P ρ x))⁻¹) x := by
  have hd := (inverse_smooth hf hr).differentiable (by simp) x
  have hc := (angle_deriv hf hr _).comp x hd.hasDerivAt
  rw [show angle P ρ ∘ inverse P ρ = id by funext y; exact right hf hr y] at hc
  have he := hc.unique (hasDerivAt_id x)
  rw [← eq_inv_of_mul_eq_one_right he]
  exact hd.hasDerivAt

lemma forward (hf : TorusFamily P) (hr : ρ ∈ P.I) (x : ℝ) :
    0 < deriv (inverse P ρ) x := by
  rw [(rate hf hr x).deriv]
  exact inv_pos.mpr (mul_pos (pos hf hr) (positive hf hr _))

def pull (P : Revolution) (F : ℝ → ℝ → Z) (ρ : ℝ) := F ρ ∘ inverse P ρ

lemma pulled (hf : TorusFamily P) {F : ℝ → ℝ → Z} (hF : SmoothPeriodic P.I F) :
    SmoothPeriodic P.I (pull P F) := by
  intro ρ hr
  refine ⟨fun x => ?_,fun x => ?_⟩
  · simp only [pull,Function.comp_apply,shift hf hr,(hF ρ hr).1 _]
  exact ((hF ρ hr).2 _).comp (f := fun q : ℝ × ℝ => (q.1,inverse P q.1 q.2))
    (ρ,x) (contDiffAt_fst.prodMk (regular_inverse hf hr x))

def radius (P : Revolution) (ρ x : ℝ) := pull P P.γ ρ x 0

lemma positive_radius (hf : TorusFamily P) (hr : ρ ∈ P.I) (x : ℝ) : 0 < radius P ρ x :=
  (regular hf hr _).2

lemma radius_smooth (hf : TorusFamily P) : SmoothPeriodic P.I (radius P) := by
  have h := pulled hf hf.2.2.2.1
  intro ρ hr
  exact ⟨fun x => congrArg (fun w : E 2 => w 0) ((h _ hr).1 x),fun x =>
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff.contDiffAt.comp _ ((h ρ hr).2 x)⟩

lemma speed (hf : TorusFamily P) (hr : ρ ∈ P.I) (x : ℝ) :
    ‖deriv (pull P P.γ ρ) x‖ = radius P ρ x / ρ := by
  have hd := ((slice hf.2.2.2.1 hr).differentiable (by simp) (inverse P ρ x)).hasDerivAt
  have hc := hd.scomp x (rate hf hr x)
  rw [pull,hc.deriv,norm_smul,Real.norm_of_nonneg
    (inv_pos.mpr (mul_pos (pos hf hr) (positive hf hr _))).le]
  unfold density radius pull
  rw [Function.comp_apply]
  have hp := (regular hf hr (inverse P ρ x)).2
  have hn := norm_pos_iff.mpr (regular hf hr (inverse P ρ x)).1
  have hr' := pos hf hr
  field_simp

end Corner.ShapeAngle
