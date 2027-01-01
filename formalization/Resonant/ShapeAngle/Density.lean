module
public import Resonant.Curve.Smooth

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

def density (P : Revolution) (ρ t : ℝ) := ‖deriv (P.γ ρ) t‖ / P.γ ρ t 0
def angle (P : Revolution) (ρ t : ℝ) := ρ * ∫ x in (0:ℝ)..t, density P ρ x
def inverse (P : Revolution) (ρ : ℝ) := Function.invFun (angle P ρ)

lemma vertical {F : ℝ → ℝ → Z} (hf : ContDiffAt ℝ ∞ (Function.uncurry F) (ρ,t)) :
    deriv (F ρ) t = fderiv ℝ (Function.uncurry F) (ρ,t) (0,1) := by
  have h := (hf.differentiableAt (by simp)).hasFDerivAt.comp (f := fun x => (ρ,x)) t
    ((hasFDerivAt_const (𝕜 := ℝ) ρ t).prodMk (hasFDerivAt_id t))
  exact h.hasDerivAt.deriv

lemma derivative {F : ℝ → ℝ → Z} (ho : IsOpen K) (hf : SmoothPeriodic K F) :
    SmoothPeriodic K (fun ρ => deriv (F ρ)) := by
  intro ρ hρ
  refine ⟨?_,fun t => ?_⟩
  · intro t
    have hd : DifferentiableAt ℝ (F ρ) (t + period) :=
      (((hf ρ hρ).2 _).comp (f := fun x => (ρ,x)) _ (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
    have he := hd.hasDerivAt.scomp t ((hasDerivAt_id' t).add_const period)
    simpa only [Function.comp_def,one_smul,(hf ρ hρ).1 _] using he.deriv.symm
  have hs := (((hf ρ hρ).2 t).fderiv_right (m := ∞) (by simp)).clm_apply
    (contDiffAt_const (c := ((0,1):ℝ × ℝ)))
  apply hs.congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.eventually (ho.mem_nhds hρ)] with p hp
  exact vertical ((hf _ hp).2 _)

lemma pos (hf : TorusFamily P) (hr : ρ ∈ P.I) : 0 < ρ := hf.2.2.1 hr

lemma regular (hf : TorusFamily P) (hr : ρ ∈ P.I) (t : ℝ) :
    deriv (P.γ ρ) t ≠ 0 ∧ 0 < P.γ ρ t 0 :=
  (hf.2.2.2.2.2.2 ρ hr).1.2.1 t

lemma positive (hf : TorusFamily P) (hr : ρ ∈ P.I) (t : ℝ) : 0 < density P ρ t :=
  div_pos (norm_pos_iff.mpr (regular hf hr t).1) (regular hf hr t).2

lemma smooth (hf : TorusFamily P) : SmoothPeriodic P.I (density P) := by
  have hg := hf.2.2.2.1
  have hd := derivative hf.1 hg
  intro ρ hr
  refine ⟨fun t => ?_, fun t => ?_⟩
  · unfold density
    rw [(hg _ hr).1 t]
    exact congrArg (fun y : E 2 => ‖y‖ / P.γ ρ t 0) ((hd _ hr).1 t)
  exact (((hd ρ hr).2 t).norm ℝ (regular hf hr t).1).div
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff.contDiffAt.comp _ ((hg ρ hr).2 t))
    (regular hf hr t).2.ne'

end Corner.ShapeAngle
