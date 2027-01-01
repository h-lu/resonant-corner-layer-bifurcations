module
public import Resonant.Curve.Invariant

@[expose] public noncomputable section
namespace Corner.Curve
open Set Filter Topology Metric MeasureTheory TopologicalSpace Physical Outside
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 500000
variable {d : Data 2} {D : Set (E 2)} {T : Collar d}
  {x y w e : E 2} {f : Field 2} {g u : ℝ → E 2} {F : E 2 → E 2}
  {a b c r s t h ρ z : ℝ} {v : Normal}


def chart (d : Data 2) (g : ℝ → E 2) (p : ℝ × ℝ) := d.atR (g p.1) p.2

lemma chart_zero (d : Data 2) (g : ℝ → E 2) : chart d g 0 = g 0 := by
  simp [chart,Data.atR]

lemma chart_smooth (hd : Geometry d) (H : Along T F) (hg : Stream.Path F g)
    (hx : g 0 ∈ d.surface) : ContDiffAt ℝ ∞ (chart d g) 0 := by
  have hp := ((hg.smooth H.ready).comp (contDiff_fst (F := ℝ))).contDiffAt (x := 0)
  have hn : ContDiffAt ℝ ∞ (d.normal ∘ g ∘ (@Prod.fst ℝ ℝ)) 0 :=
    (Zoom.normal_inf hd hx).comp (f := g ∘ (@Prod.fst ℝ ℝ)) (0 : ℝ × ℝ) hp
  exact hp.add (contDiffAt_snd.smul hn)

lemma chart_deriv (hd : Geometry d) (H : Along T F) (hg : Stream.Path F g)
    (hx : g 0 ∈ d.surface) (p : ℝ × ℝ) :
    fderiv ℝ (chart d g) 0 p = p.1 • tangent d (g 0) + p.2 • d.normal (g 0) := by
  let v : ℝ × ℝ → E 2 := fun p => g p.1
  have h₁ := (hg 0).hasFDerivAt.comp (f := @Prod.fst ℝ ℝ) ((0,0):ℝ × ℝ) hasFDerivAt_fst
  have hv : DifferentiableAt ℝ v 0 := h₁.differentiableAt
  have hn := ((Zoom.normal_inf hd hx).differentiableAt (by simp)).comp (f := v) (0:ℝ × ℝ) hv
  change fderiv ℝ (v + (@Prod.snd ℝ ℝ) • (d.normal ∘ v)) 0 p = _
  have hs : DifferentiableAt ℝ (@Prod.snd ℝ ℝ) 0 := differentiableAt_snd
  rw [fderiv_add hv (hs.smul hn),fderiv_smul hs hn]
  change fderiv ℝ (g ∘ Prod.fst) ((0,0):ℝ × ℝ) p + _ = _
  rw [h₁.fderiv,hasFDerivAt_snd.fderiv]
  simp [v,H.agrees _ hx]

lemma independent (hd : Geometry d) (hx : x ∈ d.surface) (p : ℝ × ℝ)
    (hp : p.1 • tangent d x + p.2 • d.normal x = 0) : p = 0 := by
  have he := congrArg (fun w => ⟪d.normal x,w⟫) hp
  simp only [inner_add_right,real_inner_smul_right,perp,real_inner_self_eq_norm_sq,
    normal_norm hd hx,one_pow,mul_one,mul_zero,zero_add,inner_zero_right] at he
  rw [he,zero_smul,add_zero] at hp
  exact Prod.ext ((smul_eq_zero.mp hp).resolve_right (moving hd hx)) he


end Corner.Curve
