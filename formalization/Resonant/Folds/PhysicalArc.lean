module
public import Resonant.Folds.Indices

@[expose] public noncomputable section
namespace Corner.Folds
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti Physical Nonlinear
open scoped ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {N : ℕ}
variable {B : Base N} {x y : E N} {f g : Field N} {u v w : X B} {h a : ℝ}
variable {φ : Field N} {μ : ℝ} {z : X B}
variable {K U : Set (E N)}
variable {p p' : Y B} {r : X B} {b : ℝ}


lemma Arc.realise (hg : Smooth B.d.closed g) (c : Arc (restricted B hg) (h^3) u v)
    (hp : reg (restricted B hg) (h^3,u,v)) (hh : 0 < h) (hf : ClassicalField B.d f)
    (hu : ∀ x : B.d.closed, f x = u x) (hφ : ∀ x : B.d.closed, φ x = v x)
    (W : Family N) (hr : c.Rep W)
    (hd : ∀ᶠ t in 𝓝 0, ∀ x ∈ B.d.closed, ContDiffAt ℝ ∞ (Function.uncurry W) (t,x)) :
    FoldArc (B.d.perturb g) h f φ := by
  obtain ⟨n,hn⟩ := c.indices hp hh hf hu g
  have hs := c.as_solution hg hr hd
  have he := c.rep_proj hr hu hφ
  have ht := ((((((((hr.and hd).and c.param_smooth).and c.cube_param).and c.proj).and
    (c.local_eq.mono (fun _ h => h.2.2.2.2.1))).and he).and hs).and hn)
  obtain ⟨δ,hδ,hδ'⟩ := Metric.eventually_nhds_iff.mp ht
  obtain ⟨ε,hε,hε'⟩ := c.unique hg hp hf hu hδ (W := W) (by
    intro t h
    have hx := hδ' (y := t) (by simpa [Real.dist_eq] using h)
    exact ⟨hx.1.1.1.1.1.1.1.1,hx.1.1.1.1.1.2,hx.1.1.1.1.2⟩)
  refine ⟨c.param,c.value,W,δ,hδ,ε,hε,n,c.param0 hh,?_,c.value0,c.param_deriv hp,
    c.deriv_at hp hr hφ,c.curvature_physical hp hf hu hφ,?_,?_,hε'⟩
  · intro x hx
    exact (hr.self_of_nhds ⟨x,hx⟩).trans (by rw [c.state0]; exact (hu ⟨x,hx⟩).symm)
  · exact (c.eigen_speed hp).trans (congrArg (2*·) (pair_cube hφ))
  · intro t h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,_⟩,_⟩,h₄⟩,h₅⟩,h₆⟩,h₇⟩ := hδ' (y := t)
      (by simpa [Real.dist_eq] using h)
    exact ⟨h₃,h₄,h₂,h₆,h₅,h₇ _ (sol_classical h₆) h₁⟩


end Corner.Folds

