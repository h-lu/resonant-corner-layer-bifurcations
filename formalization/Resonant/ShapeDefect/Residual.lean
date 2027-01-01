module
public import Resonant.ShapeDefect.Series

@[expose] public noncomputable section
namespace Corner.ShapeDefect
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {v : Normal} {M : Cylinder} {P : Revolution} {Y : ℝ → Cylinder}
  {F G U : (ℝ × ℝ) → Line} {f g : Line} {a b x h c r s u t C B ε δ ρ η : ℝ}
  {n m j i : ℕ} {K : Set ℝ} {W : ShapeJets} {p : ℝ × ℝ}
  {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
open NormalODE ShapeAngle
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {O : Set X} {H J : X → Line} {b₀ b₁ : X → ℝ} {m₀ m₁ : ℤ}
  {V : Line}
open ShapeODE
variable {E₀ E₁ E₂ : Plane → ℝ → Line} {A : ℝ → Line} {I : Set ℝ} {S : ℕ → Profile}
open ShapeTaylor
open ShapeMetric (radial_curvature radial_linear radial_second curvature linear second)
variable {l : ℕ}

def parallel (P : Revolution) (S : ℕ → Profile) (j : ℕ) : ShapeTaylor.Path :=
  radialPath (linear P) * trunc j (dxs S) + radialPath (second P) * trunc j (dxs (dxs S))

def error (P : Revolution) (S : ℕ → Profile) (j k : ℕ) : ShapeTaylor.Path :=
  trunc j S * trunc j S - trunc j (drs S 2) - trunc k (qterm P) * trunc k (qterm P) -
    (fun _ _ h => h) * trunc k (pterm P) -
    (fun _ _ h => h) * radialPath (curvature P) * trunc j (drs S 1) -
    (fun _ _ h => h^2) * parallel P S j

lemma parallel_order (hf : TorusFamily P) (hs : Prefix P.I j S) :
    Orderly P.I 1 (parallel P S j) := by
  have h₁ := ((radial_linear hf).path hf.1).mul ((hs.dx hf.1).order hf.1) hf.1
  have h₂ := ((radial_second hf).path hf.1).mul (((hs.dx hf.1).dx hf.1).order hf.1) hf.1
  exact h₁.add h₂ hf.1

lemma error_order (hf : TorusFamily P) (hs : Prefix P.I j S) (k : ℕ) :
    Orderly P.I 2 (error P S j k) := by
  have ho := hf.1
  have hw := hs.order ho
  have hq := q_order hf k
  have hp := ((first_order ho).mul (p_order hf k) ho).mono (by decide : (-1:ℤ)+0 ≤ 2)
  have hc := ((first_order ho).mul ((radial_curvature hf).path ho) ho).mul
    ((hs.dr 1).order ho) ho
  have ht := (factor_order ho 2).mul (parallel_order hf hs) ho
  have hx : Orderly P.I 2 (trunc j S * trunc j S - trunc j (drs S 2)) :=
    (hw.mul hw ho).sub (((hs.dr 2).order ho).mono (by decide)) ho
  exact (((hx.sub (hq.mul hq ho) ho).sub hp ho).sub (hc.mono (by decide)) ho).sub
    (ht.mono (by decide)) ho

def shaped (S : ℕ → Profile) : ShapeJets := fun j ρ s x => S j (ρ,x) s

lemma agree (hf : TorusFamily P) (hs : Prefix P.I (j+1) S) (hr : ρ ∈ P.I) (x s : ℝ) :
    formalDefect P ρ (base P ρ) (inverse P ρ) (shaped S) j x s =ᶠ[𝓝 0]
      error P S (j+1) (j+1) (ρ,x) s := by
  filter_upwards [ShapeMetric.lap hf hr x s] with h hl
  have hp : (ρ,x) ∈ Sector P.I := ⟨hr,trivial⟩
  have hd := hs.angle_eq hr s h
  have ht := (hs.dx hf.1).angle_deriv hr x s h
  have hg : DifferentiableAt ℝ (deriv (fun t => trunc (j+1) S (ρ,t) s h)) x := by
    rw [hd]
    exact ht.differentiableAt
  have he := hs.line_eq hp s h 1
  rw [iteratedDeriv_one] at he
  have hw : (fun t u => ∑ i ∈ Finset.range (j+1), h^i * shaped S i ρ t u) =
      fun t u => trunc (j+1) S (ρ,u) t h := by
    ext t u
    rw [trunc_at]
    rfl
  unfold formalDefect
  rw [hw]
  dsimp only
  rw [q_sum,p_sum,hl _ hg,hd,ht.deriv,he,hs.line_eq hp s h 2]
  simp only [error,parallel,Pi.sub_apply,Pi.mul_apply,Pi.add_apply,radialPath,curvature]
  ring

end Corner.ShapeDefect
