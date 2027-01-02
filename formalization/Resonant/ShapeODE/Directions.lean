module
public import Resonant.ShapeODE.Growth

@[expose] public noncomputable section
namespace Corner.ShapeODE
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

def tangent (F : Profile) := pd F (0,1)

lemma Growing.smooth_at (hf : Growing K m₀ F) (s : ℝ) :
    SmoothPeriodic K (fun r t => F (r,t) s) := by
  intro r hr
  exact ⟨fun x => congrFun (hf.periodic _ hr x) s,fun t =>
    hf.both.reg.at_s (show (r,t) ∈ Sector K from ⟨hr,trivial⟩) s⟩

lemma Growing.dx (hf : Growing K m₀ F) (hr : ρ ∈ K) (x s : ℝ) :
    HasDerivAt (fun t => F (ρ,t) s) (tangent F (ρ,x) s) x := by
  have h := (hf.smooth_at s ρ hr).2 x
  have hh := (slice (hf.smooth_at s) hr).differentiable (by simp) x
  have he : deriv (fun t => F (ρ,t) s) x = tangent F (ρ,x) s :=
    vertical (F := fun r t => F (r,t) s) h
  rw [← he]
  exact hh.hasDerivAt

lemma Growing.angle (hf : Growing K m₀ F) (ho : IsOpen K) :
    Growing K m₀ (tangent F) := by
  refine ⟨hf.both.dir (opened ho) _,fun ρ hr x => ?_⟩
  ext s
  rw [← (hf.dx hr (x+period) s).deriv,← (hf.dx hr x s).deriv]
  exact (derivative ho (hf.smooth_at s) ρ hr).1 x

lemma Growing.normal (hf : Growing K m₀ F) (j : ℕ) :
    Growing K (m₀-j) (rd F j) := by
  refine ⟨hf.both.line j,fun ρ hr x => ?_⟩
  simp only [rd,hf.periodic ρ hr]

lemma Growing.reorder (hf : Growing K m₀ F) (hr : ρ ∈ K) (x s : ℝ) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ => F (q.1,q.2.2) q.2.1) (ρ,s,x) :=
  (hf.both.reg (ρ,x) ⟨hr,trivial⟩ s).comp
    (f := fun q : ℝ × ℝ × ℝ => ((q.1,q.2.2),q.2.1)) (ρ,s,x)
    ((contDiffAt_fst.prodMk contDiffAt_snd.snd).prodMk contDiffAt_snd.fst)

end Corner.ShapeODE
