module
public import Resonant.ShapeTaylor.Radial

@[expose] public noncomputable section
namespace Corner.ShapeMetric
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

lemma product (hf : Radial K F) (hg : Radial K G) : Radial K (F*G) :=
  ⟨fun p hp => (hf.smooth p hp).mul (hg.smooth p hp),fun r hr x => by
    simp only [Pi.mul_apply,hf.periodic r hr,hg.periodic r hr]⟩

lemma quotient (hf : Radial K F) (hg : Radial K G) (hn : ∀ p ∈ Sector K, G p 0 ≠ 0) :
    Radial K (F/G) :=
  ⟨fun p hp => (hf.smooth p hp).div (hg.smooth p hp) (hn _ hp),fun r hr x => by
    simp only [Pi.div_apply,hf.periodic r hr,hg.periodic r hr]⟩

lemma extend (ha : SmoothPeriodic K A) : Radial K (coeff (Function.uncurry A)) :=
  ⟨fun p hp => ((ha _ hp.1).2 p.2).comp (f := Prod.fst) _ contDiffAt_fst,
    fun _ hr x => funext fun _ => (ha _ hr).1 x⟩

def diff (F : Profile) (p : Plane) (r : ℝ) := deriv (fun x => F (p.1,x) r) p.2

lemma differentiate (hf : Radial K F) : Radial K (diff F) := by
  refine ⟨fun p hp => ?_,fun ρ hr x => ?_⟩
  · have hh : ContDiffAt ℝ ∞
        (Function.uncurry (fun q : Plane × ℝ => fun t => F (q.1.1,t) q.2))
        ((p,0),p.2) := (hf.smooth p hp).comp
          (f := fun q : (Plane × ℝ) × ℝ => ((q.1.1.1,q.2),q.1.2))
          ((p,0),p.2) ((contDiffAt_fst.fst.fst.prodMk contDiffAt_snd).prodMk contDiffAt_fst.snd)
    exact (hh.fderiv (g := fun q : Plane × ℝ => q.1.2) (m := ∞) contDiffAt_fst.snd
      (by simp)).clm_apply contDiffAt_const
  ext r
  exact Strip.deriv_periodic (F := fun t => F (ρ,t) r)
    (fun t => congrFun (hf.periodic ρ hr t) r) x

lemma on_tube (hf : Radial K F) (hr : ρ ∈ K) (x s : ℝ) :
    ∀ᶠ h in 𝓝 (0:ℝ), DifferentiableAt ℝ (fun t => F (ρ,t) (h*s)) x := by
  have ht : Tendsto (fun h => ((ρ,x),h*s)) (𝓝 (0:ℝ)) (𝓝 ((ρ,x),0)) := by
    have ht : ContinuousAt (fun h : ℝ => ((ρ,x),h*s)) 0 := by fun_prop
    simpa only [zero_mul] using ht.tendsto
  filter_upwards [ht.eventually (((hf.smooth (ρ,x) ⟨hr,trivial⟩).of_le
    (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp))] with h hh
  exact (hh.differentiableAt (by simp)).comp (f := fun t => ((ρ,t),h*s)) x
    (by fun_prop)

end Corner.ShapeMetric
