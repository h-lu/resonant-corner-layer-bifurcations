module
public import Resonant.ShapeSlide.Vanishing

@[expose] public noncomputable section
namespace Corner.ShapeSlide
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {i j : Axis} {l k m n : ℕ} {p q : Plane}
open ShapeStrip ShapeOrder ShapeTaylor
open ShapeODE (Profile Sector Growing)
variable {B : Block v P} {u : graph S.A} {σ τ : Bool} {γ D : ℝ}
variable {U V W : Profile} {f g : Line} {κ : Bool} {m₀ : ℤ}

open ShapeSpeed

def track (σ : Bool) (U : Profile) (p : Plane) (r t : ℝ) :=
  U ((path σ (p.1,r) t).1,p.2) (path σ (p.1,r) t).2

def variation (σ : Bool) (U : Profile) : Profile := fun p r => deriv (track σ U p r) 0

lemma variation_radial (ho : IsOpen I) (hu : Radial I U) (σ : Bool) :
    Radial I (variation σ U) := by
  constructor
  · intro p hp
    let f (q : (Plane × ℝ) × ℝ) :=
      let r := path σ (q.1.1.1,q.1.2) q.2
      ((r.1,q.1.1.2),r.2)
    have hf : ContDiff ℝ ∞ f := by
      unfold f path
      cases σ <;> simp only [Bool.false_eq_true,↓reduceIte] <;> fun_prop
    have he : f ((p,0),0) = (p,0) := by simp [f]
    have hs := hu.smooth p hp
    rw [← he] at hs
    have ht : ContDiffAt ℝ ∞
        (Function.uncurry fun q : Plane × ℝ => track σ U q.1 q.2) ((p,0),0) :=
      hs.comp _ hf.contDiffAt
    exact (ht.fderiv (g := fun _ => (0:ℝ)) (m := ∞)
      contDiffAt_const (by simp)).clm_apply contDiffAt_const
  intro ρ hr x
  funext r
  apply Filter.EventuallyEq.deriv_eq
  have hs : Tendsto (fun t => (path σ (ρ,r) t).1) (𝓝 0) (𝓝 ρ) := by
    simpa using (smooth_path σ (ρ,r)).continuous.fst.tendsto 0
  filter_upwards [hs.eventually (ho.mem_nhds hr)] with t ht
  exact congrFun (hu.periodic _ ht x) _

lemma vanish_log (ho : IsOpen I) (hz : Vanishes I U) (σ : Bool) :
    Vanishes I (variation σ U) := by
  intro ρ hr x
  have hs : Tendsto (fun t => (path σ (ρ,0) t).1) (𝓝 0) (𝓝 ρ) := by
    simpa using (smooth_path σ (ρ,0)).continuous.fst.tendsto 0
  have he : track σ U (ρ,x) 0 =ᶠ[𝓝 0] fun _ => (0:ℝ) := by
    filter_upwards [hs.eventually (ho.mem_nhds hr)] with t ht
    rw [track,show (path σ (ρ,0) t).2 = 0 by cases σ <;> simp [path]]
    exact hz _ ht x
  exact he.deriv_eq.trans (deriv_const ..)

lemma even_log (he : ∀ p, Function.Even (U p)) (σ : Bool) (p : Plane) :
    Function.Even (variation σ U p) := by
  intro r
  have hh : track σ U p (-r) = track σ U p r := by
    funext t
    cases σ <;> simp only [track,path,Bool.false_eq_true,↓reduceIte,neg_mul] <;> exact he _ _
  exact congrArg (fun f => deriv f 0) hh

end Corner.ShapeSlide
