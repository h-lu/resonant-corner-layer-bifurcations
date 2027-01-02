module
public import Resonant.ShapeSlide.Compact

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

def slide (U : Profile) : ShapeOrder.Family :=
  fun q p => U (q.1,p.2) (q.2*p.1)

lemma regular (D : Domain I K) (hu : Radial I U) :
    ∀ᶠ y in tests K, DifferentiableAt ℝ (Function.uncurry U) ((y.1.1,y.2.2),y.1.2*y.2.1) := by
  obtain ⟨C,_,he⟩ := uniform D hu
  filter_upwards [(shrink K).eventually he,inside K] with y hh hy
  exact (hh _ hy.1 _).1

lemma bounded (D : Domain I K) (hu : Radial I U) : Size K 0 (slide U) := by
  obtain ⟨C,hC,he⟩ := uniform D hu
  refine ⟨0,C,hC,?_⟩
  filter_upwards [(shrink K).eventually he,inside K] with y hh hy
  rw [GroundForm.height,pow_zero,pow_zero,mul_one,mul_one]
  exact (hh _ hy.1 _).2

lemma along (D : Domain I K) (hu : Radial I U) (κ : Bool) : ShapeOrder.Along K κ 0 (slide U) := by
  refine ⟨bounded D hu,fun _ => ?_,fun _ => bounded D (ShapeMetric.differentiate hu)⟩
  filter_upwards [regular D hu] with y hy
  exact hy.comp (f := fun x => ((y.1.1,x),y.1.2*y.2.1)) y.2.2 (by fun_prop)

def up (U : Profile) : Profile := fun p => deriv (U p)

lemma up_radial (hu : Radial I U) : Radial I (up U) := by
  have he := hu.derivatives (0+1)
  rw [NormalODE.rd_succ,NormalODE.rd_zero] at he
  exact he

lemma slice (hd : DifferentiableAt ℝ (Function.uncurry U) (p,r)) :
    DifferentiableAt ℝ (U p) r :=
  hd.comp (f := fun t => (p,t)) r (by fun_prop)

lemma increment (ht : ∀ t, |t| ≤ |r| → DifferentiableAt ℝ f t ∧ |deriv f t| ≤ C) :
    |f r - f 0| ≤ C*|r| := by
  have hh (t : ℝ) (h : t ∈ closedBall (0:ℝ) |r|) := ht t (by simpa [Real.dist_eq] using h)
  have he := (convex_closedBall (0:ℝ) |r|).norm_image_sub_le_of_norm_deriv_le
    (fun t h => (hh t h).1) (fun t h => (hh t h).2) (mem_closedBall_self (abs_nonneg _))
    (show r ∈ closedBall (0:ℝ) |r| by simp)
  simpa only [sub_zero,Real.norm_eq_abs] using he

lemma control (D : Domain I K) (hu : Radial I U) :
    ∃ C > 0, ∃ δ > 0, ∀ ρ ∈ K, ∀ x r, |r| < δ →
      DifferentiableAt ℝ (U (ρ,x)) r ∧ |deriv (U (ρ,x)) r| ≤ C := by
  obtain ⟨_,_,hd⟩ := uniform D hu
  obtain ⟨C,hC,hc⟩ := uniform D (up_radial hu)
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp (hd.and hc)
  refine ⟨C,hC,δ,hδ,fun ρ hr x r ht => ?_⟩
  have he := hb (show r ∈ ball (0:ℝ) δ by simpa [mem_ball,Real.dist_eq] using ht)
  exact ⟨slice (he.1 _ hr _).1,(he.2 _ hr x).2⟩

end Corner.ShapeSlide
