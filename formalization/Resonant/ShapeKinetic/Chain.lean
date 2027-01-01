module
public import Resonant.ShapeKinetic.Metric

@[expose] public noncomputable section
namespace Corner.ShapeKinetic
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
open ShapeSlide
open ShapeAngle (base)

def ValidAt (P : Revolution) (q p : Plane) :=
  DifferentiableAt ℝ (Function.uncurry (volume P)) ((q.1,p.2),q.2*p.1)

lemma valid (hk : K ⊆ interior B.K) :
    ∀ᶠ y in tests K, ∀ᶠ q in 𝓝 y.1, ValidAt P q y.2 := by
  have D : ShapeSlide.Domain P.I B.K := ⟨B.family.1,B.compact,B.inside⟩
  obtain ⟨_,_,he⟩ := ShapeSlide.uniform D (volume_reg B.family)
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp he
  filter_upwards [inside K,(ShapeOrder.shrink K).eventually (Metric.ball_mem_nhds (0:ℝ) hδ)]
    with y hy ht
  filter_upwards [continuousAt_fst.eventually (mem_interior_iff_mem_nhds.mp (hk hy.1)),
    (continuousAt_snd.mul continuousAt_const).eventually (isOpen_ball.eventually_mem ht)]
    with q hq hr
  exact (hb hr _ hq _).1

lemma log_value (P : Revolution) (q : Plane) :
    logVal (base P q.1) q.2 = fun p => volume P (q.1,p.2) (q.2*p.1) := by
  funext p
  change Real.log ((base P q.1).U (q.2*(base P q.1).a p.2*p.1) p.2) =
    Real.log ((base P q.1).U (q.2*p.1*(base P q.1).a p.2) p.2)
  rw [mul_right_comm]

lemma ValidAt.log (hd : ValidAt P q p) :
    DifferentiableAt ℝ (logVal (base P q.1) q.2) p := by
  rw [log_value]
  exact DifferentiableAt.comp p (g := Function.uncurry (volume P))
    (f := fun y : Plane => ((q.1,y.2),q.2*y.1)) hd (by fun_prop)

lemma ValidAt.normal_rate (hd : ValidAt P q p) :
    rateZ (base P q.1) q.2 p = q.2 * slide (logZ P) q p := by
  have hz := hd.log.hasFDerivAt.comp_hasDerivAt p.1
    ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2))
  have he := (ShapeSlide.slice hd).hasDerivAt.comp p.1 ((hasDerivAt_id' p.1).const_mul q.2)
  rw [mul_one] at he
  rw [mul_comm]
  apply hz.unique
  rw [log_value]
  exact he

lemma drift (P : Revolution) (q p : Plane) :
    Strip.drift (base P q.1) p = p.1 * slide (twist P) q p :=
  mul_div_assoc ..

lemma ValidAt.tangent_rate (hd : ValidAt P q p) :
    rateX (base P q.1) q.2 p = slide (logX P) q p := by
  have hx := hd.log.hasFDerivAt.comp_hasDerivAt p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))
  have he : fderiv ℝ (logVal (base P q.1) q.2) p (0,1) =
      ShapeMetric.diff (volume P) (q.1,p.2) (q.2*p.1) := by
    have hh := hx.deriv.symm
    rw [log_value] at hh ⊢
    exact hh
  rw [rateX,he,drift P q p,hd.normal_rate]
  simp only [logX,slide,Pi.sub_apply,Pi.mul_apply,dist]
  ring

end Corner.ShapeKinetic
