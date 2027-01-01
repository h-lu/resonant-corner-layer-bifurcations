module
public import Resonant.FormSpeed.Tame

@[expose] public noncomputable section
namespace Corner.FormSpeed
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {P Q : Problem S}
  {u w y : graph S.A} {A B T : Op S} {k i j n m : ℕ}
  {a b c h s t C K r δ ρ ε : ℝ} {M : Cylinder} {v : Normal} {L : Levels}
open Strip
variable {p : Plane} {i₀ j₀ : Axis}

open Rayleigh Doublet
open scoped BoundedContinuousFunction
variable {F G : ℝ → Strip.Field} {g f : Wave} {Y Y₁ Y₂ : H} {d z x : ℝ}
  {p₁ : Ripple.Window v M} {X₀ : ℂ × ℂ}
open Band Shear Asymptotics
variable {q : Band.Point} {W : Strip.Field} {u₀ : Point → ℝ}
  {d₁ : Data 2} {D : Set (Corner.E 2)} {U : Family 2}


def slide (W : Strip.Field) (h : ℝ) (p : Plane) := W (h*p.1,p.2)

lemma slide_deriv (hw : Band.Smooth W) :
    ∀ᶠ q in Band.limit, HasDerivAt (fun t => slide W t q.p)
      (q.p.1 * fderiv ℝ W (Band.loc q) (1,0)) q.h := by
  filter_upwards [Band.near.eventually hw.reg] with q hh
  have hd : DifferentiableAt ℝ W (Band.loc q) :=
    (hh q.p.2).differentiableAt (by simp)
  have hg : HasDerivAt (fun t : ℝ => (t*q.p.1,q.p.2)) (q.p.1 • ((1,0):Plane)) q.h := by
    simpa using (((hasDerivAt_id' q.h).mul_const q.p.1).prodMk (hasDerivAt_const _ q.p.2))
  rw [← smul_eq_mul,← map_smul]
  exact hd.hasFDerivAt.comp_hasDerivAt q.h hg

lemma slide_tame (hw : Band.Smooth W) : Tame (slide W) := by
  refine ⟨Shear.Poly.shift hw,poly_eq
    (Shear.Poly.space.mul (Shear.Poly.shift (hw.partial (1,0)))) ?_,
    (slide_deriv hw).mono fun _ h => h.differentiableAt⟩
  exact (slide_deriv hw).mono fun _ h => h.deriv.symm

lemma chain_local (H : Strip.Frame M) :
    ∀ᶠ q in Band.limit, ∀ᶠ t in 𝓝 q.h, ∀ w : Plane, fderiv ℝ (logVal M t) q.p w =
      fderiv ℝ (logw M) (t*q.p.1,q.p.2) (rescale t w) := by
  obtain ⟨s,h₁,h₂,h₃⟩ := _root_.mem_nhds_iff.mp (Band.log_smooth H).reg
  filter_upwards [Band.near.eventually (h₂.eventually_mem h₃)] with q hq
  have he : ContinuousAt (fun t : ℝ => t*q.p.1) q.h := continuousAt_id.mul continuousAt_const
  filter_upwards [he.eventually (h₂.eventually_mem hq)] with t ht w
  have hd : DifferentiableAt ℝ (logw M) (rescale t q.p) :=
    (h₁ ht q.p.2).differentiableAt (by simp)
  rw [Band.log_eq,fderiv_comp _ hd (rescale t).differentiableAt]
  simp [ContinuousLinearMap.fderiv]
  rfl

lemma tame_z (H : Strip.Frame M) : Tame (rateZ M) := by
  refine (Tame.time.mul (slide_tame ((Band.log_smooth H).partial (1,0)))).congr ?_
  filter_upwards [chain_local H] with q hh
  filter_upwards [hh] with t ht
  rw [rateZ,ht,show rescale t (1,0) = t • ((1,0):Plane) by
    apply Prod.ext <;> simp [rescale],map_smul,smul_eq_mul]
  rfl

lemma tame_drift (H : Strip.Frame M) : Tame (fun _ => Strip.drift M) := by
  apply Tame.fixed
  simp_rw [Shear.drift_eq]
  exact Shear.Poly.space.mul (Shear.Poly.core (twist_reg H))

lemma tame_x (H : Strip.Frame M) : Tame (rateX M) := by
  refine ((slide_tame ((Band.log_smooth H).partial (0,1))).sub
    ((tame_drift H).mul (tame_z H))).congr ?_
  filter_upwards [chain_local H] with q hh
  filter_upwards [hh] with t ht
  rw [rateX,ht,show rescale t (0,1) = (0,1) by apply Prod.ext <;> simp [rescale]]
  rfl


end Corner.FormSpeed
