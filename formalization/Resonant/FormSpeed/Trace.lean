module
public import Resonant.FormSpeed.Slide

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


def pull (M : Cylinder) (d : Data 2) (U : Family 2) (h : ℝ) (p : Plane) :=
  Corner.Z d U h (d.atR (M.γ p.2) (h*(M.a p.2 * p.1)))

lemma differentiable (hm : ModelSmooth M) : ∀ᶠ q in Band.limit,
    DifferentiableAt ℝ (fun t => pot M t q.p) q.h := by
  filter_upwards [Band.tend.eventually (OpTime.regular hm)] with q hh
  exact ((hh.joint _ q.inside).comp (f := fun t => (t,q.p)) q.h
    (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)

lemma pull_diff (hd : Geometry d₁) (hD : Label d₁ D) (hm : PlaneModel v d₁ D M)
    (hu : Reference v d₁ d₁.surface U) :
    ∀ᶠ q in Band.limit, DifferentiableAt ℝ (fun t => pull M d₁ U t q.p) q.h := by
  obtain ⟨T⟩ := Outside.collar hd
  have he : Tendsto (fun q => Real.sqrt q.h) Band.limit (𝓝 0) := by
    simpa using (Band.tend.mono_right nhdsWithin_le_nhds).sqrt
  filter_upwards [Band.pos,Band.tend.eventually hu.1,fit (frame hm.1),
    he.eventually (ge_mem_nhds hd.tube.1)] with q hp hh ht hr
  have hx : M.γ q.p.2 ∈ d₁.surface := hD.1 (hm.2.2.2.1 ▸ mem_range_self _)
  have hz := (RefBuild.at_band hd T hx (ht.trans hr)).1
  have hv := JetPull.Z_regular hd hp hz (hh.2 _ hz)
  have hf : ContDiff ℝ ∞ (fun t : ℝ => (t,d₁.atR (M.γ q.p.2) (t*stretch M q))) := by
    unfold Data.atR
    fun_prop
  exact (hv.comp q.h hf.contDiffAt).differentiableAt (by simp)


end Corner.FormSpeed
