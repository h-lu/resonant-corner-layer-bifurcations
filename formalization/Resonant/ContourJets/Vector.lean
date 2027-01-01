module
public import Resonant.ContourJets.Integral

@[expose] public noncomputable section
namespace Corner.ContourJets
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Away Mixed JetPull
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 500000
variable {ι X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {x : X} {R : Regime ι} {a : ι → X} {F : ι → X → Y} {n k : ℕ} {b : Bool}
  {f g d : ι → X → ℝ} {ξ : ι → X → ℂ} {S : Scale} {T : ι → X → Op S}

open Variation PairContour
open scoped Real

def integrand (T : Op S) (c r : ℝ) (y : Meridian.H) (θ : ℝ) :=
  (-point r θ) • (PairContour.form T ((c:ℂ) + point r θ)).inverse (dual S y)

def project (T : Op S) (c r : ℝ) (y : Meridian.H) :=
  J S.A (((2*π:ℂ)⁻¹) • ∫ θ in angles, integrand T c r y θ)

lemma project_lift (T : Op S) (c r : ℝ) (u : graph S.A) :
    project T c r (J S.A u) = J S.A (PairContour.select T c r u) := rfl

def Regular (G : X → Y) (x : X) := ∀ᶠ p in 𝓝 x, ContDiffAt ℝ ∞ G p

lemma regular {D : X → Op S} {c r : X → ℝ} {u : X → Meridian.H}
    (hd : Regular D x) (hc : Regular c x) (hr : Regular r x) (hu : Regular u x)
    (hi : ∀ θ, (PairContour.form (D x) ((c x:ℂ) + point (r x) θ)).IsInvertible) :
    Joint (fun p : X × ℝ => integrand (D p.1) (c p.1) (r p.1) (u p.1) p.2) x := by
  intro θ _
  have hh (p : X × ℝ) (hs : ContDiffAt ℝ ∞ r p.1) :
      ContDiffAt ℝ ∞ (fun q : X × ℝ => point (r q.1) q.2) p := by
    unfold point circleMap
    exact contDiffAt_const.add ((Complex.ofRealCLM.contDiff.contDiffAt.comp p
      (hs.comp _ contDiffAt_fst)).mul
      (((Complex.ofRealCLM.contDiff.contDiffAt.comp p contDiffAt_snd).mul contDiffAt_const).cexp))
  have hf (p : X × ℝ) (he : ContDiffAt ℝ ∞ D p.1) (ha : ContDiffAt ℝ ∞ c p.1)
      (hs : ContDiffAt ℝ ∞ r p.1) : ContDiffAt ℝ ∞ (fun q : X × ℝ =>
        PairContour.form (D q.1) ((c q.1:ℂ) + point (r q.1) q.2)) p :=
    (he.comp p contDiffAt_fst).sub (smulAt ((Complex.ofRealCLM.contDiff.contDiffAt.comp p
      (ha.comp _ contDiffAt_fst)).add (hh p hs)) (Meridian.base S))
  have hv := hf (x,θ) hd.self_of_nhds hc.self_of_nhds hr.self_of_nhds
  filter_upwards [hv.continuousAt.eventually (hi θ).eventually_nhds,
    continuousAt_fst.eventually hd,continuousAt_fst.eventually hc,
    continuousAt_fst.eventually hr,continuousAt_fst.eventually hu] with p ht hD hC hR hU
  exact (hh p hR).neg.smul (Orbit.smooth_apply_at (invAt (hf p hD hC hR) ht)
    (((dual S).restrictScalars ℝ).contDiff.contDiffAt.comp p (hU.comp _ contDiffAt_fst)))

lemma point_path (hr : Path R a false n f) (θ : ι → ℝ) :
    Path R a false n (fun i p => point (f i p) (θ i)) := by
  have he : Cost R false (fun i => Complex.exp ((θ i:ℂ)*Complex.I)) := by
    apply Cost.of_le (Rate.const R zero_le_one)
    filter_upwards with i
    simp
  unfold point circleMap
  exact (Run.const R a n 0).add ((hr.clm Complex.ofRealCLM).mul (Run.fixed he))

lemma on_path (hc : Path R a false n f) (hr : Path R a false n g) (θ : ι → ℝ) :
    Path R a false n (fun i p => (f i p:ℂ) + point (g i p) (θ i)) :=
  (hc.clm Complex.ofRealCLM).add (point_path hr θ)

end Corner.ContourJets
