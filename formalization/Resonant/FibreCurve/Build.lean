module
public import Resonant.FibreCurve.Waves
public import Resonant.OrbitJet.Section
public import Resonant.Curve.Smooth

@[expose] public noncomputable section
namespace Corner.FibreCurve
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Curve (Circuit scale gate gate_spec)
open Rotation (ray pole_norm section_eq)
variable {v : Normal} {d : Data 2} {D A : Set (E 2)} {r ρ h z x : ℝ}
  {j : ℕ} {g : ℝ → E 2} {U : Family (2+j)} {Y : Coeff (2+j)}
  {f : E 2 → ℝ} {a : E 2} {M : Cylinder}

def foot (j : ℕ) (g : ℝ → E 2) := ray (k := 1) (Rotation.pole j) ∘ g

def correction (d : Data 2) (f : E 2 → ℝ) (g : ℝ → E 2) (p : Strip.Plane) :=
  f (d.atR (g p.2) (p.1 * scale d g p.2))

def build (d : Data 2) (g : ℝ → E 2) (ρ : ℝ) (j : ℕ) (r : ℝ) (U : Family (2+j))
    (Y : Coeff (2+j)) (f : E 2 → ℝ) : Cylinder where
  toroidal := false
  ρ := ρ
  γ := g
  n := d.normal ∘ g
  a := scale d g
  potential := fun h z x =>
    Z (rotated d j r) U h ((rotated d j r).atR (foot j g x) (h*scale d g x*z)) +
      h^2 * correction d f g (h*z,x)
  first := fun z x => Y 1 (foot j g x) (scale d g x*z)
  cutoff := gate

lemma extra_field (hd : Geometry d) (hp : HalfSpace d) (j : ℕ) :
    ∃ f : Field 2, ContDiff ℝ ∞ f ∧ ∀ a ∈ d.closed, f a = FibreGauge.extra j a := by
  obtain ⟨f,hf,_,he⟩ := WavePhase.extend (f := FibreGauge.extra j) hd.domain.2.1.isCompact_closure
    fun x hx => ((Rotation.tau_smooth 1).continuous.continuousAt.eventually
      (lt_mem_nhds (hp _ hx))).mono fun _ h => FibreGauge.extra_smooth j h
  exact ⟨f,hf,fun x hx => (he x hx).eq_of_nhds⟩

lemma foot_mem (hp : HalfSpace d) (ha : g x ∈ d.closed) (j : ℕ) :
    quotient 2 j (foot j g x) = g x := section_eq (pole_norm j) (hp _ ha).le

lemma correction_smooth (hd : Geometry d) (hD : Label d D) (H : Circuit d D g ρ)
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (correction d f g) := by
  have hs := H.amplitude hd hD
  exact hf.comp ((H.smooth.comp contDiff_snd).add
    ((contDiff_fst.mul (hs.1.comp contDiff_snd)).smul ((H.normal hd hD).1.comp contDiff_snd)))

lemma correction_band (hd : Geometry d) (hD : Label d D) (H : Circuit d D g ρ)
    (hf : ContDiff ℝ ∞ f) : Band.Smooth (correction d f g) := by
  refine ⟨fun t x => ?_,Eventually.of_forall fun _ _ =>
    (correction_smooth hd hD H hf).contDiffAt⟩
  simp only [correction,(H.amplitude hd hD).2 x,H.periodic x]

def Match (d : Data 2) (V : Family 2) (M : Cylinder) :=
  ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z : ℝ, |z| ≤ 2*Rlog h → ∀ x,
    M.potential h z x = Z d V h (d.atR (M.γ x) (h * M.a x * z))

lemma exact_tube (hd : Geometry d) (hp : HalfSpace d) (hD : Label d D) (H : Circuit d D g ρ)
    (hf : ∀ a ∈ d.closed, f a = FibreGauge.extra j a) (r : ℝ) (U : Family (2+j)) (Y : Coeff (2+j)) :
    Match d (FibreGauge.corrected j (OrbitJet.sectionValue 1 j U)) (build d g ρ j r U Y f) := by
  filter_upwards [H.inside hd hD,self_mem_nhdsWithin] with h hi hh z hz x
  have ha := hi z hz x
  have he := section_eq (pole_norm j) (hp _ ha).le
  simp only [build,correction,foot,Function.comp_apply,
    Rotation.atR hd hp (pole_norm j) (H.on hD x).1,mul_right_comm h z,
    hf _ ha,FibreGauge.potential (show h ≠ 0 from (show 0 < h from hh).ne')]
  simp only [Z,rotated,OrbitJet.sectionValue,Function.comp_apply,he]

end Corner.FibreCurve
