module
public import Resonant.SlowSpan.Window
public import Resonant.GraphBounds.Decompose

@[expose] public noncomputable section
namespace Corner.SlowSpan
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Quartic
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g w u e : Wave} {a b x y h c r t C A B ε δ ρ η γ z : ℝ} {n m j i k l : ℕ}
  {S : Scale} {σ τ : Bool} {α β : ℂ}

def form (v : Normal) (M : Cylinder) (h : ℝ) :=
  GraphBounds.discrepancy v M h (-v.a)

lemma shifted (hd : Strip.Valid M h) (hs : S.L.potential = v.lower)
    (hf : rapidWave f) (hu : rapidWave u) (m : ℕ) :
    (period:ℂ) * (cylinderForm v M h m f u - (center v h m:ℂ)*bracket f u) =
    ⟪Meridian.lift S hf,(Strip.central S M h + Strip.patch S M h) (Meridian.lift S hu)⟫_ℂ +
      (v.a:ℂ)*⟪rep f,rep u⟫_ℂ := by
  rw [cylinderForm,mul_sub,hd.form hs m (lifted S hf) (lifted S hu),
    Strip.operator,plus_pair,J_lift,J_lift,center,Complex.ofReal_sub,
    (read (Meridian.mem hf)).scalar (read (Meridian.mem hu))]
  ring

lemma form_eq (hd : Strip.Valid M h) (hs : S.L.potential = v.lower)
    (hf : rapidWave f) (hu : rapidWave u) :
    (period:ℂ) * form v M h f u =
    ⟪Meridian.lift S hf,(Strip.central S M h + Strip.patch S M h) (Meridian.lift S hu)⟫_ℂ +
      (v.a:ℂ)*⟪rep f,rep u⟫_ℂ := by
  have he : center v h 0 = -v.a := by simp [center]
  have ht := shifted hd hs hf hu 0
  rw [he] at ht
  exact ht

lemma image_eq (hd : Strip.Valid M h) (hs : S.L.potential = v.lower)
    (hu : rapidWave u) (hi : Image v M h m (center v h m) u f) (hw : rapidWave w) :
    form v M h w u = bracket w f := by
  apply mul_left_cancel₀ period_ne
  rw [form_eq hd hs hw hu,← shifted hd hs hw hu m,hi w hw]

theorem equation (hd : Strip.Valid M h) (hs : S.L.potential = v.lower)
    (hu : u ∈ sector v M h m) :
    ∃ f ∈ sector v M h m, waveNorm f ≤ h*waveNorm u ∧
      ∀ w, rapidWave w → form v M h w u = bracket w f := by
  let D := (hd.bound S).data hs m
  obtain ⟨f,hf,he⟩ := image D hu
  exact ⟨f,hf,small D (Orbit.regular _ m) hd.hp.le hu (rapid hf) he,
    fun _ hw => image_eq hd hs (rapid hu) he hw⟩

end Corner.SlowSpan
