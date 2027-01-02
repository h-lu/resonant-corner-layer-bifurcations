module
public import Resonant.Confinement.Select

@[expose] public noncomputable section
namespace Corner.Confinement
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Quartic Doublet
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {P : Problem S} {R : Resolution P}
  {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling} {p : PhaseFamily}
  {k i j n m : ℕ} {a b c h s t C K r ε : ℝ} {σ τ : Bool}
  {u w f g e d ξ ζ : Wave} {α β γ μ : ℂ} {Y Z : H}
  {d₁ : Data 2} {D : Set (E 2)}
open Compass
variable {δ ρ : ℝ}
open Corner.Orientation Passage
variable {η κ : ℝ} {G : Strip.Axis → Wave}


lemma mass (S : Scale) (hf : rapidWave f) :
    Rayleigh.mass (Meridian.lift S hf) = period * waveNorm f ^ 2 :=
  (Meridian.read (Meridian.mem hf)).norm_sq

lemma independent (S : Scale) (H : Test ξ f ε) (he : ε ≤ 1/8) :
    Corner.Duo.Independent (Meridian.lift S H.rapid)
      (Meridian.lift S (star_rapid H.rapid)) (period/2) := by
  have hp := Meridian.positive
  have hh : period/2 ≤ period * waveNorm f ^ 2 := by
    rw [div_eq_mul_one_div period]
    exact mul_le_mul_of_nonneg_left (by linarith [abs_le.mp H.unit]) hp.le
  refine ⟨by rwa [mass],by rwa [mass,Packets.waveNorm_star],?_⟩
  rw [J_lift,J_lift,norm_inner_symm,
    (Meridian.read (Meridian.mem (star_rapid H.rapid))).scalar (Meridian.read (Meridian.mem H.rapid)),
    norm_mul,Complex.norm_real,Real.norm_of_nonneg hp.le]
  exact (mul_le_mul_of_nonneg_left (H.cross.trans he) hp.le).trans_eq (by ring)

lemma small {hf : rapidWave f} (H : Cluster R M h a r K i j) (he : Corner.Duo.Residual M h P.T a δ (Meridian.lift S hf))
    (hw : rapidWave w) (ho : Corner.Duo.Outside R a r (Meridian.lift S hf) (Meridian.lift S hw))
    (hε : 0 < ε) (ht : 16 * δ^2 * (1+K) < (r*ε)^2 * (period/2)) :
    waveNorm w ≤ ε := by
  have hb := ho.mass H.lower he H.pos H.short H.bound H.shift
  rw [mass] at hb
  have hp := Meridian.positive
  have hr := H.pos
  apply le_of_sq_le_sq _ hε.le
  apply le_of_mul_le_mul_left _ (show 0 < r^2 * period by positivity)
  linarith only [ht,hb,show 0 < (r*ε)^2 * period by positivity]


end Corner.Confinement
