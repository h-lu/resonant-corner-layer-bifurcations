module
public import Resonant.ShapeZone.Project
public import Resonant.Packets.Square

@[expose] public noncomputable section
namespace Corner.ShapeZone
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {l k m n : ℕ} {p q : Plane}
open ShapeStrip GroundBand Rayleigh ShapePair Away Mixed JetPull
open PairResolvent (coercive)
open ShapeCount (Ready)
variable {B : Block v P} {σ τ : Bool} {γ D A : ℝ}
  {ι : Type} {R : Regime ι} {d : ι → ℝ} {N M : ι → ℕ}
open ShapeBox (Hub moved shift shift_zero)
variable {y : Hub} {w : ι → Hub} {f : ι → Wave}

open ShapeFrame (spin_rapid spin_norm)
variable {u : Wave} {r₀ : Orbit.Param}

/-- The two angular frequency shifts. -/
def frequency (n : ℕ) (σ : Bool) : ℝ := if σ then -(n:ℝ) else (n:ℝ)
def tint (n : ℕ) (σ : Bool) (u : Wave) : Wave :=
  fun z x => phase (frequency n σ * x) * u z x

lemma tint_true (n : ℕ) (u : Wave) : tint n true u = demodulate n u := by
  funext z x; simp [tint,frequency,demodulate]

lemma tint_rapid (hu : rapidWave u) (n : ℕ) (σ : Bool) : rapidWave (tint n σ u) := by
  cases σ
  · exact spin_rapid _ hu
  rw [tint_true]
  exact WaveBounds.demod_rapid hu n

lemma tint_norm (n : ℕ) (σ : Bool) (u : Wave) : waveNorm (tint n σ u) = waveNorm u := by
  cases σ
  · exact spin_norm _ u
  rw [tint_true,WaveBounds.same_norm]

lemma negative (v : Normal) (n : ℕ) : star (ShapeFrame.seed v n) = tint n true (Ripple.ground v) := by
  funext z x
  change star (phase (n*x) * (v.φ z:ℂ)) = phase (-(n:ℝ)*x) * (v.φ z:ℂ)
  rw [neg_mul,Packets.phase_star,star_mul,← starRingEnd_apply,Complex.conj_ofReal,mul_comm]

def carrier (n : ℕ) (σ : Bool) : Orbit.space →ₗ[ℂ] Orbit.space where
  toFun f := ⟨tint n σ f.val,tint_rapid f.property n σ⟩
  map_add' f g := by
    apply Subtype.ext; funext z x
    simp [tint,mul_add]
  map_smul' α f := by
    apply Subtype.ext; funext z x
    simp [tint,mul_left_comm]

lemma carrier_norm (n : ℕ) (σ : Bool) (u : Orbit.space) :
    ‖(Orbit.readL.comp (carrier n σ)) u‖ = ‖Orbit.readL u‖ := by
  change ‖rep (tint n σ u.val)‖ = ‖rep u.val‖
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    (read (Meridian.mem (tint_rapid u.property n σ))).norm_sq,
    (read (Meridian.mem u.property)).norm_sq,tint_norm]

def modulate (n : ℕ) (σ : Bool) : Meridian.H →ₗᵢ[ℂ] Meridian.H :=
  (Orbit.readL.comp (carrier n σ)).extendOfIsometry Orbit.dense (carrier_norm n σ)

lemma modulate_eq (hu : rapidWave u) (n : ℕ) (σ : Bool) :
    modulate n σ (rep u) = rep (tint n σ u) :=
  (Orbit.readL.comp (carrier n σ)).extendOfIsometry_eq Orbit.dense (carrier_norm n σ) ⟨u,hu⟩

lemma modulate_act (hu : rapidWave u) (n : ℕ) (σ : Bool) (r : Orbit.Param) :
    Orbit.action r (rep (tint n σ u)) =
      phase (frequency n σ * r.1.2) • modulate n σ (Orbit.action r (rep u)) := by
  rw [Orbit.act (tint_rapid hu n σ),Orbit.act hu,modulate_eq (Orbit.move_rapid hu r),
    ((read (Meridian.mem (tint_rapid (Orbit.move_rapid hu r) n σ))).smul _).val]
  congr 1
  funext z x
  simp only [Orbit.move,Orbit.shift,tint,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,mul_add,Orbit.phase_add]
  ring

end Corner.ShapeZone
