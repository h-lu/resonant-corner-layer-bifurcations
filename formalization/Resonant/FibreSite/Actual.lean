module
public import Resonant.FibreSite.Scale

@[expose] public noncomputable section
namespace Corner.FibreSite
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Outside ShapeAngle TubeChart ShapeDefect ShapeLimit ShapePlace
variable {v : Normal} {P : Revolution} {K : Set ℝ} {S : ℕ → ShapeODE.Profile}
    {d : Data 3} {D : Set (E 3)} {V : Family 3} {g : Placement}
    {a b s t h r ρ x φ z C : ℝ} {i j k l : ℕ} {M : Cylinder}
    {θ : Line} {α : ℕ → ℝ} {A : Coeff (3+l)} {U : Family (3+l)}
    {L : FibreJet.Drift P}
open JetPull (Slot)
variable {X : Slot → E 3} {F G : Slot → ℝ} {p : Slot} {f : Field 3}

open ShapeLap (sample values)
open Locality (stateAt)

def actual (P : Revolution) (ρ : ℝ) (d : Data 3) (l : ℕ) (V : Family 3)
    (s x φ : ℝ) : ShapeLimit.State :=
  { ShapeLap.actual P ρ d place V s x φ with
    p := fun h => ShapePlace.read (WeightedLap l d.p) d P ρ place x φ (h*s) }

lemma state_equation (hd : Geometry d) (hh : 0 < h) {y : E 3} (hy : y ∈ d.closed)
    (hs : Smooth d.closed (V h)) (l : ℕ) :
    h^2 * Rotation.weighted l (stateAt d V h) y =
      (stateAt d V h y)^2 - (d.q y)^2 / h^2 - h*WeightedLap l d.p y - OrbitJet.defect d l V h y := by
  have hu := (hs _ hy).differentiableAt (by simp)
  have hp := (hd.mean_smooth _ hy).differentiableAt (by simp)
  have he : stateAt d V h = fun z => h⁻¹ * (V h z - d.p z) := by
    ext z
    rw [stateAt,inv_mul_eq_div]
  have hD : fderiv ℝ (stateAt d V h) y =
      h⁻¹ • (fderiv ℝ (V h) y - fderiv ℝ d.p y) := by
    rw [he,fderiv_const_mul (hu.fun_sub hp),fderiv_fun_sub hu hp]
  rw [Rotation.weighted,mul_add,(Locality.state_equation hd hh hy hs).2,hD,
    smul_apply,sub_apply,smul_eq_mul,
    OrbitJet.defect,residual,Corner.F,Rotation.weighted,← Rotation.weighted_three,Rotation.weighted]
  field_simp
  ring

lemma enters (H : Site P ρ l d) (s x φ : ℝ) :
    ∀ᶠ h in small, d.atR (foot P ρ place x φ) (h*s) ∈ d.closed := by
  have hs := Locality.near_surface H.geom (H.surface x φ) (tendsto_id : Tendsto id small small)
    (tendsto_const_nhds (x := s • d.normal (foot P ρ place x φ)))
  simpa only [Data.atR,id_eq,mul_smul] using hs

theorem flat (H : Site P ρ l d) (hs : ∀ᶠ h in small, Smooth d.closed (V h))
    (he : ∀ K : ℝ, ∀ᶠ h in small, ∀ a ∈ d.closed, |OrbitJet.defect d l V h a| ≤ h^K)
    (s x φ : ℝ) (j : ℕ) :
    Limit j (defect (factors (FibreJet.law H.family H.positive l) ρ x s)
      (actual P ρ d l V s x φ)) 0 := by
  have hz : Tendsto (fun h : ℝ => h) small (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  unfold Limit
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hz
  filter_upwards [enters H s x φ,hs,he (↑j+1),scaled H s x φ,eventually_mem_nhdsWithin]
    with h hm hv ht hl hh
  have hp : 0 < h := hh
  have hL := hl (stateAt d V h) (((hv _ hm).sub (H.geom.mean_smooth _ hm)).div_const _)
  have heq := state_equation H.geom hp hm hv l
  rw [hL] at heq
  have hb := ht _ hm
  rw [Real.rpow_add_one hp.ne',Real.rpow_natCast,mul_comm (h^j)] at hb
  rw [abs_div,abs_of_pos (pow_pos hp _),div_le_iff₀ (pow_pos hp _)]
  convert hb using 2
  dsimp only [defect,actual,ShapeLap.actual,values,ShapePlace.read]
  rw [div_pow]
  unfold sample at heq ⊢
  linear_combination -heq

end Corner.FibreSite
