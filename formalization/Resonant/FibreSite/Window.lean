module
public import Resonant.FibreSite.Unique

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
open ShapeMatch (approx predicted)
open ShapeTaylor (trunc trunc_at trunc_next trunc_zero)
open Rotation (ray section_eq)
open OrbitJet (sectionValue)
variable {R : ℝ}

lemma short {a : Line} (hs : ContDiff ℝ ∞ a) (hp : Function.Periodic a period) :
    ∀ᶠ h in small, ∀ z : ℝ, |z| ≤ 2*Rlog h → ∀ x, |h * (a x*z)| ≤ Real.sqrt h := by
  obtain ⟨C,hC,he⟩ := JetPull.amplitude hs hp
  have h0 : Tendsto (fun h => C^2 * Trial.rate h) small (𝓝 0) := by
    simpa only [mul_zero] using Trial.small.const_mul (C^2)
  filter_upwards [h0.eventually (Iic_mem_nhds one_pos),eventually_mem_nhdsWithin]
    with h h₁ hh z hz x
  have ht : 0 < h := hh
  have hb : |a x*z| ≤ C * Trial.width h := by
    rw [abs_mul]
    exact mul_le_mul (he _) (hz.trans (le_add_of_nonneg_left zero_le_one)) (abs_nonneg _) hC.le
  have hc := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hb 2) ht.le
  rw [sq_abs] at hc
  rw [Real.le_sqrt (abs_nonneg _) ht.le,sq_abs,mul_pow,pow_two h,mul_assoc]
  exact mul_le_of_le_one_right ht.le (hc.trans ((show h * (C * Trial.width h)^2 =
    C^2*Trial.rate h by rw [Trial.rate]; ring).trans_le h₁))

lemma remains {n : ℕ} {δ : Data n} (hd : Geometry δ) :
    ∀ᶠ h in small, ∀ y ∈ δ.surface, ∀ t : ℝ, |t| ≤ Real.sqrt h → δ.atR y t ∈ δ.closed := by
  obtain ⟨T⟩ := Outside.collar hd
  have hr : 0 < T.R := hd.tube.1.trans T.radius
  have ht : Tendsto Real.sqrt small (𝓝 0) := by
    simpa using Real.continuous_sqrt.continuousAt.tendsto (x := 0) |>.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  filter_upwards [ht.eventually (gt_mem_nhds hr)] with h hh y hy t he
  exact subset_closure (T.local_info _ (RefBuild.atR_mem hd hy (he.trans_lt hh))).1

lemma correct (H : Site P ρ l d) (hh : 0 < h) (U : Family (3+l)) (R x φ s : ℝ)
    (hm : d.atR (foot P ρ place x φ) (h*s) ∈ d.closed) :
    Z d (FibreGauge.corrected l (sectionValue 2 l U)) h (d.atR (foot P ρ place x φ) (h*s)) =
      Z (rotated d l R) U h ((rotated d l R).atR (lifted P ρ l x φ) (h*s)) +
        2 * h^2 * FibreJet.gauge P l (ρ,x) (h*s) := by
  have ht : tau (d.atR (foot P ρ place x φ) (h*s)) = FibreShape.height P (ρ,x) (h*s) :=
    (Rotation.heightL_apply (chartMap P ρ d (h*s,x,φ))).symm.trans (H.height (h*s,x,φ))
  rw [lifted,Rotation.atR H.geom H.half (Rotation.pole_norm l) (H.surface x φ).1]
  simp only [Z,FibreGauge.corrected,sectionValue,rotated,Function.comp_apply,FibreGauge.extra,
    FibreJet.gauge,section_eq (Rotation.pole_norm l) (H.half _ hm).le,ht]
  field_simp
  ring

end Corner.FibreSite
