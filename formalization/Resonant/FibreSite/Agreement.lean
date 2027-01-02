module
public import Resonant.FibreSite.Window
public import Resonant.FibreShape.Tail
public import Resonant.TubeChart.Axial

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
variable {B : ShapeStrip.AxialBlock v P}

lemma combine {u v w z q : ℝ} {n : ℕ} (hh : h ∈ Ioo (0:ℝ) (1/5))
    (ht : |u - 2*v| ≤ 2*h^(n+1))
    (he : |w - 2*z| ≤ h^(n+1))
    (hg : |v - (z + h^2*q)| ≤ h^(n+1+1)) :
    |u - (w + 2*h^2*q)| ≤ h^n := by
  have hp := pow_nonneg hh.1.le n
  have hs : 5*h^(n+1) ≤ h^n := by
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left hh.2.le hp]
  have hr : h^(n+1+1) ≤ h^(n+1) := by
    rw [pow_succ h (n+1)]
    exact mul_le_of_le_one_right (pow_nonneg hh.1.le _) (by linarith [hh.2])
  rw [abs_le] at ht he hg ⊢
  constructor <;> linarith

theorem agreement (hv : Calibrated v) (H : Site P ρ l d) (hj : 1 ≤ l)
    (ha : Geometry (rotated d l R)) (hu : Reference v (rotated d l R) (complete d l) U)
    (hs : FibreJet.Profiles v (FibreJet.law H.family H.positive l) S)
    (hb : B.profile = FibreJet.corrected S (FibreJet.gauge P l)) (hr : ρ ∈ B.K) :
    AxialMatch d (FibreGauge.corrected l (sectionValue 2 l U)) (foot P ρ place) (B.Y ρ) := by
  obtain ⟨A,hA⟩ := hu.2.2.2.1
  have hid := identify hv H hj ha hu hA hs
  have hK : ShapeSlide.Domain P.I B.K := ⟨H.family.1,B.compact,B.inside⟩
  have hshort := short (a := radius P ρ) H.chart.rev.sm H.chart.rev.per
  intro K
  obtain ⟨n,hn⟩ := exists_nat_gt K
  filter_upwards [hshort,remains H.geom,ShapeTail.axial_value B.choice B.profiles H.family
    B.inside (n+1),JetPull.error_value hA (n+1),
    FibreJet.truncation hK (FibreJet.reg_gauge H.family H.positive l) S (n+1),
    Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/5)] with h h₀ hm ht he hg hh z hz x φ
  have h₁ := h₀ z hz x
  have h₂ := hm _ (H.surface x φ) _ h₁
  have h₃ := he _ (H.on R x φ) _ h₁
  simp only [jetError,hid,← trunc_at] at h₃
  have h₄ := hg ρ hr x _ h₁
  rw [← hb] at h₄
  have h₅ := ht ρ hr z (by linarith [abs_nonneg z]) x
  change |ShapeSum.raw P B.profile B.θ B.α ρ h z x - Z d _ h
    (d.atR (foot P ρ place x φ) (h * radius P ρ x * z))| ≤ _
  rw [mul_assoc,correct H hh.1 U R _ _ _ h₂]
  refine (combine hh h₅ h₃ h₄).trans ?_
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge hh.1 (by linarith [hh.2]) hn.le

end Corner.FibreSite
