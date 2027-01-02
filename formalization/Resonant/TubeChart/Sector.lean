module
public import Resonant.TubeChart.Torus
public import Resonant.Band.Plane
public import Resonant.Band.Uniform
public import Resonant.TubeJets.Matrix
public import Resonant.PacketBounds.Control

@[expose] public noncomputable section
namespace Corner.TubeChart
open Set Filter Topology MeasureTheory JetPull OrthogonalTube
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {N : ℕ} {δ : Data N} {M : Cylinder} {ν : Normal} {U : Family N}
  {Γ : Set (E N)} {Y : ℝ → ℝ → E N} {p q : Slot} {a b c h r s t x y z ρ φ θ : ℝ}
  {W : ℝ → E N} {u v w : E N} {f : Revolution} {g : Placement}


structure Sector (ν : Normal) (δ : Data N) (Γ : Set (E N)) (U : Family N)
    (Y : ℝ → ℝ → E N) (M : Cylinder) : Prop extends Layout δ Y M where
  label : Label δ (image Y)
  contained : image Y ⊆ Γ
  summed : Summed ν M δ Γ U Y

lemma Sector.panel (H : Sector ν δ Γ U Y M) :
    JetPull.Panel δ (image Y) (Function.uncurry Y) M.a :=
  ⟨H.base,H.periodic,fun q => ⟨q,rfl⟩,H.frame.sm,H.frame.per⟩

namespace Sector
open Band Asymptotics

def actual (M : Cylinder) (δ : Data N) (U : Family N) (Y : ℝ → ℝ → E N) (q : Point) :=
  Z δ U q.h (δ.atR (Y q.p.2 0) (q.h * stretch M q))

variable (H : Sector ν δ Γ U Y M)
include H

lemma root (hd : Geometry δ) (hΓ : Label δ Γ) (q : Point) :
    W₀ ν δ Γ (Y q.p.2 0) (stretch M q) = ν.lower q.p.1 / M.a q.p.2 ^ 2 := by
  have hx := H.mem q.p.2 0
  have hy : Y q.p.2 0 ∈ Γ := H.contained ⟨(q.p.2,0),rfl⟩
  rw [Zoom.W_value hd hΓ hx,ite_eq_left hy,Band.stretch,H.scale _ 0]
  exact Band.leading (hd.positive _ hx)

lemma reference (hd : Geometry δ) (hΓ : Label δ Γ) (hu : Reference ν δ Γ U) :
    (fun q => actual M δ U Y q - 2*(ν.lower q.p.1 / M.a q.p.2 ^ 2)) =O[limit] Band.T := by
  obtain ⟨W,hW⟩ := hu.2.2.2.1
  obtain ⟨C,hC,hb⟩ := hW.2.2.2 0 0 0 0
  have he : (fun q => q.h * (1+stretch M q^2)) =O[limit] Band.T :=
    (isBigO_refl Point.h limit).mul (stretched H.frame)
  refine IsBigO.trans ?_ he
  apply IsBigO.of_bound C
  filter_upwards [tend.eventually hb,fit H.frame,pos] with q hh ht hp
  have hx := H.mem q.p.2 0
  have hi := hh _ hx _ ht
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (show 0 < q.h * (1+stretch M q^2) by positivity),
    ← mul_assoc,← H.root hd hΓ q,← hW.1 _ hx]
  simpa only [actual,covNorm,cov,iteratedDeriv_zero,logD,Real.exp_zero,mul_one,
    Finset.univ_unique,Finset.sum_singleton,Real.sqrt_sq_eq_abs,Nat.zero_add,pow_one,
    Real.sq_sqrt (by positivity : (0:ℝ) ≤ 1+stretch M q^2),jetError,
    Finset.range_one,Finset.sum_singleton,pow_zero,one_mul] using hi

lemma approx : (fun q => Strip.pot M q.h q.p - actual M δ U Y q) =O[limit] Band.T := by
  obtain ⟨C,hC,hb⟩ := H.summed.2 0 0 1 one_pos
  refine IsBigO.trans ?_ (Band.he.trans et)
  apply IsBigO.of_bound C
  filter_upwards [tend.eventually hb,pos] with q hq hp
  have ht := hq _ q.inside q.p.2 0
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hp]
  simpa only [logD,norm_iteratedFDeriv_zero,iteratedDeriv_zero,Real.exp_zero,mul_one,one_mul,
    Real.norm_eq_abs,Real.rpow_one,Strip.pot,actual,Band.stretch,mul_assoc] using ht

theorem bound (hd : Geometry δ) (hΓ : Label δ Γ) (hu : Reference ν δ Γ U) : Band.Tube ν M := by
  apply tube_of_diff H.frame
  exact (H.approx.add (H.reference hd hΓ hu)).congr_left (fun q => by ring)

theorem coefficients (hv : Calibrated ν) (hd : Geometry δ) (hΓ : Label δ Γ)
    (hu : Reference ν δ Γ U) {ι : Type} (R : Away.Regime ι) (S : Meridian.Scale) :
    GraphBounds.Coefficients R S M :=
  TubeJets.coefficients H.model (TubeJets.model hv H.model hd H.label hΓ hu H.panel H.summed R) S

end Sector


end Corner.TubeChart
