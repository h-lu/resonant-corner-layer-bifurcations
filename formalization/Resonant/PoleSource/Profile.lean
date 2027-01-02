module
public import Resonant.PoleSource.Mean
public import Resonant.ShapeKinetic.Metric

@[expose] public noncomputable section
namespace Corner.PoleSource
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Crossing Centers
open InverseSquare (Roots Expanding inverse)
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g : Line} {a b x y z h c r s t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
  {K : Set ℝ} {U : ℝ → Levels} {σ τ : Bool} {l k d q : ℕ}
  {H : InverseSquare.Family} {S : Meridian.Scale}
variable {E : ℕ → ℕ → Set ℝ} {F : Set ℝ}
open ShapeStrip (Block)
open Away (Regime)
variable {P : Revolution} {G : Block v P} {ι : Type} {R : Regime ι} {N D : ι → ℕ}
  {X Y T : ι → ℝ}
open PoleCount (Double Point Local)
variable {X₁ X₂ : ι → ℝ}
variable (H₀ : Double G K x R N D s σ Y T)
open ShapeSpeed (path)
open PolePath
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
open Strip (Plane)

open ShapeKinetic ShapeTaylor ShapeSlide
open ShapeODE (Profile Sector)

def ratio (P : Revolution) :=
  (radius P ^ 2 * stretch P) / (rho * width P)

def jac (P : Revolution) : Profile := fun p t => Real.sqrt (ratio P p t)

def factor (P : Revolution) := (width P ^ 2) / jac P

lemma jac_pos (hf : TorusFamily P) {p : Plane} (hp : p ∈ Sector P.I) :
    0 < ratio P p 0 := by
  have ha : 0 < radius P p 0 := (ShapeAngle.frame hf hp.1).pos _
  have hb : 0 < rho p 0 := ShapeAngle.pos hf hp.1
  simp only [ratio,Pi.div_apply,Pi.mul_apply,Pi.pow_apply,width_zero,stretch_zero hf hp]
  positivity

lemma jac_reg (hf : TorusFamily P) : Radial P.I (jac P) := by
  have hu : Radial P.I (ratio P) := ShapeMetric.quotient
    (ShapeMetric.product (square (radius_reg hf)) (stretch_reg hf))
    (ShapeMetric.product (rho_reg _) (width_reg hf)) (by
      intro p hp
      rw [Pi.mul_apply,Pi.mul_apply,width_zero]
      exact mul_ne_zero (ShapeAngle.pos hf hp.1).ne' ((ShapeAngle.frame hf hp.1).pos _).ne')
  refine ⟨fun p hp => (hu.smooth p hp).sqrt (jac_pos hf hp).ne',?_⟩
  intro ρ hr x
  funext r
  rw [jac,jac,hu.periodic _ hr]

lemma factor_reg (hf : TorusFamily P) : Radial P.I (factor P) :=
  ShapeMetric.quotient (square (width_reg hf)) (jac_reg hf) fun _ hp =>
    (Real.sqrt_pos.mpr (jac_pos hf hp)).ne'

lemma factor_value (G : Block v P) (ρ z x : ℝ) :
    factor P (ρ,x) z =
      (G.Y ρ).b ((G.Y ρ).a x*z) x ^ 2 / (G.Y ρ).U ((G.Y ρ).a x*z) x := by
  rw [mul_comm ((G.Y ρ).a x)]
  change _ / _ = _ / Real.sqrt (_ / (_ * _ ^ (1:ℕ)))
  rw [pow_one]
  rfl

open ShapeOrder (tests shrink)
lemma profile_bound (W : ShapeSlide.Domain P.I K) (hf : TorusFamily P) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ ρ ∈ K, ∀ p, Strip.InBand h p →
      Control (fun q => slide (factor P) q p) (ρ,h) C := by
  have hu := factor_reg hf
  obtain ⟨A,hA,ha⟩ := uniform W hu
  obtain ⟨B,hB,hb⟩ := uniform W (variation_radial W.opened hu false)
  obtain ⟨C,hC,hc⟩ := uniform W (variation_radial W.opened hu true)
  refine ⟨A+B+C,by positivity,(ShapeOrder.freq (R := fun y =>
      Control (fun q => slide (factor P) q y.2) y.1 (A+B+C))).mp ?_⟩
  filter_upwards [(shrink K).eventually ha,(shrink K).eventually hb,(shrink K).eventually hc,
    tangent W hu false,tangent W hu true,ShapeOrder.inside K] with y h₁ h₂ h₃ ht ht' hi
  refine ⟨((h₁ _ hi.1 _).2.trans (by linarith)),?_⟩
  rintro (_|_)
  · exact ⟨_,ht,(h₂ _ hi.1 _).2.trans (by linarith)⟩
  exact ⟨_,ht',(h₃ _ hi.1 _).2.trans (by linarith)⟩

end Corner.PoleSource
