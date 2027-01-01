module
public import Resonant.Optic.Law

@[expose] public noncomputable section
namespace Corner.Optic
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 470000
open Physical Outside
open SliceForm (tang tang_inner symmetry perp)
open Virial (divergence)
open Compression (window short)
variable {N n : ℕ} {d : Data N} {x y z e w : E N} {D : Set (E N)} {T : Collar d}
  {f g u p q V : Field N} {X Y : E N → E N} {χ η : Line} {v : Normal} {W : Coeff N}
  {r t a b c h C ε δ : ℝ} {i j m : ℕ}
open Surface (C2 Sheet grad energy form op)
variable {B : Sheet N} {ρ : Field N} {ξ ζ : B.space} {l ℓ : ℝ}
open SurfaceSpec (DataSet bounded)
open SurfaceSpec (μ)
variable {s : DataSet B 1 0 ρ}
  {R : Model (N-1) ≃ₗᵢ[ℝ] E N} {p₀ q₀ ξ₀ : E (N-1)} {x₀ : E N}
  {Φ : E (N-1) → E N} {Ψ : E N → E (N-1)} {U : E N →L[ℝ] E (N-1)}
open RefBuild (coord_zero)
variable {Z : Base B ρ x₀}
open RayPath (spatial Symbol)
open WavePhase (Phase)
variable {A : Symbol n} {F : Phase A} {z₀ p₁ : E n}

structure Chart (B : Sheet N) (ρ : Field N) (x₀ : E N) where
  Z : Base B ρ x₀
  A : Symbol (N-1)
  F : Phase A
  r : ℝ
  region : WaveDecay.Region F r
  geometry : ∀ ξ ∈ closedBall (0 : E (N-1)) r, Regular Z ξ
  agrees : ∀ ξ ∈ closedBall (0 : E (N-1)) r, ∀ p, A.H (ξ,p) = Z.freq (ξ,p)
  law : ∀ ξ ∈ closedBall (0 : E (N-1)) r, Law F ξ
  O : Set (E N)
  domain : IsOpen O
  center : x₀ ∈ O
  cover : ∀ y ∈ B.D ∩ O, coord Z.U x₀ y ∈ ball (0:E (N-1)) r ∧ Z.Φ (coord Z.U x₀ y) = y

theorem chart (s : DataSet B 1 0 ρ) (hy : y ∈ B.D) : Nonempty (Chart B ρ y) := by
  obtain ⟨Z⟩ := base s hy
  obtain ⟨A,hA⟩ := Z.symbol s
  obtain ⟨F⟩ := WavePhase.exists_phase A
  obtain ⟨r,hr⟩ := WaveDecay.region F
  have hu : ∀ᶠ ξ in 𝓝 0, ξ ∈ ball (0:E (N-1)) r := ball_mem_nhds _ hr.pos
  obtain ⟨t,ht,he⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hu.and (Z.regular.and (hA.and (law F))))
  have hg : WaveDecay.Region F t :=
    ⟨ht,fun x hx y hy => hr.good _ (ball_subset_closedBall (he hx).1)
      _ (ball_subset_closedBall (he hy).1)⟩
  have hb : ∀ᶠ x in 𝓝 y, coord Z.U y x ∈ ball (0:E (N-1)) t :=
    (coord_reg Z.U y).continuous.continuousAt.eventually
      (isOpen_ball.mem_nhds (by simp [coord,ht]))
  obtain ⟨O,ho,hO,hy⟩ := _root_.mem_nhds_iff.mp (hb.and Z.covers)
  refine ⟨⟨Z,A,F,t,hg,fun _ h => (he h).2.1,fun _ h => (he h).2.2.1,
    fun _ h => (he h).2.2.2,O,hO,hy,fun x hx => ⟨(ho hx.2).1,(ho hx.2).2 hx.1⟩⟩⟩

namespace Chart
variable (Q : Chart B ρ x₀)

def K := closedBall (0:E (N-1)) Q.r
def ψ := coord Q.Z.U x₀
lemma compact : IsCompact Q.K := isCompact_closedBall ..
lemma reg : ContDiff ℝ ∞ Q.ψ := coord_reg _ _
lemma subset : Q.Z.Φ '' Q.K ⊆ B.D := by
  rintro _ ⟨ξ,hξ,rfl⟩
  exact (Q.geometry _ hξ).mem

lemma inv (hξ : ξ₀ ∈ Q.K) : Q.ψ (Q.Z.Φ ξ₀) = ξ₀ := (Q.geometry _ hξ).right

lemma area_eq (f : Field N) :
    (∫ y in Q.Z.Φ '' Q.K, f y ∂area N) = ∫ ξ in Q.K, density Q.Z.Φ ξ * f (Q.Z.Φ ξ) := by
  have he := TauCeti.integral_image_eq_integral_normDet_fderiv_smul Q.compact.measurableSet
    (fun ξ h => (Q.geometry ξ h).smooth.differentiableAt (by simp))
    (fun ξ h => Function.LeftInverse.injective (Q.geometry ξ h).inv)
    (show InjOn Q.Z.Φ Q.K from fun u hu v hv he =>
      (Q.inv hu).symm.trans ((congrArg Q.ψ he).trans (Q.inv hv))) f
  rw [Diameter.area_eq]
  rwa [show Module.finrank ℝ (E (N-1)) = N-1 by simp [E]] at he

lemma det_int (s : DataSet B 1 0 ρ) (hξ : ξ₀ ∈ Q.K) :
    (∫ p in closedBall 0 1, Q.F.det ((ξ₀,ξ₀),p)) =
    density Q.Z.Φ ξ₀ * (omega (N-1) * ρ (Q.Z.Φ ξ₀) ^ (((N-1:ℕ):ℝ)/2)) := by
  have hg := Q.region.good _ hξ _ hξ
  have he : (fun p => Q.F.mixed ((ξ₀,ξ₀),p)) '' closedBall (0:E (N-1)) 1 =
      {p | Q.Z.freq (ξ₀,p) ≤ 1} := by
    ext p
    obtain ⟨q,rfl⟩ := hg.onto p
    rw [hg.injective.mem_set_image,mem_closedBall,dist_zero_right,mem_ofPred_eq,
      ← Q.agrees _ hξ]
    simp only [Q.F.diagonal]
    exact ((Q.law _ hξ).level q).symm
  have hm := hg.change (measurableSet_closedBall (x := (0:E (N-1))) (ε := 1)) (fun _ => 1)
  simp only [he,setIntegral_const,smul_eq_mul,mul_one,(Q.geometry _ hξ).ellipsoid s] at hm
  exact hm.symm

end Chart

end Corner.Optic
