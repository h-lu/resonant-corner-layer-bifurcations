module
public import Resonant.Optic.Window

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
  {f g u p q V : Field N} {X Y : E N → E N} {χ η : Line} {v : Normal}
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
open PacketTrace (mode normSq coeff)
open PacketBand (principal)
open Real (cos sin)
open scoped Real
variable {Q : Chart B ρ x₀}
variable {W : Window Q f}

def Window.bundle (W : Window Q f) (s : DataSet B 1 0 ρ) : BandLeak.Bundle B ρ (N-1) where
  J := tsupport f
  a := Q.amp f
  phase := Q.phase
  closed := isClosed_tsupport f
  amp_reg := fun p _ => W.amp_reg s p
  phase_reg := fun _ _ _ => Q.phase_reg.contDiffAt
  supported := fun p _ => Q.amp_zero p
  inner := by
    intro p hp y hy
    rw [Q.eval_eq _ ⟨hy.1,W.support hy.2⟩]
    exact (Q.law _ (W.inside hy).1).inner _ hp
  shell := by
    intro p hp y hy
    rw [Q.eval_eq _ ⟨hy.1,W.support hy.2⟩]
    exact (Q.law _ (W.inside hy).1).shell _ hp
  outer := by
    intro p hp y hy
    rw [Q.eval_eq _ ⟨hy.1,W.support hy.2⟩]
    exact (Q.law _ (W.inside hy).1).outer _ hp
  linear := by
    intro p hp y _
    obtain ⟨h₁,h₂⟩ := Q.far f p (by linarith) y
    obtain ⟨h₃,h₄⟩ := Q.far f ((4/‖p‖) • p) (by rw [four hp]; norm_num) y
    rw [h₁,h₂,h₃,h₄,real_inner_smul_right]
    exact ⟨rfl,rfl⟩

def Chart.weight (Q : Chart B ρ x₀) (f g : Field N) :=
  Q.K.indicator (fun ξ => f (Q.Z.Φ ξ)*g (Q.Z.Φ ξ)*Q.factor ξ)

lemma Chart.weight_eq (Q : Chart B ρ x₀) (h : ξ₀ ∈ Q.K) (f g : Field N) :
    Q.weight f g ξ₀ = f (Q.Z.Φ ξ₀)*g (Q.Z.Φ ξ₀)*Q.factor ξ₀ :=
  Set.indicator_of_mem h _

lemma Chart.weight_zero (Q : Chart B ρ x₀) (f g : Field N) (u : E (N-1)) (h : u ∉ Q.K) :
    Q.weight f g u = 0 := Set.indicator_of_notMem h _

namespace Window
variable (W : Window Q f)
include W

lemma weight_reg (s : DataSet B 1 0 ρ) (hg : Smooth B.D g) :
    ContDiff ℝ ∞ (Q.weight f g) := by
  apply contDiff_iff_contDiffAt.mpr
  intro u
  by_cases hu : u ∈ Q.K
  · have h := Q.geometry _ hu
    by_cases ht : Q.Z.Φ u ∈ tsupport f
    · have hb := (Q.cover _ ⟨h.mem,W.support ht⟩).1
      change Q.ψ (Q.Z.Φ u) ∈ _ at hb
      rw [Q.inv hu] at hb
      have hm := (((W.reg _ h.mem).comp u h.smooth).mul
        ((hg _ h.mem).comp u h.smooth)).mul (Q.factor_reg s hu)
      apply hm.congr_of_eventuallyEq
      filter_upwards [isOpen_ball.mem_nhds hb] with v hv
      exact Q.weight_eq (ball_subset_closedBall hv) _ _
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [h.smooth.continuousAt.eventually
      (notMem_tsupport_iff_eventuallyEq.mp ht)] with v hv
    by_cases hv' : v ∈ Q.K
    · rw [Q.weight_eq hv',hv,Pi.zero_apply,zero_mul,zero_mul]
    exact Q.weight_zero _ _ _ hv'
  apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
  filter_upwards [Q.compact.isClosed.isOpen_compl.mem_nhds hu] with v hv
  exact Q.weight_zero _ _ _ hv

lemma weight_norm (s : DataSet B 1 0 ρ) (g : Field N) :
    (∫ ξ in Q.K, Q.weight f g ξ ^ 2) = normSq B ρ (f*g) := by
  rw [normSq,W.pull _ (by
    intro y hy
    simp [image_eq_zero_of_notMem_tsupport hy])]
  apply setIntegral_congr_fun Q.compact.measurableSet
  intro ξ hξ
  dsimp only
  rw [Q.weight_eq hξ,Pi.mul_apply,mul_pow,Q.factor_sq s hξ]
  ring

end Window

end Corner.Optic
