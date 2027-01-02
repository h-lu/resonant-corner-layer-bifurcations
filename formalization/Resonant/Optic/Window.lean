module
public import Resonant.Optic.Chart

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

structure Window (Q : Chart B ρ x₀) (f : Field N) : Prop where
  reg : Smooth B.D f
  support : tsupport f ⊆ Q.O

namespace Chart
variable (Q : Chart B ρ x₀)

def factor (ξ : E (N-1)) := Real.sqrt (ρ (Q.Z.Φ ξ)*density Q.Z.Φ ξ)

lemma factor_pos (s : DataSet B 1 0 ρ) (h : ξ₀ ∈ Q.K) : 0 < Q.factor ξ₀ :=
  Real.sqrt_pos.mpr (mul_pos (s.weight _ (Q.geometry _ h).mem) (Q.geometry _ h).pos)

lemma factor_sq (s : DataSet B 1 0 ρ) (h : ξ₀ ∈ Q.K) :
    Q.factor ξ₀^2 = ρ (Q.Z.Φ ξ₀)*density Q.Z.Φ ξ₀ :=
  Real.sq_sqrt (mul_pos (s.weight _ (Q.geometry _ h).mem) (Q.geometry _ h).pos).le

lemma factor_reg (s : DataSet B 1 0 ρ) (h : ξ₀ ∈ Q.K) :
    ContDiffAt ℝ ∞ Q.factor ξ₀ := by
  have hξ := Q.geometry _ h
  exact (((s.reg _ hξ.mem).comp ξ₀ hξ.smooth).mul hξ.density_reg).sqrt
    (mul_pos (s.weight _ hξ.mem) hξ.pos).ne'

def phase (z : E (N-1) × E N) := Q.F.S (Q.ψ z.2,z.1)

lemma phase_reg : ContDiff ℝ ∞ Q.phase :=
  Q.F.smooth.comp ((Q.reg.comp contDiff_snd).prodMk contDiff_fst)

lemma eval_eq (p : E (N-1)) (hy : y ∈ B.D ∩ Q.O) :
    principal B.d ρ (fun y => Q.phase (p,y)) y = eval Q.F (Q.ψ y) p := by
  obtain ⟨hξ,hi⟩ := Q.cover _ hy
  change Q.Z.Φ (Q.ψ y) = y at hi
  change Q.ψ y ∈ ball (0:E (N-1)) Q.r at hξ
  rw [eval,Q.agrees _ (ball_subset_closedBall hξ)]
  simp only [Base.freq,hi,PacketBand.principal,phase]
  rw [ψ,lift_grad _ _ _ _ _ Q.F.smooth]

def amp (f : Field N) (z : E (N-1) × E N) :=
  f z.2 * WaveDecay.root Q.F (Q.ψ z.2,z.1) / Q.factor (Q.ψ z.2)

lemma amp_zero (p : E (N-1)) (hy : y ∉ tsupport f) : Q.amp f (p,y) = 0 := by
  simp [amp,image_eq_zero_of_notMem_tsupport hy]

lemma far (f : Field N) (p : E (N-1)) (hp : 3 < ‖p‖) (y : E N) :
    Q.amp f (p,y) = f y / Q.factor (Q.ψ y) ∧ Q.phase (p,y) = ⟪Q.ψ y,p⟫ := by
  have he : Q.F.det ((Q.ψ y,Q.ψ y),p) = 1 := Q.F.det_outer hp
  have hs := (Q.F.tail (Q.ψ y,p) hp.le).self_of_nhds
  simp [amp,WaveDecay.root,he,phase,hs,WavePhase.linear]

end Chart

namespace Window
variable (W : Window Q f)
include W

lemma inside (hy : y ∈ B.D ∩ tsupport f) : Q.ψ y ∈ Q.K ∧ Q.Z.Φ (Q.ψ y) = y := by
  have hh := Q.cover y ⟨hy.1,W.support hy.2⟩
  exact ⟨ball_subset_closedBall hh.1,hh.2⟩

lemma pull (g : Field N) (hg : ∀ y ∉ tsupport f, g y = 0) :
    (∫ y in B.D, g y ∂area N) = ∫ ξ in Q.K, density Q.Z.Φ ξ * g (Q.Z.Φ ξ) := by
  rw [← Q.area_eq]
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero B.measurable Q.subset
  exact fun y hy => hg _ fun ht => hy.2 ⟨_,W.inside ⟨hy.1,ht⟩⟩

lemma amp_reg (s : DataSet B 1 0 ρ) (p : E (N-1)) (hy : y ∈ B.D) :
    ContDiffAt ℝ ∞ (Q.amp f) (p,y) := by
  by_cases ht : y ∈ tsupport f
  · have hi := (W.inside ⟨hy,ht⟩).1
    have ha : ContDiffAt ℝ ∞ (fun z : E (N-1) × E N => Q.ψ z.2) (p,y) :=
      Q.reg.contDiffAt.comp (p,y) contDiffAt_snd
    have hr := WaveDecay.root_reg (Q.region.good _ hi _ hi) p
    exact (((W.reg _ hy).comp (f := Prod.snd) (p,y) contDiffAt_snd).mul
      (hr.comp (f := fun z : E (N-1) × E N => (Q.ψ z.2,z.1)) (p,y) (ha.prodMk contDiffAt_fst))).div
      ((Q.factor_reg s hi).comp (f := fun z : E (N-1) × E N => Q.ψ z.2) (p,y) ha) (Q.factor_pos s hi).ne'
  apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
  filter_upwards [continuousAt_snd.eventually (isClosed_tsupport f |>.isOpen_compl.mem_nhds ht)]
    with z hz
  exact Q.amp_zero z.1 hz

end Window

end Corner.Optic
