module
public import Resonant.SurfaceSpec.Ordered
public import Resonant.Reference.Result
public import Resonant.Locality.Uniqueness

@[expose] public noncomputable section
namespace Corner.Effective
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
open NormalODE (Both Positive load)
variable {U : Family N} {O : Set (E N)} {F : E N → Line} {m₀ : ℤ}

lemma canonical (hv : Calibrated v) (hd : Geometry d) (hD : Label d D) (hu : Reference v d D U)
    (hW : Expansion v d D U W) :
    ∃ T : Collar d, ∃ F : E N → Line, Both (RefBuild.region T) 2 F ∧ EqOn (W 1) F D := by
  obtain ⟨T,Y,f,hw,hf⟩ := RefBuild.preliminary_exists hd hv hD
  have hp : Reference v d D f :=
    ⟨hf.smooth,hf.flat,hf.weights hd hw,⟨RefBuild.central T Y,hf.expansion hd hD hw⟩,
      hf.composite hd hv hD hw⟩
  have hl : Locality.Linked v d d D U f :=
    ⟨hd,hd,hD,hD,fun _ _ _ => rfl,fun _ _ _ => rfl,hu,hp⟩
  exact ⟨T,RefBuild.central T Y 1,hw.centered hd 1,
    fun y hy => hl.coefficients hv hW (hf.expansion hd hD hw) 1 y hy⟩

lemma kappa (hd : Geometry d) (hx : x ∈ d.Ω) (hp : 0 < d.κ x) :
    ContDiffAt ℝ ∞ d.κ x :=
  (smooth_grad (k := ∞) ((hd.gap_smooth x (subset_closure hx)).of_le (by simp))).norm
    ℝ (norm_pos_iff.mp hp)

lemma alpha_reg (hd : Geometry d) (v : Normal) : Smooth d.surface (alpha v d) := by
  intro y hy
  have hp := hd.positive _ hy
  exact contDiffAt_const.mul
    ((kappa hd (hd.2.2.2.2.2.2.1 hy) hp).rpow_const_of_ne hp.ne')

lemma fibre (hv : Calibrated v) (hd : Geometry d) (ho : IsOpen O) (hs : O ⊆ d.Ω)
    (hp : ∀ y ∈ O, 0 < d.κ y) (m : ℤ) : Both O m (fiber v d) := by
  have hl : Both O m (fun _ => v.φ) := fun _ hσ =>
    NormalODE.tail_symbol O hv.smooth hσ hv.tail (Eventually.of_forall fun _ => rfl) m
  have ht : Positive O (fun y => (d.κ y)^(1/3:ℝ)) := by
    exact ⟨fun y hy => (kappa hd (hs hy) (hp y hy)).rpow_const_of_ne (hp y hy).ne',
      fun y hy => Real.rpow_pos_of_pos (hp y hy) _⟩
  exact (hl.dilate ho ht).by_coeff (p := fun y => (d.κ y)^(1/6:ℝ))
    (fun y hy => (kappa hd (hs hy) (hp y hy)).rpow_const_of_ne (hp y hy).ne') ho

end Corner.Effective
