module
public import Resonant.Compression.Pairing

@[expose] public noncomputable section
namespace Corner.Compression
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Outside
variable {N : ℕ} {d : Data N} {x y z : E N} {r s t h a b : ℝ}
  {S D K : Set (E N)} {T : Collar d} {ψ f g u w : Field N} {χ η : Line} {v : Normal}
  {I : Set ℝ}
variable {k : E N → Line}
open Nonlinear
def project (T : Collar d) (D : Set (E N)) (v : Normal) (χ : Line) (h : ℝ)
    (ψ : Field N) : Field N :=
  lift T D (atom v d χ h) (compressed v d χ h ψ)

def rest (T : Collar d) (D : Set (E N)) (v : Normal) (χ : Line) (h : ℝ)
    (ψ : Field N) := ψ - project T D v χ h ψ

lemma project_reg (hv : Calibrated v) (hd : Geometry d) (T : Collar d) (hD : Label d D)
    (hc : Cut χ d.r₀) (hh : 0 < h) (hψ : ClassicalField d ψ) :
    ClassicalField d (project T D v χ h ψ) :=
  lift_classical hv hd T hD hc hh (fun _ hy => compressed_reg hv hd hc (hD.1 hy) hh hψ)

lemma rest_reg (hv : Calibrated v) (hd : Geometry d) (T : Collar d) (hD : Label d D)
    (hc : Cut χ d.r₀) (hh : 0 < h) (hψ : ClassicalField d ψ) :
    ClassicalField d (rest T D v χ h ψ) :=
  sub_classical hψ (project_reg hv hd T hD hc hh hψ)

lemma pair_sub (hd : Geometry d) (hf : ClassicalField d f) (hg : ClassicalField d g)
    (hu : ClassicalField d u) : Pairing d f (g-u) = Pairing d f g - Pairing d f u := by
  have hi : ∀ w, ClassicalField d w → IntegrableOn (fun x => f x * w x) d.Ω volume :=
    fun _ hw => (((classical_cont hf).mul (classical_cont hw)).integrableOn_compact
      hd.compact).mono_set subset_closure
  simp only [Pairing,Pi.sub_apply,mul_sub,integral_sub (hi _ hg) (hi _ hu)]

lemma pair_symm (d : Data N) (f g : Field N) : Pairing d f g = Pairing d g f := by
  simp only [Pairing,mul_comm]

lemma orthogonal (hv : Calibrated v) (hd : Geometry d) (T : Collar d) (hD : Label d D)
    (hc : Cut χ d.r₀) (hh : 0 < h) (hψ : ClassicalField d ψ)
    (hf : ∀ y ∈ D, ContDiffAt ℝ 2 f y) :
    Pairing d (lift T D (atom v d χ h) f) (rest T D v χ h ψ) = 0 := by
  have hp := project_reg hv hd T hD hc hh hψ
  rw [rest,pair_sub hd (lift_classical hv hd T hD hc hh hf) hψ hp,
    adjoint hv hd T hD hc hh hf (classical_cont hψ),project,isometry hv hd T hD hc hh hf
      (fun _ hy => compressed_reg hv hd hc (hD.1 hy) hh hψ),sub_self]

theorem pythagoras (hv : Calibrated v) (hd : Geometry d) (T : Collar d) (hD : Label d D)
    (hc : Cut χ d.r₀) (hh : 0 < h) (hψ : ClassicalField d ψ) :
    let f := compressed v d χ h ψ
    let u := rest T D v χ h ψ
    Pairing d u u = Pairing d ψ ψ - surfacePair D f f := by
  have hp := project_reg hv hd T hD hc hh hψ
  have hr := rest_reg hv hd T hD hc hh hψ
  have hf := fun y (hy : y ∈ D) => compressed_reg hv hd hc (hD.1 hy) hh hψ
  have he : Pairing d (project T D v χ h ψ) (rest T D v χ h ψ) = 0 :=
    orthogonal hv hd T hD hc hh hψ hf
  dsimp only
  rw [show Pairing d (rest T D v χ h ψ) (rest T D v χ h ψ) = _
      from pair_sub hd hr hψ hp,pair_symm _ _ (project T D v χ h ψ),he,sub_zero,
    pair_symm,rest,pair_sub hd hψ hψ hp,pair_symm _ _ (project T D v χ h ψ),
    project,adjoint hv hd T hD hc hh hf (classical_cont hψ)]



lemma pair_nonneg (d : Data N) (f : Field N) : 0 ≤ Pairing d f f :=
  integral_nonneg fun _ => mul_self_nonneg _

theorem mass_defect (hv : Calibrated v) (hd : Geometry d) (T : Collar d) (hD : Label d D)
    (hc : Cut χ d.r₀) (hh : 0 < h) (hm : Mode d h w a ψ) :
    let f := compressed v d χ h ψ
    let u := rest T D v χ h ψ
    |surfacePair D f f - 1| = Pairing d u u := by
  have he := pythagoras hv hd T hD hc hh hm.1
  dsimp only at he ⊢
  rw [hm.2.1] at he
  rw [abs_sub_comm,← he,abs_of_nonneg (pair_nonneg _ _)]

theorem contracted (hv : Calibrated v) (hd : Geometry d) (T : Collar d) (hD : Label d D)
    (hc : Cut χ d.r₀) (hh : 0 < h) (hψ : ClassicalField d ψ) :
    surfacePair D (compressed v d χ h ψ) (compressed v d χ h ψ) ≤ Pairing d ψ ψ := by
  exact sub_nonneg.mp ((pythagoras hv hd T hD hc hh hψ) ▸
    (pair_nonneg d (rest T D v χ h ψ)) : 0 ≤ Pairing d ψ ψ -
      surfacePair D (compressed v d χ h ψ) (compressed v d χ h ψ))



lemma radial_cont (hd : Geometry d) (hy : y ∈ d.surface) (hf : ContinuousOn f d.closed) :
    ContinuousOn (fun t => f (d.atR y t)) (window d) := by
  obtain ⟨T⟩ := collar hd
  have hu : Continuous (d.atR y) :=
    continuous_const.add (continuous_id.smul continuous_const)
  exact hf.comp hu.continuousOn fun t ht =>
    subset_closure (T.local_info _ (RefBuild.atR_mem hd hy (short T ht))).1

lemma atom_cont (hv : Calibrated v) (hd : Geometry d) (hc : Cut χ d.r₀)
    (hh : 0 < h) (hy : y ∈ d.surface) :
    ContinuousOn (atom v d χ h y) (window d) :=
  fun _ ht => ((atom_reg hv hd hc hh hy ht).continuousAt.comp
    (f := fun t => (y,t)) (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt

theorem fiber_orthogonal (hv : Calibrated v) (hd : Geometry d) (T : Collar d)
    (hD : Label d D) (hc : Cut χ d.r₀) (hh : 0 < h) (hψ : ClassicalField d ψ) (hy : y ∈ D) :
    (∫ t in window d, jac d y t * atom v d χ h y t * rest T D v χ h ψ (d.atR y t)) = 0 := by
  have hp := project_reg hv hd T hD hc hh hψ
  have hs := hD.1 hy
  have hi (u : Field N) (hu : ClassicalField d u) :
      IntegrableOn (fun t => jac d y t * atom v d χ h y t * u (d.atR y t)) (window d) volume :=
    (((Tube.jac_cont d y).continuousOn.mul (atom_cont hv hd hc hh hs)).mul
      (radial_cont hd hs (classical_cont hu))).integrableOn_compact isCompact_Icc
  simp only [rest,Pi.sub_apply,mul_sub,integral_sub (hi _ hψ) (hi _ hp),
    extract hv hd hc hh hs]
  rw [project,read_lift hv hd T hD hc hh _ hy,sub_self]


end Corner.Compression
